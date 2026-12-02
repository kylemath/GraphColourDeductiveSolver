#!/usr/bin/env python3
"""
collab_sat_fast.py -- ctypes driver for the native kernel collab_sat_kernel.c  +  the "funnel".

    FastStep5(G).decide(mate, target)   ->  (status, cycle, tier)
        tier "probe" : Tait-pool probe      (C, ~1 us per pool entry)      YES only
        tier "iddfs" : shortest-first DFS   (C, small node budget)         YES only
        tier "sat"   : collab_sat_step5.SatStep5 (PySAT/CaDiCaL)           YES / NO / unknown
    Every YES of the C tiers is re-checked by sk_verify_cycle (independent local-array checker in C);
    every NO comes from the SAT solver.  The C tiers therefore cannot produce a wrong answer, only a miss.

    FastStep5(G).batch(...)             ->  random walk + tight filter + state hashing + funnel in ONE C call,
                                            unresolved states are handed to SAT afterwards.

The kernel holds one graph at a time (global tables, like the shared engine); FastStep5.activate() reloads the
graph and its Tait pool when another instance used the kernel in between.
"""
from __future__ import annotations

import ctypes
import os
import subprocess
import sys

import collab_sat_step5 as ss

HERE = os.path.dirname(os.path.abspath(__file__))
BUILD = os.path.join(HERE, "_collab_sat_build")
SRC = os.path.join(HERE, "collab_sat_kernel.c")
LIB = os.path.join(BUILD, "libsatk.dylib" if sys.platform == "darwin" else "libsatk.so")
MAXN = 256


class SkBatch(ctypes.Structure):
    _fields_ = [(k, ctypes.c_longlong) for k in
                ("steps", "flips", "n_tait", "n_odd_states", "n_tight", "n_nontight", "n_dup",
                 "t_new", "t_probe", "t_dfs", "t_unres", "x_new", "x_probe", "x_dfs", "x_unres",
                 "verify_fail", "dfs_nodes", "probe_tries", "unres_stored")] + [
        ("hist_nodd_tight", ctypes.c_longlong * 16), ("hist_nodd_non", ctypes.c_longlong * 16),
        ("hist_dfslen", ctypes.c_longlong * 32), ("hist_witlen", ctypes.c_longlong * 32),
        ("dfs_exhausted", ctypes.c_longlong), ("hash_full", ctypes.c_longlong)]


_lib = None
_owner = None  # the FastStep5 instance whose graph/pool is currently loaded in the kernel


def build(force: bool = False) -> None:
    """Compile the kernel with the system C compiler (no make / lake)."""
    os.makedirs(BUILD, exist_ok=True)
    if not force and os.path.exists(LIB) and os.path.getmtime(LIB) >= os.path.getmtime(SRC):
        return
    tmp = "%s.tmp.%d" % (LIB, os.getpid())
    cmd = ["cc", "-O3", "-mcpu=native", "-Wall", "-Wextra", "-fPIC", "-shared", "-o", tmp, SRC]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        cmd = [c for c in cmd if c != "-mcpu=native"]
        r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError("kernel build failed:\n" + r.stderr)
    if r.stderr.strip():
        sys.stderr.write(r.stderr)
    os.replace(tmp, LIB)


def lib():
    global _lib
    if _lib is None:
        build()
        L = ctypes.CDLL(LIB)
        L.sk_count.restype = ctypes.c_longlong
        L.sk_hash_count.restype = ctypes.c_longlong
        assert L.sk_sizeof_batch() == ctypes.sizeof(SkBatch)
        _lib = L
    return _lib


def _b(mate) -> bytes:
    return bytes(mate)


# ----------------------------------------------------------------------------- thin wrappers (graph must be active)
class Kernel:
    """Stateless helpers around the C API; they act on the graph currently loaded in the kernel."""

    @staticmethod
    def set_graph(adj) -> None:
        global _owner
        _owner = None
        n = len(adj)
        rc = lib().sk_set_graph(n, bytes(x for a in adj for x in a))
        if rc:
            raise ValueError("kernel rejected graph (code %d)" % rc)

    @staticmethod
    def potential(mate):
        out = (ctypes.c_int * 4)()
        if lib().sk_potential(_b(mate), out):
            raise ValueError("bad matching")
        return tuple(out)  # (n_odd, d_odd, n_cyc, tight)

    @staticmethod
    def verify_cycle(mate, cycle) -> int:
        return lib().sk_verify_cycle(_b(mate), bytes(cycle), len(cycle))

    @staticmethod
    def probe(mate, target):
        wit = (ctypes.c_ubyte * MAXN)()
        wl, wn = ctypes.c_int(0), ctypes.c_int(0)
        r = lib().sk_probe(_b(mate), int(target), wit, ctypes.byref(wl), ctypes.byref(wn))
        if r < 0:
            raise ValueError("bad matching")
        return (list(wit[: wl.value]), wn.value) if r else None

    @staticmethod
    def iddfs(mate, target, max_len=0, budget=1_000_000):
        wit = (ctypes.c_ubyte * MAXN)()
        wn, nodes = ctypes.c_int(0), ctypes.c_longlong(0)
        r = lib().sk_iddfs(_b(mate), int(target), int(max_len), ctypes.c_longlong(budget), wit, ctypes.byref(wn),
                           ctypes.byref(nodes))
        if r == -2:
            raise ValueError("bad matching")
        return r, (list(wit[:r]) if r > 0 else None), (wn.value if r > 0 else None), nodes.value

    @staticmethod
    def count(mate, target, max_len=0, budget=2_000_000_000):
        nodes = ctypes.c_longlong(0)
        c = lib().sk_count(_b(mate), int(target), int(max_len), ctypes.c_longlong(budget), ctypes.byref(nodes))
        if c == -2:
            raise ValueError("bad matching")
        return c, nodes.value

    @staticmethod
    def walk(mate, steps, max_len=0, seed=1):
        buf = (ctypes.c_ubyte * len(mate))(*mate)
        done = lib().sk_walk(buf, int(steps), int(max_len), ctypes.c_ulonglong(seed))
        if done < 0:
            raise ValueError("bad matching")
        return list(buf), done


# ----------------------------------------------------------------------------- the funnel
class FastStep5:
    def __init__(self, G, pool: int = 48, sat_kwargs=None, seed: int = 1, hash_bits: int = 0):
        self.G = G
        self.adj = [list(a) for a in (G.adj if hasattr(G, "adj") else G)]
        self.n = len(self.adj)
        self.sat = ss.SatStep5(self.adj, **(sat_kwargs or {"phases": "none", "kmax": 12}))
        self.pool_mates = []
        self.pool_target = pool
        self.seed = seed
        self.tait = None
        self.stats = {"probe": 0, "iddfs": 0, "sat_yes": 0, "sat_no": 0, "sat_unknown": 0}
        if hash_bits:
            self.hash_init(hash_bits)
        self._make_pool()

    def hash_init(self, bits: int) -> None:
        if lib().sk_hash_init(int(bits)):
            raise MemoryError("hash table")

    def _make_pool(self) -> None:
        """Tait pool: one Tait matching from SAT, the rest by the native Kempe walk (all re-checked: n_odd == 0)."""
        global _owner
        Kernel.set_graph(self.adj)
        _owner = self
        t = self.sat.min_odd_matching(0)
        self.tait = t if isinstance(t, list) else None
        if self.tait is None or self.pool_target <= 0:
            return  # not 3-edge-colourable (or unknown): empty pool, the funnel falls through to iddfs / SAT
        L = lib()
        L.sk_seed(ctypes.c_ulonglong(self.seed))
        assert L.sk_pool_add(_b(self.tait)) == 1
        r = L.sk_pool_kempe(0, self.pool_target - 1)
        assert r > 0, "kempe walk failed (%d)" % r
        buf = (ctypes.c_ubyte * self.n)()
        for i in range(L.sk_pool_size()):
            L.sk_pool_get(i, buf)
            m = list(buf)
            assert ss.is_perfect_matching(self.adj, m) and ss.n_odd_of(self.adj, m) == 0
            self.pool_mates.append(m)

    def activate(self) -> None:
        global _owner
        if _owner is self:
            return
        Kernel.set_graph(self.adj)
        L = lib()
        for m in self.pool_mates:
            L.sk_pool_add(_b(m))
        _owner = self

    def close(self) -> None:
        self.sat.close()

    # ---- single state
    def decide(self, mate, target=None, timeout: float = 30.0, dfs_maxlen: int = 14, dfs_budget: int = 20000,
               use_probe: bool = True, use_dfs: bool = True):
        """(status, cycle, tier).  target defaults to n_odd(M) - 2 (the Conjecture-5.1 question)."""
        self.activate()
        if target is None:
            target = Kernel.potential(mate)[0] - 2
            if target < 0:
                return ss.NO, None, "tait"  # n_odd == 0: nothing to lower
        if use_probe and self.pool_mates:
            r = Kernel.probe(mate, target)
            if r is not None:
                cyc, k2 = r
                assert Kernel.verify_cycle(mate, cyc) == k2 <= target
                self.stats["probe"] += 1
                return ss.YES, cyc, "probe"
        if use_dfs and Kernel.potential(mate)[0] > target:
            L, cyc, k2, _nodes = Kernel.iddfs(mate, target, dfs_maxlen, dfs_budget)
            if L > 0:
                assert Kernel.verify_cycle(mate, cyc) == k2 <= target
                self.stats["iddfs"] += 1
                return ss.YES, cyc, "iddfs"
        res = self.sat.decide(mate, target, timeout)
        self.stats["sat_" + res["status"]] += 1
        if res["status"] == ss.YES:
            assert ss.check_alternating_cycle(self.adj, mate, res["cycle"])
        return res["status"], res["cycle"], "sat"

    # ---- volume
    def batch(self, mate, steps: int, seed: int, tight: bool = True, nontight: bool = False, use_probe: bool = True,
              use_dfs: bool = True, dfs_first: bool = True, dedup: bool = True, walk_lo: int = 4, walk_hi: int = 0,
              dfs_maxlen: int = 14, dfs_budget: int = 20000, thin: int = 1, unres_cap: int = 4096):
        """Random walk of `steps` flips from `mate`; returns (stats dict, unresolved [(tight, mate)], final mate)."""
        self.activate()
        flags = (1 if tight else 0) | (2 if nontight else 0) | (4 if use_probe else 0) | (8 if use_dfs else 0) \
            | (16 if dedup else 0) | (32 if dfs_first else 0)
        out = SkBatch()
        n = self.n
        buf = (ctypes.c_ubyte * n)(*mate)
        unres = (ctypes.c_ubyte * (unres_cap * (n + 1)))()
        rc = lib().sk_batch(buf, ctypes.c_longlong(steps), int(walk_lo), int(walk_hi or n), ctypes.c_ulonglong(seed),
                            flags, int(dfs_maxlen), ctypes.c_longlong(dfs_budget), int(thin), ctypes.byref(out), unres,
                            int(unres_cap))
        if rc:
            raise ValueError("bad matching")
        st = {}
        for k, _ in SkBatch._fields_:
            v = getattr(out, k)
            st[k] = list(v) if hasattr(v, "__len__") else v
        raw = bytes(unres[: out.unres_stored * (n + 1)])
        ur = [(raw[i * (n + 1)], list(raw[i * (n + 1) + 1: (i + 1) * (n + 1)])) for i in range(out.unres_stored)]
        return st, ur, list(buf)


if __name__ == "__main__":
    import collab_s5 as s5

    build()
    G, m = s5.barrel_polar_state(12, 5)
    F = FastStep5(G)
    st, cyc, tier = F.decide(m)
    print("barrel(12,5) polar state:", st, "via", tier, "cycle length", len(cyc or []))
    stats, unres, _ = F.batch(F.tait, 20000, 1)
    print({k: v for k, v in stats.items() if not isinstance(v, list)})
    F.close()
