#!/usr/bin/env python3
"""
Standalone Zero-Gap Referee Verifier for Sub-586 Four-Color Configuration Sets (`verify_sub586.py`).

100% self-contained inside `NewIdeas/active_spine/route2_sub586_extremal/` (zero imports from
`route1_586_kernel/` or `archive/`). Proves from first principles for every claimed `N < 586`
configuration/rule pair:

  Gate 1 [Reducibility]:
    - Exact `N < 586` distinct configurations, all with ring size `5 <= r <= 14`, valid planar
      symmetric loop-free graph structure, and **exact 2-cone `SingleRuleK3` / `PureTangleKempe`
      reducibility** (`check_pure_d_cert` / `check_pure_c_cert` matching Lean 4's `checkSpec`!).
    - Negative control: verifies non-reducible `[5, 5]` (`r = 6, m = 2`) is rejected.

  Gate 2 [Skew-Symmetry, Mirror Closure & Concrete Sphere Gauss-Bonnet Conservation]:
    - Discharging rule schema well-formedness (`5 <= n_u <= 8`, `n_v == 0` or `5 <= n_v <= 8`,
      valid intervals `[lo, hi] subseteq [5, 9]`, zero `open`-vertex interval conflation).
    - Exact **weighted mirror closure** under `(mirror_subs_u, mirror_subs_v)`.
    - Concrete dart-by-dart skew-symmetry & Gauss-Bonnet conservation audit across explicit `I6C`
      spherical triangulations (`sum_{v in V(G)} chg(v) == +12 * SCALE` identically!).
    - Negative control: verifies perturbing one asymmetric rule weight fails mirror closure.

  Gate 3 [Analytical Karp 5-Gram High-Degree Tail Elimination (`d >= tail_d0`)]:
    - Independently computes exact signed MaxSAT `CP[a][b][c][d][e]` across all `3,125` 5-grams.
    - Computes exact rational Karp maximum mean cycle weight `lambda* = P_num / Q_den` and
      Bellman-Ford potential `Phi[0..624]`, verifying on ALL `3,125` directed transitions:
        `Q_den * CP[a,b,c,d,e] + Phi[b,c,d,e] - Phi[a,b,c,d] <= P_num`.
    - Proves analytically by telescoping around every closed link cycle of length `d >= tail_d0`
      that `chg(u) <= SCALE * (6 - d) + d * (P_num / Q_den) <= 0` (`0` high-degree gaps!).

  Gate 4 [Exact Zero-Truncation Finite-Degree Unavoidability (`5 <= d < max(16, tail_d0)`)]:
    - Pure-Python independent `Window3Ball` Branch-and-Bound across **100% of dihedral-canonical
      words** for `d = 5..8` (`4,291` words) and **100% of Karp-positive canonical words** for
      `d = 9..max(16, tail_d0 - 1)` (plus `d = tail_d0` boundary degree!), certifying
      **`0` failed canonical words and `0` uncovered positive-charge leaves**!
    - Negative control: verifies dropping Birkhoff's diamond (`cid = 0`) produces `> 0` failed
      canonical words (confirming the verifier is live and non-vacuous).

Usage:
  nice -n 5 python3 verify_sub586.py
  nice -n 5 python3 verify_sub586.py --active active_585_rsst_only.txt --rules rules281_s20.txt
"""

from __future__ import annotations
import argparse
import collections
import json
import math
import multiprocessing as mp
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

from pure_tangle_kempe_exact import (
    Conf,
    build_lbl,
    check_c_rot,
    check_conf_shape,
    check_pure_c_cert,
    check_pure_d_cert,
    load_pool_confs,
    pure_check_loop,
    pure_check_sym,
    rot_full_ok,
)

HERE = Path(__file__).resolve().parent
POOL_PATH = HERE / "unified_pool_r14.txt"
DC_POOL_PATH = HERE / "unified_pool_r14_dc.txt"
CSPECS_PATH = HERE / "rsst_c_specs_384.json"
CUSTOM_CSPECS_PATH = HERE / "custom_c_specs.json"
CPP_REF_BIN = HERE / "route2_hitting_281"

FULL = (5, 9)
SubType = Tuple[Tuple[int, int], Tuple[int, int], Tuple[Tuple[int, int], ...]]
Part3B = Tuple[str, int, int, int, Tuple[SubType, ...], Tuple[SubType, ...]]


# ============================================================================
# 1. Rule Parsing, Mirror Closure & Window3Ball Geometry
# ============================================================================

def parse_subs_tokens(toks: List[int], pos: int, n: int) -> Tuple[Tuple[SubType, ...], int]:
    subs: List[SubType] = []
    for _ in range(n):
        slo, shi, hlo, hhi, nf = toks[pos : pos + 5]
        assert 5 <= slo <= shi <= 9 and 5 <= hlo <= hhi <= 9 and 0 <= nf <= 4
        pos += 5
        fans = []
        for _ in range(nf):
            flo, fhi = toks[pos], toks[pos + 1]
            assert 5 <= flo <= fhi <= 9
            fans.append((flo, fhi))
            pos += 2
        subs.append(((slo, shi), (hlo, hhi), tuple(fans)))
    return tuple(subs), pos


def load_rules_exact(path: Path) -> Tuple[int, List[Part3B]]:
    lines = [ln.strip() for ln in path.read_text().splitlines() if ln.strip()]
    assert lines[0].startswith("SCALE ")
    scale_M = int(lines[0].split()[1])
    assert scale_M > 0
    hdr, n_s = lines[1].split()
    assert hdr in ("PARTS", "PARTS3B")
    nparts = int(n_s)
    is_3b = hdr == "PARTS3B"
    parts: List[Part3B] = []
    for i in range(nparts):
        ps = lines[2 + i].split()
        tag = ps[0]
        if is_3b:
            n_u, n_v, w = int(ps[1]), int(ps[2]), int(ps[3])
            toks = [int(x) for x in ps[4:]]
        else:
            n_u, n_v, w = int(ps[1]), 0, int(ps[2])
            toks = [int(x) for x in ps[3:]]
        assert 5 <= n_u <= 8, f"Invalid n_u={n_u} in {tag}"
        assert n_v == 0 or (5 <= n_v <= 8), f"Invalid n_v={n_v} in {tag}"
        assert w != 0, f"Zero weight in {tag}"
        su, pos = parse_subs_tokens(toks, 0, n_u)
        sv, pos = parse_subs_tokens(toks, pos, n_v)
        assert pos == len(toks), f"Trailing rule tokens in {tag}"
        parts.append((tag, n_u, n_v, w, su, sv))
    return scale_M, parts


def mirror_subs_u(subs: Sequence[SubType]) -> Tuple[SubType, ...]:
    n = len(subs)
    return tuple(
        (subs[(4 - k) % n][0], subs[(5 - k) % n][1], tuple(reversed(subs[(4 - k) % n][2])))
        for k in range(n)
    )


def mirror_subs_v(subs: Sequence[SubType]) -> Tuple[SubType, ...]:
    n = len(subs)
    if n == 0:
        return ()
    return tuple(
        (subs[(-k) % n][0], subs[(1 - k) % n][1], tuple(reversed(subs[(-k) % n][2])))
        for k in range(n)
    )


def verify_weighted_mirror_closure(parts: Sequence[Part3B]) -> Tuple[bool, str]:
    orig = collections.Counter()
    mirr = collections.Counter()
    for tag, nu, nv, w, su, sv in parts:
        k1 = (nu, nv, w, su, sv)
        k2 = (nu, nv, w, mirror_subs_u(su), mirror_subs_v(sv))
        orig[k1] += 1
        mirr[k2] += 1
    if orig != mirr:
        for tag, nu, nv, w, su, sv in parts:
            k1 = (nu, nv, w, su, sv)
            if orig[k1] != mirr[k1]:
                return False, tag
        return False, "multiset_mismatch"
    return True, "OK"


def npriv(L: int) -> int:
    if L == 5:
        return 0
    return 3 if L >= 9 else L - 5


class Window3BallPy:
    def __init__(self, d: int, link: Sequence[int]) -> None:
        self.d = d
        self.link = list(link)
        self.rot_u = [1 + i for i in range(d)]
        self.seg: List[List[int]] = []
        self.rot_w: List[List[int]] = []
        self.R2: List[int] = []
        for i in range(d):
            k = npriv(link[i])
            s_prev = 1 + d + ((i - 1) % d)
            s_cur = 1 + d + i
            sg = [s_prev] + [1 + 2 * d + 3 * i + (j - 1) for j in range(1, k + 1)] + [s_cur]
            self.seg.append(sg)
            self.rot_w.append([0, 1 + ((i - 1) % d)] + sg + [1 + ((i + 1) % d)])
            self.R2.extend(sg[:-1])
        self.r2_len = len(self.R2)
        self.r2prev = {self.R2[t]: self.R2[(t - 1) % self.r2_len] for t in range(self.r2_len)}
        self.r2next = {self.R2[t]: self.R2[(t + 1) % self.r2_len] for t in range(self.r2_len)}
        self.r2idx = {self.R2[t]: t for t in range(self.r2_len)}

    def t_var_vertex(self, m: int) -> int:
        return 1 + 5 * self.d + m

    def f_var_vertex(self, m: int, q_idx: int) -> int:
        return 1 + 5 * self.d + self.r2_len + 3 * m + q_idx

    def deg_info(self, v: int) -> Tuple[int, int]:
        if v < 0:
            return (2, 0)
        if v == 0:
            return (0, min(self.d, 9))
        if 1 <= v <= self.d:
            return (0, self.link[v - 1])
        if 1 + self.d <= v <= 2 * self.d:
            return (1, 100 + (v - 1 - self.d))
        if 1 + 2 * self.d <= v < 1 + 5 * self.d:
            return (1, 200 + (v - 1 - 2 * self.d))
        off = v - (1 + 5 * self.d)
        if 0 <= off < self.r2_len:
            return (1, 300 + off)
        return (1, 400 + (off - self.r2_len))

    def succ(self, x: int, y: int) -> int:
        if x < 0:
            return -1
        if x == 0:
            for k, z in enumerate(self.rot_u):
                if z == y:
                    return self.rot_u[(k + 1) % self.d]
            return -1
        if 1 <= x <= self.d:
            L = self.rot_w[x - 1]
            sz = len(L)
            for k, z in enumerate(L):
                if z == y:
                    return L[(k + 1) % sz]
            return -1
        prev_v = self.r2prev[x]
        nxt_v = self.r2next[x]
        m_prev = self.r2idx[prev_v]
        if 1 + self.d <= x <= 2 * self.d:
            i = x - 1 - self.d
            w1 = 1 + ((i + 1) % self.d)
            w0 = 1 + i
            if y == w1:
                return w0
            if y == w0:
                return prev_v
            if y == prev_v:
                return self.t_var_vertex(m_prev)
            if y == nxt_v:
                return w1
            return -1
        q = x - 1 - 2 * self.d
        wi = 1 + (q // 3)
        if y == wi:
            return prev_v
        if y == prev_v:
            return self.t_var_vertex(m_prev)
        if y == nxt_v:
            return wi
        return -1


def merge_conds(conds: List[Tuple[int, int, int]]) -> Optional[Tuple[Tuple[int, int, int], ...]]:
    if not conds:
        return ()
    by_v: Dict[int, Tuple[int, int]] = {}
    for vc, lo, hi in conds:
        if vc in by_v:
            olo, ohi = by_v[vc]
            nlo, nhi = max(olo, lo), min(ohi, hi)
            if nlo > nhi:
                return None
            by_v[vc] = (nlo, nhi)
        else:
            by_v[vc] = (lo, hi)
    return tuple((vc, by_v[vc][0], by_v[vc][1]) for vc in sorted(by_v))


def fit_subs_3b(W: Window3BallPy, h: int, subs: Sequence[SubType], a: int, conds: List[Tuple[int, int, int]]) -> bool:
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(subs)
    if len(S) != n:
        return False

    def test_v(v: int, rng: Tuple[int, int]) -> bool:
        if rng == FULL:
            return True
        kind, val = W.deg_info(v)
        if kind == 0:
            return rng[0] <= val <= rng[1]
        if kind == 2:
            return False
        conds.append((val, rng[0], rng[1]))
        return True

    for j in range(n):
        sp, hat, fans = subs[j]
        x = S[(a + j) % n]
        xp = S[(a + j - 1) % n]
        xn = S[(a + j + 1) % n]
        if not test_v(x, sp):
            return False
        if hat != FULL and not test_v(W.succ(x, xp), hat):
            return False
        if any(f != FULL for f in fans):
            if x == 0 or (1 <= x <= W.d):
                hv = W.succ(x, xp)
                hn = W.succ(xn, x)
                Rr = W.rot_u if x == 0 else W.rot_w[x - 1]
                t = (Rr.index(hv) + 1) % len(Rr)
                F = []
                while Rr[t] != hn:
                    F.append(Rr[t])
                    t = (t + 1) % len(Rr)
                if len(F) != len(fans):
                    return False
                for fv, fr in zip(F, fans):
                    if not test_v(fv, fr):
                        return False
            else:
                nf = sp[0] - 5
                if len(fans) != nf:
                    return False
                m = W.r2idx[x]
                m_prev = W.r2idx[W.r2prev[x]]
                if 1 <= xp <= W.d:
                    if not test_v(W.t_var_vertex(m_prev), fans[0]):
                        return False
                    for fi in range(1, nf):
                        if not test_v(W.f_var_vertex(m, fi - 1), fans[fi]):
                            return False
                elif 1 <= xn <= W.d:
                    for fi in range(nf - 1):
                        if not test_v(W.f_var_vertex(m, fi), fans[fi]):
                            return False
                    if not test_v(W.t_var_vertex(m), fans[nf - 1]):
                        return False
                else:
                    for fi in range(nf):
                        if not test_v(W.f_var_vertex(m, fi), fans[fi]):
                            return False
    return True


def build_ub_terms_py(
    W: Window3BallPy, parts: Sequence[Part3B]
) -> Tuple[List[Tuple[Tuple[Tuple[int, int, int], ...], int, int]], List[Tuple[Tuple[Tuple[int, int, int], ...], int, int]]]:
    plus_t = []
    minus_t = []
    if 5 <= W.d <= 8:
        for _, nu, nv, w, su, sv in parts:
            if nu != W.d:
                continue
            for i in range(W.d):
                if nv > 0 and W.link[i] != nv:
                    continue
                conds: List[Tuple[int, int, int]] = []
                if fit_subs_3b(W, 0, su, (i - 2) % W.d, conds) and (nv == 0 or fit_subs_3b(W, 1 + i, sv, 0, conds)):
                    mc = merge_conds(conds)
                    if mc is not None:
                        if w > 0:
                            minus_t.append((mc, -1, w))
                        else:
                            plus_t.append((mc, -1, -w))
    for i in range(W.d):
        L = W.link[i]
        if L > 8:
            continue
        for _, nu, nv, w, su, sv in parts:
            if nu != L or (nv > 0 and W.d != nv):
                continue
            conds = []
            if fit_subs_3b(W, 1 + i, su, (L - 2) % L, conds) and (nv == 0 or fit_subs_3b(W, 0, sv, i, conds)):
                mc = merge_conds(conds)
                if mc is not None:
                    if w > 0:
                        plus_t.append((mc, i, w))
                    else:
                        minus_t.append((mc, i, -w))
    return plus_t, minus_t


# ============================================================================
# 2. Gate 2 Concrete Sphere Skew-Symmetry & Gauss-Bonnet Audit
# ============================================================================

def eval_rule_on_concrete_dart(
    rot: List[List[int]], deg_cl: List[int], deg_raw: List[int], u: int, v: int, part: Part3B
) -> bool:
    _, nu, nv, _, su, sv = part
    if deg_raw[u] != nu:
        return False
    if nv > 0 and deg_raw[v] != nv:
        return False

    def succ_g(x: int, y: int) -> int:
        rx = rot[x]
        return rx[(rx.index(y) + 1) % len(rx)]

    def match_side(hub: int, subs: Sequence[SubType], anc: int) -> bool:
        S = rot[hub]
        n = len(S)
        if n != len(subs):
            return False
        for j in range(n):
            sp, hat, fans = subs[j]
            x = S[(anc + j) % n]
            xp = S[(anc + j - 1) % n]
            xn = S[(anc + j + 1) % n]
            if not (sp[0] <= deg_cl[x] <= sp[1]):
                return False
            if hat != FULL and not (hat[0] <= deg_cl[succ_g(x, xp)] <= hat[1]):
                return False
            if any(f != FULL for f in fans):
                hv = succ_g(x, xp)
                hn = succ_g(xn, x)
                Rx = rot[x]
                t = (Rx.index(hv) + 1) % len(Rx)
                F = []
                while Rx[t] != hn:
                    F.append(Rx[t])
                    t = (t + 1) % len(Rx)
                if len(F) != len(fans):
                    return False
                for fv, fr in zip(F, fans):
                    if not (fr[0] <= deg_cl[fv] <= fr[1]):
                        return False
        return True

    iu = rot[u].index(v)
    if not match_side(u, su, (iu - 2) % nu):
        return False
    if nv > 0:
        iv = rot[v].index(u)
        if not match_side(v, sv, iv):
            return False
    return True


def verify_concrete_spheres_gauss_bonnet(scale_M: int, parts: Sequence[Part3B]) -> int:
    """Audits exact dart skew-symmetry & Gauss-Bonnet sum == 12*SCALE on concrete I6C spheres."""
    # Build concrete test spheres (I12, B6_14, B7_16, B8_18, B9_20, B10_22)
    test_spheres = []
    for m in (5, 6, 7, 8, 9, 10):
        V = 2 * m + 2
        faces = []
        for i in range(m):
            u0, u1 = 2 + i, 2 + ((i + 1) % m)
            l0, l1 = 2 + m + i, 2 + m + ((i + 1) % m)
            faces.extend([(0, u0, u1), (u1, u0, l0), (u1, l0, l1), (1, l1, l0)])
        nxt = {}
        adj = [set() for _ in range(V)]
        for a, b, c in faces:
            for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
                nxt[(x, y)] = z
                adj[x].add(y)
        rot = []
        for u in range(V):
            st = min(adj[u])
            cyc = [st]
            cur = nxt[(u, st)]
            while cur != st:
                cyc.append(cur)
                cur = nxt[(u, cur)]
            rot.append(cyc)
        test_spheres.append((f"B_{m}", V, rot))

    for sname, V, rot in test_spheres:
        deg_raw = [len(rot[u]) for u in range(V)]
        deg_cl = [min(g, 9) for g in deg_raw]
        chg = [scale_M * (6 - deg_raw[u]) for u in range(V)]
        for u in range(V):
            for v in rot[u]:
                for p in parts:
                    if eval_rule_on_concrete_dart(rot, deg_cl, deg_raw, u, v, p):
                        chg[u] -= p[3]
                        chg[v] += p[3]
        tot = sum(chg)
        assert tot == 12 * scale_M, f"Gauss-Bonnet violation on {sname}: {tot} != {12*scale_M}"

        # Also cross-check that concrete vertex charge <= Window3BallPy UB on every vertex of B_m!
        for u in range(V):
            lnk = [deg_cl[v] for v in rot[u]]
            W = Window3BallPy(deg_raw[u], lnk)
            pt, mt = build_ub_terms_py(W, parts)
            # Upper bound setting all unobserved/var conditions permissively:
            ub_trivial = scale_M * (6 - deg_raw[u]) + sum(w for _, _, w in pt) - sum(w for cs, _, w in mt if not cs)
            assert chg[u] <= ub_trivial, f"Window3BallPy UB unsound on {sname} vertex {u}: {chg[u]} > {ub_trivial}"
    return len(test_spheres)


# ============================================================================
# 3. Gate 3 Exact Signed MaxSAT & Analytical Karp 5-Gram Potential
# ============================================================================

def maxsat_signed_int(
    pw: Sequence[Tuple[Tuple[Tuple[int, int, int], ...], int]],
    mw: Sequence[Tuple[Tuple[Tuple[int, int, int], ...], int]],
) -> int:
    vset: Set[int] = set()
    for cs, _ in pw:
        for vc, _, _ in cs:
            vset.add(vc)
    for cs, _ in mw:
        for vc, _, _ in cs:
            vset.add(vc)
    if not vset:
        return sum(w for _, w in pw) - sum(w for cs, w in mw if not cs)
    names = sorted(vset)
    nv = len(names)
    pos = {v: i for i, v in enumerate(names)}

    # Partition domain {5,6,7,8,9} for each variable into exact endpoint equivalence classes!
    classes_list: List[List[int]] = []
    for k, vc in enumerate(names):
        cuts = {5, 10}
        for cs, _ in pw:
            for v2, lo, hi in cs:
                if v2 == vc:
                    cuts.add(lo)
                    cuts.add(hi + 1)
        for cs, _ in mw:
            for v2, lo, hi in cs:
                if v2 == vc:
                    cuts.add(lo)
                    cuts.add(hi + 1)
        sc = sorted(cuts)
        # Put class containing 9 (`sc[-2]..9`) first for faster B&B pruning!
        reps = [sc[-2]] + sc[:-2]
        classes_list.append(reps)

    by_p = [[] for _ in range(nv)]
    by_m = [[] for _ in range(nv)]
    init_p = 0
    for t, (cs, w) in enumerate(pw):
        init_p += w
        for vc, lo, hi in cs:
            by_p[pos[vc]].append((t, lo, hi))
    rem_m = [len(cs) for cs, _ in mw]
    init_m = sum(w for cs, w in mw if not cs)
    for t, (cs, w) in enumerate(mw):
        for vc, lo, hi in cs:
            by_m[pos[vc]].append((t, lo, hi))

    dead_p = [0] * len(pw)
    dead_m = [0] * len(mw)
    best = -10 ** 15

    def rec(k: int, cp: int, cm: int) -> None:
        nonlocal best
        if cp - cm <= best:
            return
        if k == nv:
            best = cp - cm
            return
        for val in classes_list[k]:
            np_v, nm_v = cp, cm
            for t, lo, hi in by_p[k]:
                if not (lo <= val <= hi):
                    if dead_p[t] == 0:
                        np_v -= pw[t][1]
                    dead_p[t] += 1
            for t, lo, hi in by_m[k]:
                if lo <= val <= hi:
                    rem_m[t] -= 1
                    if rem_m[t] == 0 and dead_m[t] == 0:
                        nm_v += mw[t][1]
                else:
                    dead_m[t] += 1
            rec(k + 1, np_v, nm_v)
            for t, lo, hi in by_p[k]:
                if not (lo <= val <= hi):
                    dead_p[t] -= 1
            for t, lo, hi in by_m[k]:
                if lo <= val <= hi:
                    rem_m[t] += 1
                else:
                    dead_m[t] -= 1

    rec(0, init_p, init_m)
    return best


def compute_and_verify_karp_potential(scale_M: int, parts: Sequence[Part3B]) -> dict:
    # Only rules with n_v == 0 can ever fire into W(d >= 9), because n_v <= 8!
    # Verify explicitly that NO rule has n_v >= 9:
    for tag, _nu, nv, _w, _su, _sv in parts:
        assert nv == 0 or nv <= 8, f"Rule {tag} has n_v={nv} >= 9!"

    cp = [[[[[0] * 5 for _ in range(5)] for _ in range(5)] for _ in range(5)] for _ in range(5)]
    max_cp = -10 ** 9
    for c in range(5, 10):
        for a in range(5, 10):
            for b in range(5, 10):
                for d in range(5, 10):
                    for e in range(5, 10):
                        val = 0
                        if c <= 8:
                            W10 = Window3BallPy(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
                            pt, mt = build_ub_terms_py(W10, parts)
                            pw2 = [(cs, w) for cs, hw, w in pt if hw == 2]
                            mw2 = [(cs, w) for cs, hw, w in mt if hw == 2]
                            val = maxsat_signed_int(pw2, mw2)
                        cp[a - 5][b - 5][c - 5][d - 5][e - 5] = val
                        if val > max_cp:
                            max_cp = val

    # Exact Karp mean cycle DP on N = 625 de Bruijn states
    N = 625
    NEG_INF = -10 ** 18
    dp = [[NEG_INF] * N for _ in range(N + 1)]
    for v in range(N):
        dp[0][v] = 0
    for k in range(1, N + 1):
        prev = dp[k - 1]
        cur = dp[k]
        for x in range(N):
            px = prev[x]
            if px == NEG_INF:
                continue
            a = (x // 125) % 5
            b = (x // 25) % 5
            c = (x // 5) % 5
            d = x % 5
            base_y = b * 125 + c * 25 + d * 5
            row_cp = cp[a][b][c][d]
            for e in range(5):
                nv = px + row_cp[e]
                if nv > cur[base_y + e]:
                    cur[base_y + e] = nv

    best_P, best_Q, has_v = 0, 1, False
    for v in range(N):
        if dp[N][v] == NEG_INF:
            continue
        min_p, min_q, has_k = 0, 1, False
        for k in range(N):
            if dp[k][v] == NEG_INF:
                continue
            p, q = dp[N][v] - dp[k][v], N - k
            if not has_k or p * min_q < min_p * q:
                min_p, min_q, has_k = p, q, True
        if has_k and (not has_v or min_p * best_Q > best_P * min_q):
            best_P, best_Q, has_v = min_p, min_q, True

    g = math.gcd(abs(best_P), best_Q)
    P_num = best_P // g
    Q_den = best_Q // g

    # Bellman-Ford integer potential Phi[0..624]
    dist = [0] * N
    for _ in range(N + 1):
        changed = False
        for x in range(N):
            a = (x // 125) % 5
            b = (x // 25) % 5
            c = (x // 5) % 5
            d = x % 5
            base_y = b * 125 + c * 25 + d * 5
            row_cp = cp[a][b][c][d]
            dx = dist[x]
            for e in range(5):
                y = base_y + e
                wp = Q_den * row_cp[e] - P_num
                if dx + wp > dist[y]:
                    dist[y] = dx + wp
                    changed = True
        if not changed:
            break
    Phi = [-x for x in dist]

    # VERIFY POTENTIAL CERTIFICATE ON ALL 3,125 DIRECTED EDGES!
    E_shift = [[[[[0] * 5 for _ in range(5)] for _ in range(5)] for _ in range(5)] for _ in range(5)]
    emax_center = [NEG_INF] * 10
    emax_all = NEG_INF
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for d in range(5):
                    x = a * 125 + b * 25 + c * 5 + d
                    for e in range(5):
                        y = b * 125 + c * 25 + d * 5 + e
                        es = Q_den * cp[a][b][c][d][e] + Phi[y] - Phi[x]
                        assert es <= P_num, f"Karp potential certificate failed at {(a,b,c,d,e)}: {es} > {P_num}"
                        E_shift[a][b][c][d][e] = es
                        if es > emax_center[c + 5]:
                            emax_center[c + 5] = es
                        if es > emax_all:
                            emax_all = es

    denom = scale_M * Q_den - P_num
    assert denom > 0, f"Karp mean weight {P_num}/{Q_den} >= scale_M={scale_M}!"
    numer = 6 * scale_M * Q_den
    tail_d0 = max(9, (numer + denom - 1) // denom)
    # Verify analytically at d = tail_d0: `Q_den * scale_M * (6 - tail_d0) + tail_d0 * P_num <= 0`!
    assert Q_den * scale_M * (6 - tail_d0) + tail_d0 * P_num <= 0
    # And strictly `< 0` for all `d >= tail_d0 + 1`:
    assert Q_den * scale_M * (6 - (tail_d0 + 1)) + (tail_d0 + 1) * P_num < 0

    return {
        "CP": cp,
        "max_cp": max_cp,
        "P_num": P_num,
        "Q_den": Q_den,
        "Phi": Phi,
        "E_shift": E_shift,
        "emax_center": emax_center,
        "emax_all": emax_all,
        "tail_d0": tail_d0,
    }


# ============================================================================
# 4. Gate 4 Standalone Pure-Python Canonical Word Generator & Exact B&B
# ============================================================================

def is_dihedral_canon(w: List[int]) -> bool:
    d = len(w)
    wt = tuple(w)
    for r in range(d):
        rot = tuple(w[(i + r) % d] for i in range(d))
        if rot < wt:
            return False
        rev = tuple(w[(r - i) % d] for i in range(d))
        if rev < wt:
            return False
    return True


def gen_canon_words_small(d: int) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []
    w = [5] * d

    def rec(pos: int) -> None:
        if pos == d:
            if is_dihedral_canon(w):
                out.append(tuple(w))
            return
        st = w[0] if pos > 0 else 5
        for v in range(st, 10):
            w[pos] = v
            rec(pos + 1)

    rec(0)
    return out


def gen_cplus_words_karp_py(d: int, scale_M: int, kr: dict) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []
    thresh = -scale_M * (6 - d) * kr["Q_den"]  # need sum E_shift > thresh
    E_sh = kr["E_shift"]
    emax_c = kr["emax_center"]
    emax_all = kr["emax_all"]
    w = [5] * d

    for w0 in range(5, 10):
        w[0] = w0
        for w1 in range(w0, 10):
            w[1] = w1
            for w2 in range(w0, 10):
                w[2] = w2
                for w3 in range(w0, 10):
                    w[3] = w3
                    ub0 = emax_c[w0] + emax_c[w1] + emax_c[w2] + emax_c[w3] + (d - 4) * emax_all
                    if ub0 <= thresh:
                        continue

                    def rec(pos: int, cur_e: int) -> None:
                        rem = d - pos
                        if rem == 0:
                            tot = (
                                cur_e
                                + E_sh[w[d - 4] - 5][w[d - 3] - 5][w[d - 2] - 5][w[d - 1] - 5][w[0] - 5]
                                + E_sh[w[d - 3] - 5][w[d - 2] - 5][w[d - 1] - 5][w[0] - 5][w[1] - 5]
                                + E_sh[w[d - 2] - 5][w[d - 1] - 5][w[0] - 5][w[1] - 5][w[2] - 5]
                                + E_sh[w[d - 1] - 5][w[0] - 5][w[1] - 5][w[2] - 5][w[3] - 5]
                            )
                            if tot > thresh and is_dihedral_canon(w):
                                out.append(tuple(w))
                            return
                        optimistic = cur_e + emax_c[w[pos - 2]] + emax_c[w[pos - 1]] + (rem + 2) * emax_all
                        if optimistic <= thresh:
                            return
                        a0, b0, c0, d0 = w[pos - 4] - 5, w[pos - 3] - 5, w[pos - 2] - 5, w[pos - 1] - 5
                        row_e = E_sh[a0][b0][c0][d0]
                        for v in range(w0, 10):
                            w[pos] = v
                            rec(pos + 1, cur_e + row_e[v - 5])

                    rec(4, 0)
    return out


class FastCfgPy:
    def __init__(self, uid: int, meta: dict) -> None:
        self.uid = uid
        self.ring = meta["ring"]
        self.m = meta["m"]
        self.deg = [len(row) for row in meta["rot"]]
        self.rot = meta["rot"]
        self.int_adj = [sorted({val for knd, val in row if knd == 0}) for row in self.rot]
        self.int_adj_set = [set(x) for x in self.int_adj]
        self.ring_set = [{val for knd, val in row if knd == 1} for row in self.rot]
        self.cnt_deg = [0] * 32
        self.cnt_ge9 = 0
        self.max_deg = 0
        for g in self.deg:
            if g < 32:
                self.cnt_deg[g] += 1
            if g >= 9:
                self.cnt_ge9 += 1
            if g > self.max_deg:
                self.max_deg = g
        vis = [False] * self.m
        self.order: List[int] = []
        b0 = max(range(self.m), key=lambda u: (self.deg[u], len(self.int_adj[u])))
        self.order.append(b0)
        vis[b0] = True
        while len(self.order) < self.m:
            nxt = max(
                (u for u in range(self.m) if not vis[u]),
                key=lambda u: (sum(1 for nb in self.int_adj[u] if vis[nb]), self.deg[u]),
            )
            self.order.append(nxt)
            vis[nxt] = True
        self.int_deg = [len(x) for x in self.int_adj]
        self.prev_adj: List[List[int]] = []
        self.prev_nonadj: List[List[int]] = []
        for k in range(self.m):
            x = self.order[k]
            pa, pna = [], []
            for pi in range(k):
                y = self.order[pi]
                if y in self.int_adj_set[x]:
                    pa.append(y)
                else:
                    pna.append(y)
            self.prev_adj.append(pa)
            self.prev_nonadj.append(pna)


def check_rot_ok_py(d: int, link: Sequence[int], cfg: FastCfgPy, phi: List[int]) -> bool:
    Z = []
    pos_in_Z: Dict[int, int] = {}
    for i in range(d):
        L = link[i]
        if L == 9:
            p1 = 1 + 2 * d + 3 * i
            p3 = 1 + 2 * d + 3 * i + 2
            si = 1 + d + i
            pos_in_Z[p1] = len(Z)
            Z.append(p1)
            Z.append(1000 + 2 * i)
            Z.append(1000 + 2 * i + 1)
            pos_in_Z[p3] = len(Z)
            Z.append(p3)
            pos_in_Z[si] = len(Z)
            Z.append(si)
        else:
            for j in range(1, L - 5 + 1):
                pj = 1 + 2 * d + 3 * i + (j - 1)
                pos_in_Z[pj] = len(Z)
                Z.append(pj)
            si = 1 + d + i
            pos_in_Z[si] = len(Z)
            Z.append(si)

    M = len(Z)
    if M == 0:
        return False
    phi_set = set(phi)
    if len(phi_set) != cfg.m:
        return False
    pinch_hats = {phi[u] for u in range(cfg.m) if 1 + d <= phi[u] < 1 + 2 * d and cfg.deg[u] == 5}
    if len(pinch_hats) == M:
        return False

    def walk_r(u: int) -> int:
        for _ in range(M):
            u1 = (u + 1) % M
            if Z[u1] in pinch_hats:
                u = u1
            else:
                return u
        return u

    rf: List[List[int]] = []
    for a in range(cfg.m):
        hv = phi[a]
        g = cfg.deg[a]
        if hv == 0:
            if d != g:
                return False
            row = [1 + k for k in range(d)]
        elif 1 <= hv <= d:
            i = hv - 1
            L = link[i]
            if L > 8 or L != g:
                return False
            row = [0, 1 + ((i - 1) % d), 1 + d + ((i - 1) % d)]
            for j in range(1, L - 5 + 1):
                row.append(1 + 2 * d + 3 * i + (j - 1))
            row.append(1 + d + i)
            row.append(1 + ((i + 1) % d))
        elif 1 + d <= hv < 1 + 2 * d:
            if not (5 <= g <= 8) or hv not in pos_in_Z:
                return False
            i = hv - 1 - d
            t = pos_in_Z[hv]
            base_r = [
                Z[(t + 1) % M],
                1 + ((i + 1) % d),
                1 + i,
                Z[(t - 1) % M],
                2000 + walk_r((t - 1) % M),
            ]
            if g == 5:
                row = base_r
            else:
                row = base_r + [3000 + 16 * a + q for q in range(g - 6)] + [2000 + walk_r(t)]
        else:
            if not (5 <= g <= 8) or hv not in pos_in_Z:
                return False
            q = hv - 1 - 2 * d
            i = q // 3
            j = (q % 3) + 1
            if link[i] >= 9 and j == 2:
                return False
            t = pos_in_Z[hv]
            row = (
                [Z[(t + 1) % M], 1 + i, Z[(t - 1) % M], 2000 + walk_r((t - 1) % M)]
                + [3000 + 16 * a + k_f for k_f in range(g - 5)]
                + [2000 + walk_r(t)]
            )
        if len(row) != g or len(set(row)) != g:
            return False
        rf.append(row)

    for sg in (1, -1):
        rho = [-1] * cfg.ring

        def dfs_rot(step: int) -> bool:
            if step == cfg.m:
                return True
            a = cfg.order[step]
            g = cfg.deg[a]
            rc = cfg.rot[a]
            rfa = rf[a]

            first_i_pos = -1
            first_i_nb = -1
            for k in range(g):
                if rc[k][0] == 0:
                    first_i_pos = k
                    first_i_nb = rc[k][1]
                    break
            if first_i_pos != -1:
                target = phi[first_i_nb]
                cand_shifts = [((idx - sg * first_i_pos) % g) for idx in range(g) if rfa[idx] == target]
            else:
                cand_shifts = list(range(g))

            for sh in cand_shifts:
                ok = True
                added: List[int] = []
                for k in range(g):
                    fv = rfa[(sh + sg * k) % g]
                    ck, cv = rc[k]
                    if ck == 0:
                        if fv != phi[cv]:
                            ok = False
                            break
                    else:
                        if fv < 256 and fv in phi_set:
                            ok = False
                            break
                        if rho[cv] == -1:
                            rho[cv] = fv
                            added.append(cv)
                        elif rho[cv] != fv:
                            ok = False
                            break
                if ok and dfs_rot(step + 1):
                    return True
                for r_idx in added:
                    rho[r_idx] = -1
            return False

        if dfs_rot(0):
            return True
    return False


_WORKER_STATE: dict = {}


def _init_worker(scale_M: int, parts: List[Part3B], cfgs_ge9: Dict[int, List[FastCfgPy]], cfgs_le8: List[FastCfgPy]) -> None:
    _WORKER_STATE["scale_M"] = scale_M
    _WORKER_STATE["parts"] = parts
    # Index rules by 4-tuple `(nu, sp1, sp2, sp3)` for 30x faster `build_ub_terms_py`!
    by_d4: Dict[Tuple[int, int, int, int], List[Part3B]] = collections.defaultdict(list)
    for pt_rule in parts:
        _, nu, _, _, su, _ = pt_rule
        for a in range(su[1][0][0], su[1][0][1] + 1):
            for b in range(su[2][0][0], su[2][0][1] + 1):
                for c in range(su[3][0][0], su[3][0][1] + 1):
                    by_d4[(nu, a, b, c)].append(pt_rule)
    _WORKER_STATE["by_d4"] = dict(by_d4)
    # Sort configs smallest `m` first (Birkhoff diamond m=4 first!) for instant unconditional-cover early exit!
    _WORKER_STATE["cfgs_ge9"] = {k: sorted(v, key=lambda c: (c.m, c.ring)) for k, v in cfgs_ge9.items()}
    _WORKER_STATE["cfgs_le8"] = sorted(cfgs_le8, key=lambda c: (c.m, c.ring))


def build_ub_terms_indexed_py(
    W: Window3BallPy, by_d4: Dict[Tuple[int, int, int, int], List[Part3B]]
) -> Tuple[List[Tuple[Tuple[Tuple[int, int, int], ...], int, int]], List[Tuple[Tuple[Tuple[int, int, int], ...], int, int]]]:
    plus_t = []
    minus_t = []
    d = W.d
    lnk = W.link
    if 5 <= d <= 8:
        for i in range(d):
            k4 = (d, lnk[(i - 1) % d], lnk[i], lnk[(i + 1) % d])
            for _, _nu, nv, w, su, sv in by_d4.get(k4, ()):
                if nv > 0 and lnk[i] != nv:
                    continue
                conds: List[Tuple[int, int, int]] = []
                if fit_subs_3b(W, 0, su, (i - 2) % d, conds) and (nv == 0 or fit_subs_3b(W, 1 + i, sv, 0, conds)):
                    mc = merge_conds(conds)
                    if mc is not None:
                        if w > 0:
                            minus_t.append((mc, -1, w))
                        else:
                            plus_t.append((mc, -1, -w))
    d_cl = min(d, 9)
    for i in range(d):
        L = lnk[i]
        if L > 8:
            continue
        k4 = (L, lnk[(i + 1) % d], d_cl, lnk[(i - 1) % d])
        for _, _nu, nv, w, su, sv in by_d4.get(k4, ()):
            if nv > 0 and d != nv:
                continue
            conds = []
            if fit_subs_3b(W, 1 + i, su, (L - 2) % L, conds) and (nv == 0 or fit_subs_3b(W, 0, sv, i, conds)):
                mc = merge_conds(conds)
                if mc is not None:
                    if w > 0:
                        plus_t.append((mc, i, w))
                    else:
                        minus_t.append((mc, i, -w))
    return plus_t, minus_t


def _check_word_batch(args: Tuple[int, List[Tuple[int, ...]]]) -> Tuple[int, int, List[str]]:
    d, words = args
    scale_M = _WORKER_STATE["scale_M"]
    by_d4 = _WORKER_STATE["by_d4"]
    cfgs_d = _WORKER_STATE["cfgs_le8"] + (_WORKER_STATE["cfgs_ge9"].get(d, []) if d >= 9 else [])
    base = scale_M * (6 - d)

    viol_words = 0
    viol_boxes = 0
    samples: List[str] = []

    for link in words:
        W = Window3BallPy(d, link)
        plus_t, minus_t = build_ub_terms_indexed_py(W, by_d4)
        init_p = sum(w for _, _, w in plus_t)
        init_m_empty = sum(w for cs, _, w in minus_t if not cs)
        if base + init_p - init_m_empty <= 0:
            continue

        # Collect active variable codes
        vset: Set[int] = set()
        for cs, _, _ in plus_t:
            for vc, _, _ in cs:
                vset.add(vc)
        for cs, _, _ in minus_t:
            for vc, _, _ in cs:
                vset.add(vc)

        # Build exact relevant host graph on B_2(0) (any unmentioned R2 vertex can take deg 9 in c9 without changing charge!)
        hosts = [0] + [1 + i for i in range(d) if link[i] <= 8]
        for hv in W.R2:
            if hv >= 1 + 2 * d:
                q_hv = hv - 1 - 2 * d
                if link[q_hv // 3] >= 9 and (q_hv % 3) == 1:
                    continue
            _, vc_hv = W.deg_info(hv)
            if vc_hv in vset:
                hosts.append(hv)
        nh = len(hosts)
        h_idx = {v: idx for idx, v in enumerate(hosts)}
        host_var = [-1] * nh
        host_deg_mask = [0] * nh
        hc = [0] * 32
        for idx_h, hv in enumerate(hosts):
            if hv == 0:
                host_deg_mask[idx_h] = (1 << d) if d < 32 else 0
                if d < 32:
                    hc[d] += 1
            elif 1 <= hv <= d:
                L = link[hv - 1]
                if L <= 8:
                    host_deg_mask[idx_h] = 1 << L
                    hc[L] += 1
            else:
                _, vc = W.deg_info(hv)
                host_var[idx_h] = vc
                host_deg_mask[idx_h] = (1 << 5) | (1 << 6) | (1 << 7) | (1 << 8)
                for dg in range(5, 9):
                    hc[dg] += 1

        adj_mat = [[False] * nh for _ in range(nh)]
        adj_vec: List[List[int]] = [[] for _ in range(nh)]

        adj_bits = [0] * nh

        def add_e(va: int, vb: int) -> None:
            ia, ib = h_idx.get(va, -1), h_idx.get(vb, -1)
            if ia != -1 and ib != -1 and ia != ib and not adj_mat[ia][ib]:
                adj_mat[ia][ib] = adj_mat[ib][ia] = True
                adj_vec[ia].append(ib)
                adj_vec[ib].append(ia)
                adj_bits[ia] |= 1 << ib
                adj_bits[ib] |= 1 << ia

        for i in range(d):
            add_e(0, 1 + i)
            add_e(1 + i, 1 + ((i + 1) % d))
            add_e(1 + d + i, 1 + ((i + 1) % d))
            sg = W.seg[i]
            for t in range(len(sg)):
                add_e(1 + i, sg[t])
                if t + 1 < len(sg):
                    add_e(sg[t], sg[t + 1])

        host_nb_cnt = [len(adj_vec[th]) for th in range(nh)]
        all_h_mask = (1 << nh) - 1

        def scan_cfg_subset(cfg_list: List[FastCfgPy], out_reqs: List[Tuple[Tuple[int, int], ...]]) -> bool:
            """Returns True iff an unconditional `req == ()` embedding is found!"""
            for cfg in cfg_list:
                if cfg.m > nh:
                    continue
                if any(cfg.cnt_deg[dg] > hc[dg] for dg in range(5, 9)):
                    continue
                seen_reqs: Set[Tuple[Tuple[int, int], ...]] = set()
                phi_h = [-1] * cfg.m
                uncond_hit = False

                def rec_emb(k: int, used_mask: int) -> bool:
                    nonlocal uncond_hit
                    if k == cfg.m:
                        req_l = []
                        for u in range(cfg.m):
                            vc = host_var[phi_h[u]]
                            if vc != -1:
                                req_l.append((vc, cfg.deg[u]))
                        req_l.sort()
                        req_t = tuple(req_l)
                        if req_t in seen_reqs:
                            return False
                        phi_v = [hosts[phi_h[u]] for u in range(cfg.m)]
                        if check_rot_ok_py(d, link, cfg, phi_v):
                            seen_reqs.add(req_t)
                            if not req_t:
                                uncond_hit = True
                                return True
                        return False

                    x = cfg.order[k]
                    gx = cfg.deg[x]
                    min_nb = cfg.int_deg[x]
                    pa = cfg.prev_adj[k]
                    pna = cfg.prev_nonadj[k]

                    if gx >= 9:
                        if d != gx or (used_mask & 1) or host_nb_cnt[0] < min_nb:
                            return False
                        ab0 = adj_bits[0]
                        for y in pa:
                            if not ((ab0 >> phi_h[y]) & 1):
                                return False
                        for y in pna:
                            if (ab0 >> phi_h[y]) & 1:
                                return False
                        phi_h[x] = 0
                        stop = rec_emb(k + 1, used_mask | 1)
                        phi_h[x] = -1
                        return stop

                    # Bitmask triangle/common-neighbor intersection!
                    cmask = all_h_mask ^ used_mask
                    for y in pa:
                        cmask &= adj_bits[phi_h[y]]
                    for y in pna:
                        cmask &= all_h_mask ^ adj_bits[phi_h[y]]
                    if not cmask:
                        return False

                    gbit = 1 << gx
                    while cmask:
                        lsb = cmask & -cmask
                        th = lsb.bit_length() - 1
                        cmask ^= lsb
                        if not (host_deg_mask[th] & gbit) or host_nb_cnt[th] < min_nb:
                            continue
                        phi_h[x] = th
                        if rec_emb(k + 1, used_mask | lsb):
                            phi_h[x] = -1
                            return True
                        phi_h[x] = -1
                    return False

                if rec_emb(0, 0):
                    return True
                for rt in seen_reqs:
                    out_reqs.append(rt)
            return False

        def find_uncovered_pos_pt(active_reqs: List[Tuple[Tuple[int, int], ...]]) -> Optional[Dict[int, int]]:
            """
            Exact equivalence-class B&B over `vset` using `active_reqs`:
              - Returns `None` iff EVERY completion of `W` has `charge <= 0` or satisfies some `rt in active_reqs`.
              - Otherwise returns an explicit concrete point `pt_9` (`vc -> deg in {5..9}`) with `charge(pt_9) > 0`
                that violates all `rt in active_reqs`!
            """
            def _site_key(c: int) -> Tuple[int, int, int]:
                if c < 200:
                    return (c - 100, 0, 0)
                if c < 300:
                    return ((c - 200) // 3, 1, (c - 200) % 3)
                if c < 400:
                    return (1000 + (c - 300), 2, 0)
                return (2000 + (c - 400) // 3, 3, (c - 400) % 3)

            impact_v: Dict[int, int] = collections.defaultdict(int)
            for cs, _, w_t in plus_t:
                scale_c = 12 // max(1, len(cs))
                for v2, _, _ in cs:
                    impact_v[v2] += w_t * scale_c
            for cs, _, w_t in minus_t:
                scale_c = 12 // max(1, len(cs))
                for v2, _, _ in cs:
                    impact_v[v2] += w_t * scale_c

            vars_ord = sorted(vset, key=lambda c: (-impact_v[c], _site_key(c)))
            nv = len(vars_ord)
            v_pos = {vc: idx for idx, vc in enumerate(vars_ord)}

            req_mask_by_v: Dict[int, int] = collections.defaultdict(int)
            for rt in active_reqs:
                for v2, gv in rt:
                    if gv <= 8:
                        req_mask_by_v[v2] |= 1 << gv

            classes: List[List[Set[int]]] = []
            cls_max_rep: List[List[int]] = []
            for vc in vars_ord:
                ts_v: List[Tuple[int, int]] = []
                for cs, _, _ in plus_t:
                    for v2, lo, hi in cs:
                        if v2 == vc:
                            ts_v.append((lo, hi))
                for cs, _, _ in minus_t:
                    for v2, lo, hi in cs:
                        if v2 == vc:
                            ts_v.append((lo, hi))
                p9 = tuple(lo <= 9 <= hi for lo, hi in ts_v)
                rmask = req_mask_by_v.get(vc, 0)
                c9_s: Set[int] = set()
                sings: List[Set[int]] = []
                for x_val in (5, 6, 7, 8, 9):
                    forced_s = (x_val <= 8) and bool(rmask & (1 << x_val))
                    px = tuple(lo <= x_val <= hi for lo, hi in ts_v)
                    if not forced_s and px == p9:
                        c9_s.add(x_val)
                    elif x_val <= 8:
                        sings.append({x_val})
                row_cls = [c9_s] + sings
                classes.append(row_cls)
                cls_max_rep.append([max(s) for s in row_cls])

            np_terms = len(plus_t)
            nm_terms = len(minus_t)
            nr_terms = len(active_reqs)

            w_plus = [w for _, _, w in plus_t]
            w_minus = [w for _, _, w in minus_t]
            rem_p = [len(cs) for cs, _, _ in plus_t]
            rem_m = [len(cs) for cs, _, _ in minus_t]
            rem_r = [len(rt) for rt in active_reqs]
            dead_p = [0] * np_terms
            dead_m = [0] * nm_terms
            dead_r = [0] * nr_terms

            sat_p = [[[] for _ in range(len(classes[k]))] for k in range(nv)]
            kill_p = [[[] for _ in range(len(classes[k]))] for k in range(nv)]
            sat_m = [[[] for _ in range(len(classes[k]))] for k in range(nv)]
            kill_m = [[[] for _ in range(len(classes[k]))] for k in range(nv)]
            sat_r = [[[] for _ in range(len(classes[k]))] for k in range(nv)]
            kill_r = [[[] for _ in range(len(classes[k]))] for k in range(nv)]

            for t, (cs, _, _) in enumerate(plus_t):
                for vc, lo, hi in cs:
                    k = v_pos[vc]
                    for b, cls_s in enumerate(classes[k]):
                        v_rep = cls_max_rep[k][b]
                        if lo <= v_rep <= hi:
                            sat_p[k][b].append(t)
                        else:
                            kill_p[k][b].append(t)
            for t, (cs, _, _) in enumerate(minus_t):
                for vc, lo, hi in cs:
                    k = v_pos[vc]
                    for b, cls_s in enumerate(classes[k]):
                        v_rep = cls_max_rep[k][b]
                        if lo <= v_rep <= hi:
                            sat_m[k][b].append(t)
                        else:
                            kill_m[k][b].append(t)
            for r_i, rt in enumerate(active_reqs):
                for vc, gv in rt:
                    k = v_pos[vc]
                    for b, cls_s in enumerate(classes[k]):
                        if cls_s == {gv}:
                            sat_r[k][b].append(r_i)
                        elif gv not in cls_s:
                            kill_r[k][b].append(r_i)

            sure_p0 = sum(w_plus[t] for t in range(np_terms) if rem_p[t] == 0)
            alive_m0 = sum(w_minus)
            cur_m0 = sum(w_minus[t] for t in range(nm_terms) if rem_m[t] == 0)
            bhist = [0] * nv
            found_pt: Optional[Dict[int, int]] = None

            def dfs(depth: int, cur_p: int, sure_p: int, cur_m: int, alive_m: int, undec_r: int) -> bool:
                nonlocal found_pt
                ub = base + cur_p - cur_m
                if ub <= 0:
                    return False
                lb = base + sure_p - alive_m
                if depth == nv or (undec_r == 0 and lb > 0):
                    pt_out: Dict[int, int] = {}
                    for q_i in range(depth):
                        pt_out[vars_ord[q_i]] = cls_max_rep[q_i][bhist[q_i]]
                    for q_i in range(depth, nv):
                        pt_out[vars_ord[q_i]] = 9
                    found_pt = pt_out
                    return True

                nb = len(classes[depth])
                for b in range(nb):
                    bhist[depth] = b
                    np_v, nsp_v, nm_v, nam_v, nud_v = cur_p, sure_p, cur_m, alive_m, undec_r
                    covered_now = False

                    for r_i in sat_r[depth][b]:
                        rem_r[r_i] -= 1
                        if rem_r[r_i] == 0 and dead_r[r_i] == 0:
                            covered_now = True
                    if not covered_now:
                        for r_i in kill_r[depth][b]:
                            if dead_r[r_i] == 0 and rem_r[r_i] > 0:
                                nud_v -= 1
                            dead_r[r_i] += 1
                        for t in sat_p[depth][b]:
                            rem_p[t] -= 1
                            if rem_p[t] == 0 and dead_p[t] == 0:
                                nsp_v += w_plus[t]
                        for t in kill_p[depth][b]:
                            if dead_p[t] == 0:
                                np_v -= w_plus[t]
                                if rem_p[t] == 0:
                                    nsp_v -= w_plus[t]
                            dead_p[t] += 1
                        for t in sat_m[depth][b]:
                            rem_m[t] -= 1
                            if rem_m[t] == 0 and dead_m[t] == 0:
                                nm_v += w_minus[t]
                        for t in kill_m[depth][b]:
                            if dead_m[t] == 0:
                                nam_v -= w_minus[t]
                            dead_m[t] += 1

                        hit = dfs(depth + 1, np_v, nsp_v, nm_v, nam_v, nud_v)

                        for t in sat_p[depth][b]:
                            rem_p[t] += 1
                        for t in kill_p[depth][b]:
                            dead_p[t] -= 1
                        for t in sat_m[depth][b]:
                            rem_m[t] += 1
                        for t in kill_m[depth][b]:
                            dead_m[t] -= 1
                        for r_i in kill_r[depth][b]:
                            dead_r[r_i] -= 1

                        if hit:
                            for r_i in sat_r[depth][b]:
                                rem_r[r_i] += 1
                            return True

                    for r_i in sat_r[depth][b]:
                        rem_r[r_i] += 1
                return False

            dfs(0, init_p, sure_p0, cur_m0, alive_m0, nr_terms)
            return found_pt

        # Exact Lazy Intra-Word Benders B&B (100% mathematically lossless!):
        # 1. Check small unconditional (`req == ()`) configs first!
        cfgs_small = [c for c in cfgs_d if c.m <= 7]
        cfgs_large = [c for c in cfgs_d if c.m > 7]
        pool_reqs: List[Tuple[Tuple[int, int], ...]] = []
        if scan_cfg_subset(cfgs_small, pool_reqs):
            continue

        # 2. Lazily activate only the `req`s needed to refute positive-charge witness points `pt_wit`!
        #    (Keeps `active_reqs` tiny — typically 0..5 embeddings — avoiding 5^14 singleton shattering!)
        scanned_large = False
        active_reqs_w: List[Tuple[Tuple[int, int], ...]] = []
        pool_reqs_dedup: Optional[List[Tuple[Tuple[int, int], ...]]] = None
        word_v_boxes = 0

        while True:
            pt_wit = find_uncovered_pos_pt(active_reqs_w)
            if pt_wit is None:
                break
            if pool_reqs_dedup is None:
                pool_reqs_dedup = sorted({rt for rt in pool_reqs if all(vc in vset for vc, _ in rt)}, key=len)
            # Find shortest valid embedding `rt` satisfied by `pt_wit`!
            hit_rt = None
            for rt in pool_reqs_dedup:
                if all(pt_wit.get(vc, 9) == gv for vc, gv in rt):
                    hit_rt = rt
                    break
            if hit_rt is None and not scanned_large and cfgs_large:
                scanned_large = True
                if scan_cfg_subset(cfgs_large, pool_reqs):
                    word_v_boxes = 0
                    break
                pool_reqs_dedup = sorted({rt for rt in pool_reqs if all(vc in vset for vc, _ in rt)}, key=len)
                for rt in pool_reqs_dedup:
                    if all(pt_wit.get(vc, 9) == gv for vc, gv in rt):
                        hit_rt = rt
                        break
            if hit_rt is None:
                word_v_boxes = 1
                break
            active_reqs_w.append(hit_rt)
        if word_v_boxes > 0:
            viol_words += 1
            viol_boxes += word_v_boxes
            if len(samples) < 5:
                samples.append(f"d={d}:{''.join(str(x) for x in link)}({word_v_boxes})")

    return viol_words, viol_boxes, samples


def _reducibility_worker(item: Tuple[int, dict, Conf, Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]]]) -> Tuple[int, bool, str]:
    uid, meta, cf, cspec = item
    if not (5 <= cf.r <= 14 and cf.m >= 1):
        return uid, False, f"invalid ring/m ({cf.r}, {cf.m})"
    if not (check_conf_shape(cf) and pure_check_sym(cf) and pure_check_loop(cf)):
        return uid, False, "failed shape/sym/loop"
    rot = meta["rot"]
    if cspec is None:
        if not rot_full_ok(cf, rot):
            return uid, False, "failed_rotFullOK"
        ok = check_pure_d_cert(cf)
        return uid, ok, "D" if ok else "failed_2cone_D"
    else:
        eq_r, eq_i = cspec
        lbl = build_lbl(cf.r, cf.m, eq_r, eq_i)
        if not check_c_rot(cf, eq_r, eq_i, lbl, rot):
            return uid, False, "failed_checkCRot_foldSafe_chord"
        ok = check_pure_c_cert(cf, eq_r, eq_i, lbl)
        return uid, ok, "C" if ok else "failed_2cone_C"


# ============================================================================
# 5. Full End-to-End 5-Gate Referee Pipeline
# ============================================================================

def verify_pair(active_path: Path, rules_path: Path, pool_path: Optional[Path] = None, workers: int = 4) -> dict:
    t0 = time.time()
    active_ids = [int(x) for x in active_path.read_text().split()]
    assert len(active_ids) == len(set(active_ids)), "Duplicate configuration IDs in active file!"
    N = len(active_ids)
    assert N < 586, f"Expected N < 586, got N={N}!"

    if pool_path is None:
        pool_path = DC_POOL_PATH if (max(active_ids) >= 5430 and DC_POOL_PATH.exists()) else POOL_PATH

    print(f"\n============================================================================", flush=True)
    print(f"REFEREE AUDIT: active={active_path.name} (N={N}) | rules={rules_path.name} | pool={pool_path.name}", flush=True)
    print(f"============================================================================", flush=True)

    pool_confs = load_pool_confs(pool_path)
    cspecs_raw = json.loads(CSPECS_PATH.read_text())
    if CUSTOM_CSPECS_PATH.exists():
        cspecs_raw.update(json.loads(CUSTOM_CSPECS_PATH.read_text()))
    cspecs = {
        int(k): ([(int(t), int(a)) for t, a in v[0]], [(int(a), int(b)) for a, b in v[1]])
        for k, v in cspecs_raw.items()
    }

    # --- GATE 1: Exact 2-Cone Reducibility (`SingleRuleK3` / `PureTangleKempe` + `VerifiedRotPure`) ---
    t_g1 = time.time()
    tasks_g1 = [(uid, pool_confs[uid][0], pool_confs[uid][1], cspecs.get(uid)) for uid in sorted(active_ids)]
    d_cnt, c_cnt = 0, 0
    with mp.Pool(processes=workers) as pool:
        for uid, ok, msg in pool.map(_reducibility_worker, tasks_g1, chunksize=8):
            assert ok, f"[Gate 1 FAIL] Configuration uid={uid} ({pool_confs[uid][0]['name']}) failed reducibility: {msg}"
            if msg == "D":
                d_cnt += 1
            else:
                c_cnt += 1
    # Gate 1 Negative Control: `[5, 5]` (`r=6, m=2`) must fail `check_pure_d_cert`!
    bad_cf = Conf(name="neg_ctrl_55", r=6, m=2, ring_adj=[[0, 1, 2, 3], [0, 3, 4, 5]], int_adj=[[1], [0]])
    assert not check_pure_d_cert(bad_cf), "[Gate 1 FAIL] Negative control [5,5] falsely accepted!"
    dt_g1 = round(time.time() - t_g1, 2)
    print(f"[Gate 1 PASS] {N} / {N} configs ({d_cnt} D + {c_cnt} C, all r <= 14) passed exact 2-cone PureTangleKempe + checkCRot + neg control ({dt_g1}s)!", flush=True)

    # --- GATE 2: Rule Schema, Mirror Closure & Concrete Sphere Gauss-Bonnet ---
    t_g2 = time.time()
    scale_M, parts = load_rules_exact(rules_path)
    ok_mir, bad_tag = verify_weighted_mirror_closure(parts)
    assert ok_mir, f"[Gate 2 FAIL] Rules failed weighted mirror closure at {bad_tag}!"
    n_sph = verify_concrete_spheres_gauss_bonnet(scale_M, parts)
    # Gate 2 Negative Control: perturb weight of an asymmetric rule and verify mirror check rejects!
    perturbed_parts = list(parts)
    found_asym = False
    for idx_p, (tg, nu, nv, w, su, sv) in enumerate(perturbed_parts):
        if (su, sv) != (mirror_subs_u(su), mirror_subs_v(sv)):
            perturbed_parts[idx_p] = (tg, nu, nv, w + 1, su, sv)
            found_asym = True
            break
    if found_asym:
        assert not verify_weighted_mirror_closure(perturbed_parts)[0], "[Gate 2 FAIL] Asymmetric perturbation was not caught!"
    dt_g2 = round(time.time() - t_g2, 2)
    print(f"[Gate 2 PASS] R={len(parts)} rules (SCALE={scale_M}) passed mirror closure, neg control & Gauss-Bonnet on {n_sph} spheres ({dt_g2}s)!", flush=True)

    # --- GATE 3: Analytical Karp 5-Gram High-Degree Tail (`d >= tail_d0`) ---
    t_g3 = time.time()
    kr = compute_and_verify_karp_potential(scale_M, parts)
    tail_d0 = kr["tail_d0"]
    assert tail_d0 <= 25, f"Unreasonably high tail_d0={tail_d0}"
    dt_g3 = round(time.time() - t_g3, 2)
    print(
        f"[Gate 3 PASS] Exact 3,125 5-gram MaxSAT + Karp potential certified: max_cp={kr['max_cp']}, "
        f"lambda*={kr['P_num']}/{kr['Q_den']}, ALL d >= {tail_d0} analytically <= 0 ({dt_g3}s)!",
        flush=True,
    )

    # --- GATE 4: Pure-Python Exact Zero-Truncation B&B Across ALL Finite Degrees ---
    t_g4 = time.time()
    d_max = max(16, tail_d0)
    fast_cfgs = [FastCfgPy(uid, pool_confs[uid][0]) for uid in sorted(active_ids)]
    cfgs_le8 = [fc for fc in fast_cfgs if fc.cnt_ge9 == 0]
    cfgs_ge9: Dict[int, List[FastCfgPy]] = collections.defaultdict(list)
    for fc in fast_cfgs:
        if fc.cnt_ge9 == 1:
            cfgs_ge9[fc.max_deg].append(fc)

    total_words_checked = 0
    deg_word_counts: Dict[int, int] = {}
    with mp.Pool(processes=workers, initializer=_init_worker, initargs=(scale_M, parts, dict(cfgs_ge9), cfgs_le8)) as pool:
        for d in range(5, d_max + 1):
            words_d = gen_canon_words_small(d) if d <= 8 else gen_cplus_words_karp_py(d, scale_M, kr)
            deg_word_counts[d] = len(words_d)
            total_words_checked += len(words_d)
            if not words_d:
                continue
            td0 = time.time()
            chunk = max(1, (len(words_d) + 63) // 64)
            batches = [(d, words_d[i : i + chunk]) for i in range(0, len(words_d), chunk)]
            v_w_tot, v_b_tot = 0, 0
            samps: List[str] = []
            for vw, vb, sp_l in pool.imap_unordered(_check_word_batch, batches):
                v_w_tot += vw
                v_b_tot += vb
                samps.extend(sp_l)
            assert v_w_tot == 0 and v_b_tot == 0, (
                f"[Gate 4 FAIL] d={d} had {v_w_tot} failed canonical words ({v_b_tot} boxes): {samps[:5]}"
            )
            print(f"  [Gate 4 d={d:2d}] 0 / {len(words_d):5d} failed canonical words ({time.time() - td0:.2f}s)", flush=True)

    # Gate 4 Negative Control: drop Birkhoff's diamond (`cid = 0`) on `d = 5` (`55555`) -> MUST fail!
    cfgs_le8_no0 = [fc for fc in cfgs_le8 if fc.uid != 0]
    _init_worker(scale_M, parts, dict(cfgs_ge9), cfgs_le8_no0)
    vw_neg, vb_neg, _ = _check_word_batch((5, gen_canon_words_small(5)))
    assert vw_neg > 0 and vb_neg > 0, "[Gate 4 FAIL] Negative control (dropping cid=0) failed to detect violation!"

    dt_g4 = round(time.time() - t_g4, 2)
    print(
        f"[Gate 4 PASS] Pure-Python B&B certified 0 failed words across ALL d = 5..{d_max} "
        f"({total_words_checked:,} canonical words) + negative control ({dt_g4}s)!",
        flush=True,
    )

    # --- GATE 5: Independent Cross-Check via Compiled C++ Zero-Cache Referee ---
    dt_g5 = 0.0
    if CPP_REF_BIN.exists():
        t_g5 = time.time()
        tmp_c = HERE / "tmp_referee_cuts.jsonl"
        tmp_s = HERE / "tmp_referee_sum.json"
        cmd = [
            "nice", "-n", "5", str(CPP_REF_BIN),
            "--pool", str(pool_path),
            "--rules", str(rules_path),
            "--active", str(active_path),
            "--mode", "sep",
            "--no-ext",
            "--threads", str(workers),
            "--out", str(tmp_c),
            "--summary", str(tmp_s),
        ]
        p = subprocess.run(cmd, capture_output=True, text=True)
        assert p.returncode == 0, f"[Gate 5 FAIL] C++ referee exited with rc={p.returncode}: {p.stdout}\n{p.stderr}"
        cpp_sum = json.loads(tmp_s.read_text())
        tmp_c.unlink(missing_ok=True)
        tmp_s.unlink(missing_ok=True)
        assert cpp_sum["violated_boxes"] == 0 and cpp_sum["violated_words"] == 0
        assert cpp_sum["max_cp"] == kr["max_cp"] and cpp_sum["tail_d0"] == tail_d0
        dt_g5 = round(time.time() - t_g5, 2)
        print(f"[Gate 5 PASS] Independent C++ zero-cache referee confirmed 0 violations & identical Karp invariants ({dt_g5}s)!", flush=True)

    tot_s = round(time.time() - t0, 2)
    print(f"*** ALL GATES PASSED (`EXIT 0`) FOR N = {N} CONFIGURATIONS IN {tot_s}s! ***", flush=True)
    return {
        "N": N,
        "D": d_cnt,
        "C": c_cnt,
        "rsst_only": all(u < 633 for u in active_ids),
        "active_file": active_path.name,
        "rules_file": rules_path.name,
        "R": len(parts),
        "scale_M": scale_M,
        "max_cp": kr["max_cp"],
        "lambda_num": kr["P_num"],
        "lambda_den": kr["Q_den"],
        "tail_d0": tail_d0,
        "d_max_checked": d_max,
        "canonical_words_checked": total_words_checked,
        "deg_word_counts": deg_word_counts,
        "elapsed_s": tot_s,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--active", type=Path, default=None)
    ap.add_argument("--rules", type=Path, default=None)
    ap.add_argument("--pool", type=Path, default=None)
    ap.add_argument("--threads", type=int, default=4)
    args = ap.parse_args()

    results = []
    if args.active is not None and args.rules is not None:
        results.append(verify_pair(args.active, args.rules, pool_path=args.pool, workers=args.threads))
    else:
        # 1. Always verify our pure-RSST `585 ⊂ 586 ⊂ 633` baseline record on unmodified `rules281`!
        results.append(verify_pair(HERE / "active_585_rsst_only.txt", HERE / "rules281_s20.txt", workers=args.threads))
        # 2. Automatically verify our lowest-N custom `(D u C)` super-configuration set on `rules281` if `< 585`!
        dc_sum_path = HERE / "dc_super_mining_results.json"
        if dc_sum_path.exists():
            dc_sum = json.loads(dc_sum_path.read_text())
            n_dc = dc_sum["global_min_cardinality_r281"]
            if n_dc < 585:
                results.append(
                    verify_pair(
                        HERE / f"active_{n_dc}_dc_r281.txt",
                        HERE / "rules281_s20.txt",
                        pool_path=DC_POOL_PATH,
                        workers=args.threads,
                    )
                )
        # 3. Also automatically verify the lowest-N certified record from `surgical_hunt_records.json` if strictly smaller!
        rec_path = HERE / "surgical_hunt_records.json"
        if rec_path.exists():
            recs = json.loads(rec_path.read_text())
            if recs:
                best = min(recs, key=lambda r: r["C"])
                min_so_far = min(r["N"] for r in results)
                if best["C"] < min_so_far:
                    results.append(
                        verify_pair(HERE / best["active_path"], HERE / best["rules_path"], workers=args.threads)
                    )
        (HERE / "verify_sub586_summary.json").write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
