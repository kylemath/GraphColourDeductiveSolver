#!/usr/bin/env python3
"""
collab_s5.py -- thin Python driver for the byte-level Step 5 engine (collab_s5engine.c).

Compact encodings (the "scratchpad" representation):
  graph   G* (planar cubic, n <= 256):  1 byte n + 3n adjacency bytes in rotation order      -> hex  (PCG.to_hex)
  state   M  (perfect matching):        1 bit per FACE of G* (= vertex of T): the 2-colouring c of V(T)
                                        with  e in M  <=>  the two faces at e have equal colour -> hex  (PCG.pm_to_code)
  move    A  (alternating cycle):       the face set S on one side of A (a bond), same bit layout;
                                        flipping A is   code(M ^ A) = code(M) XOR mask(S)        (PCG.bond_mask)
  engine  state:                        1 byte per vertex (matched slot / mate), no allocation in hot loops.

Everything here is self-contained (no imports from the legacy scripts).  Run this file for a self-test.
"""
from __future__ import annotations

import ctypes
import os
import subprocess
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
BUILD = os.path.join(HERE, "_collab_build")
SRC = os.path.join(HERE, "collab_s5engine.c")
LIB = os.path.join(BUILD, "libs5.dylib" if sys.platform == "darwin" else "libs5.so")
CLI = os.path.join(BUILD, "s5engine")
PLANTRI = ("/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/SolvingFrameworkPlan/"
           "docs/working/Census33/bin/plantri")
MAXN = 256
CLS_NAME = {0: "tait", 1: "n_odd-drop", 2: "phi-only", 3: "PHI-LOCAL-MIN(psi drops)", 4: "PSI-LOCAL-MIN",
            5: "undecided", 6: "PHI-LOCAL-MIN(psi undecided)"}


# ----------------------------------------------------------------------------- build + bindings
def build(force: bool = False) -> None:
    """Compile the engine with the system C compiler (no make / no lake)."""
    os.makedirs(BUILD, exist_ok=True)
    stale = (not os.path.exists(LIB) or not os.path.exists(CLI)
             or os.path.getmtime(SRC) > min(os.path.getmtime(LIB), os.path.getmtime(CLI)))
    if not (force or stale):
        return
    base = ["cc", "-O3", "-mcpu=native", "-Wall", "-Wextra"]
    for extra, target in ((["-fPIC", "-shared"], LIB), (["-DS5_MAIN"], CLI)):
        tmp = "%s.tmp.%d" % (target, os.getpid())
        cmd = base + extra + ["-o", tmp, SRC]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:  # -mcpu=native is not accepted everywhere
            cmd = [c for c in cmd if c != "-mcpu=native"]
            r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError("engine build failed:\n" + r.stderr)
        os.replace(tmp, target)  # atomic: processes already running the old binary are unaffected


class S5Result(ctypes.Structure):
    _fields_ = [("cls", ctypes.c_int), ("n_odd", ctypes.c_int), ("d_odd", ctypes.c_int), ("n_cyc", ctypes.c_int),
                ("wit_len", ctypes.c_int), ("wit_nodd", ctypes.c_int), ("nodes", ctypes.c_longlong),
                ("wit", ctypes.c_ubyte * MAXN)]


class S5Profile(ctypes.Structure):
    _fields_ = [("n_odd", ctypes.c_int), ("d_odd", ctypes.c_int), ("n_cyc", ctypes.c_int), ("complete", ctypes.c_int),
                ("n_cycles", ctypes.c_longlong), ("n_drop", ctypes.c_longlong), ("n_same", ctypes.c_longlong),
                ("n_up", ctypes.c_longlong), ("n_phi", ctypes.c_longlong), ("n_psi", ctypes.c_longlong),
                ("nodes", ctypes.c_longlong), ("min_len_drop", ctypes.c_int), ("min_len_phi", ctypes.c_int),
                ("best_nodd", ctypes.c_int)]


class S5Census(ctypes.Structure):
    _fields_ = [("n_pm", ctypes.c_longlong), ("n_tait", ctypes.c_longlong), ("n_odd_pm", ctypes.c_longlong),
                ("cls", ctypes.c_longlong * 8), ("nodd_hist", ctypes.c_longlong * 16),
                ("n_regB", ctypes.c_longlong), ("n_tight", ctypes.c_longlong), ("nodes_total", ctypes.c_longlong),
                ("nodes_max", ctypes.c_longlong), ("pm_nodes", ctypes.c_longlong), ("n_hits", ctypes.c_longlong),
                ("n_ham", ctypes.c_longlong), ("fail_slack", ctypes.c_longlong * 16),
                ("fail_nodd", ctypes.c_longlong * 8), ("rep_hist", ctypes.c_longlong * 16),
                ("rep_min", ctypes.c_longlong), ("rep_states", ctypes.c_longlong), ("truncated", ctypes.c_int)]


_lib = None


def lib():
    global _lib
    if _lib is None:
        build()
        _lib = ctypes.CDLL(LIB)
        _lib.s5_enum_pms.restype = ctypes.c_longlong
        assert _lib.s5_sizeof_result() == ctypes.sizeof(S5Result)
        assert _lib.s5_sizeof_profile() == ctypes.sizeof(S5Profile)
        assert _lib.s5_sizeof_census() == ctypes.sizeof(S5Census)
    return _lib


# ----------------------------------------------------------------------------- planar cubic graph
class PCG:
    """Planar cubic graph with rotation system: adj[u] = the 3 neighbours of u in cyclic order."""

    def __init__(self, adj, name: str = ""):
        self.n = len(adj)
        self.adj = [list(a) for a in adj]
        self.name = name
        self._faces = None
        self._dartface = None
        self._edges = None
        self._dist = None
        self.validate()

    def validate(self) -> None:
        """Reject anything that is not a simple cubic graph on an even number of vertices (the engine and the
        pure-python reference both assume simplicity: no loops, no parallel edges, symmetric adjacency)."""
        n = self.n
        if n < 4 or n % 2 or n > MAXN:
            raise ValueError("need an even number of vertices in [4, %d], got %d" % (MAXN, n))
        for u, a in enumerate(self.adj):
            if len(a) != 3 or len(set(a)) != 3 or u in a or any((not isinstance(v, int)) or v < 0 or v >= n for v in a):
                raise ValueError("vertex %d: not three distinct in-range neighbours: %r" % (u, a))
        for u, a in enumerate(self.adj):
            for v in a:
                if u not in self.adj[v]:
                    raise ValueError("adjacency not symmetric at edge (%d, %d)" % (u, v))

    # --- codecs
    def adj_bytes(self) -> bytes:
        return bytes(x for a in self.adj for x in a)

    def to_hex(self) -> str:
        return "%02x" % (self.n % 256) + self.adj_bytes().hex()

    @staticmethod
    def from_hex(h: str, name: str = "") -> "PCG":
        b = bytes.fromhex(h)
        n = b[0] or 256
        assert len(b) == 1 + 3 * n
        return PCG([list(b[1 + 3 * u: 4 + 3 * u]) for u in range(n)], name)

    @staticmethod
    def from_adj_hex(n: int, h: str, name: str = "") -> "PCG":
        b = bytes.fromhex(h)
        return PCG([list(b[3 * u: 3 * u + 3]) for u in range(n)], name)

    # --- structure
    @property
    def edges(self):
        if self._edges is None:
            self._edges = sorted({(min(u, v), max(u, v)) for u in range(self.n) for v in self.adj[u]})
        return self._edges

    def faces(self):
        """Faces from the rotation system. Raises if the rotation is not a planar embedding."""
        if self._faces is None:
            n, adj = self.n, self.adj
            slot = [{v: i for i, v in enumerate(adj[u])} for u in range(n)]
            dartface = {}
            faces = []
            for u in range(n):
                for i in range(3):
                    if (u, i) in dartface:
                        continue
                    f = []
                    a, k = u, i
                    while (a, k) not in dartface:
                        dartface[(a, k)] = len(faces)
                        f.append(a)
                        b = adj[a][k]
                        a, k = b, (slot[b][a] + 1) % 3
                    faces.append(f)
            if len(faces) != n // 2 + 2:
                raise ValueError("rotation system is not a planar embedding (faces=%d, expected %d)"
                                 % (len(faces), n // 2 + 2))
            self._faces, self._dartface = faces, dartface
        return self._faces

    def edge_faces(self, u: int, v: int):
        """The two faces on either side of edge uv."""
        self.faces()
        i = self.adj[u].index(v)
        j = self.adj[v].index(u)
        return self._dartface[(u, i)], self._dartface[(v, j)]

    def dist(self):
        if self._dist is None:
            D = []
            for s in range(self.n):
                d = [-1] * self.n
                d[s] = 0
                q = deque([s])
                while q:
                    u = q.popleft()
                    for v in self.adj[u]:
                        if d[v] < 0:
                            d[v] = d[u] + 1
                            q.append(v)
                D.append(d)
            self._dist = D
        return self._dist

    def primal_faces(self):
        """Triangles of the dual triangulation T (vertices of T = face indices of G*), one per vertex of G*."""
        self.faces()
        return [tuple(self._dartface[(u, i)] for i in range(3)) for u in range(self.n)]

    def class_report(self):
        """Membership data for the Step 5 class. in_class <=> planar, all faces >= 5, T simple with no separating
        triangle (G* cyclically 4-edge-connected). c5 <=> additionally no chordless 4-cycle in T (T 5-connected)."""
        try:
            faces = self.faces()
        except ValueError:
            return {"planar_rotation": False, "in_class": False}
        tri = self.primal_faces()
        simple = all(len(set(t)) == 3 for t in tri) and len({tuple(sorted(t)) for t in tri}) == len(tri)
        nbrs = {}
        for (a, b, c) in tri:
            for x, y in ((a, b), (b, c), (a, c)):
                nbrs.setdefault(x, set()).add(y)
                nbrs.setdefault(y, set()).add(x)
        simple = simple and all(len(nbrs[v]) == len(faces[v]) for v in range(len(faces)))
        minface = min(len(f) for f in faces)
        rep = {"planar_rotation": True, "n": self.n, "V_T": len(faces), "min_face": minface,
               "face_hist": {k: sum(1 for f in faces if len(f) == k) for k in sorted({len(f) for f in faces})},
               "T_simple": simple}
        if simple:
            mind, sep3, sep4 = tri_class(tri)
            rep.update({"T_min_degree": mind, "T_sep_triangle": sep3, "T_chordless_4cycle": sep4,
                        "cyclic_edge_conn_ge4": (not sep3) and mind >= 4,
                        "cyclic_edge_conn_ge5": (not sep3) and (not sep4) and mind >= 5,
                        "in_class": (not sep3) and mind >= 5})
        else:
            rep["in_class"] = False
        return rep

    @staticmethod
    def from_networkx(g, name: str = "") -> "PCG":
        """Planar cubic networkx graph -> PCG with a planar rotation system (vertices relabelled 0..n-1 in sorted order)."""
        import networkx as nx
        ok, emb = nx.check_planarity(g)
        if not ok:
            raise ValueError("graph is not planar")
        order = sorted(g.nodes())
        idx = {v: i for i, v in enumerate(order)}
        adj = [[idx[w] for w in emb.neighbors_cw_order(v)] for v in order]
        G = PCG(adj, name)
        G.faces()
        return G

    def to_txt(self) -> str:
        """Text record accepted by `s5engine --txt` (and by the other session's c_exhaustive_step5)."""
        nm = (self.name or "g").replace(" ", "_")
        return "%s %d\n%s\n" % (nm, self.n, "\n".join("%d %d %d" % tuple(a) for a in self.adj))

    def odd_face_mask(self) -> int:
        """Bit f set iff face f has odd length (= odd-degree vertex of the dual triangulation T)."""
        return sum(1 << f for f, cyc in enumerate(self.faces()) if len(cyc) & 1)

    # --- matchings <-> face 2-colourings (1 bit per face)
    def pm_to_code(self, mate) -> int:
        """Face 2-colouring c with (e in M <=> equal colours across e), normalised to c(face 0) = 0."""
        faces = self.faces()
        col = [-1] * len(faces)
        col[0] = 0
        q = deque([0])
        nb = [[] for _ in faces]
        for (u, v) in self.edges:
            f, g = self.edge_faces(u, v)
            same = 1 if mate[u] == v else 0
            nb[f].append((g, same))
            nb[g].append((f, same))
        while q:
            f = q.popleft()
            for g, same in nb[f]:
                want = col[f] if same else 1 - col[f]
                if col[g] < 0:
                    col[g] = want
                    q.append(g)
                elif col[g] != want:
                    raise ValueError("not a perfect matching of a plane graph")
        return sum(c << f for f, c in enumerate(col))

    def code_to_pm(self, code: int):
        mate = [-1] * self.n
        for (u, v) in self.edges:
            f, g = self.edge_faces(u, v)
            if ((code >> f) ^ (code >> g)) & 1 == 0:
                if mate[u] != -1 or mate[v] != -1:
                    raise ValueError("code has a monochromatic triangle")
                mate[u], mate[v] = v, u
        if -1 in mate:
            raise ValueError("code is not triangle-proper")
        return mate

    def code_hex(self, code: int) -> str:
        nf = self.n // 2 + 2
        return "%0*x" % ((nf + 3) // 4, code)

    def bond_mask(self, cycle) -> int:
        """Face mask of the side of the simple cycle `cycle` (vertex list) that does not contain face 0."""
        faces = self.faces()
        on = set()
        k = len(cycle)
        for t in range(k):
            a, b = cycle[t], cycle[(t + 1) % k]
            on.add((min(a, b), max(a, b)))
        nb = [[] for _ in faces]
        for (u, v) in self.edges:
            if (u, v) in on:
                continue
            f, g = self.edge_faces(u, v)
            nb[f].append(g)
            nb[g].append(f)
        seen = {0}
        q = deque([0])
        while q:
            f = q.popleft()
            for g in nb[f]:
                if g not in seen:
                    seen.add(g)
                    q.append(g)
        return sum(1 << f for f in range(len(faces)) if f not in seen)

    # --- engine calls
    def load(self) -> None:
        rc = lib().s5_set_graph(self.n, self.adj_bytes())
        if rc:
            raise ValueError("engine rejected graph %s (code %d)" % (self.name, rc))

    def analyze(self, mate, node_limit: int = 2_000_000_000):
        self.load()
        r = S5Result()
        rc = lib().s5_analyze(bytes(mate), ctypes.c_longlong(node_limit), ctypes.byref(r))
        if rc:
            raise ValueError("bad matching")
        return {"cls": r.cls, "n_odd": r.n_odd, "d_odd": r.d_odd, "n_cyc": r.n_cyc, "nodes": r.nodes,
                "wit": list(r.wit[: r.wit_len]), "wit_nodd": r.wit_nodd}

    def profile(self, mate, node_limit: int = 2_000_000_000, want_phi: bool = True, max_len: int = 0):
        self.load()
        p = S5Profile()
        rc = lib().s5_profile(bytes(mate), ctypes.c_longlong(node_limit), int(want_phi), int(max_len), ctypes.byref(p))
        if rc:
            raise ValueError("bad matching")
        return {k: getattr(p, k) for k, _ in S5Profile._fields_}

    def min_drop_len(self, mate, max_len: int = 0, node_limit: int = 2_000_000_000):
        self.load()
        nodes = ctypes.c_longlong(0)
        L = lib().s5_min_drop_len(bytes(mate), int(max_len), ctypes.c_longlong(node_limit), ctypes.byref(nodes))
        return L, nodes.value

    def potential(self, mate):
        self.load()
        out = (ctypes.c_int * 3)()
        if lib().s5_potential(bytes(mate), out):
            raise ValueError("bad matching")
        return tuple(out)

    def census(self, node_limit: int = 2_000_000_000, pm_cap: int = 0, stats: bool = True, hit_cap: int = 256,
               minrep: bool = False):
        """Exhaustive over ALL perfect matchings. minrep=True additionally counts, for every tight state
        (d_odd == n_odd), its n_odd-lowering alternating cycles (rep_min / rep_hist / minrep_state)."""
        self.load()
        c = S5Census()
        hb = (ctypes.c_ubyte * (hit_cap * (self.n + 1)))()
        hard = (ctypes.c_ubyte * self.n)()
        lib().s5_census(ctypes.c_longlong(node_limit), ctypes.c_longlong(pm_cap), 3 if minrep else (1 if stats else 0),
                        ctypes.byref(c), hb, hit_cap, hard)
        mr = (ctypes.c_ubyte * self.n)()
        lib().s5_last_minrep(mr)
        hits = []
        for h in range(min(c.n_hits, hit_cap)):
            rec = bytes(hb[h * (self.n + 1): (h + 1) * (self.n + 1)])
            hits.append((rec[0], list(rec[1:])))
        return {"n_pm": c.n_pm, "n_tait": c.n_tait, "n_odd_pm": c.n_odd_pm, "cls": list(c.cls),
                "nodd_hist": list(c.nodd_hist), "n_regB": c.n_regB, "n_tight": c.n_tight,
                "nodes_total": c.nodes_total, "nodes_max": c.nodes_max, "pm_nodes": c.pm_nodes,
                "n_hits": c.n_hits, "n_ham": c.n_ham, "fail_slack": list(c.fail_slack),
                "fail_nodd": list(c.fail_nodd), "rep_hist": list(c.rep_hist), "rep_min": c.rep_min,
                "rep_states": c.rep_states, "minrep_state": list(mr), "truncated": bool(c.truncated), "hits": hits,
                "hardest": list(hard)}

    def random_walk(self, mate, steps: int, max_len: int = 0, seed: int = 1):
        """Random walk on the perfect-matching polytope: `steps` random alternating-cycle flips (C speed)."""
        self.load()
        buf = (ctypes.c_ubyte * self.n)(*mate)
        done = lib().s5_random_walk(buf, int(steps), int(max_len), ctypes.c_ulonglong(seed))
        if done < 0:
            raise ValueError("bad matching")
        return list(buf), done

    def any_pm(self):
        """Some perfect matching (first one in the engine's enumeration order)."""
        return self._first_pm()

    def _first_pm(self):
        n, adj = self.n, self.adj
        mate = [-1] * n

        def rec():
            try:
                u = mate.index(-1)
            except ValueError:
                return True
            for v in adj[u]:
                if mate[v] == -1:
                    mate[u], mate[v] = v, u
                    ok = all(any(mate[x] == -1 for x in adj[w]) for w in adj[u] + adj[v] if mate[w] == -1)
                    if ok and rec():
                        return True
                    mate[u], mate[v] = -1, -1
            return False

        sys.setrecursionlimit(max(10000, sys.getrecursionlimit()))
        if not rec():
            raise ValueError("graph has no perfect matching")
        return mate

    def all_pms(self, cap: int = 2_000_000):
        self.load()
        buf = (ctypes.c_ubyte * (cap * self.n))()
        k = lib().s5_enum_pms(buf, ctypes.c_longlong(cap))
        if k > cap:
            raise OverflowError("more than %d perfect matchings" % cap)
        raw = bytes(buf[: k * self.n])
        return [list(raw[i * self.n: (i + 1) * self.n]) for i in range(k)]


# ----------------------------------------------------------------------------- triangulations
def orient_faces(faces):
    """Consistently orient the triangles of a closed orientable triangulated surface."""
    faces = [tuple(f) for f in faces]
    und = {}
    for fi, f in enumerate(faces):
        for k in range(3):
            a, b = f[k], f[(k + 1) % 3]
            und.setdefault((min(a, b), max(a, b)), []).append(fi)
    assert all(len(v) == 2 for v in und.values()), "every edge must lie in exactly two faces"
    out = [None] * len(faces)
    out[0] = faces[0]
    q = deque([0])
    while q:
        fi = q.popleft()
        a, b, c = out[fi]
        for (x, y) in ((a, b), (b, c), (c, a)):
            fs = und[(min(x, y), max(x, y))]
            gi = fs[0] if fs[1] == fi else fs[1]
            if out[gi] is None:
                z = next(w for w in faces[gi] if w != x and w != y)
                out[gi] = (y, x, z)
                q.append(gi)
    assert all(o is not None for o in out), "surface is disconnected"
    seen = set()
    for (a, b, c) in out:
        for d in ((a, b), (b, c), (c, a)):
            assert d not in seen, "surface is not orientable / not a manifold"
            seen.add(d)
    return out


def dual_of_triangulation(faces, name: str = "") -> PCG:
    """Planar cubic dual G* = T* (vertex i of G* = oriented triangle i), with its rotation system."""
    of = orient_faces(faces)
    where = {}
    for fi, (a, b, c) in enumerate(of):
        for d in ((a, b), (b, c), (c, a)):
            where[d] = fi
    adj = []
    for (a, b, c) in of:
        adj.append([where[(b, a)], where[(c, b)], where[(a, c)]])
    G = PCG(adj, name)
    G.tri_faces = of
    gf = G.faces()  # validates planarity (Euler)
    # face f of G* <-> primal vertex: the vertex common to all triangles around the face
    G.face_vertex = []
    for cyc in gf:
        common = set(of[cyc[0]])
        for t in cyc[1:]:
            common &= set(of[t])
        assert len(common) == 1
        G.face_vertex.append(next(iter(common)))
    G.vertex_face = {v: f for f, v in enumerate(G.face_vertex)}
    assert len(G.vertex_face) == len(gf)
    return G


def code_from_vertex_colouring(G: PCG, col) -> int:
    """Face-bit code of the 2-colouring col (dict/list over primal vertices), normalised to bit 0 = 0."""
    code = sum((col[v] & 1) << f for f, v in enumerate(G.face_vertex))
    if code & 1:
        code ^= (1 << len(G.face_vertex)) - 1
    return code


def barrel_polar_state(L: int, w: int = 5):
    """Barrel(L, w) with every ring monochromatic and colours alternating pole/ring/ring/.../pole."""
    G = dual_of_triangulation(barrel_faces(L, w), "barrel%d_w%d" % (L, w))
    col = {0: 0, 1: (L + 1) & 1}
    for r in range(L):
        for i in range(w):
            col[2 + w * r + i] = (r + 1) & 1
    return G, G.code_to_pm(code_from_vertex_colouring(G, col))


def tri_degrees(faces):
    deg = {}
    for f in faces:
        for v in f:
            deg[v] = deg.get(v, 0) + 1
    return deg


def tri_class(faces):
    """(min degree, has separating triangle, has chordless 4-cycle) of a simple triangulation of S^2."""
    nb = {}
    for (a, b, c) in faces:
        for x, y in ((a, b), (b, c), (a, c)):
            nb.setdefault(x, set()).add(y)
            nb.setdefault(y, set()).add(x)
    V = sorted(nb)
    mind = min(len(nb[v]) for v in V)
    fset = {tuple(sorted(f)) for f in faces}
    sep3 = False
    for a in V:
        for b in nb[a]:
            if b <= a:
                continue
            for c in nb[a] & nb[b]:
                if c > b and (a, b, c) not in fset:
                    sep3 = True
    sep4 = False
    for a in V:
        for c in V:
            if c <= a or c in nb[a]:
                continue
            com = sorted(nb[a] & nb[c])
            for i in range(len(com)):
                for j in range(i + 1, len(com)):
                    if com[j] not in nb[com[i]]:
                        sep4 = True
    return mind, sep3, sep4


def icosahedron_faces():
    phi = (1 + 5 ** 0.5) / 2
    pts = [(0, 1, phi), (0, -1, phi), (0, 1, -phi), (0, -1, -phi), (1, phi, 0), (-1, phi, 0), (1, -phi, 0),
           (-1, -phi, 0), (phi, 0, 1), (-phi, 0, 1), (phi, 0, -1), (-phi, 0, -1)]
    nb = [set() for _ in range(12)]
    for i in range(12):
        for j in range(i + 1, 12):
            if abs(sum((pts[i][k] - pts[j][k]) ** 2 for k in range(3)) - 4.0) < 1e-6:
                nb[i].add(j)
                nb[j].add(i)
    return [(i, j, k) for i in range(12) for j in nb[i] if j > i for k in (nb[i] & nb[j]) if k > j]


def barrel_faces(L: int, w: int = 5):
    """Two poles + L concentric w-rings; ring vertices of the middle rings have degree 6 (legacy Barrel(L) at w=5)."""
    assert L >= 2
    R = [[2 + w * r + i for i in range(w)] for r in range(L)]
    faces = []
    for i in range(w):
        ip = (i + 1) % w
        faces.append((0, R[0][i], R[0][ip]))
        faces.append((1, R[-1][i], R[-1][ip]))
    for r in range(L - 1):
        for i in range(w):
            ip, im = (i + 1) % w, (i - 1) % w
            if r % 2 == 0:
                faces.append((R[r][i], R[r][ip], R[r + 1][i]))
                faces.append((R[r][i], R[r + 1][im], R[r + 1][i]))
            else:
                faces.append((R[r][i], R[r][ip], R[r + 1][ip]))
                faces.append((R[r][i], R[r + 1][i], R[r + 1][ip]))
    return faces


# ----------------------------------------------------------------------------- loaders
def parse_plantri_ascii(line: str, name: str = "") -> PCG:
    """One line of `plantri -a -d` output: 'n abc,adf,...' (cubic dual with rotation)."""
    n, lists = line.split()
    adj = [[ord(ch) - 97 for ch in w] for w in lists.split(",")]
    assert len(adj) == int(n)
    return PCG(adj, name)


def read_planar_code(data: bytes):
    """Yield adjacency lists (rotation order) from a planar_code byte string."""
    i = 0
    if data[:2] == b">>":
        i = data.index(b"<<") + 2
    while i < len(data):
        n = data[i]
        i += 1
        adj = []
        for _ in range(n):
            nb = []
            while data[i] != 0:
                nb.append(data[i] - 1)
                i += 1
            i += 1
            adj.append(nb)
        yield adj


def plantri_duals(nv: int, opts=("-m5", "-c4"), res_mod=None):
    """Cubic duals of all plantri triangulations on nv vertices (uses the plantri already on this machine)."""
    cmd = [PLANTRI, *opts, "-d", str(nv)]
    if res_mod:
        cmd.append("%d/%d" % res_mod)
    data = subprocess.run(cmd, capture_output=True, check=True).stdout
    for k, adj in enumerate(read_planar_code(data)):
        yield PCG(adj, "p%d#%d" % (nv, k + 1))


def census_cli(graphs, extra_args=(), timeout=None):
    """Exhaustive census of a list of PCGs through the CLI (one process, single thread). Returns stdout lines."""
    build()
    data = "".join(G.to_txt() for G in graphs)
    r = subprocess.run(["nice", "-n", "10", CLI, "--txt", "--stats", *extra_args], input=data, capture_output=True,
                       text=True, timeout=timeout)
    return r.stdout.splitlines()


def parse_summary(lines):
    """Dict of the key=value fields of the SUMMARY line of a census_cli / s5engine run."""
    for ln in lines:
        if ln.startswith("SUMMARY"):
            return {k: (float(v) if "." in v else int(v)) if v.lstrip("-").replace(".", "").isdigit() else v
                    for k, v in (kv.split("=", 1) for kv in ln.split()[1:] if "=" in kv)}
    return {}


def parse_hits(lines):
    """[(graph_index, cls, PCG, mate)] from the HIT lines of a census run."""
    out = []
    for ln in lines:
        if ln.startswith("HIT"):
            d = dict(x.split("=") for x in ln.split()[1:])
            n = int(d["n"])
            out.append((int(d["g"]), int(d["cls"]), PCG.from_adj_hex(n, d["adj"]), list(bytes.fromhex(d["mate"]))))
    return out


# ----------------------------------------------------------------------------- slow independent reference
def ref_cycles(G: PCG, mate):
    seen = [False] * G.n
    out = []
    for s in range(G.n):
        if seen[s]:
            continue
        cyc, prev, cur = [], -1, s
        while not seen[cur]:
            seen[cur] = True
            cyc.append(cur)
            nxt = [x for x in G.adj[cur] if x != mate[cur] and x != prev]
            prev, cur = cur, nxt[0]
        out.append(cyc)
    return out


def ref_potential(G: PCG, mate):
    D = G.dist()
    cycs = ref_cycles(G, mate)
    odd = [c for c in cycs if len(c) & 1]
    d = 0
    for i, c in enumerate(odd):
        d += min(D[u][v] for u in c for j, c2 in enumerate(odd) if j != i for v in c2)
    return (len(odd), d, len(cycs))


def ref_all_pms(G: PCG):
    n, adj = G.n, G.adj
    mate = [-1] * n
    out = []

    def rec():
        try:
            u = mate.index(-1)
        except ValueError:
            out.append(list(mate))
            return
        for v in adj[u]:
            if mate[v] == -1:
                mate[u], mate[v] = v, u
                rec()
                mate[u], mate[v] = -1, -1

    rec()
    return out


def ref_adjacent(m1, m2) -> bool:
    """True iff m1 ^ m2 is a single alternating cycle (polytope adjacency)."""
    diff = [u for u in range(len(m1)) if m1[u] != m2[u]]
    if not diff:
        return False
    cur, cnt = diff[0], 0
    while True:
        cnt += 2
        cur = m2[m1[cur]]
        if cur == diff[0]:
            break
    return cnt == len(diff)


def ref_classify_all(G: PCG):
    """Classification of every perfect matching by brute-force pairwise polytope adjacency (independent method)."""
    pms = ref_all_pms(G)
    pot = [ref_potential(G, m) for m in pms]
    res = []
    for i, m in enumerate(pms):
        if pot[i][0] == 0:
            res.append(0)
            continue
        drop = phi = psi = False
        for j, m2 in enumerate(pms):
            if j == i or pot[j] >= pot[i]:
                continue
            if not ref_adjacent(m, m2):
                continue
            if pot[j][0] < pot[i][0]:
                drop = True
                break
            if pot[j][:2] < pot[i][:2]:
                phi = True
            else:
                psi = True
        res.append(1 if drop else 2 if phi else 3 if psi else 4)
    return pms, pot, res


def ref_alt_cycles(G: PCG, mate):
    """All simple M-alternating cycles as vertex lists, each exactly once (python DFS, slow)."""
    n, adj = G.n, G.adj
    out = []
    for s in range(n):
        path = [s, mate[s]]
        if mate[s] < s:
            continue
        used = {s, mate[s]}

        def rec(cur):
            for nb in adj[cur]:
                if nb == mate[cur]:
                    continue
                if nb == s:
                    if len(path) >= 4:
                        out.append(list(path))
                    continue
                if nb in used or nb < s:
                    continue
                m = mate[nb]
                if m in used or m < s:
                    continue
                used.add(nb)
                used.add(m)
                path.append(nb)
                path.append(m)
                rec(m)
                path.pop()
                path.pop()
                used.discard(nb)
                used.discard(m)

        rec(mate[s])
    return out


def flip(mate, cycle):
    """M ^ A for an alternating cycle given as [s, mate[s], x, mate[x], ...]."""
    m2 = list(mate)
    k = len(cycle)
    for t in range(1, k, 2):
        a, b = cycle[t], cycle[(t + 1) % k]
        m2[a], m2[b] = b, a
    return m2


# ----------------------------------------------------------------------------- self-test
def _selftest() -> int:
    import random
    import time
    t0 = time.time()
    build()
    ok = True
    suite = [dual_of_triangulation(icosahedron_faces(), "dodecahedron"),
             dual_of_triangulation(barrel_faces(2), "barrel2"),
             dual_of_triangulation(barrel_faces(3), "barrel3")]
    if os.path.exists(PLANTRI):
        for nv in (14, 15, 16, 17):
            suite += list(plantri_duals(nv))[:3]
        suite += list(plantri_duals(8, opts=()))[:6] + list(plantri_duals(9, opts=()))[:6]
    rng = random.Random(1)
    for G in suite:
        pms, pot, cls_ref = ref_classify_all(G)
        cen = G.census()
        eng_pms = G.all_pms()
        same_set = sorted(map(tuple, pms)) == sorted(map(tuple, eng_pms))
        cls_eng = [G.analyze(m)["cls"] for m in pms]
        pot_eng = [G.potential(m) for m in pms]
        hist = [cls_ref.count(k) for k in range(5)]
        good = (same_set and cls_eng == cls_ref and pot_eng == pot and cen["n_pm"] == len(pms)
                and cen["cls"][1:5] == hist[1:5] and cen["n_tait"] == hist[0])
        # profile vs python DFS, and the 1-bit-per-face code / XOR-flip identity, on a few odd states
        odd_idx = [i for i, p in enumerate(pot) if p[0] > 0]
        rng.shuffle(odd_idx)
        for i in odd_idx[:4]:
            m = pms[i]
            oddv = {v for c in ref_cycles(G, m) if len(c) & 1 for v in c}
            cyc = [c for c in ref_alt_cycles(G, m) if oddv & set(c)]
            drops = sum(1 for c in cyc if ref_potential(G, flip(m, c))[0] < pot[i][0])
            pr = G.profile(m)
            good &= (pr["n_cycles"] == len(cyc) and pr["n_drop"] == drops and pr["complete"] == 1)
            code = G.pm_to_code(m)
            good &= (G.code_to_pm(code) == m)
            for c in cyc[:5]:
                S = G.bond_mask(c)
                c2 = code ^ S
                if c2 & 1:
                    c2 ^= (1 << (G.n // 2 + 2)) - 1
                good &= (c2 == G.pm_to_code(flip(m, c)))
        print("  %-14s n=%3d pm=%5d tait=%4d cls[1..4]=%s  engine==reference: %s"
              % (G.name, G.n, len(pms), hist[0], hist[1:5], "OK" if good else "MISMATCH"))
        ok &= good
    print("self-test %s in %.1fs" % ("PASSED" if ok else "FAILED", time.time() - t0))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(_selftest())
