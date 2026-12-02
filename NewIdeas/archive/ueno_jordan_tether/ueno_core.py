#!/usr/bin/env python3
"""
Self-contained, zero-legacy-dependency core primitives and litmus benchmark zoo for
Moonshot 1 Lemma 3 (`NewIdeas/ueno_jordan_tether/`).

Includes:
  - Triangulation & connectivity primitives (`triang_from_faces`, `get_vertex_cycle`,
    `get_oriented_link`, `splice_clean_sphere`, `tube_T`, `is_kappa5`, `find_nontrivial_5cuts`)
  - All 9 deterministic benchmarks (0 pickles!):
      Errera (V=17), HB_L5 (V=27), T37 (V=37, k=4), T52 (V=52, k=5, T_flip4 DUAL-TAIT witness),
      V71_I6C (V=71, I6C), T67 (V=67, S01=0/20), T77 (V=77, S_safe(0)=0/16),
      Ring_d7_5r (V=87, CLEAN_I6C), Fisk_Torus (V=33, g=1, chi=5)
  - Ueno schedule, canonicalization, R_+ raw step, 1-step trap check `is_in_X1`
  - Hemisphere & four-pocket split (Theorems 15A, 19B), Theorem 17B uniform-half path &
    Steiner-anchored `S_cert`, Theorem 20C zero-depth spin-wall certificate `(S_{K01}, S_{K23})`,
    Theorem 22A unified spin-component tree `spin_tree_22a`, Theorem 22D/22E zero-depth Jordan
    12-lock wall `pocket_lock_wall_22d` & `make_closed_c1_pocket_20_solver` (zero Dvar, zero MD cap),
    Theorem 25B 1-shot pure-CNF `make_oneshot_c1_pocket_20_solver`, Theorem 27B Dual-Tait & zero-depth
    Steiner `I_alpha` primitives (`ialpha_involution`, `ia_cut_steiner`, `build_dual_disk`,
    `dual_tait_gamma_arc`), and fast `Dvar`-connectedness + lazy lock CaDiCaL solver for closed
    TRUE Ueno 20-cycles.
"""
from __future__ import annotations
from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
import math
import multiprocessing as mp
import time
from pysat.solvers import Solver

POS_C4 = {0: 0, 3: 1, 1: 2, 2: 3}
SIGMA_FWD = {0: 3, 3: 1, 1: 2, 2: 0}
SIGMA_INV = {3: 0, 1: 3, 2: 1, 0: 2}


# =============================================================================
# 1. TRIANGULATION & CONNECTIVITY PRIMITIVES
# =============================================================================

def triang_from_faces(nV: int, faces: list[tuple[int, int, int]], name: str) -> dict:
    fset = sorted({tuple(sorted(f)) for f in faces})
    edges = sorted({(a, b) for (u, v, w) in fset for (a, b) in ((u, v), (v, w), (u, w))})
    adj = [set() for _ in range(nV)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return {"name": name, "V": nV, "E": len(edges), "F": len(fset), "faces": fset, "edges": edges, "adj": adj}


def get_vertex_cycle(T: dict, v: int) -> list[int]:
    lk = defaultdict(list)
    for f in T["faces"]:
        if v in f:
            x, y = [u for u in f if u != v]
            lk[x].append(y)
            lk[y].append(x)
    p = [next(iter(lk))]
    p.append(lk[p[0]][0])
    while len(p) < len(lk):
        p.append(next(x for x in lk[p[-1]] if x != p[-2]))
    return p


def get_oriented_link(T: dict, v: int) -> tuple[list[int], list[int]]:
    fs = T["faces"]
    e2f = defaultdict(list)
    for fi, (a, b, c) in enumerate(fs):
        for u, w in ((a, b), (b, c), (c, a)):
            e2f[(u, w) if u < w else (w, u)].append(fi)
    sign = [0] * len(fs)
    sign[0] = 1
    q = deque([0])
    while q:
        fi = q.popleft()
        a, b, c = fs[fi]
        ori = (a, b, c) if sign[fi] == 1 else (a, c, b)
        for u, w in ((ori[0], ori[1]), (ori[1], ori[2]), (ori[2], ori[0])):
            for fj in e2f[(u, w) if u < w else (w, u)]:
                if sign[fj] == 0:
                    x, y, z = fs[fj]
                    has_rev = (w, u) in ((x, y), (y, z), (z, x))
                    sign[fj] = 1 if has_rev else -1
                    q.append(fj)
    nxt_v = {}
    for fi, (a, b, c) in enumerate(fs):
        if v in (a, b, c):
            ori = (a, b, c) if sign[fi] == 1 else (a, c, b)
            idx = ori.index(v)
            nxt_v[ori[(idx + 1) % 3]] = ori[(idx + 2) % 3]
    cyc = [min(nxt_v)]
    while len(cyc) < len(nxt_v):
        cyc.append(nxt_v[cyc[-1]])
    return cyc, sign


def splice_clean_sphere(T1: dict, v1: int, T2: dict, v2: int, rot: int = 0, name: str = "splice") -> dict:
    c1, s1 = get_oriented_link(T1, v1)
    c2, s2 = get_oriented_link(T2, v2)
    c2r = list(reversed(c2))
    c2r = c2r[rot:] + c2r[:rot]
    u1 = [x for x in range(T1["V"]) if x != v1]
    m1 = {x: i for i, x in enumerate(u1)}
    m2 = {b: m1[a] for a, b in zip(c1, c2r)}
    nv = len(u1)
    for x in range(T2["V"]):
        if x != v2 and x not in m2:
            m2[x] = nv
            nv += 1
    nf = []
    for fi, (a, b, c) in enumerate(T1["faces"]):
        if v1 not in (a, b, c):
            tri = (a, b, c) if s1[fi] == 1 else (a, c, b)
            nf.append((m1[tri[0]], m1[tri[1]], m1[tri[2]]))
    for fi, (a, b, c) in enumerate(T2["faces"]):
        if v2 not in (a, b, c):
            tri = (a, b, c) if s2[fi] == 1 else (a, c, b)
            nf.append((m2[tri[0]], m2[tri[1]], m2[tri[2]]))
    return triang_from_faces(nv, nf, name)


def tube_T(widths: list[int], words: list[str], name: str = "tube") -> dict:
    L = len(widths)
    R, nxt = [], 2
    for w in widths:
        R.append(list(range(nxt, nxt + w)))
        nxt += w
    faces = []
    for i in range(widths[0]):
        faces.append((0, R[0][i], R[0][(i + 1) % widths[0]]))
    for i in range(widths[-1]):
        faces.append((1, R[-1][i], R[-1][(i + 1) % widths[-1]]))
    for r in range(L - 1):
        a, b = widths[r], widths[r + 1]
        word = words[r]
        assert word.count("U") == a and word.count("D") == b and len(word) == a + b
        i = j = 0
        for ch in word:
            if ch == "U":
                faces.append((R[r][i % a], R[r][(i + 1) % a], R[r + 1][j % b]))
                i += 1
            else:
                faces.append((R[r + 1][j % b], R[r + 1][(j + 1) % b], R[r][i % a]))
                j += 1
    return triang_from_faces(nxt, faces, name)


def is_kappa5(T: dict) -> bool:
    """Exact max-flow check (unit vertex capacities) for vertex-connectivity kappa(T) >= 5."""
    V = T["V"]
    adj = T["adj"]
    if min(len(a) for a in adj) < 5:
        return False
    # Vertex-disjoint paths s -> t via standard node-splitting BFS augmenting paths (Ford-Fulkerson, cap=1)
    def has_5_vdisjoint(s: int, t: int) -> bool:
        if t in adj[s]:
            return True
        # Split each v into v_in = 2*v, v_out = 2*v + 1; source = s_out, sink = t_in
        N = 2 * V
        cap = [defaultdict(int) for _ in range(N)]
        for v in range(V):
            cap[2 * v][2 * v + 1] = 1
            for w in adj[v]:
                cap[2 * v + 1][2 * w] = 1
        src, snk = 2 * s + 1, 2 * t
        flow = 0
        while flow < 5:
            par = {src: -1}
            q = deque([src])
            while q and snk not in par:
                x = q.popleft()
                for y, c in cap[x].items():
                    if c > 0 and y not in par:
                        par[y] = x
                        q.append(y)
            if snk not in par:
                return False
            cur = snk
            while cur != src:
                p = par[cur]
                cap[p][cur] -= 1
                cap[cur][p] += 1
                cur = p
            flow += 1
        return True

    # Fix 5 vertices {0} U N_5(0): every non-adjacent pair needs 5 vertex-disjoint paths; checking all pairs from a 5-vertex seed suffices!
    seeds = [0] + sorted(adj[0])[:4]
    for s in seeds:
        for t in range(V):
            if t != s and t not in adj[s]:
                if not has_5_vdisjoint(s, t):
                    return False
    return True


def find_nontrivial_5cuts(T: dict) -> list[tuple[int, ...]]:
    """Find all separating 5-cycles whose two sides both have >= 2 vertices (assuming kappa(T) = 5)."""
    V = T["V"]
    adj = T["adj"]
    found = set()
    for a in range(V):
        for b in adj[a]:
            if b <= a:
                continue
            for c in adj[b]:
                if c <= a or c == a or c in adj[a]:
                    continue
                for d in adj[c]:
                    if d <= a or d in (a, b) or d in adj[a] or d in adj[b]:
                        continue
                    for e in adj[d] & adj[a]:
                        if e <= a or e in (a, b, c, d) or e in adj[b] or e in adj[c]:
                            continue
                        cyc = frozenset((a, b, c, d, e))
                        if cyc in found:
                            continue
                        rem = set(range(V)) - cyc
                        st = next(iter(rem))
                        vis = {st}
                        q = deque([st])
                        while q:
                            x = q.popleft()
                            for y in adj[x]:
                                if y in rem and y not in vis:
                                    vis.add(y)
                                    q.append(y)
                        if 2 <= len(vis) <= len(rem) - 2:
                            found.add(cyc)
    return sorted(tuple(sorted(c)) for c in found)


# =============================================================================
# 2. DETERMINISTIC LITMUS BENCHMARK ZOO (7 GRAPHS, ZERO PICKLES)
# =============================================================================

def build_errera() -> dict:
    A, B, C = [2, 3, 4, 5, 6], [7, 8, 9, 10, 11], [12, 13, 14, 15, 16]
    faces = []
    for i in range(5):
        ip, im = (i + 1) % 5, (i - 1) % 5
        faces += [
            (0, A[i], A[ip]), (A[i], A[ip], B[i]), (A[i], B[im], B[i]),
            (B[im], B[i], C[i]), (B[i], C[i], C[ip]), (1, C[i], C[ip]),
        ]
    return triang_from_faces(17, faces, "Errera")


def build_hb_l5() -> dict:
    n_rings = 5
    R = [[2 + 5 * r + i for i in range(5)] for r in range(n_rings)]
    faces = []
    for i in range(5):
        ip = (i + 1) % 5
        faces += [(0, R[0][i], R[0][ip]), (1, R[-1][i], R[-1][ip])]
    for r in range(n_rings - 1):
        for i in range(5):
            ip, im = (i + 1) % 5, (i - 1) % 5
            faces += [(R[r][i], R[r][ip], R[r + 1][i]), (R[r][i], R[r + 1][im], R[r + 1][i])]
    return triang_from_faces(2 + 5 * n_rings, faces, "HB_L5")


def build_v71_i6c() -> dict:
    err = build_errera()
    z62 = tube_T([5] + [10] * 5 + [5], ["UDD" * 5] + ["UDUD" * 5] * 4 + ["UUD" * 5], "Z5_62")
    d = [-1] * z62["V"]
    d[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for w in z62["adj"][u]:
            if d[w] == -1:
                d[w] = d[u] + 1
                q.append(w)
    vd = next(v for v in range(z62["V"]) if len(z62["adj"][v]) == 6 and d[v] == max(d) // 2)
    c1, c2 = get_vertex_cycle(err, 8), get_vertex_cycle(z62, vd)
    u1 = [x for x in range(err["V"]) if x != 8]
    m1 = {x: i for i, x in enumerate(u1)}
    m2 = {b: m1[a] for a, b in zip(c1, c2)}
    nv = len(u1)
    for x in range(z62["V"]):
        if x != vd and x not in m2:
            m2[x] = nv
            nv += 1
    nf = [(m1[a], m1[b], m1[c]) for a, b, c in err["faces"] if 8 not in (a, b, c)] + [
        (m2[a], m2[b], m2[c]) for a, b, c in z62["faces"] if vd not in (a, b, c)
    ]
    return triang_from_faces(nv, nf, "V71_I6C")


# Explicit zero-solver-needed initial coloring on V71_I6C (v0 = 0, cyc = V71_DEEP25_CYC) generating a closed
# period-20 TRUE_Ueno cycle with max_dist_in_Et = 25 > 18 (refuting L1, L4, P-EO, FSE-1, and L3(b), while
# satisfying Theorems 5-20C, 22A-D, L1-3, FSE-2, L2, L3(a), F23, K4, K_frozen = [1], and Eye = [1]).
V71_DEEP25_CYC = [2, 3, 4, 5, 6]
V71_DEEP25_RAW0 = [
    -1, 3, 0, 1, 0, 2, 3, 3, 3, 1, 2, 1, 0, 1, 2, 0, 2, 2, 1, 0, 1, 3, 0, 3,
    2, 3, 2, 0, 2, 1, 2, 3, 0, 1, 3, 1, 0, 3, 0, 1, 2, 0, 2, 3, 2, 1, 2, 0,
    2, 1, 0, 1, 0, 3, 1, 2, 0, 3, 2, 3, 2, 1, 2, 3, 1, 2, 1, 0, 3, 0, 3,
]


def build_t37() -> dict:
    r1 = tube_T([5, 15, 5], ["UDDD" * 5, "UUUD" * 5], "Ring_d7_1r")
    return splice_clean_sphere(r1, 1, build_errera(), 0, 0, "T37_Ring_d7_1r_#_Err")


def build_t52() -> dict:
    r2 = tube_T([5, 15, 15, 5], ["UDDD" * 5, "UD" * 15, "UUUD" * 5], "Ring_d7_2r")
    return splice_clean_sphere(r2, 1, build_errera(), 0, 0, "T52_Ring_d7_2r_#_Err")


def build_t67() -> dict:
    r3 = tube_T([5, 15, 15, 15, 5], ["UDDD" * 5, "UD" * 15, "UD" * 15, "UUUD" * 5], "Ring_d7_3r")
    return splice_clean_sphere(r3, 1, build_errera(), 0, 0, "T67_Ring_d7_3r_#_Err")


def build_t77() -> dict:
    r2 = tube_T([5, 15, 15, 5], ["UDDD" * 5, "UD" * 15, "UUUD" * 5], "Ring_d7_2r")
    return splice_clean_sphere(r2, 1, r2, 0, 0, "T77_Ring_d7_2r_#_2r")


def build_ring_d7_5r() -> dict:
    return tube_T([5, 15, 15, 15, 15, 15, 5], ["UDDD" * 5] + ["UD" * 15] * 4 + ["UUUD" * 5], "Ring_d7_5r")


def build_fisk_torus() -> tuple[dict, int]:
    """Clean 5-chromatic Fisk torus triangulation (V=33, F=66, chi=0) + deg-5 pole v0."""
    k7 = [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)] + [(i, (i + 3) % 7, (i + 2) % 7) for i in range(7)]
    f8 = [f for f in k7 if set(f) not in ({0, 1, 3}, {0, 3, 2})] + [(7, 0, 1), (7, 1, 3), (7, 3, 2), (7, 2, 0)]
    mid, nv = {}, 8
    def gm(u, w):
        nonlocal nv
        k = (min(u, w), max(u, w))
        if k not in mid:
            mid[k] = nv
            nv += 1
        return mid[k]
    fs = []
    for a, b, c in f8:
        if 1 in (a, b, c) and 2 in (a, b, c):
            x = next(u for u in (a, b, c) if u not in (1, 2))
            m1, m2, z = gm(1, x), gm(2, x), nv
            nv += 1
            fs += [(1, 2, z), (1, z, m1), (2, m2, z), (z, m2, m1), (x, m1, m2)]
        else:
            ab, bc, ca = gm(a, b), gm(b, c), gm(c, a)
            fs += [(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)]
    Ttmp = triang_from_faces(nv, fs, "tmp")
    z0 = next(v for v in range(nv) if len(Ttmp["adj"][v]) == 4 and 1 in Ttmp["adj"][v] and 2 in Ttmp["adj"][v])
    m1 = next(v for v in Ttmp["adj"][z0] if v != 2 and 1 in Ttmp["adj"][v])
    m2 = next(v for v in Ttmp["adj"][z0] if v != 1 and 2 in Ttmp["adj"][v])
    fs1 = [f for f in fs if not (1 in f and z0 in f)] + [(1, 2, m1), (2, z0, m1)]
    x_v = next(u for f in [f for f in fs1 if m1 in f and m2 in f] for u in f if u not in (m1, m2, z0))
    fs2 = [f for f in fs1 if not (m1 in f and m2 in f)] + [(m1, z0, x_v), (m2, z0, x_v)]
    return triang_from_faces(nv, fs2, "Fisk_Torus_5chrom"), m2


# =============================================================================
# 3. UENO DYNAMICS, HEMISPHERE/POCKET TREE, & CERTIFICATES (THMS 15–20)
# =============================================================================

def ueno_schedule(L: int = 20):
    bcols, swaps = [], []
    cur = [0, 1, 0, 2, 3]
    rot = 1
    for _ in range(L):
        bcols.append(tuple(cur))
        i0, i1, i2, i3, i4 = (rot - 1) % 5, rot % 5, (rot + 1) % 5, (rot + 2) % 5, (rot + 3) % 5
        ac, bc = cur[i2], cur[i4]
        swaps.append((i0, i1, i2, i3, i4, ac, bc))
        nxt = list(cur)
        nxt[i2] = bc
        cur = nxt
        rot = (rot + 2) % 5
    return bcols, swaps


def cr_for_rot(cyc: list[int], rot: int) -> tuple[int, int, int, int, int]:
    return tuple(cyc[(rot - 1 + j) % 5] for j in range(5))


def classify_boundary_sector(T: dict, v0: int, cyc: list[int], raw: list[int]):
    """Return (sector, rot, can, perm) mapping (u_{rot-1}..u_{rot+3}) -> (0, 1, 0, 2, 3)."""
    bc = [raw[u] for u in cyc]
    if len(set(bc)) <= 3:
        return "3_COLOR_SECTOR", -1, None, None
    rep = next(c for c in set(bc) if bc.count(c) == 2)
    idxs = [i for i, c in enumerate(bc) if c == rep]
    rot = (idxs[0] + 1) % 5 if (idxs[0] + 2) % 5 == idxs[1] else (idxs[1] + 1) % 5
    u0, u1, u2, u3, u4 = cr_for_rot(cyc, rot)
    perm = {raw[u0]: 0, raw[u1]: 1, raw[u3]: 2, raw[u4]: 3}
    can = [-1 if v == v0 else perm[raw[v]] for v in range(T["V"])]
    return "4_COLOR_SECTOR", rot, can, perm


def kempe_comp(adj: list[set[int]], v0: int, col: list[int], seeds, pair: tuple[int, int]) -> set[int]:
    if isinstance(seeds, int):
        seeds = [seeds]
    vis = set(seeds)
    q = deque(seeds)
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y != v0 and y not in vis and col[y] in pair:
                vis.add(y)
                q.append(y)
    return vis


def is_in_X1(T: dict, v0: int, u5: tuple[int, ...], can: list[int]) -> bool:
    u0, u1, u2, u3, u4 = u5
    adj = T["adj"]
    return (u3 in kempe_comp(adj, v0, can, u1, (1, 2))) and (u4 in kempe_comp(adj, v0, can, u1, (1, 3)))


def ueno_step_plus_raw(T: dict, v0: int, cyc: list[int], raw: list[int]) -> list[int] | None:
    sec, rot, can, _ = classify_boundary_sector(T, v0, cyc, raw)
    if sec != "4_COLOR_SECTOR":
        return None
    u5 = cr_for_rot(cyc, rot)
    if not is_in_X1(T, v0, u5, can):
        return None
    u2, u4 = u5[2], u5[4]
    a_c, b_c = raw[u2], raw[u4]
    Et = kempe_comp(T["adj"], v0, raw, u2, (a_c, b_c))
    if u5[0] in Et or u4 in Et:
        return None
    return [-1 if v == v0 else ((b_c if raw[v] == a_c else a_c) if v in Et else raw[v]) for v in range(T["V"])]


def hemisphere_and_pockets(T: dict, v0: int, u5: tuple[int, ...], can: list[int]) -> dict:
    """Exact Theorem 15A / 19B hemisphere and four-pocket decomposition."""
    V = T["V"]
    adj = T["adj"]
    u0, u1, u2, u3, u4 = u5
    K01 = kempe_comp(adj, v0, can, u1, (0, 1))
    K23 = kempe_comp(adj, v0, can, u3, (2, 3))
    W0 = {v0}
    q = deque([v0])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in K23 and y not in W0:
                W0.add(y)
                q.append(y)
    L = W0 - {v0}
    R = set(range(V)) - W0
    AL = {v for v in L if can[v] in (0, 1)} - K01
    BL = {v for v in L if can[v] in (2, 3)}
    AR = {v for v in R if can[v] in (0, 1)}
    BR = {v for v in R if can[v] in (2, 3)} - K23
    F01 = {x for x in K01 if any(y in K23 for y in adj[x])}
    F23 = {y for y in K23 if any(x in K01 for x in adj[y])}
    rem = set(range(V)) - {v0} - K01 - K23
    comps, cid, vis = [], {}, set()
    for v in sorted(rem):
        if v in vis:
            continue
        sp = can[v] in (2, 3)
        C = {v}
        vis.add(v)
        q = deque([v])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y in rem and y not in vis and (can[y] in (2, 3)) == sp:
                    vis.add(y)
                    C.add(y)
                    q.append(y)
        idx = len(comps)
        comps.append(C)
        for x in C:
            cid[x] = idx
    return {
        "K01": K01, "K23": K23, "W0": W0, "L": L, "R": R,
        "AL": AL, "BL": BL, "AR": AR, "BR": BR, "F01": F01, "F23": F23,
        "comps": comps, "cid": cid, "V_int": rem,
    }


def steiner_anchored_spin_cert(T: dict, v0: int, cyc: list[int], raw: list[int]) -> tuple[bool, set[int]]:
    """Theorem 17B exact uniform-half switching path test + sound Steiner-anchored S_cert."""
    sec, rot, can, _ = classify_boundary_sector(T, v0, cyc, raw)
    assert sec == "4_COLOR_SECTOR"
    u5 = cr_for_rot(cyc, rot)
    u0, u1, u2, u3, u4 = u5
    adj = T["adj"]
    hp = hemisphere_and_pockets(T, v0, u5, can)
    K01, K23, comps, cid, rem = hp["K01"], hp["K23"], hp["comps"], hp["cid"], hp["V_int"]
    B03 = {v for v in K01 if can[v] == 0} | {v for v in K23 if can[v] == 3}
    B02 = {v for v in K01 if can[v] == 0} | {v for v in K23 if can[v] == 2}

    def find_uh(src: int, dsts: set[int], Bset: set[int]):
        allow = Bset | rem
        if src not in allow:
            return None
        vis = {src}
        path = [src]
        used_h = {}
        def dfs(x: int):
            if x in dsts:
                return list(path)
            for y in adj[x]:
                if y not in allow or y in vis:
                    continue
                if y in cid:
                    ck = cid[y]
                    hy = can[y] & 1
                    if ck in used_h and used_h[ck] != hy:
                        continue
                    prev = used_h.get(ck)
                    used_h[ck] = hy
                    vis.add(y)
                    path.append(y)
                    res = dfs(y)
                    if res is not None:
                        return res
                    path.pop()
                    vis.remove(y)
                    if prev is None:
                        del used_h[ck]
                else:
                    vis.add(y)
                    path.append(y)
                    res = dfs(y)
                    if res is not None:
                        return res
                    path.pop()
                    vis.remove(y)
            return None
        return dfs(src)

    p_star = find_uh(u2, {u0, u4}, B03)
    if p_star is None:
        p_star = find_uh(u0, {u2, u3}, B02)
    if p_star is None:
        return True, set()

    def bfs_par(rt: int, Kset: set[int]):
        par = {rt: None}
        q = deque([rt])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y in Kset and y not in par:
                    par[y] = x
                    q.append(y)
        return par

    pr01, pr23 = bfs_par(u1, K01), bfs_par(u3, K23)
    S_cert = set(u5) | set(p_star)
    for z in {u0, u1, u2} | (set(p_star) & K01):
        cur = z
        while cur is not None:
            S_cert.add(cur)
            cur = pr01[cur]
    for z in {u3, u4} | (set(p_star) & K23):
        cur = z
        while cur is not None:
            S_cert.add(cur)
            cur = pr23[cur]
    for x in p_star:
        if x in cid:
            Ck = comps[cid[x]]
            S_cert |= Ck
            for z in Ck:
                for w in adj[z]:
                    if w != v0:
                        S_cert.add(w)
    return False, S_cert


def steiner_cert_beta_gamma(T: dict, v0: int, cyc: list[int], raw: list[int], mode: str) -> tuple[bool, set[int]]:
    """
    Theorem 23A exact zero-depth Steiner-anchored beta- or gamma-fiber spin certificate:
      - mode == 'beta' : {0,2} | {1,3} split; safe iff no uniform-half {0,3}-path u_2 -> {u_0, u_4}.
      - mode == 'gamma': {0,3} | {1,2} split; safe iff no uniform-half {0,2}-path u_0 -> {u_2, u_3}.
    Pinning the mode-spin bit on S_cert (rooted at C_5) preserves all root colors and interior components
    visited by p_star, guaranteeing mode-unsafety with zero BFS truncation.
    """
    sec, rot, can, _ = classify_boundary_sector(T, v0, cyc, raw)
    assert sec == "4_COLOR_SECTOR"
    u5 = cr_for_rot(cyc, rot)
    u0, u1, u2, u3, u4 = u5
    adj = T["adj"]
    V = T["V"]
    if mode == "gamma":
        pair0, pair1 = (0, 3), (1, 2)
        roots = [([u1, u3], pair1), ([u2], pair0), ([u0, u4], pair0)]
        target_cols = (0, 2)
        src, dsts = u0, {u2, u3}
    elif mode == "beta":
        pair0, pair1 = (0, 2), (1, 3)
        roots = [([u1, u4], pair1), ([u0], pair0), ([u2, u3], pair0)]
        target_cols = (0, 3)
        src, dsts = u2, {u0, u4}
    else:
        raise ValueError(mode)

    def bfs_par(seeds, pr):
        par = {sd: None for sd in seeds}
        q = deque(seeds)
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y != v0 and y not in par and can[y] in pr:
                    par[y] = x
                    q.append(y)
        return par

    root_pars = [bfs_par(sds, pr) for sds, pr in roots]
    bnd_all = set().union(*(set(p.keys()) for p in root_pars))
    rem = set(range(V)) - {v0} - bnd_all
    comps, cid, vis = [], {}, set()
    for v in sorted(rem):
        if v in vis:
            continue
        pr = pair0 if can[v] in pair0 else pair1
        C = {v}
        vis.add(v)
        q = deque([v])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if y in rem and y not in vis and can[y] in pr:
                    vis.add(y)
                    C.add(y)
                    q.append(y)
        idx = len(comps)
        comps.append(C)
        for x in C:
            cid[x] = idx

    allow = {v for v in bnd_all if can[v] in target_cols} | rem
    vis_p = {src}
    path = [src]
    used_h = {}

    def dfs(x: int):
        if x in dsts:
            return list(path)
        for y in adj[x]:
            if y not in allow or y in vis_p:
                continue
            if y in cid:
                ck = cid[y]
                hy = 1 if can[y] in target_cols else 0
                if ck in used_h and used_h[ck] != hy:
                    continue
                prev = used_h.get(ck)
                used_h[ck] = hy
                vis_p.add(y)
                path.append(y)
                res = dfs(y)
                if res is not None:
                    return res
                path.pop()
                vis_p.remove(y)
                if prev is None:
                    del used_h[ck]
            else:
                vis_p.add(y)
                path.append(y)
                res = dfs(y)
                if res is not None:
                    return res
                path.pop()
                vis_p.remove(y)
        return None

    p_star = dfs(src) if src in allow else None
    if p_star is None:
        return True, set()

    S_cert = set(u5) | set(p_star)
    for rp in root_pars:
        for z in set(p_star) & set(rp.keys()):
            cur = z
            while cur is not None:
                S_cert.add(cur)
                cur = rp[cur]
    for x in p_star:
        if x in cid:
            Ck = comps[cid[x]]
            S_cert |= Ck
            for z in Ck:
                for w in adj[z]:
                    if w != v0:
                        S_cert.add(w)
    return False, S_cert


def spin_wall_20c(T: dict, v0: int, cyc: list[int], raw: list[int]) -> tuple[int, int, set[int]]:
    """Theorem 20C exact zero-depth spin-wall certificate: returns (|L|, |R|, argmin(|S_{K01}|, |S_{K23}|))."""
    _, rot, can, _ = classify_boundary_sector(T, v0, cyc, raw)
    u5 = cr_for_rot(cyc, rot)
    hp = hemisphere_and_pockets(T, v0, u5, can)
    adj = T["adj"]
    SK01 = hp["K01"] | {y for x in hp["K01"] for y in adj[x] if y != v0}
    SK23 = hp["K23"] | {y for x in hp["K23"] for y in adj[x] if y != v0}
    return len(hp["L"]), len(hp["R"]), (SK01 if len(SK01) <= len(SK23) else SK23)


def spin_tree_22a(T: dict, v0: int, u5: tuple[int, ...], can: list[int]) -> dict:
    """Theorem 22A unified spin-component quotient graph D / ~_s (a finite bipartite tree on planar D)."""
    V = T["V"]
    adj = T["adj"]
    hp = hemisphere_and_pockets(T, v0, u5, can)
    nodes = [hp["K01"], hp["K23"]] + hp["comps"]
    v2n = {x: idx for idx, nd in enumerate(nodes) for x in nd}
    q_edges = sorted({
        (min(v2n[u], v2n[w]), max(v2n[u], v2n[w]))
        for u in range(V) if u != v0
        for w in adj[u] if w > u and w != v0 and v2n[u] != v2n[w]
    })
    t_adj = [set() for _ in range(len(nodes))]
    for a, b in q_edges:
        t_adj[a].add(b)
        t_adj[b].add(a)
    par = {0: -1}
    q = deque([0])
    while q:
        x = q.popleft()
        for y in t_adj[x]:
            if y not in par:
                par[y] = x
                q.append(y)
    is_tree = (len(par) == len(nodes)) and (len(q_edges) == len(nodes) - 1)
    return {"hp": hp, "nodes": nodes, "v2n": v2n, "edges": q_edges, "adj": t_adj, "par": par, "is_tree": is_tree}


def innermost_lock_wall_22d(T: dict, v0: int, u5: tuple[int, ...], can: list[int], dual: bool = False) -> dict:
    """
    Theorem 22D(0) innermost lock wall S_t = N_D(E_t) & O_t = N_D(P_2(t)) (connected {1,2}-chain through
    u_1, u_3; dual=True gives S_t^- = N_D(E_t^-) & O_t^-, connected {1,3}-chain through u_4, u_1).
    """
    adj = T["adj"]
    VD = set(range(T["V"])) - {v0}
    root, pair, far = (u5[0], (0, 2), u5[2]) if dual else (u5[2], (0, 3), u5[4])
    E = kempe_comp(adj, v0, can, root, pair)
    assert far not in E
    O = {far}
    q = deque([far])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y in VD and y not in E and y not in O:
                O.add(y)
                q.append(y)
    S = {y for x in E for y in adj[x] if y in O}
    Pi = VD - O
    return {"E": E, "O": O, "S": S, "Pi": Pi, "holes": Pi - E}


def pocket_lock_wall_22d(
    T: dict, v0: int, cyc: list[int], raw: list[int], step_swap: tuple[int, ...], bcol_t: tuple[int, ...]
) -> tuple[set[int], set[int], set[int]]:
    """
    Theorem 22D/22E exact Jordan 12-lock wall W_{12}(t), u_2(t)-pocket P_2(t), and zero-depth
    innermost lock-wall certificate W_cert(t) = S_t <= W_{12}(t) pinning P_2'(t) <= P_2(t) with zero MD cap.
    """
    adj = T["adj"]
    _, i1, i2, i3, _, _, _ = step_swap
    c1, c2 = bcol_t[i1], bcol_t[i3]
    u1_v, u2_v, u3_v = cyc[i1], cyc[i2], cyc[i3]
    par = {u1_v: None}
    q = deque([u1_v])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y != v0 and y not in par and raw[y] in (c1, c2):
                par[y] = x
                q.append(y)
    W12 = set(par.keys())
    P2 = {u2_v}
    q2 = deque([u2_v])
    bnd_w = set()
    while q2:
        x = q2.popleft()
        for y in adj[x]:
            if y == v0:
                continue
            if y in W12:
                bnd_w.add(y)
            elif y not in P2:
                P2.add(y)
                q2.append(y)
    # By Theorem 22D(0), on planar D when u1_v ~_{1,2} u3_v, bnd_w == S_t is already connected through u1_v & u3_v!
    if u1_v in bnd_w and u3_v in bnd_w:
        vis_s = {u1_v}
        qs = deque([u1_v])
        while qs:
            x = qs.popleft()
            for y in adj[x]:
                if y in bnd_w and y not in vis_s:
                    vis_s.add(y)
                    qs.append(y)
        if vis_s == bnd_w:
            return W12, P2, bnd_w
    W_cert = set(bnd_w) | ({u1_v, u3_v} if u3_v in par else {u1_v})
    for z in list(W_cert):
        cur = z
        while cur is not None:
            W_cert.add(cur)
            cur = par[cur]
    return W12, P2, W_cert


def make_closed_c1_pocket_20_solver(T: dict, v0: int, cyc: list[int]):
    """
    Zero-Dvar, zero-MD-truncation CaDiCaL solver for closed 20-cycles supporting both:
      - C1-STRONG (no Pocket[t] assumed)
      - C1-POCKET (Pocket[t] assumed on all or any subset of phases t in 0..19),
    via Theorem 22E exact lazy Steiner lock-wall cuts.
    """
    V = T["V"]
    adj = T["adj"]
    L = 20
    bcols20, swaps20 = ueno_schedule(L)
    cyc_s = set(cyc)

    def Cvar(t, v, c): return (t * V + v) * 4 + c + 1
    F_off = 4 * L * V
    def Fvar(t, v): return F_off + t * V + v + 1
    S_off = F_off + L * V
    def Svar(t, v): return S_off + t * V + v + 1
    top_id = S_off + L * V
    Pocket = [top_id + 1 + t for t in range(L)]
    nxt_top_id = top_id + L

    s = Solver(name="cadical195")
    cls_init = []
    add_c = cls_init.append
    for t in range(L):
        _, _, i2, _, _, a_t, b_t = swaps20[t]
        nt = (t + 1) % L
        for j in range(5):
            add_c([Cvar(t, cyc[j], bcols20[t][j])])
            add_c([Fvar(t, cyc[j])] if j == i2 else [-Fvar(t, cyc[j])])
        for v in range(V):
            if v == v0:
                continue
            add_c([Cvar(t, v, c) for c in range(4)])
            for c1 in range(4):
                for c2 in range(c1 + 1, 4):
                    add_c([-Cvar(t, v, c1), -Cvar(t, v, c2)])
            add_c([-Cvar(t, v, 0), -Svar(t, v)])
            add_c([-Cvar(t, v, 1), -Svar(t, v)])
            add_c([-Cvar(t, v, 2), Svar(t, v)])
            add_c([-Cvar(t, v, 3), Svar(t, v)])
            for c in range(4):
                if c in (a_t, b_t):
                    oc = b_t if c == a_t else a_t
                    add_c([-Cvar(t, v, c), -Fvar(t, v), Cvar(nt, v, oc)])
                    add_c([-Cvar(t, v, c), Fvar(t, v), Cvar(nt, v, c)])
                else:
                    add_c([-Cvar(t, v, c), -Fvar(t, v)])
                    add_c([-Cvar(t, v, c), Cvar(nt, v, c)])
        for u in range(V):
            if u == v0:
                continue
            for w in adj[u]:
                if w > u and w != v0:
                    for c in range(4):
                        add_c([-Cvar(t, u, c), -Cvar(t, w, c)])
                    for ca, cb in ((a_t, b_t), (b_t, a_t)):
                        add_c([-Cvar(t, u, ca), -Cvar(t, w, cb), -Fvar(t, u), Fvar(t, w)])
                        add_c([-Cvar(t, u, ca), -Cvar(t, w, cb), Fvar(t, u), -Fvar(t, w)])
    s.append_formula(cls_init)

    def add_lock_and_pocket_cuts(cols: list[list[int]], flips: list[list[bool]], model_set: set[int]) -> int:
        cuts = 0
        for t in range(L):
            _, i1, _, i3, i4, _, _ = swaps20[t]
            c1, c2, c3 = bcols20[t][i1], bcols20[t][i3], bcols20[t][i4]
            u1, u3, u4 = cyc[i1], cyc[i3], cyc[i4]
            for pr, tgt in (((c1, c2), u3), ((c1, c3), u4)):
                vis = kempe_comp(adj, v0, cols[t], u1, pr)
                if tgt not in vis:
                    bnd = {w for x in vis for w in adj[x] if w != v0 and w not in vis}
                    s.add_clause([Cvar(t, w, pr[0]) for w in bnd] + [Cvar(t, w, pr[1]) for w in bnd])
                    cuts += 1
        if cuts > 0:
            return cuts
        for t in range(L):
            if Pocket[t] in model_set:
                _, P2, W_cert = pocket_lock_wall_22d(T, v0, cyc, cols[t], swaps20[t], bcols20[t])
                rogues = [v for v in range(V) if v != v0 and flips[t][v] and v not in P2]
                if rogues:
                    a_t, b_t = swaps20[t][5], swaps20[t][6]
                    wall_lits = [Cvar(t, w, a_t) for w in W_cert if w not in cyc_s] + [
                        Cvar(t, w, b_t) for w in W_cert if w not in cyc_s
                    ]
                    for rv in rogues:
                        s.add_clause([-Pocket[t], -Fvar(t, rv)] + wall_lits)
                    cuts += 1
        return cuts

    return s, Cvar, Fvar, Svar, Pocket, nxt_top_id, add_lock_and_pocket_cuts


def make_closed_true_ueno_20_solver(T: dict, v0: int, cyc: list[int], MD: int | None = None):
    """
    Build incremental CaDiCaL solver for closed TRUE Ueno 20-cycles with Dvar connectedness.

    SOUNDNESS NOTE: `MD` defaults to `T["V"] - 5` (the exact maximum simple-path length in
    `D \\ {u_0, u_1, u_3, u_4}`, guaranteeing zero BFS truncation). A smaller `MD` may ONLY be passed
    when searching for a positive SAT witness; NEVER pass `MD < T["V"] - 5` for UNSAT claims (for
    zero-Dvar, zero-MD-cap UNSAT certificates, see also `make_closed_c1_pocket_20_solver`).
    """
    V = T["V"]
    if MD is None:
        MD = V - 5
    adj = T["adj"]
    L = 20
    bcols20, swaps20 = ueno_schedule(L)

    def Cvar(t, v, c): return (t * V + v) * 4 + c + 1
    F_off = 4 * L * V
    def Fvar(t, v): return F_off + t * V + v + 1
    S_off = F_off + L * V
    def Svar(t, v): return S_off + t * V + v + 1
    D_off = S_off + L * V
    def Dvar(t, v, d): return D_off + (t * V + v) * (MD + 1) + d + 1
    top_id = D_off + L * V * (MD + 1)

    s = Solver(name="cadical195")
    cls_init = []
    add_c = cls_init.append
    for t in range(L):
        i0, i1, i2, i3, i4, a_t, b_t = swaps20[t]
        u2_v = cyc[i2]
        nt = (t + 1) % L
        for j in range(5):
            add_c([Cvar(t, cyc[j], bcols20[t][j])])
            add_c([Fvar(t, cyc[j])] if j == i2 else [-Fvar(t, cyc[j])])
        for v in range(V):
            if v == v0:
                continue
            add_c([Cvar(t, v, c) for c in range(4)])
            for c1 in range(4):
                for c2 in range(c1 + 1, 4):
                    add_c([-Cvar(t, v, c1), -Cvar(t, v, c2)])
            add_c([-Cvar(t, v, 0), -Svar(t, v)])
            add_c([-Cvar(t, v, 1), -Svar(t, v)])
            add_c([-Cvar(t, v, 2), Svar(t, v)])
            add_c([-Cvar(t, v, 3), Svar(t, v)])
            for c in range(4):
                if c in (a_t, b_t):
                    oc = b_t if c == a_t else a_t
                    add_c([-Cvar(t, v, c), -Fvar(t, v), Cvar(nt, v, oc)])
                    add_c([-Cvar(t, v, c), Fvar(t, v), Cvar(nt, v, c)])
                else:
                    add_c([-Cvar(t, v, c), -Fvar(t, v)])
                    add_c([-Cvar(t, v, c), Cvar(nt, v, c)])
            add_c([Dvar(t, v, 0)] if v == u2_v else [-Dvar(t, v, 0)])
            add_c([-Fvar(t, v), Dvar(t, v, MD)])
            nbs = [w for w in adj[v] if w != v0]
            for d in range(1, MD + 1):
                add_c([-Dvar(t, v, d), Fvar(t, v)])
                add_c([-Dvar(t, v, d), Dvar(t, v, d - 1)] + [Dvar(t, w, d - 1) for w in nbs])
        for u in range(V):
            if u == v0:
                continue
            for w in adj[u]:
                if w > u and w != v0:
                    for c in range(4):
                        add_c([-Cvar(t, u, c), -Cvar(t, w, c)])
                    for ca, cb in ((a_t, b_t), (b_t, a_t)):
                        add_c([-Cvar(t, u, ca), -Cvar(t, w, cb), -Fvar(t, u), Fvar(t, w)])
                        add_c([-Cvar(t, u, ca), -Cvar(t, w, cb), Fvar(t, u), -Fvar(t, w)])
    s.append_formula(cls_init)

    def add_lock_cuts(cols):
        cuts = 0
        for t in range(L):
            i0, i1, i2, i3, i4, _, _ = swaps20[t]
            c1, c2, c3 = bcols20[t][i1], bcols20[t][i3], bcols20[t][i4]
            u1, u3, u4 = cyc[i1], cyc[i3], cyc[i4]
            for pr, tgt in (((c1, c2), u3), ((c1, c3), u4)):
                vis = kempe_comp(adj, v0, cols[t], u1, pr)
                if tgt not in vis:
                    bnd = {w for x in vis for w in adj[x] if w != v0 and w not in vis}
                    s.add_clause([Cvar(t, w, pr[0]) for w in bnd] + [Cvar(t, w, pr[1]) for w in bnd])
                    cuts += 1
        return cuts

    return s, Cvar, Fvar, Svar, top_id, add_lock_cuts


def find_one_closed_true_ueno_20(T: dict, v0: int, cyc: list[int], MD: int = 18, max_it: int = 200):
    V = T["V"]
    s, Cvar, _, _, _, add_locks = make_closed_true_ueno_20_solver(T, v0, cyc, MD=MD)
    try:
        for _ in range(max_it):
            s.conf_budget(500000)
            if s.solve_limited() is not True:
                return None
            m = set(s.get_model())
            cols = [
                [(-1 if v == v0 else next(c for c in range(4) if Cvar(t, v, c) in m)) for v in range(V)]
                for t in range(20)
            ]
            if add_locks(cols) == 0:
                return cols
        return None
    finally:
        s.delete()


# =============================================================================
# 4. DUAL-TAIT & 1-SHOT C1-POCKET PRIMITIVES (THEOREMS 25B & 27B)
# =============================================================================

def ialpha_involution(T: dict, v0: int, cyc: list[int], raw: list[int]) -> dict:
    """
    Compute canonical and raw boundary-complement involution I_alpha = J_{A_R} o J_{B_L}
    (equivalently canonicalization of psi = can ^ 1_{R(phi)}) and its Lock-1 / Lock-2 status.
    """
    sec, rot, can, perm = classify_boundary_sector(T, v0, cyc, raw)
    assert sec == "4_COLOR_SECTOR"
    inv_perm = {c_can: c_raw for c_raw, c_can in perm.items()}
    u5 = cr_for_rot(cyc, rot)
    hp = hemisphere_and_pockets(T, v0, u5, can)
    V = T["V"]
    adj = T["adj"]
    flip_can = hp["AR"] | hp["BL"]
    can_ia = [-1 if v == v0 else ((can[v] ^ 1) if v in flip_can else can[v]) for v in range(V)]
    raw_ia = [-1 if v == v0 else inv_perm[can_ia[v]] for v in range(V)]
    psi = [-1 if v == v0 else ((can[v] ^ 1) if v in hp["R"] else can[v]) for v in range(V)]
    ia_L1 = u5[3] in kempe_comp(adj, v0, can_ia, u5[1], (1, 2))
    ia_L2 = u5[4] in kempe_comp(adj, v0, can_ia, u5[1], (1, 3))
    return {
        "can": can_ia,
        "raw": raw_ia,
        "psi": psi,
        "L1": ia_L1,
        "L2": ia_L2,
        "in_X1": ia_L1 and ia_L2,
        "u5": u5,
        "rot": rot,
        "hp": hp,
    }


def ia_cut_steiner(
    T: dict, v0: int, cyc: list[int], raw: list[int], lock_mode: str = "BOTH"
) -> tuple[bool, list[tuple[int, tuple[int, int]]]]:
    """
    Exact zero-depth Steiner-frontier cut forbidding I_alpha(raw) from failing lock_mode
    ('L1', 'L2', or 'BOTH'), assuming `raw|_{cyc}` is fixed at the current schedule phase.

    Pins W_0(phi') == W_0(phi) identically with zero BFS depth cap via a BFS Steiner tree
    St23 <= K_{23} spanning {u_3, u_4} U F_sep23 plus bnd_L = N_L(F_sep23) -> {0,1}^can
    (or, on planar sphere triangulations by Theorem 19B when smaller, St01 <= K_{01} plus
    bnd_R = N_R(F_sep01) -> {2,3}^can), together with the smaller Kempe cut boundary
    min(bnd_U(u_1), bnd_U(tgt)) of the failed Kempe chain in psi.
    Returns (ok, lits) where lits is a list of (v, (c_raw_0, c_raw_1)) pairs whose disjunction
    must hold whenever lock_mode is required.
    """
    if lock_mode == "BOTH":
        ok1, lits1 = ia_cut_steiner(T, v0, cyc, raw, "L1")
        if not ok1:
            return False, lits1
        return ia_cut_steiner(T, v0, cyc, raw, "L2")

    sec, rot, can, perm = classify_boundary_sector(T, v0, cyc, raw)
    assert sec == "4_COLOR_SECTOR"
    inv_perm = {c_can: c_raw for c_raw, c_can in perm.items()}
    u5 = cr_for_rot(cyc, rot)
    u0, u1, u2, u3, u4 = u5
    adj = T["adj"]
    hp = hemisphere_and_pockets(T, v0, u5, can)
    L_set, R_set, K01, K23, W0 = hp["L"], hp["R"], hp["K01"], hp["K23"], hp["W0"]

    psi = [-1 if v == v0 else ((can[v] ^ 1) if v in R_set else can[v]) for v in range(T["V"])]
    if lock_mode == "L1":
        pr, tgt = (1, 3), u3
    elif lock_mode == "L2":
        pr, tgt = (1, 2), u4
    else:
        raise ValueError(lock_mode)

    U1 = kempe_comp(adj, v0, psi, u1, pr)
    if tgt in U1:
        return True, []
    U2 = kempe_comp(adj, v0, psi, tgt, pr)

    cyc_s = set(cyc)
    bnd_U1 = {w for x in U1 for w in adj[x] if w != v0 and w not in U1} - cyc_s
    bnd_U2 = {w for x in U2 for w in adj[x] if w != v0 and w not in U2} - cyc_s
    bnd_U = bnd_U1 if len(bnd_U1) <= len(bnd_U2) else bnd_U2

    F_sep23 = {y for y in K23 if any(x in W0 for x in adj[y])}
    bnd_L = {x for y in F_sep23 for x in adj[y] if x in L_set} - cyc_s
    par23 = {u3: None, u4: None}
    q = deque([u3, u4])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y in K23 and y not in par23:
                par23[y] = x
                q.append(y)
    St23: set[int] = set()
    for z in F_sep23:
        cur = z
        while cur is not None and cur not in St23:
            St23.add(cur)
            cur = par23[cur]
    St23 -= cyc_s

    raw01 = tuple(sorted((inv_perm[0], inv_perm[1])))
    raw23 = tuple(sorted((inv_perm[2], inv_perm[3])))
    hemi_pairs = [(y, raw01) for y in sorted(St23)] + [(x, raw23) for x in sorted(bnd_L)]

    # On planar sphere triangulations (Theorem 19B: Comp_{v0}(T - K01) == {v0} U R), pick the smaller frontier
    if (T["V"] - T["E"] + T["F"] == 2) and (2 * T["E"] == 3 * T["F"]):
        R0_dual = {v0}
        qd = deque([v0])
        while qd:
            x = qd.popleft()
            for y in adj[x]:
                if y not in K01 and y not in R0_dual:
                    R0_dual.add(y)
                    qd.append(y)
        if R0_dual == ({v0} | R_set):
            F_sep01 = {x for x in K01 if any(y in R0_dual for y in adj[x])}
            bnd_R = {y for x in F_sep01 for y in adj[x] if y in R_set} - cyc_s
            par01 = {u0: None, u1: None, u2: None}
            q0 = deque([u0, u1, u2])
            while q0:
                x = q0.popleft()
                for y in adj[x]:
                    if y in K01 and y not in par01:
                        par01[y] = x
                        q0.append(y)
            St01: set[int] = set()
            for z in F_sep01:
                cur = z
                while cur is not None and cur not in St01:
                    St01.add(cur)
                    cur = par01[cur]
            St01 -= cyc_s
            if len(St01) + len(bnd_R) < len(St23) + len(bnd_L):
                hemi_pairs = [(x, raw23) for x in sorted(St01)] + [(y, raw01) for y in sorted(bnd_R)]

    pr_L = tuple(sorted((inv_perm[pr[0]], inv_perm[pr[1]])))
    pr_R = tuple(sorted((inv_perm[pr[0] ^ 1], inv_perm[pr[1] ^ 1])))

    seen = set()
    lits: list[tuple[int, tuple[int, int]]] = []
    for v, cs in hemi_pairs:
        if (v, cs) not in seen:
            seen.add((v, cs))
            lits.append((v, cs))
    for w in sorted(bnd_U):
        allowed = pr_L if w in L_set else pr_R
        if (w, allowed) not in seen:
            seen.add((w, allowed))
            lits.append((w, allowed))
    return False, lits


def build_dual_disk(T: dict, v0: int, cyc: list[int]) -> dict:
    """
    Build the oriented cubic dual 5-pole D* of D = T - v0 consistently with boundary 5-cycle `cyc`
    (works on any oriented triangulated surface, planar or higher-genus).
    """
    cyc_ori, sign = get_oriented_link(T, v0)
    idx0 = cyc_ori.index(cyc[0])
    cyc_rot = cyc_ori[idx0:] + cyc_ori[:idx0]
    if cyc_rot[1] != cyc[1]:
        sign = [-s for s in sign]

    d_faces = []
    for fi, (a, b, c) in enumerate(T["faces"]):
        if v0 in (a, b, c):
            continue
        ori = (a, b, c) if sign[fi] == 1 else (a, c, b)
        d_faces.append(ori)

    de2f = {}
    for fi, (a, b, c) in enumerate(d_faces):
        de2f[(a, b)] = fi
        de2f[(b, c)] = fi
        de2f[(c, a)] = fi

    fwd_in = all((cyc[i], cyc[(i + 1) % 5]) in de2f for i in range(5))
    rev_in = all((cyc[(i + 1) % 5], cyc[i]) in de2f for i in range(5))
    assert fwd_in ^ rev_in
    if fwd_in:
        d_faces = [(a, c, b) for (a, b, c) in d_faces]
        de2f = {}
        for fi, (a, b, c) in enumerate(d_faces):
            de2f[(a, b)] = fi
            de2f[(b, c)] = fi
            de2f[(c, a)] = fi

    bnd_map = {(cyc[j], cyc[(j + 1) % 5]): j for j in range(5)}
    dual_adj = []
    bnd_face = [0] * 5
    for fi, (a, b, c) in enumerate(d_faces):
        nbrs = []
        for u, w in ((a, b), (b, c), (c, a)):
            if (w, u) in bnd_map:
                j = bnd_map[(w, u)]
                nbrs.append(((min(u, w), max(u, w)), -(j + 1), u, w))
                bnd_face[j] = fi
            else:
                fj = de2f[(w, u)]
                nbrs.append(((min(u, w), max(u, w)), fj, u, w))
        dual_adj.append(nbrs)
    return {"d_faces": d_faces, "dual_adj": dual_adj, "bnd_face": bnd_face, "cyc": list(cyc)}


def dual_tait_gamma_arc(
    T: dict, v0: int, cyc: list[int], raw: list[int], dual: dict | None = None
) -> dict:
    """
    Theorem 27B Dual-Tait analyzer on D = T - v0:
      - Extracts the unique open {beta, gamma}-arc Gamma_alpha(t) : e_2 <-> e_4 in D*.
      - Compares Gamma_alpha(t) against the primal hemisphere cut partial_D*(L, R)
        (`equals_lr_cut == True` unconditionally when H_1(D; Z_2) == 0).
      - Compares primal I_alpha locks (`Ia_L1`, `Ia_L2`) against pure dual I_alpha* locks
        (`IaS_L1`, `IaS_L2`, swapping beta <-> gamma on Gamma_alpha(t) ONLY).
      - When `equals_lr_cut` holds, also extracts the Temperley-Lieb matchings `M_beta`, `M_gamma`
        on {'e0', 'e1', 'e3', 1..m} and their 4-lock boundary pairings.
    """
    if dual is None:
        dual = build_dual_disk(T, v0, cyc)
    sec, rot, can, _ = classify_boundary_sector(T, v0, cyc, raw)
    assert sec == "4_COLOR_SECTOR"
    u5 = cr_for_rot(cyc, rot)
    adj = T["adj"]
    hp = hemisphere_and_pockets(T, v0, u5, can)
    lr_edges = {(min(u, w), max(u, w)) for u in hp["L"] for w in adj[u] if w in hp["R"]}

    e_glob = [(rot - 1 + k) % 5 for k in range(5)]
    glob_to_can_e = {e_glob[k]: k for k in range(5)}
    dual_adj = dual["dual_adj"]
    bnd_face = dual["bnd_face"]

    def edge_tau(u: int, w: int) -> int:
        return can[u] ^ can[w]

    gamma_faces = []
    gamma_sides = []
    gamma_alpha_nbr = []
    gamma_edges = {(min(u5[2], u5[3]), max(u5[2], u5[3]))}

    prev_node = -(e_glob[2] + 1)
    cur_f = bnd_face[e_glob[2]]
    assert edge_tau(u5[2], u5[3]) == 2

    while True:
        gamma_faces.append(cur_f)
        nbrs = dual_adj[cur_f]
        in_idx = next(i for i, (_, nb, _, _) in enumerate(nbrs) if nb == prev_node)
        idx_1, idx_2 = (in_idx + 1) % 3, (in_idx + 2) % 3
        e1, nb1, u1_, w1_ = nbrs[idx_1]
        e2_, nb2, u2_, w2_ = nbrs[idx_2]
        if edge_tau(u1_, w1_) == 1:
            gamma_sides.append("L")
            gamma_alpha_nbr.append(nb1)
            nxt_e, nxt_nb = e2_, nb2
        else:
            assert edge_tau(u2_, w2_) == 1
            gamma_sides.append("R")
            gamma_alpha_nbr.append(nb2)
            nxt_e, nxt_nb = e1, nb1
        gamma_edges.add(nxt_e)
        if nxt_nb < 0:
            assert glob_to_can_e[-(nxt_nb + 1)] == 4
            break
        prev_node = cur_f
        cur_f = nxt_nb

    m = len(gamma_faces)
    equals_lr_cut = gamma_edges == lr_edges

    def trace_dual_leg(start_can_e: int, pr: tuple[int, int], swap_on_gamma: bool) -> int:
        prev = -(e_glob[start_can_e] + 1)
        cf = bnd_face[e_glob[start_can_e]]
        while True:
            for pe, nb, uu, ww in dual_adj[cf]:
                if nb == prev:
                    continue
                tc = edge_tau(uu, ww)
                if swap_on_gamma and pe in gamma_edges and tc in (2, 3):
                    tc = 5 - tc
                if tc in pr:
                    if nb < 0:
                        return glob_to_can_e[-(nb + 1)]
                    prev, cf = cf, nb
                    break

    L1_ok = (trace_dual_leg(1, (1, 2), False) == 2) and (trace_dual_leg(0, (1, 2), False) == 3)
    L2_ok = (trace_dual_leg(4, (1, 3), False) == 0) and (trace_dual_leg(1, (1, 3), False) == 3)
    IaS_L1_ok = (trace_dual_leg(1, (1, 3), True) == 2) and (trace_dual_leg(0, (1, 3), True) == 3)
    IaS_L2_ok = (trace_dual_leg(4, (1, 2), True) == 0) and (trace_dual_leg(1, (1, 2), True) == 3)

    ia_info = ialpha_involution(T, v0, cyc, raw)
    Ia_L1_ok, Ia_L2_ok = ia_info["L1"], ia_info["L2"]

    M_beta, M_gamma = None, None
    if equals_lr_cut:
        gamma_face_to_k = {f: k + 1 for k, f in enumerate(gamma_faces)}

        def trace_matching(second_col: int) -> dict:
            match = {}
            terms = ["e0", "e1", "e3"] + list(range(1, m + 1))
            for src in terms:
                if src in match:
                    continue
                if isinstance(src, str):
                    ej = int(src[1])
                    gj = e_glob[ej]
                    prev_n = -(gj + 1)
                    cur_n = bnd_face[gj]
                    if cur_n in gamma_face_to_k and gamma_alpha_nbr[gamma_face_to_k[cur_n] - 1] == prev_n:
                        k_hit = gamma_face_to_k[cur_n]
                        match[src] = k_hit
                        match[k_hit] = src
                        continue
                else:
                    k = src
                    prev_n = gamma_faces[k - 1]
                    cur_n = gamma_alpha_nbr[k - 1]
                    if cur_n < 0:
                        dst = f"e{glob_to_can_e[-(cur_n + 1)]}"
                        match[src] = dst
                        match[dst] = src
                        continue
                    if cur_n in gamma_face_to_k and gamma_alpha_nbr[gamma_face_to_k[cur_n] - 1] == prev_n:
                        k_hit = gamma_face_to_k[cur_n]
                        match[src] = k_hit
                        match[k_hit] = src
                        continue
                want = second_col
                while True:
                    found = next(nb for _, nb, uu, ww in dual_adj[cur_n] if nb != prev_n and edge_tau(uu, ww) == want)
                    if found < 0:
                        dst = f"e{glob_to_can_e[-(found + 1)]}"
                        match[src] = dst
                        match[dst] = src
                        break
                    if want == 1 and found in gamma_face_to_k and gamma_alpha_nbr[gamma_face_to_k[found] - 1] == cur_n:
                        k_hit = gamma_face_to_k[found]
                        match[src] = k_hit
                        match[k_hit] = src
                        break
                    prev_n, cur_n = cur_n, found
                    want = 1 if want == second_col else second_col
            return match

        M_beta = trace_matching(2)
        M_gamma = trace_matching(3)

    return {
        "m": m,
        "sides": "".join(gamma_sides),
        "gamma_faces": gamma_faces,
        "gamma_edges": gamma_edges,
        "lr_edges": lr_edges,
        "equals_lr_cut": equals_lr_cut,
        "L1": L1_ok,
        "L2": L2_ok,
        "Ia_L1": Ia_L1_ok,
        "Ia_L2": Ia_L2_ok,
        "IaS_L1": IaS_L1_ok,
        "IaS_L2": IaS_L2_ok,
        "M_beta": M_beta,
        "M_gamma": M_gamma,
    }


def make_oneshot_c1_pocket_20_solver(
    T: dict, v0: int, cyc: list[int], MD: int | None = None, guarded_pockets: bool = False
):
    """
    Theorem 25A-B 1-shot pure-CNF CaDiCaL solver for closed C1-POCKET 20-cycles at exact
    path horizon `MD = T["V"] - 5` (zero lazy lock/pocket iterations, zero E_t-connectedness
    assumption inside P_2(t), zero depth truncation).

    Encodes InW(t, v) == W_{12}(t) (with u_3(t) in InW(t), enforcing all 40 locks by Theorem 25A)
    and InP2(t, v) == P_2(t) via distance certificates DW and DP.
    """
    V = T["V"]
    if MD is None:
        MD = V - 5
    adj = T["adj"]
    L = 20
    bcols20, swaps20 = ueno_schedule(L)

    nid = [0]
    def alloc_var(n: int = 1) -> int:
        st = nid[0] + 1
        nid[0] += n
        return st

    c_base = alloc_var(4 * L * V)
    def Cvar(t: int, v: int, c: int) -> int: return c_base + (t * V + v) * 4 + c
    f_base = alloc_var(L * V)
    def Fvar(t: int, v: int) -> int: return f_base + t * V + v
    s_base = alloc_var(L * V)
    def Svar(t: int, v: int) -> int: return s_base + t * V + v
    b_base = alloc_var(L * V)
    def Bvar(t: int, v: int) -> int: return b_base + t * V + v
    g_base = alloc_var(L * V)
    def Gvar(t: int, v: int) -> int: return g_base + t * V + v
    inw_base = alloc_var(L * V)
    def InW(t: int, v: int) -> int: return inw_base + t * V + v
    inp_base = alloc_var(L * V)
    def InP2(t: int, v: int) -> int: return inp_base + t * V + v
    dw_base = alloc_var(L * V * (MD + 1))
    def DW(t: int, v: int, d: int) -> int: return dw_base + (t * V + v) * (MD + 1) + d
    dp_base = alloc_var(L * V * (MD + 1))
    def DP(t: int, v: int, d: int) -> int: return dp_base + (t * V + v) * (MD + 1) + d
    Pocket = [alloc_var(1) for _ in range(L)] if guarded_pockets else None

    s = Solver(name="cadical195")
    for t in range(L):
        i0, i1, i2, i3, i4, a_t, b_t = swaps20[t]
        u0_v, u1_v, u2_v, u3_v, u4_v = cyc[i0], cyc[i1], cyc[i2], cyc[i3], cyc[i4]
        c1_raw, c2_raw = bcols20[t][i1], bcols20[t][i3]
        gp = {a_t, b_t}
        bp = {bcols20[t][i0], bcols20[t][i3]}
        nt = (t + 1) % L

        for j in range(5):
            s.add_clause([Cvar(t, cyc[j], bcols20[t][j])])
            s.add_clause([Fvar(t, cyc[j])] if j == i2 else [-Fvar(t, cyc[j])])

        s.add_clause([InW(t, u1_v)])
        s.add_clause([InW(t, u3_v)])
        s.add_clause([-InW(t, u0_v)])
        s.add_clause([-InW(t, u2_v)])
        s.add_clause([-InW(t, u4_v)])

        s.add_clause([InP2(t, u2_v)])
        s.add_clause([-InP2(t, u0_v)])
        s.add_clause([-InP2(t, u1_v)])
        s.add_clause([-InP2(t, u3_v)])
        s.add_clause([-InP2(t, u4_v)])

        for v in range(V):
            if v == v0:
                continue
            s.add_clause([Cvar(t, v, c) for c in range(4)])
            for ca in range(4):
                for cb2 in range(ca + 1, 4):
                    s.add_clause([-Cvar(t, v, ca), -Cvar(t, v, cb2)])
            for c in range(4):
                s.add_clause([-Cvar(t, v, c), Svar(t, v) if c in (2, 3) else -Svar(t, v)])
                s.add_clause([-Cvar(t, v, c), Bvar(t, v) if c in bp else -Bvar(t, v)])
                s.add_clause([-Cvar(t, v, c), Gvar(t, v) if c in gp else -Gvar(t, v)])
                if c not in (c1_raw, c2_raw):
                    s.add_clause([-InW(t, v), -Cvar(t, v, c)])
                if c in (a_t, b_t):
                    oc = b_t if c == a_t else a_t
                    s.add_clause([-Cvar(t, v, c), -Fvar(t, v), Cvar(nt, v, oc)])
                    s.add_clause([-Cvar(t, v, c), Fvar(t, v), Cvar(nt, v, c)])
                else:
                    s.add_clause([-Cvar(t, v, c), -Fvar(t, v)])
                    s.add_clause([-Cvar(t, v, c), Cvar(nt, v, c)])

            if Pocket is not None:
                s.add_clause([-Pocket[t], -Fvar(t, v), InP2(t, v)])
            else:
                s.add_clause([-Fvar(t, v), InP2(t, v)])
            s.add_clause([-InP2(t, v), -InW(t, v)])

            s.add_clause([DW(t, v, 0)] if v == u1_v else [-DW(t, v, 0)])
            s.add_clause([-InW(t, v), DW(t, v, MD)])
            s.add_clause([DP(t, v, 0)] if v == u2_v else [-DP(t, v, 0)])
            s.add_clause([-InP2(t, v), DP(t, v, MD)])
            nbs = [w for w in adj[v] if w != v0]
            for d in range(1, MD + 1):
                s.add_clause([-DW(t, v, d), InW(t, v)])
                s.add_clause([-DW(t, v, d), DW(t, v, d - 1)] + [DW(t, w, d - 1) for w in nbs])
                s.add_clause([-DP(t, v, d), InP2(t, v)])
                s.add_clause([-DP(t, v, d), DP(t, v, d - 1)] + [DP(t, w, d - 1) for w in nbs])

        for u in range(V):
            if u == v0:
                continue
            for w in adj[u]:
                if w > u and w != v0:
                    for c in range(4):
                        s.add_clause([-Cvar(t, u, c), -Cvar(t, w, c)])
                    for ca, cb2 in ((a_t, b_t), (b_t, a_t)):
                        s.add_clause([-Cvar(t, u, ca), -Cvar(t, w, cb2), -Fvar(t, u), Fvar(t, w)])
                        s.add_clause([-Cvar(t, u, ca), -Cvar(t, w, cb2), Fvar(t, u), -Fvar(t, w)])
                    for cw in (c1_raw, c2_raw):
                        s.add_clause([-InW(t, u), -Cvar(t, w, cw), InW(t, w)])
                        s.add_clause([-InW(t, w), -Cvar(t, u, cw), InW(t, u)])
                    s.add_clause([-InP2(t, u), InW(t, w), InP2(t, w)])
                    s.add_clause([-InP2(t, w), InW(t, u), InP2(t, u)])

    return s, Cvar, Fvar, Svar, Bvar, Gvar, InW, InP2, Pocket, alloc_var


# =============================================================================
# 6. PROMOTED LOW-LEVEL PRIMITIVES (THEOREMS 30B–35G)
#    Exact builders (Goldberg(m,n), T77_NoLe6Ge3), consistent orientation & Z_5
#    quotient folding, D_2 rational discharging, Hemisphere Gauss-Bonnet,
#    Pure-3-CNF Triangle NAE-Bit (40|V| / 8|V| in Z5_A), DEG6_FORCE / CASC_k,
#    and unified fork-timeout-safe Plan A0 solver.
# =============================================================================


def build_t77_nole6ge3() -> dict:
    """Extremal Class-I Lebesgue 7-fan benchmark T77_NoLe6Ge3 (V=77, e55=35)."""
    return tube_T(
        [5, 15, 10, 15, 10, 15, 5],
        ["UDDD" * 5, "UDUDU" * 5, "UDDUD" * 5, "UDUUD" * 5, "DUDUD" * 5, "UUUD" * 5],
        "T77_NoLe6Ge3",
    )


def build_goldberg(m: int, n: int) -> dict:
    """Exact Caspar-Klug / Goldberg geodesic triangulation G(m, n)^* of S^2 (V = 10*(m^2+mn+n^2)+2)."""
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    ico_v = [
        (0, 1, phi), (0, -1, phi), (0, 1, -phi), (0, -1, -phi),
        (1, phi, 0), (-1, phi, 0), (1, -phi, 0), (-1, -phi, 0),
        (phi, 0, 1), (-phi, 0, 1), (phi, 0, -1), (-phi, 0, -1),
    ]
    dmin = min(
        sum((x - y) ** 2 for x, y in zip(ico_v[i], ico_v[j]))
        for i in range(12) for j in range(i + 1, 12)
    )
    ico_adj = [set() for _ in range(12)]
    for i in range(12):
        for j in range(i + 1, 12):
            if sum((x - y) ** 2 for x, y in zip(ico_v[i], ico_v[j])) < dmin * 1.1:
                ico_adj[i].add(j)
                ico_adj[j].add(i)
    ico_faces = []
    for i in range(12):
        for j in ico_adj[i]:
            if j <= i:
                continue
            for k in ico_adj[i] & ico_adj[j]:
                if k <= j:
                    continue
                a, b, c = ico_v[i], ico_v[j], ico_v[k]
                det = (
                    a[0] * (b[1] * c[2] - b[2] * c[1])
                    - a[1] * (b[0] * c[2] - b[2] * c[0])
                    + a[2] * (b[0] * c[1] - b[1] * c[0])
                )
                ico_faces.append((i, j, k) if det > 0 else (i, k, j))
    he_to_f = {}
    for fi, (a, b, c) in enumerate(ico_faces):
        he_to_f[(a, b)] = (fi, 0)
        he_to_f[(b, c)] = (fi, 1)
        he_to_f[(c, a)] = (fi, 2)

    C = [(0, 0), (m, n), (-n, m + n)]

    def rot60(p: int, q: int, k: int) -> tuple[int, int]:
        for _ in range(k % 6):
            p, q = -q, p + q
        return (p, q)

    def glue(fi: int, slot: int, p: int, q: int):
        u, v = ico_faces[fi][slot], ico_faces[fi][(slot + 1) % 3]
        fj, sj = he_to_f[(v, u)]
        dp, dq = p - C[slot][0], q - C[slot][1]
        k = (2 * sj + 3 - 2 * slot) % 6
        rp, rq = rot60(dp, dq, k)
        return fj, (C[(sj + 1) % 3][0] + rp, C[(sj + 1) % 3][1] + rq)

    Tval = m * m + m * n + n * n

    def bary_num(p: int, q: int):
        vn = (m + n) * p + n * q
        wn = -n * p + m * q
        return Tval - vn - wn, vn, wn

    def canonicalize(fi: int, p: int, q: int):
        for _ in range(30):
            un, vn, wn = bary_num(p, q)
            if un >= 0 and vn >= 0 and wn >= 0:
                break
            if wn < 0:
                fi, (p, q) = glue(fi, 0, p, q)
            elif un < 0:
                fi, (p, q) = glue(fi, 1, p, q)
            else:
                fi, (p, q) = glue(fi, 2, p, q)
        un, vn, wn = bary_num(p, q)
        assert un >= 0 and vn >= 0 and wn >= 0
        if vn == 0 and wn == 0:
            return ("V", ico_faces[fi][0])
        if un == 0 and wn == 0:
            return ("V", ico_faces[fi][1])
        if un == 0 and vn == 0:
            return ("V", ico_faces[fi][2])
        if wn == 0:
            fj, (p2, q2) = glue(fi, 0, p, q)
            return ("I", min((fi, p, q), (fj, p2, q2)))
        if un == 0:
            fj, (p2, q2) = glue(fi, 1, p, q)
            return ("I", min((fi, p, q), (fj, p2, q2)))
        if vn == 0:
            fj, (p2, q2) = glue(fi, 2, p, q)
            return ("I", min((fi, p, q), (fj, p2, q2)))
        return ("I", (fi, p, q))

    verts_map: dict = {}

    def vid(key) -> int:
        if key not in verts_map:
            verts_map[key] = len(verts_map)
        return verts_map[key]

    face_set: set[tuple[int, int, int]] = set()
    R = m + n + 3
    for fi in range(20):
        for p in range(-R, R + 1):
            for q in range(-R, R + 1):
                for tri in (((p, q), (p + 1, q), (p, q + 1)), ((p + 1, q), (p + 1, q + 1), (p, q + 1))):
                    cp = sum(x[0] for x in tri)
                    cq = sum(x[1] for x in tri)
                    vn = (m + n) * cp + n * cq
                    wn = -n * cp + m * cq
                    un = 3 * Tval - vn - wn
                    if un >= 0 and vn >= 0 and wn >= 0:
                        vs = [vid(canonicalize(fi, x[0], x[1])) for x in tri]
                        mi = vs.index(min(vs))
                        face_set.add((vs[mi], vs[(mi + 1) % 3], vs[(mi + 2) % 3]))
    return triang_from_faces(len(verts_map), sorted(face_set), f"Goldberg({m},{n})")


def orient_triangulation(T: dict, v0: int, cyc: list[int]) -> tuple[list[tuple[int, int, int]], dict[tuple[int, int], int]]:
    """Coherently orient all faces of orientable triangulation T anchored at (v0, cyc[0], cyc[1])."""
    edge_faces: dict[tuple[int, int], list[int]] = {}
    for fi, f in enumerate(T["faces"]):
        a, b, c = f
        for x, y in ((a, b), (b, c), (c, a)):
            edge_faces.setdefault((min(x, y), max(x, y)), []).append(fi)
    oriented: list[tuple[int, int, int] | None] = [None] * len(T["faces"])
    f0 = next(fi for fi, f in enumerate(T["faces"]) if {v0, cyc[0], cyc[1]} == set(f))
    oriented[f0] = (v0, cyc[0], cyc[1])
    q_f = deque([f0])
    while q_f:
        fi = q_f.popleft()
        a, b, c = oriented[fi]  # type: ignore[misc]
        for x, y in ((a, b), (b, c), (c, a)):
            for fj in edge_faces[(min(x, y), max(x, y))]:
                if oriented[fj] is None:
                    z = next(w for w in T["faces"][fj] if w != x and w != y)
                    oriented[fj] = (y, x, z)
                    q_f.append(fj)
    he_next: dict[tuple[int, int], int] = {}
    out_faces: list[tuple[int, int, int]] = []
    for f in oriented:
        assert f is not None, "Non-orientable or disconnected triangulation!"
        a, b, c = f
        out_faces.append(f)
        he_next[(a, b)] = c
        he_next[(b, c)] = a
        he_next[(c, a)] = b
    return out_faces, he_next


def find_z5_automorphism(T: dict, v0: int, cyc: list[int]) -> list[int] | None:
    """Exact orientation-preserving order-5 automorphism rho fixing v0 with rho(cyc[i]) = cyc[(i+1)%5]."""
    V = T["V"]
    _, he_next = orient_triangulation(T, v0, cyc)
    rho = [-1] * V
    rho[v0] = v0
    for i in range(5):
        rho[cyc[i]] = cyc[(i + 1) % 5]
    q_e = deque([(v0, cyc[i]) for i in range(5)] + [(cyc[i], cyc[(i + 1) % 5]) for i in range(5)])
    seen_e = set(q_e)
    while q_e:
        u, w = q_e.popleft()
        if (u, w) not in he_next or (rho[u], rho[w]) not in he_next:
            return None
        z = he_next[(u, w)]
        rz = he_next[(rho[u], rho[w])]
        if rho[z] == -1:
            rho[z] = rz
        elif rho[z] != rz:
            return None
        for e2 in ((w, z), (z, u), (z, w), (u, z)):
            if e2 in he_next and e2 not in seen_e and rho[e2[0]] != -1 and rho[e2[1]] != -1:
                seen_e.add(e2)
                q_e.append(e2)
    if any(x == -1 for x in rho):
        return None
    for v in range(V):
        cur = v
        for _ in range(5):
            cur = rho[cur]
        if cur != v:
            return None
    return rho


def run_d2_discharging(T: dict) -> dict:
    """Theorem 35A: Exact Fraction 2-stage rational Euler discharging D_2 on any delta=5 planar triangulation."""
    V_x, adj_x = T["V"], T["adj"]
    deg = [len(adj_x[v]) for v in range(V_x)]
    c1 = [Fraction(6 - deg[v]) for v in range(V_x)]
    for v in range(V_x):
        if deg[v] == 5:
            sinks = [u for u in adj_x[v] if deg[u] >= 7]
            if sinks:
                amt = min(Fraction(1, 4), Fraction(1, len(sinks)))
                c1[v] -= amt * len(sinks)
                for u in sinks:
                    c1[u] += amt
    slot: dict[tuple[int, int], Fraction] = {}
    for u in range(V_x):
        if deg[u] >= 7 and c1[u] < 0:
            n6 = [w for w in adj_x[u] if deg[w] == 6]
            if n6:
                sl = min(Fraction(1, 8), (-c1[u]) / len(n6))
                for w in n6:
                    slot[(u, w)] = sl
    c2 = list(c1)
    for w in range(V_x):
        if deg[w] == 6:
            in_slots = [(u, slot[(u, w)]) for u in adj_x[w] if (u, w) in slot]
            cap6 = sum((sl for _, sl in in_slots), Fraction(0))
            v5s = [v for v in adj_x[w] if deg[v] == 5]
            if cap6 > 0 and v5s:
                tot_sent = Fraction(0)
                for v in v5s:
                    tau = min(Fraction(1, 8), cap6 / len(v5s), max(Fraction(0), c2[v]))
                    c2[v] -= tau
                    tot_sent += tau
                for u, sl in in_slots:
                    c2[u] += tot_sent * (sl / cap6)
    e55 = sum(1 for u, w in T["edges"] if deg[u] == 5 and deg[w] == 5)
    c2_55 = sum((c2[v] for v in range(V_x) if deg[v] == 5 and any(deg[u] == 5 for u in adj_x[v])), Fraction(0))
    c2_iso = sum((c2[v] for v in range(V_x) if deg[v] == 5 and all(deg[u] != 5 for u in adj_x[v])), Fraction(0))
    return {"c1": c1, "c2": c2, "e55": e55, "c2_55": c2_55, "c2_iso": c2_iso}


def hemisphere_gauss_bonnet(T: dict, v0: int, cyc: list[int], col: list[int]) -> dict:
    """Theorem 35D: Exact Hemisphere Discrete Gauss-Bonnet invariants 6*chi(T[W_0]) and 6*chi(T[R_t])."""
    _, rt, can, _ = classify_boundary_sector(T, v0, cyc, col)
    u5 = cr_for_rot(cyc, rt)
    hp = hemisphere_and_pockets(T, v0, u5, can)
    L_s, R_s = hp["L"], hp["R"]
    adj = T["adj"]
    nL_lr = sum(1 for a, b, c in T["faces"] if v0 not in (a, b, c) and sum(x in L_s for x in (a, b, c)) == 2)
    nR_lr = sum(1 for a, b, c in T["faces"] if v0 not in (a, b, c) and sum(x in R_s for x in (a, b, c)) == 2)
    chi_W0_6 = sum(6 - len(adj[v]) for v in L_s) - (nL_lr - nR_lr)
    chi_R_6 = sum(6 - len(adj[v]) for v in R_s) + (nL_lr - nR_lr) + 1
    return {"chi_W0_6": chi_W0_6, "chi_R_6": chi_R_6, "nL_lr": nL_lr, "nR_lr": nR_lr}


def extract_deg6_straight_rays(T: dict, v0: int, cyc: list[int], max_k: int = 4) -> dict[int, list[tuple[int, int, int, int]]]:
    """Theorem 35F: Extract valid chord-free straight degree-6 geodesic rays starting from each collar vertex cyc[i].

    Returns dict mapping collar index i -> list of hops [(hub_w, xL, xR, v_opp), ...] of length <= max_k
    such that every hub w_1..w_k has deg == 6, all hubs & v_opp are distinct from v0 and prior hubs,
    and no chord edge connects non-consecutive hubs w_a, w_b (|a-b| >= 2) or w_{j>=2} to v0.
    """
    adj = T["adj"]
    _, he_next = orient_triangulation(T, v0, cyc)
    rays: dict[int, list[tuple[int, int, int, int]]] = {}
    for i, u_start in enumerate(cyc):
        hops: list[tuple[int, int, int, int]] = []
        prev_v = v0
        cur_w = u_start
        hubs = [v0]
        for _ in range(max_k):
            if len(adj[cur_w]) != 6:
                break
            # Build CCW 6-link around cur_w starting at prev_v: (prev_v, n1, xL, v_opp, xR, n5)
            link = [prev_v]
            nxt = he_next[(cur_w, prev_v)]
            while nxt != prev_v and len(link) <= 6:
                link.append(nxt)
                nxt = he_next[(cur_w, nxt)]
            if len(link) != 6:
                break
            xL, v_opp, xR = link[2], link[3], link[4]
            # Check distinctness & no non-consecutive hub chords
            if cur_w in hubs or v_opp in hubs or v_opp == cur_w:
                break
            if any(cur_w in adj[h] for h in hubs[:-1]):
                break
            hops.append((cur_w, xL, xR, v_opp))
            hubs.append(cur_w)
            prev_v, cur_w = cur_w, v_opp
        if hops:
            rays[i] = hops
    return rays


def build_pure3cnf_c1strong_clauses(
    T: dict,
    v0: int,
    cyc: list[int],
    L: int = 20,
    no_sing: bool = False,
    z5_rho: list[int] | None = None,
    casc_k: int = 0,
):
    """Theorem 30B + 35F: Exact Pure-3-CNF Triangle NAE-Bit encoding of closed L-step C1-STRONG.

    When `z5_rho` is provided, performs exact Z_5 orbit-quotient variable folding (5x fewer variables
    and 5x fewer clauses: Q[rho^d(v_rep), (t + 8*d) % L] == Q[v_rep, t], and period-4 on fixed v_anti).
    When `casc_k >= 1`, appends sound arbitrary-genus DEG6_FORCE / CASC_k clauses up to depth `casc_k`.
    """
    V = T["V"]
    adj = T["adj"]

    if z5_rho is not None:
        assert L == 20, "Z5_A quotient folding requires L == 20"
        orb_id = [-1] * V
        orb_shift = [0] * V
        orb_period: list[int] = []
        n_orbs = 0
        for v in range(V):
            if v == v0 or orb_id[v] != -1:
                continue
            oid = n_orbs
            n_orbs += 1
            cur = v
            pts = []
            for d in range(5):
                if cur in pts:
                    break
                pts.append(cur)
                orb_id[cur] = oid
                orb_shift[cur] = (8 * d) % L
                cur = z5_rho[cur]
            orb_period.append(4 if len(pts) == 1 else L)

        var_map: dict[tuple[int, int, int], int] = {}
        next_vid = [1]

        def get_var(oid: int, t_canon: int, is_s: int) -> int:
            key = (oid, t_canon % orb_period[oid], is_s)
            vid = var_map.get(key)
            if vid is None:
                vid = next_vid[0]
                next_vid[0] += 1
                var_map[key] = vid
            return vid

        def Qv(t: int, v: int) -> int:
            return get_var(orb_id[v], (t - orb_shift[v]) % L, 0)

        def Sv(t: int, v: int) -> int:
            return get_var(orb_id[v], (t - orb_shift[v]) % L, 1)

        rep_verts = [v for v in range(V) if v != v0 and orb_shift[v] == 0]
        # Deduplicate faces up to rho-orbit
        seen_f = set()
        active_faces = []
        for a, b, c in T["faces"]:
            if v0 in (a, b, c):
                continue
            orb_f = []
            x, y, z = a, b, c
            for _ in range(5):
                orb_f.append(tuple(sorted((x, y, z))))
                x, y, z = z5_rho[x], z5_rho[y], z5_rho[z]
            canon_f = min(orb_f)
            if canon_f not in seen_f:
                seen_f.add(canon_f)
                active_faces.append((a, b, c))
    else:
        def Qv(t: int, v: int) -> int:
            return ((t % L) * V + v) * 2 + 1

        def Sv(t: int, v: int) -> int:
            return ((t % L) * V + v) * 2 + 2

        rep_verts = [v for v in range(V) if v != v0]
        active_faces = [f for f in T["faces"] if v0 not in f]

    cls: list[list[int]] = []
    seen_cl: set[tuple[int, ...]] = set()

    def add_cl(c: list[int]):
        t = tuple(c)
        if t not in seen_cl:
            seen_cl.add(t)
            cls.append(c)

    # 1. Boundary schedule on C_5(v0)
    t_bnd = range(4) if z5_rho is not None else range(L)
    for t in t_bnd:
        r = (2 * t) % 5
        u5 = [cyc[(r - 1 + j) % 5] for j in range(5)]
        for j, u in enumerate(u5):
            add_cl([Qv(t, u) if (0, 1, 0, 0, 1)[j] else -Qv(t, u)])
            add_cl([Sv(t, u) if (0, 0, 0, 1, 1)[j] else -Sv(t, u)])

    # 2. Shift register s_t = q_t ^ q_{t+1} & 010/111-freeness
    for v in rep_verts:
        t_lim = orb_period[orb_id[v]] if z5_rho is not None else L
        for t in range(t_lim):
            q0, q1, q2, s0 = Qv(t, v), Qv(t + 1, v), Qv(t + 2, v), Sv(t, v)
            add_cl([-q0, -q1, -s0])
            add_cl([q0, q1, -s0])
            add_cl([-q0, q1, s0])
            add_cl([q0, -q1, s0])
            add_cl([-q1, -q0, -q2])
            add_cl([-q1, q0, q2])

    # 3. Triangle NAE(q_t) and NAE(s_t)
    for a, b, c in active_faces:
        for t in range(L):
            add_cl([Qv(t, a), Qv(t, b), Qv(t, c)])
            add_cl([-Qv(t, a), -Qv(t, b), -Qv(t, c)])
            add_cl([Sv(t, a), Sv(t, b), Sv(t, c)])
            add_cl([-Sv(t, a), -Sv(t, b), -Sv(t, c)])

    # 4. Optional NO_SINGLETON_FLIPS (r = 1): F_t(v) = 1 ^ q_t(v) ^ q_{t+2}(v)
    if no_sing:
        top_v = max(abs(x) for c in cls for x in c) + 1
        fvar_map: dict[tuple[int, int], int] = {}
        fnext = [top_v]

        def Fv(t: int, v: int) -> int:
            if z5_rho is not None:
                oid = orb_id[v]
                key = (oid, ((t - orb_shift[v]) % L) % orb_period[oid])
            else:
                key = (v, t % L)
            fid = fvar_map.get(key)
            if fid is None:
                fid = fnext[0]
                fnext[0] += 1
                fvar_map[key] = fid
            return fid

        cyc_s = set(cyc)
        for v in rep_verts:
            t_lim = orb_period[orb_id[v]] if z5_rho is not None else L
            for t in range(t_lim):
                q0, q2, fv = Qv(t, v), Qv(t + 2, v), Fv(t, v)
                add_cl([-q0, -q2, fv])
                add_cl([q0, q2, fv])
                add_cl([-q0, q2, -fv])
                add_cl([q0, -q2, -fv])
        for v in rep_verts:
            if v in cyc_s:
                continue
            nbs = [u for u in adj[v] if u != v0]
            t_lim = orb_period[orb_id[v]] if z5_rho is not None else L
            for t in range(t_lim):
                add_cl([-Fv(t, v)] + [Fv(t, u) for u in nbs])

    # 5. Optional arbitrary-genus DEG6_FORCE & CASC_k straight degree-6 cascade clauses (Theorem 35F)
    if casc_k >= 1:
        rays = extract_deg6_straight_rays(T, v0, cyc, max_k=casc_k)
        # Under Z5_A, phases t=0..3 hit all 5 collar rays up to rho!
        t_iter = range(4) if z5_rho is not None else range(L)
        for t in t_iter:
            r = (2 * t) % 5  # u_1(t) = cyc[r]
            hops = rays.get(r)
            if not hops:
                continue
            for depth in range(1, min(casc_k, len(hops)) + 1):
                # Enforce: if for all j=1..depth, xL^(j) and xR^(j) both have color (s_j, b_j) where s_j = j % 2,
                # then w_{depth+1} = hops[depth-1][3] MUST have color (s_depth, 1 - b_depth)!
                w_target = hops[depth - 1][3]
                s_tgt = depth % 2
                for bits in product((0, 1), repeat=depth):
                    prem: list[int] = []
                    for j_idx, b_j in enumerate(bits):
                        _, xL, xR, _ = hops[j_idx]
                        s_j = (j_idx + 1) % 2
                        for x_v in (xL, xR):
                            prem.append(-Sv(t, x_v) if s_j else Sv(t, x_v))
                            prem.append(-Qv(t, x_v) if b_j else Qv(t, x_v))
                    b_tgt = 1 - bits[-1]
                    add_cl(prem + ([Sv(t, w_target)] if s_tgt else [-Sv(t, w_target)]))
                    add_cl(prem + ([Qv(t, w_target)] if b_tgt else [-Qv(t, w_target)]))

    return cls, Qv, Sv


def ia_cut_to_bit_clause(col_t: list[int], t: int, lits_ia: list[tuple[int, tuple[int, ...]]], Qv, Sv) -> list[int]:
    """Translate ueno_core.ia_cut_steiner output into an exact 1-literal-per-vertex (s_t, q_t, q_{t+1}) clause."""
    cl_bits: list[int] = []
    for v, alt_cs in lits_ia:
        cur_c = col_t[v]
        alt_s = set(alt_cs)
        cur_s, cur_q = cur_c >> 1, cur_c & 1
        if alt_s == {(1 - cur_s) << 1, ((1 - cur_s) << 1) | 1}:
            cl_bits.append(-Sv(t, v) if cur_s else Sv(t, v))
        elif alt_s == {1 - cur_q, 2 | (1 - cur_q)}:
            cl_bits.append(-Qv(t, v) if cur_q else Qv(t, v))
        elif alt_s == {c for c in range(4) if ((c >> 1) ^ (c & 1)) != (cur_s ^ cur_q)}:
            cur_qn = cur_s ^ cur_q
            cl_bits.append(-Qv(t + 1, v) if cur_qn else Qv(t + 1, v))
        else:
            assert len(alt_s) == 3, f"Unexpected alt_s={alt_s} for cur={cur_c}"
            cl_bits.append(-Sv(t, v) if cur_s else Sv(t, v))
            cl_bits.append(-Qv(t, v) if cur_q else Qv(t, v))
    return list(dict.fromkeys(cl_bits))


def _solve_plan_a0_worker(T, v0, cyc, no_sing, use_z5, casc_k, use_ia, q_out, extra_assumps=None, return_cuts=False):
    t0 = time.perf_counter()
    V = T["V"]
    z5_rho = find_z5_automorphism(T, v0, cyc) if use_z5 else None
    if use_z5 and z5_rho is None:
        q_out.put({"status": "NO_Z5", "time_s": 0.0})
        return
    cls, Qv, Sv = build_pure3cnf_c1strong_clauses(
        T, v0, cyc, L=20, no_sing=no_sing, z5_rho=z5_rho, casc_k=casc_k
    )
    if extra_assumps:
        for t_a, v_a, is_s, val in extra_assumps:
            lit = Sv(t_a, v_a) if is_s else Qv(t_a, v_a)
            cls.append([lit if val else -lit])
    n_vars = max(abs(x) for c in cls for x in c)
    it = 0
    total_cuts = 0
    cut_log = []
    t_check = range(4) if z5_rho is not None else range(20)
    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        while True:
            it += 1
            if not slv.solve():
                out = {
                    "status": "UNSAT",
                    "it": it,
                    "cuts": total_cuts,
                    "n_vars": n_vars,
                    "n_cls": len(cls),
                    "time_s": round(time.perf_counter() - t0, 4),
                }
                if return_cuts:
                    out["cut_log"] = cut_log
                q_out.put(out)
                return
            mset = set(slv.get_model())
            cols = [
                [-1 if v == v0 else (((1 if Sv(t, v) in mset else 0) << 1) | (1 if Qv(t, v) in mset else 0)) for v in range(V)]
                for t in range(20)
            ]
            if not use_ia:
                q_out.put({
                    "status": "SAT",
                    "it": it,
                    "cuts": 0,
                    "n_vars": n_vars,
                    "n_cls": len(cls),
                    "time_s": round(time.perf_counter() - t0, 4),
                })
                return
            new_cuts = 0
            for t in t_check:
                ok_ia, lits_ia = ia_cut_steiner(T, v0, cyc, cols[t], "BOTH")
                if not ok_ia:
                    if return_cuts:
                        cut_log.append((it, t, [v for v, _ in lits_ia]))
                    for m_sh in range(4):
                        dt_sh = 5 * m_sh
                        cl_m = ia_cut_to_bit_clause(cols[t], t + dt_sh, lits_ia, Qv, Sv)
                        slv.add_clause(cl_m)
                    new_cuts += 1
                    total_cuts += 1
            if new_cuts == 0:
                for t in range(20):
                    ok_v, _ = ia_cut_steiner(T, v0, cyc, cols[t], "BOTH")
                    assert ok_v, "Independent 20-phase Ia check failed!"
                q_out.put({
                    "status": "PLAN_A0_SAT_COUNTEREXAMPLE",
                    "it": it,
                    "cuts": total_cuts,
                    "n_vars": n_vars,
                    "n_cls": len(cls),
                    "time_s": round(time.perf_counter() - t0, 4),
                })
                return


def solve_plan_a0(
    T: dict,
    v0: int,
    cyc: list[int],
    no_sing: bool = False,
    use_z5: bool = False,
    casc_k: int = 0,
    use_ia: bool = True,
    timeout_s: float = 20.0,
    extra_assumps: list[tuple[int, int, int, int]] | None = None,
    return_cuts: bool = False,
) -> dict:
    """Fork-timeout-safe zero-truncation Plan A0 (x=2, C1-STRONG + All-20(Ia)) CEGAR solver."""
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    p = ctx.Process(
        target=_solve_plan_a0_worker,
        args=(T, v0, cyc, no_sing, use_z5, casc_k, use_ia, q, extra_assumps, return_cuts),
    )
    p.start()
    p.join(timeout_s)
    if p.is_alive():
        p.kill()
        p.join()
        return {"status": f"TIMEOUT({timeout_s:.0f}s)"}
    return q.get() if not q.empty() else {"status": "ERROR"}


def _p_cube_worker(idx, T, v0, cyc, no_sing, use_z5, casc_k, assumps, q_res):
    class _SingleQ:
        def put(self, val):
            q_res.put((idx, val))
    _solve_plan_a0_worker(T, v0, cyc, no_sing, use_z5, casc_k, True, _SingleQ(), extra_assumps=assumps, return_cuts=False)


def solve_plan_a0_parallel(
    T: dict,
    v0: int,
    cyc: list[int],
    no_sing: bool = False,
    use_z5: bool = False,
    casc_k: int = 4,
    split_bits: int = 4,
    workers: int = 12,
    timeout_per_cube: float = 20.0,
    prune_base: bool = True,
) -> dict:
    """Parallel cube-and-conquer Plan A0 solver with optional rapid BASE pre-pruning.

    When `prune_base=True`, grows the split tree 1 bit at a time up to `split_bits` using one shared
    incremental CaDiCaL BASE solver (discarding BASE-UNSAT branches in milliseconds!), then solves
    ONLY the surviving BASE-SAT leaves in parallel across `workers` forked processes with `p.kill()`.
    Stops immediately if ANY cube returns PLAN_A0_SAT_COUNTEREXAMPLE!
    """
    t0 = time.perf_counter()
    adj = T["adj"]
    cyc_s = set(cyc) | {v0}
    z5_rho = find_z5_automorphism(T, v0, cyc) if use_z5 else None
    if use_z5 and z5_rho is None:
        return {"status": "NO_Z5", "time_s": 0.0}
    dist = {v0: 0}
    dq = deque([v0])
    order = []
    while dq:
        x = dq.popleft()
        if x not in cyc_s:
            order.append(x)
        for y in sorted(adj[x]):
            if y not in dist:
                dist[y] = dist[x] + 1
                dq.append(y)
    seen_orbs: set[int] = set()
    chosen_verts: list[int] = []
    for v in order:
        if z5_rho is not None:
            orb = {v}
            cur = z5_rho[v]
            while cur != v:
                orb.add(cur)
                cur = z5_rho[cur]
            rep = min(orb)
            if rep in seen_orbs:
                continue
            seen_orbs.add(rep)
        chosen_verts.append(v)
        if len(chosen_verts) >= split_bits:
            break

    # Pick split literals: (t=0, v, is_s=0) then (t=0, v, is_s=1) to get deeper branching if needed
    split_specs: list[tuple[int, int, int]] = [(0, v, 0) for v in chosen_verts]
    if len(split_specs) < split_bits:
        split_specs += [(0, v, 1) for v in chosen_verts][: split_bits - len(split_specs)]

    if prune_base:
        cls_b, Qv_b, Sv_b = build_pure3cnf_c1strong_clauses(
            T, v0, cyc, L=20, no_sing=no_sing, z5_rho=z5_rho, casc_k=casc_k
        )
        live: list[list[tuple[int, int, int, int]]] = [[]]
        with Solver(name="cadical195", bootstrap_with=cls_b) as slv_b:
            if not slv_b.solve():
                return {
                    "status": "UNSAT",
                    "cubes": 0,
                    "live_cubes": 0,
                    "unsat": 0,
                    "timeouts": 0,
                    "tot_cuts": 0,
                    "max_cube_s": 0.0,
                    "wall_s": round(time.perf_counter() - t0, 4),
                }
            for t_a, v_a, is_s in split_specs:
                lit_var = Sv_b(t_a, v_a) if is_s else Qv_b(t_a, v_a)
                nxt_live = []
                for path in live:
                    base_a = [((Sv_b(ta, va) if isa else Qv_b(ta, va)) if val else -(Sv_b(ta, va) if isa else Qv_b(ta, va))) for ta, va, isa, val in path]
                    for val in (0, 1):
                        if slv_b.solve(assumptions=base_a + ([lit_var] if val else [-lit_var])):
                            nxt_live.append(path + [(t_a, v_a, is_s, val)])
                live = nxt_live
                if not live:
                    break
        pending = deque(enumerate(live))
        n_total = 1 << len(split_specs)
    else:
        pending = deque(
            (mask, [(split_specs[i][0], split_specs[i][1], split_specs[i][2], (mask >> i) & 1) for i in range(len(split_specs))])
            for mask in range(1 << len(split_specs))
        )
        n_total = len(pending)

    n_live = len(pending)
    if n_live == 0:
        return {
            "status": "UNSAT",
            "cubes": n_total,
            "live_cubes": 0,
            "unsat": 0,
            "timeouts": 0,
            "tot_cuts": 0,
            "max_cube_s": 0.0,
            "wall_s": round(time.perf_counter() - t0, 4),
        }

    ctx = mp.get_context("fork")
    q_res = ctx.Queue()
    active: dict[int, tuple[mp.Process, float]] = {}
    unsat_cnt = 0
    to_cnt = 0
    sat_witness = None
    max_cube_t = 0.0
    tot_cuts = 0

    try:
        while pending or active:
            while pending and len(active) < workers:
                idx, assumps = pending.popleft()
                p = ctx.Process(
                    target=_p_cube_worker,
                    args=(idx, T, v0, cyc, no_sing, use_z5, casc_k, assumps, q_res),
                )
                p.start()
                active[idx] = (p, time.perf_counter())
            got_any = False
            while not q_res.empty():
                idx, res = q_res.get_nowait()
                got_any = True
                if idx in active:
                    p, _ = active.pop(idx)
                    p.join(0.1)
                st = res.get("status", "ERROR")
                max_cube_t = max(max_cube_t, res.get("time_s", 0.0))
                tot_cuts += res.get("cuts", 0)
                if st == "UNSAT":
                    unsat_cnt += 1
                elif st == "PLAN_A0_SAT_COUNTEREXAMPLE":
                    sat_witness = res
                    break
                else:
                    to_cnt += 1
            if sat_witness is not None:
                break
            now = time.perf_counter()
            for idx in list(active.keys()):
                p, t_start = active[idx]
                if not p.is_alive():
                    p.join(0.05)
                    if q_res.empty():
                        active.pop(idx, None)
                        to_cnt += 1
                elif now - t_start >= timeout_per_cube:
                    p.kill()
                    p.join()
                    active.pop(idx, None)
                    to_cnt += 1
            if not got_any and active:
                time.sleep(0.02)
    finally:
        for p, _ in active.values():
            if p.is_alive():
                p.kill()
            p.join()

    dt = round(time.perf_counter() - t0, 4)
    if sat_witness is not None:
        return {"status": "PLAN_A0_SAT_COUNTEREXAMPLE", "witness": sat_witness, "live_cubes": n_live, "wall_s": dt}
    status = "UNSAT" if unsat_cnt == n_live else f"PARTIAL({unsat_cnt}/{n_live} live UNSAT, {to_cnt} TO)"
    return {
        "status": status,
        "cubes": n_total,
        "live_cubes": n_live,
        "unsat": unsat_cnt,
        "timeouts": to_cnt,
        "tot_cuts": tot_cuts,
        "max_cube_s": round(max_cube_t, 4),
        "wall_s": dt,
    }


def _solve_subset_locks_worker(T, v0, cyc, active_locks, no_sing, casc_k, q_out):
    """Solve C1-STRONG + exact subset of half-locks `active_locks` <= {(t, 'L1'/'L2') : t in 0..19}."""
    t0 = time.perf_counter()
    V = T["V"]
    cls, Qv, Sv = build_pure3cnf_c1strong_clauses(
        T, v0, cyc, L=20, no_sing=no_sing, z5_rho=None, casc_k=casc_k
    )
    it = 0
    cuts = 0
    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        while True:
            it += 1
            if not slv.solve():
                q_out.put({"status": "UNSAT", "it": it, "cuts": cuts, "time_s": round(time.perf_counter() - t0, 4)})
                return
            mset = set(slv.get_model())
            cols = [
                [-1 if v == v0 else (((1 if Sv(t, v) in mset else 0) << 1) | (1 if Qv(t, v) in mset else 0)) for v in range(V)]
                for t in range(20)
            ]
            new_c = 0
            for t, mode in active_locks:
                ok_ia, lits_ia = ia_cut_steiner(T, v0, cyc, cols[t], mode)
                if not ok_ia:
                    slv.add_clause(ia_cut_to_bit_clause(cols[t], t, lits_ia, Qv, Sv))
                    new_c += 1
                    cuts += 1
            if new_c == 0:
                # Count total satisfied phases (out of 20) and half-locks (out of 40) on this exact witness!
                sat_l1 = [t for t in range(20) if ia_cut_steiner(T, v0, cyc, cols[t], "L1")[0]]
                sat_l2 = [t for t in range(20) if ia_cut_steiner(T, v0, cyc, cols[t], "L2")[0]]
                sat_both = [t for t in range(20) if (t in sat_l1 and t in sat_l2)]
                q_out.put({
                    "status": "SAT",
                    "it": it,
                    "cuts": cuts,
                    "n_phases_20": len(sat_both),
                    "n_locks_40": len(sat_l1) + len(sat_l2),
                    "failed_locks": [
                        (t, m) for t in range(20) for m in ("L1", "L2")
                        if not ia_cut_steiner(T, v0, cyc, cols[t], m)[0]
                    ],
                    "time_s": round(time.perf_counter() - t0, 4),
                })
                return


def solve_subset_locks(
    T: dict,
    v0: int,
    cyc: list[int],
    active_locks: list[tuple[int, str]],
    no_sing: bool = False,
    casc_k: int = 4,
    timeout_s: float = 12.0,
) -> dict:
    """Fork-timeout-safe zero-truncation solver for an arbitrary subset of the 40 (t, 'L1'/'L2') half-locks."""
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    p = ctx.Process(target=_solve_subset_locks_worker, args=(T, v0, cyc, active_locks, no_sing, casc_k, q))
    p.start()
    p.join(timeout_s)
    if p.is_alive():
        p.kill()
        p.join()
        return {"status": f"TIMEOUT({timeout_s:.0f}s)"}
    return q.get() if not q.empty() else {"status": "ERROR"}


def _grow_mss_40_worker(T, v0, cyc, no_sing, casc_k, n_restarts, seed, q_out):
    """Fast unguarded MARCO Grow-MSS algorithm over the 40 (t, 'L1'/'L2') half-locks."""
    import random as _rnd
    t0 = time.perf_counter()
    V = T["V"]
    cls, Qv, Sv = build_pure3cnf_c1strong_clauses(T, v0, cyc, L=20, no_sing=no_sing, z5_rho=None, casc_k=casc_k)
    top_base = max(abs(x) for c in cls for x in c)
    locks40 = [(t, m) for t in range(20) for m in ("L1", "L2")]
    rng = _rnd.Random(seed)

    best_mss: list[tuple[int, str]] = []
    best_phases = 0
    best_failed: list[tuple[int, str]] = locks40[:]

    for r_idx in range(n_restarts):
        if time.perf_counter() - t0 > 8.0 and r_idx > 0:
            break
        order = list(locks40)
        if r_idx > 0:
            rng.shuffle(order)
        cur_top = top_base
        with Solver(name="cadical195", bootstrap_with=cls) as slv:
            if not slv.solve():
                q_out.put({"status": "BASE_UNSAT", "max_locks": 0, "max_phases": 0, "failed_locks": locks40, "time_s": round(time.perf_counter() - t0, 4)})
                return
            mset = set(slv.get_model())
            cols = [[-1 if v == v0 else (((1 if Sv(t, v) in mset else 0) << 1) | (1 if Qv(t, v) in mset else 0)) for v in range(V)] for t in range(20)]
            active_set = {lk for lk in locks40 if ia_cut_steiner(T, v0, cyc, cols[lk[0]], lk[1])[0]}

            for cand_lk in order:
                if cand_lk in active_set:
                    continue
                if time.perf_counter() - t0 > 9.5:
                    break
                cur_top += 1
                gate = cur_top
                test_set = active_set | {cand_lk}
                ok_cand = False
                for _ in range(120):
                    if not slv.solve(assumptions=[gate]):
                        slv.add_clause([-gate])  # Permanently retire failed trial gate
                        break
                    mset = set(slv.get_model())
                    cols = [[-1 if v == v0 else (((1 if Sv(t, v) in mset else 0) << 1) | (1 if Qv(t, v) in mset else 0)) for v in range(V)] for t in range(20)]
                    new_c = 0
                    for t_l, m_l in test_set:
                        ok_ia, lits_ia = ia_cut_steiner(T, v0, cyc, cols[t_l], m_l)
                        if not ok_ia:
                            cl_b = ia_cut_to_bit_clause(cols[t_l], t_l, lits_ia, Qv, Sv)
                            if (t_l, m_l) in active_set:
                                slv.add_clause(cl_b)  # Permanent UNGUARDED cut!
                            else:
                                slv.add_clause([-gate] + cl_b)
                            new_c += 1
                    if new_c == 0:
                        ok_cand = True
                        slv.add_clause([gate])  # Permanently commit cand_lk unguarded!
                        # Bonus: harvest ALL additional locks satisfied by this model for free!
                        for lk2 in locks40:
                            if lk2 not in active_set and ia_cut_steiner(T, v0, cyc, cols[lk2[0]], lk2[1])[0]:
                                active_set.add(lk2)
                        break
                if not ok_cand:
                    pass
                if len(active_set) == 40:
                    for t_v, m_v in locks40:
                        assert ia_cut_steiner(T, v0, cyc, cols[t_v], m_v)[0]
                    q_out.put({
                        "status": "PLAN_A0_SAT_COUNTEREXAMPLE_40_OF_40",
                        "max_locks": 40,
                        "max_phases": 20,
                        "failed_locks": [],
                        "time_s": round(time.perf_counter() - t0, 4),
                    })
                    return

            n_ph = sum(1 for t in range(20) if (t, "L1") in active_set and (t, "L2") in active_set)
            if (len(active_set), n_ph) > (len(best_mss), best_phases):
                best_mss = sorted(active_set)
                best_phases = n_ph
                best_failed = [lk for lk in locks40 if lk not in active_set]

    q_out.put({
        "status": "MSS_CERTIFIED",
        "max_locks": len(best_mss),
        "max_phases": best_phases,
        "failed_locks": best_failed,
        "time_s": round(time.perf_counter() - t0, 4),
    })


def find_maximal_lock_subset(
    T: dict,
    v0: int,
    cyc: list[int],
    no_sing: bool = False,
    casc_k: int = 4,
    n_restarts: int = 4,
    seed: int = 42,
    timeout_s: float = 12.0,
) -> dict:
    """Fork-timeout-safe unguarded MARCO Grow-MSS 40-lock maximizer."""
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    p = ctx.Process(target=_grow_mss_40_worker, args=(T, v0, cyc, no_sing, casc_k, n_restarts, seed, q))
    p.start()
    p.join(timeout_s)
    if p.is_alive():
        p.kill()
        p.join()
        return {"status": "TIMEOUT", "max_locks": -1, "max_phases": -1, "time_s": timeout_s}
    return q.get() if not q.empty() else {"status": "ERROR", "max_locks": -1}


def _encode_binary_lt(bits_a: list[int], bits_b: list[int], alloc) -> tuple[int, list[list[int]]]:
    """Return literal `lt` <=> unsigned(bits_a) < unsigned(bits_b) (MSB-first), plus Tseitin clauses."""
    # Recursive from LSB to MSB: lt_0 = False; lt_{k+1} = (~a & b) | ((a == b) & lt_k)
    cls: list[list[int]] = []
    k = len(bits_a)
    lt_prev = None
    for i in range(k - 1, -1, -1):
        a, b = bits_a[i], bits_b[i]
        lt_cur = alloc()
        if lt_prev is None:
            # lt_cur <=> (~a & b)
            cls += [[-lt_cur, -a], [-lt_cur, b], [a, -b, lt_cur]]
        else:
            # lt_cur <=> (~a & b) | (~a & lt_prev) | (b & lt_prev)  (exact majority of (~a, b, lt_prev)!)
            cls += [
                [-lt_cur, -a, b],
                [-lt_cur, -a, lt_prev],
                [-lt_cur, b, lt_prev],
                [lt_cur, a, -b],
                [lt_cur, a, -lt_prev],
                [lt_cur, -b, -lt_prev],
            ]
        lt_prev = lt_cur
    assert lt_prev is not None
    return lt_prev, cls


def _solve_plan_a0_oneshot_worker(T, v0, cyc, no_sing, use_z5, casc_k, q_out):
    """Exact 1-shot O(V log V) binary-rank pure-CNF solver for Plan A0 (zero CEGAR, zero MD cap!)."""
    t0 = time.perf_counter()
    V = T["V"]
    adj = T["adj"]
    z5_rho = find_z5_automorphism(T, v0, cyc) if use_z5 else None
    if use_z5 and z5_rho is None:
        q_out.put({"status": "NO_Z5", "time_s": 0.0})
        return
    cls, Qv, Sv = build_pure3cnf_c1strong_clauses(
        T, v0, cyc, L=20, no_sing=no_sing, z5_rho=z5_rho, casc_k=casc_k
    )
    top = [max(abs(x) for c in cls for x in c) + 1]

    def alloc() -> int:
        v = top[0]
        top[0] += 1
        return v

    nbits = max(2, (V - 1).bit_length())
    d_verts = [v for v in range(V) if v != v0]
    d_edges = [(u, w) for u, w in T["edges"] if u != v0 and w != v0]
    d_nbs = {v: [w for w in adj[v] if w != v0] for v in d_verts}
    t_check = range(4) if z5_rho is not None else range(20)

    for t in t_check:
        r = (2 * t) % 5
        u0, u1, u2, u3, u4 = (cyc[(r - 1 + j) % 5] for j in range(5))

        # 1. Exact Hemisphere R_t(v) + shared O(V log V) binary-rank spanning-tree connectivity of L_t (root u1) & R_t (root u3)
        Rv = {v: alloc() for v in d_verts}
        cls += [[-Rv[u0]], [-Rv[u1]], [-Rv[u2]], [Rv[u3]], [Rv[u4]]]
        # Spin-barrier: R(x)=0 & R(y)=1 => s(x)=0 & s(y)=1 (both directions)
        for u, w in d_edges:
            su, sw = Sv(t, u), Sv(t, w)
            ru, rw = Rv[u], Rv[w]
            cls += [[ru, -rw, -su], [ru, -rw, sw], [rw, -ru, -sw], [rw, -ru, su]]
        ordH = {v: [alloc() for _ in range(nbits)] for v in d_verts}
        # Anchor roots u1, u3 at rank 0
        for b in ordH[u1]:
            cls.append([-b])
        for b in ordH[u3]:
            cls.append([-b])
        # Precompute strict-less literals on directed edges for ordH
        ltH: dict[tuple[int, int], int] = {}
        for u, w in d_edges:
            l_uw, c1 = _encode_binary_lt(ordH[u], ordH[w], alloc)
            l_wu, c2 = _encode_binary_lt(ordH[w], ordH[u], alloc)
            cls += c1 + c2
            ltH[(u, w)] = l_uw  # ordH[u] < ordH[w]
            ltH[(w, u)] = l_wu  # ordH[w] < ordH[u]
        for v in d_verts:
            if v in (u1, u3):
                continue
            par_lits = []
            rv = Rv[v]
            for y in d_nbs[v]:
                ry = Rv[y]
                pl = alloc()  # pl => (R(y) == R(v)) & (ordH(y) < ordH(v))
                cls += [[-pl, -rv, ry], [-pl, rv, -ry], [-pl, ltH[(y, v)]]]
                par_lits.append(pl)
            cls.append(par_lits)

        # 2. Exact Ia_L1(t) (u1 <-> u3 in A_1 = q_t ^ R_t) & Ia_L2(t) (u1 <-> u4 in A_2 = q_{t+1} ^ R_t)
        for dst, t_q in ((u3, t), (u4, t + 1)):
            inP = {v: alloc() for v in d_verts}
            cls += [[inP[u1]], [inP[dst]]]
            # inP(v) => (q_{t_q}(v) ^ R_t(v) == 1) <=> (q != R)
            for v in d_verts:
                qv, rv, pv = Qv(t_q, v), Rv[v], inP[v]
                cls += [[-pv, qv, rv], [-pv, -qv, -rv]]
            ordP = {v: [alloc() for _ in range(nbits)] for v in d_verts}
            for b in ordP[u1]:
                cls.append([-b])
            ltP: dict[tuple[int, int], int] = {}
            for u, w in d_edges:
                l_uw, c1 = _encode_binary_lt(ordP[u], ordP[w], alloc)
                l_wu, c2 = _encode_binary_lt(ordP[w], ordP[u], alloc)
                cls += c1 + c2
                ltP[(u, w)] = l_uw
                ltP[(w, u)] = l_wu
            for v in d_verts:
                if v == u1:
                    continue
                par_lits = [-inP[v]]
                for y in d_nbs[v]:
                    pl = alloc()  # pl => inP(y) & (ordP(y) < ordP(v))
                    cls += [[-pl, inP[y]], [-pl, ltP[(y, v)]]]
                    par_lits.append(pl)
                cls.append(par_lits)

    n_vars = top[0] - 1
    with Solver(name="cadical195", bootstrap_with=cls) as slv:
        sat = slv.solve()
        dt = round(time.perf_counter() - t0, 4)
        if not sat:
            q_out.put({"status": "UNSAT", "n_vars": n_vars, "n_cls": len(cls), "time_s": dt})
            return
        mset = set(slv.get_model())
        cols = [
            [-1 if v == v0 else (((1 if Sv(t, v) in mset else 0) << 1) | (1 if Qv(t, v) in mset else 0)) for v in range(V)]
            for t in range(20)
        ]
        # Independent ground-truth verification on all 20 phases!
        for t in range(20):
            ok_v, _ = ia_cut_steiner(T, v0, cyc, cols[t], "BOTH")
            assert ok_v, f"BUG in oneshot Plan A0 encoder at phase t={t}!"
        q_out.put({
            "status": "PLAN_A0_SAT_COUNTEREXAMPLE",
            "n_vars": n_vars,
            "n_cls": len(cls),
            "time_s": dt,
            "cols0": cols[0],
        })


def solve_plan_a0_oneshot(
    T: dict,
    v0: int,
    cyc: list[int],
    no_sing: bool = False,
    use_z5: bool = False,
    casc_k: int = 0,
    timeout_s: float = 20.0,
) -> dict:
    """Exact 1-shot O(V log V) binary-rank zero-truncation solver for Plan A0 (zero CEGAR loop!)."""
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    p = ctx.Process(target=_solve_plan_a0_oneshot_worker, args=(T, v0, cyc, no_sing, use_z5, casc_k, q))
    p.start()
    p.join(timeout_s)
    if p.is_alive():
        p.kill()
        p.join()
        return {"status": f"TIMEOUT({timeout_s:.0f}s)"}
    return q.get() if not q.empty() else {"status": "ERROR"}


def _solve_c1_pocket_2bit_worker(
    T: dict,
    v0: int,
    cyc: list[int],
    require_nofrozen: bool,
    force_flip_v: int | None,
    force_flip_t0: bool,
    use_sym_cuts: bool,
    max_rogues_per_phase: int,
    q_out,
) -> None:
    """2-bit pure-3CNF C1-POCKET solver with 1-literal Steiner wall cuts [-Fv(t,rv)] + [-Qv(t+1,w)]
    and 100% sound Z4 (or Z5 x Z4 when Aut exists) cut multiplication (zero symmetry assumption on solution)."""
    t0 = time.perf_counter()
    V = T["V"]
    adj = T["adj"]
    cyc_s = set(cyc)
    L = 20
    cls, Qv, Sv = build_pure3cnf_c1strong_clauses(T, v0, cyc, L=L, no_sing=False, z5_rho=None, casc_k=0)
    f_off = max(abs(x) for c in cls for x in c)

    def Fv(t: int, v: int) -> int:
        return f_off + (t % L) * V + v + 1

    extra: list[list[int]] = []
    for v in range(V):
        if v == v0 or v in cyc_s:
            continue
        for t in range(L):
            q0, q2, fv = Qv(t, v), Qv(t + 2, v), Fv(t, v)
            extra.append([-q0, -q2, fv])
            extra.append([q0, q2, fv])
            extra.append([-q0, q2, -fv])
            extra.append([q0, -q2, -fv])
        if require_nofrozen:
            extra.append([Fv(t, v) for t in range(L)])
    if force_flip_v is not None:
        if force_flip_t0:
            extra.append([Fv(0, force_flip_v)])
        else:
            extra.append([Fv(t, force_flip_v) for t in range(L)])

    rho = find_z5_automorphism(T, v0, cyc) if use_sym_cuts else None
    sym_maps: list[tuple[int, list[int]]] = []
    if use_sym_cuts and rho is not None:
        p_cur = list(range(V))
        for d in range(5):
            for m4 in range(4):
                sym_maps.append(((8 * d + 5 * m4) % L, list(p_cur)))
            p_cur = [rho[x] for x in p_cur]
    elif use_sym_cuts:
        p_id = list(range(V))
        for m4 in range(4):
            sym_maps.append((5 * m4, p_id))
    else:
        sym_maps.append((0, list(range(V))))

    u5s = [[cyc[((2 * t) % 5 - 1 + j) % 5] for j in range(5)] for t in range(L)]
    seen_cuts: set[tuple[int, ...]] = set()
    its = 0
    lock_cuts = 0
    pock_cuts = 0

    with Solver(name="cadical195") as slv:
        slv.append_formula(cls)
        slv.append_formula(extra)

        def add_sym_clause(t: int, lits_fn) -> int:
            cnt = 0
            for dt, perm in sym_maps:
                cl = lits_fn((t + dt) % L, perm)
                key = tuple(cl)
                if key not in seen_cuts:
                    seen_cuts.add(key)
                    slv.add_clause(cl)
                    cnt += 1
            return cnt

        while True:
            its += 1
            if not slv.solve():
                q_out.put({
                    "status": "UNSAT",
                    "iters": its,
                    "lock_cuts": lock_cuts,
                    "pock_cuts": pock_cuts,
                    "sym_mult": len(sym_maps),
                    "time_s": round(time.perf_counter() - t0, 4),
                })
                return
            m = set(slv.get_model())
            added = 0
            for t in range(L):
                _, u1, _, u3, _ = u5s[t]
                vis = {u1}
                dq = deque([u1])
                while dq:
                    x = dq.popleft()
                    for y in adj[x]:
                        if y != v0 and y not in vis and (Qv(t + 1, y) in m):
                            vis.add(y)
                            dq.append(y)
                if u3 not in vis:
                    bnd = sorted(w for x in vis for w in adj[x] if w != v0 and w not in vis and w not in cyc_s)
                    lock_cuts += add_sym_clause(t, lambda tp, perm, b=bnd: [Qv(tp + 1, perm[w]) for w in b])
                    added += 1
            if added > 0:
                continue

            for t in range(L):
                _, u1, u2, u3, _ = u5s[t]
                par = {u1: None}
                dq = deque([u1])
                while dq:
                    x = dq.popleft()
                    for y in adj[x]:
                        if y != v0 and y not in par and (Qv(t + 1, y) in m):
                            par[y] = x
                            dq.append(y)
                W12 = set(par.keys())
                P2 = {u2}
                dq2 = deque([u2])
                bnd_w: set[int] = set()
                while dq2:
                    x = dq2.popleft()
                    for y in adj[x]:
                        if y == v0:
                            continue
                        if y in W12:
                            bnd_w.add(y)
                        elif y not in P2:
                            P2.add(y)
                            dq2.append(y)
                rogues = [v for v in range(V) if v != v0 and v not in cyc_s and (Fv(t, v) in m) and v not in P2]
                if rogues:
                    W_cert: set[int] = set()
                    for z in (bnd_w | {u3}):
                        cur = z
                        while cur is not None and cur not in W_cert:
                            W_cert.add(cur)
                            cur = par[cur]
                    wc_list = sorted(w for w in W_cert if w not in cyc_s)
                    if force_flip_v is not None and force_flip_v in rogues:
                        chosen = [force_flip_v] + [r for r in rogues if r != force_flip_v][: max(0, max_rogues_per_phase - 1)]
                    else:
                        chosen = rogues[:max_rogues_per_phase] if max_rogues_per_phase > 0 else rogues
                    for rv in chosen:
                        pock_cuts += add_sym_clause(
                            t,
                            lambda tp, perm, r_=rv, wc_=wc_list: [-Fv(tp, perm[r_])] + [-Qv(tp + 1, perm[w]) for w in wc_],
                        )
                    added += 1
            if added == 0:
                kf = [v for v in range(V) if v != v0 and v not in cyc_s and not any(Fv(t, v) in m for t in range(L))]
                q_out.put({
                    "status": "SAT",
                    "iters": its,
                    "lock_cuts": lock_cuts,
                    "pock_cuts": pock_cuts,
                    "sym_mult": len(sym_maps),
                    "k_frozen": kf,
                    "time_s": round(time.perf_counter() - t0, 4),
                })
                return


def solve_c1_pocket_2bit(
    T: dict,
    v0: int,
    cyc: list[int],
    require_nofrozen: bool = False,
    force_flip_v: int | None = None,
    force_flip_t0: bool = False,
    use_sym_cuts: bool = True,
    max_rogues_per_phase: int = 3,
    timeout_s: float = 30.0,
) -> dict:
    """Fork-timeout-safe 2-bit pure-3CNF C1-POCKET solver (1-literal Steiner wall cuts + sound Z5xZ4 cut mult)."""
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    p = ctx.Process(
        target=_solve_c1_pocket_2bit_worker,
        args=(T, v0, cyc, require_nofrozen, force_flip_v, force_flip_t0, use_sym_cuts, max_rogues_per_phase, q),
    )
    p.start()
    p.join(timeout_s)
    if p.is_alive():
        p.kill()
        p.join()
        return {"status": f"TIMEOUT({timeout_s:.0f}s)"}
    return q.get() if not q.empty() else {"status": "ERROR"}



