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
from itertools import combinations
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

