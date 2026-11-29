#!/usr/bin/env python3
"""
Self-contained, zero-legacy-dependency core primitives and litmus benchmark zoo for
Moonshot 1 Lemma 3 (`NewIdeas/ueno_jordan_tether/`).

Includes:
  - Triangulation & connectivity primitives (`triang_from_faces`, `get_vertex_cycle`,
    `get_oriented_link`, `splice_clean_sphere`, `tube_T`, `is_kappa5`, `find_nontrivial_5cuts`)
  - All 7 deterministic benchmarks (0 pickles!):
      Errera (V=17), HB_L5 (V=28), V71_I6C (V=71, I6C), T67 (V=67, S01=0/20),
      T77 (V=77, S_safe(0)=0/16), Ring_d7_5r (V=87, CLEAN_I6C), Fisk_Torus (V=33, g=1, chi=5)
  - Ueno schedule, canonicalization, R_+ raw step, 1-step trap check `is_in_X1`
  - Hemisphere & four-pocket split (Theorems 15A, 19B), Theorem 17B uniform-half path &
    Steiner-anchored `S_cert`, Theorem 20C zero-depth spin-wall certificate `(S_{K01}, S_{K23})`,
    Theorem 22 innermost lock wall / pocket decomposition (`lock_wall_22`, `check_theorem_22`),
    and fast `Dvar`-connectedness + lazy lock CaDiCaL solver for closed TRUE Ueno 20-cycles, plus the
    truncation-free C1-STRONG / C1-POCKET relaxations (`tether=False`, `add_pocket_cuts_22`).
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
# 2b. EXPLICIT COUNTEREXAMPLE CERTIFICATE (REFUTES P-EO, L1, L4, FSE, L3(b) ON V71_I6C)
# =============================================================================
# Closed TRUE Ueno 20-cycle on V71_I6C with v0 = 0 and ring = get_vertex_cycle(T, 0) = [2, 3, 4, 5, 6].
# Row t = raw colouring phi_t (character v = colour of vertex v, '.' = v0).  Its Kempe chain E_10 has
# E_t-depth 25 > 18, so it is invisible to `make_closed_true_ueno_20_solver(..., MD=18)`.
# alpha-safe phases (brute force over the whole fibre): {4, 10, 12, 14, 16, 17}; K_frozen = {1}.
V71_DEEP_CYCLE = (
    ".0010232101312321330320232103131032102023032313132012023013231312320201",
    ".0013232101312321003023202130101302132320302010102312323310201012023231",
    ".0013212103132321003023202130101302132320302010302312321130201032023213",
    ".0023211103232312003013101230201301231320301020302321312130102031023123",
    ".0023011123232312003013101230201301231320301020302321312130102031023123",
    ".0323011120232312003013101230201301231320301020302321312130102031023123",
    ".0321011320232132001031303210203103213120103020302121312130302031021323",
    ".0321021310231232001031303210203103213120103020302121312230302031012323",
    ".0301021310231232201031323212023103013102123202320101312032320231210303",
    ".0301321010231232201301320212323130310102120232323131012302023201213030",
    ".0101323010213232201301320212323130310102120232123131032102023203231010",
    ".0102323010123231102302310121313230320201210131213232031201013103132020",
    ".0102303012123231102302310121313230320201210131213232031201013103132020",
    ".0132300012123231132302010121310230320231210131213232031201013103132020",
    ".0132100032323211132302010121310230320231210131213232031201013103132020",
    ".0232100031323121132302010121310230320231210131213232031201013103132020",
    ".0230100231323121130320212101312032302031012131213032031021213123130202",
    ".0230130201323121130320212101312032302031012131213032031021213123130202",
    ".0210130201321321330320232103132032102013032313231012013023231321310202",
    ".0210230101312321330320232103131032102023032313132012023013231312320201",
)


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


def spin_wall_20c(T: dict, v0: int, cyc: list[int], raw: list[int]) -> tuple[int, int, set[int]]:
    """Theorem 20C exact zero-depth spin-wall certificate: returns (|L|, |R|, argmin(|S_{K01}|, |S_{K23}|))."""
    _, rot, can, _ = classify_boundary_sector(T, v0, cyc, raw)
    u5 = cr_for_rot(cyc, rot)
    hp = hemisphere_and_pockets(T, v0, u5, can)
    adj = T["adj"]
    SK01 = hp["K01"] | {y for x in hp["K01"] for y in adj[x] if y != v0}
    SK23 = hp["K23"] | {y for x in hp["K23"] for y in adj[x] if y != v0}
    return len(hp["L"]), len(hp["R"]), (SK01 if len(SK01) <= len(SK23) else SK23)


def comp_in(adj: list[set[int]], v0: int, start: int, allowed: set[int]) -> set[int]:
    """Connected component of `start` in D[allowed] (D = T - v0)."""
    vis = {start}
    q = deque([start])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y != v0 and y in allowed and y not in vis:
                vis.add(y)
                q.append(y)
    return vis


def lock_wall_22(T: dict, v0: int, u5: tuple[int, ...], can: list[int], dual: bool = False) -> dict:
    """Theorem 22 innermost lock wall & pocket of the boundary-anchored Kempe chain (canonical colours).

    dual=False: E = C_{0,3}(u2);   wall S (colours {1,2}) joins u1 to u3;   pocket Pi contains u2.
    dual=True : E = C_{0,2}(u0);   wall S (colours {1,3}) joins u4 to u1;   pocket Pi contains u0.
    O  = component of D - E containing the four other ring vertices (requires the far ring vertex not in E),
    S  = N_D(E) & O (outer frontier),  Pi = V(D) - O = E + holes,  holes = Pi - E.
    """
    adj = T["adj"]
    VD = set(range(T["V"])) - {v0}
    root, pair, far = (u5[0], (0, 2), u5[2]) if dual else (u5[2], (0, 3), u5[4])
    E = kempe_comp(adj, v0, can, root, pair)
    assert far not in E, "colouring is not 1-step trapped: the anchored chain reaches the far ring vertices"
    O = comp_in(adj, v0, far, VD - E)
    S = {y for x in E for y in adj[x] if y in O}
    Pi = VD - O
    return {"E": E, "O": O, "S": S, "Pi": Pi, "holes": Pi - E}


def check_theorem_22(T: dict, v0: int, u5: tuple[int, ...], can: list[int]) -> tuple[dict, int, int]:
    """Assert Theorem 22(a)-(d) for one colouring in X_1(D); returns (wall dict, #islands, #outer components)."""
    adj = T["adj"]
    VD = set(range(T["V"])) - {v0}
    u0, u1, u2, u3, u4 = u5
    w = lock_wall_22(T, v0, u5, can)
    E, O, S, Pi = w["E"], w["O"], w["S"], w["Pi"]
    # (a) one outer region, connected, holding the four other ring vertices
    assert {u0, u1, u3, u4} <= O and comp_in(adj, v0, u0, O) == O
    # (b) outer frontier = connected {1,2}-chain through u1 and u3, hence inside the lock component C_{1,2}(u1)
    assert {u1, u3} <= S and all(can[x] in (1, 2) for x in S) and comp_in(adj, v0, u1, S) == S
    C12 = kempe_comp(adj, v0, can, u1, (1, 2))
    assert S <= C12
    # (c) pocket of the lock component = E + holes, meets the ring only in u2, and its D-boundary is exactly S
    assert comp_in(adj, v0, u2, VD - C12) == Pi and Pi & set(u5) == {u2}
    assert {y for x in Pi for y in adj[x] if y != v0 and y not in Pi} == S
    # (d) trichotomy of {0,3}-components: E itself / island inside a hole / outer (beyond the wall)
    seen, n_isl, n_out = set(E), 0, 0
    for v in sorted(VD):
        if can[v] in (0, 3) and v not in seen:
            H = kempe_comp(adj, v0, can, v, (0, 3))
            seen |= H
            if H <= Pi - E:
                assert not (H & set(u5))
                n_isl += 1
            else:
                assert H <= O - S
                n_out += 1
    return w, n_isl, n_out


def add_pocket_cuts_22(s, T: dict, v0: int, cyc: list[int], Cvar, Fvar, cols: list[list[int]], guard: int | None = None) -> int:
    """Lazy exact cuts for the C1-POCKET relaxation (Theorem 22 wall opacity, NO connectedness, NO depth bound):
    every vertex changing colour at step t must lie in the pocket Pi_t of the lock component C_{1,2}(u1(t)).

    For a model whose step t recolours v outside Pi_t with innermost wall S_t = N_D(Pi_t), add
        guard & F(t,v)  ->  some w in S_t carries an active colour {a_t, b_t} at time t.
    Sound for every assignment: if all of S_t keeps colours {1,2} then (D[S_t] connected, u1 in S_t)
    S_t <= C'_{1,2}(u1), so the new pocket lies inside the component of u2 in D - S_t = Pi_t, which misses v.
    """
    L = len(cols)
    adj = T["adj"]
    VD = set(range(T["V"])) - {v0}
    bcols, swaps = ueno_schedule(L)
    cuts = 0
    for t in range(L):
        i0, i1, i2, i3, i4, a_t, b_t = swaps[t]
        u1, u2 = cyc[i1], cyc[i2]
        nxt = cols[(t + 1) % L]
        flipped = {v for v in VD if cols[t][v] != nxt[v]}
        C12 = kempe_comp(adj, v0, cols[t], u1, (bcols[t][i1], bcols[t][i3]))
        Pi = comp_in(adj, v0, u2, VD - C12)
        bad = flipped - Pi
        if bad:
            S = {y for x in Pi for y in adj[x] if y != v0 and y not in Pi}
            assert comp_in(adj, v0, u1, S) == S, "Theorem 22(b) violated: wall not connected"
            wall_lits = [Cvar(t, w, a_t) for w in sorted(S)] + [Cvar(t, w, b_t) for w in sorted(S)]
            for v in sorted(bad):
                s.add_clause(([-guard] if guard else []) + [-Fvar(t, v)] + wall_lits)
                cuts += 1
    return cuts


def make_closed_true_ueno_20_solver(T: dict, v0: int, cyc: list[int], MD: int = 18, tether: bool = True):
    """Build fast incremental CaDiCaL solver for closed TRUE Ueno 20-cycles with Dvar connectedness.

    tether=True : E_t connected, every flipped vertex within E_t-distance <= MD of u2(t).  NOTE: MD is a depth
                  bound on E_t; UNSAT answers are exact only if no closed cycle has a deeper E_t (true for
                  Errera: |V(D)|=16 <= MD; SAT-verified exact on T67).  Prefer the truncation-free route below.
    tether=False: pure C1-STRONG (flip set = any union of {a_t,b_t}-Kempe components containing u2(t) and no
                  other ring vertex).  Combine with `add_pocket_cuts_22` for the exact C1-POCKET relaxation;
                  TRUE <= C1-POCKET <= C1-STRONG, so C1-POCKET UNSAT certificates need no depth bound at all.
    """
    V = T["V"]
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
    for t in range(L):
        i0, i1, i2, i3, i4, a_t, b_t = swaps20[t]
        u2_v = cyc[i2]
        nt = (t + 1) % L
        for j in range(5):
            s.add_clause([Cvar(t, cyc[j], bcols20[t][j])])
            s.add_clause([Fvar(t, cyc[j])] if j == i2 else [-Fvar(t, cyc[j])])
        for v in range(V):
            if v == v0:
                continue
            s.add_clause([Cvar(t, v, c) for c in range(4)])
            for c1 in range(4):
                for c2 in range(c1 + 1, 4):
                    s.add_clause([-Cvar(t, v, c1), -Cvar(t, v, c2)])
            s.add_clause([-Cvar(t, v, 0), -Svar(t, v)])
            s.add_clause([-Cvar(t, v, 1), -Svar(t, v)])
            s.add_clause([-Cvar(t, v, 2), Svar(t, v)])
            s.add_clause([-Cvar(t, v, 3), Svar(t, v)])
            for c in range(4):
                if c in (a_t, b_t):
                    oc = b_t if c == a_t else a_t
                    s.add_clause([-Cvar(t, v, c), -Fvar(t, v), Cvar(nt, v, oc)])
                    s.add_clause([-Cvar(t, v, c), Fvar(t, v), Cvar(nt, v, c)])
                else:
                    s.add_clause([-Cvar(t, v, c), -Fvar(t, v)])
                    s.add_clause([-Cvar(t, v, c), Cvar(nt, v, c)])
            if not tether:
                continue
            s.add_clause([Dvar(t, v, 0)] if v == u2_v else [-Dvar(t, v, 0)])
            s.add_clause([-Fvar(t, v), Dvar(t, v, MD)])
            nbs = [w for w in adj[v] if w != v0]
            for d in range(1, MD + 1):
                s.add_clause([-Dvar(t, v, d), Fvar(t, v)])
                s.add_clause([-Dvar(t, v, d), Dvar(t, v, d - 1)] + [Dvar(t, w, d - 1) for w in nbs])
        for u in range(V):
            if u == v0:
                continue
            for w in adj[u]:
                if w > u and w != v0:
                    for c in range(4):
                        s.add_clause([-Cvar(t, u, c), -Cvar(t, w, c)])
                    for ca, cb in ((a_t, b_t), (b_t, a_t)):
                        s.add_clause([-Cvar(t, u, ca), -Cvar(t, w, cb), -Fvar(t, u), Fvar(t, w)])
                        s.add_clause([-Cvar(t, u, ca), -Cvar(t, w, cb), Fvar(t, u), -Fvar(t, w)])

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
