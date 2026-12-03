#!/usr/bin/env python3
"""Standalone Zero-Dependency Verifier for the V = 19 I6C Counterexample to Law 3C-L1.

Pure Python 3 standard library only (ZERO imports from NewIdeas/archive or scratch).

Verifies from first principles that the 19-vertex triangulation T below:
  1. Is a simple spherical triangulation (V=19, E=51, F=34, V-E+F=2, deg seq 5^14 6^3 7^2,
     valid orientable spherical rotation system).
  2. Is 5-connected (kappa(T) = 5, zero separating 3- or 4-cycles) AND internally 6-connected
     (I6C: zero nontrivial 5-cuts across all C(19, 5) = 11,628 vertex 5-subsets).
  3. Admits the proper 4-coloring c_start of T \\ {(0, 3)} (c_start(0) = c_start(3) = 0,
     teams {0,3}|{1,2}, Regime B dual matching M containing bridge (0, 3)*) and the proper
     4-coloring c_target of T (teams {0,1}|{2,3}, Tait matching M* avoiding bridge (0, 3)*)
     with |comps(M ^ M*)| = 2.
  4. Falsifies Law 3C-L1 (and its stronger weakening [R5b]): across ALL bridge-avoiding
     Tait matchings M** at 1-cycle Tait-polytope distance from M* (|comps(M* ^ M**)| = 1,
     (0, 3)* not in M**), NONE reduces |comps(M ^ M**)| to 1. Verified independently by
     BOTH exhaustive 4-coloring enumeration of T AND direct alternating-cycle enumeration
     from M* in T*.
  5. Still admits direct 1-cycle Tait repairs M_exist from M (|comps(M ^ M_exist)| = 1,
     (0, 3)* not in M_exist).
"""

from __future__ import annotations

import itertools
import sys
import time
from collections import Counter, defaultdict, deque

FACES_STR = (
    "0-17-2, 0-2-3, 0-3-4, 0-4-16, 0-16-17, "
    "1-16-7, 1-7-14, 1-14-8, 1-8-17, 1-17-16, "
    "2-17-8, 2-8-9, 2-9-3, 3-9-10, 3-10-4, "
    "4-10-11, 4-11-5, 4-5-16, 5-11-12, 5-12-6, "
    "5-6-16, 6-12-13, 6-13-7, 6-7-16, 7-13-14, "
    "8-14-15, 8-15-18, 8-18-9, 9-18-10, 10-18-11, "
    "11-18-15, 11-15-12, 12-15-13, 13-15-14"
)
DELETED_EDGE = (0, 3)
START_COLORING_STR = "0220210101303231312"   # teams {0,3} vs {1,2}
TARGET_COLORING_STR = "0023210130132320312"  # teams {0,1} vs {2,3}


def norm_edge(u: int, v: int) -> tuple[int, int]:
    return (u, v) if u < v else (v, u)


def parse_faces(s: str) -> list[tuple[int, int, int]]:
    faces = []
    for tok in s.split(","):
        a, b, c = (int(x) for x in tok.strip().split("-"))
        faces.append((a, b, c))
    return faces


def is_connected_after_removal(n: int, adj: list[set[int]], removed: set[int]) -> tuple[bool, list[int]]:
    remaining = [v for v in range(n) if v not in removed]
    if not remaining:
        return True, []
    visited = set()
    comp_sizes = []
    for start in remaining:
        if start in visited:
            continue
        q = deque([start])
        visited.add(start)
        size = 0
        while q:
            u = q.popleft()
            size += 1
            for w in adj[u]:
                if w not in removed and w not in visited:
                    visited.add(w)
                    q.append(w)
        comp_sizes.append(size)
    return len(comp_sizes) == 1, sorted(comp_sizes)


def verify_triangulation_and_rotation(faces: list[tuple[int, int, int]]):
    verts = sorted({v for f in faces for v in f})
    assert verts == list(range(19)), f"Expected vertices 0..18, got {verts}"
    V = len(verts)
    F = len(faces)
    assert F == 34, f"Expected F = 34, got {F}"

    # Check distinct vertices per face and no duplicate face sets
    face_sets = set()
    dir_edge_to_face: dict[tuple[int, int], int] = {}
    undir_edge_faces: dict[tuple[int, int], list[int]] = defaultdict(list)

    for fi, (a, b, c) in enumerate(faces):
        assert len({a, b, c}) == 3, f"Degenerate face {fi}: {(a, b, c)}"
        fs = frozenset((a, b, c))
        assert fs not in face_sets, f"Duplicate face {fs}"
        face_sets.add(fs)
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edge_to_face, (
                f"Directed edge {(u, v)} appears twice (non-orientable or inconsistent orientation)"
            )
            dir_edge_to_face[(u, v)] = fi
            undir_edge_faces[norm_edge(u, v)].append(fi)

    # Every undirected edge must appear in exactly 2 faces with opposite orientations
    E = len(undir_edge_faces)
    assert E == 51, f"Expected E = 51, got {E}"
    assert 3 * F == 2 * E, "Triangulation face-edge incidence failed"
    assert V - E + F == 2, f"Euler formula failed: {V} - {E} + {F} != 2"

    adj: list[set[int]] = [set() for _ in range(V)]
    for (u, v), flist in undir_edge_faces.items():
        assert len(flist) == 2, f"Edge {(u, v)} incident to {len(flist)} faces"
        assert (u, v) in dir_edge_to_face and (v, u) in dir_edge_to_face, (
            f"Edge {(u, v)} does not have opposite orientations across its 2 faces"
        )
        adj[u].add(v)
        adj[v].add(u)

    # Check degree sequence: 5^14, 6^3, 7^2
    deg_counts = Counter(len(adj[v]) for v in range(V))
    assert deg_counts == {5: 14, 6: 3, 7: 2}, f"Unexpected degree sequence: {deg_counts}"

    # Verify spherical rotation system: around every vertex v, the directed corner map
    # next_nbr[v][u] = w (for oriented face (v, u, w)) must be a SINGLE cycle of length deg(v).
    rot: list[list[int]] = []
    for v in range(V):
        nxt: dict[int, int] = {}
        for a, b, c in faces:
            if a == v:
                nxt[b] = c
            elif b == v:
                nxt[c] = a
            elif c == v:
                nxt[a] = b
        assert set(nxt.keys()) == adj[v] and set(nxt.values()) == adj[v], (
            f"Vertex {v} rotation does not match neighborhood"
        )
        start = min(adj[v])
        cyc = [start]
        cur = nxt[start]
        while cur != start:
            cyc.append(cur)
            cur = nxt[cur]
        assert len(cyc) == len(adj[v]), (
            f"Vertex {v} link splits into multiple cycles (pinch point!)"
        )
        rot.append(cyc)

    # Connectedness
    conn, _ = is_connected_after_removal(V, adj, set())
    assert conn, "Graph is disconnected"

    return V, E, F, adj, undir_edge_faces, rot


def verify_kappa5_and_i6c(V: int, adj: list[set[int]], faces: list[tuple[int, int, int]]):
    # 1. Exhaustive vertex cuts of size 1, 2, 3, 4 -> proves kappa(T) = 5
    for k in range(1, 5):
        for cut in itertools.combinations(range(V), k):
            conn, comps = is_connected_after_removal(V, adj, set(cut))
            assert conn, f"Found {k}-vertex cut {cut} splitting into {comps}"

    # 2. Explicit triangle / separating 3-cycle check
    face_sets = {frozenset(f) for f in faces}
    all_triangles = []
    for a, b, c in itertools.combinations(range(V), 3):
        if b in adj[a] and c in adj[a] and c in adj[b]:
            all_triangles.append(frozenset((a, b, c)))
    assert set(all_triangles) == face_sets, (
        f"Separating 3-cycle detected: {len(all_triangles)} triangles vs {len(face_sets)} faces"
    )

    # 3. Exhaustive 5-cut check across all C(19, 5) = 11,628 subsets -> proves I6C
    deg5_neighborhoods = {frozenset(adj[v]): v for v in range(V) if len(adj[v]) == 5}
    assert len(deg5_neighborhoods) == 14
    disconnected_5cuts = 0
    trivial_5cuts = 0
    nontrivial_5cuts = []
    for cut in itertools.combinations(range(V), 5):
        conn, comps = is_connected_after_removal(V, adj, set(cut))
        if not conn:
            disconnected_5cuts += 1
            cut_fs = frozenset(cut)
            if comps == [1, V - 6] and cut_fs in deg5_neighborhoods:
                trivial_5cuts += 1
            else:
                nontrivial_5cuts.append((cut, comps))
    assert not nontrivial_5cuts, f"Found nontrivial 5-cuts: {nontrivial_5cuts[:5]}"
    assert disconnected_5cuts == 14 and trivial_5cuts == 14, (
        f"Expected exactly 14 trivial 5-cuts, got {disconnected_5cuts} ({trivial_5cuts} trivial)"
    )
    return disconnected_5cuts, len(all_triangles)


def build_dual_graph(faces: list[tuple[int, int, int]], undir_edge_faces: dict[tuple[int, int], list[int]]):
    F = len(faces)
    dual_adj: list[list[int]] = [[] for _ in range(F)]
    primal_to_dual: dict[tuple[int, int], tuple[int, int]] = {}
    dual_to_primal: dict[tuple[int, int], tuple[int, int]] = {}

    for pe, (f1, f2) in undir_edge_faces.items():
        de = norm_edge(f1, f2)
        assert de not in dual_to_primal, f"Parallel dual edges between faces {f1} and {f2}"
        primal_to_dual[pe] = de
        dual_to_primal[de] = pe
        dual_adj[f1].append(f2)
        dual_adj[f2].append(f1)

    for fi in range(F):
        dual_adj[fi].sort()
        assert len(dual_adj[fi]) == 3, f"Dual vertex {fi} has degree {len(dual_adj[fi])} != 3"

    return dual_adj, primal_to_dual, dual_to_primal


def coloring_to_dual_matching(
    coloring: list[int],
    team0: set[int],
    faces: list[tuple[int, int, int]],
    primal_to_dual: dict[tuple[int, int], tuple[int, int]],
) -> frozenset[tuple[int, int]]:
    team = [0 if c in team0 else 1 for c in coloring]
    matching = set()
    for fi, (a, b, c) in enumerate(faces):
        mono = []
        for u, v in ((a, b), (b, c), (c, a)):
            if team[u] == team[v]:
                mono.append(norm_edge(u, v))
        assert len(mono) == 1, f"Face {fi}={(a,b,c)} has {len(mono)} mono-team edges (not NMT)"
        matching.add(primal_to_dual[mono[0]])

    # Verify matching is a genuine perfect matching of all F dual vertices
    covered = set()
    for f1, f2 in matching:
        assert f1 not in covered and f2 not in covered, "Dual matching has incident edges!"
        covered.add(f1)
        covered.add(f2)
    assert len(covered) == len(faces) and len(matching) == len(faces) // 2
    return frozenset(matching)


def sym_diff_cycles(m1: frozenset[tuple[int, int]], m2: frozenset[tuple[int, int]]) -> list[list[int]]:
    diff = m1 ^ m2
    if not diff:
        return []
    sub_adj: dict[int, list[int]] = defaultdict(list)
    for u, v in diff:
        sub_adj[u].append(v)
        sub_adj[v].append(u)
    for u, nbrs in sub_adj.items():
        assert len(nbrs) == 2, f"Symmetric difference is not 2-regular at dual vertex {u}"
    visited = set()
    cycles = []
    for start in sorted(sub_adj):
        if start in visited:
            continue
        cyc = []
        prev = -1
        cur = start
        while True:
            visited.add(cur)
            cyc.append(cur)
            n0, n1 = sub_adj[cur]
            nxt = n0 if n0 != prev else n1
            if nxt == start:
                break
            prev, cur = cur, nxt
        assert len(cyc) % 2 == 0, f"Alternating cycle has odd length {len(cyc)}"
        cycles.append(cyc)
    return cycles


def is_tait_matching(dual_adj: list[list[int]], m: frozenset[tuple[int, int]]) -> bool:
    """A perfect matching M of a cubic graph T* is a Tait matching iff T* \\ M is bipartite (all cycles even)."""
    F = len(dual_adj)
    color = [-1] * F
    for start in range(F):
        if color[start] != -1:
            continue
        color[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            for w in dual_adj[u]:
                if norm_edge(u, w) in m:
                    continue
                if color[w] == -1:
                    color[w] = 1 - color[u]
                    q.append(w)
                elif color[w] == color[u]:
                    return False
    return True


def enumerate_all_canonical_4colorings(V: int, adj: list[set[int]], seed_face: tuple[int, int, int]) -> list[tuple[int, ...]]:
    """Exhaustively enumerate ALL proper 4-colorings of T up to S_4 color permutation
    by fixing the three vertices of seed_face to colors (0, 1, 2)."""
    a, b, c = seed_face
    # Choose a greedy ordering maximizing already-placed neighbors (tightest pruning)
    order = [a, b, c]
    placed = {a, b, c}
    while len(order) < V:
        best = max(
            (v for v in range(V) if v not in placed),
            key=lambda v: (len(adj[v] & placed), len(adj[v]), -v),
        )
        order.append(best)
        placed.add(best)

    prev_nbrs: list[list[int]] = []
    seen = set()
    for v in order:
        prev_nbrs.append([u for u in adj[v] if u in seen])
        seen.add(v)

    col = [-1] * V
    col[a], col[b], col[c] = 0, 1, 2
    results: list[tuple[int, ...]] = []

    def backtrack(idx: int):
        if idx == V:
            results.append(tuple(col))
            return
        v = order[idx]
        forbidden = 0
        for u in prev_nbrs[idx]:
            forbidden |= 1 << col[u]
        for color in range(4):
            if not (forbidden & (1 << color)):
                col[v] = color
                backtrack(idx + 1)
        col[v] = -1

    backtrack(3)
    return results


def enumerate_direct_1cycle_tait_neighbors(
    dual_adj: list[list[int]], m_star: frozenset[tuple[int, int]]
) -> set[frozenset[tuple[int, int]]]:
    """Independent graph-theoretic enumeration of ALL Tait matchings M** at 1-cycle distance
    from M* by finding every M*-alternating simple cycle in T* directly."""
    F = len(dual_adj)
    partner = [-1] * F
    for u, v in m_star:
        partner[u] = v
        partner[v] = u
    non_m_adj: list[list[int]] = [
        [w for w in dual_adj[u] if w != partner[u]] for u in range(F)
    ]

    neighbors: set[frozenset[tuple[int, int]]] = set()

    # Every M*-alternating simple cycle has a unique minimum vertex s; it enters s via M*-edge (partner[s], s)
    # and leaves s via one of its 2 non-M* edges. Fix the direction from s -> partner[s] to break reversal symmetry.
    for s in range(F):
        p_s = partner[s]
        if p_s < s:
            continue  # partner[s] would be smaller than s, so s is not min vertex of this cycle
        visited = {s, p_s}
        path_edges: list[tuple[int, int]] = [norm_edge(s, p_s)]

        def dfs(cur: int):
            # Current step must traverse a non-M* edge out of cur
            for nxt in non_m_adj[cur]:
                if nxt == s:
                    # Closed an alternating cycle of even length >= 4
                    cyc_edges = frozenset(path_edges + [norm_edge(cur, s)])
                    m_new = m_star ^ cyc_edges
                    if is_tait_matching(dual_adj, m_new):
                        neighbors.add(m_new)
                elif nxt > s and nxt not in visited:
                    p_nxt = partner[nxt]
                    if p_nxt > s and p_nxt not in visited:
                        visited.add(nxt)
                        visited.add(p_nxt)
                        path_edges.append(norm_edge(cur, nxt))
                        path_edges.append(norm_edge(nxt, p_nxt))
                        dfs(p_nxt)
                        path_edges.pop()
                        path_edges.pop()
                        visited.remove(p_nxt)
                        visited.remove(nxt)

        dfs(p_s)

    return neighbors


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 78)
    print("Standalone Zero-Dependency Verifier: V = 19 I6C Counterexample to Law 3C-L1")
    print("=" * 78)

    # -------------------------------------------------------------------------
    # Check 1: Simple spherical triangulation, Euler, degree sequence, rotation
    # -------------------------------------------------------------------------
    faces = parse_faces(FACES_STR)
    V, E, F, adj, undir_edge_faces, rot = verify_triangulation_and_rotation(faces)
    print(f"[PASS 1a] Simple spherical triangulation verified:")
    print(f"          V = {V}, E = {E}, F = {F}, V - E + F = {V - E + F}")
    print(f"          Degree sequence = 5^14, 6^3, 7^2; orientable single-cycle links at all {V} vertices.")

    # Check 1b: kappa = 5 and I6C
    triv5, n_tri = verify_kappa5_and_i6c(V, adj, faces)
    print(f"[PASS 1b] Connectivity & I6C verified exhaustively:")
    print(f"          Zero vertex cuts of size <= 4 => kappa(T) = 5 (all {n_tri} triangles facial, 0 separating 3/4-cycles).")
    print(f"          All C(19,5) = 11,628 5-subsets checked: {triv5} trivial deg-5 vertex links, 0 nontrivial 5-cuts (strict I6C).")

    # -------------------------------------------------------------------------
    # Check 2: Start and target colorings
    # -------------------------------------------------------------------------
    c_start = [int(ch) for ch in START_COLORING_STR]
    c_target = [int(ch) for ch in TARGET_COLORING_STR]
    assert len(c_start) == V and set(c_start) <= {0, 1, 2, 3}
    assert len(c_target) == V and set(c_target) <= {0, 1, 2, 3}

    del_e = norm_edge(*DELETED_EDGE)
    assert del_e in undir_edge_faces, f"Deleted edge {del_e} is not in T"
    assert c_start[del_e[0]] == 0 and c_start[del_e[1]] == 0, "Expected c_start(0) == c_start(3) == 0"
    for u, v in undir_edge_faces:
        if (u, v) != del_e:
            assert c_start[u] != c_start[v], f"Start coloring improper on edge {(u, v)}"
        assert c_target[u] != c_target[v], f"Target coloring improper on edge {(u, v)}"

    print(f"[PASS 2]  Colorings verified:")
    print(f"          c_start  = {START_COLORING_STR} (proper on T \\ {{0-3}}, c(0)=c(3)=0)")
    print(f"          c_target = {TARGET_COLORING_STR} (proper on all of T, c(0)={c_target[0]}, c(3)={c_target[3]})")

    # -------------------------------------------------------------------------
    # Check 3: Dual matchings M (Regime B) and M* (Tait), and k(M, M*) = 2
    # -------------------------------------------------------------------------
    dual_adj, primal_to_dual, dual_to_primal = build_dual_graph(faces, undir_edge_faces)
    bridge = primal_to_dual[del_e]

    M = coloring_to_dual_matching(c_start, {0, 3}, faces, primal_to_dual)
    M_star = coloring_to_dual_matching(c_target, {0, 1}, faces, primal_to_dual)

    assert bridge in M, "Bridge (0,3)* must belong to Regime B matching M"
    assert bridge not in M_star, "Bridge (0,3)* must NOT belong to target Tait matching M*"
    assert is_tait_matching(dual_adj, M_star), "M* must be a Tait matching of T*"
    # Also verify M is NOT a Tait matching (since c_start is monochromatic on (0,3))
    M_is_tait = is_tait_matching(dual_adj, M)

    cycs_M_Mstar = sym_diff_cycles(M, M_star)
    k_init = len(cycs_M_Mstar)
    assert k_init == 2, f"Expected k(M, M*) = 2, got {k_init}"
    cyc_info = []
    for cyc in cycs_M_Mstar:
        edges = {norm_edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))}
        has_br = bridge in edges
        cyc_info.append((len(cyc), "bridge-cycle" if has_br else "off-bridge-cycle"))
    print(f"[PASS 3]  Dual matchings M and M* verified:")
    print(f"          bridge (0,3)* = dual edge {bridge} (in M: True, in M*: False; M Tait?: {M_is_tait})")
    print(f"          |comps(M ^ M*)| = {k_init}, cycles = {cyc_info}")

    # -------------------------------------------------------------------------
    # Check 4: Exhaustive enumeration of ALL proper 4-colorings & 1-cycle Tait neighbors
    # -------------------------------------------------------------------------
    canon_colorings = enumerate_all_canonical_4colorings(V, adj, faces[0])
    pairings = ({0, 1}, {0, 2}, {0, 3})
    all_tait_matchings: dict[frozenset[tuple[int, int]], tuple[tuple[int, ...], set[int]]] = {}
    for col in canon_colorings:
        for team0 in pairings:
            m = coloring_to_dual_matching(list(col), team0, faces, primal_to_dual)
            assert is_tait_matching(dual_adj, m)
            if m not in all_tait_matchings:
                all_tait_matchings[m] = (col, team0)

    assert M_star in all_tait_matchings, "Target M* missing from exhaustive Tait matching list!"

    # Method A: filter ALL_TAIT for 1-cycle neighbors of M*
    tait_1cyc_all_A = {
        m for m in all_tait_matchings if len(sym_diff_cycles(M_star, m)) == 1
    }
    # Method B: direct alternating-cycle DFS in T* from M*
    tait_1cyc_all_B = enumerate_direct_1cycle_tait_neighbors(dual_adj, M_star)
    assert tait_1cyc_all_A == tait_1cyc_all_B, (
        f"Discrepancy between 4-coloring enumeration ({len(tait_1cyc_all_A)}) "
        f"and direct alternating-cycle DFS ({len(tait_1cyc_all_B)})!"
    )

    bridge_avoiding_1cyc = [m for m in tait_1cyc_all_A if bridge not in m]
    bridge_hitting_1cyc = [m for m in tait_1cyc_all_A if bridge in m]

    k_dist_avoid = Counter(len(sym_diff_cycles(M, m)) for m in bridge_avoiding_1cyc)
    assert k_dist_avoid.get(1, 0) == 0, (
        f"Law 3C-L1 NOT falsified: found {k_dist_avoid[1]} bridge-avoiding 1-cycle neighbors with k=1!"
    )

    # Also compute exact shortest Tait-polytope distance from M* to the k(M, .) = 1 bridge-avoiding set
    k1_bridge_avoiding = [
        m for m in all_tait_matchings if bridge not in m and len(sym_diff_cycles(M, m)) == 1
    ]
    # Check if any 2-step path M* -> M1 -> M2 (bridge-avoiding) reaches k = 1
    min_tait_dist_to_k1 = None
    if k1_bridge_avoiding:
        k1_set = set(k1_bridge_avoiding)
        visited_m = {M_star: 0}
        q = deque([M_star])
        # BFS over bridge-avoiding Tait matchings via 1-cycle edges
        all_avoid = [m for m in all_tait_matchings if bridge not in m]
        while q:
            cur = q.popleft()
            d = visited_m[cur]
            if cur in k1_set:
                min_tait_dist_to_k1 = d
                break
            if d >= 2:
                continue
            for nxt in all_avoid:
                if nxt not in visited_m and len(sym_diff_cycles(cur, nxt)) == 1:
                    visited_m[nxt] = d + 1
                    q.append(nxt)

    print(f"[PASS 4]  Exhaustive Law 3C-L1 falsification verified (2 independent methods agree):")
    print(f"          Canonical proper 4-colorings of T (up to S_4)    = {len(canon_colorings)}")
    print(f"          Total distinct Tait matchings of T*              = {len(all_tait_matchings)}")
    print(f"          Total 1-cycle Tait neighbors M** of M*           = {len(tait_1cyc_all_A)} "
          f"(bridge-avoiding: {len(bridge_avoiding_1cyc)}, bridge-hitting: {len(bridge_hitting_1cyc)})")
    print(f"          Distribution of |comps(M ^ M**)| on ALL {len(bridge_avoiding_1cyc)} bridge-avoiding 1-cycle neighbors:")
    for kval in sorted(k_dist_avoid):
        print(f"            k = {kval}: {k_dist_avoid[kval]}")
    print(f"          Count with k = 1: {k_dist_avoid.get(1, 0)}  ==>  LAW 3C-L1 (and [R5b]) FALSIFIED!")
    print(f"          Min bridge-avoiding 1-cycle Tait-polytope distance from M* to k=1: {min_tait_dist_to_k1}")

    # -------------------------------------------------------------------------
    # Check 5: Confirm direct 1-cycle repair from M exists
    # -------------------------------------------------------------------------
    assert len(k1_bridge_avoiding) > 0, "Expected at least one direct 1-cycle repair M_exist from M!"
    M_exist = min(k1_bridge_avoiding, key=lambda m: len(sym_diff_cycles(M, m)[0]))
    col_exist, team0_exist = all_tait_matchings[M_exist]
    cyc_exist = sym_diff_cycles(M, M_exist)
    assert len(cyc_exist) == 1
    assert bridge not in M_exist
    print(f"[PASS 5]  Direct 1-cycle repair from M verified:")
    print(f"          Total bridge-avoiding Tait matchings with k(M, M_exist) = 1: {len(k1_bridge_avoiding)}")
    print(f"          Shortest witness M_exist: 4-coloring = {''.join(map(str, col_exist))}, "
          f"team0 = {sorted(team0_exist)}, single cycle length = {len(cyc_exist[0])}")

    dt = time.perf_counter() - t0
    print("-" * 78)
    print(f"ALL 5 CHECKS PASSED IN {dt:.3f}s (EXIT 0)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
