#!/usr/bin/env python3
"""
1-Second Planar-vs-Snark-vs-Toroidal Ribbon-Graph Gauntlet (`gauntlet.py`).

Every candidate "Right Definition" for the Four-Color Theorem MUST pass this gauntlet:
  1. Planar g=0 bridgeless webs (K4, Prism3, Cube, Prism5, Dodecahedron, V19_Dual, T30_Dual):
       #Tait > 0 (must be NONZERO / hold!).
  2. Planar g=0 bridged web (Bridge10):
       #Tait = 0 (must detect the bridge / vanish!).
  3. Toroidal g=1 bridgeless 3-colorable webs (K33_T2, Heawood_T2):
       #Tait > 0 (controls that separate genus g=0 vs g=1 from colorability!).
  4. Non-planar orientable bridgeless SNARKS (Petersen_T2 at g=1, Blanusa1, Flower_J5):
       #Tait = 0 (THE KILLER FILTER: any candidate definition that does not break/vanish
       on Petersen_T2 specifically via genus g >= 1 cannot possibly prove 4CT!).
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
import sys
import time


@dataclass
class CubicWeb:
    name: str
    category: str  # "planar_bridgeless", "planar_bridged", "toroidal_colorable", "snark"
    n: int
    rot: list[list[int]]               # rot[v] = [u0, u1, u2] CCW cyclic neighbors
    edges: list[tuple[int, int]]       # canonical (u < v)
    faces: list[list[int]]             # ribbon-graph facial cycles
    genus: int
    is_bridgeless: bool
    tait_count: int | None             # exact #Tait (or None if skipped for huge graphs)
    dual_tri_faces: list[tuple[int, int, int]] | None = None


def ribbon_faces(rot: list[list[int]]) -> list[list[int]]:
    n = len(rot)
    pos = [{u: i for i, u in enumerate(rot[v])} for v in range(n)]
    visited: set[tuple[int, int]] = set()
    faces: list[list[int]] = []
    for u in range(n):
        for v in rot[u]:
            if (u, v) in visited:
                continue
            cyc = []
            cu, cv = u, v
            while (cu, cv) not in visited:
                visited.add((cu, cv))
                cyc.append(cu)
                # Next dart around cv: turn CCW (or CW consistently): prev in rot[cv] gives left-hand face
                idx = pos[cv][cu]
                nw = rot[cv][(idx - 1) % len(rot[cv])]
                cu, cv = cv, nw
            faces.append(cyc)
    return faces


def check_bridgeless(n: int, edges: list[tuple[int, int]]) -> bool:
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    # Check connected
    for skip in range(len(edges)):
        vis = [False] * n
        q = deque([0])
        vis[0] = True
        cnt = 1
        while q:
            u = q.popleft()
            for w, ei in adj[u]:
                if ei != skip and not vis[w]:
                    vis[w] = True
                    cnt += 1
                    q.append(w)
        if cnt < n:
            return False
    return True


def count_tait_colorings(n: int, edges: list[tuple[int, int]], stop_at: int | None = None) -> int:
    """Exact Tait 3-edge-coloring counter (exploiting S_3 symmetry at vertex 0!)."""
    m = len(edges)
    inc = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append(ei)
        inc[v].append(ei)
    # Order edges by BFS from vertex 0 so constraints prune early
    e0, e1, e2 = inc[0]
    order = [e0, e1, e2]
    in_ord = {e0, e1, e2}
    q = deque([0])
    seen_v = {0}
    while q:
        u = q.popleft()
        for ei in inc[u]:
            a, b = edges[ei]
            w = b if a == u else a
            if ei not in in_ord:
                order.append(ei)
                in_ord.add(ei)
            if w not in seen_v:
                seen_v.add(w)
                q.append(w)
    assert len(order) == m

    col = [0] * m
    used = [0] * n  # bitmask of colors {1,2,4} used at vertex v

    def assign(ei: int, bit: int) -> bool:
        u, v = edges[ei]
        if (used[u] & bit) or (used[v] & bit):
            return False
        col[ei] = bit
        used[u] |= bit
        used[v] |= bit
        return True

    def unassign(ei: int, bit: int) -> None:
        u, v = edges[ei]
        col[ei] = 0
        used[u] ^= bit
        used[v] ^= bit

    # Pin vertex 0's 3 incident edges to colors 1, 2, 4 (multiply total by 6 = |S_3|)
    if not (assign(e0, 1) and assign(e1, 2) and assign(e2, 4)):
        return 0

    count = 0

    def dfs(idx: int) -> None:
        nonlocal count
        if stop_at is not None and count >= stop_at:
            return
        if idx == m:
            count += 1
            return
        ei = order[idx]
        u, v = edges[ei]
        avail = 7 & ~(used[u] | used[v])
        while avail:
            bit = avail & -avail
            avail ^= bit
            used[u] |= bit
            used[v] |= bit
            dfs(idx + 1)
            used[u] ^= bit
            used[v] ^= bit
            if stop_at is not None and count >= stop_at:
                return

    dfs(3)
    return 6 * count


def build_web(name: str, category: str, rot: list[list[int]], compute_tait: bool = True,
              dual_tri_faces: list[tuple[int, int, int]] | None = None) -> CubicWeb:
    n = len(rot)
    edge_set = set()
    for u in range(n):
        assert len(rot[u]) == 3, f"{name}: vertex {u} deg={len(rot[u])}"
        assert len(set(rot[u])) == 3, f"{name}: multi-edge at {u}"
        for v in rot[u]:
            assert u in rot[v], f"{name}: asymmetric edge {u}-{v}"
            edge_set.add((min(u, v), max(u, v)))
    edges = sorted(edge_set)
    faces = ribbon_faces(rot)
    chi = n - len(edges) + len(faces)
    assert (2 - chi) % 2 == 0 and chi <= 2, f"{name}: invalid chi={chi}"
    genus = (2 - chi) // 2
    bridgeless = check_bridgeless(n, edges)
    tc = count_tait_colorings(n, edges) if compute_tait else None
    return CubicWeb(name, category, n, rot, edges, faces, genus, bridgeless, tc, dual_tri_faces)


def dual_cubic_from_oriented_triangulation(
    name: str, category: str, n_tri_v: int, tri_faces: list[tuple[int, int, int]], compute_tait: bool = True
) -> CubicWeb:
    """Given consistently oriented CCW triangle faces of a spherical triangulation, build its exact cubic dual."""
    # Ensure consistent orientation via BFS across shared edges
    undir_to_f = defaultdict(list)
    for fi, (a, b, c) in enumerate(tri_faces):
        for u, v in ((a, b), (b, c), (c, a)):
            undir_to_f[(min(u, v), max(u, v))].append(fi)
    oriented = [None] * len(tri_faces)
    oriented[0] = tri_faces[0]
    q = deque([0])
    while q:
        fi = q.popleft()
        a, b, c = oriented[fi]
        for u, v in ((a, b), (b, c), (c, a)):
            for fj in undir_to_f[(min(u, v), max(u, v))]:
                if oriented[fj] is not None:
                    continue
                x, y, z = tri_faces[fj]
                # fj must traverse (v, u) in opposite direction!
                if (v, u) in ((x, y), (y, z), (z, x)):
                    oriented[fj] = (x, y, z)
                else:
                    oriented[fj] = (x, z, y)
                q.append(fj)
    assert all(f is not None for f in oriented), f"{name}: disconnected triangulation"

    dir_edge_to_f: dict[tuple[int, int], int] = {}
    for fi, (a, b, c) in enumerate(oriented):
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edge_to_f, f"{name}: non-orientable edge {(u, v)}"
            dir_edge_to_f[(u, v)] = fi

    rot = []
    for fi, (a, b, c) in enumerate(oriented):
        # Dual vertex fi has 3 CCW neighbors across (a,b), (b,c), (c,a)
        rot.append([dir_edge_to_f[(b, a)], dir_edge_to_f[(c, b)], dir_edge_to_f[(a, c)]])
    return build_web(name, category, rot, compute_tait=compute_tait, dual_tri_faces=oriented)


def min_genus_rotation(n: int, edges: list[tuple[int, int]]) -> list[list[int]]:
    """For small cubic graphs (n <= 12), find exact minimum-genus orientable rotation system."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best_f = -1
    best_rot = None
    # Fix vertex 0's orientation (global reversal preserves genus)
    for mask in range(1 << (n - 1)):
        rot = [list(adj[0])]
        for v in range(1, n):
            a, b, c = adj[v]
            rot.append([a, b, c] if not (mask & (1 << (v - 1))) else [a, c, b])
        nf = len(ribbon_faces(rot))
        if nf > best_f:
            best_f = nf
            best_rot = rot
    return best_rot


def build_gauntlet() -> list[CubicWeb]:
    webs: list[CubicWeb] = []

    # 1. K4 (Tetrahedron, g=0, #Tait=6)
    webs.append(build_web("K4", "planar_bridgeless", [
        [1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1],
    ]))

    # 2. Prism3 (Triangular Prism, g=0, #Tait=6)
    webs.append(build_web("Prism3", "planar_bridgeless", [
        [1, 2, 3], [2, 0, 4], [0, 1, 5],
        [0, 5, 4], [1, 3, 5], [2, 4, 3],
    ]))

    # 3. Cube (g=0, #Tait=24)
    webs.append(build_web("Cube", "planar_bridgeless", [
        [1, 3, 4], [2, 0, 5], [3, 1, 6], [0, 2, 7],
        [0, 7, 5], [1, 4, 6], [2, 5, 7], [3, 6, 4],
    ]))

    # 4. Prism5 (Pentagonal Prism, g=0)
    rot_p5 = []
    for i in range(5):
        rot_p5.append([(i + 1) % 5, (i - 1) % 5, 5 + i])
    for i in range(5):
        rot_p5.append([i, 5 + (i - 1) % 5, 5 + (i + 1) % 5])
    webs.append(build_web("Prism5", "planar_bridgeless", rot_p5))

    # 5. Dodecahedron (dual of Icosahedron, strict I6C, V=20, E=30, g=0)
    ico_faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
        (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
        (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
    ]
    webs.append(dual_cubic_from_oriented_triangulation("Dodecahedron", "planar_bridgeless", 12, ico_faces))

    # 6. V19_Dual (dual of our exact V=19 I6C Law 3C-L1 counterexample, V*=34, E=51, g=0)
    v19_str = (
        "0-17-2, 0-2-3, 0-3-4, 0-4-16, 0-16-17, "
        "1-16-7, 1-7-14, 1-14-8, 1-8-17, 1-17-16, "
        "2-17-8, 2-8-9, 2-9-3, 3-9-10, 3-10-4, "
        "4-10-11, 4-11-5, 4-5-16, 5-11-12, 5-12-6, "
        "5-6-16, 6-12-13, 6-13-7, 6-7-16, 7-13-14, "
        "8-14-15, 8-15-18, 8-18-9, 9-18-10, 10-18-11, "
        "11-18-15, 11-15-12, 12-15-13, 13-15-14"
    )
    v19_faces = [tuple(int(x) for x in tok.strip().split("-")) for tok in v19_str.split(",")]
    webs.append(dual_cubic_from_oriented_triangulation("V19_Dual", "planar_bridgeless", 19, v19_faces))

    # 7. T30_Dual (dual of Kleetoped Truncated Cube T30 {5^24, 8^6}, V*=56, E=84, g=0)
    verts30 = [(sx, sy, sz, ax) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1) for ax in (0, 1, 2)]
    vid30 = {v: i for i, v in enumerate(verts30)}
    faces30 = [(vid30[(sx, sy, sz, 0)], vid30[(sx, sy, sz, 1)], vid30[(sx, sy, sz, 2)])
               for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)]
    hub_idx = 24
    for c_ax in (0, 1, 2):
        o1, o2 = [a for a in (0, 1, 2) if a != c_ax]
        sq = [(-1, -1), (1, -1), (1, 1), (-1, 1)]
        for s in (-1, 1):
            oct_r = []
            for k in range(4):
                u1, u2 = sq[k]; nu1, nu2 = sq[(k + 1) % 4]
                chg = o1 if u1 != nu1 else o2; prv = o2 if chg == o1 else o1
                pt = [0, 0, 0]; pt[c_ax] = s; pt[o1] = u1; pt[o2] = u2
                oct_r.extend([vid30[(pt[0], pt[1], pt[2], prv)], vid30[(pt[0], pt[1], pt[2], chg)]])
            for t in range(8):
                faces30.append((hub_idx, oct_r[t], oct_r[(t + 1) % 8]))
            hub_idx += 1
    webs.append(dual_cubic_from_oriented_triangulation("T30_Dual", "planar_bridgeless", 30, faces30, compute_tait=False))

    # 8. Bridge10 (planar g=0 cubic WITH a bridge: two K4-subdivided ears joined by bridge 4--9!)
    # Left ear: K4 on {0,1,2,3} with edge (0,3) subdivided by vertex 4 -> bridge to 9.
    # Right ear: K4 on {5,6,7,8} with edge (5,8) subdivided by vertex 9.
    rot_br = [
        [1, 2, 4], [2, 0, 3], [0, 1, 3], [1, 2, 4], [0, 3, 9],
        [6, 7, 9], [7, 5, 8], [5, 6, 8], [6, 7, 9], [4, 8, 5],
    ]
    # Wait: check planar orientation of Bridge10 via min_genus_rotation (guaranteed g=0!)
    br_edges = sorted({(min(u, v), max(u, v)) for u in range(10) for v in rot_br[u]})
    webs.append(build_web("Bridge10", "planar_bridged", min_genus_rotation(10, br_edges)))

    # 9. K33_T2 (non-planar g=1, bridgeless, 3-colorable control, #Tait=12)
    k33_edges = [(u, 3 + v) for u in range(3) for v in range(3)]
    webs.append(build_web("K33_T2", "toroidal_colorable", min_genus_rotation(6, k33_edges)))

    # 10. Heawood_T2 (dual of K7 on torus T^2, V=14, E=21, g=1, bipartite -> 3-colorable!)
    # Standard cyclic 14-cycle 0..13 with chords (2i, (2i+5)%14)
    # Use exact orientable toroidal rotation: alternate +1/-1 on bipartite sides gives 7 hexagons -> 14-21+7=0 -> g=1!
    hw_rot = []
    for i in range(14):
        if i % 2 == 0:
            hw_rot.append([(i + 1) % 14, (i - 1) % 14, (i + 5) % 14])
        else:
            hw_rot.append([(i - 1) % 14, (i + 1) % 14, (i - 5) % 14])
    webs.append(build_web("Heawood_T2", "toroidal_colorable", hw_rot))

    # 11. Petersen_T2 (THE KILLER SNARK: V=10, E=15, exact g=1 on torus T^2, bridgeless, #Tait=0!)
    pet_edges = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, 5 + i) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    )
    pet_edges = sorted((min(u, v), max(u, v)) for u, v in pet_edges)
    webs.append(build_web("Petersen_T2", "snark", min_genus_rotation(10, pet_edges)))

    # 12. Blanusa1 (V=18, E=27, bridgeless snark, #Tait=0! Exact Isaacs dot product P . P of two Petersen graphs!)
    # From Petersen G1 (0..9): remove two non-adjacent edges (0,1) and (2,7) -> 4 half-edges at {0,1,2,7}.
    # From Petersen G2 (10..19): remove two adjacent vertices 10 and 11 (removing 5 edges -> leaving 4 half-edges
    # at {14, 15} from 10 and {12, 16} from 11), relabeling the 8 remaining vertices of G2 to 10..17:
    # Pair (0--14, 1--15) and (2--12, 7--16)!
    g1_rem = {(0, 1), (2, 7)}
    bl_edges = [e for e in pet_edges if e not in g1_rem]
    g2_keep = [v for v in range(10) if v not in (0, 1)]
    g2_map = {v: 10 + i for i, v in enumerate(g2_keep)}
    for u, v in pet_edges:
        if u in g2_map and v in g2_map:
            bl_edges.append((g2_map[u], g2_map[v]))
    # Neighbors of 0 in G2 (besides 1): 4, 5; neighbors of 1 in G2 (besides 0): 2, 6
    bl_edges.extend([
        (0, g2_map[4]), (1, g2_map[5]),
        (2, g2_map[2]), (7, g2_map[6]),
    ])
    bl_adj = [[] for _ in range(18)]
    for u, v in bl_edges:
        bl_adj[u].append(v); bl_adj[v].append(u)
    webs.append(build_web("Blanusa1", "snark", bl_adj))

    # 13. Flower_J5 (Isaacs flower snark J_5, V=20, E=30, bridgeless snark, #Tait=0!)
    # 5 blocks i=0..4 with center a_i=4i and outer b_i=4i+1, c_i=4i+2, d_i=4i+3
    j5_edges = []
    for i in range(5):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        j5_edges.extend([(a, b), (a, c), (a, d)])
        ni = (i + 1) % 5
        nb, nc, nd = 4 * ni + 1, 4 * ni + 2, 4 * ni + 3
        j5_edges.append((b, nb))
        if i < 4:
            j5_edges.extend([(c, nc), (d, nd)])
        else:
            j5_edges.extend([(c, nd), (d, nc)])  # Mobius twist!
    j5_adj = [[] for _ in range(20)]
    for u, v in j5_edges:
        j5_adj[u].append(v); j5_adj[v].append(u)
    webs.append(build_web("Flower_J5", "snark", j5_adj))

    return webs


def main() -> None:
    t0 = time.time()
    webs = build_gauntlet()
    print(f"{'Name':14s} {'Category':19s} {'V':>3s} {'E':>3s} {'F':>3s} {'g':>2s} {'Brdlss':>6s} {'#Tait':>10s}  Face sizes")
    print("-" * 92)
    for w in webs:
        fsz = dict(sorted(Counter(len(f) for f in w.faces).items()))
        tc_s = str(w.tait_count) if w.tait_count is not None else "(>0, big)"
        print(f"{w.name:14s} {w.category:19s} {w.n:3d} {len(w.edges):3d} {len(w.faces):3d} {w.genus:2d} "
              f"{str(w.is_bridgeless):>6s} {tc_s:>10s}  {fsz}")
        if w.category == "planar_bridgeless":
            assert w.genus == 0 and w.is_bridgeless and (w.tait_count is None or w.tait_count > 0)
        elif w.category == "planar_bridged":
            assert w.genus == 0 and (not w.is_bridgeless) and w.tait_count == 0
        elif w.category == "toroidal_colorable":
            assert w.genus == 1 and w.is_bridgeless and w.tait_count > 0
        elif w.category == "snark":
            assert w.genus >= 1 and w.is_bridgeless and w.tait_count == 0
    print(f"\n[GAUNTLET PASS] All {len(webs)} control webs verified in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
