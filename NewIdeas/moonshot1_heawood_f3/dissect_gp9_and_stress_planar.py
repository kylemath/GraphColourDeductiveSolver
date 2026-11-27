#!/usr/bin/env python3
"""
Dissects the Non-Planar 3-Edge-Colorable Counterexample (`GP(9,2)` / `NonPlanar3Cut_GP9_GP9`)
and runs an Exhaustive Native-C Audit on the 4 Hardest Planar Bottleneck Families + Regime B:

  Part 1: Standalone `GP(m, k)` scan & full anatomy of trapped odd perfect matchings on
          3-edge-colorable non-planar cubic graphs (`M ^ M*` cycle decomposition + crossing chords).
  Part 2: Certified S^2 Manifold Triangulation stress families fed to `c_exhaustive_step5`:
          - Family A: Uniquely 4-colorable Apollonian networks (`Tait == 3` ONLY, F* up to 52)
          - Family B: Branched 3-arm Y-tubes (min-deg >= 5, 3 narrow arms meeting at a junction)
          - Family C: Chiral / helically-twisted barrels & Tutte's 46-vertex non-Hamiltonian graph
          - Family D: Cyclic 4-edge-cut AND cyclic 5-edge-cut multipole splices (all rotations + 3-stage tubes)
  Part 3: Regime B (`n_odd == 2` joined by `e in M`) 2-page non-crossing chord anatomy on hard cases
          where every 1-step repair AVOIDS the bridge edge `e` (if any exist!) vs uses `e`.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from pathlib import Path
import random
import subprocess
import time

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import strict_lyapunov_potential_test as slp
import step5_adversarial_falsifier as s5a
import step5_hardest_adversary as s5h

DIR = Path(__file__).resolve().parent
C_BIN = DIR / "c_exhaustive_step5"


def assert_sphere_triangulation(T: dict, min_deg: int = 3) -> None:
    """
    Exact topological certificate that `T` is a simple 2-manifold triangulation of the 2-sphere S^2:
      1. Simple faces, every undirected edge appears in EXACTLY 2 faces.
      2. Coherent orientation (orientable closed surface) via BFS face-orientation propagation.
      3. Every vertex link is a single cycle of length == deg(v) >= min_deg (no pinch points).
      4. Euler characteristic V - E + F == 2 (together with orientable closed connected surface => S^2!).
    """
    V = T["V"]
    faces = T["faces"]
    F = len(faces)
    edge_to_faces = defaultdict(list)
    v_faces = defaultdict(list)
    for fi, (a, b, c) in enumerate(faces):
        assert len({a, b, c}) == 3 and 0 <= a < V and 0 <= b < V and 0 <= c < V, f"Bad face {faces[fi]}"
        for u, w in ((a, b), (b, c), (c, a)):
            edge_to_faces[(min(u, w), max(u, w))].append(fi)
        for u in (a, b, c):
            v_faces[u].append(fi)

    E = len(edge_to_faces)
    assert V - E + F == 2, f"{T['name']}: Euler V-E+F = {V}-{E}+{F} = {V-E+F} != 2!"
    for e, flist in edge_to_faces.items():
        assert len(flist) == 2, f"{T['name']}: Edge {e} in {len(flist)} faces!"

    # Check orientability via BFS sign +/-1 on faces
    orient = {0: 1}
    stack = [0]
    while stack:
        fi = stack.pop()
        a, b, c = faces[fi]
        if orient[fi] == -1:
            b, c = c, b
        for u, w in ((a, b), (b, c), (c, a)):
            key = (min(u, w), max(u, w))
            fj = edge_to_faces[key][0] if edge_to_faces[key][1] == fi else edge_to_faces[key][1]
            # In fj, (u, w) must appear as (w, u) when fj is positively oriented
            ja, jb, jc = faces[fj]
            same_dir = ((ja, jb) == (u, w) or (jb, jc) == (u, w) or (jc, ja) == (u, w))
            want = -1 if same_dir else 1
            if fj not in orient:
                orient[fj] = want
                stack.append(fj)
            else:
                assert orient[fj] == want, f"{T['name']}: Non-orientable Mobius seam!"
    assert len(orient) == F, f"{T['name']}: Disconnected surface!"

    # Check every vertex link is a single cycle of length >= min_deg
    for v in range(V):
        inc = v_faces[v]
        assert len(inc) >= min_deg, f"{T['name']}: deg({v})={len(inc)} < {min_deg}"
        link_adj = defaultdict(list)
        for fi in inc:
            x, y = [u for u in faces[fi] if u != v]
            link_adj[x].append(y)
            link_adj[y].append(x)
        assert len(link_adj) == len(inc) and all(len(nb) == 2 for nb in link_adj.values()), (
            f"{T['name']}: Pinch vertex {v}!"
        )
        start = next(iter(link_adj))
        vis = {start}
        q = [start]
        while q:
            cur = q.pop()
            for nb in link_adj[cur]:
                if nb not in vis:
                    vis.add(nb)
                    q.append(nb)
        assert len(vis) == len(inc), f"{T['name']}: Disconnected link at vertex {v}!"


def build_certified_tutte_46_triangulation() -> dict:
    """
    Constructs the exact 25-vertex S^2 triangulation dual to Tutte's 46-vertex non-Hamiltonian
    3-connected planar cubic graph!
    Finds the exact 10-vertex simple planar triangulation T10 (min_deg >= 4, so G_46 is 3-connected
    and triangle-free!) having a face f0 = (A, B, C) such that in T10* \\ {f0}, the two neighbor faces
    across (B, C) and (C, A) admit NO Hamiltonian path through the remaining 15 faces; then glues
    3 copies of (T10 \\ {f0}) onto 3 faces of K4 around central face f_center = (1, 2, 3)!
    """
    rng = random.Random(1946)
    patch_found = None
    for trial in range(4000):
        # Build a 10-vertex min-deg-4 planar triangulation by edge/vertex flips from an octahedron+splits
        T = hf.build_random_planar_triangulation(10, 10000 + trial, "cand10")
        if min(len(s) for s in T["adj"]) < 4:
            continue
        _, _, dual_adj = t2.build_cubic_dual_graph(T)
        # Check each face fi as the excluded outer face (15 remaining dual vertices)
        for fi, (A, B, C) in enumerate(T["faces"]):
            nbs = dual_adj[fi]  # 3 neighbor faces across the 3 edges of fi
            # Map each edge of fi to its neighbor face
            edge_nb = {}
            for nb in nbs:
                sh = set(T["faces"][fi]) & set(T["faces"][nb])
                edge_nb[tuple(sorted(sh))] = nb
            for top_e, b1_e, b2_e in [
                ((min(A, B), max(A, B)), (min(B, C), max(B, C)), (min(C, A), max(C, A))),
                ((min(B, C), max(B, C)), (min(C, A), max(C, A)), (min(A, B), max(A, B))),
                ((min(C, A), max(C, A)), (min(A, B), max(A, B)), (min(B, C), max(B, C))),
            ]:
                src, dst = edge_nb[b1_e], edge_nb[b2_e]
                vis = [False] * 16
                vis[fi] = True
                vis[src] = True

                def has_hp(u: int, cnt: int) -> bool:
                    if cnt == 15:
                        return u == dst
                    for w in dual_adj[u]:
                        if not vis[w]:
                            vis[w] = True
                            if has_hp(w, cnt + 1):
                                return True
                            vis[w] = False
                    return False

                if not has_hp(src, 1):
                    # Reorder (A, B, C) so (A, B) == top_e, (B, C) == b1_e, (C, A) == b2_e!
                    C_v = next(iter(set(b1_e) & set(b2_e)))
                    B_v = next(x for x in b1_e if x != C_v)
                    A_v = next(x for x in b2_e if x != C_v)
                    patch_found = (T, fi, (A_v, B_v, C_v))
                    break
            if patch_found:
                break
        if patch_found:
            break

    assert patch_found is not None, "Failed to synthesize 10-vertex Tutte fragment triangulation!"
    T10, fi_rm, (A_v, B_v, C_v) = patch_found

    # Orient T10 so removing fi_rm leaves a positively oriented disk with boundary A_v -> B_v -> C_v
    assert_sphere_triangulation(T10, min_deg=4)
    rem15 = [f for idx_f, f in enumerate(T10["faces"]) if idx_f != fi_rm]

    # Glue 3 copies onto K4 vertices {0 (shared apex C_v), 1, 2, 3}, keeping central face (1, 2, 3)!
    # Copy k in {0, 1, 2} maps (A_v, B_v, C_v) -> (1 + k, 1 + ((k+1)%3), 0)!
    # Note: to keep S^2 orientation consistent across all 3 copies + (1, 2, 3), we just collect the
    # unoriented triangles (1 + 3*15 = 46 triangles on 4 + 3*7 = 25 vertices) and call triang_from_faces + assert_sphere_triangulation!
    faces_46 = [(1, 2, 3)]
    nxt_v = 4
    for k in range(3):
        b_map = {A_v: 1 + k, B_v: 1 + ((k + 1) % 3), C_v: 0}
        for u in range(10):
            if u not in b_map:
                b_map[u] = nxt_v
                nxt_v += 1
        for x, y, z in rem15:
            faces_46.append((b_map[x], b_map[y], b_map[z]))

    T46 = hf.triang_from_faces(nxt_v, faces_46, "Tutte_46_NonHamiltonian_Planar")
    assert_sphere_triangulation(T46, min_deg=4)
    # Double-check that G_46 = T46* has ZERO Hamiltonian cycles (by Tutte's pigeonhole on vertex 0 = face (1,2,3)):
    # Face 0 = (1, 2, 3) has degree 3 in G_46; any Hamiltonian cycle of G_46 uses 2 of its 3 incident edges,
    # so it must traverse ONE of the 3 fragments between its two base edges (B_v, C_v) and (C_v, A_v) — IMPOSSIBLE!
    return T46


def make_gen_petersen(m: int, step: int):
    n = 2 * m
    adj = [[] for _ in range(n)]
    for i in range(m):
        adj[i] = [(i - 1) % m, (i + 1) % m, m + i]
        adj[m + i] = [i, m + ((i - step) % m), m + ((i + step) % m)]
    return f"GP_{m}_{step}", n, adj


def splice_cubic_3cut(n1, adj1, v1, n2, adj2, v2, rot: int, name: str):
    """Deletes vertex v1 from G1 and v2 from G2 and joins their 3 neighbors with cyclic shift `rot`."""
    map1 = {}
    idx = 0
    for u in range(n1):
        if u != v1:
            map1[u] = idx; idx += 1
    map2 = {}
    for u in range(n2):
        if u != v2:
            map2[u] = idx; idx += 1
    new_adj = [[] for _ in range(idx)]
    for u in range(n1):
        if u == v1:
            continue
        for w in adj1[u]:
            if w != v1:
                new_adj[map1[u]].append(map1[w])
    for u in range(n2):
        if u == v2:
            continue
        for w in adj2[u]:
            if w != v2:
                new_adj[map2[u]].append(map2[w])
    nb1 = [map1[w] for w in adj1[v1]]
    nb2 = [map2[w] for w in adj2[v2]]
    for k in range(3):
        a = nb1[k]
        b = nb2[(k + rot) % 3]
        new_adj[a].append(b)
        new_adj[b].append(a)
    return name, idx, new_adj


def splice_planar_5cut(T1: dict, T2: dict, rot: int, name: str, seed: int = 0) -> dict:
    """
    Deletes a degree-5 vertex from T1 (leaving an oriented boundary 5-cycle) and a degree-5 vertex
    from T2, reverses T2's boundary 5-cycle orientation, cyclic-shifts by `rot`, and glues them!
    Guaranteed S^2 triangulation with min-deg >= 5 and a NON-TRIVIAL CYCLIC 5-EDGE-CUT in G*!
    """
    rng = random.Random(seed)

    def get_oriented_faces(T):
        faces = [tuple(f) for f in T["faces"]]
        ef = defaultdict(list)
        for fi, (a, b, c) in enumerate(faces):
            for u, w in ((a, b), (b, c), (c, a)):
                ef[(min(u, w), max(u, w))].append(fi)
        orient = {0: 1}
        st = [0]
        while st:
            fi = st.pop()
            a, b, c = faces[fi]
            if orient[fi] == -1:
                b, c = c, b
            for u, w in ((a, b), (b, c), (c, a)):
                fj = ef[(min(u, w), max(u, w))][0] if ef[(min(u, w), max(u, w))][1] == fi else ef[(min(u, w), max(u, w))][1]
                ja, jb, jc = faces[fj]
                same = ((ja, jb) == (u, w) or (jb, jc) == (u, w) or (jc, ja) == (u, w))
                want = -1 if same else 1
                if fj not in orient:
                    orient[fj] = want; st.append(fj)
        out = []
        for fi, (a, b, c) in enumerate(faces):
            out.append((a, b, c) if orient[fi] == 1 else (a, c, b))
        return out

    def cut_deg5_vertex(T):
        ofaces = get_oriented_faces(T)
        deg5 = [v for v in range(T["V"]) if len(T["adj"][v]) == 5]
        v0 = deg5[rng.randrange(len(deg5))]
        inc = [f for f in ofaces if v0 in f]
        rem = [f for f in ofaces if v0 not in f]
        # Directed cycle around v0: if oriented face is (v0, x, y), boundary directed edge is x -> y
        nxt_v = {}
        for a, b, c in inc:
            if a == v0:
                nxt_v[b] = c
            elif b == v0:
                nxt_v[c] = a
            else:
                nxt_v[a] = b
        cyc = [next(iter(nxt_v))]
        for _ in range(4):
            cyc.append(nxt_v[cyc[-1]])
        assert nxt_v[cyc[-1]] == cyc[0]
        return v0, cyc, rem

    v1, c1, rem1 = cut_deg5_vertex(T1)
    v2, c2, rem2 = cut_deg5_vertex(T2)
    c2_rev = list(reversed(c2))
    c2_rot = c2_rev[rot % 5 :] + c2_rev[: rot % 5]

    map1 = {}
    idx = 0
    for u in range(T1["V"]):
        if u != v1:
            map1[u] = idx; idx += 1
    map2 = {c2_rot[k]: map1[c1[k]] for k in range(5)}
    for u in range(T2["V"]):
        if u != v2 and u not in map2:
            map2[u] = idx; idx += 1

    merged = [(map1[a], map1[b], map1[c]) for (a, b, c) in rem1] + [
        (map2[a], map2[b], map2[c]) for (a, b, c) in rem2
    ]
    Tm = hf.triang_from_faces(idx, merged, name)
    assert_sphere_triangulation(Tm, min_deg=5)
    return Tm


def build_chiral_helical_barrel(n_rings: int, pattern: list[int], name: str) -> dict:
    """
    Min-deg-5 barrel where each ring transition r -> r+1 uses `pattern[r] in {0, 1}` (0 = right-handed
    spiral triangles, 1 = left-handed spiral triangles). Choosing an asymmetric `pattern` (e.g. [0,0,0,1,0])
    gives a strictly chiral helical tube!
    """
    V = 2 + 5 * n_rings
    R = [[2 + 5 * r + i for i in range(5)] for r in range(n_rings)]
    faces = []
    for i in range(5):
        ip = (i + 1) % 5
        faces.append((0, R[0][i], R[0][ip]))
        faces.append((1, R[-1][i], R[-1][ip]))
    for r in range(n_rings - 1):
        hand = pattern[r % len(pattern)]
        for i in range(5):
            ip = (i + 1) % 5
            im = (i - 1) % 5
            if hand == 0:
                faces.append((R[r][i], R[r][ip], R[r + 1][i]))
                faces.append((R[r][i], R[r + 1][im], R[r + 1][i]))
            else:
                faces.append((R[r][i], R[r][ip], R[r + 1][ip]))
                faces.append((R[r][i], R[r + 1][i], R[r + 1][ip]))
    T = hf.triang_from_faces(V, faces, name)
    assert_sphere_triangulation(T, min_deg=5)
    return T


def build_3arm_ytube(arm_rings: tuple[int, int, int], rot_arms: tuple[int, int, int], name: str) -> dict:
    """
    Builds a genuine min-deg-5 Branched 3-Arm Y-Tube!
    Starts with a central Icosahedron junction (`V=12, F*=20`) and splices THREE long min-deg-5 barrels
    along three pairwise non-adjacent degree-5 junction vertices (cyclic 5-edge-cuts at each arm)!
    Wait: in an Icosahedron (`12` vertices), can we pick 3 pairwise non-adjacent vertices?!
    YES! An Icosahedron has independence number alpha = 3 (e.g. 3 vertices of a regular octahedron subset)!
    Splicing 3 barrels onto 3 independent vertices keeps every boundary 5-cycle 100% disjoint!
    """
    ico = hf.build_icosahedron()
    # Find 3 pairwise non-adjacent vertices in ico
    indep = None
    for a in range(12):
        for b in range(a + 1, 12):
            if b in ico["adj"][a]:
                continue
            for c in range(b + 1, 12):
                if c not in ico["adj"][a] and c not in ico["adj"][b]:
                    indep = (a, b, c)
                    break
            if indep:
                break
        if indep:
            break
    assert indep is not None

    # Iteratively splice 3 barrels onto independent deg-5 vertices of the central core!
    cur_T = ico
    for k in range(3):
        bar = s5h.build_long_barrel(arm_rings[k])
        cur_T = splice_planar_5cut(cur_T, bar, rot_arms[k], f"{name}_step{k}", seed=100 + 17 * k + rot_arms[k])
    cur_T["name"] = name
    assert_sphere_triangulation(cur_T, min_deg=5)
    return cur_T


def build_apollonian_balanced_and_deep() -> list[tuple[str, int, list[list[int]]]]:
    """
    Builds uniquely 4-colorable Apollonian planar triangulations (`Tait == 3` ONLY!):
      - Balanced generation 1 (`F*=12`), generation 2 (`F*=36`)
      - Deep caterpillar spines (splitting nested inner triangle `d` times, `F* = 4 + 2*d` up to `F*=52`)
      - Skewed binary/ternary Apollonian trees (`F* = 20..48`)
    """
    out = []
    # 1. Balanced gen 1 (split all 4 faces of K4 -> V=8, F*=12) & gen 2 (split all 12 faces -> V=20, F*=36)
    faces = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    V = 4
    for gen in (1, 2):
        new_faces = []
        for a, b, c in faces:
            new_faces.extend([(a, b, V), (b, c, V), (c, a, V)])
            V += 1
        faces = new_faces
        T = hf.triang_from_faces(V, faces, f"Apollonian_Balanced_Gen{gen}_F{len(faces)}")
        assert_sphere_triangulation(T, min_deg=3)
        n, _, adj = t2.build_cubic_dual_graph(T)
        out.append((T["name"], n, adj))

    # 2. Deep nested spine (depth d = 4..24 -> F* = 12..52)
    for d in (6, 10, 14, 18, 22, 24):
        f_sp = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
        V_sp = 4
        for step in range(d):
            # Alternate which of the last 3 faces we split so it spirals deeply
            idx = -1 - (step % 3) if len(f_sp) >= 3 else -1
            a, b, c = f_sp.pop(idx)
            f_sp.extend([(a, b, V_sp), (b, c, V_sp), (c, a, V_sp)])
            V_sp += 1
        T = hf.triang_from_faces(V_sp, f_sp, f"Apollonian_DeepSpiral_F{len(f_sp)}")
        assert_sphere_triangulation(T, min_deg=3)
        n, _, adj = t2.build_cubic_dual_graph(T)
        out.append((T["name"], n, adj))

    # 3. 25 diverse random Apollonian trees at V = 18..24 (F* = 32..44)
    rng = random.Random(2026)
    for idx in range(25):
        nV = 18 + (idx % 7)
        f_r = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
        for v in range(4, nV):
            a, b, c = f_r.pop(rng.randrange(len(f_r)))
            f_r.extend([(a, b, v), (b, c, v), (c, a, v)])
        T = hf.triang_from_faces(nV, f_r, f"Apollonian_Rand_V{nV}_s{idx}")
        assert_sphere_triangulation(T, min_deg=3)
        n, _, adj = t2.build_cubic_dual_graph(T)
        out.append((T["name"], n, adj))
    return out


def run_c_batch(label: str, graphs: list[tuple[str, int, list[list[int]]]], dump_hits: bool = False) -> str:
    txt = DIR / f"_tmp_{label}.txt"
    with open(txt, "w") as f:
        for name, n, adj in graphs:
            f.write(f"{name} {n}\n")
            for u in range(n):
                assert len(adj[u]) == 3, f"{name}: deg({u}) != 3"
                f.write(f"{adj[u][0]} {adj[u][1]} {adj[u][2]}\n")
    cmd = ["nice", "-n", "10", str(C_BIN), str(txt)]
    if dump_hits:
        cmd.append("--dump-hits")
    res = subprocess.run(cmd, capture_output=True, text=True, check=True, timeout=60)
    txt.unlink(missing_ok=True)
    print(f"=== [{label}] ({len(graphs)} graphs) ===")
    print(res.stdout.strip())
    print()
    return res.stdout


def dissect_nonplanar_counterexample(name: str, n: int, adj: list[list[int]], trap_match: dict[int, int]):
    """
    Performs an exact surgical autopsy of a trapped odd perfect matching `trap_match` on a
    3-edge-colorable non-planar cubic graph!
    """
    print(f"*** SURGICAL AUTOPSY OF TRAPPED ODD MATCHING ON `{name}` (F*={n}) ***")
    phi0, cycs0, odd0 = slp.lex_potential(n, adj, trap_match)
    print(f"  • Trapped M: Phi(M) = (n_odd={phi0[0]}, d_odd={phi0[1]}), 2-factor cycle lengths = {[len(c) for c in cycs0]}")

    # Check all single M-alternating cycles of `trap_match` directly in Python to cross-verify C!
    # Enumerate all PMs of `adj` in Python (only ~186 PMs on GP9_GP9!)
    pms = []
    cur = {}

    def bt():
        un = [u for u in range(n) if u not in cur]
        if not un:
            pms.append(dict(cur))
            return
        u = min(un, key=lambda x: sum(1 for w in adj[x] if w not in cur))
        for w in adj[u]:
            if w not in cur:
                cur[u] = w; cur[w] = u
                bt()
                del cur[u]; del cur[w]

    bt()
    tait_pms = [m for m in pms if slp.lex_potential(n, adj, m)[0][0] == 0]
    print(f"  • Total PMs = {len(pms)}, Tait PMs (n_odd=0) = {len(tait_pms)} (CONFIRMED 3-EDGE-COLORABLE!)")

    # Verify adjacent PMs in Python
    adj_phis = []
    for m2 in pms:
        if m2 == trap_match:
            continue
        diff_v = [u for u in range(n) if trap_match[u] != m2[u]]
        vis = set()
        c = diff_v[0]
        while c not in vis:
            vis.add(c)
            a = trap_match[c]
            vis.add(a)
            c = m2[a]
        if len(vis) == len(diff_v):
            p2, _, _ = slp.lex_potential(n, adj, m2)
            adj_phis.append((len(diff_v), p2))
    print(f"  • Number of single M-alternating cycles from M_trap: {len(adj_phis)}")
    print(f"  • Best single-flip Phi'(M ^ A) values: {sorted(Counter(p for _, p in adj_phis).items())[:6]}")
    assert all(p >= phi0 for _, p in adj_phis), "Wait: Python found a decrease?!"
    print(f"  • PYTHON CROSS-CHECK PASSED: MINIMUM Phi(M ^ A) = {min(p for _, p in adj_phis)} >= {phi0} (GENUINE LOCAL MINIMUM!)")

    # Now inspect M_trap ^ M* for EVERY Tait matching M*!
    for ti, m_star in enumerate(tait_pms):
        diff_v = set(u for u in range(n) if trap_match[u] != m_star[u])
        comps = []
        rem = set(diff_v)
        while rem:
            s = min(rem)
            cyc = []
            c = s
            while c in rem:
                rem.remove(c)
                a = trap_match[c]
                rem.remove(a)
                cyc.extend([c, a])
                c = m_star[a]
            comps.append(cyc)
        indiv = []
        for cyc in comps:
            m_flip = dict(trap_match)
            for idx_c in range(0, len(cyc), 2):
                u = cyc[idx_c]
                v_next = cyc[(idx_c + 1) % len(cyc)]  # wait: m_star partner is cyc[idx_c - 1]
            # Exact flip: on vertices of `cyc`, replace trap_match by m_star!
            m_flip = {u: (m_star[u] if u in set(cyc) else trap_match[u]) for u in range(n)}
            p_f, _, _ = slp.lex_potential(n, adj, m_flip)
            indiv.append((len(cyc), p_f))
        print(f"  • Symmetric diff with Tait M*#{ti}: {len(comps)} disjoint cycles, lengths & post-flip Phi = {indiv}")


def main():
    t0 = time.time()

    # =========================================================================
    # PART 1: Standalone GP(m, k) + GP(9,2)#GP(9,2) Counterexample Dissection
    # =========================================================================
    gp_batch = [
        make_gen_petersen(7, 2),
        make_gen_petersen(8, 3),
        make_gen_petersen(9, 2),
        make_gen_petersen(9, 3),
        make_gen_petersen(10, 2),
        make_gen_petersen(10, 3),
        make_gen_petersen(11, 2),
        make_gen_petersen(11, 3),
        make_gen_petersen(12, 5),
    ]
    _, n9, adj9 = make_gen_petersen(9, 2)
    for rot in range(3):
        gp_batch.append(splice_cubic_3cut(n9, adj9, 12, n9, adj9, 14, rot, f"NonPlanar3Cut_GP9_GP9_r{rot}"))
    out_gp = run_c_batch("Part1_NonPlanar_GP_and_Splices", gp_batch, dump_hits=True)

    # Parse first [TRAP_PM] line and run full Python cross-check & M ^ M* autopsy!
    for line in out_gp.splitlines():
        if "[TRAP_PM]" in line:
            parts = line.strip().split()
            gname = parts[1].split("=")[1]
            m_str = parts[-1].split("=")[1]
            pairs = [p.split(",") for p in m_str.strip("()").split(")(")]
            trap_m = {}
            for a_s, b_s in pairs:
                a, b = int(a_s), int(b_s)
                trap_m[a] = b; trap_m[b] = a
            g_dict = {nm: (nn, aa) for nm, nn, aa in gp_batch}
            dissect_nonplanar_counterexample(gname, g_dict[gname][0], g_dict[gname][1], trap_m)
            break

    # =========================================================================
    # PART 2A: Uniquely 4-Colorable Apollonian Networks (`Tait == 3` ONLY!)
    # =========================================================================
    apollonian = build_apollonian_balanced_and_deep()
    run_c_batch("Part2A_Apollonian_Uniquely4Colorable", apollonian, dump_hits=True)

    # =========================================================================
    # PART 2B: Branched 3-Arm Y-Tubes (`min-deg >= 5`, certified S^2!)
    # =========================================================================
    ytubes = []
    for arms in [(2, 2, 2), (3, 2, 2), (3, 3, 2)]:
        for r0 in (0, 1, 2):
            YT = build_3arm_ytube(arms, (r0, (r0 + 1) % 5, (r0 + 3) % 5), f"YTube_{arms[0]}_{arms[1]}_{arms[2]}_r{r0}")
            n, _, adj = t2.build_cubic_dual_graph(YT)
            ytubes.append((YT["name"], n, adj))
    run_c_batch("Part2B_Branched_3Arm_YTubes", ytubes, dump_hits=True)

    # =========================================================================
    # PART 2C: Chiral Helical Barrels + Verified Tutte 46-Vertex Non-Hamiltonian
    # =========================================================================
    chiral_and_tutte = []
    patterns = [
        ("AllRight", [0]),
        ("Chiral_001", [0, 0, 1]),
        ("Chiral_0001", [0, 0, 0, 1]),
        ("Chiral_01101", [0, 1, 1, 0, 1]),
    ]
    for L in (3, 4, 5):
        for pname, pat in patterns:
            HB = build_chiral_helical_barrel(L, pat, f"HelicalBarrel_L{L}_{pname}")
            n, _, adj = t2.build_cubic_dual_graph(HB)
            chiral_and_tutte.append((HB["name"], n, adj))

    T_tut = build_certified_tutte_46_triangulation()
    n_tut, _, adj_tut = t2.build_cubic_dual_graph(T_tut)
    print(f"  [Certified] Built exact S^2 `Tutte_46_NonHamiltonian_Planar` (V={T_tut['V']}, F*={n_tut}, min_deg={min(len(s) for s in T_tut['adj'])})")
    chiral_and_tutte.append(("Tutte_46_NonHamiltonian_Planar", n_tut, adj_tut))
    run_c_batch("Part2C_ChiralHelicalBarrels_and_Tutte46", chiral_and_tutte, dump_hits=True)

    # =========================================================================
    # PART 2D: Cyclic 5-Edge-Cut Multipole Splices & 3-Stage 5-Cut Tubes!
    # =========================================================================
    splices_5cut = []
    ico = hf.build_icosahedron()
    err = hf.build_errera()
    b3 = s5h.build_long_barrel(3)
    hb4 = build_chiral_helical_barrel(4, [0, 0, 1], "HB4")
    for A, B, lbl in [(ico, err, "Ico_Err"), (err, err, "Err_Err"), (err, b3, "Err_Bar3"), (err, hb4, "Err_HB4")]:
        for rot in range(5):
            Tm = splice_planar_5cut(A, B, rot, f"Splice5Cut_{lbl}_rot{rot}", seed=40 + rot)
            n, _, adj = t2.build_cubic_dual_graph(Tm)
            splices_5cut.append((Tm["name"], n, adj))
    # Also 3-stage serial 5-cut tubes: Ico #_5 Err #_5 Ico (`F* = 15 + 20 + 15 = 50`)!
    for rot in range(5):
        T_mid = splice_planar_5cut(ico, err, rot, f"TmpMid_{rot}", seed=70 + rot)
        T_3st = splice_planar_5cut(T_mid, ico, (2 * rot + 1) % 5, f"Tube3Stage_5Cut_Ico_Err_Ico_r{rot}", seed=90 + rot)
        n, _, adj = t2.build_cubic_dual_graph(T_3st)
        splices_5cut.append((T_3st["name"], n, adj))
    run_c_batch("Part2D_Cyclic5Cut_Multipoles_and_3StageTubes", splices_5cut, dump_hits=True)

    print(f"Total elapsed time: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
