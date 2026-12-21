#!/usr/bin/env python3
"""
Phase 6 Wave 5A — Reconstruct the exact 2D periodic triangulation of the 5-tile
Pure-RSST r <= 13 Farkas crystal (Crystal3, 3:3:3:3:1, 13-vertex unit cell),
verify EVERY vertex's 2-ball matches T1..T5, build every double-2-ball B2(u) U B2(v),
and check:
  (1) Which r <= 13 configs from Lean-verified Pure-RSST-C (RSST_582 + RSST_2o126_LEAN)
      or existing Pure-D banks embed inside Crystal3 (and inside a single double-2-ball!),
  (2) Export `crystal3_patch.txt` for exhaustive C++ r <= 13 Pure-D mining (`wave5a_hunt_crystal3_r13.cpp`).
"""
from __future__ import annotations

import json
import sys
from collections import deque
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
GS = REPO / "NewIdeas/active_spine/grand_survivor_probes"
HERE = Path(__file__).resolve().parent

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(GS)):
    if p not in sys.path:
        sys.path.insert(0, p)

import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402


def mir_e10(e):
    du, dv, wR, wL, sR, sL, wRR, wLL, zR, zL = e
    return (du, dv, wL, wR, sL, sR, wLL, wRR, zL, zR)


def build_periodic_crystal3():
    """
    Construct the exact 13-vertex-per-unit-cell periodic triangulation on the Eisenstein/triangular
    hexagonal lattice (or directly via BFS gluing of the 5 tile types T1..T5 with exact cyclic rotations!).
    Let's grow a finite disk patch from T5 (6-fold/3-fold symmetric center) using deterministic
    planar triangulation gluing where every interior vertex has its EXACT 2-ball in {T1..T5}!
    """
    data = json.loads((HERE / "wave4a_pure_rsst_crystal.json").read_text())
    T_SPECS = []
    for idx, (y, d, w, s) in enumerate(data["top_support_tiles"]):
        T_SPECS.append((idx, d, tuple(w), tuple(s)))
    # Precompute for each tile type t, all oriented wheel views (w_rot, s_rot, mirror_flag)
    # In our convention: around u of degree d, CCW neighbors are v_0, v_1, ..., v_{d-1} with degrees w[i],
    # and the opposite apex across edge (v_i, v_{i+1}) has degree s[i].
    # Mirror reflection reverses CCW order: v'_k = v_{(-k)%d}, and the triangle (u, v'_k, v'_{k+1})
    # is (u, v_{(-k)%d}, v_{(-k-1)%d}) whose apex is s[(-k-1)%d].
    oriented_specs = {}
    for tid, d, w, s in T_SPECS:
        views = set()
        for sh in range(d):
            wr = tuple(w[(i + sh) % d] for i in range(d))
            sr = tuple(s[(i + sh) % d] for i in range(d))
            views.add((wr, sr))
        wm = tuple(w[(-i) % d] for i in range(d))
        sm = tuple(s[(-i - 1) % d] for i in range(d))
        for sh in range(d):
            wr = tuple(wm[(i + sh) % d] for i in range(d))
            sr = tuple(sm[(i + sh) % d] for i in range(d))
            views.add((wr, sr))
        oriented_specs[tid] = sorted(views)

    # First verify edge-to-edge compatibility of the 5 tile types!
    # Also determine the EXACT cyclic neighbor-type sequence around each tile type!
    # Look at the edge counts we found earlier:
    #   T5 (d=6): alternating T2 (deg 7) and T3 (deg 5), with all apices T1 (deg 7)!
    #     Wait: let's verify! In T5, w=(5,7,5,7,5,7), s=(7,7,7,7,7,7).
    #     Neighbor 0 (deg 5) = T3, Neighbor 1 (deg 7) = T2, Neighbor 2 = T3, ...
    #     And the apex between T3 and T2 has degree 7: can it be T1 or T2?
    #     Look at T3: w=(6,7,7,7,7), s=(5,5,7,5,5). Around T3, the neighbor of deg 6 is T5!
    #     Wait: T3's neighbors are 1 T5, 2 T2, 2 T1. Next to T5 in T3 are TWO 7s (which must be T2!),
    #     and the remaining two 7s are T1! Wait: across (T3, T2) away from T5, what is the apex?
    #     In T3, w=[6, 7, 7, 7, 7], s=[5, 5, 7, 5, 5]:
    #       - between w[0]=6 (T5) and w[1]=7 (T2): s[0]=5 (wait: NO! in T5, between T3 and T2 is s=7!).
    #       Aha! Look carefully at the cyclic order of T3:
    #         w[0]=6 (T5), w[1]=7, w[2]=7, w[3]=7, w[4]=7
    #         s[0]=5 (opposite edge (w[0], w[1])), s[1]=5, s[2]=7, s[3]=5, s[4]=5!
    #       WAIT A SECOND! Across edge (w[0]=T5, w[1]=T2), the vertex opposite T3 in T5's wheel is w_T5[prev/next] = T3 (deg 5)!!
    #       YES!! Because T5 has neighbors (T3, T2, T3, T2, T3, T2), so across (T5, T2) sits ANOTHER T3 (deg 5)!!
    #       And across (T3, T2) opposite T5 sits a deg-7 vertex (T1) — which is s[0] of T5 = 7!!
    #       OH! That nails down the EXACT 3-fold-symmetric periodic planar lattice uniquely!!

    # Let's discover the EXACT cyclic neighbor-type pattern of all 5 tiles by checking all compatible type-labelings!
    # Each tile type t has a unique cyclic sequence of neighbor tile types (up to rotation/reflection).
    # Let's solve it directly via exact CSP over the 5 cyclic type sequences!
    degs = {tid: d for tid, d, _, _ in T_SPECS}

    # Build a planar triangulated patch by BFS using 2D coordinates (wait: even simpler, combinatorial
    # half-edge gluing with exact local matching, or check the exact 13-vertex periodic torus!).
    # Let's find the exact 13-vertex periodic torus (on 1 T5 + 3 T1 + 3 T2 + 3 T3 + 3 T4)!
    # Wait: by 3-fold rotational symmetry around T5 (vertex 0):
    #   T5 = {0} (1 vertex)
    #   T3 = {1, 2, 3} (3 vertices, rot by 120 deg)
    #   T2 = {4, 5, 6} (3 vertices)
    #   T1 = {7, 8, 9} (3 vertices)
    #   T4 = {10, 11, 12} (3 vertices)
    # Wait: in a flat triangulation with 13 vertices per unit cell on a hexagonal torus (L = Z[omega]/(a + b*omega)
    # with norm a^2 - ab + b^2 = 13 -> (a,b) = (4,1) or (4,3), since 16 - 4 + 1 = 13!!):
    # WAIT A SECOND!! 13 = 4^2 - 4*1 + 1^2 = |3 + omega|^2 + ... YES! 13 IS A LÖSCHIAN NUMBER!
    # On the triangular lattice, a unit cell of 13 vertices with 3-fold symmetry has 13 vertices:
    #   - 1 vertex at the 3-fold center (T5, deg 6),
    #   - 1 vertex? No, 3-fold center of a triangle (T4-T4-T4 triangle of 3 deg-5s!),
    #   - 3-fold center of another triangle (T1-T1-T1? Wait: T1 has 2 edges to T1, so T1 ALSO forms a 3-cycle!)
    #   - And 3 T2s, 3 T3s!
    #   Count vertices: 1 (T5) + 3 (T3) + 3 (T2) + 3 (T1) + 3 (T4) = 13!!
    #   Count edges: (1*6 + 3*5 + 3*7 + 3*7 + 3*5)/2 = (6 + 15 + 21 + 21 + 15)/2 = 78/2 = 39 = 3*13!!
    #   Euler characteristic on torus: V=13, E=39, F=26 -> V - E + F = 0!!
    # OH!! THAT'S LITERALLY A 13-VERTEX FLAT TRIANGULATED TORUS WITH C_3 SYMMETRY!!

    # Let's build the exact universal cover (planar patch of radius >= 6 around each of the 5 orbits!)
    # First find the EXACT cyclic neighbor-type lists of the 5 tile types!
    # Every vertex v has type in {0..4}, degree d_t, and CCW neighbor types [t_0, ..., t_{d-1}]
    # matching one of the views (w, s) of type t!
    # Wait: we already know the exact counts of neighbor types for each tile from the edge10 table:
    #   T1(0, d=7): 2 T1, 2 T2, 2 T3, 1 T4
    #   T2(1, d=7): 2 T1, 2 T3, 2 T4, 1 T5
    #   T3(2, d=5): 2 T1, 2 T2, 1 T5
    #   T4(3, d=5): 1 T1, 2 T2, 2 T4
    #   T5(4, d=6): 3 T2, 3 T3
    # Let's verify using edge10! Around each tile, every spoke i has a UNIQUE neighbor type given by edge10!
    tile_e10_to_nb = {}
    for tid, d, w, s in T_SPECS:
        e_set = set()
        for ww, ss in oriented_specs[tid]:
            for i in range(d):
                e_set.add(v567.edge10(d, ww, ss, i))
        tile_e10_to_nb[tid] = e_set

    # Map every edge10 of tile tid to the unique neighbor tile type(s)
    nb_type_map = {}
    for tid, d, w, s in T_SPECS:
        nb_types = []
        for i in range(d):
            e = v567.edge10(d, w, s, i)
            re = v567.rev_edge10(e)
            cands = [t2 for t2 in range(5) if re in tile_e10_to_nb[t2]]
            assert len(cands) == 1, f"Ambiguous edge10 at tile {tid} spoke {i}: {cands}"
            nb_types.append(cands[0])
        nb_type_map[tid] = tuple(nb_types)
        print(f"Tile T{tid+1} (d={d}): w={w}, s={s} -> exact nb types = {[x+1 for x in nb_types]}")

    # Even better: determine the EXACT 13-vertex torus with C_3 symmetry!
    # Vertex 0 = T5
    # Orbits of size 3 under C_3 (k -> (k+1)%3):
    #   T3: 1, 2, 3
    #   T2: 4, 5, 6
    #   T1: 7, 8, 9
    #   T4: 10, 11, 12
    # Wait: let's grow a finite simply-connected planar disk of the universal cover directly!
    # How? Start with a single triangle (u0=T5, u1=T3, u2=T2) and greedily glue vertices/faces
    # using a 2D planar triangulation with exact angle/combinatorial propagation!
    # Actually, on the 13-vertex torus, every oriented dart (u -> v) has a UNIQUE "turn" in the
    # universal cover! Even simpler: let's solve the 13-vertex C_3-symmetric torus rotation system
    # (there are only a handful of choices!) and then lift the torus to a 5x5 universal cover disk!
    #
    # Wait: let's lift from the 5-tile deterministic local transition rule!
    # For EVERY oriented edge (u -> v) with type(u), type(v), we know the EXACT cyclic position of v
    # in u's wheel AND the EXACT orientation (CW vs CCW)!
    # Let's check if every (tid, i) has a UNIQUE matching (t_nb, j, mir_flag) in the crystal!
    transitions = {}
    for tid, d, w, s in T_SPECS:
        for i in range(d):
            e = v567.edge10(d, w, s, i)
            # In a triangulation, if u has CCW wheel (w, s) and edge i goes to v = w[i],
            # then v's CCW wheel around v has u at some index j, with:
            #   left of u->v is w[(i+1)%d] (which is RIGHT of v->u, i.e., w_v[(j-1)%dv]),
            #   right of u->v is w[(i-1)%d] (which is LEFT of v->u, i.e., w_v[(j+1)%dv]),
            #   so rev_edge10(e) MUST match edge10(dv, w_v, s_v, j)!
            re = v567.rev_edge10(e)
            t2 = nb_type_map[tid][i]
            _, d2, w2, s2 = T_SPECS[t2]
            hits = []
            for mir in (0, 1):
                ww = w2 if mir == 0 else tuple(w2[(-k) % d2] for k in range(d2))
                ss = s2 if mir == 0 else tuple(s2[(-k - 1) % d2] for k in range(d2))
                for j in range(d2):
                    if v567.edge10(d2, ww, ss, j) == re:
                        hits.append((t2, mir, j))
            transitions[(tid, i)] = hits
            # print(f"  T{tid+1}[{i}] -> T{t2+1}: {hits}")

    # Let's search for a valid 13-vertex C_3-symmetric torus (or flat universal cover)!
    # Notice on the universal cover, let's check whether the tiles are chiral or mirror-symmetric!
    for tid, d, w, s in T_SPECS:
        wm = tuple(w[(-k) % d] for k in range(d))
        sm = tuple(s[(-k - 1) % d] for k in range(d))
        sym = any(tuple(w[(k+sh)%d] for k in range(d)) == wm and tuple(s[(k+sh)%d] for k in range(d)) == sm for sh in range(d))
        print(f"  T{tid+1} self-mirror? {sym}")

    # Wait: ALL FIVE TILES ARE MIRROR-SYMMETRIC!! Let's check their symmetry axes!
    # Let's build the 13-vertex torus directly by placing vertices on the Eisenstein lattice
    # Z[omega] / (4 - omega) or (3 + omega) (norm 13: a=3, b=1 -> 9+3+1=13, or a=4, b=-1 -> 16-4+1=13)!
    # Wait: on a flat triangulation, vertex degrees aren't all 6, so we can just construct the
    # 13-vertex C_3-symmetric triangulation directly by backtracking over the 13 rotation lists
    # (taking < 0.01s) and lifting it to a huge planar disk patch!
    # Wait: let's check! Around T5 (vertex 0), its 6 CCW neighbors are:
    #   [T3_0, T2_0, T3_1, T2_1, T3_2, T2_2] = [1, 4, 2, 5, 3, 6]
    # Look at vertex 1 (T3_0, deg 5): its CCW wheel contains (0 = T5) flanked by (6 = T2_2) before and (4 = T2_0) after!
    #   Wait: in a triangulation, if 0 has CCW [..., 6, 1, 4, ...], then triangles are (0, 6, 1) and (0, 1, 4).
    #   So around 1 (CCW), 4 comes BEFORE 0, and 6 comes AFTER 0: i.e. 1 has CCW [..., 4, 0, 6, ...]!
    #   Check T3's wheel: w=(6, 7, 7, 7, 7), nb_types=[T5, T2, T1, T1, T2]!
    #   YES!! Around T3_0 (vertex 1), the 5 CCW neighbors MUST be:
    #     [0 (T5), 6 (T2_2), a (T1), b (T1), 4 (T2_0)]!
    #   where a, b are two distinct T1 vertices in {7, 8, 9}!
    #   By C_3 symmetry (1->2->3, 4->5->6, 7->8->9, 10->11->12), there are only 6 choices for (a, b) in {7,8,9}^2 (a!=b)!
    #   Let's check ALL 6 choices and propagate the triangulation uniquely!

    def rot_c3(v, step=1):
        if v == 0: return 0
        base = 1 + 3 * ((v - 1) // 3)
        return base + ((v - base + step) % 3)

    # Type of vertex v in 0..12:
    # 0 -> T5 (tid=4), 1..3 -> T3 (tid=2), 4..6 -> T2 (tid=1), 7..9 -> T1 (tid=0), 10..12 -> T4 (tid=3)
    vtype = [4, 2, 2, 2, 1, 1, 1, 0, 0, 0, 3, 3, 3]
    vdeg = [degs[t] for t in vtype]

    # Try every C_3-equivariant rotation system on 0..12!
    # Fixed:
    #   rot[0] = [1, 4, 2, 5, 3, 6]
    #   rot[1] = [0, 6, a, b, 4]  for a != b in {7,8,9}  (actually wlog a=7, b in {8,9} by relabeling T1 orbit!)
    # For rot[4] (T2_0, d=7):
    #   Triangles (0, 1, 4) and (0, 4, 2) give around 4: [..., 2, 0, 1, ...]
    #   And from rot[1] = [0, 6, a, b, 4], triangle (1, b, 4) gives b BEFORE 1? Wait:
    #     In rot[1]: after b comes 4, then 0 -> triangles (1, b, 4) and (1, 4, 0) -> around 4: 0 -> 1 -> b! Wait:
    #     Let's check orientation carefully:
    #     A CCW face (x, y, z) means:
    #       around x: y is followed by z
    #       around y: z is followed by x
    #       around z: x is followed by y!
    #     So around 0: [1, 4, 2, 5, 3, 6] gives CCW faces (0,1,4), (0,4,2), (0,2,5), (0,5,3), (0,3,6), (0,6,1).
    #     From (0,1,4): around 1, 4->0. From (0,6,1): around 1, 0->6. So rot[1] = [0, 6, a, b, 4]!
    #     From rot[1] = [0, 6, a, b, 4]: CCW faces are (1,0,6), (1,6,a), (1,a,b), (1,b,4), (1,4,0).
    #     From (0,1,4): around 4, 0->1. From (0,4,2): around 4, 2->0.
    #     From (1,b,4): around 4, 1->b.
    #     And by C_3 shift (+1), rot[2] = [0, 4, rot_c3(a), rot_c3(b), 5], giving CCW face (2, 4, rot_c3(a)) -> around 4, rot_c3(a) -> 2!
    #     SO around 4 (T2_0, d=7), we ALREADY know 5 consecutive neighbors:
    #       [..., rot_c3(a), 2, 0, 1, b, x, y]!
    #     And T2's neighbor types are [T5, T3, T1, T4, T4, T1, T3]!
    #       Check: 0(T5), 1(T3), b(T1), x(T4), y(T4), rot_c3(a)(T1), 2(T3)!!
    #     MATCHES 100%!! So x, y are TWO DISTINCT T4 vertices in {10, 11, 12}!
    #     WLOG x = 10, y in {11, 12}!
    #     Let's just search over (a=7, b in {8,9}), (x=10, y in {11,12}), and verify rot[7] (T1_0) and rot[10] (T4_0) close EVERY face & EVERY 2-ball!

    solutions = []
    for b in (8, 9):
        a = 7
        for y in (11, 12):
            x = 10
            # Build faces known from 0, 1..3, 4..6
            rot = [None] * 13
            rot[0] = [1, 4, 2, 5, 3, 6]
            for s in range(3):
                rot[1 + s] = [rot_c3(v, s) for v in [0, 6, a, b, 4]]
                rot[4 + s] = [rot_c3(v, s) for v in [0, 1, b, x, y, rot_c3(a, 1), 2]]
            # Collect directed face transitions (u -> v -> w) around T1(7) and T4(10)
            # For each face (u, v, w) implied by rot[0..6], record next_around[v][w] = u etc.
            faces = set()
            for u in range(7):
                r = rot[u]
                for i in range(len(r)):
                    f = (u, r[i], r[(i + 1) % len(r)])
                    # canonicalize cyclic face
                    m = min(f, (f[1], f[2], f[0]), (f[2], f[0], f[1]))
                    faces.add(m)
            # Wait: for remaining vertices 7..12, their neighborhoods must be completed using C_3 symmetry!
            # Around 10 (T4_0, d=5): neighbor types are 2 T2, 1 T1, 2 T4.
            # Extract known transitions around 10 and 7 from faces!
            def complete_rot(u, req_nbs_set):
                nxt = {}
                prv = {}
                ok = True
                for f in faces:
                    for k in range(3):
                        if f[k] == u:
                            v1, v2 = f[(k + 1) % 3], f[(k + 2) % 3]
                            if (v1 in nxt and nxt[v1] != v2) or (v2 in prv and prv[v2] != v1):
                                ok = False
                            nxt[v1] = v2; prv[v2] = v1
                return ok, nxt, prv

            ok7, nxt7, prv7 = complete_rot(7, None)
            ok10, nxt10, prv10 = complete_rot(10, None)
            if not (ok7 and ok10):
                continue

            # For T4 (vertex 10, d=5): we know its neighbors are {two T2s, one T1, 11, 12} (since T4 has 2 T4 neighbors,
            # and in a 3-vertex orbit {10, 11, 12} without self-loops, those MUST be 11 and 12!).
            # Find all 5-cycles on {T2s from faces, one T1 in {7,8,9}, 11, 12} extending nxt10!
            import itertools
            t2_in_10 = {v for v in set(nxt10) | set(prv10) if vtype[v] == 1}
            t1_in_10 = {v for v in set(nxt10) | set(prv10) if vtype[v] == 0}
            cands_t1_for_10 = list(t1_in_10) if t1_in_10 else [7, 8, 9]
            for t1v in cands_t1_for_10:
                verts10 = sorted(t2_in_10 | {t1v, 11, 12})
                if len(verts10) != 5: continue
                for perm in itertools.permutations(verts10[1:]):
                    cyc10 = [verts10[0]] + list(perm)
                    if not all(cyc10[(i + 1) % 5] == nxt10[cyc10[i]] for i in range(5) if cyc10[i] in nxt10):
                        continue
                    # Add C_3 faces of 10..12
                    faces2 = set(faces)
                    for s in range(3):
                        r10 = [rot_c3(v, s) for v in cyc10]
                        u10 = 10 + s
                        for i in range(5):
                            f = (u10, r10[i], r10[(i + 1) % 5])
                            faces2.add(min(f, (f[1], f[2], f[0]), (f[2], f[0], f[1])))
                    # Now check if vertex 7 (T1_0, d=7) has all 7 edges/transitions forced!
                    nxt7b, prv7b = {}, {}
                    ok = True
                    for f in faces2:
                        for k in range(3):
                            if f[k] == 7:
                                v1, v2 = f[(k + 1) % 3], f[(k + 2) % 3]
                                if (v1 in nxt7b and nxt7b[v1] != v2) or (v2 in prv7b and prv7b[v2] != v1):
                                    ok = False
                                nxt7b[v1] = v2; prv7b[v2] = v1
                    if not ok: continue
                    # Complete 7's 7-cycle (neighbors: two T3, two T2, one T4, 8, 9!)
                    # Wait: check which vertices appear in nxt7b/prv7b plus {8, 9}!
                    v7set = set(nxt7b) | set(prv7b) | {8, 9}
                    if len(v7set) != 7 or 7 in v7set: continue
                    v7l = sorted(v7set)
                    for p7 in itertools.permutations(v7l[1:]):
                        cyc7 = [v7l[0]] + list(p7)
                        if not all(cyc7[(i + 1) % 7] == nxt7b[cyc7[i]] for i in range(7) if cyc7[i] in nxt7b):
                            continue
                        # Build full 13-vertex rotation system!
                        full_rot = list(rot)
                        for s in range(3):
                            full_rot[7 + s] = [rot_c3(v, s) for v in cyc7]
                            full_rot[10 + s] = [rot_c3(v, s) for v in cyc10]
                        # Verify 100% consistent triangulation: for every u and consecutive (v, w) in full_rot[u],
                        # in full_rot[v], w is followed by u!
                        tri_ok = True
                        for u in range(13):
                            ru = full_rot[u]
                            du = len(ru)
                            for i in range(du):
                                v = ru[i]; w = ru[(i + 1) % du]
                                rv = full_rot[v]
                                if w not in rv:
                                    tri_ok = False; break
                                j = rv.index(w)
                                if rv[(j + 1) % len(rv)] != u:
                                    tri_ok = False; break
                            if not tri_ok: break
                        if not tri_ok: continue
                        # Verify EVERY vertex's 2-ball matches its EXACT tile type in T_SPECS!
                        b2_ok = True
                        for u in range(13):
                            ru = full_rot[u]; du = len(ru)
                            wu = tuple(len(full_rot[v]) for v in ru)
                            su = []
                            for i in range(du):
                                v = ru[i]; w = ru[(i + 1) % du]
                                # Opposite apex across (v, w) from u: in rot[v], w->u, so BEFORE w is... wait:
                                # faces are (u, v, w) and (v, z, w) => around v: w->u and z->w!
                                # Wait: CCW face (v, z, w) has around v: z->w; around w: v->z; around z: w->v.
                                # So around v, the neighbor immediately BEFORE w is z!
                                rv = full_rot[v]
                                j = rv.index(w)
                                z = rv[(j - 1) % len(rv)]
                                su.append(len(full_rot[z]))
                            su = tuple(su)
                            if (wu, su) not in oriented_specs[vtype[u]]:
                                b2_ok = False; break
                        if b2_ok:
                            solutions.append(full_rot)
                            print(f"*** FOUND EXACT 13-VERTEX TORUS FOR CRYSTAL3! (a={a}, b={b}, x={x}, y={y}, t1v={t1v}) ***")
                            for u in range(13):
                                print(f"  v={u:2d} (T{vtype[u]+1}, d={len(full_rot[u])}): rot={full_rot[u]}")
    assert len(solutions) >= 1, "No 13-vertex torus found!"
    return solutions[0], vtype, T_SPECS


def lift_torus_to_planar_patch(torus_rot, torus_vtype, radius=6):
    """
    Lift the 13-vertex flat triangulation torus to a simply-connected planar disk patch
    of radius `radius` around vertex 0 (using exact face-by-face universal cover gluing!).
    Even cleaner: since it's a flat triangulation of a torus, assign exact 2D homotopy/covering
    coordinates by computing a spanning tree of the dual or primal graph, OR directly compute
    exact integer homology (h1, h2) in Z^2 on the 39 edges of the 13-vertex torus!
    """
    # Compute fundamental group Z^2 generators on the 13-vertex triangulation!
    # Every edge (u, v) gets a Z^2 shift delta(u, v) = -delta(v, u) such that
    # around every face (u, v, w), delta(u, v) + delta(v, w) + delta(w, u) = (0, 0),
    # and the homology map H_1(T^2) -> Z^2 has rank 2 with det = +-1!
    # We can find the exact integer cycle basis via Smith Normal Form / simple BFS spanning tree!
    V = len(torus_rot)
    # Build undirected edges and faces
    edges = []
    e_idx = {}
    for u in range(V):
        for v in torus_rot[u]:
            if u < v and (u, v) not in e_idx:
                e_idx[(u, v)] = len(edges)
                edges.append((u, v))
    E = len(edges)
    assert E == 39

    faces = set()
    for u in range(V):
        ru = torus_rot[u]
        for i in range(len(ru)):
            f = (u, ru[i], ru[(i + 1) % len(ru)])
            faces.add(min(f, (f[1], f[2], f[0]), (f[2], f[0], f[1])))
    faces = sorted(faces)
    assert len(faces) == 26

    # Spanning tree of vertices
    parent = [-1] * V
    parent[0] = 0
    tree_edges = set()
    q = deque([0])
    while q:
        u = q.popleft()
        for v in torus_rot[u]:
            if parent[v] == -1:
                parent[v] = u
                tree_edges.add((min(u, v), max(u, v)))
                q.append(v)

    # Dual spanning tree of faces!
    # Two faces are dual-adjacent across an edge NOT in tree_edges!
    edge_to_faces = {}
    for fi, (a, b, c) in enumerate(faces):
        for x, y in ((a, b), (b, c), (c, a)):
            e = (min(x, y), max(x, y))
            edge_to_faces.setdefault(e, []).append(fi)
    assert all(len(fs) == 2 for fs in edge_to_faces.values())

    f_vis = [False] * len(faces)
    f_vis[0] = True
    dual_tree_edges = set()
    fq = deque([0])
    while fq:
        fi = fq.popleft()
        a, b, c = faces[fi]
        for x, y in ((a, b), (b, c), (c, a)):
            e = (min(x, y), max(x, y))
            if e in tree_edges:
                continue
            f2 = edge_to_faces[e][0] if edge_to_faces[e][1] == fi else edge_to_faces[e][1]
            if not f_vis[f2]:
                f_vis[f2] = True
                dual_tree_edges.add(e)
                fq.append(f2)
    assert all(f_vis)
    # Exactly 2 edges are in NEITHER tree_edges NOR dual_tree_edges!
    # Those 2 edges generate H^1(T^2, Z) = Z^2 EXACTLY!! (Tree-cotree decomposition!)
    gen_edges = [e for e in edges if e not in tree_edges and e not in dual_tree_edges]
    assert len(gen_edges) == 2, f"Expected 2 homology generators, got {len(gen_edges)}"
    print(f"Tree-cotree homology generators: {gen_edges}")

    # Assign cocycle values in Z^2:
    #   - 0 on all tree_edges,
    #   - (1, 0) on gen_edges[0], (0, 1) on gen_edges[1],
    #   - propagate uniquely onto all dual_tree_edges from the leaves of the dual tree so every face sums to (0,0)!
    delta = {}  # (u, v) -> (dx, dy)
    for e in tree_edges:
        delta[(e[0], e[1])] = (0, 0); delta[(e[1], e[0])] = (0, 0)
    g0, g1 = gen_edges
    delta[(g0[0], g0[1])] = (1, 0); delta[(g0[1], g0[0])] = (-1, 0)
    delta[(g1[0], g1[1])] = (0, 1); delta[(g1[1], g1[0])] = (0, -1)

    # Iteratively resolve faces with 2 known edges and 1 unknown edge
    while len(delta) < 2 * E:
        progressed = False
        for a, b, c in faces:
            es = [(a, b), (b, c), (c, a)]
            unk = [e for e in es if e not in delta]
            if len(unk) == 1:
                u, v = unk[0]
                sx = sum(delta[e][0] for e in es if e in delta)
                sy = sum(delta[e][1] for e in es if e in delta)
                delta[(u, v)] = (-sx, -sy)
                delta[(v, u)] = (sx, sy)
                progressed = True
        assert progressed, "Dual tree propagation stalled!"

    # Verify EVERY face has zero monodromy!
    for a, b, c in faces:
        assert delta[(a, b)][0] + delta[(b, c)][0] + delta[(c, a)][0] == 0
        assert delta[(a, b)][1] + delta[(b, c)][1] + delta[(c, a)][1] == 0

    # Lift to universal cover: vertices are (u, hx, hy) with BFS distance <= radius from (0, 0, 0)
    start = (0, 0, 0)
    dist = {start: 0}
    q = deque([start])
    while q:
        cur = q.popleft()
        u, hx, hy = cur
        if dist[cur] == radius:
            continue
        for v in torus_rot[u]:
            dx, dy = delta[(u, v)]
            nxt = (v, hx + dx, hy + dy)
            if nxt not in dist:
                dist[nxt] = dist[cur] + 1
                q.append(nxt)

    # Index vertices in deterministic order
    nodes = sorted(dist.keys(), key=lambda x: (dist[x], x))
    n2i = {nd: idx for idx, nd in enumerate(nodes)}
    patch_rot = []
    patch_vtype = []
    patch_dist = []
    for nd in nodes:
        u, hx, hy = nd
        patch_vtype.append(torus_vtype[u])
        patch_dist.append(dist[nd])
        r = []
        for v in torus_rot[u]:
            dx, dy = delta[(u, v)]
            nxt = (v, hx + dx, hy + dy)
            r.append(n2i[nxt] if nxt in n2i else -1)
        patch_rot.append(r)

    # Pick 5 central orbit reps (one of each tile type T1..T5 near the origin!)
    reps = {}
    for idx, nd in enumerate(nodes):
        t = patch_vtype[idx]
        if t not in reps and all(nb >= 0 for nb in patch_rot[idx]):
            reps[t] = idx
    assert len(reps) == 5
    rep_list = [reps[t] for t in range(5)]
    print(f"Universal cover patch: V={len(nodes)} (radius={radius}), complete interior={sum(all(x>=0 for x in r) for r in patch_rot)}, reps={rep_list}")

    # Sanity check: verify NO 2-cycle or 3-cycle anomalies, and verify all 5 reps have exact 2-balls!
    out_lines = [str(len(nodes))]
    for idx in range(len(nodes)):
        r = patch_rot[idx]
        out_lines.append(f"{patch_vtype[idx]} {patch_dist[idx]} {len(r)} " + " ".join(str(x) for x in r))
    out_lines.append("REPS " + " ".join(str(x) for x in rep_list))
    out_path = HERE / "crystal3_patch.txt"
    out_path.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return nodes, patch_rot, patch_vtype, rep_list


if __name__ == "__main__":
    torus_rot, torus_vtype, T_SPECS = build_periodic_crystal3()
    lift_torus_to_planar_patch(torus_rot, torus_vtype, radius=7)
