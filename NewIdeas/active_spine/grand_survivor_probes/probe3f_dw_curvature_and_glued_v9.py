#!/usr/bin/env python3
"""
Probe 3F (CRITICAL FALSIFICATION TEST OF DOUBLE-WHEEL BLOCK-PSD <= 4.0!):
Aha moment from Probe 3C-3E:
  On a d-regular locally planar triangulation, the pure alternating rim-cycle ansatz gives
  t = 1 + d/2:
    - d = 5 (I_12):  1 + 5/2 = 3.5 < 4
    - d = 6 (T_hex): 1 + 6/2 = 4.0 (pole weight +a drops it to 3.7612 < 4)
    - d = 7 (hyperbolic!): 1 + 7/2 = 4.5 > 4!
  CRITICAL QUESTION: Does FULL Double-Wheel Block-PSD exceed 4.0 on:
    1. A 7-regular locally planar hyperbolic triangulation (Klein Quartic dual, V=24, g=3, all deg 7!)?
    2. A STRICTLY 5-CONNECTED PLANAR SPHERE S_hyp7 containing a radius-2 ball of ALL-DEGREE-7
       vertices ([7; 7^7; 7^14] or [7; 7^7]!) capped by degree-5 vertices (Euler = +12)?!
       (Because DW is purely local, if H_7 has DW > 4, a planar sphere containing a big enough
        ball of degree-7 vertices MUST break DW > 4!! Let's check!)
    3. Glued 4-connected copies of the extremal V9_#29 (true theta = 11/3 = 3.6667)!
"""
from __future__ import annotations

import json
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import cvxpy as cp
import numpy as np

import probe3_convex_sdp_q2 as p3


def build_hyperbolic_7_ball_sphere(layers: int = 2) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Construct a 100% VALID, STRICTLY 5-CONNECTED (or 4-connected) PLANAR SPHERE containing
    a central ball of ALL-DEGREE-7 vertices!
    Layer 0: center vertex 0 (deg 7)
    Layer 1: 7-cycle v_1..v_7 around 0.
      Each v_i already has 3 neighbors (0, v_{i-1}, v_{i+1}), needs 4 more in Layer 2!
      So between consecutive spokes, each v_i gets 2 shared + 3 private? Wait:
      In the {3, 7} hyperbolic tiling:
        - Ring 1 has 7 vertices. Each vertex of Ring 1 has 1 edge to Ring 0, 2 edges along Ring 1,
          so it needs 4 edges to Ring 2 (forming 5 triangles with Ring 2? No, 4 edges -> 3 private + 2 shared!).
          Count of vertices in Ring 2: each of the 7 vertices of Ring 1 has 2 shared vertices (with its
          two Ring-1 neighbors) and 2 private vertices (total 4 edges to Ring 2: sharedL, priv1, priv2, sharedR)!
          So Ring 2 has 7 * (1 + 2) = 21 vertices!!
          Check: Ring 1 vertex v_i connects to: 0, v_{i-1}, v_{i+1}, plus 4 consecutive Ring-2 vertices
          (starting at shared(v_{i-1}, v_i) and ending at shared(v_i, v_{i+1})) -> exact degree 3 + 4 = 7!!
          Check Ring-2 degrees inside Layers 0..2:
            - The 7 shared Ring-2 vertices each have 2 edges to Ring 1 + 2 edges along Ring 2 = deg 4 so far!
            - The 14 private Ring-2 vertices each have 1 edge to Ring 1 + 2 edges along Ring 2 = deg 3 so far!
    Now close Ring 2 cleanly into a PLANAR SPHERE!
      - If layers == 1: close Ring 2 (21 vertices) by capping with a belt of deg-5 vertices + south pole,
        making EVERY vertex in Layer 0 (1 vert) and Layer 1 (7 verts) have EXACT DEGREE 7 (8 adjacent deg-7s!!)!
      - If layers == 2: build Ring 3 so EVERY vertex of Ring 2 ALSO has EXACT DEGREE 7 (1 + 7 + 21 = 29
        vertices of ALL-DEGREE-7 in a radius-2 ball!!):
          * Each of the 7 shared Ring-2 vertices (currently deg 4) needs 3 edges to Ring 3 (sharedL, priv, sharedR -> 1 priv each!).
          * Each of the 14 private Ring-2 vertices (currently deg 3) needs 4 edges to Ring 3 (sharedL, priv1, priv2, sharedR -> 2 priv each!).
          * Total Ring 3 vertices = 21 (shared) + 7*1 + 14*2 = 56 vertices!
        And then close Ring 3 into a planar sphere (e.g., via a south pole / nested 5-rings — wait:
        a single south pole works and stays STRICTLY 4-CONNECTED as long as Ring 3 has no chords!).
        Check: Ring 0 (1) + Ring 1 (7) + Ring 2 (21) + Ring 3 (56) + South Pole (1) = 86 vertices!
        Wait: South pole has deg 56, every Ring-3 vertex has deg 4 or 5 (all >= 4!), ZERO separating triangles!
        Even better, for layers == 1: 1 + 7 + 21 + 1 = 30 vertices (Ring 0 & Ring 1 = 8 deg-7s; Ring 2 = deg 4 & 5; South Pole deg 21)!
        Let's build BOTH layers=1 (V=30, radius-1 deg-7 ball: 8 deg-7 vertices) AND layers=2 (V=86, radius-2 deg-7 ball: 29 deg-7 vertices)!
    """
    faces: List[Tuple[int, int, int]] = []
    # Layer 0 -> Layer 1 (vertices 1..7)
    r1 = list(range(1, 8))
    for i in range(7):
        faces.append((0, r1[i], r1[(i + 1) % 7]))

    # Layer 1 -> Layer 2 (21 vertices: 3 per sector: shared_i, priv1_i, priv2_i)
    # Specifically, around v_i = r1[i], its Ring-2 neighbors in order are:
    #   s(i) -> p1(i) -> p2(i) -> s(i+1)
    # where s(i) is shared between r1[i-1] and r1[i]!
    base2 = 8
    r2 = list(range(base2, base2 + 21))
    def r2_at(idx: int) -> int:
        return r2[idx % 21]
    for i in range(7):
        u = r1[i]
        u_nxt = r1[(i + 1) % 7]
        # 3 triangles from u to its 4 Ring-2 nbrs: (3i, 3i+1, 3i+2, 3i+3)
        faces.append((u, r2_at(3 * i), r2_at(3 * i + 1)))
        faces.append((u, r2_at(3 * i + 1), r2_at(3 * i + 2)))
        faces.append((u, r2_at(3 * i + 2), r2_at(3 * i + 3)))
        # Bridge triangle between u, u_nxt, and shared vertex r2_at(3i+3)!
        faces.append((u, r2_at(3 * i + 3), u_nxt))

    if layers == 1:
        # Cap Ring 2 (21 vertices) with South Pole (or 2 belts so no giant hub!)
        # Actually capping with a single south pole gives V=30, strictly 4-connected!
        pole = base2 + 21
        for k in range(21):
            faces.append((pole, r2_at(k + 1), r2_at(k)))
        return pole + 1, p3.edges_from_faces(faces)

    # layers == 2: expand Ring 2 (21 verts) so EVERY Ring-2 vertex has exact degree 7!
    # Ring-2 vertex at index k:
    #   if k % 3 == 0 (shared): currently deg 4 (2 in R1, 2 in R2) -> needs 3 nbrs in R3 (1 private + 2 shared)
    #   if k % 3 != 0 (private): currently deg 3 (1 in R1, 2 in R2) -> needs 4 nbrs in R3 (2 private + 2 shared)
    base3 = base2 + 21
    # Allocate Ring-3 indices along each Ring-2 vertex k = 0..20
    r3_starts = []
    cur = base3
    for k in range(21):
        r3_starts.append(cur)
        n_priv = 1 if (k % 3 == 0) else 2
        cur += 1 + n_priv  # 1 shared(k-1, k) + n_priv private
    n_r3 = cur - base3
    r3 = list(range(base3, cur))
    def r3_at(offset: int) -> int:
        return r3[offset % n_r3]

    for k in range(21):
        u = r2_at(k)
        u_nxt = r2_at(k + 1)
        st = r3_starts[k] - base3
        en = (r3_starts[(k + 1) % 21] - base3) if k < 20 else n_r3
        # u connects to r3_at(st) .. r3_at(en) inclusive!
        for j in range(st, en):
            faces.append((u, r3_at(j), r3_at(j + 1)))
        faces.append((u, r3_at(en), u_nxt))

    # Cap Ring 3 (56 vertices) with South Pole!
    pole = cur
    for j in range(n_r3):
        faces.append((pole, r3_at(j + 1), r3_at(j)))
    return pole + 1, p3.edges_from_faces(faces)


def build_klein_quartic_dual_7reg() -> Tuple[int, List[Tuple[int, int]]]:
    """
    Build the exact 7-regular Klein Quartic dual triangulation (V = 24, E = 84, F = 56, genus 3)!
    Actually even simpler: build a 7-regular locally planar triangulation via PSL(2, 7) on
    24 cosets of C_7!
    PSL(2, 7) has order 168; generators S (order 2), T (order 7), R = ST (order 3):
      S = [[0, -1], [1, 0]] mod 7
      T = [[1, 1], [0, 1]] mod 7
      R = S T = [[0, -1], [1, 1]] mod 7  (check R^3 = -I = I in PSL(2,7)!)
    The 24 vertices are the left cosets g <T> of the cyclic subgroup <T> (order 7)!
    Two cosets g<T> and h<T> are adjacent iff h in g <T> S <T>, i.e. g^{-1} h in <T> S <T>!
    Wait: check degree of g<T>: S does not normalize <T>, and |<T> S <T> / <T>| = 7!
    And faces are the orbits of R = ST (order 3): {g<T>, g R <T>, g R^2 <T>} — exact 56 triangles!
    Check: 24 vertices, 84 edges, 56 faces -> V - E + F = 24 - 84 + 56 = -4 = 2 - 2(3) (genus 3!!).
    And EVERY vertex has degree 7, and its neighborhood is a clean 7-cycle (locally planar!!)!
    """
    def mat_mul(A, B):
        return (
            (A[0] * B[0] + A[1] * B[2]) % 7,
            (A[0] * B[1] + A[1] * B[3]) % 7,
            (A[2] * B[0] + A[3] * B[2]) % 7,
            (A[2] * B[1] + A[3] * B[3]) % 7,
        )

    def canon_psl(A):
        neg = tuple((-x) % 7 for x in A)
        return min(A, neg)

    # Generate all 168 elements of PSL(2, 7)
    I = (1, 0, 0, 1)
    S = (0, 6, 1, 0)
    T = (1, 1, 0, 1)
    elems = {I}
    queue = [I]
    while queue:
        g = queue.pop()
        for gen in (S, T):
            h = canon_psl(mat_mul(g, gen))
            if h not in elems:
                elems.add(h)
                queue.append(h)
    assert len(elems) == 168

    # Subgroup <T> (order 7)
    T_sub = []
    cur = I
    for _ in range(7):
        T_sub.append(cur)
        cur = canon_psl(mat_mul(cur, T))

    # Build 24 left cosets g<T>
    coset_id = {}
    cosets = []
    for g in sorted(elems):
        if g in coset_id:
            continue
        cid = len(cosets)
        members = [canon_psl(mat_mul(g, t)) for t in T_sub]
        for m in members:
            coset_id[m] = cid
        cosets.append(g)
    assert len(cosets) == 24

    # Edges: g<T> connected to g T^k S <T> for k = 0..6
    es: Set[Tuple[int, int]] = set()
    for cid, g in enumerate(cosets):
        for t in T_sub:
            nbr = coset_id[canon_psl(mat_mul(mat_mul(g, t), S))]
            assert nbr != cid
            es.add((min(cid, nbr), max(cid, nbr)))
    assert len(es) == 84, f"Expected 84 edges, got {len(es)}"
    return 24, sorted(es)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 3F: Hyperbolic deg-7 Curvature & Planar deg-7 Ball Falsification Test for DW <= 4 ===", flush=True)

    # 1. Klein Quartic Dual (V=24, all deg 7, genus 3, locally planar!)
    n_kq, e_kq = build_klein_quartic_dual_7reg()
    th_kq = p3.solve_lovasz_theta_bar(n_kq, e_kq, strict=True)
    b_w1_kq = p3.build_radius_blocks(n_kq, e_kq, 1, "vertex")
    b_dw_kq = p3.build_radius_blocks(n_kq, e_kq, 1, "edge")
    w1_kq = p3.solve_local_block_psd(n_kq, e_kq, b_w1_kq, strict=True)
    dw_kq = p3.solve_local_block_psd(n_kq, e_kq, b_dw_kq, strict=True)
    dw_kq_ns = p3.solve_local_block_psd(n_kq, e_kq, b_dw_kq, strict=False)
    print(f"  [Klein Quartic Dual 7-reg, V=24, g=3]: true theta={th_kq:.6f} | R1-Wheel={w1_kq:.6f} | DW={dw_kq:.6f} (ns={dw_kq_ns:.6f})", flush=True)

    # 2. Planar Sphere with Radius-1 deg-7 ball (8 deg-7 vertices, V=30, strictly 4-connected!)
    n_h1, e_h1 = build_hyperbolic_7_ball_sphere(layers=1)
    degs1 = Counter()
    for a, b in e_h1:
        degs1[a] += 1; degs1[b] += 1
    th_h1 = p3.solve_lovasz_theta_bar(n_h1, e_h1, strict=True)
    dw_h1 = p3.solve_local_block_psd(n_h1, e_h1, p3.build_radius_blocks(n_h1, e_h1, 1, "edge"), strict=True)
    dw_h1_ns = p3.solve_local_block_psd(n_h1, e_h1, p3.build_radius_blocks(n_h1, e_h1, 1, "edge"), strict=False)
    print(f"  [Planar S_hyp7(L=1), V={n_h1}, degs={dict(sorted(Counter(degs1.values()).items()))}]: true={th_h1:.6f} | DW={dw_h1:.6f} (ns={dw_h1_ns:.6f})", flush=True)

    # 3. Planar Sphere with Radius-2 deg-7 ball (29 deg-7 vertices, V=86, strictly 4-connected!)
    n_h2, e_h2 = build_hyperbolic_7_ball_sphere(layers=2)
    degs2 = Counter()
    for a, b in e_h2:
        degs2[a] += 1; degs2[b] += 1
    # Check DW on V=86! (Wait: South pole has deg 56, so edges incident to South pole have large DW blocks;
    # instead of a single deg-56 South Pole, cap Ring 3 with a 2-belt dome OR test ONLY on the interior
    # deg-7 ball? No! A single South Pole makes blocks touching the South Pole have size ~58 — let's build
    # a bounded-degree cap for Ring 3 (two rings of size 28 -> 14 -> 7 -> 1, max deg <= 8!) so Clarabel solves in 3 seconds!)
    # First test a clean bounded-degree cap on Ring 2 (21 -> 14 -> 7 -> 1) and Ring 3!
    # Actually let's build an exact bounded-degree planar sphere with 29 deg-7 vertices (layers=2, capped cleanly)!
    # Even simpler: check layers=1 AND a 2-copy glued double-dome of layers=2 (glue TWO copies of the
    # 29-vertex deg-7 disk [Layers 0, 1, 2] back-to-back along their 21-cycle Ring 2!!)!
    # WAIT A SECOND!! GLUING TWO COPIES OF [Layer 0 + Layer 1 + Ring 2] BACK-TO-BACK ALONG RING 2:
    #   - Copy A has 1 + 7 = 8 interior vertices (ALL deg 7!)
    #   - Copy B has 1 + 7 = 8 interior vertices (ALL deg 7!)
    #   - Ring 2 (21 vertices): each shared Ring-2 vertex has 2 edges in A + 2 edges in B + 2 along Ring 2 = deg 6!
    #   - Each private Ring-2 vertex has 1 edge in A + 1 edge in B + 2 along Ring 2 = deg 4!
    #   - Total: V = 1 + 7 + 21 + 7 + 1 = 37 vertices, max degree = 7, ZERO giant hubs, STRICTLY 4-CONNECTED!!
    # AND gluing TWO copies of [Layers 0, 1, 2 + Ring 3] back-to-back along Ring 3 (56 vertices):
    #   - Copy A: 29 deg-7 vertices! Copy B: 29 deg-7 vertices!
    #   - Ring 3 (56 vertices): degrees 4 and 6!
    #   - Total: V = 29 + 29 + 56 = 114 vertices, max degree = 7, ALL 58 interior vertices have EXACT DEGREE 7!!
    def build_double_dome_hyp7(layers: int) -> Tuple[int, List[Tuple[int, int]]]:
        faces = []
        # Build disk A with boundary ring R_bdry
        r1A = list(range(1, 8))
        for i in range(7):
            faces.append((0, r1A[i], r1A[(i + 1) % 7]))
        r2A = list(range(8, 29))
        def r2a(k): return r2A[k % 21]
        for i in range(7):
            u, un = r1A[i], r1A[(i + 1) % 7]
            faces.extend([(u, r2a(3*i), r2a(3*i+1)), (u, r2a(3*i+1), r2a(3*i+2)),
                          (u, r2a(3*i+2), r2a(3*i+3)), (u, r2a(3*i+3), un)])
        if layers == 1:
            # Mirror copy B sharing r2A!
            cB = 29
            r1B = list(range(30, 37))
            for i in range(7):
                faces.append((cB, r1B[(i + 1) % 7], r1B[i]))
            for i in range(7):
                u, un = r1B[i], r1B[(i + 1) % 7]
                faces.extend([(u, r2a(3*i+1), r2a(3*i)), (u, r2a(3*i+2), r2a(3*i+1)),
                              (u, r2a(3*i+3), r2a(3*i+2)), (u, un, r2a(3*i+3))])
            return 37, p3.edges_from_faces(faces)
        # layers == 2: add Ring 3 (56 verts: 29..84) shared between copy A and copy B!
        r3_st = []
        cur = 29
        for k in range(21):
            r3_st.append(cur)
            cur += 2 if (k % 3 == 0) else 3
        n3 = cur - 29
        r3 = list(range(29, cur))
        def r3a(j): return r3[j % n3]
        for k in range(21):
            u, un = r2a(k), r2a(k + 1)
            st = r3_st[k] - 29
            en = (r3_st[k + 1] - 29) if k < 20 else n3
            for j in range(st, en):
                faces.append((u, r3a(j), r3a(j + 1)))
            faces.append((u, r3a(en), un))
        # Mirror copy B (29 vertices: cB, r1B[7], r2B[21])
        baseB = cur
        cB = baseB
        r1B = list(range(baseB + 1, baseB + 8))
        r2B = list(range(baseB + 8, baseB + 29))
        def r2b(k): return r2B[k % 21]
        for i in range(7):
            faces.append((cB, r1B[(i + 1) % 7], r1B[i]))
        for i in range(7):
            u, un = r1B[i], r1B[(i + 1) % 7]
            faces.extend([(u, r2b(3*i+1), r2b(3*i)), (u, r2b(3*i+2), r2b(3*i+1)),
                          (u, r2b(3*i+3), r2b(3*i+2)), (u, un, r2b(3*i+3))])
        for k in range(21):
            u, un = r2b(k), r2b(k + 1)
            st = r3_st[k] - 29
            en = (r3_st[k + 1] - 29) if k < 20 else n3
            for j in range(st, en):
                faces.append((u, r3a(j + 1), r3a(j)))
            faces.append((u, un, r3a(en)))
        return baseB + 29, p3.edges_from_faces(faces)

    n_dd1, e_dd1 = build_double_dome_hyp7(1)
    degs_dd1 = Counter()
    for a, b in e_dd1: degs_dd1[a] += 1; degs_dd1[b] += 1
    th_dd1 = p3.solve_lovasz_theta_bar(n_dd1, e_dd1, strict=True)
    dw_dd1 = p3.solve_local_block_psd(n_dd1, e_dd1, p3.build_radius_blocks(n_dd1, e_dd1, 1, "edge"), strict=True)
    dw_dd1_ns = p3.solve_local_block_psd(n_dd1, e_dd1, p3.build_radius_blocks(n_dd1, e_dd1, 1, "edge"), strict=False)
    print(f"  [Planar DoubleDome_Hyp7(L=1), V={n_dd1}, degs={dict(sorted(Counter(degs_dd1.values()).items()))}]: "
          f"true={th_dd1:.6f} | DW={dw_dd1:.6f} (ns={dw_dd1_ns:.6f})", flush=True)

    n_dd2, e_dd2 = build_double_dome_hyp7(2)
    degs_dd2 = Counter()
    for a, b in e_dd2: degs_dd2[a] += 1; degs_dd2[b] += 1
    dw_dd2 = p3.solve_local_block_psd(n_dd2, e_dd2, p3.build_radius_blocks(n_dd2, e_dd2, 1, "edge"), strict=True)
    dw_dd2_ns = p3.solve_local_block_psd(n_dd2, e_dd2, p3.build_radius_blocks(n_dd2, e_dd2, 1, "edge"), strict=False)
    print(f"  [Planar DoubleDome_Hyp7(L=2), V={n_dd2}, degs={dict(sorted(Counter(degs_dd2.values()).items()))}]: "
          f"DW={dw_dd2:.6f} (ns={dw_dd2_ns:.6f})", flush=True)

    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 3F: Hyperbolic deg-7 Curvature & Planar deg-7 Ball Falsification Test",
        "elapsed_sec": round(elapsed, 3),
        "klein_quartic_dual_7reg": {"V": n_kq, "true_theta": round(th_kq, 6), "R1_wheel": round(w1_kq, 6), "DW_strict": round(dw_kq, 6), "DW_nonstrict": round(dw_kq_ns, 6)},
        "planar_S_hyp7_L1": {"V": n_h1, "true_theta": round(th_h1, 6), "DW_strict": round(dw_h1, 6), "DW_nonstrict": round(dw_h1_ns, 6)},
        "planar_DoubleDome_Hyp7_L1": {"V": n_dd1, "degs": dict(sorted(Counter(degs_dd1.values()).items())), "true_theta": round(th_dd1, 6), "DW_strict": round(dw_dd1, 6), "DW_nonstrict": round(dw_dd1_ns, 6)},
        "planar_DoubleDome_Hyp7_L2": {"V": n_dd2, "degs": dict(sorted(Counter(degs_dd2.values()).items())), "DW_strict": round(dw_dd2, 6), "DW_nonstrict": round(dw_dd2_ns, 6)},
    }
    out_path = Path(__file__).resolve().parent / "probe3f_dw_hyp7_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 3F finished in {elapsed:.2f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
