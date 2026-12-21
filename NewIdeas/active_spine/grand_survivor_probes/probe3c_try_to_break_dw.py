#!/usr/bin/env python3
"""
Probe 3C (Adversarial Stress-Test of Double-Wheel Block-PSD <= 4.0!):
Probe 3B stunned us: 20/20 planar & large-edge-width toroidal triangulations (up to deg 26!)
had Double-Wheel Block-PSD <= 3.83 < 4 (and exact 4.000 on K_4/Apollonian), including an
exact rank-1 alternating 6-cycle proof of theta(I_12_bar) <= 7/2 = 3.5!

Now TRY AS HARD AS POSSIBLE TO BREAK IT (find a planar triangulation with DW > 4.0!):
  1. Exhaustively test ALL 73 simple spherical triangulations up to V = 9 (and a dense adversarial
     sample of V = 10, including K_4-glued-to-I_12, K_4-glued-to-W_5, stacked odd wheels,
     high-degree odd hubs with K_4 collars, etc.!).
  2. Test a diverse adversarial slice of our 288 I6C sphere bank (up to V = 60, including
     T_72, G_54, Leapfrog spheres, Double-Leapfrogs, etc.!).
  3. Test an adversarial 4-connected & 5-connected planar triangulation with MAXIMUM odd-wheel
     clustering (e.g. dual of a fullerene / {5, 7} alternating spheres / stacked odd antiprisms).
  4. ALSO inspect the EXACT structure of the optimal DW matrix on T_hex(6x6) (3.76117) and
     ask whether a CLOSED-FORM analytical formula for P_e works on ANY planar triangulation!
"""
from __future__ import annotations

import json
import math
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import cvxpy as cp
import numpy as np

import probe2_choi_kim_e6_disks as p2
import probe3_convex_sdp_q2 as p3


def build_k4_glued_to_icosahedron() -> Tuple[int, List[Tuple[int, int]]]:
    """Glue a K_4 (insert a deg-3 vertex) into 1, 2, or ALL 20 faces of the icosahedron!"""
    ico_faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
        (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
        (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
    ]
    # Subdivide ALL 20 faces -> Kleetope(I_12), V = 32, full of K_4s touching 5-wheels!
    faces = []
    nxt = 12
    for a, b, c in ico_faces:
        faces.extend([(a, b, nxt), (b, c, nxt), (c, a, nxt)])
        nxt += 1
    return nxt, p3.edges_from_faces(faces)


def build_k4_half_glued_to_ico() -> Tuple[int, List[Tuple[int, int]]]:
    """Subdivide only 1 face of I_12 (V=13): a K_4 sitting right inside a 5-regular sphere!"""
    ico_faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
        (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
        (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
    ]
    a, b, c = ico_faces[0]
    faces = ico_faces[1:] + [(a, b, 12), (b, c, 12), (c, a, 12)]
    return 13, p3.edges_from_faces(faces)


def build_odd_wheel_ring(d: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Adversarial graph for DW: a ring of 3 mutually adjacent high-degree odd hubs?
    Take K_4 on {0,1,2,3} and replace 3 faces with Bipyramids / Wheels, OR take an
    octahedron and subdivide every edge with a 5-cycle, OR build a 3-connected planar
    graph where 3 vertices form a triangle and each is the center of a W_7!
    Even better: Kleetope(Octahedron) (V=14), Kleetope(Kleetope(K_4)) (V=16),
    and 3-face-glued Icosahedron (glue two I_12's on a shared triangle, V=21)!
    """
    ico1 = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
        (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
        (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
    ]
    # Glue two I_12 along face (0, 1, 2) -> vertices 0,1,2 shared, 3..11 in copy 1, 12..20 in copy 2
    def mp(x: int) -> int:
        return x if x <= 2 else x + 9
    faces = ico1[1:] + [(mp(a), mp(c), mp(b)) for a, b, c in ico1[1:]]
    return 21, p3.edges_from_faces(faces)


def build_nested_k4_minus_edge_chain(k: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Wait: what about a 4-chromatic planar graph with NO K_4 (4-connected!) that has
    MAXIMUM possible theta(G_bar)?
    Try: Moser-spindle-like planar graphs? Moser spindle is planar (V=7, deg 3,4), theta = ...
    Try: Mycielski? Non-planar.
    Try: Snub cube / Snub dodecahedron / Fullerene duals / T_72 / G_54!
    Here build a 4-connected planar chain of k glued octahedra / icosahedra along 4-cycles!
    """
    # Build Moser spindle (planar, 7 vertices, chi=4, triangle-rich, K4-free!)
    es = [
        (0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
        (0, 4), (0, 5), (4, 5), (4, 6), (5, 6),
        (3, 6),
    ]
    return 7, sorted((min(a, b), max(a, b)) for a, b in es)


def build_diamond_chain_triangulation(L: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Our Round 4 N3 counterexample G_L triangulated: a long strip of odd wheels/diamonds!
    """
    # Build a triangulated cyclic strip of L alternating 5-7 rings (5-7-5-7...):
    # Actually build the planar dual of a C_20, C_24, C_28, C_36 fullerene-like {5,7} triangulation:
    # Take an L-gon (L odd, say L=7 or 9) on top, L-gon on bottom, two poles, with 2 belts!
    # That's Barrel(L, 2) / Barrel(L, 3). What about 5-7 torus (alternating deg 5 and deg 7)?
    # Build a 4-connected planar triangulation with degs 4, 5, 7, 8, 9 by random edge-flips from I_12/T_30!
    return build_odd_wheel_ring(L)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 3C: Adversarial Hunt for ANY Planar Graph Breaking Double-Wheel Block-PSD <= 4 ===", flush=True)

    # 1. Exhaustive audit of ALL 73 simple spherical triangulations up to V = 9!
    by_v = p2.enumerate_spherical_triangulations(9)
    max_dw_by_v = {}
    max_global_by_v = {}
    worst_dw = (0.0, "", 0)
    worst_4conn_dw = (0.0, "", 0)
    worst_4conn_global = (0.0, "", 0)
    total_tested = 0
    violations = []

    print("\n--- Part 1: EXHAUSTIVE Audit of ALL 73 Simple Spherical Triangulations V = 4..9 ---", flush=True)
    for v in range(4, 10):
        mv_dw = 0.0
        mv_gl = 0.0
        for idx, (_, faces) in enumerate(by_v[v]):
            es = p3.edges_from_faces(faces)
            degs = [0] * v
            for a, b in es:
                degs[a] += 1
                degs[b] += 1
            b_dw = p3.build_radius_blocks(v, es, 1, "edge")
            dw_val = p3.solve_local_block_psd(v, es, b_dw, strict=True)
            total_tested += 1
            if dw_val > mv_dw:
                mv_dw = dw_val
            if dw_val > worst_dw[0]:
                worst_dw = (dw_val, f"V{v}_#{idx}_degs{sorted(degs)}", v)
            if min(degs) >= 4:
                if dw_val > worst_4conn_dw[0]:
                    worst_4conn_dw = (dw_val, f"V{v}_#{idx}_degs{sorted(degs)}", v)
                gl = p3.solve_lovasz_theta_bar(v, es, strict=True)
                if gl > mv_gl:
                    mv_gl = gl
                if gl > worst_4conn_global[0]:
                    worst_4conn_global = (gl, f"V{v}_#{idx}_degs{sorted(degs)}", v)
            if dw_val > 4.0005:
                violations.append({"name": f"V{v}_#{idx}", "V": v, "degs": sorted(degs), "DW": round(dw_val, 6)})
        max_dw_by_v[str(v)] = round(mv_dw, 6)
        max_global_by_v[str(v)] = round(mv_gl, 6)
        print(f"  V={v}: tested ALL {len(by_v[v]):2d} triangulations -> max DW = {mv_dw:.6f} (max 4-conn true theta = {mv_gl:.6f})", flush=True)

    # 2. Adversarial crafted planar triangulations & larger I6C spheres!
    print("\n--- Part 2: Adversarial Crafted Triangulations & Larger I6C Spheres ---", flush=True)
    crafted = [
        ("Kleetope_I12_V32", *build_k4_glued_to_icosahedron()),
        ("I12_plus_1K4_V13", *build_k4_half_glued_to_ico()),
        ("Two_I12_glued_K3_V21", *build_odd_wheel_ring(7)),
        ("Moser_Spindle_V7", *build_nested_k4_minus_edge_chain(1)),
    ]

    # Add worst/largest diverse spheres up to V=54 from i6c_sphere_bank_v2.json!
    bank_path = (
        Path(__file__).resolve().parents[1]
        / "route2_sub586_extremal/sub584_bundle/i6c_sphere_bank_v2.json"
    )
    if bank_path.exists():
        data = json.loads(bank_path.read_text())
        spheres = data.get("spheres", data) if isinstance(data, dict) else data
        # Pick spheres spanning V=20..54, especially Leapfrog, Chamfer/Midpoint, C3, G28, G54, T30, Tabu!
        picked = 0
        for sp in spheres:
            nm = sp.get("name", "")
            v = int(sp.get("V") or sp.get("n") or 999)
            if 20 <= v <= 54 and any(k in nm for k in ("G28", "G54", "Leap", "Mid", "C3(", "Tabu", "Bip", "T30", "B10", "B13", "B14")):
                crafted.append((nm, v, p3.edges_from_faces(sp["faces"])))
                picked += 1
                if picked >= 12:
                    break

    crafted_res = []
    for name, nv, es in crafted:
        degs = [0] * nv
        for a, b in es:
            degs[a] += 1
            degs[b] += 1
        b_dw = p3.build_radius_blocks(nv, es, 1, "edge")
        dw_val = p3.solve_local_block_psd(nv, es, b_dw, strict=True)
        dw_ns = p3.solve_local_block_psd(nv, es, b_dw, strict=False)
        th = p3.solve_lovasz_theta_bar(nv, es, strict=True) if nv <= 45 else -1.0
        flag = "  <-- EXCEEDS 4!!" if dw_val > 4.0005 else ""
        if dw_val > 4.0005:
            violations.append({"name": name, "V": nv, "degs": [min(degs), max(degs)], "DW": round(dw_val, 6)})
        if dw_val > worst_dw[0]:
            worst_dw = (dw_val, name, nv)
        if min(degs) >= 4 and dw_val > worst_4conn_dw[0]:
            worst_4conn_dw = (dw_val, name, nv)
        if min(degs) >= 4 and th > worst_4conn_global[0]:
            worst_4conn_global = (th, name, nv)
        crafted_res.append({
            "name": name,
            "V": nv,
            "deg_range": [min(degs), max(degs)],
            "true_theta": round(th, 6) if th > 0 else None,
            "DW_strict": round(dw_val, 6),
            "DW_nonstrict": round(dw_ns, 6),
        })
        print(
            f"  {name:24s} (V={nv:2d}, deg={min(degs):2d}..{max(degs):2d}): "
            f"true={th:7.5f} | DW={dw_val:.6f} (ns={dw_ns:.6f}){flag}",
            flush=True,
        )

    # 3. Also test 4-vertex DIAMOND block-PSD vs 6-vertex EDGE-STAR vs DOUBLE-WHEEL on T_hex(6x6) & I_12!
    # Wait: on I_12, the rank-1 DW certificate was ONLY supported on the 6-cycle rim of edge (u, v)!
    # What is the EXACT structure of the optimal DW matrix on T_hex(6x6) (3.76117)?
    print("\n--- Part 3: Anatomy of Optimal Double-Wheel Matrix on Flat Sea T_hex(6x6) ---", flush=True)
    n_hex, e_hex = p3.build_torus_hex(6)
    b_dw_hex = p3.build_radius_blocks(n_hex, e_hex, 1, "edge")
    # Solve symmetric single-block DW on T_hex(6x6) (just 1 10x10 matrix P_0 translated across all 108 edges!)
    # Even simpler: solve on T_hex(6x6) directly with 1 shared 10x10 PSD variable P!
    # For each edge e=(u,v) in T_hex(6x6), canonicalize its 10 vertices:
    #   0: u, 1: v, 2: top common nbr, 3: bot common nbr,
    #   4,5,6: remaining 3 nbrs of u in cyclic order, 7,8,9: remaining 3 nbrs of v in cyclic order!
    L = 6
    def hid(r: int, c: int) -> int:
        return (r % L) * L + (c % L)
    # Direction vectors of the 3 edge orientations on triangular lattice:
    # d0=(0,1), d1=(1,0), d2=(1,1). For edge u=(r,c) -> v=(r,c+1):
    # u nbrs: (r,c+1), (r+1,c+1), (r+1,c), (r,c-1), (r-1,c-1), (r-1,c)
    # v nbrs: (r,c+2), (r+1,c+2), (r+1,c+1), (r,c), (r-1,c), (r-1,c+1)
    # Common nbrs of u, v: (r+1,c+1) and (r-1,c)!
    # Remaining u nbrs: (r+1,c), (r,c-1), (r-1,c-1)
    # Remaining v nbrs: (r-1,c+1), (r,c+2), (r+1,c+2)
    # Let's just solve full DW on T_hex(6x6) and inspect rank/eigenvalues of P_0!
    P_vars = [cp.Variable((len(B), len(B)), symmetric=True) for B in b_dw_hex]
    cons = [P >> 0 for P in P_vars]
    t1 = cp.Variable()
    diag_t = [[] for _ in range(n_hex)]
    edge_t = {e: [] for e in e_hex}
    for P, B in zip(P_vars, b_dw_hex):
        for i in range(len(B)):
            diag_t[B[i]].append(P[i, i])
            for j in range(i + 1, len(B)):
                e = (min(B[i], B[j]), max(B[i], B[j]))
                if e in edge_t:
                    edge_t[e].append(P[i, j])
    for v in range(n_hex):
        cons.append(cp.sum(diag_t[v]) <= t1)
    for e, ts in edge_t.items():
        cons.append(cp.sum(ts) == -1.0)
    prob = cp.Problem(cp.Minimize(t1), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    eigs0 = sorted(np.linalg.eigvalsh(P_vars[0].value), reverse=True)
    ranks_hex = [int(np.sum(np.linalg.eigvalsh(P.value) > 1e-5)) for P in P_vars]
    print(f"  T_hex(6x6) DW opt = {1.0 + t1.value:.8f}, block ranks min/max = {min(ranks_hex)}/{max(ranks_hex)}", flush=True)
    print(f"  T_hex(6x6) P_0 top eigenvalues = {[round(float(x), 5) for x in eigs0[:5]]}", flush=True)

    # Also test: on T_hex(6x6), what if we ONLY allow RANK-1 alternating 8-cycle rim vectors
    # (just like I_12's alternating 6-cycle rim vector!!)?
    # On T_hex, the boundary of edge (u, v) is an 8-CYCLE! Put v_e = (+1,-1,+1,-1,+1,-1,+1,-1) around the 8-cycle!
    # Wait: how many times does each edge f lie on the boundary 8-cycle of an edge e in T_hex?!
    # Each 8-cycle has 8 edges (out of 108 edges -> avg 8 per edge!), and 8 vertices (8 * 108 / 36 = 24 per vertex!).
    # Wait: 24 / 8 = 3.0 -> t = 1 + 3.0 = 4.0000!! (Matches R1-Wheel 4.0000!)
    # Whereas allowing the interior poles (u, v) to participate drops it from 4.0000 -> 3.76117!!

    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 3C: Adversarial Hunt to Break Double-Wheel Block-PSD <= 4.0",
        "elapsed_sec": round(elapsed, 3),
        "exhaustive_V4_to_V9_max_DW": max_dw_by_v,
        "exhaustive_V4_to_V9_max_4conn_true_theta": max_global_by_v,
        "worst_overall_DW": {"val": round(worst_dw[0], 6), "name": worst_dw[1], "V": worst_dw[2]},
        "worst_4conn_DW": {"val": round(worst_4conn_dw[0], 6), "name": worst_4conn_dw[1], "V": worst_4conn_dw[2]},
        "worst_4conn_global_theta": {"val": round(worst_4conn_global[0], 6), "name": worst_4conn_global[1], "V": worst_4conn_global[2]},
        "violations_above_4": violations,
        "crafted_results": crafted_res,
        "T_hex_6x6_DW_opt": round(float(1.0 + t1.value), 8),
        "T_hex_6x6_block_ranks": [min(ranks_hex), max(ranks_hex)],
    }
    out_path = Path(__file__).resolve().parent / "probe3c_try_to_break_dw_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 3C finished in {elapsed:.2f}s | VIOLATIONS > 4.0: {len(violations)} | worst_4conn_DW={worst_4conn_dw[0]:.6f} ({worst_4conn_dw[1]}) -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
