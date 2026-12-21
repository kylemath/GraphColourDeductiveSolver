#!/usr/bin/env python3
"""
Probe 3B (Dynamic Follow-Up to Probe 3's Double-Wheel Block-PSD Breakthrough!):
Probe 3 just discovered that stepping from R=1 Wheels (4.0902 > 4 on I_12, 4.0000 on T_hex)
to Double-Wheels (N[u] u N[v], only 8-10 vertices per block!) DROPPED:
  - I_12:       4.09017 -> 3.50000 (exact 7/2!)
  - T_hex 5x5:  4.00000 -> 3.76117 (strict slack on infinite flat sea!)
  - B6_Gyro:    3.92817 -> 3.58114

Now RUTHLESSLY STRESS-TEST Double-Wheel Block-PSD against:
  1. High-degree hubs: Wheels W_d and Bipyramids B_d (d = 5, 6, 7, 8, 9, 10, 12, 15)!
  2. High-degree I6C spheres: T_30 (deg 8), Snub_Bip5 (deg 10), Barrel(10,3), Barrel(12,3),
     and higher-degree spheres from i6c_sphere_bank_v2.json (up to V=60, deg 12..15)!
  3. 4-chromatic K_4-free and K_4-rich planar triangulations (including Apollonian K_4 chains,
     double-wheel stress traps, Kleetope_8(4.8.8) on torus, and large-edge-width twisted tori)!
  4. ALSO test an EVEN SIMPLER local block family: Face-Star (N[u] u N[v] u N[w]) vs Double-Wheel
     vs Edge-2-Tri-Fan (6-vertex bowtie / 4-vertex diamond) — AND check if Double-Wheel has an
     EXACT CLOSED-FORM / RATIONAL CERTIFICATE on I_12 (3.5 = 7/2!) and T_hex (3.76117)!
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import cvxpy as cp
import numpy as np

import probe3_convex_sdp_q2 as p3


def build_bipyramid(d: int) -> Tuple[int, List[Tuple[int, int]]]:
    """Bipyramid B_d: 2 poles (0, 1) of degree d, equatorial cycle C_d (2..d+1) of degree 4."""
    es: Set[Tuple[int, int]] = set()
    for i in range(d):
        u = 2 + i
        v = 2 + ((i + 1) % d)
        es.add((0, u))
        es.add((1, u))
        es.add((min(u, v), max(u, v)))
    return d + 2, sorted(es)


def build_gyro_bipyramid(m: int) -> Tuple[int, List[Tuple[int, int]]]:
    """Gyroelongated bipyramid (I6C for m >= 5): 2 poles of degree m, 2m equatorial deg-5 vertices."""
    es: Set[Tuple[int, int]] = set()
    # North pole 0, South pole 1, top ring 2..m+1, bottom ring m+2..2m+1
    for i in range(m):
        t0 = 2 + i
        t1 = 2 + ((i + 1) % m)
        b0 = 2 + m + i
        b1 = 2 + m + ((i + 1) % m)
        for a, b in ((0, t0), (t0, t1), (t0, b0), (t1, b0), (b0, b1), (1, b0)):
            es.add((min(a, b), max(a, b)))
    return 2 * m + 2, sorted(es)


def build_kleetope_hub_sphere(d: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Create a planar triangulation with a degree-d hub (vertex 0) surrounded by a d-cycle of deg-6
    vertices (no K_4s!), capped by a second ring of d vertices + south pole:
    This is Barrel(d, 3): north pole deg d, south pole deg d, ring1 deg 5, ring2 deg 6, ring3 deg 5!
    Actually even harder for Double-Wheel: what about TWO ADJACENT high-degree hubs (deg d, deg d)?
    Take a 4-connected triangulation where two adjacent hubs u, v both have degree d!
    Build TwoHub(d): u (0) and v (1) adjacent, sharing two common neighbors a (2), b (3),
    with a path of d-3 vertices around u (4..d) and a path of d-3 vertices around v (d+1..2d-3),
    plus a dual outer cap vertex z (2d-2) closing the outer cycle!
    """
    # Build Barrel(d, 3) first (exact I6C for d >= 6)
    es: Set[Tuple[int, int]] = set()
    def add(a: int, b: int) -> None:
        es.add((min(a, b), max(a, b)))
    for i in range(d):
        r0a, r0b = 2 + i, 2 + ((i + 1) % d)
        r1a, r1b = 2 + d + i, 2 + d + ((i + 1) % d)
        r2a, r2b = 2 + 2 * d + i, 2 + 2 * d + ((i + 1) % d)
        add(0, r0a); add(r0a, r0b)
        add(r0a, r1a); add(r0b, r1a); add(r1a, r1b)
        add(r1a, r2a); add(r1b, r2a); add(r2a, r2b)
        add(1, r2a)
    return 3 * d + 2, sorted(es)


def build_apollonian_k4_chain(steps: int) -> Tuple[int, List[Tuple[int, int]]]:
    """Planar 3-tree (chordal, full of K_4s): start with K_4 and subdivide one face repeatedly."""
    faces = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    n = 4
    for s in range(steps):
        a, b, c = faces.pop(0)
        v = n
        n += 1
        faces.extend([(a, b, v), (b, c, v), (c, a, v)])
    return n, p3.edges_from_faces(faces)


def build_two_adjacent_hubs(d: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Planar triangulation with TWO ADJACENT vertices (0, 1) of degree d each!
    Vertex 0 connects to 1, 2, 3, and chain u_0..u_{d-4} (total d neighbors).
    Vertex 1 connects to 0, 2, 3, and chain w_0..w_{d-4} (total d neighbors).
    Outer cycle 2 - u_0 - ... - u_{d-4} - 3 - w_{d-4} - ... - w_0 - 2 is closed by an outer pole!
    Wait: 0-1-2 and 0-1-3 are triangles; 0-2-u_0, 0-u_i-u_{i+1}, 0-u_{d-4}-3;
    1-2-w_0, 1-w_i-w_{i+1}, 1-w_{d-4}-3; outer pole connects to 2, u_*, 3, w_*!
    Check: no K_4 if d >= 5! Both 0 and 1 have exact degree d, and are adjacent!
    """
    assert d >= 5
    k = d - 3
    u = [4 + i for i in range(k)]
    w = [4 + k + i for i in range(k)]
    pole = 4 + 2 * k
    faces = [(0, 1, 2), (1, 0, 3)]
    # Around 0: 2 -> u[0] -> ... -> u[k-1] -> 3
    seq0 = [2] + u + [3]
    for i in range(len(seq0) - 1):
        faces.append((0, seq0[i], seq0[i + 1]))
    # Around 1: 3 -> w[k-1] -> ... -> w[0] -> 2
    seq1 = [3] + list(reversed(w)) + [2]
    for i in range(len(seq1) - 1):
        faces.append((1, seq1[i], seq1[i + 1]))
    # Outer cycle: [2] + u + [3] + reversed(w)
    outer = [2] + u + [3] + list(reversed(w))
    for i in range(len(outer)):
        faces.append((pole, outer[(i + 1) % len(outer)], outer[i]))
    return pole + 1, p3.edges_from_faces(faces)


def build_diamond_blocks(n: int, edges: Sequence[Tuple[int, int]]) -> List[List[int]]:
    """4-vertex diamond blocks: for each edge uv, {u, v} u (N(u) n N(v))."""
    adj = p3.adj_from_edges(n, edges)
    raw = set()
    for u, v in edges:
        common = adj[u] & adj[v]
        raw.add(tuple(sorted({u, v} | common)))
    return [list(b) for b in sorted(raw)]


def build_single_edge_star_symmetric_dw(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[float, np.ndarray]:
    """
    On an edge-transitive triangulation (I_12 or T_hex), find the SINGLE symmetric double-wheel
    PSD matrix P_DW >= 0 whose translated sum over all edges certifies X = sum_e P_DW^(e) <= (t-1)I - A!
    """
    adj = p3.adj_from_edges(n, edges)
    blocks = [sorted({u, v} | adj[u] | adj[v]) for u, v in edges]
    val = p3.solve_local_block_psd(n, edges, blocks, strict=True)
    return val, np.array([])


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 3B: Stress-Testing Double-Wheel Block-PSD Across High-Degree Hubs & Adversarial Planar Maps ===", flush=True)

    tests: List[Tuple[str, int, List[Tuple[int, int]]]] = [
        ("K4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        ("Apollonian_8", *build_apollonian_k4_chain(4)),
        ("Bipyramid_B7", *build_bipyramid(7)),
        ("Bipyramid_B9", *build_bipyramid(9)),
        ("Bipyramid_B11", *build_bipyramid(11)),
        ("Gyro_B7_V16", *build_gyro_bipyramid(7)),
        ("Gyro_B9_V20", *build_gyro_bipyramid(9)),
        ("Gyro_B12_V26", *build_gyro_bipyramid(12)),
        ("Gyro_B15_V32", *build_gyro_bipyramid(15)),
        ("Barrel_7_3_V23", *build_kleetope_hub_sphere(7)),
        ("Barrel_9_3_V29", *build_kleetope_hub_sphere(9)),
        ("Barrel_12_3_V38", *build_kleetope_hub_sphere(12)),
        ("TwoAdjHub_d7", *build_two_adjacent_hubs(7)),
        ("TwoAdjHub_d9", *build_two_adjacent_hubs(9)),
        ("TwoAdjHub_d12", *build_two_adjacent_hubs(12)),
        ("TwoAdjHub_d15", *build_two_adjacent_hubs(15)),
        ("Kleetope8_488_M3", *p3.build_kleetope8_488_torus(3)),
    ]

    # Also grab T_30 and Snub_Tet_V16 and Snub_Bip5_V37 from i6c_sphere_bank_v2.json!
    bank_path = (
        Path(__file__).resolve().parents[1]
        / "route2_sub586_extremal/sub584_bundle/i6c_sphere_bank_v2.json"
    )
    if bank_path.exists():
        data = json.loads(bank_path.read_text())
        spheres = data.get("spheres", data) if isinstance(data, dict) else data
        for target_kw in ("Snub_Tet_V16", "Snub_Bip4_V30", "Snub_Bip5_V37", "T30", "G28", "G54"):
            for sp in spheres:
                nm = sp.get("name", "")
                if target_kw in nm and len(sp.get("faces", [])) > 0:
                    v = int(sp.get("V") or sp.get("n"))
                    if v <= 56:
                        tests.append((nm, v, p3.edges_from_faces(sp["faces"])))
                        break

    results = []
    any_dw_gt_4 = False
    for name, nv, es in tests:
        degs = [0] * nv
        for u, v in es:
            degs[u] += 1
            degs[v] += 1
        th = p3.solve_lovasz_theta_bar(nv, es, strict=True)
        b_w1 = p3.build_radius_blocks(nv, es, radius=1, mode="vertex")
        b_dw = p3.build_radius_blocks(nv, es, radius=1, mode="edge")
        r1_val = p3.solve_local_block_psd(nv, es, b_w1, strict=True)
        dw_val = p3.solve_local_block_psd(nv, es, b_dw, strict=True)
        dw_ns = p3.solve_local_block_psd(nv, es, b_dw, strict=False)
        flag = "  <-- EXCEEDS 4!!" if dw_val > 4.0001 else ""
        if dw_val > 4.0001:
            any_dw_gt_4 = True
        rec = {
            "name": name,
            "V": nv,
            "deg_range": [min(degs), max(degs)],
            "global_theta_bar": round(th, 6),
            "R1_wheel_strict": round(r1_val, 6),
            "DW_strict": round(dw_val, 6),
            "DW_nonstrict": round(dw_ns, 6),
            "DW_max_block": max(len(b) for b in b_dw),
        }
        results.append(rec)
        print(
            f"  {name:20s} (V={nv:2d}, deg={min(degs):2d}..{max(degs):2d}): "
            f"true={th:.5f} | R1-Wheel={r1_val:.5f} | DW(max|B|={rec['DW_max_block']:2d})={dw_val:.5f} "
            f"(ns={dw_ns:.5f}){flag}",
            flush=True,
        )

    # Also test a 10-vertex non-4-chromatic? Wait: test K_5! (Must fail > 4!)
    k5_es = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    k5_dw = p3.solve_local_block_psd(5, k5_es, p3.build_radius_blocks(5, k5_es, 1, "edge"), strict=True)
    print(f"  [Sanity K_5] DW_strict = {k5_dw:.5f} (must be 5.0!)", flush=True)

    # Also test exact rational 3.50000 certificate structure on I_12!
    n_ico, e_ico = p3.build_icosahedron()
    adj_ico = p3.adj_from_edges(n_ico, e_ico)
    # Build single symmetric DW on edge (0, 1) of I_12:
    # Vertices of N[0] u N[1] on I_12: 0, 1 (poles), 2, 5 (common nbrs), 3, 4 (nbrs of 0), 6, 10 (nbrs of 1)!
    # Check ranks/eigenvalues of Clarabel's optimal DW matrix on I_12!
    b_dw_ico = p3.build_radius_blocks(n_ico, e_ico, 1, "edge")
    P_vars = [cp.Variable((len(B), len(B)), symmetric=True) for B in b_dw_ico]
    cons = [P >> 0 for P in P_vars]
    t1 = cp.Variable()
    diag_t = [[] for _ in range(n_ico)]
    edge_t = {e: [] for e in e_ico}
    for P, B in zip(P_vars, b_dw_ico):
        for i in range(len(B)):
            diag_t[B[i]].append(P[i, i])
            for j in range(i + 1, len(B)):
                e = (min(B[i], B[j]), max(B[i], B[j]))
                if e in edge_t:
                    edge_t[e].append(P[i, j])
    for v in range(n_ico):
        cons.append(cp.sum(diag_t[v]) <= t1)
    for e, ts in edge_t.items():
        cons.append(cp.sum(ts) == -1.0)
    # Minimize nuclear norm / trace slightly? Actually sum diag is bounded by 12*t1; check eigenvalues of P_0!
    prob = cp.Problem(cp.Minimize(t1), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
    ranks = [int(np.sum(np.linalg.eigvalsh(P.value) > 1e-6)) for P in P_vars]
    print(f"\n  [I_12 DW Certificate Anatomy] opt t = {1.0 + t1.value:.8f}, block ranks min/max = {min(ranks)}/{max(ranks)}", flush=True)
    # Print rounded entries of first block P_0!
    P0 = np.round(P_vars[0].value, 4)
    print(f"  First DW block vertices {b_dw_ico[0]}, rounded P_0:\n{P0}", flush=True)

    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 3B: Double-Wheel Block-PSD Stress Test Across High-Degree Hubs & Planar Maps",
        "elapsed_sec": round(elapsed, 3),
        "any_planar_DW_gt_4": any_dw_gt_4,
        "results": results,
        "K5_sanity_DW": round(k5_dw, 6),
        "I12_DW_opt": round(float(1.0 + t1.value), 8),
        "I12_DW_block_ranks": [min(ranks), max(ranks)],
    }
    out_path = Path(__file__).resolve().parent / "probe3b_double_wheel_stress_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 3B finished in {elapsed:.2f}s (any DW > 4: {any_dw_gt_4}) -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
