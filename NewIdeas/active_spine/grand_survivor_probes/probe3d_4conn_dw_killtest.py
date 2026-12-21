#!/usr/bin/env python3
"""
Probe 3D (Adversarial 4-Connected Killer Test for Double-Wheel Block-PSD <= 4.0!):
Probe 3C broke DW on 3-connected Kleetope(I_12) (4.1279 > 4, full of K_4s, removable by
3-line K_3 clique-sum splitting!), while ALL 100+ 4-connected planar triangulations stayed
<= 3.8334 < 4.0 — YET max 4-conn true theta climbed 3.000 (V=6) -> 3.236 (V=7) -> 3.468 (V=8) -> 3.667 (V=9)!

Now TRY TO BREAK Double-Wheel Block-PSD on STRICTLY 4-CONNECTED (no K_4, no separating triangle!)
planar triangulations:
  1. Exhaustively test ALL 4-connected spherical triangulations at V = 9 and V = 10!
     Identify the EXACT extremal 4-connected triangulations maximizing true theta(G_bar) and DW(G)!
  2. Test Octahedron-Kleetope of I_12 (replace faces of I_12 with nested octahedra -> strictly 4-connected,
     ZERO separating triangles? Wait: replacing a face by an octahedron creates a separating triangle!
     Instead, do a 4-connected edge-subdivision / vertex-splitting / 4-cycle gluing of the extremal
     V=9 (theta=11/3) and V=10 4-connected triangulations — and check BOTH 4-connected (no sep-K3)
     AND min-deg >= 4!).
  3. Test edge-width-4 locally planar 6-regular tori (T2_Circ13_134, T2_Circ19_178) and
     an adversarial 5-7 alternating torus (all deg 5 and 7, flat curvature avg 6)!
  4. Test whether a PURELY ANALYTICAL / CLOSED-FORM rank-1 Double-Wheel formula works on
     4-connected triangulations OR whether some 4-connected planar triangulation breaks DW > 4.0!
"""
from __future__ import annotations

import json
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import cvxpy as cp
import numpy as np

import probe2_choi_kim_e6_disks as p2
import probe3_convex_sdp_q2 as p3


def has_separating_triangle(n: int, faces: Sequence[Tuple[int, int, int]]) -> bool:
    """True iff the spherical triangulation has a non-facial triangle (hence NOT 4-connected!)."""
    face_set = {frozenset(f) for f in faces}
    adj: List[Set[int]] = [set() for _ in range(n)]
    for a, b, c in faces:
        adj[a].update((b, c))
        adj[b].update((a, c))
        adj[c].update((a, b))
    for u in range(n):
        nu = sorted(x for x in adj[u] if x > u)
        for i in range(len(nu)):
            v = nu[i]
            for j in range(i + 1, len(nu)):
                w = nu[j]
                if w in adj[v]:
                    if frozenset((u, v, w)) not in face_set:
                        return True
    return False


def build_57_torus(Mx: int, My: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Build the classic {5, 7} alternating toroidal triangulation (every vertex deg 5 or deg 7,
    average deg 6, strictly locally planar for Mx, My >= 3!):
    Start from an (2*Mx) x (2*My) rectangular grid of triangles, where we alternate diagonal
    orientation in checkerboard fashion? Wait: alternating diagonals in a square grid gives
    deg 4 and deg 8 (avg 6)! Let's test BOTH {4, 8} checkerboard torus AND {5, 7} Cairo-dual torus!
    First: {4, 8} checkerboard torus (4-connected locally planar, degs 4 and 8, V = 2*Mx*2*My)!
    """
    Lx, Ly = 2 * Mx, 2 * My
    def vid(r: int, c: int) -> int:
        return (r % Lx) * Ly + (c % Ly)
    es: Set[Tuple[int, int]] = set()
    def add(a: int, b: int) -> None:
        if a != b:
            es.add((min(a, b), max(a, b)))
    for r in range(Lx):
        for c in range(Ly):
            add(vid(r, c), vid(r, c + 1))
            add(vid(r, c), vid(r + 1, c))
            if (r + c) % 2 == 0:
                add(vid(r, c), vid(r + 1, c + 1))
            else:
                add(vid(r + 1, c), vid(r, c + 1))
    return Lx * Ly, sorted(es)


def build_cairo_dual_57_torus(Mx: int, My: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Exact {5, 7} planar/toroidal triangulation (dual of Cairo/floret? No: dual of snub-square 3.3.4.3.4?
    Wait: Cairo tiling has 5-gons with vertex degrees 3 and 4 -> dual has faces 3,4!
    For a TRIANGULATION with degrees {5, 7} (dual of a cubic {5,7} map, the 'haeckeilite' / pentaheptite!):
    Take a brick wall of 2x2 unit cells (4 vertices per cell: two deg-5, two deg-7 -> average deg 6!):
    In cell (r, c) in Z_Mx x Z_My, let vertices be:
      A(r,c), B(r,c) [deg 5], C(r,c), D(r,c) [deg 7]?
    Actually simplest exact pentaheptite (5-7) triangulation on Z_M x Z_M:
    Start from T_hex(2M x 2M) (all deg 6), and apply Stone-Wales edge-flips on a tiling of disjoint
    horizontal edges separated by 2 steps!
    Wait: in T_hex(Lx x Ly) with edges (r,c)-(r,c+1), (r,c)-(r+1,c), (r,c)-(r+1,c+1):
    Flipping edge (r,c)-(r+1,c+1) to (r+1,c)-(r,c+1) decreases deg(r,c) & deg(r+1,c+1) by 1 (-> 5)
    and increases deg(r+1,c) & deg(r,c+1) by 1 (-> 7)!
    If we flip ALL edges (r,c)-(r+1,c+1) with r % 2 == 0 and c % 2 == 0 (disjoint squares!):
      - Every (2a, 2b) and (2a+1, 2b+1) gets -1 -> degree 5!
      - Every (2a+1, 2b) and (2a, 2b+1) gets +1 -> degree 7!
      Check: EVERY vertex touches EXACTLY ONE flipped square!
      So ALL vertices have degree 5 (half) or 7 (half)! Exact {5, 7} pentaheptite torus!!
    """
    Lx, Ly = 2 * Mx, 2 * My
    def vid(r: int, c: int) -> int:
        return (r % Lx) * Ly + (c % Ly)
    es: Set[Tuple[int, int]] = set()
    def add(a: int, b: int) -> None:
        if a != b:
            es.add((min(a, b), max(a, b)))
    for r in range(Lx):
        for c in range(Ly):
            add(vid(r, c), vid(r, c + 1))
            add(vid(r, c), vid(r + 1, c))
            if r % 2 == 0 and c % 2 == 0:
                # Flipped diagonal!
                add(vid(r + 1, c), vid(r, c + 1))
            else:
                add(vid(r, c), vid(r + 1, c + 1))
    return Lx * Ly, sorted(es)


def build_4conn_double_wheel_stress_family(k: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Take a 4-connected graph with LOTS of 4-cycles and odd wheels:
    Glue k copies of the extremal V=9 4-connected graph? Or build an antiprism of k squares
    with subdivided 4-rings (a 4-connected tubular diamond chain with odd caps!).
    Actually: take a 3-antiprism / 4-antiprism / 5-antiprism stack!
    Even better: take Kleetope_I12's idea (which hit 4.1279 via K_4s) and replace each K_4
    by a 4-CONNECTED 4-wheel (insert a deg-4 vertex on each edge — i.e., medial/subdivision)!
    Wait: inserting a vertex on EVERY edge of I_12 (triangulating every face into 4 triangles =
    midpoint subdivision!) creates a 4-connected? Wait: the 3 midpoints of a face form a separating
    triangle! Instead, insert a 4-connected W_4 across every edge (bisect edge uv with a vertex x
    connected to u, v, a, b -> edge-subdivision!). Doing that on ALL 30 edges of I_12 creates
    30 deg-4 vertices and turns the 12 vertices of I_12 into deg-10 vertices (V = 42, ZERO K_4s,
    ZERO separating triangles -> STRICTLY 4-CONNECTED!!).
    """
    ico_faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
        (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
        (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
    ]
    # Subdivide every edge of I_12 with a vertex of degree 4? Wait: subdividing all 3 edges of a face
    # leaves an inner triangle (m_ab, m_bc, m_ca) which IS a face, not separating!
    # Wait: if we subdivide every edge (a, b) with m_ab, each face (a,b,c) becomes 4 faces:
    # (a, m_ab, m_ca), (b, m_bc, m_ab), (c, m_ca, m_bc), (m_ab, m_bc, m_ca).
    # Then each m_ab has deg 6, and each original vertex still has deg 5 (Wait: that's just Mid_B5_V42,
    # which we ALREADY tested in Probe 3C and got DW = 3.7655!).
    # What if we subdivide ONLY a matching / independent set of edges by inserting a deg-4 vertex
    # splitting edge (u, v) into (u, x, a), (v, x, a), (u, x, b), (v, x, b) -> deg(x) = 4!
    # Apply to a maximal set of 6 disjoint edges of I_12 (V = 18, strictly 4-connected, degs 4..7)!
    adj_f: Dict[Tuple[int, int], List[int]] = {}
    for a, b, c in ico_faces:
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
            key = (min(u, v), max(u, v))
            adj_f.setdefault(key, []).append(w)
    # Pick a perfect matching of 6 disjoint edges of I_12
    used = set()
    matching = []
    for (u, v) in sorted(adj_f.keys()):
        if u not in used and v not in used:
            matching.append((u, v))
            used.add(u)
            used.add(v)
    mset = set(matching)
    new_faces = []
    nxt = 12
    edge_mid = {}
    for e in matching:
        edge_mid[e] = nxt
        nxt += 1
    for a, b, c in ico_faces:
        # Check if any edge of (a,b,c) is in matching (at most 1 since it's a matching!)
        hit = None
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
            key = (min(u, v), max(u, v))
            if key in mset:
                hit = (u, v, w, edge_mid[key])
                break
        if hit is None:
            new_faces.append((a, b, c))
        else:
            u, v, w, mid = hit
            new_faces.append((u, mid, w))
            new_faces.append((mid, v, w))
    return nxt, p3.edges_from_faces(new_faces)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 3D: Exhaustive 4-Connected V=9, V=10 & Adversarial Torus/Planar DW Killer Hunt ===", flush=True)

    # 1. Enumerate ALL spherical triangulations up to V=10, filter to STRICTLY 4-CONNECTED (no sep-K3!)
    by_v = p2.enumerate_spherical_triangulations(10)

    strict_4conn_stats = {}
    worst_4conn_dw = (0.0, "", 0, [])
    worst_4conn_th = (0.0, "", 0, [])
    violations_4conn = []

    for v in (8, 9, 10):
        c4_list = []
        for idx, (_, faces) in enumerate(by_v[v]):
            if not has_separating_triangle(v, faces):
                c4_list.append((idx, faces))
        print(f"\n--- Strictly 4-Connected Spherical Triangulations at V = {v}: {len(c4_list)} graphs ---", flush=True)
        max_dw = 0.0
        max_th = 0.0
        top_dw_info = None
        top_th_info = None
        for idx, faces in c4_list:
            es = p3.edges_from_faces(faces)
            degs = [0] * v
            for a, b in es:
                degs[a] += 1
                degs[b] += 1
            b_dw = p3.build_radius_blocks(v, es, 1, "edge")
            dw_val = p3.solve_local_block_psd(v, es, b_dw, strict=True)
            th_val = p3.solve_lovasz_theta_bar(v, es, strict=True)
            if dw_val > max_dw:
                max_dw = dw_val
                top_dw_info = (f"V{v}_#{idx}", sorted(degs), round(th_val, 6), round(dw_val, 6))
            if th_val > max_th:
                max_th = th_val
                top_th_info = (f"V{v}_#{idx}", sorted(degs), round(th_val, 6), round(dw_val, 6))
            if dw_val > worst_4conn_dw[0]:
                worst_4conn_dw = (dw_val, f"V{v}_#{idx}", v, sorted(degs))
            if th_val > worst_4conn_th[0]:
                worst_4conn_th = (th_val, f"V{v}_#{idx}", v, sorted(degs))
            if dw_val > 4.0005:
                violations_4conn.append({"name": f"V{v}_#{idx}", "V": v, "degs": sorted(degs), "DW": round(dw_val, 6), "true": round(th_val, 6)})
        strict_4conn_stats[f"V={v}"] = {
            "count": len(c4_list),
            "max_true_theta": round(max_th, 6),
            "top_true_theta_graph": top_th_info,
            "max_DW": round(max_dw, 6),
            "top_DW_graph": top_dw_info,
        }
        print(f"  [V={v} strictly 4-conn ({len(c4_list)} graphs)] max true theta = {max_th:.6f} {top_th_info} | max DW = {max_dw:.6f} {top_dw_info}", flush=True)

    # 2. Adversarial locally planar tori & 4-connected planar stress tests!
    print("\n--- Adversarial Locally Planar Tori & 4-Connected Stress Maps ---", flush=True)
    adv = [
        ("T2_Circ13_ew4", *p3.build_circulant_torus(13, (1, 3, 4))),
        ("T2_Circ19_ew4", *p3.build_circulant_torus(19, (1, 7, 8))),
        ("Torus_48_checker_M3", *build_57_torus(3, 3)),
        ("Torus_57_pentahept_M3", *build_cairo_dual_57_torus(3, 3)),
        ("Torus_57_pentahept_M4", *build_cairo_dual_57_torus(4, 4)),
        ("I12_match_subdiv_4c", *build_4conn_double_wheel_stress_family(1)),
    ]
    adv_res = []
    for name, nv, es in adv:
        degs = [0] * nv
        for a, b in es:
            degs[a] += 1
            degs[b] += 1
        th = p3.solve_lovasz_theta_bar(nv, es, strict=True) if nv <= 40 else -1.0
        b_dw = p3.build_radius_blocks(nv, es, 1, "edge")
        dw_val = p3.solve_local_block_psd(nv, es, b_dw, strict=True)
        b_w1 = p3.build_radius_blocks(nv, es, 1, "vertex")
        w1_val = p3.solve_local_block_psd(nv, es, b_w1, strict=True)
        flag = "  <-- EXCEEDS 4!!" if dw_val > 4.0005 else ""
        adv_res.append({
            "name": name,
            "V": nv,
            "deg_range": [min(degs), max(degs)],
            "true_theta": round(th, 6) if th > 0 else None,
            "R1_wheel": round(w1_val, 6),
            "DW_strict": round(dw_val, 6),
        })
        print(
            f"  {name:24s} (V={nv:2d}, deg={min(degs):2d}..{max(degs):2d}): "
            f"true={th:7.5f} | R1-Wheel={w1_val:.5f} | DW={dw_val:.6f}{flag}",
            flush=True,
        )

    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 3D: Exhaustive Strictly 4-Connected V=8..10 & Locally Planar Torus DW Killer Hunt",
        "elapsed_sec": round(elapsed, 3),
        "strict_4conn_V8_to_V10": strict_4conn_stats,
        "violations_strict_4conn_above_4": violations_4conn,
        "adversarial_tori_and_4conn": adv_res,
    }
    out_path = Path(__file__).resolve().parent / "probe3d_4conn_dw_killtest_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 3D finished in {elapsed:.2f}s | STRICT 4-CONN VIOLATIONS > 4: {len(violations_4conn)} -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
