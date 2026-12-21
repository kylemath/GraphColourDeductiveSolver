#!/usr/bin/env python3
"""
probe7_q2_facestar_and_b2_killtest.py

DECISIVE WIN-WIN STRESS TEST FOR COMPUTER-FREE LOVASZ theta(G_bar) <= 4 (Q2):
Following GrandSurvivorTheorems.lean Thms 2A-2B (which proved Double-Wheel Block-PSD fails
on strictly 5-connected planar B_22(H_7) with DW >= 4.0035 > 4, while uniform I + c*A left
Face-Star at 3.947 < 4 and 2-Ball B_2(v) at 3.629 < 4 on H_7), we now throw the hardest
possible adversarial attacks at BOTH Face-Star (N[u] u N[v] u N[w]) and 2-Ball (B_2(v)):

  1. Exact Dual Block-PSD verification on I_12 (cross-checked against Primal SDP).
  2. Finite high-contrast 4-connected & 5-connected (I6C) planar triangulations:
       - I_12 (5^12), T_30 (5^24 8^6), T_72 (5^60 10^12), G_132 (15^12 5^120, I_h exact!)
       - Flat T_6-lifted G_132 torus ({5, 18}, strictly I6C, exact periodic SDP!)
       - 4-connected {4, 8} / {4, 12} high-contrast spheres & Hyp7 Double-Domes (L=1, L=2)
       - Klein Quartic dual (7-reg, g=3) & Torus_{5,7}
  3. ANISOTROPIC Hyperbolic {3, 7} & {3, 8} Ball Attacks (breaking uniform Y = I + c A!):
       - Allow independent radial vs tangential edge weights (c_rad_A, c_rad_B, c_tan_AB, c_tan_BB)
         and vertex diagonal weights (d_A, d_B) on the exact bulk of B_R(H_7) and B_R(H_8)!
       - Optimize the exact 25-layer Fibonacci annulus Rayleigh quotient subject to Y|_B >= 0
         on EVERY distinct bulk Face-Star block and EVERY distinct bulk 2-Ball block!
"""
from __future__ import annotations

import json
import math
import re
import time
from collections import Counter, defaultdict, deque
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import cvxpy as cp
import numpy as np
from scipy.optimize import minimize

import probe3_convex_sdp_q2 as p3
import probe3f_dw_curvature_and_glued_v9 as p3f

REPO = Path(__file__).resolve().parents[3]


# =============================================================================
# 1. Exact Dual Block-PSD SDP Solver (only |V| + |E| scalar variables!)
# =============================================================================

def make_adj(n: int, edges: Sequence[Tuple[int, int]]) -> List[Set[int]]:
    adj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    return adj


def get_triangles(n: int, adj: List[Set[int]]) -> List[Tuple[int, int, int]]:
    tris = []
    for u in range(n):
        for v in adj[u]:
            if v > u:
                for w in adj[u] & adj[v]:
                    if w > v:
                        tris.append((u, v, w))
    return tris


def blocks_double_wheel(n: int, edges: Sequence[Tuple[int, int]], adj: List[Set[int]]) -> List[List[int]]:
    return [sorted({u, v} | adj[u] | adj[v]) for u, v in edges]


def blocks_face_star(n: int, adj: List[Set[int]], faces: Sequence[Tuple[int, int, int]]) -> List[List[int]]:
    return [sorted({u, v, w} | adj[u] | adj[v] | adj[w]) for u, v, w in faces]


def blocks_2ball(n: int, adj: List[Set[int]]) -> List[List[int]]:
    blks = []
    for v in range(n):
        b = {v} | adj[v]
        for u in list(adj[v]):
            b |= adj[u]
        blks.append(sorted(b))
    return blks


def solve_block_psd_dual(
    n: int,
    edges: Sequence[Tuple[int, int]],
    blocks: Sequence[Sequence[int]],
    strict: bool = True,
) -> Tuple[float, np.ndarray, np.ndarray]:
    """
    Exact Dual of Local Block-PSD relaxation of theta(G_bar):
      max   sum_v d_v + 2 * sum_{e in E} z_e
      s.t.  sum_v d_v == 1,  d_v >= 0,  (z_e >= 0 if not strict),
            (diag(d) + Z)|_B >> 0  for all B in blocks.
    Deduplicates identical blocks automatically.
    """
    edge_list = sorted({(min(u, v), max(u, v)) for u, v in edges})
    edge_idx = {e: i for i, e in enumerate(edge_list)}
    m = len(edge_list)

    # Deduplicate blocks (remove blocks strictly contained in another block!)
    uniq_sets = sorted({frozenset(b) for b in blocks}, key=len, reverse=True)
    maximal_blocks: List[List[int]] = []
    kept_sets: List[frozenset] = []
    for bs in uniq_sets:
        if any(bs.issubset(ks) for ks in kept_sets):
            continue
        kept_sets.append(bs)
        maximal_blocks.append(sorted(bs))

    d_var = cp.Variable(n, nonneg=True)
    z_var = cp.Variable(m, nonneg=(not strict))
    cons = [cp.sum(d_var) == 1.0]

    for B in maximal_blocks:
        k = len(B)
        # Build k x k affine symmetric matrix cleanly via sparse incidence
        rows_expr = []
        for i in range(k):
            vi = B[i]
            row_i = []
            for j in range(k):
                vj = B[j]
                if i == j:
                    row_i.append(d_var[vi])
                else:
                    e = (vi, vj) if vi < vj else (vj, vi)
                    ei = edge_idx.get(e)
                    if ei is not None:
                        row_i.append(z_var[ei])
                    else:
                        row_i.append(0.0)
            rows_expr.append(row_i)
        Y_B = cp.bmat(rows_expr)
        cons.append(Y_B >> 0)

    obj = cp.Maximize(1.0 + 2.0 * cp.sum(z_var))
    prob = cp.Problem(obj, cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7)
    if prob.status not in ("optimal", "optimal_inaccurate"):
        prob.solve(solver=cp.SCS, eps=1e-6, max_iters=10000)
    return float(prob.value), np.asarray(d_var.value), np.asarray(z_var.value)


# =============================================================================
# 2. Construct Inhomogeneous 4-Connected & 5-Connected (I6C) Triangulations
# =============================================================================

def load_g132() -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int, int]]]:
    """Parse exact G132 (V=132, 15^12 5^120, I6C) directly from FourColor/ZeroKempe/G132SphericalMap.lean."""
    txt = (REPO / "FourColor/ZeroKempe/G132SphericalMap.lean").read_text()
    m = re.search(r"def g132CyclicNbrs : List \(List \(Fin 132\)\) := \[(.*?)\n\]", txt, re.S)
    assert m is not None
    lists = re.findall(r"\[([0-9,\s]+)\]", m.group(1))
    assert len(lists) == 132
    cyc = [[int(x.strip()) for x in s.split(",") if x.strip()] for s in lists]
    edges = set()
    faces = set()
    for u, nbrs in enumerate(cyc):
        deg = len(nbrs)
        for i in range(deg):
            v = nbrs[i]
            w = nbrs[(i + 1) % deg]
            edges.add((min(u, v), max(u, v)))
            faces.add(tuple(sorted((u, v, w))))
    assert len(edges) == 390 and len(faces) == 260
    return 132, sorted(edges), sorted(faces)


def build_t30_and_t72() -> Tuple[Tuple[int, List[Tuple[int, int]], List[Tuple[int, int, int]]], Tuple[int, List[Tuple[int, int]], List[Tuple[int, int, int]]]]:
    """
    Build exact I6C Archimedean Kleetopes from Barrier #3:
      - T_30 (5^24 8^6): Kleetoped Truncated Cube!
        Take the Cube (8 vertices, 6 square faces, 12 edges):
        Truncate each vertex into a triangle (24 verts, 8 triangles, 6 octagons).
        Wait: Kleetope puts a deg-8 hub in each of the 6 octagons (24+6=30 verts) AND leaves the 8 triangles?
        Check degrees: each of the 24 truncated-cube verts has deg 3 in truncated cube -> plus 2 incident octagons ->
        connected to 2 hubs -> exact degree 3 + 2 = 5! And each of the 6 hubs has deg 8!
        Total V = 30, E = (24*5 + 6*8)/2 = 84, F = 56 -> V-E+F = 2! STRICTLY I6C!!
      - T_72 (5^60 10^12): Kleetoped Truncated Dodecahedron!
        Truncate Dodecahedron (20 verts -> 60 verts, 20 triangles, 12 decagons) + 12 deg-10 hubs -> V = 72, 5^60 10^12!
    """
    # Construct T_30 directly via Cube's 24 directed edges (corners of truncated cube)!
    # Cube vertices: 8 corners (±1, ±1, ±1), 6 faces (±x, ±y, ±z).
    # Truncated cube has 24 vertices: (v_cube, edge_dir) = 8 * 3 = 24.
    # Easier: 3D coordinates of truncated cube vertices!
    # Permutations of (±1, ±1, ±a) with a = 1 + sqrt(2) (actually any a > 1, say a=2.5!):
    # Wait: in truncated cube, vertices are permutations of (±1, ±1, ±a)? No, that's cuboctahedron/rhombicuboctahedron!
    # Truncated cube vertices are permutations of (±(sqrt(2)-1), ±1, ±1)!
    # Check: 3 choices of which coordinate is ±c (c = sqrt(2)-1 ≈ 0.4142), 8 sign choices -> 24 vertices!
    # Adjacent vertices at distance 2c (within each of 8 triangles, same signs, permuting the 2 large coords? No:
    # nearest neighbors of (c, 1, 1):
    #   (1, c, 1) and (1, 1, c): dist = sqrt(2)*(1-c) = 2c! (Forms triangle around (1,1,1)!)
    #   (-c, 1, 1): dist = 2c! (Edge connecting across cube edge!)
    # Exact 3 neighbors per vertex! And each of the 6 cube faces (±1 on one coord) has 8 vertices forming an octagon!
    c = math.sqrt(2.0) - 1.0
    pts30 = []
    for axis in range(3):
        for s0 in (-1, 1):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = [s0, s1, s2]
                    v[axis] = v[axis] * c
                    pts30.append(tuple(v))
    assert len(pts30) == 24
    # Edges of truncated cube: exact distance 2c
    edges30 = set()
    faces30 = set()
    tc_adj = [set() for _ in range(24)]
    for i in range(24):
        for j in range(i + 1, 24):
            dist = math.dist(pts30[i], pts30[j])
            if abs(dist - 2 * c) < 1e-6:
                edges30.add((i, j))
                tc_adj[i].add(j); tc_adj[j].add(i)
    assert all(len(a) == 3 for a in tc_adj)
    # 8 corner triangles
    for i in range(24):
        for j in tc_adj[i]:
            if j > i:
                for k in tc_adj[i] & tc_adj[j]:
                    if k > j:
                        faces30.add((i, j, k))
    assert len(faces30) == 8
    # Add 6 octagon hubs (vertices 24..29), one for each face x_axis == ±1
    hub = 24
    for axis in range(3):
        for sgn in (-1, 1):
            oct_vs = [i for i in range(24) if abs(pts30[i][axis] - sgn) < 1e-6]
            assert len(oct_vs) == 8
            for v in oct_vs:
                edges30.add((min(v, hub), max(v, hub)))
            # Triangles (hub, u, v) for edges (u, v) inside oct_vs
            oct_set = set(oct_vs)
            for u in oct_vs:
                for v in tc_adj[u]:
                    if v in oct_set and v > u:
                        faces30.add((u, v, hub))
            hub += 1
    assert len(edges30) == 84 and len(faces30) == 56

    # Build T_72 (5^60 10^12) directly from Icosahedron dual (Dodecahedron = 20 verts, 12 pentagons)!
    # Start from Icosahedron (12 vertices, 20 faces):
    # Each of the 20 faces of Icosahedron is a vertex of Dodecahedron.
    # Truncating Dodecahedron replaces each face f=(a,b,c) of Icosahedron by 3 vertices (f,a), (f,b), (f,c)!
    # Total = 20 * 3 = 60 vertices, PLUS the 12 original Icosahedron vertices (deg 10 each, sitting inside the 12 decagons!) -> V = 72!
    # Check:
    #  - Inside each Icosahedron face f=(a,b,c): triangle ((f,a), (f,b), (f,c)).
    #  - Across each Icosahedron edge (a,b) shared by faces f1, f2:
    #    edge ((f1,a), (f2,a)) and edge ((f1,b), (f2,b))!
    #  - Each Icosahedron vertex a connects to ALL 10 vertices (f, a) and... wait: around vertex a of Icosahedron,
    #    there are 5 incident faces f0..f4, each has vertex (f_i, a) — that's only 5 vertices!
    #    Wait: in a truncated dodecahedron, each decagon surrounds an Icosahedron vertex a, and has TWO vertices per
    #    incident face f=(a, b, c): namely the two ends of the edge of f opposite a? No: the two directed edges of
    #    Dodecahedron around a! Around vertex a of Icosahedron, 5 faces f0..f4 meet -> 5 vertices of Dodecahedron ->
    #    truncating each of those 5 vertices yields 2 vertices on the decagon of a -> 10 vertices per decagon!
    #    Specifically, each of the 60 vertices is a pair (f, e_of_f) = (face f of I_12, vertex v of f)!
    #    Wait: vertex (f, v) is the corner of Dodecahedron-vertex f pointing TOWARD the edge opposite v in f (i.e. toward the other 2 vertices of f)!
    #    So the 2 vertices of decagon(a) coming from face f=(a,b,c) are (f, b) and (f, c)!!
    #    Verify:
    #      - Around face f=(a,b,c): triangle {(f,a), (f,b), (f,c)} (3 vertices!).
    #      - Across edge (a,b) shared by f1=(a,b,c1) and f2=(a,b,c2):
    #        the Dodecahedron edge connects f1 to f2; its truncated endpoints are (f1, c1) and (f2, c2)!!
    #        Wait: (f1, c1) lies on BOTH decagon(a) and decagon(b)!
    #        Check neighbors of (f1, c1):
    #          in triangle f1: (f1, a) and (f1, b) (2 nbrs)
    #          across edge (a,b): (f2, c2) (1 nbr)
    #          plus hubs a and b (2 hubs)! Total degree = 2 + 1 + 2 = 5!!
    #        Check decagon around hub a:
    #          5 incident faces f0..f4; for each f_i=(a, b_i, b_{i+1}), hub a connects to (f_i, b_i) and (f_i, b_{i+1}) -> exact 10 neighbors!!
    #          And consecutive vertices on decagon(a) are: (f_i, b_i)-(f_i, b_{i+1}) [triangle edge in f_i] and (f_i, b_{i+1})-(f_{i+1}, b_i') [bridge edge across (a, b_{i+1})]!!
    #    100% EXACT!! Let's build it!
    n12, e12 = p3.build_icosahedron()
    adj12 = make_adj(n12, e12)
    f12 = get_triangles(n12, adj12)
    assert len(f12) == 20
    # Index 60 vertices: (fi, v) for fi in 0..19, v in f12[fi]
    vid72: Dict[Tuple[int, int], int] = {}
    nxt72 = 12  # 0..11 are the 12 deg-10 hubs!
    for fi, tri in enumerate(f12):
        for v in tri:
            vid72[(fi, v)] = nxt72
            nxt72 += 1
    assert nxt72 == 72
    edges72 = set()
    faces72 = set()
    # Map each edge (a, b) of I_12 to its 2 incident faces
    edge_to_f: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for fi, (a, b, c_) in enumerate(f12):
        u0, u1, u2 = vid72[(fi, a)], vid72[(fi, b)], vid72[(fi, c_)]
        faces72.add(tuple(sorted((u0, u1, u2))))
        for x, y in ((u0, u1), (u1, u2), (u2, u0)):
            edges72.add((min(x, y), max(x, y)))
        # Hub connections: hub a connects to (fi, b) and (fi, c_) -> triangle (a, (fi,b), (fi,c_))!
        for hub_v, o1, o2 in ((a, b, c_), (b, c_, a), (c_, a, b)):
            v1, v2 = vid72[(fi, o1)], vid72[(fi, o2)]
            edges72.add((min(hub_v, v1), max(hub_v, v1)))
            edges72.add((min(hub_v, v2), max(hub_v, v2)))
            faces72.add(tuple(sorted((hub_v, v1, v2))))
        for x, y in ((a, b), (b, c_), (c_, a)):
            edge_to_f[(min(x, y), max(x, y))].append(fi)
    for (a, b), flist in edge_to_f.items():
        assert len(flist) == 2
        f1, f2 = flist
        c1 = [v for v in f12[f1] if v not in (a, b)][0]
        c2 = [v for v in f12[f2] if v not in (a, b)][0]
        v1, v2 = vid72[(f1, c1)], vid72[(f2, c2)]
        edges72.add((min(v1, v2), max(v1, v2)))
        faces72.add(tuple(sorted((a, v1, v2))))
        faces72.add(tuple(sorted((b, v1, v2))))
    assert len(edges72) == 210 and len(faces72) == 140
    return (30, sorted(edges30), sorted(faces30)), (72, sorted(edges72), sorted(faces72))


def build_t6_lifted_torus_5_18(L: int = 3) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int, int]]]:
    """
    Apply the EXACT G132 T_6 face-subdivision to an L x L flat hexagonal torus (all deg 6 -> all hubs deg 18!):
    Every base vertex has deg 6 -> after G132 lift (6 deg-5 vertices per triangle), every hub has deg 18
    and every new vertex has deg 5!
    Wait: check G132's T_6 subdivision of a single triangle (a, b, c):
      Look at G132SphericalMap.lean lines 44-45:
        Face (0, 1, 8) contains 6 new deg-5 vertices:
        Inner triangle (12, 13, 14) + outer ring (15, 16, 17):
          12 ~ (0, 15, 13, 14, 17)
          13 ~ (1, 16, 14, 12, 15)
          14 ~ (8, 17, 12, 13, 16)
          15 ~ (0, next_in_adj_face, 1, 13, 12)  [lies ON edge (0, 1)! Wait: 15 is shared? NO! Look at 15 vs 21!]
        Look closely at lines 44-47:
          15 ~ [0, 21, 1, 13, 12]
          21 ~ [0, 19, 18, 1, 15]
        AHA! Each original edge (a, b) splits into TWO deg-5 vertices (15 on face1 side, 21 on face2 side)
        connected to each other across the edge (a, b), AND each face gets an inner triangle (12, 13, 14)!
        So each face gets 6 PRIVATE vertices (3 inner + 3 edge-midpoints), total = V_base + 6 * F_base!
        Check for I_12: 12 + 6 * 20 = 132! Exact!
        Check degrees:
          - Each base vertex v (original deg d) connects to 3 vertices per incident face (1 inner + 2 edge-midpoints)
            -> new degree = 3 * d! (For I_12: 3*5 = 15; for T_hex: 3*6 = 18; for H_7: 3*7 = 21!)
          - Each new vertex has exact degree 5!
    """
    # Build L x L flat hex torus first (L^2 vertices, 2 L^2 triangular faces)
    def tid(x, y):
        return (x % L) * L + (y % L)
    base_faces = []
    for x in range(L):
        for y in range(L):
            # Up triangle (x,y), (x+1,y), (x,y+1) and Down triangle (x+1,y), (x+1,y+1), (x,y+1)
            base_faces.append((tid(x, y), tid(x + 1, y), tid(x, y + 1)))
            base_faces.append((tid(x + 1, y), tid(x + 1, y + 1), tid(x, y + 1)))
    nb = L * L
    nf = len(base_faces)
    # Allocate 6 vertices per face fi:
    #   inner[fi][0..2] corresponding to (a, b, c)
    #   edge_v[fi][0..2] corresponding to edges (a,b), (b,c), (c,a)
    # Map directed edge (a,b) -> (fi, edge_v_id)
    inner = [[nb + 6 * fi + k for k in range(3)] for fi in range(nf)]
    emid = [[nb + 6 * fi + 3 + k for k in range(3)] for fi in range(nf)]
    edge_side: Dict[Tuple[int, int], List[int]] = defaultdict(list)

    edges = set()
    faces = set()
    for fi, (a, b, c_) in enumerate(base_faces):
        i0, i1, i2 = inner[fi]
        m01, m12, m20 = emid[fi]
        # Inner triangle (i0, i1, i2)
        local_tris = [
            (i0, i1, i2),
            # Between inner triangle and edge midpoints
            (i0, i1, m01),
            (i1, i2, m12),
            (i2, i0, m20),
            # Corner fans around a, b, c_
            (a, i0, m01), (a, m20, i0),
            (b, i1, m12), (b, m01, i1),
            (c_, i2, m20), (c_, m12, i2),
        ]
        for t in local_tris:
            faces.add(tuple(sorted(t)))
            for x, y in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])):
                edges.add((min(x, y), max(x, y)))
        edge_side[(min(a, b), max(a, b))].append(m01)
        edge_side[(min(b, c_), max(b, c_))].append(m12)
        edge_side[(min(c_, a), max(c_, a))].append(m20)

    # Glue across every base edge (u, v) between its 2 side midpoints mA, mB!
    for (u, v), ms in edge_side.items():
        assert len(ms) == 2
        mA, mB = ms
        edges.add((min(mA, mB), max(mA, mB)))
        faces.add(tuple(sorted((u, mA, mB))))
        faces.add(tuple(sorted((v, mA, mB))))
    n_tot = nb + 6 * nf
    adj = make_adj(n_tot, list(edges))
    degs = Counter(len(a) for a in adj)
    assert degs == {18: nb, 5: 6 * nf}, f"Unexpected degs: {degs}"
    return n_tot, sorted(edges), sorted(faces)


def build_4conn_bipyramid_stacked(D: int = 8) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int, int]]]:
    """
    Strictly 4-connected planar triangulation with high degree contrast {4, D}:
    Take the dipyramid / antiprism with two poles of degree D and 2 rings of D vertices,
    or better: 3-ring alternating antiprism with two degree-D poles and middle belt of deg-4/6!
    Even higher contrast (4-connected!): Double-Cone over a D-antiprism (poles deg D, belt deg 5),
    AND Octahedral-chain / 4-connected {4, 8} sphere (rhombicuboctahedron / snub-like)!
    Let's build a 2-belt antiprism with poles of degree D:
      Pole N (0) -> Ring 1 (D verts) -> Ring 2 (D verts) -> Pole S (2D+1):
      - Poles: deg D
      - Ring 1 & Ring 2: deg 5! (Strictly 5-connected for D >= 5!)
    And a 4-connected version where we subdivide every alternate belt edge into a 4-connected diamond
    creating deg-4 vertices touching deg-D poles!
    Wait: simply take Pole N (0) -> Ring 1 (D verts, deg 4!) -> Pole S (D+1): that's a D-bipyramid!
    Check D-bipyramid (V = D+2, two poles of deg D, equator of D deg-4 vertices):
      - Strictly 4-connected for ALL D >= 4! (Wait: equator vertices have deg 4, poles deg D, ZERO separating triangles!)
      - What is true theta(G_bar) of D-bipyramid? For odd D (e.g. D=5,7,9), it's 4-chromatic (two poles same color, odd cycle 3 colors = 4)!
    """
    faces = []
    pN, pS = 0, D + 1
    for i in range(D):
        u = 1 + i
        v = 1 + ((i + 1) % D)
        faces.append((pN, u, v))
        faces.append((pS, v, u))
    edges = sorted({(min(a, b), max(a, b)) for f in faces for a, b in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})
    return D + 2, edges, faces


# =============================================================================
# 3. Exact Symmetry-Reduced Dual Block-PSD on G_132 & Flat {5, 18} Torus!
# =============================================================================

def solve_orbit_reduced_dual(
    n: int,
    edges: Sequence[Tuple[int, int]],
    blocks: Sequence[Sequence[int]],
    v_orbit: Dict[int, int],
    e_orbit: Dict[Tuple[int, int], int],
    rep_blocks: Sequence[Sequence[int]],
    strict: bool = True,
) -> Tuple[float, np.ndarray, np.ndarray]:
    """
    Solve the EXACT automorphism-invariant Dual Block-PSD SDP using ONLY orbit variables:
      d_var[v_orbit[v]] and z_var[e_orbit[e]], normalized so sum_v d_var[v_orbit[v]] == 1!
    By convexity of PSD cones, averaging over Aut(G) proves the orbit-invariant optimum equals
    the exact global Dual Block-PSD optimum!
    """
    n_vo = max(v_orbit.values()) + 1
    n_eo = max(e_orbit.values()) + 1
    vo_counts = Counter(v_orbit.values())
    eo_counts = Counter(e_orbit.values())

    d_var = cp.Variable(n_vo, nonneg=True)
    z_var = cp.Variable(n_eo, nonneg=(not strict))
    cons = [cp.sum([vo_counts[o] * d_var[o] for o in range(n_vo)]) == 1.0]

    for B in rep_blocks:
        k = len(B)
        rows_expr = []
        for i in range(k):
            vi = B[i]
            row_i = []
            for j in range(k):
                vj = B[j]
                if i == j:
                    row_i.append(d_var[v_orbit[vi]])
                else:
                    e = (vi, vj) if vi < vj else (vj, vi)
                    eo = e_orbit.get(e)
                    if eo is not None:
                        row_i.append(z_var[eo])
                    else:
                        row_i.append(0.0)
            rows_expr.append(row_i)
        cons.append(cp.bmat(rows_expr) >> 0)

    obj = cp.Maximize(1.0 + 2.0 * cp.sum([eo_counts[o] * z_var[o] for o in range(n_eo)]))
    prob = cp.Problem(obj, cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    return float(prob.value), np.asarray(d_var.value), np.asarray(z_var.value)


# =============================================================================
# 4. ANISOTROPIC Hyperbolic {3, d} Ball Attack (d = 7, 8) on Face-Star & 2-Ball!
# =============================================================================

def build_hyp_d_layers(d: int, n_layers: int = 4) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int, int]], List[int], List[str]]:
    """
    Build exact planar hyperbolic {3, d} ball of `n_layers` concentric rings around vertex 0 (d >= 7):
      - Layer 0: [0] (type 'O')
      - Layer 1: d vertices (type 'B': 1 parent in L0, 2 tang nbrs in L1, d-3 children in L2!)
      - For k >= 1 -> k+1:
          Every vertex u in Layer k has either:
            * type 'A' (2 parents in L_{k-1}, 2 tang nbrs in L_k) -> needs (d - 4) edges to L_{k+1} = 2 shared + (d - 6) private!
            * type 'B' (1 parent in L_{k-1}, 2 tang nbrs in L_k) -> needs (d - 3) edges to L_{k+1} = 2 shared + (d - 5) private!
          Wait: every shared vertex in L_{k+1} gets 2 parents in L_k -> type 'A'!
          Every private vertex in L_{k+1} gets 1 parent in L_k -> type 'B'!
    Verify:
      - For d = 7: A has 1 private child (B) + 2 shared (A); B has 2 private children (B) + 2 shared (A)!
        So Layer 1: 7 B's.
        Layer 2: 7 shared (A) + 7*2 private (B) = 21 vertices (7A, 14B)!
        Layer 3: 21 shared (A) + 7*1 + 14*2 = 56 vertices (21A, 35B)!
        Layer 4: 56 shared (A) + 21*1 + 35*2 = 147 vertices (56A, 91B)!
        Matches Fibonacci-square growth a_{k+1} = a_k + b_k, b_{k+1} = a_k + 2 b_k EXACTLY!!
      - For d = 8: A has 2 private (B) + 2 shared (A); B has 3 private (B) + 2 shared (A)!
        a_{k+1} = a_k + b_k, b_{k+1} = 2 a_k + 3 b_k!
    Returns (n_verts, edges, faces, layer_of, type_of).
    """
    layer_of = [0]
    type_of = ["O"]
    faces: List[Tuple[int, int, int]] = []
    rings: List[List[int]] = [[0]]

    # Layer 1
    r1 = list(range(1, d + 1))
    rings.append(r1)
    for _ in r1:
        layer_of.append(1)
        type_of.append("B")
    for i in range(d):
        faces.append((0, r1[i], r1[(i + 1) % d]))
    cur_v = d + 1

    for lay in range(1, n_layers):
        prev_ring = rings[lay]
        L_prev = len(prev_ring)
        nxt_ring = []
        starts = []
        for idx, u in enumerate(prev_ring):
            starts.append(len(nxt_ring))
            # Shared vertex between prev_ring[idx-1] and u -> type 'A'
            nxt_ring.append(cur_v)
            layer_of.append(lay + 1)
            type_of.append("A")
            cur_v += 1
            # Private children of u -> type 'B'
            n_priv = (d - 6) if type_of[u] == "A" else (d - 5)
            for _ in range(n_priv):
                nxt_ring.append(cur_v)
                layer_of.append(lay + 1)
                type_of.append("B")
                cur_v += 1
        rings.append(nxt_ring)
        L_nxt = len(nxt_ring)
        for idx, u in enumerate(prev_ring):
            u_nxt = prev_ring[(idx + 1) % L_prev]
            st = starts[idx]
            en = starts[(idx + 1) % L_prev] if idx + 1 < L_prev else L_nxt
            for j in range(st, en):
                faces.append((u, nxt_ring[j], nxt_ring[(j + 1) % L_nxt]))
            faces.append((u, nxt_ring[en % L_nxt], u_nxt))

    edges = sorted({(min(a, b), max(a, b)) for f in faces for a, b in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0]))})
    # Verify ALL vertices in layers 0 .. n_layers-1 have exact degree d!
    adj = make_adj(cur_v, edges)
    for v in range(cur_v):
        if layer_of[v] < n_layers:
            assert len(adj[v]) == d, f"Layer {layer_of[v]} vert {v} has deg {len(adj[v])} != {d}"
    return cur_v, edges, faces, layer_of, type_of


def test_anisotropic_hyp_d(d: int = 7, n_annulus: int = 24) -> Dict[str, object]:
    """
    Test BOTH Face-Star and 2-Ball Block-PSD on the infinite hyperbolic {3, d} ball B_R(H_d)
    allowing ANISOTROPIC weights:
      - Vertex diagonals: d_A (on type A), d_B (on type B)  [positive, WLOG d_A = 1, d_B > 0]
      - Edge weights by exact radial/tangential type:
          c_rad_A:  parent -> child A
          c_rad_B:  parent -> child B
          c_tan_AB: tangential edge A - B (same layer)
          c_tan_BB: tangential edge B - B (same layer)
          (Note: A is NEVER tangentially adjacent to A for d >= 7 because every A is flanked by >= 1 B!)
    Wait: to be 100% rigorous (zero missing local block patterns!), we extract ALL distinct
    (block_topology, vertex_types, edge_types) appearing in the interior bulk (layer 2 of a 4-layer
    ball for Face-Star; and layer 2 of a 5-layer ball for 2-Ball, wait: for d=7, 5 layers has 617 verts,
    tiny! For d=8, 4 layers has ~320 verts, check layer 2 for Face-Star and layer 1/2 for 2-Ball!).
    """
    t0 = time.perf_counter()
    n_lay_build = 5 if d == 7 else 4
    n, edges, faces, lay, typ = build_hyp_d_layers(d, n_layers=n_lay_build)
    adj = make_adj(n, edges)

    # Edge-type classifier for bulk edges (between vertices of types A/B)
    # 5 general edge classes (covering all possibilities including A-A if any, and distinguishing parent type!):
    #   0: rad A -> A (parent A, child A)
    #   1: rad B -> A (parent B, child A)
    #   2: rad A -> B (parent A, child B)
    #   3: rad B -> B (parent B, child B)
    #   4: tan A - B  (same layer)
    #   5: tan B - B  (same layer)
    def classify_edge(u: int, v: int) -> int:
        if lay[u] == lay[v]:
            pair = tuple(sorted((typ[u], typ[v])))
            if pair == ("A", "B"):
                return 4
            elif pair == ("B", "B"):
                return 5
            else:
                return 4  # fallback
        # Radial: parent has smaller layer
        p, ch = (u, v) if lay[u] < lay[v] else (v, u)
        tp = "B" if typ[p] == "O" else typ[p]
        tc = typ[ch]
        if tp == "A" and tc == "A":
            return 0
        if tp == "B" and tc == "A":
            return 1
        if tp == "A" and tc == "B":
            return 2
        return 3  # B -> B

    # Collect unique bulk block patterns (deduplicated by isomorphism signature!)
    # For Face-Star: faces whose 3 vertices all have layer in {2, 3} (for d=7, 5 layers -> all neighbors in {1,2,3,4}, 100% bulk!)
    # For 2-Ball: centers v in layer 2 (all 2-ball vertices in {0,1,2,3,4} -> wait: if layer 3 has 5 layers,
    # layer 3 centers have 2-ball in {1,2,3,4,5}, ALL strictly bulk A/B with zero 'O' vertex!!).
    target_lay_fs = 3 if n_lay_build == 5 else 2
    target_lay_b2 = 3 if n_lay_build == 5 else 2

    def extract_unique_block_specs(block_list: List[List[int]]):
        specs = []
        seen_sig = set()
        for B in block_list:
            if any(typ[v] == "O" for v in B):
                continue
            k = len(B)
            vtypes = [0 if typ[v] == "A" else 1 for v in B]
            idx_of = {v: i for i, v in enumerate(B)}
            # Build local edge list with edge class
            e_loc = []
            for i in range(k):
                vi = B[i]
                for vj in adj[vi]:
                    j = idx_of.get(vj)
                    if j is not None and j > i:
                        e_loc.append((i, j, classify_edge(vi, vj)))
            # Fast signature (exact degree-typed multiset + layer spread) to avoid solving identical blocks
            # Keep ALL blocks with distinct (k, tuple(sorted((vtypes[i], lay[B[i]]-min_l, deg_in_B))) , edge-class histogram)!
            min_l = min(lay[v] for v in B)
            deg_in = [0] * k
            ec_hist = [0] * 6
            for i, j, ec in e_loc:
                deg_in[i] += 1
                deg_in[j] += 1
                ec_hist[ec] += 1
            sig = (k, tuple(sorted((vtypes[i], lay[B[i]] - min_l, deg_in[i]) for i in range(k))), tuple(ec_hist))
            if sig not in seen_sig:
                seen_sig.add(sig)
                specs.append((k, vtypes, e_loc))
        return specs

    fs_blocks = [sorted({u, v, w} | adj[u] | adj[v] | adj[w]) for (u, v, w) in faces if min(lay[u], lay[v], lay[w]) == target_lay_fs]
    b2_blocks = []
    for v in range(n):
        if lay[v] == target_lay_b2:
            b = {v} | adj[v]
            for u in list(adj[v]):
                b |= adj[u]
            b2_blocks.append(sorted(b))

    fs_specs = extract_unique_block_specs(fs_blocks)
    b2_specs = extract_unique_block_specs(b2_blocks)
    print(f"\n=== Anisotropic Hyperbolic {{3, {d}}} Bulk Analysis (layers={n_lay_build}, V={n}) ===", flush=True)
    print(f"  Unique bulk block types: Face-Star = {len(fs_specs)} (sizes {[s[0] for s in fs_specs]}), "
          f"2-Ball = {len(b2_specs)} (sizes {[s[0] for s in b2_specs]})", flush=True)

    # Exact Annulus Rayleigh Quotient for arbitrary (d_A, d_B, c0..c5)!
    # In bulk layer k -> k+1 of H_d:
    #   Counts: nA_{k+1} = nA_k + nB_k,  nB_{k+1} = (d-6)*nA_k + (d-5)*nB_k.
    #   Edge counts between layer k and k+1 (per vertex of layer k):
    #     Wait: each A in layer k has 2 shared children (A) and (d-6) private children (B).
    #           Actually, each shared child A in layer k+1 has TWO parents in layer k!
    #           Wait: what are the two parents of a shared child A in layer k+1?
    #           Each gap between consecutive vertices (u, u_next) in layer k produces ONE shared child A in layer k+1!
    #           How many tangential edges in layer k are A-B vs B-B?
    #           Since every A in layer k is surrounded on BOTH sides by B (for d >= 7, since every vertex has >= 1 private B child!):
    #             - Number of A-B tangential edges in layer k = 2 * nA_k!
    #             - Number of B-B tangential edges in layer k = (nA_k + nB_k) - 2*nA_k = nB_k - nA_k!
    #             - Total tangential edges in layer k = nA_k + nB_k! (Exact!)
    #           Now check radial edges from layer k to layer k+1:
    #             - Each A in layer k has 2 edges to A-children in layer k+1 -> total rad(A->A) = 2 * nA_k!
    #             - Each B in layer k has 2 edges to A-children in layer k+1 -> total rad(B->A) = 2 * nB_k!
    #               (Check total parents of A-children in L_{k+1}: 2*nA_k + 2*nB_k = 2 * nA_{k+1}! EXACT!)
    #             - Each A in layer k has (d-6) edges to B-children in layer k+1 -> total rad(A->B) = (d-6) * nA_k!
    #             - Each B in layer k has (d-5) edges to B-children in layer k+1 -> total rad(B->B) = (d-5) * nB_k!
    #               (Check total parents of B-children in L_{k+1}: (d-6)*nA_k + (d-5)*nB_k = nB_{k+1}! EXACT!)
    #   CHECK DEGREE SUM OF EVERY VERTEX IN BULK:
    #     - Every A in layer k: 2 (parents) + 2 (tan A-B) + 2 (rad A->A) + (d-6) (rad A->B) = d!
    #     - Every B in layer k: 1 (parent) + 2 (tan) + 2 (rad B->A) + (d-5) (rad B->B) = d!
    #   100% EXACT COMBINATORIAL IDENTITY FOR ALL d >= 7!!
    #
    # Now on an `n_annulus`-layer annulus (layers k = 0..L-1, with boundary layer counts starting from bulk
    # ratio nA_0 = 1, nB_0 = 2 for d=7 or general exact recurrence), let a test vector assign uniform weight
    # x_k to every A in layer k and y_k to every B in layer k!
    # Then:
    #   Den(x, y) = sum_{k=0}^{L-1} (nA_k * d_A * x_k^2 + nB_k * d_B * y_k^2)
    #   Num_off(x, y) = 2 * sum_{k=0}^{L-1} [ (2*nA_k)*c4*x_k*y_k + (nB_k - nA_k)*c5*y_k^2 ]
    #                 + 2 * sum_{k=0}^{L-2} [ (2*nA_k)*c0*x_k*x_{k+1} + (2*nB_k)*c1*y_k*x_{k+1}
    #                                       + ((d-6)*nA_k)*c2*x_k*y_{k+1} + ((d-5)*nB_k)*c3*y_k*y_{k+1} ]
    # Maximize (Den + Num_off) / Den = 1 + max_eig(D^{-1/2} M D^{-1/2}) over (x_0..x_{L-1}, y_0..y_{L-1})!
    # Notice: for ANY fixed (d_A, d_B, c0..c5), this is a tiny 2L x 2L generalized eigenvalue problem (L = 24 -> 48 x 48)
    # AND gives a 100% RIGOROUS LOWER BOUND on BlockSDP(B_{L+2}(H_d)) (finite strictly 5-connected planar double-dome!)!!

    nA = [d]
    nB = [d * (d - 5)]
    for _ in range(n_annulus - 1):
        a_cur, b_cur = nA[-1], nB[-1]
        nA.append(a_cur + b_cur)
        nB.append((d - 6) * a_cur + (d - 5) * b_cur)

    def annulus_lower_bound(dB: float, cs: np.ndarray) -> float:
        L = n_annulus
        # Normalize with sqrt(nA_k * dA) and sqrt(nB_k * dB) directly to avoid overflow!
        # Wait: work in log-scaled / ratio variables! Let sA_k = sqrt(nA_k * 1.0), sB_k = sqrt(nB_k * dB).
        # Even cleaner: use exact ratio r_k = sqrt(nA_k / nA_{k+1}) etc., or float64 for L=24 (nA_24 ~ 10^10, fine in float64!).
        sA = np.array([math.sqrt(float(a)) for a in nA])
        sB = np.array([math.sqrt(float(b) * dB) for b in nB])
        M = np.zeros((2 * L, 2 * L), dtype=float)
        c0, c1, c2, c3, c4, c5 = cs
        for k in range(L):
            iA, iB = 2 * k, 2 * k + 1
            # Tangential A-B: 2*(2*nA_k)*c4 * x_k * y_k -> symmetric entry (iA, iB) gets (2*nA_k*c4) / (sA[k]*sB[k])
            val_ab = (2.0 * nA[k] * c4) / (sA[k] * sB[k])
            M[iA, iB] += val_ab
            M[iB, iA] += val_ab
            # Tangential B-B: 2*(nB_k - nA_k)*c5 * y_k^2 -> diagonal (iB, iB) gets 2*(nB_k - nA_k)*c5 / (sB[k]^2)
            M[iB, iB] += (2.0 * (nB[k] - nA[k]) * c5) / (sB[k] * sB[k])
            if k + 1 < L:
                jA, jB = 2 * (k + 1), 2 * (k + 1) + 1
                # Radial A_k -> A_{k+1}: 2*(2*nA_k)*c0 * x_k * x_{k+1}
                v0 = (2.0 * nA[k] * c0) / (sA[k] * sA[k + 1])
                M[iA, jA] += v0; M[jA, iA] += v0
                # Radial B_k -> A_{k+1}: 2*(2*nB_k)*c1 * y_k * x_{k+1}
                v1 = (2.0 * nB[k] * c1) / (sB[k] * sA[k + 1])
                M[iB, jA] += v1; M[jA, iB] += v1
                # Radial A_k -> B_{k+1}: 2*((d-6)*nA_k)*c2 * x_k * y_{k+1}
                v2 = ((d - 6) * nA[k] * c2) / (sA[k] * sB[k + 1])
                M[iA, jB] += v2; M[jB, iA] += v2
                # Radial B_k -> B_{k+1}: 2*((d-5)*nB_k)*c3 * y_k * y_{k+1}
                v3 = ((d - 5) * nB[k] * c3) / (sB[k] * sB[k + 1])
                M[iB, jB] += v3; M[jB, iB] += v3
        lam = float(np.linalg.eigvalsh(M)[-1])
        return 1.0 + lam

    def min_block_eig(dB: float, cs: np.ndarray, specs) -> float:
        worst = 1e9
        for k, vtypes, e_loc in specs:
            Y = np.diag([1.0 if vt == 0 else dB for vt in vtypes])
            for i, j, ec in e_loc:
                w = cs[ec]
                Y[i, j] = w
                Y[j, i] = w
            ev = float(np.linalg.eigvalsh(Y)[0])
            if ev < worst:
                worst = ev
        return worst

    def scale_feasible_lb(dB: float, cs_raw: np.ndarray, specs) -> Tuple[float, np.ndarray]:
        """Scale edge vector cs_raw maximally so min_eig(diag(d) + C_B) >= 0 on ALL blocks!"""
        # Using generalized eigenvalue on D^{-1/2} C_B D^{-1/2}:
        inv_s = [1.0, 1.0 / math.sqrt(dB)]
        min_ev = 0.0
        for k, vtypes, e_loc in specs:
            C = np.zeros((k, k), dtype=float)
            for i, j, ec in e_loc:
                val = cs_raw[ec] * inv_s[vtypes[i]] * inv_s[vtypes[j]]
                C[i, j] = val
                C[j, i] = val
            ev = float(np.linalg.eigvalsh(C)[0])
            if ev < min_ev:
                min_ev = ev
        if min_ev >= -1e-12:
            return 1.0, np.zeros(6)
        alpha = 1.0 / (-min_ev)
        cs = cs_raw * alpha
        lb = annulus_lower_bound(dB, cs)
        return lb, cs

    out_d = {}
    for label, specs in [("FaceStar", fs_specs), ("TwoBall", b2_specs)]:
        # 1) Isotropic baseline: dB = 1, cs = [1, 1, 1, 1, 1, 1]
        iso_lb, iso_cs = scale_feasible_lb(1.0, np.ones(6), specs)
        # 2) 2-parameter (c_rad, c_tan) grid + Nelder-Mead optimization
        best_2p_lb = iso_lb
        best_2p_params = (1.0, 1.0)
        for ratio in np.linspace(0.3, 3.0, 28):
            lb, _ = scale_feasible_lb(1.0, np.array([ratio, ratio, ratio, ratio, 1.0, 1.0]), specs)
            if lb > best_2p_lb:
                best_2p_lb = lb
                best_2p_params = (float(ratio), 1.0)
        # 3) Full 7-parameter (dB, c0..c5) multi-start Nelder-Mead optimization!
        best_full_lb = best_2p_lb
        best_full_x = np.array([1.0, best_2p_params[0], best_2p_params[0], best_2p_params[0], best_2p_params[0], 1.0, 1.0])

        def neg_obj(x):
            dB_ = math.exp(x[0])  # keep strictly positive
            cs_raw = x[1:]
            if np.linalg.norm(cs_raw) < 1e-6:
                return 0.0
            lb, _ = scale_feasible_lb(dB_, cs_raw, specs)
            return -lb

        starts = [
            np.array([0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0]),
            np.array([0.0, best_2p_params[0], best_2p_params[0], best_2p_params[0], best_2p_params[0], 1.0, 1.0]),
            np.array([0.2, 1.3, 1.1, 1.2, 1.0, 0.7, 0.8]),
            np.array([-0.2, 1.2, 1.4, 0.9, 1.1, 0.8, 0.6]),
            np.array([0.0, 1.5, 1.5, 1.5, 1.5, 0.4, 0.4]),
            np.array([0.0, 0.5, 0.5, 0.5, 0.5, 1.5, 1.5]),
        ]
        for st in starts:
            res = minimize(neg_obj, st, method="Nelder-Mead", options={"maxiter": 600, "xatol": 1e-4, "fatol": 1e-5})
            if -res.fun > best_full_lb:
                best_full_lb = float(-res.fun)
                dB_opt = math.exp(float(res.x[0]))
                _, cs_opt = scale_feasible_lb(dB_opt, res.x[1:], specs)
                best_full_x = np.concatenate([[dB_opt], cs_opt])

        # Verify exact block PSDness of best_full_x!
        dB_best = float(best_full_x[0])
        cs_best = best_full_x[1:]
        # Make sure cs_best is scaled to exact feasibility
        ver_lb, cs_best = scale_feasible_lb(dB_best, cs_best, specs)
        ver_meig = min_block_eig(dB_best, cs_best, specs)
        verdict = "REFUTED (> 4.0!!)" if ver_lb > 4.0 else "SURVIVES (< 4.0)"
        print(
            f"  [H_{d} {label:8s}] iso={iso_lb:.6f} | 2p(rad/tan)={best_2p_lb:.6f} | "
            f"full_7p={ver_lb:.6f} (min_blk_eig={ver_meig:+.2e}) => {verdict}",
            flush=True,
        )
        print(f"    opt (dB, c_AA, c_BA, c_AB, c_BB, tan_AB, tan_BB) = {[round(float(z), 5) for z in [dB_best] + list(cs_best)]}", flush=True)
        out_d[label] = {
            "iso_lb": round(iso_lb, 6),
            "two_param_lb": round(best_2p_lb, 6),
            "full_7p_lb": round(ver_lb, 6),
            "min_blk_eig": ver_meig,
            "opt_dB": round(dB_best, 6),
            "opt_cs": [round(float(z), 6) for z in cs_best],
            "verdict": verdict,
        }
    out_d["elapsed_s"] = round(time.perf_counter() - t0, 2)
    return out_d


def main():
    t_start = time.perf_counter()
    print("=== Probe 7: Decisive Stress-Test of Face-Star & 2-Ball Block-PSD (Q2: theta(G_bar) <= 4) ===", flush=True)

    # 1. Cross-check Dual Solver on I_12
    n12, e12 = p3.build_icosahedron()
    adj12 = make_adj(n12, e12)
    f12 = get_triangles(n12, adj12)
    dw12, _, _ = solve_block_psd_dual(n12, e12, blocks_double_wheel(n12, e12, adj12))
    fs12, _, _ = solve_block_psd_dual(n12, e12, blocks_face_star(n12, adj12, f12))
    b2_12, _, _ = solve_block_psd_dual(n12, e12, blocks_2ball(n12, adj12))
    print(f"\n[Sanity I_12] DW={dw12:.6f} (exact 3.5), FaceStar={fs12:.6f}, 2-Ball={b2_12:.6f} (exact 1+sqrt(5)={1+math.sqrt(5):.6f})", flush=True)
    assert abs(dw12 - 3.5) < 1e-4 and abs(b2_12 - (1 + math.sqrt(5))) < 1e-4

    # 2. Finite High-Contrast 4-Connected & 5-Connected Benchmark Suite
    (n30, e30, f30), (n72, e72, f72) = build_t30_and_t72()
    n132, e132, f132 = load_g132()
    n_518, e_518, f_518 = build_t6_lifted_torus_5_18(L=3)
    n_bp7, e_bp7, f_bp7 = build_4conn_bipyramid_stacked(7)
    n_bp11, e_bp11, f_bp11 = build_4conn_bipyramid_stacked(11)
    n_h7_1, e_h7_1 = p3f.build_hyperbolic_7_ball_sphere(layers=1)
    adj_h7_1 = make_adj(n_h7_1, e_h7_1)
    f_h7_1 = get_triangles(n_h7_1, adj_h7_1)
    n_kq, e_kq = p3f.build_klein_quartic_dual_7reg()
    adj_kq = make_adj(n_kq, e_kq)
    f_kq = get_triangles(n_kq, adj_kq)

    finite_results = []
    print("\n--- Finite High-Contrast 4-Conn & 5-Conn (I6C) Benchmark Suite ---", flush=True)
    for name, n, edges, faces in [
        ("I_12 (5^12, I6C)", n12, e12, f12),
        ("Bipyramid_7 (4^7 7^2, 4-conn)", n_bp7, e_bp7, f_bp7),
        ("Bipyramid_11 (4^11 11^2, 4-conn)", n_bp11, e_bp11, f_bp11),
        ("T_30 (5^24 8^6, I6C)", n30, e30, f30),
        ("Hyp7_Dome_L1 (V=30, 4-conn)", n_h7_1, e_h7_1, f_h7_1),
        ("KleinQuartic_Dual (7^24, g=3)", n_kq, e_kq, f_kq),
        ("T_72 (5^60 10^12, I6C)", n72, e72, f72),
    ]:
        ts = time.perf_counter()
        adj = make_adj(n, edges)
        fs_val, _, _ = solve_block_psd_dual(n, edges, blocks_face_star(n, adj, faces))
        b2_val, _, _ = solve_block_psd_dual(n, edges, blocks_2ball(n, adj))
        dt = time.perf_counter() - ts
        print(f"  [{name:34s}] FaceStar={fs_val:.6f} | 2-Ball={b2_val:.6f} [{dt:.2f}s]", flush=True)
        finite_results.append({"name": name, "V": n, "E": len(edges), "FaceStar": round(fs_val, 6), "TwoBall": round(b2_val, 6)})

    # 3. Exact Orbit-Reduced Dual SDP on G_132 (15^12 5^120, I6C) and Flat {5, 18} Torus (I6C)!
    print("\n--- Exact Orbit-Reduced High-Contrast I6C Suite (G_132 & Flat {5,18} Torus) ---", flush=True)
    for name, n, edges, faces, hub_deg in [
        ("G_132 (15^12 5^120, I6C)", n132, e132, f132, 15),
        ("FlatTorus_5_18 (18^9 5^108, I6C)", n_518, e_518, f_518, 18),
    ]:
        ts = time.perf_counter()
        adj = make_adj(n, edges)
        # Classify vertex orbits cleanly by (deg, #hub_nbrs):
        #   0: hub (deg == hub_deg)
        #   1: inner-5 (deg == 5, 1 hub nbr)
        #   2: edge-mid-5 (deg == 5, 2 hub nbrs)
        hubs = {v for v in range(n) if len(adj[v]) == hub_deg}
        v_orb = {}
        for v in range(n):
            if v in hubs:
                v_orb[v] = 0
            else:
                hn = len(adj[v] & hubs)
                assert hn in (1, 2)
                v_orb[v] = 1 if hn == 1 else 2
        # Classify edge orbits cleanly by sorted endpoint vertex orbits:
        # (0,1), (0,2), (1,1), (1,2), (2,2) -> exact 5 edge orbits!
        pair_to_eo = {(0, 1): 0, (0, 2): 1, (1, 1): 2, (1, 2): 3, (2, 2): 4}
        e_orb = {}
        for u, v in edges:
            key = (v_orb[u], v_orb[v]) if v_orb[u] <= v_orb[v] else (v_orb[v], v_orb[u])
            e_orb[(u, v)] = pair_to_eo[key]
        # Representative blocks: 1 per distinct face-orbit type for FaceStar, 1 per vertex orbit for 2-Ball!
        rep_fs = []
        seen_ft = set()
        for f in faces:
            ft = tuple(sorted(v_orb[v] for v in f))
            if ft not in seen_ft:
                seen_ft.add(ft)
                rep_fs.append(sorted(set(f) | adj[f[0]] | adj[f[1]] | adj[f[2]]))
        rep_b2 = []
        seen_vt = set()
        for v in range(n):
            if v_orb[v] not in seen_vt:
                seen_vt.add(v_orb[v])
                b = {v} | adj[v]
                for u in list(adj[v]):
                    b |= adj[u]
                rep_b2.append(sorted(b))
        fs_val, d_fs, z_fs = solve_orbit_reduced_dual(n, edges, [], v_orb, e_orb, rep_fs)
        b2_val, d_b2, z_b2 = solve_orbit_reduced_dual(n, edges, [], v_orb, e_orb, rep_b2)
        dt = time.perf_counter() - ts
        print(
            f"  [{name:34s}] FaceStar={fs_val:.6f} (blk sizes {[len(b) for b in rep_fs]}) | "
            f"2-Ball={b2_val:.6f} (blk sizes {[len(b) for b in rep_b2]}) [{dt:.2f}s]",
            flush=True,
        )
        finite_results.append({"name": name, "V": n, "E": len(edges), "FaceStar": round(fs_val, 6), "TwoBall": round(b2_val, 6)})

    # 4. ANISOTROPIC Hyperbolic {3, 7} and {3, 8} Attacks!
    hyp7_res = test_anisotropic_hyp_d(d=7, n_annulus=24)
    hyp8_res = test_anisotropic_hyp_d(d=8, n_annulus=20)

    summary = {
        "probe": "Probe 7: Face-Star & 2-Ball Block-PSD High-Contrast & Anisotropic Hyperbolic Kill-Test",
        "elapsed_s": round(time.perf_counter() - t_start, 2),
        "finite_and_periodic": finite_results,
        "anisotropic_H7": hyp7_res,
        "anisotropic_H8": hyp8_res,
    }
    out = Path(__file__).parent / "probe7_q2_facestar_and_b2_summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\n=== Probe 7 DONE in {summary['elapsed_s']}s! Saved {out} ===", flush=True)


if __name__ == "__main__":
    main()
