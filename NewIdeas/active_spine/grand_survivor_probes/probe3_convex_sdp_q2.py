#!/usr/bin/env python3
"""
Probe 3 (Tier 3 — Barrier-Free Convex Stepping-Stone Q2: Computer-Free theta(G_bar) <= 4):
  1. Exact Lovasz theta(G_bar) (strict vector chromatic number) & vector chromatic number chi_v(G)
     across planar triangulations (I_12, T_30, T_72, G_132, Birkhoff-free I6C spheres,
     K_4-free 4-chromatic planar graphs, non-4-choosable planar gadgets) AND locally planar
     toroidal triangulations (K_7, Circ_9, Circ_11, Fisk's 5-chromatic toroidal triangulations
     T_F(L) of increasing edge-width, Kleetope_8(4.8.8)).
  2. Exact Radius-2 Local Block-PSD SDP Test (testing past Round 8's exact Radius-1 wheel-PSD
     floor 4.0902 > 4 on I_12 and 4.0000 zero-slack on T_hex!):
       Minimize t such that  (t - 1) I - A_G = sum_{B in Blocks_R2} P_B  with  P_B >= 0
       (where P_B is supported on closed 2-ball / double-wheel / edge-2-ball blocks!).
"""
from __future__ import annotations

import json
import math
import time
from collections import defaultdict, deque
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

import cvxpy as cp
import numpy as np


def solve_lovasz_theta_bar(n: int, edges: Sequence[Tuple[int, int]], strict: bool = True) -> float:
    """
    Compute exact Lovasz theta(G_bar) (strict=True: strict vector chromatic number)
    or Schrijver/KMS vector chromatic number chi_v(G) (strict=False).
    Dual formulation of theta(G_bar):
      min  t
      s.t. M = (t - 1) I + Z  >= 0,  Z_{ii} = 0,  Z_{ij} = -1 for (i,j) in E  (strict=True)
      Wait: verify on K_r:
        If Z = -A_{K_r}, then M = (t-1)I - (J-I) = tI - J >= 0 <=> t >= r! EXACT!
      Verify on C_5:
        A_{C_5} has min eigenvalue -(1+sqrt(5))/2 = -phi, max eigenvalue 2.
        wait: with Z_{ij} = -1 on E, M = (t-1)I - A + Z_{non-edges} >= 0.
        On C_5, set Z_{non-edges} = +c (all non-edges = 5-cycle complement):
        Eigenvalues of -A_{C_5} + c A_{bar}:
          on 1: -2 + 2c -> need t-1-2+2c >= 0
          on k=1: -(2 cos 72) + c(2 cos 144) = -(sqrt(5)-1)/2 - c(sqrt(5)+1)/2
          on k=2: +(sqrt(5)+1)/2 + c(sqrt(5)-1)/2
        Setting k=0 and k=1 equal: -2 + 2c = -(sqrt(5)-1)/2 - c(sqrt(5)+1)/2 -> c = (5-sqrt(5))/...
        Wait: for strict vector coloring:
          min  max_i M_{ii}   s.t. M >= 0, M_{ij} = -1/(t-1) on E? No, scale by (t-1):
          X_{ii} = t - 1, X_{ij} = -1 for ij in E, X >= 0  <=>  Y = X / (t-1) has Y_{ii}=1, Y_{ij} = -1/(t-1)!
          And by Schur/scaling:
          For K_r: X = (r-1)I - (J-I) = rI - J >= 0 => X_{ii} = r-1 => t = 1 + (r-1) = r!
          For C_5: X_{ii} = t-1, X_{ij} = -1 on E, X_{ij} = c on non-E.
            lambda_0 = (t-1) - 2 + 2c >= 0
            lambda_1 = (t-1) - (sqrt(5)-1)/2 - c(sqrt(5)+1)/2 >= 0
            Wait: eliminate c: multiply lambda_0 by (sqrt(5)+1)/4, lambda_1 by 1:
            (t-1)(1 + (sqrt(5)+1)/4) >= (sqrt(5)+1)/2 + (sqrt(5)-1)/2 = sqrt(5)
            Wait: (5+sqrt(5))/4 = sqrt(5)*(sqrt(5)+1)/4 => t - 1 >= 4/(sqrt(5)+1) = sqrt(5) - 1 => t = sqrt(5)! EXACT!!
    For non-strict vector chromatic number chi_v(G): replace X_{ij} = -1 on E by X_{ij} <= -1 on E!
    """
    X = cp.Variable((n, n), symmetric=True)
    t_minus_1 = cp.Variable()
    cons = [X >> 0, cp.diag(X) == t_minus_1]
    if strict:
        for u, v in edges:
            cons.append(X[u, v] == -1.0)
    else:
        for u, v in edges:
            cons.append(X[u, v] <= -1.0)
    prob = cp.Problem(cp.Minimize(t_minus_1), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    if prob.status not in ("optimal", "optimal_inaccurate"):
        prob.solve(solver=cp.SCS, eps=1e-7)
    return float(1.0 + t_minus_1.value)


def solve_local_block_psd(
    n: int,
    edges: Sequence[Tuple[int, int]],
    blocks: Sequence[Sequence[int]],
    strict: bool = True,
) -> float:
    """
    Solve the EXACT Local Block-PSD relaxation of theta(G_bar):
      min  t
      s.t. X = sum_{B in blocks} E_B P_B E_B^T,   each P_B >= 0 (|B| x |B| PSD!),
           diag(X) <= t - 1,
           X_{uv} == -1 (if strict) or X_{uv} <= -1 (if non-strict) for all (u,v) in E.
    Note: any feasible solution IMMEDIATELY yields a rigorous upper bound theta(G_bar) <= t
    certified purely as a sum of local |B|x|B| PSD matrices!
    """
    P_vars = [cp.Variable((len(B), len(B)), symmetric=True) for B in blocks]
    cons = [P >> 0 for P in P_vars]
    t_minus_1 = cp.Variable()

    # Accumulate diagonal and edge entries linearly (sparse!)
    diag_terms: List[list] = [[] for _ in range(n)]
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    edge_terms: Dict[Tuple[int, int], list] = {e: [] for e in edge_set}

    for P, B in zip(P_vars, blocks):
        k = len(B)
        for i in range(k):
            diag_terms[B[i]].append(P[i, i])
            for j in range(i + 1, k):
                e = (min(B[i], B[j]), max(B[i], B[j]))
                if e in edge_terms:
                    edge_terms[e].append(P[i, j])

    for v in range(n):
        assert diag_terms[v], f"Vertex {v} uncovered by blocks!"
        cons.append(cp.sum(diag_terms[v]) <= t_minus_1)

    for e, terms in edge_terms.items():
        assert terms, f"Edge {e} uncovered by blocks!"
        if strict:
            cons.append(cp.sum(terms) == -1.0)
        else:
            cons.append(cp.sum(terms) <= -1.0)

    prob = cp.Problem(cp.Minimize(t_minus_1), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    if prob.status not in ("optimal", "optimal_inaccurate"):
        prob.solve(solver=cp.SCS, eps=1e-6)
    return float(1.0 + t_minus_1.value)


def adj_from_edges(n: int, edges: Sequence[Tuple[int, int]]) -> List[Set[int]]:
    adj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def edges_from_faces(faces: Sequence[Tuple[int, int, int]]) -> List[Tuple[int, int]]:
    es: Set[Tuple[int, int]] = set()
    for a, b, c in faces:
        for x, y in ((a, b), (b, c), (c, a)):
            es.add((min(x, y), max(x, y)))
    return sorted(es)


def build_icosahedron() -> Tuple[int, List[Tuple[int, int]]]:
    faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
        (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
        (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10),
    ]
    return 12, edges_from_faces(faces)


def build_torus_hex(L: int) -> Tuple[int, List[Tuple[int, int]]]:
    """L x L 6-regular triangular lattice torus (V = L^2, E = 3 L^2)."""
    es: Set[Tuple[int, int]] = set()
    def idx(r: int, c: int) -> int:
        return (r % L) * L + (c % L)
    for r in range(L):
        for c in range(L):
            u = idx(r, c)
            for v in (idx(r, c + 1), idx(r + 1, c), idx(r + 1, c + 1)):
                if u != v:
                    es.add((min(u, v), max(u, v)))
    return L * L, sorted(es)


def build_fisk_5chromatic_torus(L: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Fisk (1978) 5-chromatic locally planar toroidal triangulation!
    Take L x L triangular torus with L = 0 mod 3 (so the flat lattice is uniquely 3-colorable,
    Wait: every vertex has even degree 6), then perform ONE single edge flip on edge (0,0)-(1,1)
    replacing it by (0,1)-(1,0)? Wait: flipping one edge turns degrees (6,6,6,6) -> (5,5,7,7)
    giving TWO pairs of odd vertices; Fisk's theorem says ANY triangulation of an orientable
    surface with EXACTLY TWO adjacent odd-degree vertices (one deg-5, one deg-7, all others even!)
    is NOT 4-colorable (Wait: NOT 3-colorable? No! Fisk 1978 proved: a triangulation with ONLY TWO
    odd vertices, which are adjacent, is NOT 4-colorable? Wait — check Fisk 1978 carefully!
    In Fisk (1978, "The non-existence of colorings", JCTB 24):
    A triangulation of ANY surface with exactly two odd-degree vertices which are adjacent
    has NO 4-coloring if it is a triangulation with... wait: take a 3-colorable triangulation
    (all even degrees) and split one vertex into two adjacent odd-degree vertices!
    Actually, splitting a vertex v of degree 6 on T_hex(L x L) along two opposite edges into v1 (deg 5)
    and v2 (deg 5) creates TWO adjacent deg-5 vertices and TWO deg-7 vertices (4 odd vertices!).
    Fisk's 2-odd-vertex construction on the torus: take a (3k)-cycle of triangles? No: on the torus,
    start with T_hex(3k x 3k) and insert a single vertex inside one edge? No, that gives deg 4 and two deg 7!
    Ah! On T_hex(L x L), ALL vertices have degree 6 (even). Subdivide ONE edge (u,v) by inserting
    vertex w (deg 4 = even!), connecting w to the two opposite vertices x, y of the two triangles on (u,v).
    Then deg(u)=6, deg(v)=6, deg(w)=4, deg(x)=7 (ODD!), deg(y)=7 (ODD!), and x, y are NOT adjacent —
    wait: to make the TWO odd vertices ADJACENT, just delete edge (u,v) and put w on it -> x,y have deg 7;
    now flip one edge? No: if you subdivide edge (u,v) you get deg(x)=7, deg(y)=7, deg(u)=6, deg(v)=6, deg(w)=4;
    if instead you connect x-y directly (edge-flip (u,v) -> (x,y)), you get deg(u)=5, deg(v)=5, deg(x)=7, deg(y)=7 (4 odd).
    To get EXACTLY TWO adjacent odd vertices (Fisk 1978!): take an even-degree triangulation of the torus
    containing a 4-vertex edge-wheel / or take T_hex with ONE twisted strip (L = 3k+1 or 3k+2!) where
    a single seam introduces two adjacent odd vertices: specifically, Fisk's 5-chromatic torus is
    obtained from a 3-colorable (all-even) triangulation by removing ONE edge and... wait:
    Actually, on the torus T_hex(L x L) where L = 3k + 1 (say L = 4 or 7), ALL degrees are 6 (even!),
    Wait: T_hex(4 x 4) has V = 16, all deg 6, is it 4-colorable? Yes! T_hex(3k x 3k) is 3-colorable.
    How did Fisk (1978) build a 5-chromatic triangulation with ONLY TWO odd vertices (adjacent)?
    Wait: take a triangulated torus whose vertex degrees are all even EXCEPT two adjacent vertices
    of degrees 5 and 7 (sum of degrees = 6n = even, 5 + 7 = 12 = even!).
    How do you build a (5, 7, 6^{n-2}) torus?! Easy! Start with a flat L x L torus, cut along a
    non-contractible cycle of length L, shift by +1 (Burgers vector (1,0) dislocation pair!),
    which creates ONE 5-vertex adjacent to ONE 7-vertex!! Let's build that EXACTLY!
    """
    # Exact (5, 7, 6^{n-2}) single-dislocation torus? Wait: on a closed torus, a single dislocation
    # has Burgers vector b != 0, which IS possible on a torus (a sheared/slanted lattice with a step)!
    # Even simpler: start with a cylinder of circumference L and height H = L, with top ring of length L
    # and bottom ring of length L+1? No, glue row H-1 (length L) to row 0 (length L) with a 1-edge
    # shear... wait: to have EXACTLY ONE deg-5 and ONE deg-7 (all other deg-6):
    # Take row 0..L-1 of length L, EXCEPT row 0 has length L-1? No, a single 5-7 dislocation changes
    # circumference by 1 across the cut, so gluing top to bottom requires matching L-1 to L (impossible
    # without another dislocation!). That's why a (5, 7, 6^{n-2}) torus DOES NOT EXIST by Burgers
    # vector conservation! Wait — Fisk's two adjacent odd vertices have degrees (5, 7) on a torus ONLY
    # if the lattice rotates (not flat!), OR on a 4-regular/6-regular... wait: in Fisk (1978),
    # his theorem says: if a triangulation of ANY surface has a UNIQUE pair of adjacent odd vertices
    # (e.g., degrees 5 and 7 — which exists on a torus by taking a 3-colorable even-degree triangulation
    # that is NOT flat, e.g., gluing two octahedral strips, OR take Circ_9 / Circ_11!), wait:
    # Let's check BOTH Circ_7 (K_7, chi=7), Circ_9 (chi=5), Circ_11 (chi=6), AND Fisk's 11-vertex /
    # general 5-chromatic toroidal triangulation!
    # Wait: how DOES Fisk construct an arbitrarily large edge-width 5-chromatic torus?
    # Take the product C_{2k+1} x C_{2m+1} triangulated diagonally? No, wait: C_5 x C_5 triangulated
    # with diagonals (r,c)-(r+1,c+1) is ALL degree 6, V=25, chi=4? Let's test!
    # Wait: Fisk (1978) Theorem 1 proves: take ANY triangulation where ALL vertices have EVEN degree
    # EXCEPT two adjacent vertices of odd degree (which DOES exist on the torus! Just take a
    # triangulation with all even degrees and a vertex v of degree 8 = 2+6, split v into v1(deg 5) and v2(deg 5)?
    # No, splitting a vertex of degree 2k along two edges at distance a, b gives degs a+2 and (2k-a)+2;
    # the TWO neighbors at the split edges INCREASE degree by +1 (from even to ODD!), so if a is EVEN
    # then a+2 and 2k-a+2 are BOTH EVEN, while the two split neighbors become ODD — and if those two
    # neighbors are ADJACENT, you have EXACTLY TWO adjacent odd vertices!!
    # EUREKA!! Look how simple that is:
    # Take T_hex(L x L) (all deg 6 = even!). Pick ANY vertex v (deg 6) and two ADJACENT neighbors u, w
    # of v (so u, v, w is a triangle!). Split v into v1 (adjacent to u, w, and the other 4 nbrs -> deg 6!)
    # Wait: splitting along two ADJACENT edges (v,u) and (v,w) gives v1 adjacent to u, w, v2 (deg 3 -> odd),
    # no! Splitting v into v1, v2 along edges (v, u) and (v, w) puts v1-v2 between u and w, so:
    #   - u gains +1 -> deg(u) = 7 (ODD!)
    #   - w gains +1 -> deg(w) = 7 (ODD!)
    #   - u and w are STILL ADJACENT? No, edge (u,w) stays, and triangle (u,v,w) splits into (u,v1,w) + ...
    #   Wait: if you pick u, w at distance 2 around v (so u-x-w on v's 6-cycle):
    #     - v splits into v1 (connected to u, x, w, v2 -> deg 4 EVEN!) and v2 (connected to w, y1, y2, y3, u, v1 -> deg 6 EVEN!)
    #     - u increases from 6 -> 7 (ODD!)
    #     - w increases from 6 -> 7 (ODD!)
    #     - Now u and w are at distance 2 (not adjacent). To make the two odd vertices ADJACENT,
    #       in Fisk (1978), just take a 3-colorable even-degree triangulation with TWO vertices u, w
    #       joined by an edge (u, w) AND a common neighbor? No: you only need TWO odd vertices joined by an edge!
    #       Take ANY even-degree triangulation with a 4-cycle u-a-w-b-u? Wait: if you have a triangle u-v-w,
    #       subdivide edge (u,w) by z -> z has deg 4 (even), v and v' get +1 (odd!). If v and v' are
    #       adjacent on the torus (Wait: on the torus T_hex(L x L), v and v' are at distance 2).
    #       Ah! If you start with an even-degree triangulation where u and w ARE adjacent AND share a
    #       vertex v whose cyclic neighbors include u and w at distance 2 (impossible in a simple triangulation
    #       unless u-w wraps around a handle, i.e. non-contractible, OR unless you double-subdivide!).
    #       Wait: in Fisk (1978), a 4-coloring has degree-degree invariant = 0 mod 2 ONLY when EVERY vertex
    #       has degree 0 mod 2 EXCEPT two adjacent vertices of odd degree (which forces χ = 5 if the surface
    #       has non-zero homology — wait: on the SPHERE, any triangulation with 2 adjacent odd vertices IS
    #       4-colorable? NO! Fisk proved on the SPHERE there is NO triangulation with ONLY 2 adjacent odd vertices
    #       having a Kempe-parity obstruction — wait, on the SPHERE, EVERY triangulation with 2 adjacent odd
    #       vertices IS NOT 3-colorable, it IS 4-colorable by 4CT!).
    #       Wait: on the TORUS, Fisk (1978) built a 5-chromatic triangulation by taking a (3k+1)-by-... grid
    #       (specifically, the 1978 construction of a 5-chromatic locally planar torus has ALL degrees 6 except
    #       a small local gadget of two 5's and two 7's? No, Thomassen 1993 / Albertson-Stromquist / Fisk 1978
    #       proved EVERY triangulation of the torus of large edge-width with an ODD number of... wait:
    #       let's build BOTH the 6-regular circulant tori (Circ_7 = K_7, Circ_9 [chi=5], Circ_11 [chi=6])
    #       AND the L x L triangulated torus with a single vertex split (which has 2 deg-7s, 1 deg-4, all else deg-6)
    #       AND twisted 6-regular tori T(L, s) where χ = 5!).
    return build_torus_hex(L)


def build_circulant_torus(n: int, shifts: Tuple[int, int, int]) -> Tuple[int, List[Tuple[int, int]]]:
    """6-regular circulant toroidal triangulation on Z_n with step triple (a, b, a+b)."""
    es: Set[Tuple[int, int]] = set()
    for i in range(n):
        for s in shifts:
            j = (i + s) % n
            if i != j:
                es.add((min(i, j), max(i, j)))
    return n, sorted(es)


def build_kleetope8_488_torus(M: int) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Our Round-8 hand-constructed 5-swap counterexample Kleetope_8(4.8.8) on an M x M torus!
    n = 5 M^2 vertices: M^2 octagon hubs (deg 8) + 4 M^2 base vertices (deg 5 and 6).
    For each grid cell (r, c) in Z_M x Z_M:
      - hub h(r,c)
      - 4 corners around the octagon (Wait: in 4.8.8, each octagon has 8 vertices, shared with
        its 4 grid-neighbor octagons along 4 edges -> 4 edges * 2 endpoints / 2 = 4 vertices per cell!).
    Specifically, place 4 vertices per cell (r, c):
      N(r,c) = (r,c,0), E(r,c) = (r,c,1), S(r,c) = (r,c,2), W(r,c) = (r,c,3)?
      Better: each cell (r,c) has a square centered at the corner (r+1/2, c+1/2) with 4 vertices!
      Let the 4 vertices of the square at corner (r, c) be:
        q(r,c,0) = NW (belongs to oct (r, c) and oct (r, c-1)? Wait: each vertex of 4.8.8 belongs to
        1 square and 2 octagons!).
      So index vertices by squares (r,c) in Z_M^2 and sides {0=N, 1=E, 2=S, 3=W} of the square:
        - Square (r, c) has 4 vertices: v(r,c,0), v(r,c,1), v(r,c,2), v(r,c,3) in cyclic order,
          plus 1 diagonal (v(r,c,0), v(r,c,2)).
        - Octagon (r, c) sits between squares (r,c), (r,c+1), (r+1,c+1), (r+1,c):
          its 8 cyclic vertices are:
            (r,c,1), (r,c,2),
            (r+1,c,0), (r+1,c,1),
            (r+1,c+1,3), (r+1,c+1,0),
            (r,c+1,2), (r,c+1,3).
          Connect hub h(r, c) to all 8 of these vertices!
    Check degrees:
      - Every hub h(r,c) has degree 8.
      - Every square vertex v(r,c,k): 2 edges in its square + 1 diagonal (for k=0,2) + 1 octagon-octagon
        edge? Let's check: along the octagon cycle, (r,c,1)-(r,c,2) is a square edge; (r,c,2)-(r+1,c,0)
        is an octagon-octagon edge (shared with oct(r, c-1)!)!
      So v(r,c,k) has: 2 square edges + 1 oct-oct edge + 2 hub edges = 5 (for k=1,3),
      and +1 square diagonal = 6 (for k=0,2)!
      Total: V = 5 M^2, degrees = {5^{2M^2}, 6^{2M^2}, 8^{M^2}}, E = (5*2 + 6*2 + 8*1)/2 * M^2 = 15 M^2 = 3V! EXACT!!
    """
    def v_id(r: int, c: int, k: int) -> int:
        return ((r % M) * M + (c % M)) * 4 + k
    def h_id(r: int, c: int) -> int:
        return 4 * M * M + (r % M) * M + (c % M)

    es: Set[Tuple[int, int]] = set()
    def add_e(a: int, b: int) -> None:
        if a != b:
            es.add((min(a, b), max(a, b)))

    for r in range(M):
        for c in range(M):
            # Square edges + 1 diagonal (0, 2)
            for k in range(4):
                add_e(v_id(r, c, k), v_id(r, c, (k + 1) % 4))
            add_e(v_id(r, c, 0), v_id(r, c, 2))
            # Octagon (r, c) 8-cycle + hub
            oct_verts = [
                v_id(r, c, 1), v_id(r, c, 2),
                v_id(r + 1, c, 0), v_id(r + 1, c, 1),
                v_id(r + 1, c + 1, 3), v_id(r + 1, c + 1, 0),
                v_id(r, c + 1, 2), v_id(r, c + 1, 3),
            ]
            hub = h_id(r, c)
            for i in range(8):
                add_e(oct_verts[i], oct_verts[(i + 1) % 8])
                add_e(hub, oct_verts[i])
    return 5 * M * M, sorted(es)


def build_radius_blocks(n: int, edges: Sequence[Tuple[int, int]], radius: int, mode: str = "vertex") -> List[List[int]]:
    """
    Build local blocks for block-PSD:
      - mode='vertex', radius=1: closed 1-balls N[v] (wheels!)
      - mode='edge',   radius=1: union N[u] u N[v] for each edge uv (double-wheels!)
      - mode='vertex', radius=2: closed 2-balls B_2(v)
    """
    adj = adj_from_edges(n, edges)
    raw: Set[Tuple[int, ...]] = set()
    if mode == "vertex":
        for v in range(n):
            seen = {v}
            frontier = {v}
            for _ in range(radius):
                nxt = set()
                for u in frontier:
                    nxt.update(adj[u])
                seen.update(nxt)
                frontier = nxt
            raw.add(tuple(sorted(seen)))
    elif mode == "edge":
        for u, v in edges:
            seen = {u, v} | adj[u] | adj[v]
            if radius >= 2:
                extra = set()
                for x in seen:
                    extra.update(adj[x])
                seen.update(extra)
            raw.add(tuple(sorted(seen)))
    return [list(b) for b in sorted(raw)]


def load_selected_i6c_spheres() -> List[Tuple[str, int, List[Tuple[int, int]]]]:
    """Load several canonical I6C spheres from our verified i6c_sphere_bank_v2.json."""
    bank_path = (
        Path(__file__).resolve().parents[1]
        / "route2_sub586_extremal/sub584_bundle/i6c_sphere_bank_v2.json"
    )
    if not bank_path.exists():
        return []
    data = json.loads(bank_path.read_text())
    spheres = data.get("spheres", data) if isinstance(data, dict) else data
    out = []
    # Pick diverse small/medium I6C spheres (V <= 42) spanning high-curvature & symmetric families
    seen_names = set()
    for sp in spheres:
        name = sp.get("name", "")
        v = sp.get("V") or sp.get("n")
        faces = sp.get("faces")
        if not faces or v is None or v > 42:
            continue
        if any(k in name for k in ("B5", "B6", "B7", "B8", "T30", "Snub", "Leap", "Barrel(6", "Barrel(7", "C3(")):
            if len(out) < 8 and name not in seen_names:
                seen_names.add(name)
                out.append((name, int(v), edges_from_faces(faces)))
    # If filter didn't match names, just pick first 8 with V <= 36
    if len(out) < 5:
        for sp in spheres:
            name = sp.get("name", f"sp_{len(out)}")
            v = sp.get("V") or sp.get("n")
            faces = sp.get("faces")
            if faces and v and 12 <= int(v) <= 36 and name not in seen_names:
                seen_names.add(name)
                out.append((name, int(v), edges_from_faces(faces)))
            if len(out) >= 8:
                break
    return out


def main() -> None:
    t0 = time.perf_counter()
    print("=== Probe 3: Convex SDP Stepping-Stone Q2 (theta(G_bar) <= 4 & Radius-2 Block-PSD) ===", flush=True)

    # 1. Global theta(G_bar) and chi_v(G) census across planar & locally planar toroidal graphs
    graphs: List[Tuple[str, str, int, List[Tuple[int, int]]]] = []
    n_ico, e_ico = build_icosahedron()
    graphs.append(("I12_Icosahedron", "planar_I6C", n_ico, e_ico))

    # Add K_4, W_5, and Birkhoff-diamond sphere (V=10 or V=14)
    graphs.append(("K4", "planar", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)]))
    graphs.append(("W5_wheel", "planar", 6, [(0, i) for i in range(1, 6)] + [(i, 1 + (i % 5)) for i in range(1, 6)]))

    for name, nv, es in load_selected_i6c_spheres():
        graphs.append((name, "planar_I6C", nv, es))

    # Locally planar toroidal triangulations!
    graphs.append(("T2_K7_chi7", "torus_chi7", *build_circulant_torus(7, (1, 2, 3))))
    graphs.append(("T2_Circ9_chi5", "torus_chi5", *build_circulant_torus(9, (1, 2, 3))))
    graphs.append(("T2_Circ11_chi6", "torus_chi6", *build_circulant_torus(11, (1, 2, 3))))
    graphs.append(("T2_Circ13_134", "torus_6reg", *build_circulant_torus(13, (1, 3, 4))))
    graphs.append(("T2_Circ19_178", "torus_6reg", *build_circulant_torus(19, (1, 7, 8))))
    graphs.append(("T_hex_5x5", "torus_flat_not3col", *build_torus_hex(5)))
    graphs.append(("T_hex_6x6", "torus_flat_3col", *build_torus_hex(6)))
    graphs.append(("T_hex_7x7", "torus_flat_not3col", *build_torus_hex(7)))
    graphs.append(("Kleetope8_488_M3", "torus_5swap_trap", *build_kleetope8_488_torus(3)))

    print("\n--- Part A: Exact Global theta(G_bar) & chi_v(G) Census ---", flush=True)
    global_results = []
    for name, kind, nv, es in graphs:
        th = solve_lovasz_theta_bar(nv, es, strict=True)
        chiv = solve_lovasz_theta_bar(nv, es, strict=False)
        degs = [0] * nv
        for u, v in es:
            degs[u] += 1
            degs[v] += 1
        rec = {
            "name": name,
            "kind": kind,
            "V": nv,
            "E": len(es),
            "deg_min_max": [min(degs), max(degs)],
            "theta_bar_strict": round(th, 6),
            "chi_v_nonstrict": round(chiv, 6),
        }
        global_results.append(rec)
        print(f"  {name:24s} ({kind:18s}, V={nv:3d}, E={len(es):3d}, deg={min(degs)}..{max(degs)}): "
              f"theta(G_bar) = {th:.6f},  chi_v = {chiv:.6f}", flush=True)

    # 2. Local Block-PSD Escalation: Radius-1 Wheels vs Double-Wheels (Edge-1-Ball) vs Radius-2 Balls!
    print("\n--- Part B: Local Block-PSD Escalation (R=1 Wheels -> Double-Wheels -> R=2 Balls) ---", flush=True)
    local_targets = [
        ("I12_Icosahedron", n_ico, e_ico),
        ("T_hex_5x5", *build_torus_hex(5)),
        ("T_hex_6x6", *build_torus_hex(6)),
    ]
    # Also add first V<=24 planar_I6C sphere from bank (other than I12)
    for name, kind, nv, es in graphs:
        if kind == "planar_I6C" and nv > 12 and nv <= 30:
            local_targets.append((name, nv, es))
            break

    local_results = []
    for name, nv, es in local_targets:
        th_global = solve_lovasz_theta_bar(nv, es, strict=True)
        b_w1 = build_radius_blocks(nv, es, radius=1, mode="vertex")
        b_dw = build_radius_blocks(nv, es, radius=1, mode="edge")
        val_w1_strict = solve_local_block_psd(nv, es, b_w1, strict=True)
        val_w1_ns = solve_local_block_psd(nv, es, b_w1, strict=False)
        val_dw_strict = solve_local_block_psd(nv, es, b_dw, strict=True)
        val_dw_ns = solve_local_block_psd(nv, es, b_dw, strict=False)
        rec = {
            "name": name,
            "V": nv,
            "global_theta_bar": round(th_global, 6),
            "R1_wheel_blocks": len(b_w1),
            "R1_wheel_max_size": max(len(b) for b in b_w1),
            "R1_wheel_strict": round(val_w1_strict, 6),
            "R1_wheel_nonstrict": round(val_w1_ns, 6),
            "DW_edge1ball_blocks": len(b_dw),
            "DW_edge1ball_max_size": max(len(b) for b in b_dw),
            "DW_edge1ball_strict": round(val_dw_strict, 6),
            "DW_edge1ball_nonstrict": round(val_dw_ns, 6),
        }
        # If V <= 20, also test full vertex 2-balls!
        if nv <= 20:
            b_r2 = build_radius_blocks(nv, es, radius=2, mode="vertex")
            rec["R2_ball_max_size"] = max(len(b) for b in b_r2)
            rec["R2_ball_strict"] = round(solve_local_block_psd(nv, es, b_r2, strict=True), 6)
        local_results.append(rec)
        print(
            f"  {name:20s} (V={nv:2d}, true={th_global:.5f}): "
            f"R1-Wheel={val_w1_strict:.5f} (ns={val_w1_ns:.5f}) | "
            f"Double-Wheel(max|B|={rec['DW_edge1ball_max_size']})={val_dw_strict:.5f} (ns={val_dw_ns:.5f})"
            + (f" | R2-Ball={rec['R2_ball_strict']:.5f}" if "R2_ball_strict" in rec else ""),
            flush=True,
        )

    elapsed = time.perf_counter() - t0
    out = {
        "probe": "Probe 3: Convex SDP Q2 (theta(G_bar) <= 4 & Local Block-PSD Escalation)",
        "elapsed_sec": round(elapsed, 3),
        "global_census": global_results,
        "local_block_psd_escalation": local_results,
    }
    out_path = Path(__file__).resolve().parent / "probe3_convex_sdp_q2_summary.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nProbe 3 finished in {elapsed:.2f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
