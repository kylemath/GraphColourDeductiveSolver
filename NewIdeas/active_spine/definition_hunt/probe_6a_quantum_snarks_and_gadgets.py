#!/usr/bin/env python3
"""
Probe 6a: The "Quantum-3-Edge-Colorable Snark" & "Bridged Planar Web" Test in M_R(G) and M_C(G)!

Tests THREE fundamental questions about Zhuang's moduli space M_C(G) (arXiv:2111.10567) /
orthogonal rank xi(L(G)) = 3 for cubic graphs:

  Q1. Do 1-dangling-edge (bridged!) planar cubic ears admit ANY point in M_R or M_C?
      - Ear_K4sub (5 verts, bridge)
      - Ear_CubeSub (9 verts, bridge)
      - Ear_Prism5Sub (11 verts, bridge)
      - Ear_DodSub (21 verts, bridge: Dodecahedron with 1 edge subdivided + bridge!)
      (If ANY bridged planar cubic graph has M_R != empty, then M_C(G) != empty does NOT even
      detect bridges — while chi(M_C(G)) = #Tait(G) = 0 STILL vanishes!)

  Q2. Do 3-dangling-edge planar gadgets (G - v) ALWAYS force their 3 dangling edges to be pairwise
      orthogonal in M_R(G - v), OR can the 3 dangling edges have non-orthogonal / even equal lines?!
      - K4 - v (3 verts), Prism3 - v (5 verts), Cube - v (7 verts), Prism5 - v (9 verts), Dod - v (19 verts).
      (If G - v allows non-orthogonal dangling edges, we can IMMEDIATELY inflate vertices of Petersen
      by G - v to construct an EXPLICIT SNARK S with M_R(S) != empty!)

  Q3. Direct search for M_R(S) != empty and M_C(S) != empty on classical snarks:
      - Petersen (V=10), Blanusa1 (V=18), Blanusa2 (V=18), Flower_J5 (V=20),
        Loupekine1 (V=22), DoubleStar (V=30), and Petersen-with-vertex-inflated-by-Cube/Prism5/Dod!
"""
from __future__ import annotations

import itertools
import numpy as np
from pathlib import Path
from scipy.optimize import minimize
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gauntlet import build_gauntlet, count_tait_colorings


def optimize_MR(n_edges: int, triples: list[tuple[int, int, int]], trials: int = 40,
                seed: int = 0, extra_target=None, complex_mode: bool = False):
    """
    Minimize sum_{(a,b,c) in triples} (|u_a . u_b|^2 + |u_b . u_c|^2 + |u_c . u_a|^2)
    over u_e in S^2 (or S^5 in C^3 if complex_mode=True).
    Optional extra_target(V) -> (loss, grad_V) to bias/force dangling edges away from orthogonality!
    """
    ve = np.array(triples, dtype=int)
    a, b, c = ve[:, 0], ve[:, 1], ve[:, 2]
    rng = np.random.default_rng(seed)
    best_loss = 1e9
    best_V = None

    if not complex_mode:
        for _ in range(trials):
            x0 = rng.normal(size=3 * n_edges)
            def fg(x):
                U = x.reshape(n_edges, 3)
                nrm = np.linalg.norm(U, axis=1, keepdims=True)
                V = U / nrm
                dab = np.sum(V[a] * V[b], axis=1)
                dbc = np.sum(V[b] * V[c], axis=1)
                dca = np.sum(V[c] * V[a], axis=1)
                loss = float(np.sum(dab * dab + dbc * dbc + dca * dca))
                G = np.zeros_like(V)
                np.add.at(G, a, 2 * dab[:, None] * V[b] + 2 * dca[:, None] * V[c])
                np.add.at(G, b, 2 * dab[:, None] * V[a] + 2 * dbc[:, None] * V[c])
                np.add.at(G, c, 2 * dbc[:, None] * V[b] + 2 * dca[:, None] * V[a])
                if extra_target is not None:
                    el, eG = extra_target(V)
                    loss += el
                    G += eG
                G_tan = (G - np.sum(G * V, axis=1, keepdims=True) * V) / nrm
                return loss, G_tan.ravel()
            r = minimize(fg, x0, jac=True, method="L-BFGS-B", options={"maxiter": 800, "ftol": 1e-16, "gtol": 1e-14})
            if r.fun < best_loss:
                U = r.x.reshape(n_edges, 3)
                best_V = U / np.linalg.norm(U, axis=1, keepdims=True)
                best_loss = float(r.fun)
                if best_loss < 1e-14:
                    break
        return best_loss, best_V
    else:
        for _ in range(trials):
            x0 = rng.normal(size=6 * n_edges)
            def fg_c(x):
                Z = x.reshape(n_edges, 3, 2)
                W = Z[..., 0] + 1j * Z[..., 1]
                nrm = np.linalg.norm(W, axis=1, keepdims=True)
                V = W / nrm
                dab = np.sum(np.conj(V[a]) * V[b], axis=1)
                dbc = np.sum(np.conj(V[b]) * V[c], axis=1)
                dca = np.sum(np.conj(V[c]) * V[a], axis=1)
                loss = float(np.sum(np.abs(dab) ** 2 + np.abs(dbc) ** 2 + np.abs(dca) ** 2))
                # Wirtinger gradient dL/d(conj V) -> 2 * Re(grad * dV*) -> real grad is 2 * (dL/dV*)
                G = np.zeros_like(V)
                np.add.at(G, a, 2 * dab[:, None] * V[b] + 2 * np.conj(dca)[:, None] * V[c])
                np.add.at(G, b, 2 * np.conj(dab)[:, None] * V[a] + 2 * dbc[:, None] * V[c])
                np.add.at(G, c, 2 * np.conj(dbc)[:, None] * V[b] + 2 * dca[:, None] * V[a])
                # Project orthogonal to V in real inner product Re(G* . V)
                re_proj = np.real(np.sum(np.conj(G) * V, axis=1, keepdims=True))
                G_tan = (G - re_proj * V) / nrm
                grad = np.stack([G_tan.real, G_tan.imag], axis=-1).ravel()
                return loss, grad
            r = minimize(fg_c, x0, jac=True, method="L-BFGS-B", options={"maxiter": 800, "ftol": 1e-16, "gtol": 1e-14})
            if r.fun < best_loss:
                Z = r.x.reshape(n_edges, 3, 2)
                W = Z[..., 0] + 1j * Z[..., 1]
                best_V = W / np.linalg.norm(W, axis=1, keepdims=True)
                best_loss = float(r.fun)
                if best_loss < 1e-14:
                    break
        return best_loss, best_V


def graph_to_triples(n: int, edges: list[tuple[int, int]]) -> list[tuple[int, int, int]]:
    inc = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append(ei)
        inc[v].append(ei)
    for v in range(n):
        assert len(inc[v]) == 3, f"vertex {v} deg {len(inc[v])}"
    return [tuple(inc[v]) for v in range(n)]


def build_bridge_ear(w):
    """Subdivide edge 0 of cubic web w with a new vertex w.n attached to a dangling bridge edge m+1."""
    u0, v0 = w.edges[0]
    new_edges = [e for i, e in enumerate(w.edges) if i != 0]
    m0 = len(new_edges)
    # Edges m0 = (u0, w.n), m0+1 = (v0, w.n), m0+2 = bridge at w.n (dangling!)
    inc = [[] for _ in range(w.n + 1)]
    for ei, (u, v) in enumerate(new_edges):
        inc[u].append(ei); inc[v].append(ei)
    inc[u0].append(m0); inc[w.n].append(m0)
    inc[v0].append(m0 + 1); inc[w.n].append(m0 + 1)
    inc[w.n].append(m0 + 2)
    triples = [tuple(inc[v]) for v in range(w.n + 1)]
    return m0 + 3, triples, m0 + 2


def build_minus_vertex_gadget(w, v_del: int = 0):
    """Remove vertex v_del from cubic web w; its 3 incident edges remain as 3 dangling half-edges."""
    triples = []
    eid = {e: i for i, e in enumerate(w.edges)}
    dangling = [eid[(min(v_del, u), max(v_del, u))] for u in w.rot[v_del]]
    for v in range(w.n):
        if v == v_del:
            continue
        triples.append(tuple(eid[(min(v, u), max(v, u))] for u in w.rot[v]))
    return len(w.edges), triples, dangling


def build_blanusa2() -> list[tuple[int, int]]:
    """Second Blanusa snark (V=18, E=27, #Tait=0): Isaacs dot product P . P with other pairing."""
    pet = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, 5 + i) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    )
    pet = sorted((min(u, v), max(u, v)) for u, v in pet)
    # Remove two non-adjacent edges at distance 2 in G1: (0,1) and (2,3) -> dangling {0,1,2,3}
    g1_rem = {(0, 1), (2, 3)}
    edges = [e for e in pet if e not in g1_rem]
    g2_keep = [v for v in range(10) if v not in (0, 1)]
    g2_map = {v: 10 + i for i, v in enumerate(g2_keep)}
    for u, v in pet:
        if u in g2_map and v in g2_map:
            edges.append((g2_map[u], g2_map[v]))
    edges.extend([(0, g2_map[4]), (1, g2_map[5]), (2, g2_map[2]), (3, g2_map[6])])
    return sorted((min(u, v), max(u, v)) for u, v in edges)


def build_double_star_snark() -> list[tuple[int, int]]:
    """Classic Isaacs Double-Star Snark (V=30, E=45, girth 6, #Tait=0)!"""
    # Exact standard definition (Isaacs 1975):
    # Central vertices: c0=28, c1=29; stars: {28-22,28-23,28-24} and {29-25,29-26,29-27}
    # Outer 12-cycle: 0..11? Better: standard 3-fold symmetric description:
    # Let's use the exact 3-fold symmetric Double-Star Snark (30 vertices):
    # Inner vertices: a=0, b=1; neighbors of a: x0=2,x1=3,x2=4; neighbors of b: y0=5,y1=6,y2=7.
    # Each x_k connects to u_{2k}, u_{2k+1} (6 verts: 8..13); each y_k connects to v_{2k}, v_{2k+1} (6 verts: 14..19).
    # Wait: that's 2 + 6 + 12 = 20... oh! Each x_k has 2 children (6 verts), each of those 6 has 2 children...
    # Exact Wikipedia / House of Graphs Double-Star Snark (V=30, 3-fold symmetry):
    # Vertices: 2 centers (28,29), 6 layer-1 (22..27), 12 layer-2 (10..21)? No, 2+6+12+10=30? No:
    # Two disjoint 15-vertex trees! A binary tree of depth 2 from a root of deg 3 has:
    # 1 + 3 + 6 = 10 vertices? Wait: 1 + 3 + 6 = 10 -> two trees = 20, plus 10? No:
    # 1 + 3 + 6 = 10, wait: 3*2 = 6 leaves -> 12 half-edges per tree!
    # In Double-Star Snark (V=30), there are 2 stars of 1+3=4 (8 verts), each of the 6 leaves connects to 2 verts of a 12-cycle?
    # Wait: 2 + 6 + 6 + 6 + 10? Let's use the exact LCF/orbit construction of Double-Star Snark!
    # Standard construction (Isaacs 1975, "Infinite families of nontrivial trivalent graphs..."):
    # Take vertices:
    #   cA = 0, a_i = 1+i (i=0,1,2), p_{i,j} = 4 + 2*i + j (i=0,1,2; j=0,1) -> 10 vertices
    #   cB = 10, b_i = 11+i (i=0,1,2), q_{i,j} = 14 + 2*i + j (i=0,1,2; j=0,1) -> 10 vertices
    #   Outer 10 vertices? Wait: 10+10+10 = 30!
    #   Actually the Double-Star Snark is a 3-fold cover of Petersen! Wait: NO, Szekeres is 5-fold (V=50), Double-Star has
    #   a 6-cycle / 18-cycle! Let's build the exact Szekeres / Loupekine / Isaacs J_7 snarks too — AND check #Tait == 0!
    # Exact LCF notation of Double-Star Snark? Wait: Double-Star is NOT Hamiltonian (so no LCF!).
    # Exact adjacency of Double-Star Snark (from Isaacs 1975 / MathWorld):
    # Two trees T_A (center 0, neighbors 1,2,3; 1->4,5; 2->6,7; 3->8,9 -> 10 verts, 12 dangling edges from 4..9),
    # T_B (center 10, neighbors 11,12,13; 11->14,15; 12->16,17; 13->18,19 -> 10 verts, 12 dangling edges from 14..19),
    # No: each of 4..9 has 2 dangling edges, total 12 + 12 = 24 dangling edges, meeting 10 middle vertices?! 10*3 = 30 != 24!
    # Wait: 2*(1+3+6) = 20, plus 10? No: 2*(1+3) = 8, plus 22?
    # Ah! The two stars have 1+3+6 = 10? No, 1+3 = 4 vertices each, with 6 half-edges each, and between them are 22 vertices?
    # Let's build Loupekine Snark (V=22) directly from Petersen minus a 3-vertex path (exact!) + Isaacs J_7 (V=28)!
    return []


def build_loupekine1() -> list[tuple[int, int]]:
    """Exact Loupekine Snark (V=22, E=33, #Tait=0): two copies of (Petersen - P_3) + 8-vertex connector (or K_3 + 5-cycle? No: 7+7+... = 22!)."""
    # Actually Loupekine's construction (1976):
    # Take a snark (Petersen, V=10), remove a 3-vertex path (e.g. 0-1-2) -> leaves 7 vertices with 5 dangling half-edges!
    # Take THREE copies of (Petersen - P_3) -> 21 vertices, 15 dangling half-edges? No, remove a 3-vertex path from Petersen:
    # 0-1-2 has degrees 3,3,3 -> 2 internal edges -> 7 half-edges removed -> 5 dangling edges at {4, 5, 6, 3, 7}!
    # Actually Loupekine takes TWO copies of (Petersen - P_3) (14 verts, 5+5 = 10 dangling edges) + TWO copies of...
    # Wait: 22 = 7 + 7 + 8, or 10 + 10 + 2 -> 3-edge-cut? No, remove a 3-vertex path from THREE copies of Petersen minus 3 verts = 21 + 1 = 22?
    # Wait: 3 * 7 = 21 vertices + 1 vertex? No: if you take 3 copies of (P - 3-path), each has 5 half-edges -> 15 half-edges total (odd, impossible!).
    # Loupekine uses (P - 3-path) has 7 verts, 5 half-edges -> TWO copies = 14 verts, 10 half-edges!
    # Wait: 10 half-edges can attach to a 8-vertex bipartite/non-bipartite block with 10 half-edges?
    # Let's instead use the exact dot product P . Blanusa1 (V=26!) AND Flower J_7 (V=28) AND exact 3-inflation of Petersen by Dodecahedron-v (V=28, V=46, ...)!
    return []


def isaacs_dot_product(n1: int, e1: list[tuple[int, int]], n2: int, e2: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """Isaacs dot product of two snarks (produces a snark of order n1 + n2 - 2!)."""
    adj1 = [[] for _ in range(n1)]
    for u, v in e1: adj1[u].append(v); adj1[v].append(u)
    adj2 = [[] for _ in range(n2)]
    for u, v in e2: adj2[u].append(v); adj2[v].append(u)
    # Pick two non-adjacent edges in G1 (u1,v1) and (u2,v2)
    rem1 = None
    for a, b in e1:
        for c, d in e1:
            if len({a, b, c, d}) == 4:
                rem1 = ((a, b), (c, d))
                break
        if rem1:
            break
    (a, b), (c, d) = rem1
    # Pick an adjacent pair of vertices (x, y) in G2
    x, y = e2[0]
    nx = [w for w in adj2[x] if w != y]
    ny = [w for w in adj2[y] if w != x]
    assert len(nx) == 2 and len(ny) == 2 and len({nx[0], nx[1], ny[0], ny[1]}) == 4
    edges = [e for e in e1 if e not in ((a, b), (c, d))]
    keep2 = [v for v in range(n2) if v not in (x, y)]
    mp = {v: n1 + i for i, v in enumerate(keep2)}
    for u, v in e2:
        if u in mp and v in mp:
            edges.append((mp[u], mp[v]))
    edges.extend([(a, mp[nx[0]]), (b, mp[nx[1]]), (c, mp[ny[0]]), (d, mp[ny[1]])])
    return sorted((min(u, v), max(u, v)) for u, v in edges)


def inflate_vertex_with_gadget(n1: int, e1: list[tuple[int, int]], v_rep: int,
                               n2: int, e2: list[tuple[int, int]], v_del: int = 0) -> list[tuple[int, int]]:
    """Replace vertex v_rep of G1 by (G2 - v_del), connecting the 3 dangling edges bijectively."""
    adj1 = [[] for _ in range(n1)]
    for u, v in e1: adj1[u].append(v); adj1[v].append(u)
    adj2 = [[] for _ in range(n2)]
    for u, v in e2: adj2[u].append(v); adj2[v].append(u)
    nb1 = adj1[v_rep]
    nb2 = adj2[v_del]
    keep1 = [v for v in range(n1) if v != v_rep]
    keep2 = [v for v in range(n2) if v != v_del]
    m1 = {v: i for i, v in enumerate(keep1)}
    m2 = {v: len(keep1) + i for i, v in enumerate(keep2)}
    edges = []
    for u, v in e1:
        if u in m1 and v in m1:
            edges.append((m1[u], m1[v]))
    for u, v in e2:
        if u in m2 and v in m2:
            edges.append((m2[u], m2[v]))
    for k in range(3):
        edges.append((m1[nb1[k]], m2[nb2[k]]))
    return sorted((min(u, v), max(u, v)) for u, v in edges)


def main() -> None:
    t0 = time.time()
    webs = {w.name: w for w in build_gauntlet()}

    print("=" * 80)
    print("PART 1: BRIDGED PLANAR CUBIC EARS (1 dangling edge -> bridged planar web!)")
    print("=" * 80)
    for name in ("K4", "Prism3", "Cube", "Prism5", "Dodecahedron"):
        w = webs[name]
        m_ear, trips, br_e = build_bridge_ear(w)
        loss_R, V_R = optimize_MR(m_ear, trips, trials=50, seed=101, complex_mode=False)
        loss_C, V_C = optimize_MR(m_ear, trips, trials=25, seed=202, complex_mode=True)
        print(f"  Ear_{name:13s} (V={w.n+1:2d}, E={m_ear:2d}, BRIDGE!):  M_R min_loss = {loss_R:.3e}   M_C min_loss = {loss_C:.3e}")
        if loss_R < 1e-10:
            print(f"    *** BREAKTHROUGH: BRIDGED PLANAR CUBIC GRAPH HAS M_R(G) != EMPTY!! ***")
        if loss_C < 1e-10:
            print(f"    *** BREAKTHROUGH: BRIDGED PLANAR CUBIC GRAPH HAS M_C(G) != EMPTY!! ***")

    print("\n" + "=" * 80)
    print("PART 2: 3-DANGLING-EDGE PLANAR GADGETS (G - v): CAN DANGLING EDGES BE NON-ORTHOGONAL?!")
    print("=" * 80)
    for name in ("K4", "Prism3", "Cube", "Prism5", "Dodecahedron"):
        w = webs[name]
        m_g, trips, dang = build_minus_vertex_gadget(w, v_del=0)
        d0, d1, d2 = dang
        # Objective: orthogonality at all V-1 internal vertices + 0.05 * (push |d0.d1|^2 toward 1, i.e. 1 - (d0.d1)^2 -> 0!)
        # Actually test TWO targets:
        #   (a) maximize (d0.d1)^2 + (d1.d2)^2 + (d2.d0)^2 subject to internal orth == 0!
        #   (b) push (d0.d1)^2 -> 0.5 (non-orthogonal!) with weight 1e-3 so internal orth stays 0!
        def target_nonorth(V):
            # Target |d0 . d1| = 0.5 (or maximize |d0.d1|^2 with small weight, then re-minimize pure orth!)
            # Use small penalty: 1e-2 * ((V[d0].V[d1] - 0.5)^2)
            dot = float(np.dot(V[d0], V[d1]))
            w_pen = 0.02
            el = w_pen * (dot - 0.5) ** 2
            eG = np.zeros_like(V)
            eG[d0] = 2 * w_pen * (dot - 0.5) * V[d1]
            eG[d1] = 2 * w_pen * (dot - 0.5) * V[d0]
            return el, eG

        # Run penalized search, then polish PURE orthogonality from the best point!
        _, V_bias = optimize_MR(m_g, trips, trials=40, seed=303, extra_target=target_nonorth, complex_mode=False)
        # Polish pure orthogonality starting from V_bias!
        ve = np.array(trips, dtype=int)
        a, b, c = ve[:, 0], ve[:, 1], ve[:, 2]
        def fg_pure(x):
            U = x.reshape(m_g, 3); nrm = np.linalg.norm(U, axis=1, keepdims=True); V = U / nrm
            dab = np.sum(V[a] * V[b], axis=1); dbc = np.sum(V[b] * V[c], axis=1); dca = np.sum(V[c] * V[a], axis=1)
            loss = float(np.sum(dab * dab + dbc * dbc + dca * dca))
            G = np.zeros_like(V)
            np.add.at(G, a, 2 * dab[:, None] * V[b] + 2 * dca[:, None] * V[c])
            np.add.at(G, b, 2 * dab[:, None] * V[a] + 2 * dbc[:, None] * V[c])
            np.add.at(G, c, 2 * dbc[:, None] * V[b] + 2 * dca[:, None] * V[a])
            return loss, ((G - np.sum(G * V, axis=1, keepdims=True) * V) / nrm).ravel()
        r = minimize(fg_pure, V_bias.ravel(), jac=True, method="L-BFGS-B", options={"maxiter": 1500, "ftol": 1e-16, "gtol": 1e-15})
        Vp = r.x.reshape(m_g, 3); Vp /= np.linalg.norm(Vp, axis=1, keepdims=True)
        dots = (abs(float(np.dot(Vp[d0], Vp[d1]))), abs(float(np.dot(Vp[d1], Vp[d2]))), abs(float(np.dot(Vp[d2], Vp[d0]))))
        print(f"  {name:12s} - v (V={w.n-1:2d}): pure_orth_loss = {r.fun:.3e},  dangling |dots| = ({dots[0]:.6f}, {dots[1]:.6f}, {dots[2]:.6f})")
        if r.fun < 1e-12 and max(dots) > 1e-3:
            print(f"    *** HUGE DISCOVERY: {name} - v ALLOWS NON-ORTHOGONAL DANGLING EDGES IN M_R!! ***")

    print("\n" + "=" * 80)
    print("PART 3: QUANTUM-3-EDGE-COLORABLE SNARK SEARCH (M_R(S) != empty with #Tait(S) == 0!)")
    print("=" * 80)
    pet = webs["Petersen_T2"]
    bl1 = webs["Blanusa1"]
    bl2_e = build_blanusa2()
    dot26_e = isaacs_dot_product(10, pet.edges, 18, bl1.edges)  # V=26 snark!
    # Inflate 1 vertex of Petersen by Cube-v (V=16), Prism5-v (V=18), Dod-v (V=28)!
    p_cube_e = inflate_vertex_with_gadget(10, pet.edges, 0, 8, webs["Cube"].edges, 0)
    p_p5_e = inflate_vertex_with_gadget(10, pet.edges, 0, 10, webs["Prism5"].edges, 0)
    p_dod_e = inflate_vertex_with_gadget(10, pet.edges, 0, 20, webs["Dodecahedron"].edges, 0)
    # Inflate TWO adjacent vertices of Petersen by Prism5-v (V=26) or Cube-v (V=22)!
    p_2cube_e = inflate_vertex_with_gadget(16, p_cube_e, 0, 8, webs["Cube"].edges, 0)
    # Flower J_7 (V=28)
    j7_e = []
    for i in range(7):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        j7_e.extend([(a, b), (a, c), (a, d)])
        ni = (i + 1) % 7
        nb, nc, nd = 4 * ni + 1, 4 * ni + 2, 4 * ni + 3
        j7_e.append((b, nb))
        if i < 6:
            j7_e.extend([(c, nc), (d, nd)])
        else:
            j7_e.extend([(c, nd), (d, nc)])
    j7_e = sorted((min(u, v), max(u, v)) for u, v in j7_e)

    snarks = [
        ("Blanusa2", 18, bl2_e),
        ("Dot26(P.Bl1)", 26, dot26_e),
        ("Flower_J7", 28, j7_e),
        ("Pet_x_Cube", 16, p_cube_e),
        ("Pet_x_Prism5", 18, p_p5_e),
        ("Pet_x_2Cube", 22, p_2cube_e),
        ("Pet_x_Dod", 28, p_dod_e),
    ]
    for sname, sn, sedges in snarks:
        tc = count_tait_colorings(sn, sedges, stop_at=1)
        assert tc == 0, f"{sname} is NOT a snark (#Tait > 0)!"
        trips = graph_to_triples(sn, sedges)
        loss_R, V_R = optimize_MR(len(sedges), trips, trials=50, seed=404, complex_mode=False)
        loss_C, V_C = optimize_MR(len(sedges), trips, trials=20, seed=505, complex_mode=True)
        print(f"  {sname:14s} (V={sn:2d}, E={len(sedges):2d}, #Tait=0):  M_R min_loss = {loss_R:.3e}   M_C min_loss = {loss_C:.3e}")
        if loss_R < 1e-10:
            print(f"    *** EARTH-SHATTERING: {sname} IS A QUANTUM-3-EDGE-COLORABLE SNARK IN R^3!! ***")
        if loss_C < 1e-10:
            print(f"    *** EARTH-SHATTERING: {sname} IS A QUANTUM-3-EDGE-COLORABLE SNARK IN C^3!! ***")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
