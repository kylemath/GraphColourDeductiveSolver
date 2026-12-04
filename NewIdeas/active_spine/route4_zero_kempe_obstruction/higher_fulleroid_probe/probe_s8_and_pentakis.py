#!/usr/bin/env python3
"""
Probe 3:
1. Extract exact integer Farkas certificate for S_8 (the 4-rung pure-degree-5 antiprism strip,
   r=6, m=8, all interior degrees 5) and double-check that S_8 has NO nontrivial 5-cuts (valid I6C patch!).
2. Check whether Pentakis32 (5^12 6^20, fullerene dual) has a Zero-Kempe D-reducible disk (r <= 9)!
3. Check whether a 3-fold symmetric pure-deg-5 tile T_9 (9 deg-5 vertices per icosahedron face ->
   G192 = I_h(5, 20)-fulleroid dual, hub degree 20!) exists without nontrivial 5-cuts, AND if so,
   whether T_9 is Zero-Kempe obstructed or Zero-Kempe D-reducible!
"""

import json
import numpy as np
from fractions import Fraction
from collections import deque
from probe_zero_kempe_ceiling import test_zero_kempe, get_ring_basis, compute_s0_mask
from probe_antiprism_infinity import make_antiprism_cap
from probe_spheres_and_belts import load_sphere, extract_disk


def verify_s8_exact_int():
    print("=== 1. EXACT INTEGER ZERO-KEMPE FARKAS CERTIFICATE FOR S_8 (r=6, m=8, [5^8]) ===")
    N, adj, cyc, degs, faces = make_antiprism_cap(12)
    a = lambda i: 2 + (i % 12)
    b = lambda i: 2 + 12 + (i % 12)
    I = {a(i) for i in range(4)} | {b(i) for i in range(4)}
    r, m, ra, ia, rho = extract_disk(adj, cyc, I)
    cols, parts, P = get_ring_basis(r)
    s0 = compute_s0_mask(r, m, ra, ia, cols)
    from scipy.optimize import linprog
    n_c = len(cols)
    # Find small integer Farkas cert by minimizing L1 norm of w with w[bad] >= 1
    # variables: w_pos (n_c), w_neg (n_c), w = w_pos - w_neg
    c = np.ones(2 * n_c)
    A_eq = np.hstack([P.T, -P.T])
    b_eq = np.zeros(P.shape[1])
    bounds = []
    for i in range(n_c):
        bounds.append((1.0, None) if not s0[i] else (0.0, None))
    for i in range(n_c):
        bounds.append((0.0, 0.0) if not s0[i] else (0.0, None))
    res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    w = res.x[:n_c] - res.x[n_c:]
    # Round to exact fractions with denominator <= 100
    fracs = [Fraction(float(x)).limit_denominator(1000) for x in w]
    lcm = 1
    for fr in fracs:
        lcm = np.lcm(lcm, fr.denominator)
    w_int = [int(fr * lcm) for fr in fracs]
    # Exact integer check!
    P_int = P.astype(int)
    ortho_err = np.max(np.abs(P_int.T @ np.array(w_int, dtype=int)))
    min_bad = min(w_int[i] for i in range(n_c) if not s0[i])
    print(f"  S_8: r={r}, m={m}, |S0|={int(s0.sum())}/{n_c}, bad={n_c-int(s0.sum())}")
    print(f"  EXACT INTEGER CHECK: P_6^T w_int max|err| = {ortho_err}, min(w_bad) = {min_bad}, max|w| = {max(abs(x) for x in w_int)}")
    print(f"  w_int = {w_int}")
    print(f"  ring_adj = {ra}")
    print(f"  int_adj  = {ia}")


def check_pentakis32():
    print("\n=== 2. SCANNING PENTAKIS32 (5^12 6^20, BIRKHOFF-FREE FULLERENE DUAL) FOR ZERO-KEMPE DISKS ===")
    n, adj, cyc, degs = load_sphere("Pentakis32")
    # Try disks centered at a degree-5 vertex (v=0) and a degree-6 vertex (v=12)
    seeds = [0, 12]
    tested = set()
    zk_hits = []
    obs = 0
    for s in seeds:
        seen = {frozenset([s])}
        q = deque([frozenset([s])])
        while q:
            I = q.popleft()
            res = extract_disk(adj, cyc, I)
            if res is not None:
                r, m, ra, ia, rho = res
                if r <= 8 and m >= 2:
                    key = (r, m, tuple(sorted(degs[v] for v in I)), tuple(sorted(len(ra[i]) for i in range(m))))
                    if key not in tested:
                        tested.add(key)
                        is_zk, n_s0, n_bad, info = test_zero_kempe(r, m, ra, ia)
                        if is_zk:
                            zk_hits.append((r, m, sorted(degs[v] for v in I), n_s0, n_bad))
                            print(f"  [Pentakis32 ZK HIT!!] r={r} m={m} degs={sorted(degs[v] for v in I)} S0={n_s0}/{n_s0+n_bad} -> {info}")
                        else:
                            obs += 1
            if len(I) < 8:
                nbrs = set()
                for u in I:
                    for w in adj[u]:
                        if w not in I:
                            nbrs.add(w)
                for w in sorted(nbrs):
                    nxt = I | {w}
                    if nxt not in seen and len(seen) < 1500:
                        seen.add(nxt)
                        q.append(nxt)
    print(f"  -> Pentakis32 (r<=8, m<=8): {len(tested)} distinct disks tested: {len(zk_hits)} ZK HITS, {obs} OBSTRUCTED")


def test_g192_candidates():
    """
    Construct a G192 = I_h(5, 20)-fulleroid dual (5^180 20^12) directly!
    Wait: how can 9 deg-5 vertices sit inside an icosahedral face (A, B, C) with 3-fold symmetry
    such that every vertex has degree 5 AND every vertex touches at least one hub (A, B, or C)?
    WAIT A SECOND!
    Count the hub-spokes inside one icosahedral face (A, B, C) for c = 4 (hub degree 5*4 = 20):
    Each of A, B, C gets 4 spokes inside face (A, B, C) => 3 * 4 = 12 hub-spokes total inside ONE face!
    Wait: in G132 (c = 3), there are 9 hub-spokes per face:
      3 inner vertices (sA, sB, sC) each get 1 hub-spoke (3),
      3 bridge vertices (wAB, wBC, wCA) each get 2 hub-spokes (6) => 3 + 6 = 9!
    In G192 (c = 4), there are 9 interior deg-5 vertices per face and 12 hub-spokes per face!
    Every interior vertex MUST have >= 1 hub-spoke (by our Lemma 1!).
    Wait: since there are 9 vertices and 12 hub-spokes:
      Either: 6 vertices get 1 hub-spoke + 3 vertices get 2 hub-spokes (total = 6 + 6 = 12)!
    Let's check the natural 3-fold symmetric way to place 9 vertices in triangle (A, B, C):
      - Along each side AB of the icosahedron, put TWO bridge vertices? Wait:
        Suppose on side AB we have two vertices u_AB (closer to A, touches A only) and v_AB (closer to B, touches B only),
        plus 1 central vertex w_AB touching BOTH A and B? No, if u_AB touches A and v_AB touches B, then w_AB is between them
        and CANNOT touch both A and B without crossing!
      - AHA!! What if on side AB we have ONE vertex w_AB touching BOTH A and B?
        Then along side AB, hub A has edges to: ... w_CA, p_A, s_A, q_A, w_AB?
        Wait: if w_AB touches BOTH A and B, it takes 1 spoke from A and 1 spoke from B.
        Then between w_CA and w_AB around corner A, there are TWO interior vertices (say p_A, q_A) touching A!
        Check count: 3 corners × 2 corner vertices (6 vertices, 1 hub-spoke each) + 3 bridge vertices w_AB, w_BC, w_CA (3 vertices, 2 hub-spokes each) = 9 vertices and 12 hub-spokes!!
        HOLD ON! Let's check the degrees of those 9 vertices inside (A, B, C)!!
        - Let corner A have 2 vertices p_A (left, near w_CA) and q_A (right, near w_AB), BOTH adjacent to A and to each other (triangle (A, p_A, q_A))!
        - Triangles around corner A: (A, w_CA, p_A), (A, p_A, q_A), (A, q_A, w_AB).
        - Now what's left in the middle of the triangle (A, B, C)?!
          A HEXAGON (p_A, q_A, w_AB, p_B, q_B, w_BC, p_C, q_C, w_CA) -> 9-cycle!
          Wait: w_AB ALREADY has neighbors: A, B, q_A, p_B, and its twin w'_AB across edge AB = **5 neighbors DONE!!**
          So w_AB CANNOT have any chord inside the middle!
          Therefore the edge (q_A, p_B) MUST close the triangle (w_AB, q_A, p_B)!!
          Now look at what's left in the middle: the **6-cycle (p_A, q_A, p_B, q_B, p_C, q_C)**!!
          Check current degrees of p_A and q_A:
            p_A has: A, w_CA, q_C, q_A = **4 neighbors!** Needs **1** more neighbor!
            q_A has: A, w_AB, p_B, p_A = **4 neighbors!** Needs **1** more neighbor!
          EVERY ONE of the 6 vertices on the inner 6-cycle needs **EXACTLY 1 MORE NEIGHBOR**!!
          Wait: you can't triangulate a 6-cycle by adding 1 edge to each vertex without adding a central vertex of degree 6 (not 5!) OR chords!
          Wait: a triangulation of a 6-cycle with NO interior vertices adds 3 chords -> total added degree = 6, so on average 1 per vertex, specifically a **central triangle** (q_A, q_B, q_C) adds +2 to q_A, q_B, q_C (making them deg 6!) and +0 to p_A, p_B, p_C (leaving them deg 4)!
          WAIT A SECOND!!
          What if you ADD ONE MORE CENTRAL TRIANGLE OF 3 VERTICES?! No, that's 12 vertices per face (c=5, hub degree 25!), where those 3 central vertices would NOT touch any hub — wait: CAN those 3 central vertices exist without forming a 5-cut?!
          CHECK!!
          Inside the 6-cycle (p_A, q_A, p_B, q_B, p_C, q_C), put a **central triangle (x, y, z)** where:
            x connects to (p_A, q_A, p_B, y, z) -> deg 5? Wait: that gives q_A +1 (deg 5!), p_A +1 (deg 5!), p_B +1...
            Let's check total degrees of the 6-cycle + central triangle (x, y, z):
            Each of x, y, z needs 3 edges to the 6-cycle (total 9 edges), wait: 6 vertices on the 6-cycle only need 6 edges total, NOT 9!
            Let's test symbolically in Python if ANY planar triangulation of the 9-vertex or 12-vertex face patch exists!
    """
    print("\n=== 3. CHECKING POSSIBLE I_h(5, 5c) FACE PATCHES FOR c = 2, 3, 4, 5 ===")
    # Check Euler balance for a 3-fold symmetric face patch inside (A, B, C) with m interior deg-5 vertices
    # and b bridges across each side AB (each bridge connects a vertex in face 1 to its twin in face 2).
    # Wait: across side AB, suppose there are b_AB bridge-vertices touching BOTH A and B? No, at most ONE vertex can touch both A and B (by planarity!).
    # Wait: THAT'S HUGE!!
    # Across side AB, AT MOST ONE vertex (or 2 twins w_AB, w'_AB) can touch both A and B!
    # Wait: if w_AB touches A and B, it separates the rest of the face from side AB!
    # What if NO vertex touches both A and B, and instead we have a strip of edges crossing side AB?!
    # Then EVERY vertex on side AB touches at most 1 hub (either A or B), so to have 12 hub-spokes with 9 vertices,
    # Wait: you can have 3 hubs A, B, C, and along side AB you have a zipper of deg-5 vertices!
    # Wait: a zipper of length k between hub A and hub B IS literally the AntiprismCap strip!
    # Let's test if a 3-fold symmetric face patch with a 2-vertex or 3-vertex zipper across AB works!
    # Suppose across edge AB of the icosahedron, TWO edges cross (say u_A-u'_A near A, v_B-v'_B near B,
    # wait: u_A touches A and u'_A touches A, forming triangle (A, u_A, u'_A), and between u_A and v_B is a face!).
    # Let's check the actual Delgado-Friedrichs & Deza I_h(5, 10), I_h(5, 15), I_h(5, 20) via a clean face-patch test!
    # Wait: what IS T_3 in T72 (c=2, hub deg 10)? Let's print the 3-vertex tile of T72!
    n, adj, cyc, degs = load_sphere("T72")
    hubs = {v for v in range(n) if degs[v] == 10}
    print(f"  T72: {len(hubs)} hubs of deg 10, {n-len(hubs)} vertices of deg 5")
    # Pick a degree-5 vertex and see its neighborhood types
    v0 = next(v for v in range(n) if degs[v] == 5)
    print(f"  T72 deg-5 vertex {v0} has {sum(1 for w in adj[v0] if w in hubs)} hub neighbors and {sum(1 for w in adj[v0] if w not in hubs)} deg-5 neighbors")
    # Check distribution of (#hub neighbors) for all deg-5 vertices in T30, T72, G132
    for nm in ["T30", "T72", "G132"]:
        nn, aa, cc, dd = load_sphere(nm)
        hh = {v for v in range(nn) if dd[v] > 5}
        cnt = {}
        for v in range(nn):
            if dd[v] == 5:
                k = sum(1 for w in aa[v] if w in hh)
                cnt[k] = cnt.get(k, 0) + 1
        print(f"  {nm} (hub deg {max(dd)}): deg-5 vertices by #hub neighbors = {cnt}")


if __name__ == "__main__":
    verify_s8_exact_int()
    check_pentakis32()
    test_g192_candidates()
