#!/usr/bin/env python3
"""
The Fan-Baffled Barrel & Exact Lazy-Cut MILP Adversary (Testing the Deep-Thought Construction!):

Tests the exact adversarial mechanism designed to block pole-to-pole strip tunneling:
  1. **Exact Triangle Propagation Law**:
     For any NMT 2-coloring `c : V -> {0, 1}` (monochromatic edges = M) and binary flip indicator
     `s in {0, 1}^V` (`c' = c ^ s`), `c'` has NO monochromatic triangles IFF on every triangle
     `(x, y, z)` with `c(x) == c(y) != c(z)`:
         `s_x == s_y  ==>  s_z == s_x`   (linearized as Two Linear Inequalities:
           `s_x + s_y - s_z <= 1`  AND  `-s_x - s_y + s_z <= 0`, i.e., `s_z <= s_x + s_y` and `s_z >= s_x + s_y - 1`!!)
     WAIT A SECOND — STARE AT THOSE TWO LINEAR INEQUALITIES:
         `s_x + s_y - 1 <= s_z <= s_x + s_y` !!
       - If `s_x = s_y = 0`: `-1 <= s_z <= 0  ==>  s_z = 0`!
       - If `s_x = s_y = 1`: ` 1 <= s_z <= 2  ==>  s_z = 1`!
       - If `{s_x, s_y} = {0, 1}`: `0 <= s_z <= 1` (`s_z` is 100% FREE in `{0, 1}`!)!
     **EVERY SINGLE VALID NMT FLIP `s in {0, 1}^V` IS AN EXACT 2-INEQUALITY-PER-FACE POLYTOPE!!**

  2. **Fan-Baffled Barrels & Cyclic 4-Cut Gadgets**:
     Constructs barrels with concentric monochromatic rings `R_0 .. R_{L-1}` between two polar caps,
     where middle rings have **high-degree fan vertices** (apex of 3 or 4 consecutive ring edges!),
     plus **non-planar K_{3,3}** and **degree-4 planar triangulations**, and solves the **EXACT**
     problem over ALL `2^V` valid NMT flips `s` (and single-cycle connected/co-connected `s`)!
"""
from __future__ import annotations

from collections import Counter, deque
import random
import time
import numpy as np
from scipy.optimize import LinearConstraint, milp

import heawood_f3_explorer as hf
import track2_petersen_even_2factor_repair as t2
import strict_lyapunov_potential_test as slp
import step5_adversarial_falsifier as s5a


def build_fan_baffled_barrel(n_rings: int, ring_len: int = 6, baffle_shifts: list[int] | None = None):
    """
    Builds a planar triangulation `FanBarrel(n_rings, ring_len)` on S^2:
      - Pole 0 (connected to R_0), Pole 1 (connected to R_{n_rings-1})
      - Concentric rings R_0 .. R_{n_rings-1}, each a cycle of length `ring_len`!
      - Between R_r and R_{r+1}: instead of uniform hexagons (where each vertex of R_{r+1} is apex
        of 1 edge of R_r), we create **FAN BAFFLES** where one vertex `R_{r+1}[sh]` is the shared
        apex of `ring_len - 2` (or `3` or `4`!) CONSECUTIVE edges of `R_r`!!
      - Note: To keep ALL vertex degrees >= 5 (4-connected, min-deg 5!), use `ring_len >= 5` and
        choose fan widths carefully so every vertex has degree >= 5!
    Wait: let's check degrees between R_r and R_{r+1} (each a cycle of length K = 6 or 7):
      Every vertex `v in R_r` ALREADY has 2 neighbors inside `R_r`!
      To have `deg_T(v) >= 5`, `v` only needs `>= 3` neighbors in `R_{r-1} U R_{r+1}` (e.g. `>= 1` above
      and `>= 2` below, or `>= 2` above and `>= 1` below — wait: in ANY triangulation of the annulus
      between two K-cycles `R_r` and `R_{r+1}`, there are `2*K` triangles and `2*K` cross-edges!
      In ANY triangulation of the annulus between two K-cycles, EVERY vertex has `>= 1` cross-edge to
      the other ring! If a vertex gets ONLY `1` cross-edge above AND `1` cross-edge below, its total
      degree is `2 + 1 + 1 = 4`!!
      SO TO KEEP MIN-DEGREE >= 5, ANY VERTEX THAT GETS ONLY `1` CROSS-EDGE FROM BELOW MUST GET `>= 2`
      CROSS-EDGES ABOVE!!).
    Let's enforce `min_deg >= 5` explicitly by alternating which vertices are fan-hubs (`>= 3` cross-edges
    on one side, `1` on the other -> deg `2 + 3 + 1 = 6`!) vs non-hubs (`1` on the hub side, `>= 2` on
    the non-hub side -> deg `2 + 1 + 2 = 5`!!)!
    CHECK THAT ARITHMETIC FOR `K = 5` (`ring_len = 5`):
      - Between `R_r` and `R_{r+1}`, total cross-edges = `2*5 = 10`!
      - Suppose in annulus `r` (even `r`), TWO vertices of `R_{r+1}` get `3` cross-edges each (each is the
        shared apex of `2` consecutive edges of `R_r`!) and THREE vertices get `1` or `2` (`3 + 3 + 2 + 1 + 1 = 10`!):
        Even better: give ONE vertex of `R_{r+1}` `4` cross-edges (shared apex of **3 CONSECUTIVE EDGES**
        of `R_r`!!) and the other 4 vertices of `R_{r+1}` get `[2, 2, 1, 1]`? Wait: `4 + 2 + 2 + 1 + 1 = 10`!
        Check degrees on `R_r` for that exact `[4, 2, 2, 1, 1]` triangulation of the 5-annulus!
    """
    # General planar annulus triangulator between two K-cycles `A[0..K-1]` and `B[0..K-1]`:
    # A triangulation of the K-annulus is simply a closed walk of length `2*K` on the torus grid `(i, j)`
    # taking `K` steps `(i+1, j)` (advancing on A, so B[j] is the apex of edge A[i]-A[i+1]!) and
    # `K` steps `(i, j+1)` (advancing on B, so A[i] is the apex of edge B[j]-B[j+1]!)!
    # WHAT A CLEAN COMBINATORIAL PARAMETRIZATION!!
    # Let `a_runs[j]` >= 0 (`sum_{j=0}^{K-1} a_runs[j] == K`) be the number of consecutive edges of `A`
    # whose shared apex is `B[j]`!
    # Then:
    #   - `B[j]` gets `a_runs[j] + 1` cross-edges in this annulus!
    #   - And if `a_runs[j] >= 3`, `B[j]` is the SHARED APEX OF `>= 3` CONSECUTIVE EDGES OF `A`!!
    K = ring_len
    V = 2 + n_rings * K
    R = [[2 + r * K + i for i in range(K)] for r in range(n_rings)]
    faces = []
    # Caps at Pole 0 and Pole 1
    for i in range(K):
        faces.append((0, R[0][i], R[0][(i + 1) % K]))
        faces.append((1, R[-1][i], R[-1][(i + 1) % K]))

    rng = random.Random(12345 if baffle_shifts is None else sum(baffle_shifts))
    for r in range(n_rings - 1):
        # Choose `a_runs` of length K summing to K with a strong `>= 3` fan!
        # Alternate fan direction: on even `r`, `B = R[r+1]` has a `3`-edge fan (`a_runs = [3, 1, 1, 0, 0, 1]` for K=6);
        # on odd `r`, flip roles so `A = R[r]` has the fan (`a_runs = [0, 3, 0, 1, 1, 1]` rotated) to keep min-deg >= 5!
        sh = (baffle_shifts[r] if baffle_shifts and r < len(baffle_shifts) else (2 * r + 1)) % K
        if K == 5:
            base_runs = [3, 1, 1, 0, 0] if r % 2 == 0 else [0, 0, 3, 1, 1]
        else:
            base_runs = [3, 1, 1, 1] + [0] * (K - 4)
        a_runs = base_runs[sh:] + base_runs[:sh]
        assert sum(a_runs) == K

        i_a = 0
        for j_b in range(K):
            # B[j_b] is apex of `a_runs[j_b]` consecutive edges of A
            for _ in range(a_runs[j_b]):
                faces.append((R[r][i_a % K], R[r][(i_a + 1) % K], R[r + 1][j_b]))
                i_a += 1
            # Advance j_b -> j_b + 1 with apex A[i_a % K]
            faces.append((R[r][i_a % K], R[r + 1][j_b], R[r + 1][(j_b + 1) % K]))

    T = hf.triang_from_faces(V, faces, f"FanBarrel_L{n_rings}_K{K}")
    return T, R


def enumerate_all_valid_nmt_flips_exact(T, col: list[int]):
    """
    Uses exact branch-and-bound / MILP (`s_x + s_y - 1 <= s_z <= s_x + s_y` on every triangle!)
    with `s[0] = 0` (breaking `s <-> 1-s` global swap symmetry!) to enumerate **EVERY SINGLE**
    non-trivial NMT-preserving vertex subset `S = {v : s[v] == 1}`!
    Then checks for EACH valid `S`:
      - Whether `S` and `V \\ S` are BOTH connected in `T` (so `M ^ M'` is a SINGLE alternating cycle `A`!!),
      - And computes exact `Phi(M')` and `n_odd(M')`!
    """
    V = T["V"]
    # Build exact propagation rules from triangles:
    # Each triangle `(a, b, d)` has unique monochromatic edge `(x, y)` with `col[x] == col[y] != col[z]`!
    tri_rules = []
    for a, b, d in T["faces"]:
        if col[a] == col[b]:
            tri_rules.append((a, b, d))
        elif col[b] == col[d]:
            tri_rules.append((b, d, a))
        else:
            assert col[a] == col[d]
            tri_rules.append((a, d, b))

    # Build implication index: when `(x, y)` both get assigned `val`, `z` is FORCED to `val`!
    # Also when `z` is assigned `val` and `x` is assigned `1 - val`, `y` is FORCED to `val` (`not (s_x == s_y == 1-val)`)!
    v_tris = [[] for _ in range(V)]
    for ri, (x, y, z) in enumerate(tri_rules):
        v_tris[x].append(ri); v_tris[y].append(ri); v_tris[z].append(ri)

    valid_S = []
    assign = [-1] * V
    assign[0] = 0  # gauge-fix vertex 0 = unflipped!

    def propagate_and_bt(trail_start_v: int | None):
        # Unit propagation queue!
        changed = []
        q = deque([0] if trail_start_v is None else [trail_start_v])
        while q:
            u = q.popleft()
            for ri in v_tris[u]:
                x, y, z = tri_rules[ri]
                sx, sy, sz = assign[x], assign[y], assign[z]
                # Constraint: cannot have sx == sy != sz when all 3 assigned!
                if sx != -1 and sy != -1 and sx == sy:
                    if sz == -1:
                        assign[z] = sx; changed.append(z); q.append(z)
                    elif sz != sx:
                        for cv in changed: assign[cv] = -1
                        return
                elif sz != -1 and sx != -1 and sx != sz:
                    # If sy were == sx, then sx == sy != sz (contradiction!), so sy MUST == sz!
                    if sy == -1:
                        assign[y] = sz; changed.append(y); q.append(y)
                    elif sy != sz:
                        for cv in changed: assign[cv] = -1
                        return
                elif sz != -1 and sy != -1 and sy != sz:
                    if sx == -1:
                        assign[x] = sz; changed.append(x); q.append(x)
                    elif sx != sz:
                        for cv in changed: assign[cv] = -1
                        return

        # Pick next unassigned vertex with highest triangle degree!
        nxt_v = -1
        best_deg = -1
        for v in range(V):
            if assign[v] == -1:
                if len(v_tris[v]) > best_deg:
                    best_deg = len(v_tris[v]); nxt_v = v
        if nxt_v == -1:
            S = [v for v in range(V) if assign[v] == 1]
            if S:  # exclude trivial S = empty!
                valid_S.append(S)
            for cv in changed: assign[cv] = -1
            return

        for val in (0, 1):
            assign[nxt_v] = val
            propagate_and_bt(nxt_v)
            assign[nxt_v] = -1

        for cv in changed:
            assign[cv] = -1

    propagate_and_bt(None)
    return valid_S


def is_single_cycle_flip(T, S_list: list[int], col: list[int], dual_adj, ef_map):
    """Checks if `M(col) ^ M(col ^ 1_S)` is a SINGLE alternating cycle (connected & co-connected cut)!"""
    S = set(S_list)
    # Cut edges of S in T ARE the symmetric difference `M ^ M'`?
    # WAIT: check! `e = (u, w)` is in `M` iff `col[u] == col[w]`; in `M'` iff `col'[u] == col'[w]`.
    # `col'[u] == col'[w]` differs from `col[u] == col[w]` IFF `(u in S) != (w in S)` — YES,
    # `M ^ M'` IS 100% IDENTICAL TO THE PRIMAL EDGE CUT `delta_T(S)`!!
    cut_dual_edges = [ef_map[(min(u, w), max(u, w))] for (u, w) in T["edges"] if (u in S) != (w in S)]
    if not cut_dual_edges:
        return False, 0
    # In cubic dual, `cut_dual_edges` is a disjoint union of even alternating cycles; it is a
    # SINGLE simple cycle iff every touched dual vertex has degree 2 in `cut_dual_edges` AND it is connected!
    d_sub = {}
    for f0, f1 in cut_dual_edges:
        d_sub.setdefault(f0, []).append(f1)
        d_sub.setdefault(f1, []).append(f0)
    if any(len(nbs) != 2 for nbs in d_sub.values()):
        return False, len(cut_dual_edges)
    start = next(iter(d_sub))
    vis = {start}; q = deque([start])
    while q:
        c = q.popleft()
        for nb in d_sub[c]:
            if nb not in vis: vis.add(nb); q.append(nb)
    return (len(vis) == len(d_sub)), len(cut_dual_edges)


def pm_from_col(T, col: list[int], ef_map: dict) -> dict[int, int]:
    pm = {}
    for u, w in T["edges"]:
        if col[u] == col[w]:
            f0, f1 = ef_map[(u, w)]
            pm[f0] = f1; pm[f1] = f0
    return pm


def main():
    t0 = time.time()
    print("=== EXACT COMPLETE `2^V` NMT-PROPAGATION FALSIFIER ON FAN-BAFFLED BARRELS ===\n")
    for L in (4, 6, 8):
        for K in (5, 6):
            for trial_sh in range(4):
                shifts = [(3 * r + trial_sh) % K for r in range(L)]
                T, R = build_fan_baffled_barrel(L, K, shifts)
                degs = Counter(len(s) for s in T["adj"])
                ef_map = {}
                for fi, (a, b, c) in enumerate(T["faces"]):
                    for p, q in ((a, b), (b, c), (a, c)):
                        ef_map.setdefault((min(p, q), max(p, q)), []).append(fi)
                n, _, dadj = t2.build_cubic_dual_graph(T)

                # Construct the EXACT concentric-ring coloring from the deep thoughts:
                # Pole 0 = color 0, Ring R_r = color (r + 1) % 2, Pole 1 = color (L + 1) % 2!
                # Check: EVERY ring R_r is monochromatic (`K` edges in M!), and EVERY triangle between
                # R_r and R_{r+1} has 2 vertices on one ring and 1 on the other (`col` differs -> ZERO mono triangles!!)!
                col0 = [0] * T["V"]
                col0[0] = 0
                for r in range(L):
                    for v in R[r]:
                        col0[v] = (r + 1) % 2
                col0[1] = (L + 1) % 2
                assert all(not (col0[a] == col0[b] == col0[c]) for (a, b, c) in T["faces"])

                pm0 = pm_from_col(T, col0, ef_map)
                phi0, cycs0, _ = slp.lex_potential(n, dadj, pm0)
                if phi0[0] == 0:
                    continue  # for even K, concentric rings already give an all-even 2-factor!

                # Enumerate **100% OF ALL VALID NMT FLIPS** in `{0, 1}^V` via exact unit-propagation B&B!
                all_S = enumerate_all_valid_nmt_flips_exact(T, col0)
                single_cyc_count = 0
                nodd_drops = []
                phi_drops = []
                for S in all_S:
                    ok_1cyc, alen = is_single_cycle_flip(T, S, col0, dadj, ef_map)
                    if not ok_1cyc:
                        continue
                    single_cyc_count += 1
                    col2 = [1 - col0[v] if v in set(S) else col0[v] for v in range(T["V"])]
                    pm2 = pm_from_col(T, col2, ef_map)
                    phi2, _, _ = slp.lex_potential(n, dadj, pm2)
                    if phi2[0] < phi0[0]:
                        nodd_drops.append((alen, len(S), phi2))
                    if phi2 < phi0:
                        phi_drops.append((alen, len(S), phi2))

                if trial_sh == 0 or not nodd_drops or not phi_drops:
                    print(f"  • FanBarrel(L={L}, K={K}, sh={trial_sh}) min_deg={min(degs)} degs={dict(sorted(degs.items()))}:")
                    print(f"      init Phi={phi0} (cycs={[len(c) for c in cycs0]}) | Total valid NMT flips={len(all_S)}, Single-cycle={single_cyc_count}")
                    print(f"      1-step n_odd drops = {len(nodd_drops)} (best={min(nodd_drops)[:3] if nodd_drops else 'NONE!!'}) | "
                          f"1-step Phi drops = {len(phi_drops)} (best={min(phi_drops)[:3] if phi_drops else 'NONE!!'})")
                    if not phi_drops:
                        print("      *** COUNTEREXAMPLE TO STEP 5 FOUND ON FAN-BAFFLED BARREL!! ***")

    print(f"\nCompleted exact 2^V propagation sweep in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
