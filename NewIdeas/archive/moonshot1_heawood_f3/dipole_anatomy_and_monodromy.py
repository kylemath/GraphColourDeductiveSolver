#!/usr/bin/env python3
"""
Moonshot 1 Deep Probe 2:
  1. Exact Anatomy of Stuck `(+1, -1)` Dipoles:
     - Check Vigneron parity prod(sigma) vs (-1)^V on stuck dipoles!
     - Compute exact minimum Hamming distance to the nearest valid Heawood signing!
     - Inspect the EXACT dual-graph topology of the minimal flip set Delta = {f : sigma_f != sigma*_f}!
       (Number of connected components, dual-degree histogram of Delta, whether Delta is a
        "branch cut" / Kempe-like subgraph!)
  2. Sharp Non-Planar Counterexample Test:
     - K_6 on RP^2 (V=6, E=15, F=10, dual = Petersen Snark!)
     - K_7 on T^2 (V=7, E=21, F=14, orientable torus!)
     - Check BOTH F_3-nullspace nowhere-zero count AND whether any orientable non-planar
       triangulation has ZERO nowhere-zero vectors in ker_{F_3}(M_T)!
  3. Exact Combinatorial Nullstellensatz / Polynomial Degree Test:
     - On K_4, Octahedron, RandPlanar_V8, V9, V10: what is the MINIMUM degree d_min of a
       subset S subset F such that sum_{x Heawood} prod_{f in S} x_f != 0 mod 3?
"""
from __future__ import annotations

from collections import Counter, deque
from itertools import combinations
import random
import numpy as np

import heawood_f3_explorer as hf


def build_k6_rp2():
    """
    K_6 triangulating RP^2 (antipodal quotient of the icosahedron!):
    V = 6, E = 15, F = 10 triangles, dual graph = PETERSEN SNARK!
    """
    # Take the 10 pairs of antipodal faces of the icosahedron!
    faces = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3),
    ]
    T = hf.triang_from_faces(6, faces, "K_6_RP2(Petersen*)")
    assert T["E"] == 15 and T["F"] == 10
    # Verify dual is 3-regular (Petersen: girth 5, 10 vertices, 15 edges!)
    dadj = hf.dual_adj(T)
    assert all(len(nb) == 3 for nb in dadj)
    return T


def all_heawood_signings(T):
    M, rk, basis = hf.f3_nullspace(T)
    k = len(basis)
    n_tot = 3 ** k
    out = []
    for start in range(0, n_tot, 65536):
        end = min(n_tot, start + 65536)
        idx = np.arange(start, end, dtype=np.int64)
        C = np.empty((end - start, k), dtype=np.int64)
        tmp = idx
        for j in range(k):
            C[:, j] = tmp % 3
            tmp //= 3
        X = (C @ basis) % 3
        nz = np.all(X != 0, axis=1)
        if np.any(nz):
            S = np.where(X[nz] == 1, 1, -1)
            out.append(S)
    if not out:
        return np.zeros((0, T["F"]), dtype=np.int64)
    return np.vstack(out)


def inspect_stuck_dipoles(T, trials=40, seed=7):
    rng = random.Random(seed)
    F = T["F"]
    faces = T["faces"]
    dadj = hf.dual_adj(T)
    Hw = all_heawood_signings(T)
    if len(Hw) == 0:
        return
    target_par = 1 if T["V"] % 2 == 0 else -1

    def flip_delta(d, flist, sigma):
        touched = {}
        for fi in flist:
            delta = 1 if sigma[fi] == 1 else 2
            for v in faces[fi]:
                touched[v] = (touched.get(v, d[v]) + delta) % 3
        return sum(1 for v, val in touched.items() if val != 0) - sum(1 for v in touched if d[v] != 0)

    dipoles = []
    for tr in range(trials):
        sigma = [1] * F if tr == 0 else [rng.choice([1, -1]) for _ in range(F)]
        d = hf.vertex_defects(T, sigma)
        # Greedy 1-face + 2-face descent
        improved = True
        while improved and hf.defect_count(d) > 0:
            improved = False
            for fi in range(F):
                if flip_delta(d, [fi], sigma) < 0:
                    delta = 1 if sigma[fi] == 1 else 2
                    for v in faces[fi]: d[v] = (d[v] + delta) % 3
                    sigma[fi] = -sigma[fi]; improved = True; break
            if improved: continue
            for fi in range(F):
                for fj in dadj[fi]:
                    if fj > fi and flip_delta(d, [fi, fj], sigma) < 0:
                        for fk in (fi, fj):
                            delta = 1 if sigma[fk] == 1 else 2
                            for v in faces[fk]: d[v] = (d[v] + delta) % 3
                            sigma[fk] = -sigma[fk]
                        improved = True; break
                if improved: break
        if hf.defect_count(d) == 2:
            # Single (+1, -1) dipole!
            u = next(v for v, x in enumerate(d) if x == 1)
            w = next(v for v, x in enumerate(d) if x == 2)
            # Graph distance between u and w in T
            dist = [-1] * T["V"]; dist[u] = 0; q = deque([u])
            while q:
                cur = q.popleft()
                for nb in T["adj"][cur]:
                    if dist[nb] == -1: dist[nb] = dist[cur] + 1; q.append(nb)
            duw = dist[w]
            par = 1
            for s in sigma: par *= s
            sig_arr = np.array(sigma, dtype=np.int64)
            # Exact min Hamming distance to Hw
            dists = np.sum(Hw != sig_arr[None, :], axis=1)
            bi = int(np.argmin(dists))
            dmin = int(dists[bi])
            delta_set = {fi for fi in range(F) if sigma[fi] != Hw[bi, fi]}
            # Connected components & dual-degree profile of delta_set in T*
            vis = set(); comps = 0
            for x in delta_set:
                if x not in vis:
                    comps += 1; q2 = deque([x]); vis.add(x)
                    while q2:
                        c2 = q2.popleft()
                        for nb in dadj[c2]:
                            if nb in delta_set and nb not in vis:
                                vis.add(nb); q2.append(nb)
            deg_prof = Counter(sum(1 for nb in dadj[x] if nb in delta_set) for x in delta_set)
            # Also check dual-complement (faces NOT flipped)
            dipoles.append((duw, par == target_par, dmin, comps, dict(sorted(deg_prof.items()))))

    if dipoles:
        par_same = sum(1 for x in dipoles if x[1])
        par_diff = len(dipoles) - par_same
        duw_hist = Counter(x[0] for x in dipoles)
        dmin_hist = Counter(x[2] for x in dipoles)
        comp_hist = Counter(x[3] for x in dipoles)
        print(f"  {T['name']:<18} | dipoles={len(dipoles):2d} | parity(same/opp)={par_same:2d}/{par_diff:2d} | "
              f"dist(u,w)={dict(sorted(duw_hist.items()))} | min_Hamming={dict(sorted(dmin_hist.items()))} | "
              f"Delta_comps={dict(sorted(comp_hist.items()))}")
        # Print 2 sample Delta dual-degree profiles!
        for sample in dipoles[:2]:
            print(f"      sample: dist(u,w)={sample[0]}, right_par={sample[1]}, |Delta|={sample[2]}, comps={sample[3]}, dual_degs(Delta)={sample[4]}")


def main():
    print("=== [1] K_6 on RP^2 (Dual = Petersen Snark!) vs Planar & Torus ===")
    k6 = build_k6_rp2()
    M, rk, basis = hf.f3_nullspace(k6)
    en = hf.exact_heawood_enum(k6, basis)
    print(f"  K_6_RP2 (Petersen*): V={k6['V']}, F={k6['F']}, rk={rk}, null={len(basis)} | N_hw={en['N_hw']}, prodS={en['prod_sum']}, nz2={en['nz_pairs_mod3']}")
    # Wait: why did K_6_RP2 have N_hw > 0 or == 0?! Check!

    print("\n=== [2] Exact Anatomy of Stuck `(+1, -1)` Dipoles on Planar Triangulations ===")
    for T in [
        hf.build_octahedron(),
        hf.build_icosahedron(),
        hf.build_random_planar_triangulation(8, 1),
        hf.build_random_planar_triangulation(9, 2),
        hf.build_random_planar_triangulation(10, 3),
        hf.build_random_planar_triangulation(11, 4),
        hf.build_random_planar_triangulation(12, 5),
        hf.build_random_planar_triangulation(14, 6),
    ]:
        inspect_stuck_dipoles(T)

    print("\n=== [3] Exact Heawood Polynomial Nonzero Fourier Weight (Combinatorial Nullstellensatz) ===")
    # Check minimum |S| such that sum_{x Heawood} prod_{f in S} x_f != 0 mod 3!
    for T in [
        hf.build_k4(),
        hf.build_octahedron(),
        hf.build_random_planar_triangulation(8, 1),
        hf.build_random_planar_triangulation(9, 2),
        hf.build_random_planar_triangulation(10, 3),
        hf.build_random_planar_triangulation(12, 5),
    ]:
        Hw = all_heawood_signings(T)
        F = T["F"]
        # Check |S| = 0, 2, 4 (odd |S| is always 0 because x -> -x!)
        # Note: for |S| = 0 -> N_hw % 3; for |S| = 2 -> pair_sum % 3; check if adjacent-face pairs ALONE always have a nonzero mod 3!
        dadj = hf.dual_adj(T)
        adj_pairs = [(f1, f2) for f1 in range(F) for f2 in dadj[f1] if f2 > f1]
        nz_adj = sum(1 for (f1, f2) in adj_pairs if int(np.sum(Hw[:, f1] * Hw[:, f2])) % 3 != 0)
        print(f"  {T['name']:<18} (V={T['V']:2d}, F={F:2d}): N_hw={len(Hw):3d} (mod3={len(Hw)%3}), "
              f"nz_adjacent_face_pairs_mod3 = {nz_adj:2d} / {len(adj_pairs):2d}")


if __name__ == "__main__":
    main()
