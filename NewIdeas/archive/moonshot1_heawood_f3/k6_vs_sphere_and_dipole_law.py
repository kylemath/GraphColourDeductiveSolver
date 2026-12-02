#!/usr/bin/env python3
"""
Moonshot 1 Deep Probe 3:
  1. Why does K_6 on RP^2 (Petersen*) have ZERO nowhere-zero vectors in ker_{F_3}(M_{K_6})?
     - Exact Hamming weight distribution of ker_{F_3}(M_T) for K_6 (RP^2), K_7 (T^2),
       K_4, Octahedron, Icosahedron, RandPlanar_V8..V11!
     - Exact minimal hyperplane cover of ker_{F_3}(M_{K_6})!
  2. Exact Vigneron Parity Law for `(+1, -1)` Dipoles:
     - Enumerate ALL `(+1, -1)` dipoles on Octahedron (2^8=256) and RandPlanar_V8 (2^12=4096)
       and RandPlanar_V9 (2^14=16384): CAN a `(+1, -1)` dipole EVER have parity -(-1)^V,
       or is prod(sigma) == (-1)^V an EXACT TOPOLOGICAL INVARIANT of dipoles?!
  3. Exact Monodromy-Unwinding Move for `(+1, -1)` Dipoles:
     - Given ANY `(+1, -1)` dipole at (u, w), reconstruct its explicit V_4 / 4-coloring with
       a single Z_3-monodromy branch cut from u to w, and test whether a SINGLE global
       "Kempe-like" move unwinds 100% of dipoles on Icosahedron & Errera!
"""
from __future__ import annotations

from collections import Counter
import numpy as np

import heawood_f3_explorer as hf
import dipole_anatomy_and_monodromy as dam


def weight_distribution(T):
    _, rk, basis = hf.f3_nullspace(T)
    k = len(basis)
    F = T["F"]
    n_tot = 3 ** k
    hist = Counter()
    for start in range(0, n_tot, 65536):
        end = min(n_tot, start + 65536)
        idx = np.arange(start, end, dtype=np.int64)
        C = np.empty((end - start, k), dtype=np.int64)
        tmp = idx
        for j in range(k):
            C[:, j] = tmp % 3
            tmp //= 3
        X = (C @ basis) % 3
        wts = np.count_nonzero(X, axis=1)
        for w, cnt in zip(*np.unique(wts, return_counts=True)):
            hist[int(w)] += int(cnt)
    return rk, k, dict(sorted(hist.items()))


def exhaustive_dipole_parity(T):
    """Exhaustively checks ALL 2^F face-signings sigma in {+1, -1}^F for F <= 16!"""
    F = T["F"]
    V = T["V"]
    target_par = 1 if V % 2 == 0 else -1
    M = np.zeros((V, F), dtype=np.int64)
    for fi, (a, b, c) in enumerate(T["faces"]):
        M[a, fi] = 1; M[b, fi] = 1; M[c, fi] = 1
    n_tot = 1 << F
    by_defcount = Counter()  # (|D|, right_par) -> count
    dip_by_dist = Counter()  # (dist(u,w), right_par) -> count
    # Precompute all-pairs shortest paths in T
    dist_mat = [[99] * V for _ in range(V)]
    for s in range(V):
        dist_mat[s][s] = 0
        q = [s]; h = 0
        while h < len(q):
            cur = q[h]; h += 1
            for nb in T["adj"][cur]:
                if dist_mat[s][nb] == 99:
                    dist_mat[s][nb] = dist_mat[s][cur] + 1; q.append(nb)

    # Chunk over 2^F
    for start in range(0, n_tot, 4096):
        end = min(n_tot, start + 4096)
        idx = np.arange(start, end, dtype=np.int64)
        bits = ((idx[:, None] >> np.arange(F)) & 1)
        S = np.where(bits == 0, 1, -1)  # (chunk, F)
        par = np.where((np.sum(bits, axis=1) % 2) == 0, 1, -1)
        D = (S @ M.T) % 3  # (chunk, V)
        n_def = np.count_nonzero(D, axis=1)
        for i in range(end - start):
            nd = int(n_def[i])
            rp = bool(par[i] == target_par)
            if nd <= 4:
                by_defcount[(nd, rp)] += 1
            if nd == 2:
                nz = np.nonzero(D[i])[0]
                dip_by_dist[(dist_mat[int(nz[0])][int(nz[1])], rp)] += 1
    return by_defcount, dip_by_dist


def main():
    print("=== [1] Exact Hamming Weight Distribution of ker_{F_3}(M_T) (Max Weight = F iff Heawood Exists!) ===")
    for T in [
        hf.build_k4(),
        hf.build_octahedron(),
        dam.build_k6_rp2(),
        hf.build_k7_torus(),
        hf.build_icosahedron(),
        hf.build_random_planar_triangulation(8, 1),
        hf.build_random_planar_triangulation(9, 2),
        hf.build_random_planar_triangulation(10, 3),
    ]:
        rk, k, hist = weight_distribution(T)
        max_w = max(hist.keys())
        print(f"  {T['name']:<20} (V={T['V']:2d}, F={T['F']:2d}, rk={rk:2d}, k={k:2d}): max_wt={max_w:2d}/{T['F']:2d} | top weights: {dict(list(hist.items())[-5:])}")

    print("\n=== [2] Exhaustive Parity Check Over ALL 2^F Signings for Small |D| <= 4 (Sphere vs RP^2 vs Torus!) ===")
    for T in [
        hf.build_k4(),
        hf.build_octahedron(),
        dam.build_k6_rp2(),
        hf.build_k7_torus(),
        hf.build_random_planar_triangulation(8, 1),
        hf.build_random_planar_triangulation(9, 2),
        hf.build_random_planar_triangulation(10, 3),
    ]:
        by_d, dip_dist = exhaustive_dipole_parity(T)
        print(f"  {T['name']:<20} (V={T['V']:2d}, F={T['F']:2d}):")
        for nd in (0, 2, 3, 4):
            t_cnt = by_d[(nd, True)]
            f_cnt = by_d[(nd, False)]
            if t_cnt or f_cnt:
                print(f"      |D|={nd}: right_par={t_cnt:5d}, opp_par={f_cnt:5d}")
        if dip_dist:
            print(f"      dipoles by (dist(u,w), right_par): {dict(sorted(dip_dist.items()))}")


if __name__ == "__main__":
    main()
