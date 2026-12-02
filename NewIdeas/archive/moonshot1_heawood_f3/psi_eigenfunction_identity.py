#!/usr/bin/env python3
"""
Moonshot 1 Breakthrough Check — Exact F_3 Poisson Summation Identity for N_Heawood(T)!

Since psi(0)=0, psi(1)=+1, psi(2)=-1 is an EXACT eigenfunction of the F_3 Fourier transform
(hat{psi}(a) = i*sqrt(3)*psi(a)), Poisson summation on ker_{F_3}(M_T) gives:

  sum_{x in ker(M_T)} prod_{f in F} psi(x_f)
    = (i*sqrt(3))^F / 3^V * sum_{u in F_3^V} prod_{f=(a,b,c) in F} psi(u_a + u_b + u_c).

On S^2, F = 2V - 4 and Vigneron parity gives prod_f psi(x_f) == (-1)^V for EVERY Heawood signing,
canceling (-1)^V identically to yield:

  N_Heawood(T) == (1 / 9) * sum_{u in F_3^V} prod_{f=(a,b,c)} psi(u_a + u_b + u_c) !!

Wait: Check the sign/conjugate of hat{psi} and verify across K_4, Octahedron, K_6 (RP^2),
K_7 (T^2), RandPlanar_V8..V12, AND inspect the nonzero u in F_3^V ("2-colored-triangle colorings")!
"""
from __future__ import annotations

from collections import Counter
import numpy as np

import heawood_f3_explorer as hf
import dipole_anatomy_and_monodromy as dam


def check_psi_poisson(T):
    V, F = T["V"], T["F"]
    faces = T["faces"]
    # Enumerate all u in F_3^V (for V <= 12, 3^12 = 531k -> <0.1s!)
    n_u = 3 ** V
    M = np.zeros((V, F), dtype=np.int64)
    for fi, (a, b, c) in enumerate(faces):
        M[a, fi] = 1; M[b, fi] = 1; M[c, fi] = 1
    pos_cnt = 0
    neg_cnt = 0
    chunk = 65536
    for start in range(0, n_u, chunk):
        end = min(n_u, start + chunk)
        idx = np.arange(start, end, dtype=np.int64)
        U = np.empty((end - start, V), dtype=np.int64)
        tmp = idx
        for j in range(V):
            U[:, j] = tmp % 3
            tmp //= 3
        UM = (U @ M) % 3  # (chunk, F)
        nz = np.all(UM != 0, axis=1)
        if not np.any(nz):
            continue
        S = np.where(UM[nz] == 1, 1, -1)
        prods = np.prod(S, axis=1)
        pos_cnt += int(np.sum(prods == 1))
        neg_cnt += int(np.sum(prods == -1))
    dual_sum = pos_cnt - neg_cnt
    # Also compute exact N_hw and prodS from primal
    _, rk, basis = hf.f3_nullspace(T)
    en = hf.exact_heawood_enum(T, basis)
    return {
        "N_hw": en["N_hw"],
        "prodS": en["prod_sum"],
        "u_nonzero": pos_cnt + neg_cnt,
        "u_pos": pos_cnt,
        "u_neg": neg_cnt,
        "dual_sum": dual_sum,
        "dual_div9": dual_sum / 9.0,
    }


def main():
    print("=== EXACT F_3 POISSON SUMMATION IDENTITY: N_Heawood(T) = (1/9) * sum_{u in F_3^V} prod_f psi(u_a+u_b+u_c) ===\n")
    print(f"{'Graph':<20} | {'V':>2} {'F':>2} | {'N_hw':>5} {'prodS':>6} | {'|u_nz|':>7} {'u_+':>6} {'u_-':>6} | {'dual_sum':>8} {'dual/9':>8}")
    print("-" * 92)
    for T in [
        hf.build_k4(),
        hf.build_octahedron(),
        dam.build_k6_rp2(),
        hf.build_k7_torus(),
        hf.build_random_planar_triangulation(8, 1),
        hf.build_random_planar_triangulation(9, 2),
        hf.build_random_planar_triangulation(10, 3),
        hf.build_random_planar_triangulation(11, 4),
        hf.build_icosahedron(),
        hf.build_random_planar_triangulation(12, 5),
    ]:
        r = check_psi_poisson(T)
        print(f"{T['name']:<20} | {T['V']:2d} {T['F']:2d} | {r['N_hw']:5d} {r['prodS']:6d} | "
              f"{r['u_nonzero']:7d} {r['u_pos']:6d} {r['u_neg']:6d} | {r['dual_sum']:8d} {r['dual_div9']:8.2f}")


if __name__ == "__main__":
    main()
