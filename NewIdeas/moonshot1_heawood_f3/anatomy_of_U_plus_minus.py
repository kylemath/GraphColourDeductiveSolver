#!/usr/bin/env python3
"""
Moonshot 1 Deep Probe 4 — Anatomy of U_+(T) vs U_-(T) in the Exact Poisson Identity:
    9 * N_Heawood(T) = |U_+(T)| - |U_-(T)|,
where U(T) = {u : V -> F_3 | every triangle is 2-colored (no mono, no rainbow)!}.

Dissects U_+(T) and U_-(T) by:
  1. Number of colors used (2-color cuts vs 3-color contour maps!)
  2. Number of monochromatic connected components (c_0 + c_1 + c_2) and Euler topology!
  3. Tests whether 2-color cuts ALONE can be negative, or ONLY 3-color maps (or vice versa!),
     and checks the exact parity formula for prod_f psi(u_a + u_b + u_c) in terms of the
     monochromatic regions!
"""
from __future__ import annotations

from collections import Counter, deque
import numpy as np

import heawood_f3_explorer as hf


def analyze_U(T):
    V, F = T["V"], T["F"]
    faces = T["faces"]
    adj = T["adj"]
    M = np.zeros((V, F), dtype=np.int64)
    for fi, (a, b, c) in enumerate(faces):
        M[a, fi] = 1; M[b, fi] = 1; M[c, fi] = 1

    # Enumerate u in F_3^V up to global shift u -> u + c (fix u[0] = 0 -> divide by 3, exact!)
    # Notice shifting u -> u + 1 adds 3 == 0 mod 3 to every triangle sum, so u+1 has IDENTICAL sign!
    n_u = 3 ** (V - 1)
    by_ncolors = Counter()   # (n_colors, sign) -> count (x3 for shift)
    by_comps = Counter()     # (n_colors, n_comps, sign) -> count
    by_mono_edges = Counter() # (n_colors, mono_edges % 2, sign) -> count

    chunk = 65536
    for start in range(0, n_u, chunk):
        end = min(n_u, start + chunk)
        idx = np.arange(start, end, dtype=np.int64)
        U = np.zeros((end - start, V), dtype=np.int64)
        tmp = idx
        for j in range(1, V):
            U[:, j] = tmp % 3
            tmp //= 3
        UM = (U @ M) % 3
        nz = np.all(UM != 0, axis=1)
        if not np.any(nz):
            continue
        Unz = U[nz]
        S = np.where(UM[nz] == 1, 1, -1)
        prods = np.prod(S, axis=1)
        for row_i in range(Unz.shape[0]):
            u = Unz[row_i]
            sgn = int(prods[row_i])
            ncols = len(set(u.tolist()))
            by_ncolors[(ncols, sgn)] += 3
            # Count monochromatic connected components & monochromatic edges
            vis = [False] * V
            n_comp = 0
            for v0 in range(V):
                if not vis[v0]:
                    n_comp += 1
                    q = deque([v0]); vis[v0] = True
                    while q:
                        cur = q.popleft()
                        for nb in adj[cur]:
                            if not vis[nb] and u[nb] == u[cur]:
                                vis[nb] = True; q.append(nb)
            m_edges = sum(1 for (a, b) in T["edges"] if u[a] == u[b])
            by_comps[(ncols, n_comp, sgn)] += 3
            by_mono_edges[(ncols, m_edges % 2, sgn)] += 3

    print(f"=== {T['name']} (V={V}, F={F}) ===")
    for nc in (2, 3):
        p = by_ncolors[(nc, 1)]
        m = by_ncolors[(nc, -1)]
        print(f"  {nc}-color maps: U_+ = {p:4d}, U_- = {m:4d}, net = {p - m:+4d}")
    print(f"  By (ncols, mono_edges%2, sgn): {dict(sorted(by_mono_edges.items()))}")
    print(f"  By (ncols, n_comps, sgn):      {dict(sorted(by_comps.items()))}")


def main():
    for T in [
        hf.build_k4(),
        hf.build_octahedron(),
        hf.build_random_planar_triangulation(8, 1),
        hf.build_random_planar_triangulation(9, 2),
        hf.build_random_planar_triangulation(10, 3),
        hf.build_random_planar_triangulation(11, 4),
        hf.build_icosahedron(),
        hf.build_random_planar_triangulation(12, 5),
    ]:
        analyze_U(T)


if __name__ == "__main__":
    main()
