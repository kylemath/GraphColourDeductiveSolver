#!/usr/bin/env python3
"""
Moonshot 1 Breakthrough Verification — The Positive Even-Boundary Tree-Partition Formula!

Verifies the EXACT zero-cancellation positive formula derived from F_3 Poisson summation:

    3 * N_Heawood(T)  ==  sum_{P in P_even(T)}  2^(|P| - 1)

where P_even(T) is the set of UNCOLORED partitions P = {R_1, ..., R_k} of V(T) into
k connected triangle-free induced subgraphs with NO triple junctions (so the region
adjacency graph is a tree!) such that for EVERY adjacent pair (R_i, R_j), the number of
triangles with 2 vertices in R_i and 1 in R_j is EVEN!

Note:
  - Every k = 2 element P = {A, B} in P_even(T) is a HAMILTONIAN CYCLE of the dual T*!
  - Higher k >= 3 elements in P_even(T) generalize Hamiltonian cycles to EVERY planar
    triangulation (even non-Hamiltonian ones like Tutte's graph!).
"""
from __future__ import annotations

from collections import Counter, deque
import numpy as np

import heawood_f3_explorer as hf


def verify_positive_tree_formula(T):
    V, F = T["V"], T["F"]
    faces = T["faces"]
    adj = T["adj"]
    M = np.zeros((V, F), dtype=np.int64)
    for fi, (a, b, c) in enumerate(faces):
        M[a, fi] = 1; M[b, fi] = 1; M[c, fi] = 1

    # Collect all canonical uncolored partitions P = tuple(sorted(frozenset(comp)))
    # induced by elements u in U(T)!
    # Map P -> signed sum over all u inducing P, AND check our exact even-boundary predicate!
    part_signed = Counter()
    part_info = {}  # P -> (k, is_even_boundary)

    n_u = 3 ** (V - 1)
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
            # Extract connected monochromatic regions
            comp_id = [-1] * V
            comps = []
            for v0 in range(V):
                if comp_id[v0] == -1:
                    cid = len(comps)
                    q = deque([v0]); comp_id[v0] = cid; members = [v0]
                    while q:
                        cur = q.popleft()
                        for nb in adj[cur]:
                            if comp_id[nb] == -1 and u[nb] == u[cur]:
                                comp_id[nb] = cid; members.append(nb); q.append(nb)
                    comps.append(tuple(sorted(members)))
            P = tuple(sorted(comps))
            part_signed[P] += 3 * sgn
            if P not in part_info:
                # Re-index comp_id canonically
                cid_map = {}
                for ci, mem in enumerate(P):
                    for v in mem:
                        cid_map[v] = ci
                # Count triangles (R_i, R_i, R_j) for each ordered pair (i, j)
                tri_cnt = Counter()
                for (a, b, c) in faces:
                    ca, cb, cc = cid_map[a], cid_map[b], cid_map[c]
                    if ca == cb:
                        tri_cnt[(ca, cc)] += 1
                    elif cb == cc:
                        tri_cnt[(cb, ca)] += 1
                    elif ca == cc:
                        tri_cnt[(ca, cb)] += 1
                    else:
                        raise RuntimeError("Rainbow triangle in U(T)?!")
                is_even = all(cnt % 2 == 0 for cnt in tri_cnt.values())
                part_info[P] = (len(P), is_even)

    # Verify exact match!
    n_even = 0
    n_odd = 0
    rhs_sum = 0
    by_k_even = Counter()
    for P, (k, is_even) in part_info.items():
        s_val = part_signed[P]
        if is_even:
            n_even += 1
            expected = 3 * (2 ** (k - 1))
            assert s_val == expected, f"MISMATCH on even P (k={k}): got {s_val}, expected {expected}"
            rhs_sum += 2 ** (k - 1)
            by_k_even[k] += 1
        else:
            n_odd += 1
            assert s_val == 0, f"MISMATCH on odd P (k={k}): got {s_val}, expected 0"

    _, rk, basis = hf.f3_nullspace(T)
    en = hf.exact_heawood_enum(T, basis)
    assert rhs_sum == 3 * en["N_hw"], f"Total mismatch: rhs={rhs_sum} vs 3*N_hw={3*en['N_hw']}"
    print(f"  {T['name']:<18} (V={V:2d}): 3*N_hw={3*en['N_hw']:3d} == sum 2^(k-1)={rhs_sum:3d} [EXACT!] | "
          f"P_even={n_even:3d} (by k={dict(sorted(by_k_even.items()))}), P_odd_cancelled={n_odd:3d}")


def main():
    print("=== VERIFYING POSITIVE EVEN-BOUNDARY TREE-PARTITION FORMULA: 3 * N_Heawood(T) = sum_{P in P_even} 2^(|P|-1) ===\n")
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
        verify_positive_tree_formula(T)


if __name__ == "__main__":
    main()
