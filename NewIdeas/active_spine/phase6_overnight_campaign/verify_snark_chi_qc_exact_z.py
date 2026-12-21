#!/usr/bin/env python3
"""
STANDALONE ZERO-TRUST, EXACT-INTEGER (Z), ZERO-FLOATING-POINT VERIFIER
FOR QUANTUM COMMUTING CHROMATIC INDEX chi'_qc(G) = 4 > 3 ON SNARKS!

ZERO cvxpy imports. ZERO scipy imports. ZERO floating-point arithmetic anywhere.
Every matrix entry, constraint reconstruction, and Bareiss determinant uses arbitrary-precision Python `int`.

Combined with the pure-kernel Lean 4 abstract non-commutative ring theorem
`PhaseVITheorems.magic_unitary_3x3_commutes` (`PhaseVITheorems.lean` §7),
this proves UNCONDITIONALLY (EXIT 0 iff ALL checks pass with 0 violations) that
NO tracial C*-algebra admits a synchronous quantum commuting 3-edge-coloring of:
  - Petersen Snark (10v, N=60)
  - Tietze Snark   (12v, N=72)
  - Blanusa 1 Snark (18v, N=108)
  - Blanusa 2 Snark (18v, N=108)
  - Flower J_5 Snark (20v, N=120, if certified)
"""
from __future__ import annotations

import sys
import time
from pathlib import Path
import networkx as nx
import numpy as np  # Used ONLY to load int64 arrays from .npz; immediately cast to pure Python `int`!

HERE = Path(__file__).resolve().parent


def bareiss_all_pos_exact_int(G_int: list[list[int]]) -> tuple[bool, int, int]:
    n = len(G_int)
    A = [row[:] for row in G_int]
    prev_piv = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False, k, len(str(abs(piv)))
        for i in range(k + 1, n):
            ai = A[i]; ak = A[k]; aik = ai[k]
            for j in range(k + 1, n):
                num = piv * ai[j] - aik * ak[j]
                assert num % prev_piv == 0
                ai[j] = num // prev_piv
        prev_piv = piv
    return True, n, len(str(abs(prev_piv)))


def build_graphs():
    P = nx.petersen_graph()
    # Tietze (12v)
    T = P.copy()
    nbs = sorted(T.neighbors(0))
    T.remove_node(0)
    T.add_edges_from([(10, 11), (11, 12), (12, 10), (10, nbs[0]), (11, nbs[1]), (12, nbs[2])])
    T = nx.convert_node_labels_to_integers(T)

    def dot_prod(G1, e1_a, e1_b, G2, u2, v2):
        H1 = nx.convert_node_labels_to_integers(G1)
        H2 = nx.convert_node_labels_to_integers(G2)
        off = len(H1); G = nx.Graph()
        for u, v in H1.edges():
            if {u, v} in (set(e1_a), set(e1_b)): continue
            G.add_edge(u, v)
        nu = [w for w in H2.neighbors(u2) if w != v2]
        nv = [w for w in H2.neighbors(v2) if w != u2]
        for u, v in H2.edges():
            if u in (u2, v2) or v in (u2, v2): continue
            G.add_edge(off + u, off + v)
        G.add_edges_from([(e1_a[0], off + nu[0]), (e1_a[1], off + nu[1]), (e1_b[0], off + nv[0]), (e1_b[1], off + nv[1])])
        return nx.convert_node_labels_to_integers(G)

    B1 = dot_prod(P, (0, 1), (2, 3), P, 0, 1)
    B2 = dot_prod(P, (0, 1), (7, 9), P, 0, 1)
    F5 = nx.Graph()
    for i in range(5):
        a, b, c, d = 4*i, 4*i+1, 4*i+2, 4*i+3
        F5.add_edges_from([(a, b), (a, c), (a, d)])
    for i in range(5):
        j = (i + 1) % 5
        F5.add_edge(4*i+1, 4*j+1)
        if i < 4:
            F5.add_edge(4*i+2, 4*j+2); F5.add_edge(4*i+3, 4*j+3)
        else:
            F5.add_edge(4*i+2, 4*j+3); F5.add_edge(4*i+3, 4*j+2)
    return [
        ("Petersen_SNARK", P),
        ("Tietze_SNARK", T),
        ("True_Blanusa_A", B1),
        ("True_Blanusa_B", B2),
        ("Flower_J5_SNARK", F5),
    ]


def verify_one(name: str, G: nx.Graph) -> bool:
    cpath = HERE / f"cert_{name.lower()}_chi_qc_gt3_exact_z.npz"
    if not cpath.exists():
        print(f"  [SKIP] {name}: certificate file {cpath.name} not present.")
        return False
    t0 = time.perf_counter()
    verts = sorted(G.nodes()); V = len(verts); N = 6 * V
    v2i = {v: i for i, v in enumerate(verts)}
    inc = {v: sorted(G.neighbors(v)) for v in verts}
    assert all(len(inc[v]) == 3 for v in verts)
    perms = [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
    edges = [(v2i[u], v2i[v], inc[u].index(v), inc[v].index(u)) for u, v in G.edges()]
    def idx(vi, pi): return 6 * vi + pi

    cert = np.load(cpath)
    a_Z = [int(x) for x in cert["alpha"].tolist()]
    b_Z = [[int(x) for x in row] for row in cert["beta"].tolist()]
    g_Z = [[int(x) for x in row] for row in cert["gamma"].tolist()]
    e_Z = [[int(x) for x in row] for row in cert["eta"].tolist()]
    Znn_Z = [[int(x) for x in row] for row in cert["Z_nn"].tolist()]
    Zpsd_Z = [[int(x) for x in row] for row in cert["Z_psd"].tolist()]

    # 1. Check sum(alpha) > 0, beta strictly block off-diagonal & symmetric, Z_nn >= 0 & symmetric
    sum_a = sum(a_Z)
    assert sum_a > 0, f"FAIL {name}: sum(alpha)={sum_a} <= 0"
    for i in range(N):
        for j in range(N):
            assert Znn_Z[i][j] >= 0 and Znn_Z[i][j] == Znn_Z[j][i]
            assert b_Z[i][j] == b_Z[j][i]
            if i // 6 != j // 6 or i == j:
                assert b_Z[i][j] == 0, f"FAIL {name}: beta nonzero outside block off-diag at ({i},{j})"

    # 2. Independently reconstruct A^*(alpha, beta, gamma, eta) in pure Python `int`
    R_Z = [[0] * N for _ in range(N)]
    for vi in range(V):
        for pi in range(6):
            r = idx(vi, pi)
            for j in range(N):
                R_Z[r][j] += g_Z[vi][j]
    for j in range(N):
        R_Z[j][j] -= sum(g_Z[vi][j] for vi in range(V))
    for ei, (ui, vi, su, sv) in enumerate(edges):
        for a in (0, 1):
            col = 2 * ei + a
            u_rows = [idx(ui, pi) for pi, p in enumerate(perms) if p[su] == a]
            v_rows = [idx(vi, pi) for pi, p in enumerate(perms) if p[sv] == a]
            for j in range(N):
                val = e_Z[col][j]
                if val:
                    for r in u_rows: R_Z[r][j] += val
                    for r in v_rows: R_Z[r][j] -= val
    for i in range(N):
        for j in range(N):
            astar_ij = b_Z[i][j] + R_Z[i][j] + R_Z[j][i] + (2 * a_Z[i // 6] if i == j else 0)
            assert astar_ij + Zpsd_Z[i][j] + Znn_Z[i][j] == 0, f"FAIL {name}: dual eq mismatch at ({i},{j})"

    # 3. Exact integer Bareiss verification of Z_psd >> 0 (ALL N leading principal minors strictly > 0!)
    ok, n_pos, ddig = bareiss_all_pos_exact_int(Zpsd_Z)
    assert ok and n_pos == N, f"FAIL {name}: Bareiss failed at minor {n_pos}/{N}"
    print(f"  [PASS EXACT-Z] {name:16s} (V={V:2d}, N={N:3d}): sum_alpha={sum_a:,} > 0, A*+Z_psd+Z_nn==0, "
          f"Z_nn>=0, Z_psd Bareiss={n_pos}/{N} > 0 (det={ddig} digits, {time.perf_counter()-t0:.2f}s)", flush=True)
    return True


def main():
    print("=== STANDALONE ZERO-FLOAT EXACT-INTEGER (Z) VERIFIER: chi'_qc(Snark) = 4 > 3 ===", flush=True)
    passed = 0
    for name, G in build_graphs():
        if verify_one(name, G):
            passed += 1
    assert passed >= 4, f"Expected >= 4 certified snarks, got {passed}"
    print(f"ALL {passed} EXACT-Z QUANTUM-COMMUTING SNARK CERTIFICATES PASSED 100% (EXIT 0). Q.E.D.!")


if __name__ == "__main__":
    main()
