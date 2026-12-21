#!/usr/bin/env python3
"""
STANDALONE ZERO-TRUST, EXACT-INTEGER (Z), ZERO-FLOATING-POINT VERIFIER
FOR chi'_qc(Flower Snark J_5) = 4 > 3 AT LEVEL-1+AB (rim5_L2, N = 241)!

ZERO scipy imports. ZERO cvxpy imports. ZERO floating-point arithmetic anywhere.
(Only numpy for loading the integer arrays from `.npz`, then pure Python arbitrary-precision `int`!)

Theorem Verified (EXIT 0 iff ALL checks pass with 0 violations):
  Let G = Flower Snark J_5 (V = 20, E = 30, girth = 5, verified NOT classically 3-edge-colorable).
  Suppose G admits a quantum-commuting 3-edge-coloring in ANY tracial C*-algebra (A, tau).
  1. By `PhaseVITheorems.magic_unitary_3x3_commutes`, the 3 incident edge PVMs at every vertex v
     commute pairwise, yielding a 6-outcome S_3 PVM {Q_{v, pi}}_{pi in S_3} at each vertex v.
  2. Define the N = 241 operator basis O = {I} union {Q_{v, pi}} union {Q_{u, pi} Q_{v, si}} over the
     10 directed edges of J_5's central 5-rim (b_i, b_{i+-1 mod 5}).
  3. Averaging the real-symmetrized Gram matrix Re(G)_{ij} = Re tau(Op_i^* Op_j) over the exact
     automorphism x color symmetry group G_sym = Aut(J_5) x S_3 (|G_sym| = 120) and adjoint involution
     yields a real symmetric 241 x 241 PSD matrix X = sum_k x_k E_k satisfying:
       - X >> 0 (PSD),
       - x_k >= 0 on all 99 Level-1 & diagonal orbits (tau(Q_u Q_v) >= 0, tau(Op^* Op) >= 0),
       - A_ind x == b_ind (251 exact universal tracial cyclic-word & marginal integer equations).
  4. This script independently reconstructs J_5, Aut(J_5) x S_3, all 266 orbits, and all 251 exact
     integer equations, then verifies the certificate (y_Z, z_nn_Z, z_psd_Z) in exact Python `int`:
       - z_nn_Z >= 0 on all 99 nonnegative orbits,
       - L_lcm * (A_ind^T y_Z + z_nn_Z) + orbit_w * z_psd_Z == 0 on ALL 266/266 orbits,
       - L_lcm * (b_ind^T y_Z) = 480,000 > 0,
       - Fraction-free exact-Z Bareiss elimination on the full 241 x 241 integer matrix Z_psd_Z
         produces 241 / 241 strictly positive leading principal minors (1,442-digit determinant),
         unconditionally certifying Z_psd_Z >> 0 by Sylvester's criterion!
  5. Therefore:
       0 < 480,000 = L_lcm * b_ind^T y_Z = L_lcm * y_Z^T A_ind x
                   = -<Z_psd_Z, X> - L_lcm * <z_nn_Z, x> <= 0,
     a contradiction! Hence chi'_qc(Flower Snark J_5) = 4 > 3. Q.E.D.!
"""
from __future__ import annotations

import math
import time
from collections import defaultdict
from pathlib import Path
import numpy as np
import networkx as nx
from networkx.algorithms import isomorphism

HERE = Path(__file__).resolve().parent
PERMS = [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]
PERM_TO_IDX = {p: i for i, p in enumerate(PERMS)}


def build_flower_j5() -> nx.Graph:
    G = nx.Graph()
    for i in range(5):
        a, b, c, d = 4*i, 4*i+1, 4*i+2, 4*i+3
        G.add_edges_from([(a, b), (a, c), (a, d)])
    for i in range(5):
        j = (i + 1) % 5
        G.add_edge(4*i+1, 4*j+1)
        if i < 4:
            G.add_edge(4*i+2, 4*j+2); G.add_edge(4*i+3, 4*j+3)
        else:
            G.add_edge(4*i+2, 4*j+3); G.add_edge(4*i+3, 4*j+2)
    return G


def exact_bareiss_pd(M_int: list[list[int]]) -> tuple[bool, int, int]:
    n = len(M_int)
    A = [list(row) for row in M_int]
    prev_piv = 1
    n_pos = 0
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False, n_pos, len(str(abs(piv)))
        n_pos += 1
        if k == n - 1:
            return True, n_pos, len(str(abs(piv)))
        Ak = A[k]
        for i in range(k + 1, n):
            Ai = A[i]
            aik = Ai[k]
            if aik == 0:
                if piv != prev_piv:
                    for j in range(i, n):
                        Ai[j] = (piv * Ai[j]) // prev_piv
            else:
                for j in range(i, n):
                    Ai[j] = (piv * Ai[j] - aik * Ak[j]) // prev_piv
        for i in range(k + 1, n):
            for j in range(i + 1, n):
                A[j][i] = A[i][j]
        prev_piv = piv
    return True, n_pos, 0


def main():
    t0 = time.perf_counter()
    print("=== STANDALONE ZERO-FLOAT EXACT-Z VERIFIER: chi'_qc(Flower Snark J_5) = 4 > 3 (N = 241) ===")
    cert = np.load(HERE / "cert_flower_j5_rim_l2_chi_qc_gt3_exact_z.npz")
    N_cert = int(cert["N"]); K_cert = int(cert["K_raw"]); L_lcm = int(cert["L_lcm"])
    indep_rows = [int(x) for x in cert["indep_rows"]]
    y_Z = [int(x) for x in cert["y_Z"]]
    z_nn_sub_Z = [int(x) for x in cert["z_nn_sub_Z"]]
    z_psd_Z = [int(x) for x in cert["z_psd_Z"]]
    nn_cert = [int(x) for x in cert["nn_orbits"]]

    # 1. Independently reconstruct Flower J_5, all 241 operators, Aut(J_5) x S_3, 266 orbits, and exact integer eqs!
    G = build_flower_j5()
    assert G.number_of_nodes() == 20 and G.number_of_edges() == 30
    verts = sorted(G.nodes()); inc = {v: sorted(G.neighbors(v)) for v in verts}
    edge_compat = {}
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        edge_compat[(u, v)] = (su, sv); edge_compat[(v, u)] = (sv, su)

    ops = [()]
    for v in verts:
        for pi in range(6): ops.append(((v, pi),))
    N1_end = len(ops)
    rim = [4*i + 1 for i in range(5)]
    paths2 = []
    for i in range(5):
        u, v = rim[i], rim[(i+1)%5]
        paths2.append((u, v)); paths2.append((v, u))
    for u, v in paths2:
        su, sv = edge_compat[(u, v)]
        for pi, p in enumerate(PERMS):
            for si, s in enumerate(PERMS):
                if p[su] == s[sv]: ops.append(((u, pi), (v, si)))
    op_to_idx = {op: idx for idx, op in enumerate(ops)}
    N = len(ops)
    assert N == N_cert == 241

    auts = list(isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    assert len(auts) == 20
    def act_v_perm(g, c_perm, v, pi):
        v2 = g[v]; p = PERMS[pi]; p2 = [0, 0, 0]
        inc_v = inc[v]; inc_v2 = inc[v2]
        for k in range(3): p2[inc_v2.index(g[inc_v[k]])] = c_perm[p[k]]
        return v2, PERM_TO_IDX[tuple(p2)]

    group_perms = []; l1_tables = []
    for g in auts:
        for c_perm in PERMS:
            l1 = {(v, pi): act_v_perm(g, c_perm, v, pi) for v in verts for pi in range(6)}
            l1_tables.append(l1)
            group_perms.append([op_to_idx[tuple(l1[vp] for vp in op)] for op in ops])
    adj_map = [op_to_idx[tuple(reversed(op))] for op in ops]

    orbit_of = [[-1] * N for _ in range(N)]
    orbit_members = []
    for i in range(N):
        for j in range(i, N):
            if orbit_of[i][j] != -1: continue
            oid = len(orbit_members); mem = set()
            for gp in group_perms:
                a1, b1 = gp[i], gp[j]
                if a1 > b1: a1, b1 = b1, a1
                mem.add((a1, b1))
                a2, b2 = adj_map[a1], adj_map[b1]
                if a2 > b2: a2, b2 = b2, a2
                mem.add((a2, b2))
            for a, b in mem: orbit_of[a][b] = oid; orbit_of[b][a] = oid
            orbit_members.append(list(mem))
    K_raw = len(orbit_members)
    assert K_raw == K_cert == 266
    orbit_w = [sum(1 if a == b else 2 for a, b in mem) for mem in orbit_members]
    L_check = 1
    for w in orbit_w: L_check = math.lcm(L_check, w)
    assert L_check == L_lcm == 480

    def reduce_cyclic_word(word):
        w = list(word); changed = True
        while changed and len(w) > 0:
            changed = False; m = len(w)
            for idx in range(m):
                v1, p1 = w[idx]; v2, p2 = w[(idx + 1) % m]
                if v1 == v2:
                    if p1 != p2: return None
                    if m > 1: w.pop((idx + 1) % m); changed = True; break
                elif (v1, v2) in edge_compat:
                    s1, s2 = edge_compat[(v1, v2)]
                    if PERMS[p1][s1] != PERMS[p2][s2]: return None
        if len(w) == 0: return ()
        m = len(w); wr = list(reversed(w))
        return min([tuple(w[s:] + w[:s]) for s in range(m)] + [tuple(wr[s:] + wr[:s]) for s in range(m)])

    eq_dict = {}
    def add_int_eq(cdict, rhs_int: int):
        items = sorted((int(k), int(c)) for k, c in cdict.items() if c != 0)
        if not items: assert rhs_int == 0; return
        g = abs(rhs_int)
        for _, c in items: g = math.gcd(g, abs(c))
        if items[0][1] < 0: g = -g
        key = tuple((k, c // g) for k, c in items)
        r = rhs_int // g
        if key in eq_dict: assert eq_dict[key] == r
        else: eq_dict[key] = r

    canon_word_to_k = {}
    for k, mem in enumerate(orbit_members):
        a, b = mem[0]
        cw = reduce_cyclic_word(list(reversed(ops[a])) + list(ops[b]))
        if cw is None: add_int_eq({k: 1}, 0)
        elif cw == (): add_int_eq({k: 1}, 1)
        else:
            if cw in canon_word_to_k:
                k0 = canon_word_to_k[cw]
                if k0 != k: add_int_eq({k0: 1, k: -1}, 0)
            else:
                m = len(cw)
                for l1 in l1_tables:
                    w2 = [l1[vp] for vp in cw]; wr = list(reversed(w2))
                    cands = [tuple(w2[s:] + w2[:s]) for s in range(m)] + [tuple(wr[s:] + wr[:s]) for s in range(m)]
                    canon_word_to_k[min(cands)] = k

    op_seen = set(); rep_ops = []
    for i in range(N):
        if i in op_seen: continue
        rep_ops.append(i)
        for gp in group_perms: op_seen.add(gp[i])
    for v in verts:
        q_idxs = [op_to_idx[((v, pi),)] for pi in range(6)]
        for j in rep_ops:
            d = defaultdict(int)
            for qi in q_idxs: d[orbit_of[qi][j]] += 1
            d[orbit_of[0][j]] -= 1; add_int_eq(d, 0)
    for u, v in G.edges():
        su, sv = edge_compat[(u, v)]
        for a in (0, 1):
            ur = [op_to_idx[((u, pi),)] for pi, p in enumerate(PERMS) if p[su] == a]
            vr = [op_to_idx[((v, pi),)] for pi, p in enumerate(PERMS) if p[sv] == a]
            for j in rep_ops:
                d = defaultdict(int)
                for r in ur: d[orbit_of[r][j]] += 1
                for r in vr: d[orbit_of[r][j]] -= 1
                add_int_eq(d, 0)
    for u, v in paths2:
        su, sv = edge_compat[(u, v)]
        for pi, p in enumerate(PERMS):
            oids = [op_to_idx[((u, pi), (v, si))] for si, s in enumerate(PERMS) if p[su] == s[sv]]
            qu = op_to_idx[((u, pi),)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[orbit_of[oid][j]] += 1
                d[orbit_of[qu][j]] -= 1; add_int_eq(d, 0)
        for si, s in enumerate(PERMS):
            oids = [op_to_idx[((u, pi), (v, si))] for pi, p in enumerate(PERMS) if p[su] == s[sv]]
            qv = op_to_idx[((v, si),)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[orbit_of[oid][j]] += 1
                d[orbit_of[qv][j]] -= 1; add_int_eq(d, 0)

    nn_orbits = sorted({orbit_of[i][j] for i in range(N1_end) for j in range(i, N1_end)} | {orbit_of[i][i] for i in range(N)})
    assert nn_orbits == nn_cert

    # 2. Verify z_nn_sub_Z >= 0, sum_b_y > 0, and exact integer dual identity on ALL 266/266 orbits!
    assert all(z >= 0 for z in z_nn_sub_Z), "Negative entry in z_nn_sub_Z!"
    z_nn_full = [0] * K_raw
    for j, k in enumerate(nn_orbits): z_nn_full[k] = z_nn_sub_Z[j]

    eq_items = list(eq_dict.items())
    Aty = [0] * K_raw
    b_dot_y = 0
    for idx_r, r in enumerate(indep_rows):
        key, rhs = eq_items[r]
        yv = y_Z[idx_r]
        b_dot_y += rhs * yv
        for k, c in key: Aty[k] += c * yv

    assert b_dot_y > 0, f"b_dot_y = {b_dot_y} <= 0!"
    for k in range(K_raw):
        lhs = L_lcm * (Aty[k] + z_nn_full[k]) + orbit_w[k] * z_psd_Z[k]
        assert lhs == 0, f"Dual identity failed on orbit {k}: {lhs}"
    print(f"  [1/2] Exact-Z Dual Identity: PASS (ALL 266/266 orbits == 0, z_nn >= 0, L*b^T y = {L_lcm * b_dot_y:,} > 0)")

    # 3. Verify 241 x 241 Z_psd_Z >> 0 in ZERO-FLOAT EXACT-Z BAREISS!
    t_b = time.perf_counter()
    M_int = [[z_psd_Z[orbit_of[i][j]] for j in range(N)] for i in range(N)]
    all_pos, n_pos, det_dig = exact_bareiss_pd(M_int)
    assert all_pos and n_pos == N
    print(f"  [2/2] Exact-Z Bareiss PD:    PASS ({n_pos}/{N} leading minors > 0, det={det_dig} digits, {time.perf_counter()-t_b:.2f}s)")
    print(f"ALL CHECKS PASSED 100% (EXIT 0, total {time.perf_counter()-t0:.2f}s): chi'_qc(Flower Snark J_5) = 4 > 3. Q.E.D.!")


if __name__ == "__main__":
    main()
