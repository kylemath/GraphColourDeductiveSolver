#!/usr/bin/env python3
"""
Phase 7 Probe 7I — EXTRACTING THE MINIMAL HUMAN-READABLE UNIVERSAL PROOF OF
chi'_qc(J_{2m+1}) = 4 > 3 FOR ALL ODD ISAACS FLOWER SNARKS (m >= 1)!

Probe 7H-v3 proved SPOKES-ONLY PURE-PSD kills J_5, J_7, J_9, J_11, J_13, J_15 (and J_17!)
with CONSTANT max_blk = 7 and ALL active SOS weight inside the `flip = -1` (c <-> d antisymmetric)
sector of ONLY {a_i, c_i, d_i, spoke (a_i, b_i)}!

NOW COMPRESS & RE-ABSTRACT TO THE BARE BONES:
  In the `flip = -1` sector of petal i, define the 3 minimal operator families (for each color alpha in {0, 1, 2}):
    1. A_{i, alpha} = P_{(a_i, c_i), alpha} - P_{(a_i, d_i), alpha}         (at vertex a_i, 3 ops; sum_alpha = 0 -> dim 2!)
       AND chi_{a_i} = sum_pi sgn(pi) Q_{a_i, pi}                            (at vertex a_i, dim 1!)
    2. Delta_{i, alpha} = P_{(c_i, c_{i+1}), alpha} - P_{(d_i, d_{i+1}), alpha}  (on outer bridges; satisfies Delta_{i-1} + Delta_i = -A_i!)
       AND chi_{cd_i} = chi_{c_i} - chi_{d_i}
    3. S_{i, alpha} = (Q_{a_i,(alpha,beta,gamma)} - Q_{a_i,(alpha,gamma,beta)}) * chi_{b_i}  (spoke chirality product!)
       WAIT: also test ALL 3+6+6 = 15 antisymmetric ops vs subsets!

  TEST WHICH TINY SUBSET OF THESE OPERATORS ALREADY KILLS J_5, J_7, J_9, J_11 IN PURE PSD!!
  Even better: print the EXACT 2-line / 5-line algebraic contradiction if it collapses to a tiny basis!
"""
from __future__ import annotations

import math
import sys
import time
from pathlib import Path
import numpy as np
import cvxpy as cp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe7b_j5_symmetrized_npa as p7b  # noqa: E402

PERMS = p7b.PERMS


def test_minimal_operator_algebra(k_rim: int):
    """
    Build ONLY the explicit human-named flip=-1 operators on petal i = 0..k-1 inside our
    exact SPOKES-ONLY J_k orbit system and test which subsets are ALREADY UNSAT in PURE PSD!
    """
    G = p7b.build_flower(k_rim)
    verts = sorted(G.nodes()); inc = {v: sorted(G.neighbors(v)) for v in verts}
    edge_compat = {}
    for u, v in G.edges():
        edge_compat[(u, v)] = (inc[u].index(v), inc[v].index(u))
        edge_compat[(v, u)] = (inc[v].index(u), inc[u].index(v))

    # Build full SPOKES-ONLY orbit system (reuse logic cleanly)
    spokes = [(4*i, 4*i+1) for i in range(k_rim)] + [(4*i+1, 4*i) for i in range(k_rim)]
    v_tuples = sorted(set(spokes))
    ops = [()] + [((v, pi),) for v in verts for pi in range(6)]
    for vt in v_tuples:
        u, v = vt; su, sv = edge_compat[(u, v)]
        ops.extend([((u, pi), (v, si)) for pi, p in enumerate(PERMS) for si, s in enumerate(PERMS) if p[su] == s[sv]])
    op_to_idx = {op: i for i, op in enumerate(ops)}; N = len(ops)

    # Check EXACT slot ordering of neighbors at a_i=4i, b_i=4i+1, c_i=4i+2, d_i=4i+3!
    if k_rim == 5:
        for t, lbl in enumerate(("a_0", "b_0", "c_0", "d_0")):
            print(f"  Slot order at {lbl} (v={t}): inc={inc[t]}", flush=True)

    # Now construct the EXACT coefficient matrix C_sub (M_sub x N) for human-named flip=-1 operators!
    # For each petal i = 0..k-1:
    #   (1) D_{a_i, c} = Q_{a_i, (c, c+1, c+2)} - Q_{a_i, (c, c+2, c+1)}  (3 ops: c=0,1,2; note sum_c = chi_{a_i}, and A_{i,0} = D_{a_i,2} - D_{a_i,1}!)
    #   (2) F_left_{i, c} = P_{(c_{i-1}, c_i), c} - P_{(d_{i-1}, d_i), c}  (= Delta_{i-1, c}!)
    #   (3) F_right_{i, c} = P_{(c_i, c_{i+1}), c} - P_{(d_i, d_{i+1}), c} (= Delta_{i, c}!)
    #   (4) chi_cd_i = chi_{c_i} - chi_{d_i}
    #   (5) T_{i, c} = D_{a_i, c} * chi_{b_i}  (spoke chirality operator, symmetrized: (D_a chi_b + chi_b D_a)/2 AND antisymmetrized (D_a chi_b - chi_b D_a)/2!)
    # WAIT A SECOND!! CHECK WHETHER `D_{a_i, c}` AND `chi_{b_i}` EVEN FAIL TO COMMUTE, OR WHETHER
    # `T_{i, c} = D_{a_i, c} * Q_{b_i, s0} - D_{a_i, c} * Q_{b_i, s1}` IS SELF-ADJOINT?!
    # NO!! D_{a_i, c} and chi_{b_i} do NOT commute (a_i and b_i are adjacent, only edge (a_i, b_i) commutes with both!),
    # SO (D_{a_i, c} chi_{b_i})^* = chi_{b_i} D_{a_i, c} != D_{a_i, c} chi_{b_i}!!
    # Let's check BOTH Re-part (D_a chi_b + chi_b D_a)/2 AND Im-part (D_a chi_b - chi_b D_a)/2 (skew-adjoint -> i*(...) is self-adjoint!)
    # AND BOTH orientations (D_a chi_b, chi_b D_a) directly!
    def sgn_perm(p):
        return 1.0 if p in ((0,1,2), (1,2,0), (2,0,1)) else -1.0

    # Helper to build linear combination vectors in R^N
    def vec_D_a(i, c_col):
        v = np.zeros(N); a = 4*i
        # slot 0 of a_i is ALWAYS b_i = 4i+1, slot 1 is c_i = 4i+2, slot 2 is d_i = 4i+3!
        assert inc[a] == [4*i+1, 4*i+2, 4*i+3]
        for pi, p in enumerate(PERMS):
            if p[0] == c_col:
                v[op_to_idx[((a, pi),)]] = sgn_perm(p)
        return v

    def vec_Delta_right(i, c_col):
        # P_{(c_i, c_next), c_col} - P_{(d_i, d_next), c_col}
        v = np.zeros(N); c_v, d_v = 4*i+2, 4*i+3
        j = (i + 1) % k_rim
        cn = 4*j+2 if i < k_rim - 1 else 4*j+3
        dn = 4*j+3 if i < k_rim - 1 else 4*j+2
        sc = inc[c_v].index(cn); sd = inc[d_v].index(dn)
        for pi, p in enumerate(PERMS):
            if p[sc] == c_col: v[op_to_idx[((c_v, pi),)]] += 1.0
            if p[sd] == c_col: v[op_to_idx[((d_v, pi),)]] -= 1.0
        return v

    def vec_chi_cd(i):
        # chi_{c_i} - chi_{d_i} (Wait: careful about slot orientation of c_i vs d_i under flip c <-> d!)
        # Under flip c_i <-> d_i: (a_i, c_i) <-> (a_i, d_i), (c_{i-1}, c_i) <-> (d_{i-1}, d_i), (c_i, c_{i+1}) <-> (d_i, d_{i+1})!
        v = np.zeros(N); c_v, d_v = 4*i+2, 4*i+3
        j_p = (i + 1) % k_rim; j_m = (i - 1) % k_rim
        cn = 4*j_p+2 if i < k_rim - 1 else 4*j_p+3
        dn = 4*j_p+3 if i < k_rim - 1 else 4*j_p+2
        cp_v = 4*j_m+2 if i > 0 else 4*j_m+3
        dp_v = 4*j_m+3 if i > 0 else 4*j_m+2
        ord_c = [inc[c_v].index(4*i), inc[c_v].index(cp_v), inc[c_v].index(cn)]
        ord_d = [inc[d_v].index(4*i), inc[d_v].index(dp_v), inc[d_v].index(dn)]
        for pi, p in enumerate(PERMS):
            pc = (p[ord_c[0]], p[ord_c[1]], p[ord_c[2]])
            pd = (p[ord_d[0]], p[ord_d[1]], p[ord_d[2]])
            v[op_to_idx[((c_v, pi),)]] = sgn_perm(pc)
            v[op_to_idx[((d_v, pi),)]] = -sgn_perm(pd)
        return v

    def vec_spoke_T(i, c_col, order="ab"):
        # D_{a_i, c_col} * chi_{b_i, c_col}  where chi_{b_i} is oriented by (a_i, b_{i-1}, b_{i+1})!
        v = np.zeros(N); a, b = 4*i, 4*i+1
        bm, bp = 4*((i-1)%k_rim)+1, 4*((i+1)%k_rim)+1
        ord_b = [inc[b].index(a), inc[b].index(bm), inc[b].index(bp)]
        for pi, p in enumerate(PERMS):
            if p[0] != c_col: continue
            sp_a = sgn_perm(p)
            for si, s in enumerate(PERMS):
                sb = (s[ord_b[0]], s[ord_b[1]], s[ord_b[2]])
                if sb[0] != c_col: continue
                sp_b = sgn_perm(sb)
                op = ((a, pi), (b, si)) if order == "ab" else ((b, si), (a, pi))
                v[op_to_idx[op]] = sp_a * sp_b
        return v

    # Wait: ALSO check the NON-CHIRAL spoke-sum operator? No, sum_s Q_a Q_b = Q_a, already in D_a!
    # CHECK THE DIMENSION OF {D_{a_i,c}, Delta_{i,c}, chi_cd_i, T_ab_{i,c}, T_ba_{i,c}} PER PETAL!
    # Notice:
    #   D_{a_i, c}: 3 ops
    #   Delta_{i, c}: 2 indep ops (sum_c = 0!)
    #   chi_cd_i: 1 op (Wait: does chi_cd_i even appear? Let's test WITH and WITHOUT chi_cd_i!)
    #   T_ab_{i, c}: 3 ops
    #   T_ba_{i, c}: 3 ops
    #Wait: let's build the exact orbit equations from p7h3 and test restricting Z_psd ONLY to span(C_sub)!!
    from networkx.algorithms import isomorphism
    from collections import defaultdict
    from scipy.linalg import qr

    auts = list(isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    def act_v_perm(g, c_perm, v, pi):
        v2 = g[v]; p = PERMS[pi]; p2 = [0, 0, 0]
        inc_v = inc[v]; inc_v2 = inc[v2]
        for k in range(3): p2[inc_v2.index(g[inc_v[k]])] = c_perm[p[k]]
        return v2, p7b.PERM_TO_IDX[tuple(p2)]

    group_perms = []; l1_tables = []
    for g in auts:
        for c_perm in PERMS:
            l1 = {(v, pi): act_v_perm(g, c_perm, v, pi) for v in verts for pi in range(6)}
            l1_tables.append(l1)
            group_perms.append(np.array([op_to_idx[tuple(l1[vp] for vp in op)] for op in ops], dtype=np.int32))
    adj_map = np.array([op_to_idx[tuple(reversed(op))] for op in ops], dtype=np.int32)

    orbit_of = np.full((N, N), -1, dtype=np.int32); orbit_members = []
    for i in range(N):
        for j in range(i, N):
            if orbit_of[i, j] != -1: continue
            oid = len(orbit_members); mem = set()
            for gp in group_perms:
                a1, b1 = int(gp[i]), int(gp[j])
                if a1 > b1: a1, b1 = b1, a1
                mem.add((a1, b1))
                a2, b2 = int(adj_map[a1]), int(adj_map[b1])
                if a2 > b2: a2, b2 = b2, a2
                mem.add((a2, b2))
            for a, b in mem: orbit_of[a, b] = oid; orbit_of[b, a] = oid
            orbit_members.append(list(mem))
    K_raw = len(orbit_members)

    def reduce_cw(word):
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
        if not items: return
        g = abs(rhs_int)
        for _, c in items: g = math.gcd(g, abs(c))
        if items[0][1] < 0: g = -g
        eq_dict[tuple((k, c // g) for k, c in items)] = rhs_int // g

    canon_word_to_k = {}
    for k, mem in enumerate(orbit_members):
        a, b = mem[0]
        cw = reduce_cw(list(reversed(ops[a])) + list(ops[b]))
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
        for gp in group_perms: op_seen.add(int(gp[i]))
    for v in verts:
        q_idxs = [op_to_idx[((v, pi),)] for pi in range(6)]
        for j in rep_ops:
            d = defaultdict(int)
            for qi in q_idxs: d[int(orbit_of[qi, j])] += 1
            d[int(orbit_of[0, j])] -= 1; add_int_eq(d, 0)
    for u, v in G.edges():
        su, sv = edge_compat[(u, v)]
        for a in (0, 1):
            ur = [op_to_idx[((u, pi),)] for pi, p in enumerate(PERMS) if p[su] == a]
            vr = [op_to_idx[((v, pi),)] for pi, p in enumerate(PERMS) if p[sv] == a]
            for j in rep_ops:
                d = defaultdict(int)
                for r in ur: d[int(orbit_of[r, j])] += 1
                for r in vr: d[int(orbit_of[r, j])] -= 1
                add_int_eq(d, 0)
    ops_by_vt = {}
    for vt in v_tuples:
        u, v = vt; su, sv = edge_compat[(u, v)]
        ops_by_vt[vt] = [((u, pi), (v, si)) for pi, p in enumerate(PERMS) for si, s in enumerate(PERMS) if p[su] == s[sv]]
        by_pref = defaultdict(list); by_suf = defaultdict(list)
        for op in ops_by_vt[vt]:
            oid = op_to_idx[op]; by_pref[op[:-1]].append(oid); by_suf[op[1:]].append(oid)
        for par_op, oids in list(by_pref.items()) + list(by_suf.items()):
            pid = op_to_idx[par_op]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[pid, j])] -= 1; add_int_eq(d, 0)

    eq_items = list(eq_dict.items())
    A_raw = np.zeros((len(eq_items), K_raw)); b_raw = np.zeros(len(eq_items))
    for r, (key, rhs) in enumerate(eq_items):
        for k, c in key: A_raw[r, k] = c
        b_raw[r] = rhs
    _, R_qr, P_qr = qr(A_raw.T, mode="economic", pivoting=True)
    rk_eq = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * np.max(np.abs(np.diag(R_qr)))))
    A_ind = A_raw[P_qr[:rk_eq]]; b_ind = b_raw[P_qr[:rk_eq]]
    x0, _, _, _ = np.linalg.lstsq(A_ind, b_ind, rcond=None)
    _, _, Vt_a = np.linalg.svd(A_ind, full_matrices=True)
    Z_null = Vt_a[rk_eq:].T; n_free = Z_null.shape[1]

    # Build explicit operator subsets!
    sets = {
        "1_Da_only":       [vec_D_a(i, c) for i in range(k_rim) for c in range(3)],
        "2_Da+Delta":      [vec_D_a(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_Delta_right(i, c) for i in range(k_rim) for c in range(3)],
        "3_Da+Tab":        [vec_D_a(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ab") for i in range(k_rim) for c in range(3)],
        "4_Da+Tab+Tba":    [vec_D_a(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ab") for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ba") for i in range(k_rim) for c in range(3)],
        "5_Da+Delta+Tab":  [vec_D_a(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_Delta_right(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ab") for i in range(k_rim) for c in range(3)],
        "6_Da+Del+Tab+ba": [vec_D_a(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_Delta_right(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ab") for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ba") for i in range(k_rim) for c in range(3)],
        "7_ALL_+chi_cd":   [vec_D_a(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_Delta_right(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_chi_cd(i) for i in range(k_rim)] +
                           [vec_spoke_T(i, c, "ab") for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ba") for i in range(k_rim) for c in range(3)],
        "8_Tab+Tba_ONLY":  [vec_spoke_T(i, c, "ab") for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ba") for i in range(k_rim) for c in range(3)],
        "9_Delta+Tab+ba":  [vec_Delta_right(i, c) for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ab") for i in range(k_rim) for c in range(3)] +
                           [vec_spoke_T(i, c, "ba") for i in range(k_rim) for c in range(3)],
    }

    print(f"=== Testing TINY Human-Named Operator Subspaces on Flower J_{k_rim} (V={4*k_rim}) ===", flush=True)
    for nm, vecs in sets.items():
        V_mat = np.column_stack(vecs)  # (N, m)
        U, sv, _ = np.linalg.svd(V_mat, full_matrices=False)
        rk_v = int(np.sum(sv > 1e-10 * sv[0]))
        Qb = U[:, :rk_v]  # (N, rk_v) orthonormal basis for our TINY human-named subspace!
        # Compute reduced Gram matrix Qb^T X(y) Qb >> t I!
        M_blk = np.zeros((rk_v * rk_v, K_raw))
        for k in range(K_raw):
            mem = orbit_members[k]
            aa = np.array([m[0] for m in mem], dtype=np.int32); bb = np.array([m[1] for m in mem], dtype=np.int32)
            Qa = Qb[aa]; Qb_m = Qb[bb]; dm = (aa == bb); S = np.zeros((rk_v, rk_v))
            if np.any(dm): S += Qa[dm].T @ Qa[dm]
            if np.any(~dm): C = Qa[~dm].T @ Qb_m[~dm]; S += C + C.T
            if np.max(np.abs(S)) > 1e-13: M_blk[:, k] = S.ravel()
        # Project out exact algebraic nullspace of Qb^T X(y) Qb (e.g. Delta_{i-1}+Delta_i+A_i == 0!)
        # by testing on a generic point x_gen = x0 + Z_null @ rand!
        rng_g = np.random.default_rng(7)
        G_test = (M_blk @ x0).reshape((rk_v, rk_v))
        # Take sum of squares of generic matrices to get exact image
        S_img = np.zeros((rk_v, rk_v))
        for _ in range(5):
            xg = x0 + Z_null @ rng_g.normal(size=n_free)
            Mg = (M_blk @ xg).reshape((rk_v, rk_v))
            S_img += Mg @ Mg.T
        ev_im, evec_im = np.linalg.eigh(S_img)
        keep = ev_im > 1e-12 * max(1.0, float(ev_im[-1]))
        Q_eff = evec_im[:, keep]
        r_eff = Q_eff.shape[1]
        if r_eff == 0:
            print(f"  [{nm:16s}] dim={rk_v:3d} -> eff=0 (identically zero!)", flush=True)
            continue
        # Transform M_blk to Q_eff basis
        B0 = Q_eff.T @ (M_blk @ x0).reshape((rk_v, rk_v)) @ Q_eff
        B0 = 0.5 * (B0 + B0.T)
        M_free_full = M_blk @ Z_null
        M_free = np.zeros((r_eff * r_eff, n_free))
        for col in range(n_free):
            Mc = Q_eff.T @ M_free_full[:, col].reshape((rk_v, rk_v)) @ Q_eff
            Mc = 0.5 * (Mc + Mc.T)
            if np.max(np.abs(Mc)) > 1e-12:
                M_free[:, col] = Mc.ravel()
        nz_cols = np.where(np.max(np.abs(M_free), axis=0) > 1e-12)[0]
        y_p = cp.Variable(n_free); t_p = cp.Variable()
        cons = [t_p <= 1.0]
        if len(nz_cols) == 0: cons.append(t_p <= float(np.linalg.eigvalsh(B0)[0]))
        else: cons.append(B0 + cp.reshape(M_free[:, nz_cols] @ y_p[nz_cols], (r_eff, r_eff), order="C") >> t_p * np.eye(r_eff))
        prob = cp.Problem(cp.Maximize(t_p), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            prob.solve(solver=cp.SCS, eps=1e-7, max_iters=20000)
        tv = float(t_p.value) if t_p.value is not None else float("nan")
        verdict = "KILLS J_k!!" if (not math.isnan(tv) and tv < -1e-6) else "survives"
        print(f"  [{nm:16s}] dim={rk_v:3d} -> eff={r_eff:2d} ({r_eff/k_rim:.1f}/petal) | t_opt={tv:+.7f} | {verdict}", flush=True)


def main():
    for k in (5, 7):
        test_minimal_operator_algebra(k)


if __name__ == "__main__":
    main()
