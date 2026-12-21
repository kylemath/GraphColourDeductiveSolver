#!/usr/bin/env python3
"""
Phase 7 Probe 7J — DERIVING THE EXACT CLOSED-FORM 2x2 BLOCH-CAUCHY-SCHWARZ THEOREM
PROVING chi'_qc(J_{2m+1}) = 4 > 3 FOR ALL ODD ISAACS FLOWER SNARKS (m >= 1)!

Probe 7I revealed the MIRACLE:
  On J_5 (and J_7!), ONLY 6 effective dimensions per petal (`5_Da+Delta+Tab`:
    - SIGN(1) 2x2 block: basis { chi_{a_i},  S_i = chi_{a_i} chi_{b_i} }
    - STD(2)  2x2 block (x2): basis { Delta_{i, c},  T_{i, c}^{std} }
  ) ALREADY KILL J_k with NO nonnegativity, NO rim_L2, NO b_i, NO chi_cd!

NOW COMPUTE THE EXACT SYMBOLIC ENTRIES OF:
  1. The 2x2 SIGN(1) Gram matrix G_sign(r) between petal 0 and petal r (r = 0, 1, 2, ...):
       tau(chi_{a_0} chi_{a_r}),  tau(chi_{a_0} S_r),  tau(S_0^* S_r)
  2. The 2x2 STD(2) Gram matrix G_std(r) between petal 0 and petal r (r = 0, 1, 2, ...):
       tau(Delta_0 Delta_r),  tau(Delta_0 T_r),  tau(T_0^* T_r)
  3. CHECK WHICH EXACT LINEAR IDENTITIES COUPLE `G_sign` AND `G_std` AT r = 0 AND r = 1!!
     Once we see those 4 exact rational numbers (at r = 0 and r = 1!), the ENTIRE proof for ALL odd k >= 3
     reduces to a 10-line elementary trace/Cauchy-Schwarz proof!
"""
from __future__ import annotations

import math
import sys
from collections import defaultdict
from pathlib import Path
import numpy as np
import cvxpy as cp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe7b_j5_symmetrized_npa as p7b  # noqa: E402

PERMS = p7b.PERMS


def inspect_exact_6_per_petal_gram(k_rim: int = 5):
    """
    Build the exact 6-per-petal basis on Flower J_k:
      For each petal i = 0..k-1:
        u_i = chi_{a_i}                        (SIGN(1), 1 op)
        v_i = chi_{a_i} chi_{b_i}              (SIGN(1), 1 op)
        d_{i,c} = Delta_{i,c}  (c = 0, 1, 2; sum_c = 0 -> STD(2), 2 indep ops)
        t_{i,c} = T_{i,c} - (1/3) v_i  (c = 0, 1, 2; sum_c = 0 -> STD(2), 2 indep ops)
      Note: A_{i,c} = P_{(a_i,c_i),c} - P_{(a_i,d_i),c} = -(Delta_{i-1,c} + Delta_{i,c})!
      And D_{a_i, c} = (1/3) u_i + D_{a_i, c}^{std}!
      CHECK THE EXACT RELATION BETWEEN A_{i, c} AND D_{a_i, c}!!
        At vertex a_i, let (s, p, q) = colors of (b_i, c_i, d_i).
        D_{a_i, 0} = Q_{(0,1,2)} - Q_{(0,2,1)}
        D_{a_i, 1} = Q_{(1,2,0)} - Q_{(1,0,2)}
        D_{a_i, 2} = Q_{(2,0,1)} - Q_{(2,1,0)}
        Compute A_{i, 0} = 1[p=0] - 1[q=0]:
          (0,1,2): 0, (0,2,1): 0
          (1,2,0): -1, (1,0,2): +1   -> -D_{a_i, 1}!
          (2,0,1): +1, (2,1,0): -1   -> +D_{a_i, 2}!
        SO A_{i, 0} == D_{a_i, 2} - D_{a_i, 1}!!
        A_{i, 1} == D_{a_i, 0} - D_{a_i, 2}!!
        A_{i, 2} == D_{a_i, 1} - D_{a_i, 0}!!
      WAIT A SECOND!! THAT MEANS:
        D_{a_i, 0} - D_{a_i, 1} = -(A_{i, 0} + 2 A_{i, 1}) / 3 ? Check:
          D_2 - D_1 = A_0, D_0 - D_2 = A_1 => D_0 - D_1 = A_0 + A_1 = -A_2!!
          AND sum_c D_c = chi_{a_i} = u_i!!
          SO:
            D_{a_i, 0} = (u_i + A_{i, 1} - A_{i, 2}) / 3!!
            D_{a_i, 1} = (u_i + A_{i, 2} - A_{i, 0}) / 3!!
            D_{a_i, 2} = (u_i + A_{i, 0} - A_{i, 1}) / 3!!
      **WHOA!! `D_{a_i, c}` IS COMPLETELY DETERMINED BY `u_i = chi_{a_i}` AND `A_{i, c} = -(Delta_{i-1,c} + Delta_{i,c})`!!**
      THAT'S WHY `2_Da+Delta` HAD EXACTLY `3` EFFECTIVE DIMENSIONS PER PETAL (`u_i` + 2 indep `Delta_{i, c}`)!!
    """
    # NOW CHECK EVERY EXACT IDENTITY AT DISTANCE r = 0 AND r = 1 FOR (u_i, v_i, d_{i,c}, t_{i,c})!!
    # Let's check BOTH symbolically in our exact J_5 / J_7 orbit system AND verify what linear constraints
    # relate:
    #   alpha_r = tau(u_0 u_r)            (r = 0..k-1, anti-periodic: alpha_{k-r} = -alpha_r!)
    #   beta_r  = Re tau(u_0 v_r)
    #   gamma_r = Re tau(v_0^* v_r)
    #   delta_r = tau(d_{0,0} d_{r,0})    (note: by S_3 symmetry, tau(d_{0,c} d_{r,c'}) = (3/2 delta_{c,c'} - 1/2) delta_r!)
    #   eps_r   = Re tau(d_{0,0} t_{r,0})
    #   zeta_r  = Re tau(t_{0,0}^* t_{r,0})
    # WAIT A SECOND!! CHECK WHETHER `u_0` AND `v_r` ARE ALREADY COMPLETELY FIXED AT r = 0, AND CHECK `tau(v_0^* v_1)`!!
    # COMPUTE `v_0^* v_0` FIRST (at r = 0)!!
    #   v_0 = chi_{a_0} chi_{b_0}.
    #   v_0^* v_0 = chi_{b_0} chi_{a_0}^2 chi_{b_0} = chi_{b_0} I chi_{b_0} = I!!
    #   SO gamma_0 == tau(v_0^* v_0) == 1 IDENTICALLY!!
    #   AND alpha_0 == tau(u_0^2) == tau(chi_{a_0}^2) == 1 IDENTICALLY!!
    # NOW COMPUTE `tau(t_{0,c}^* t_{0,c})` AT r = 0!!
    #   T_{0, c} = D_{a_0, c} chi_{b_0}.
    #   T_{0, c}^* T_{0, c} = chi_{b_0} D_{a_0, c}^2 chi_{b_0} = chi_{b_0} P_{(a_0, b_0), c} chi_{b_0} = P_{(a_0, b_0), c}!!
    #   (Because P_{(a_0, b_0), c} COMMUTES with chi_{b_0}, and chi_{b_0}^2 = I!!)
    #   AND for c != c': T_{0, c}^* T_{0, c'} = chi_{b_0} (D_{a_0, c} D_{a_0, c'}) chi_{b_0} = 0!!
    #   SO tau(T_{0, c}^* T_{0, c'}) = delta_{c, c'} * (1/3)!!
    #   Wait: then tau(t_{0,0}^* t_{0,0}) = tau((T_{0,0} - v_0/3)^* (T_{0,0} - v_0/3)) = 1/3 - 2/9 + 1/9 = 2/9!!
    # NOW COMPUTE `tau(A_{0, 0}^2)` AT r = 0!!
    #   A_{0, 0} = P_{(a_0, c_0), 0} - P_{(a_0, d_0), 0}.
    #   A_{0, 0}^2 = P_{(a_0, c_0), 0} + P_{(a_0, d_0), 0} = I - P_{(a_0, b_0), 0} => tau(A_{0, 0}^2) = 2/3!!
    #   Recall A_{0, 0} = -(Delta_{-1, 0} + Delta_{0, 0})!!
    #   SO:
    #     tau((Delta_{-1, 0} + Delta_{0, 0})^2) = 2 delta_0 + 2 delta_1 == 2/3  ==>  delta_0 + delta_1 == 1/3!!
    # **WAIT A SECOND!! STOP EVERYTHING!! CHECK `tau(Delta_{0, 0}^2)`!!**
    #   Delta_{0, 0} = P_{(c_0, c_1), 0} - P_{(d_0, d_1), 0}.
    #   Since P_{(c_0, c_1), 0} has trace 1/3, Delta_{0, 0}^2 = P_c + P_d - P_c P_d - P_d P_c,
    #   SO delta_0 = tau(Delta_{0,0}^2) = 2/3 - 2 tau(P_{(c_0,c_1),0} P_{(d_0,d_1),0}) <= 2/3!!
    # NOW COMPUTE THE **MAGIC ADJACENT-PETAL IDENTITY AT r = 1** FOR `T_{0, c}^* T_{1, c'}`!!
    #   T_{0, c} = D_{a_0, c} chi_{b_0},   T_{1, c'} = D_{a_1, c'} chi_{b_1}.
    #   Look at `tau(T_{0, c}^* T_{1, c'}) = tau(chi_{b_0} D_{a_0, c} D_{a_1, c'} chi_{b_1}) = tau(D_{a_0, c} D_{a_1, c'} chi_{b_1} chi_{b_0})`!
    #   HOLD EVERYTHING!! COMPUTE `chi_{b_1} chi_{b_0}` ON THE CENTRAL RIM EDGE e = (b_0, b_1)!!
    #   Let's check ALL 4 products at r = 0 and r = 1 directly via Python on our exact J_5 & J_7 systems!!
    G = p7b.build_flower(k_rim)
    verts = sorted(G.nodes()); inc = {v: sorted(G.neighbors(v)) for v in verts}
    edge_compat = {}
    for u, v in G.edges():
        edge_compat[(u, v)] = (inc[u].index(v), inc[v].index(u))
        edge_compat[(v, u)] = (inc[v].index(u), inc[u].index(v))

    # Build exact 6-per-petal basis vectors inside the SPOKES-ONLY space and compute exact linear relations!
    spokes = [(4*i, 4*i+1) for i in range(k_rim)] + [(4*i+1, 4*i) for i in range(k_rim)]
    v_tuples = sorted(set(spokes))
    ops = [()] + [((v, pi),) for v in verts for pi in range(6)]
    for vt in v_tuples:
        u, v = vt; su, sv = edge_compat[(u, v)]
        ops.extend([((u, pi), (v, si)) for pi, p in enumerate(PERMS) for si, s in enumerate(PERMS) if p[su] == s[sv]])
    op_to_idx = {op: i for i, op in enumerate(ops)}; N = len(ops)

    # Check exact identities in ANY quantum-commuting 3EC using our exact J_k nullspace!
    # Compute the exact projection of x0 + Z_null @ y onto our 6 Fourier-mode coordinates at EVERY anti-periodic mode theta!
    from networkx.algorithms import isomorphism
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
    for vt in v_tuples:
        u, v = vt; su, sv = edge_compat[(u, v)]
        ops_vt = [((u, pi), (v, si)) for pi, p in enumerate(PERMS) for si, s in enumerate(PERMS) if p[su] == s[sv]]
        by_pref = defaultdict(list); by_suf = defaultdict(list)
        for op in ops_vt: oid = op_to_idx[op]; by_pref[op[:-1]].append(oid); by_suf[op[1:]].append(oid)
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

    def sgn_perm(p): return 1.0 if p in ((0,1,2), (1,2,0), (2,0,1)) else -1.0
    def vec_u(i):
        v = np.zeros(N); a = 4*i
        for pi, p in enumerate(PERMS): v[op_to_idx[((a, pi),)]] = sgn_perm(p)
        return v
    def vec_D_a(i, c_col):
        v = np.zeros(N); a = 4*i
        for pi, p in enumerate(PERMS):
            if p[0] == c_col: v[op_to_idx[((a, pi),)]] = sgn_perm(p)
        return v
    def vec_Delta(i, c_col):
        v = np.zeros(N); c_v, d_v = 4*i+2, 4*i+3; j = (i + 1) % k_rim
        cn = 4*j+2 if i < k_rim - 1 else 4*j+3; dn = 4*j+3 if i < k_rim - 1 else 4*j+2
        sc = inc[c_v].index(cn); sd = inc[d_v].index(dn)
        for pi, p in enumerate(PERMS):
            if p[sc] == c_col: v[op_to_idx[((c_v, pi),)]] += 1.0
            if p[sd] == c_col: v[op_to_idx[((d_v, pi),)]] -= 1.0
        return v
    def vec_T(i, c_col):
        v = np.zeros(N); a, b = 4*i, 4*i+1
        bm, bp = 4*((i-1)%k_rim)+1, 4*((i+1)%k_rim)+1
        ord_b = [inc[b].index(a), inc[b].index(bm), inc[b].index(bp)]
        for pi, p in enumerate(PERMS):
            if p[0] != c_col: continue
            sp_a = sgn_perm(p)
            for si, s in enumerate(PERMS):
                sb = (s[ord_b[0]], s[ord_b[1]], s[ord_b[2]])
                if sb[0] != c_col: continue
                v[op_to_idx[((a, pi), (b, si))]] = sp_a * sgn_perm(sb)
        return v

    # Helper: compute exact affine function (c0, grad_y) of Re tau(V1^* V2) on the nullspace x = x0 + Z_null @ y!
    def eval_aff(v1, v2):
        # sum_{i,j} v1[i] v2[j] x[orbit_of[i,j]]
        w = np.zeros(K_raw)
        nz1 = np.where(np.abs(v1) > 1e-12)[0]; nz2 = np.where(np.abs(v2) > 1e-12)[0]
        for i in nz1:
            for j in nz2: w[orbit_of[i, j]] += v1[i] * v2[j]
        c0 = float(w @ x0)
        g = w @ Z_null
        return c0, g

    # Collect the 6 scalar correlation sequences at r = 0, 1, ..., k//2!
    #   alpha_r = <u_0, u_r>
    #   beta_r  = <u_0, v_r>    where v_r = T_{r,0} + T_{r,1} + T_{r,2} = chi_{a_r} chi_{b_r}
    #   gamma_r = <v_0, v_r>
    #   delta_r = <Delta_{0,0}, Delta_{r,0}>
    #   eps_r   = <Delta_{0,0}, T_{r,0}^{std}>
    #   zeta_r  = <T_{0,0}^{std}, T_{r,0}^{std}>
    #   ALSO check cross-coupling between A_{0,0} and T_{r,0}^{std} AND BETWEEN {alpha,beta,gamma} and {delta,eps,zeta}!!
    u_vecs = [vec_u(i) for i in range(k_rim)]
    v_vecs = [vec_T(i, 0) + vec_T(i, 1) + vec_T(i, 2) for i in range(k_rim)]
    d_vecs = [vec_Delta(i, 0) for i in range(k_rim)]
    t_vecs = [vec_T(i, 0) - (1.0/3.0) * v_vecs[i] for i in range(k_rim)]
    t1_vecs = [vec_T(i, 1) - (1.0/3.0) * v_vecs[i] for i in range(k_rim)]

    print(f"=== EXACT AFFINE CORRELATIONS ON FLOWER J_{k_rim} (const vs free-var dependence!) ===", flush=True)
    # Track all affine functionals to discover EXACT LINEAR RELATIONS among them!!
    funcs = {}
    for r in range(k_rim // 2 + 1):
        for nm, a1, a2 in [
            (f"alpha_{r}=<u0,u{r}>", u_vecs[0], u_vecs[r]),
            (f"beta_{r} =<u0,v{r}>", u_vecs[0], v_vecs[r]),
            (f"gamma_{r}=<v0,v{r}>", v_vecs[0], v_vecs[r]),
            (f"delta_{r}=<d0,d{r}>", d_vecs[0], d_vecs[r]),
            (f"epsR_{r} =<d0,t{r}>", d_vecs[0], t_vecs[r]),
            (f"epsL_{r} =<d{r},t0>", d_vecs[r], t_vecs[0]),
            (f"zeta_{r} =<t0,t{r}>", t_vecs[0], t_vecs[r]),
        ]:
            c0, g = eval_aff(a1, a2)
            gn = float(np.linalg.norm(g))
            funcs[nm] = (c0, g)
            if gn < 1e-10:
                print(f"  EXACT CONSTANT: {nm:20s} == {c0:+.8f}", flush=True)
            else:
                print(f"  variable:       {nm:20s}  (x0={c0:+.5f}, ||grad||={gn:.4f})", flush=True)

    # NOW FIND ALL EXACT LINEAR RELATIONS AMONG THESE CORRELATIONS!!
    fnames = list(funcs.keys())
    M_aff = np.vstack([np.append(funcs[nm][1], funcs[nm][0]) for nm in fnames])  # (F, n_free + 1)
    # Wait: a linear relation sum_j c_j f_j == const holds iff sum_j c_j g_j == 0!
    G_mat = np.vstack([funcs[nm][1] for nm in fnames])  # (F, n_free)
    c0_vec = np.array([funcs[nm][0] for nm in fnames])
    U_l, s_l, _ = np.linalg.svd(G_mat, full_matrices=True)
    rk_g = int(np.sum(s_l > 1e-9 * s_l[0]))
    null_rels = U_l[:, rk_g:].T  # each row c satisfies c @ G_mat == 0 => c @ f == c @ c0_vec!
    print(f"\n  Found {null_rels.shape[0]} EXACT LINEAR RELATIONS among the {len(fnames)} correlations (rk={rk_g})!", flush=True)
    # Clean them via RREF of null_rels!
    # Quick Gauss-Jordan on null_rels
    R = null_rels.copy()
    m_r, n_c = R.shape
    row = 0
    for col in range(n_c):
        if row >= m_r: break
        piv = row + int(np.argmax(np.abs(R[row:, col])))
        if abs(R[piv, col]) < 1e-8: continue
        R[[row, piv]] = R[[piv, row]]
        R[row] /= R[row, col]
        for r2 in range(m_r):
            if r2 != row and abs(R[r2, col]) > 1e-10:
                R[r2] -= R[r2, col] * R[row]
        row += 1
    for r in range(row):
        terms = [(fnames[c].split("=")[0].strip(), round(float(R[r, c]), 6)) for c in range(n_c) if abs(R[r, c]) > 1e-6]
        rhs = round(float(R[r] @ c0_vec), 6)
        if len(terms) >= 2:
            s_lhs = " + ".join(f"({val:+.4g})*{nm}" for nm, val in terms)
            print(f"    EXACT IDENTITY: {s_lhs} == {rhs:+.6f}", flush=True)


def main():
    inspect_exact_6_per_petal_gram(5)
    inspect_exact_6_per_petal_gram(7)


if __name__ == "__main__":
    main()
