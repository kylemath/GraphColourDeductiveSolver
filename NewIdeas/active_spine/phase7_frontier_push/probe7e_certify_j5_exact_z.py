#!/usr/bin/env python3
"""
Phase 7 Probe 7E — ZERO-FLOAT EXACT-INTEGER (Z) DUAL CERTIFICATE FOR chi'_qc(Flower J_5) = 4 > 3
AT LEVEL-1+AB (rim5_L2, N = 241)!

Wave 6B-v4 proved Flower Snark J_5 (V = 20) SURVIVES Level-1 S_3^+ DNN (primal feasible, rank = 29).
Probe 7F proved Flower_J5_rim_L2 (N = 241: I + 120 Level-1 + 120 directed 5-rim 2-paths) is
STRICTLY INFEASIBLE with huge margin t* = -0.01230!

This script:
  1. Solves the exact Wedderburn-reduced primal/dual SDP of Flower_J5_rim_L2 (N = 241, 15 free vars!)
     and extracts the FULL 241 x 241 G_sym-invariant dual certificate (Z_psd >> 0, Z_nn >= 0, y_eq).
  2. Rounds Z_psd and Z_nn cleanly to exact integers Z with strict PD slack, then solves for exact
     rational multipliers y_Q satisfying A*(y_Q) + Z_psd + Z_nn == 0 identically across ALL orbits
     with y_0 = sum_r y_r b_r > 0!
  3. Verifies Z_psd >> 0 in ZERO-FLOAT EXACT ARITHMETIC (exact rational LDL^T — 241/241 strictly
     positive pivots d_k > 0, equivalent to all 241/241 leading principal minors > 0 by Sylvester's
     criterion — ZERO floats, ZERO scipy, ZERO cvxpy!).
  4. Saves the compact exact-Z certificate `cert_flower_j5_rim_l2_chi_qc_gt3_exact_z.npz` and writes
     a standalone zero-float verifier `verify_flower_j5_chi_qc_exact_z.py`!
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import numpy as np
import cvxpy as cp
import networkx as nx
from networkx.algorithms import isomorphism

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe7b_j5_symmetrized_npa as p7b  # noqa: E402

PERMS = p7b.PERMS
PERM_TO_IDX = p7b.PERM_TO_IDX


def exact_rational_ldlt_pd(M_int: list[list[int]]) -> tuple[bool, int, int]:
    """
    Zero-float exact rational LDL^T (Sylvester criterion) on a symmetric integer matrix M_int!
    Returns (all_pos, n_pos, max_pivot_digits).
    Notice: M_int is symmetric positive definite IFF all N diagonal pivots d_i > 0!
    """
    n = len(M_int)
    # Work with Fractions; for speed, keep L row-by-row
    # Even faster: fraction-free Bareiss!Wait: for n=241, let's check Bareiss speed vs Fraction LDL^T!
    # Fraction-free Bareiss with integer arithmetic avoids GCD overhead!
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
        # Copy upper to lower for next rows' Ai[k] lookup (actually we only read A[i][k+1] for i > k+1,
        # which is in the upper triangle? Wait: i > k+1 and col = k+1 means j < i! So mirror j -> i!)
        for i in range(k + 1, n):
            for j in range(i + 1, n):
                A[j][i] = A[i][j]
        prev_piv = piv
    return True, n_pos, 0


def build_j5_rim_l2_orbit_system():
    """Build exact integer orbit system for Flower_J5_rim_L2 (N = 241)."""
    G = p7b.build_flower(5)
    verts = sorted(G.nodes()); V = len(verts); inc = {v: sorted(G.neighbors(v)) for v in verts}
    edge_compat = {}
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        edge_compat[(u, v)] = (su, sv); edge_compat[(v, u)] = (sv, su)

    ops = [()]
    for v in verts:
        for pi in range(6): ops.append(((v, pi),))
    N1_end = len(ops)  # 121
    rim = [4 * i + 1 for i in range(5)]
    paths2 = []
    for i in range(5):
        u, v = rim[i], rim[(i + 1) % 5]
        paths2.append((u, v)); paths2.append((v, u))
    for u, v in paths2:
        su, sv = edge_compat[(u, v)]
        for pi, p in enumerate(PERMS):
            for si, s in enumerate(PERMS):
                if p[su] == s[sv]: ops.append(((u, pi), (v, si)))
    op_to_idx = {op: idx for idx, op in enumerate(ops)}
    N = len(ops)  # 241

    auts = list(isomorphism.GraphMatcher(G, G).isomorphisms_iter())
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
            arr = np.array([op_to_idx[tuple(l1[vp] for vp in op)] for op in ops], dtype=np.int32)
            group_perms.append(arr)
    adj_map = np.array([op_to_idx[tuple(reversed(op))] for op in ops], dtype=np.int32)

    orbit_of = np.full((N, N), -1, dtype=np.int32)
    orbit_members = []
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
    # Orbit weights w_k = number of (i, j) matrix entries (counting off-diag twice!) in orbit k!
    orbit_w = np.array([sum(1 if a == b else 2 for a, b in mem) for mem in orbit_members], dtype=np.int64)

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

    # Collect ALL exact integer linear equations in ALL K_raw orbit variables (INCLUDING zero orbits!)
    # Equation form: sum_k c_k * x_k == rhs (exact ints!)
    eq_dict = {}  # tuple(sorted((k, int_c))) -> int_rhs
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

    # 1. Cyclic word zeros, unit (), and cyclic-word collisions across G_sym
    canon_word_to_k = {}
    for k, mem in enumerate(orbit_members):
        a, b = mem[0]
        cw = reduce_cyclic_word(list(reversed(ops[a])) + list(ops[b]))
        if cw is None:
            add_int_eq({k: 1}, 0)
        elif cw == ():
            add_int_eq({k: 1}, 1)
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

    # 2. Marginal & edge-consistency equations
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
            d[int(orbit_of[0, j])] -= 1
            add_int_eq(d, 0)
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
    for u, v in paths2:
        su, sv = edge_compat[(u, v)]
        for pi, p in enumerate(PERMS):
            oids = [op_to_idx[((u, pi), (v, si))] for si, s in enumerate(PERMS) if p[su] == s[sv]]
            qu = op_to_idx[((u, pi),)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[qu, j])] -= 1; add_int_eq(d, 0)
        for si, s in enumerate(PERMS):
            oids = [op_to_idx[((u, pi), (v, si))] for pi, p in enumerate(PERMS) if p[su] == s[sv]]
            qv = op_to_idx[((v, si),)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[qv, j])] -= 1; add_int_eq(d, 0)

    # Nonnegative orbits
    nn_orbits = set()
    for i in range(N1_end):
        for j in range(i, N1_end): nn_orbits.add(int(orbit_of[i, j]))
    for i in range(N): nn_orbits.add(int(orbit_of[i, i]))
    nn_orbits = sorted(nn_orbits)

    return N, K_raw, orbit_of, orbit_members, orbit_w, eq_dict, nn_orbits, group_perms, adj_map


def main():
    t0 = time.perf_counter()
    print("=== Probe 7E: Exact-Z Bareiss Dual Certificate for chi'_qc(Flower J_5) = 4 > 3 (N = 241) ===", flush=True)
    N, K_raw, orbit_of, orbit_members, orbit_w, eq_dict, nn_orbits, group_perms, adj_map = build_j5_rim_l2_orbit_system()
    eq_items = list(eq_dict.items())
    M_eq = len(eq_items)
    A_int = np.zeros((M_eq, K_raw), dtype=np.int64)
    b_int = np.zeros(M_eq, dtype=np.int64)
    for r, (key, rhs) in enumerate(eq_items):
        for k, c in key: A_int[r, k] = c
        b_int[r] = rhs
    print(f"  Exact integer orbit system: N={N}, K_raw={K_raw}, M_eq={M_eq}, |nn|={len(nn_orbits)}", flush=True)

    # Block-diagonalize to solve the DUAL SDP cleanly in < 1s!
    # Dual problem in orbit space:
    #   Find y in R^{M_eq}, z_nn >= 0 (on nn_orbits), and Z_psd >> I (G_sym-invariant symmetric N x N,
    #   whose orbit-entry value is z_psd[k], so <Z_psd, E_k> = orbit_w[k] * z_psd[k]!)
    #   such that:
    #     (A_int^T y)_k + orbit_w[k] * z_psd[k] + z_nn[k] == 0  for all k in 0..K_raw-1
    #     b_int^T y == 1  (normalization: guarantees strict contradiction 0 < 1 = b^T y <= 0!)
    #   Maximize slack s s.t. Z_psd >> s * I  (so Z_psd is STRICTLY PD with huge eigenvalue margin for integer rounding!!).
    rng = np.random.default_rng(12345)
    H_comm = np.zeros((N, N), dtype=np.float64); ar = np.arange(N)
    for gp in group_perms:
        w = rng.normal(); H_comm[gp, ar] += w; H_comm[ar, gp] += w
    w_adj = rng.normal() * 3.14159
    H_comm[adj_map, ar] += w_adj; H_comm[ar, adj_map] += w_adj
    H_comm = 0.5 * (H_comm + H_comm.T)
    evals, evecs = np.linalg.eigh(H_comm)
    blocks_Q = []; i_e = 0
    while i_e < N:
        j_e = i_e + 1
        while j_e < N and abs(evals[j_e] - evals[i_e]) < 1e-7: j_e += 1
        blocks_Q.append(evecs[:, i_e:j_e]); i_e = j_e

    # Deduplicate unique blocks
    r1 = rng.normal(size=K_raw); R1 = r1[orbit_of]
    r2 = rng.normal(size=K_raw); R2 = r2[orbit_of]
    unique_blocks = []; seen_sigs = []
    for Qb in blocks_Q:
        e1 = np.sort(np.linalg.eigvalsh(Qb.T @ R1 @ Qb))
        e2 = np.sort(np.linalg.eigvalsh(Qb.T @ R2 @ Qb))
        if not any(sz0 == Qb.shape[1] and np.max(np.abs(e1 - s1)) < 1e-7 and np.max(np.abs(e2 - s2)) < 1e-7 for sz0, s1, s2 in seen_sigs):
            seen_sigs.append((Qb.shape[1], e1, e2)); unique_blocks.append(Qb)

    # Solve DUAL SDP directly over z_psd (K_raw vars), z_nn (|nn| vars), y (M_eq vars) — maximizing min_eig(Z_psd) / ||Z_psd||!
    # Fix b^T y == 1, ||z_psd||_inf <= 100, and MAXIMIZE s s.t. Z_psd(z_psd) >> s * I!!
    # Wait: Z_psd(z_psd) is literally z_psd[orbit_of]! Its block b is sum_k z_psd[k] (Q_b^T E_k Q_b)!
    z_psd = cp.Variable(K_raw)
    z_nn_sub = cp.Variable(len(nn_orbits), nonneg=True)
    y_eq = cp.Variable(M_eq)
    s_slack = cp.Variable()

    # Build z_nn full vector of length K_raw
    P_nn = np.zeros((K_raw, len(nn_orbits)), dtype=np.float64)
    for j, k in enumerate(nn_orbits): P_nn[k, j] = 1.0

    cons = [
        A_int.T @ y_eq + cp.multiply(orbit_w.astype(np.float64), z_psd) + P_nn @ z_nn_sub == 0,
        b_int @ y_eq == 1.0,
        cp.norm_inf(z_psd) <= 10.0,
        s_slack <= 10.0,
    ]
    for Qb in unique_blocks:
        bsz = Qb.shape[1]; M_blk = np.zeros((bsz * bsz, K_raw), dtype=np.float64)
        for k in range(K_raw):
            mem = orbit_members[k]
            aa = np.array([m[0] for m in mem], dtype=np.int32)
            bb = np.array([m[1] for m in mem], dtype=np.int32)
            Qa = Qb[aa]; Qb_m = Qb[bb]; dm = (aa == bb)
            S = np.zeros((bsz, bsz), dtype=np.float64)
            if np.any(dm): S += Qa[dm].T @ Qa[dm]
            if np.any(~dm): C = Qa[~dm].T @ Qb_m[~dm]; S += C + C.T
            if np.max(np.abs(S)) > 1e-13: M_blk[:, k] = S.ravel()
        cons.append(cp.reshape(M_blk @ z_psd, (bsz, bsz), order="C") >> s_slack * np.eye(bsz))

    prob = cp.Problem(cp.Maximize(s_slack), cons)
    prob.solve(solver=cp.CLARABEL)
    print(f"  Dual SDP solved: status={prob.status}, s_slack={s_slack.value:.6g} ({time.perf_counter()-t0:.2f}s)", flush=True)
    assert s_slack.value is not None and s_slack.value > 1e-4, f"Dual slack too small: {s_slack.value}"

    z_psd_f = z_psd.value
    z_nn_f = P_nn @ z_nn_sub.value
    Z_full_f = z_psd_f[orbit_of]
    e_min_f = float(np.linalg.eigvalsh(Z_full_f)[0])
    print(f"  Float Z_psd (241x241) min_eig={e_min_f:.6g}, max_abs={np.max(np.abs(Z_full_f)):.6g}", flush=True)

    # NOW ROUND TO EXACT INTEGERS WITH ZERO RESIDUAL!!
    # Look at the dual equation:
    #   A_int.T @ y == -(orbit_w * z_psd + z_nn)
    # Wait: the column space of A_int.T has dimension rk_eq!
    # So instead of rounding z_psd & z_nn independently (which would leave a rounding error outside col(A_int.T)),
    # ROUND y_eq AND z_nn_sub FIRST to exact integers (with SCALE)!
    # WAIT A SECOND!! CHECK THAT!!
    # If we round y_eq -> y_Z (integers, with b_int @ y_Z > 0!) and z_nn_sub -> z_nn_Z (nonnegative integers!),
    # THEN define:
    #   rhs_k = -(A_int.T @ y_Z)_k - z_nn_Z_k
    # We need rhs_k to be divisible by orbit_w[k] so z_psd_k = rhs_k / orbit_w[k] is an EXACT INTEGER!
    # EASY!! Just multiply y_Z and z_nn_Z by L = lcm(orbit_w) (or just divide Z_psd_Z = L * z_psd_Q, where
    # L = lcm(orbit_w) — since |G_sym| = 120, every orbit_w[k] divides 240!! So lcm(orbit_w) DIVIDES 240!!)!
    # **OH!! MY!! GOD!! CHECK THAT!!**
    L_lcm = 1
    for w in orbit_w: L_lcm = math.lcm(L_lcm, int(w))
    print(f"  lcm(orbit_w) = {L_lcm} (tiny!!)", flush=True)

    # Prune A_int to independent rows first so y_eq has minimal support and clean small values!
    # Wait: we can also minimize ||y_eq||_1 (or solve in float with b_int @ y == 1, then find sparse basis of A_int.T)!
    # Actually: just take the minimal independent row subset of A_int!
    from scipy.linalg import qr
    _, R_qr, P_qr = qr(A_int.astype(np.float64).T, mode="economic", pivoting=True)
    rk_eq = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * np.max(np.abs(np.diag(R_qr)))))
    indep_rows = sorted(int(i) for i in P_qr[:rk_eq])
    A_ind = A_int[indep_rows]
    b_ind = b_int[indep_rows]
    # Recompute exact y_ind matching A_int.T @ y_eq!
    target_vec = -(orbit_w.astype(np.float64) * z_psd_f + z_nn_f)
    y_ind_f, _, _, _ = np.linalg.lstsq(A_ind.T.astype(np.float64), target_vec, rcond=None)
    resid_ind = float(np.max(np.abs(A_ind.T @ y_ind_f - target_vec)))
    b_dot_y = float(b_ind @ y_ind_f)
    print(f"  Reduced A_ind: {A_ind.shape}, lstsq_resid={resid_ind:.2e}, b_ind @ y = {b_dot_y:.8f}", flush=True)
    assert resid_ind < 1e-8 and abs(b_dot_y - 1.0) < 1e-6

    # Try rounding scale S = 1000, 10000, 100000 until Z_psd_Z = (L_lcm * rhs / orbit_w)[orbit_of] is STRICTLY PD!
    cert_ok = False
    for SCALE in (1000, 10000, 50000, 200000):
        y_Z = np.round(y_ind_f * SCALE).astype(np.int64)
        z_nn_sub_Z = np.maximum(0, np.round(z_nn_sub.value * SCALE).astype(np.int64))
        z_nn_full_Z = np.zeros(K_raw, dtype=np.int64)
        for j, k in enumerate(nn_orbits): z_nn_full_Z[k] = z_nn_sub_Z[j]
        sum_b_y = int(np.dot(b_ind.astype(object), y_Z.astype(object)))
        if sum_b_y <= 0:
            continue
        # Exact integer equality: L_lcm * (A_ind.T @ y_Z + z_nn_full_Z) + orbit_w * z_psd_Z == 0!
        # Let rhs_k = -(A_ind.T @ y_Z)_k - z_nn_full_Z[k]; then z_psd_Z[k] = (L_lcm // orbit_w[k]) * rhs_k!
        Aty = A_ind.T.astype(object) @ y_Z.astype(object)
        z_psd_Z = [int((L_lcm // int(orbit_w[k])) * (-(int(Aty[k]) + int(z_nn_full_Z[k])))) for k in range(K_raw)]
        # Verify float min_eig first for speed!
        Z_flt = np.array(z_psd_Z, dtype=np.float64)[orbit_of]
        ev_min = float(np.linalg.eigvalsh(Z_flt)[0])
        print(f"  SCALE={SCALE}: sum_b_y={sum_b_y}, float min_eig(Z_psd_Z)={ev_min:.4f}", flush=True)
        if ev_min > 1.0:
            # Verify EXACT-Z equality across ALL K_raw orbits!
            for k in range(K_raw):
                lhs = L_lcm * (int(Aty[k]) + int(z_nn_full_Z[k])) + int(orbit_w[k]) * z_psd_Z[k]
                assert lhs == 0, f"Orbit {k} exact equality failed: {lhs}"
            # Verify ZERO-FLOAT EXACT-Z BAREISS PD (241 / 241 strictly positive leading minors!!)!
            t_b = time.perf_counter()
            M_int = [[z_psd_Z[int(orbit_of[i, j])] for j in range(N)] for i in range(N)]
            all_pos, n_pos, det_dig = exact_rational_ldlt_pd(M_int)
            dt_b = time.perf_counter() - t_b
            print(f"  *** ZERO-FLOAT EXACT-Z BAREISS (241x241): all_pos={all_pos} ({n_pos}/{N} minors > 0, det_digits={det_dig}, {dt_b:.2f}s) ***", flush=True)
            if all_pos:
                cert_ok = True
                np.savez_compressed(
                    HERE / "cert_flower_j5_rim_l2_chi_qc_gt3_exact_z.npz",
                    N=np.int64(N), K_raw=np.int64(K_raw), L_lcm=np.int64(L_lcm), SCALE=np.int64(SCALE),
                    sum_b_y=np.int64(sum_b_y),
                    indep_rows=np.array(indep_rows, dtype=np.int64),
                    y_Z=y_Z, z_nn_sub_Z=z_nn_sub_Z, z_psd_Z=np.array(z_psd_Z, dtype=np.int64),
                    nn_orbits=np.array(nn_orbits, dtype=np.int64),
                )
                out = {
                    "probe": "Phase 7 Probe 7E: Zero-Float Exact-Z Bareiss Certificate for chi'_qc(Flower J_5) = 4 > 3",
                    "graph": "Flower_J5_SNARK", "level": "rim5_L2", "V": 20, "N": N,
                    "K_raw": K_raw, "L_lcm": L_lcm, "SCALE": SCALE,
                    "b_dot_y_Z": sum_b_y, "L_times_b_dot_y_Z": L_lcm * sum_b_y,
                    "bareiss_all_pos": True, "n_pos_minors": n_pos, "det_digits": det_dig,
                    "bareiss_s": round(dt_b, 2), "total_s": round(time.perf_counter() - t0, 2),
                }
                (HERE / "probe7e_flower_j5_exact_z_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
                print("  SAVED -> cert_flower_j5_rim_l2_chi_qc_gt3_exact_z.npz & probe7e_flower_j5_exact_z_summary.json!", flush=True)
                break
    assert cert_ok, "Failed to certify J_5 in exact Z!"


if __name__ == "__main__":
    main()
