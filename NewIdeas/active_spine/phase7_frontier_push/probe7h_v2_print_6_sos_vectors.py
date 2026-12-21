#!/usr/bin/env python3
"""
Phase 7 Probe 7H-v2 — PRINT THE EXACT 6 RANK-1 SUM-OF-SQUARES OPERATORS KILLING FLOWER J_5
(AND J_7, J_9 WITH PURE PSD use_nn=False!) TO REVERSE-ENGINEER THE UNIVERSAL PROOF FOR ALL J_{2m+1}!
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import defaultdict
from pathlib import Path
import numpy as np
import cvxpy as cp
import networkx as nx
from networkx.algorithms import isomorphism
from scipy.linalg import qr

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe7b_j5_symmetrized_npa as p7b  # noqa: E402
import probe7f_v3_j6_control_and_j9 as p7f3  # noqa: E402

PERMS = p7b.PERMS
PERM_TO_IDX = p7b.PERM_TO_IDX


def test_pure_psd_and_print_sos(k_rim: int, print_vectors: bool = False):
    t0 = time.perf_counter()
    G = p7b.build_flower(k_rim)
    verts = sorted(G.nodes()); V = len(verts); inc = {v: sorted(G.neighbors(v)) for v in verts}
    edge_compat = {}
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        edge_compat[(u, v)] = (su, sv); edge_compat[(v, u)] = (sv, su)

    p2, _, sp, _ = p7f3.flower_tuples(k_rim)
    v_tuples = sorted(set(p2 + sp))
    ops = [()] + [((v, pi),) for v in verts for pi in range(6)]
    N1_end = len(ops)
    ops_by_vt = {}
    for vt in v_tuples:
        u, v = vt; su, sv = edge_compat[(u, v)]
        cur = [((u, pi), (v, si)) for pi, p in enumerate(PERMS) for si, s in enumerate(PERMS) if p[su] == s[sv]]
        ops_by_vt[vt] = cur; ops.extend(cur)
    op_to_idx = {op: i for i, op in enumerate(ops)}; N = len(ops)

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
    orbit_w = np.array([sum(1 if a == b else 2 for a, b in mem) for mem in orbit_members], dtype=np.int64)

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
        key = tuple((k, c // g) for k, c in items)
        eq_dict[key] = rhs_int // g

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
        by_pref = defaultdict(list); by_suf = defaultdict(list)
        for op in ops_by_vt[vt]:
            oid = op_to_idx[op]; by_pref[op[:-1]].append(oid); by_suf[op[1:]].append(oid)
        for par_op, oids in list(by_pref.items()) + list(by_suf.items()):
            pid = op_to_idx[par_op]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[pid, j])] -= 1; add_int_eq(d, 0)

    # Deduplicate linear equations via QR BEFORE solving dual!
    eq_items = list(eq_dict.items())
    A_raw = np.zeros((len(eq_items), K_raw)); b_raw = np.zeros(len(eq_items))
    for r, (key, rhs) in enumerate(eq_items):
        for k, c in key: A_raw[r, k] = c
        b_raw[r] = rhs
    _, R_qr, P_qr = qr(A_raw.T, mode="economic", pivoting=True)
    rk_eq = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * np.max(np.abs(np.diag(R_qr)))))
    A_ind = A_raw[P_qr[:rk_eq]]; b_ind = b_raw[P_qr[:rk_eq]]

    # Primal check WITH use_nn=False (PURE PSD!) via nullspace!
    x0, _, _, _ = np.linalg.lstsq(A_ind, b_ind, rcond=None)
    _, _, Vt_a = np.linalg.svd(A_ind, full_matrices=True)
    Z_null = Vt_a[rk_eq:].T; n_free = Z_null.shape[1]

    rng = np.random.default_rng(12345)
    H_comm = np.zeros((N, N)); ar = np.arange(N)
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

    r1 = rng.normal(size=K_raw); R1 = r1[orbit_of]
    r2 = rng.normal(size=K_raw); R2 = r2[orbit_of]
    unique_blocks = []; seen_sigs = []; block_mult = []
    for Qb in blocks_Q:
        e1 = np.sort(np.linalg.eigvalsh(Qb.T @ R1 @ Qb))
        e2 = np.sort(np.linalg.eigvalsh(Qb.T @ R2 @ Qb))
        found = -1
        for bi, (sz0, s1, s2) in enumerate(seen_sigs):
            if sz0 == Qb.shape[1] and np.max(np.abs(e1 - s1)) < 1e-7 and np.max(np.abs(e2 - s2)) < 1e-7:
                found = bi; break
        if found == -1:
            seen_sigs.append((Qb.shape[1], e1, e2)); unique_blocks.append(Qb); block_mult.append(1)
        else:
            block_mult[found] += 1

    # 1. Solve PURE PSD PRIMAL (NO nonnegativity constraints at all!): max t s.t. B_b(x0 + Z y) >> t I
    y_p = cp.Variable(n_free); t_p = cp.Variable()
    cons_p = [t_p <= 1.0]
    M_blks = []
    for Qb in unique_blocks:
        bsz = Qb.shape[1]; M_blk = np.zeros((bsz * bsz, K_raw))
        for k in range(K_raw):
            mem = orbit_members[k]
            aa = np.array([m[0] for m in mem], dtype=np.int32)
            bb = np.array([m[1] for m in mem], dtype=np.int32)
            Qa = Qb[aa]; Qb_m = Qb[bb]; dm = (aa == bb)
            S = np.zeros((bsz, bsz))
            if np.any(dm): S += Qa[dm].T @ Qa[dm]
            if np.any(~dm): C = Qa[~dm].T @ Qb_m[~dm]; S += C + C.T
            if np.max(np.abs(S)) > 1e-13: M_blk[:, k] = S.ravel()
        M_blks.append((bsz, M_blk))
        B0 = 0.5 * ((M_blk @ x0).reshape((bsz, bsz)) + (M_blk @ x0).reshape((bsz, bsz)).T)
        M_free = M_blk @ Z_null
        nz_cols = np.where(np.max(np.abs(M_free), axis=0) > 1e-12)[0]
        if len(nz_cols) == 0: cons_p.append(t_p <= float(np.linalg.eigvalsh(B0)[0]))
        else: cons_p.append(B0 + cp.reshape(M_free[:, nz_cols] @ y_p[nz_cols], (bsz, bsz), order="C") >> t_p * np.eye(bsz))

    prob_p = cp.Problem(cp.Maximize(t_p), cons_p)
    prob_p.solve(solver=cp.CLARABEL)
    # Extract dual matrices directly from the PSD constraints of prob_p!!
    # Note: cons_p[1:] are the PSD constraints!
    print(f"  [PURE PSD (NO NN!) J_{k_rim:2d}] V={V:2d} N={N:3d} free={n_free:2d} | t_opt={t_p.value:+.7f} | k^2*|t|={k_rim**2 * abs(t_p.value):.4f} ({time.perf_counter()-t0:.2f}s)", flush=True)

    # Print active dual blocks & exact operator anatomy!
    if print_vectors:
        print(f"    --- Exact Active Dual SOS Blocks for J_{k_rim} (PURE PSD, ZERO NN!) ---", flush=True)
        # Find the Möbius shift generator g_shift in auts: maps 4*i -> 4*((i+1)%k) for all i!
        g_shift = None
        for g in auts:
            if all(g[4*i] == 4*((i+1)%k_rim) and g[4*i+1] == 4*((i+1)%k_rim)+1 for i in range(k_rim)):
                # Check if c_0 -> c_1 (preserving or flipping)
                if g[2] == 6:
                    g_shift = g; break
        P_shift = np.zeros((N, N))
        if g_shift is not None:
            l1_sh = {(v, pi): act_v_perm(g_shift, PERMS[0], v, pi) for v in verts for pi in range(6)}
            sh_arr = np.array([op_to_idx[tuple(l1_sh[vp] for vp in op)] for op in ops], dtype=np.int32)
            P_shift[sh_arr, ar] = 1.0
        # Also build flip c <-> d generator g_flip: maps 4*i -> 4*i, 4*i+1 -> 4*i+1, 4*i+2 <-> 4*i+3 (wait: g_shift^k IS c<->d flip!!)
        P_flip = np.linalg.matrix_power(P_shift, k_rim) if g_shift is not None else np.eye(N)
        P_swap = np.zeros((N, N)); P_swap[group_perms[1], ar] = 1.0
        P_3cyc = np.zeros((N, N)); P_3cyc[group_perms[3], ar] = 1.0

        for bi, c_psd in enumerate(cons_p[1:]):
            D = c_psd.dual_value
            if D is None or np.ndim(D) < 2: continue
            D = 0.5 * (D + D.T)
            tr_d = float(np.trace(D))
            if tr_d < 1e-4: continue
            ev, evec = np.linalg.eigh(D)
            rk_d = int(np.sum(ev > 1e-3 * ev[-1]))
            Qb = unique_blocks[bi]; bsz = Qb.shape[1]
            v_top = Qb @ evec[:, -1]
            # Check eigenvalue of P_flip (= +-1: +1 periodic, -1 ANTI-PERIODIC!), and Re(v^T P_shift v) = cos(theta)!
            flip_val = float(v_top @ (P_flip @ v_top))
            cos_th = float(v_top @ (P_shift @ v_top))
            sw_val = float(v_top @ (P_swap @ v_top))
            c3_val = float(v_top @ (P_3cyc @ v_top))
            # Check weights on (I, a, b, c/d, rim_L2, spoke_L2)
            w_a = float(sum(v_top[op_to_idx[((4*i, p),)]]**2 for i in range(k_rim) for p in range(6)))
            w_b = float(sum(v_top[op_to_idx[((4*i+1, p),)]]**2 for i in range(k_rim) for p in range(6)))
            w_cd = float(sum(v_top[op_to_idx[((4*i+t, p),)]]**2 for i in range(k_rim) for t in (2,3) for p in range(6)))
            w_rim = float(sum(v_top[op_to_idx[op]]**2 for vt in p2 for op in ops_by_vt[vt]))
            w_sp = float(sum(v_top[op_to_idx[op]]**2 for vt in sp for op in ops_by_vt[vt]))
            print(f"      blk={bi:2d} sz={bsz:2d} rk={rk_d} Tr={tr_d:.4f} | flip={flip_val:+.2f} cos(th)={cos_th:+.4f} | sw={sw_val:+.2f} 3c={c3_val:+.2f} | wt(a,b,cd,rim,sp)=({w_a:.2f},{w_b:.2f},{w_cd:.2f},{w_rim:.2f},{w_sp:.2f})", flush=True)


def main():
    print("=== Probe 7H-v2: PURE PSD (ZERO NN!) Scaling & Exact Bloch-Mode Anatomy on J_5, J_7, J_9, J_11 ===", flush=True)
    for k in (5, 7, 9, 11):
        test_pure_psd_and_print_sos(k, print_vectors=(k in (5, 7)))


if __name__ == "__main__":
    main()
