#!/usr/bin/env python3
"""
Phase 7 Probe 7H-v3 — CHECK IF `SPOKES ONLY` (NO RIM 2-PATHS, NO NONNEGATIVITY!)
KILLS ALL ISAACS FLOWER SNARKS J_3, J_5, J_7, J_9, J_11 (WITH J_4, J_6, J_8 CONTROLS!)
AND PRINT THE EXACT HUMAN-READABLE POSITION-SPACE OPERATORS IN THE 2-DIM SIGN(1) & STD2 BLOCKS!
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


def test_spokes_only(k_rim: int, inspect_ops: bool = False):
    t0 = time.perf_counter()
    G = p7b.build_flower(k_rim)
    verts = sorted(G.nodes()); V = len(verts); inc = {v: sorted(G.neighbors(v)) for v in verts}
    edge_compat = {}
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        edge_compat[(u, v)] = (su, sv); edge_compat[(v, u)] = (sv, su)

    # ONLY SPOKES (a_i, b_i) and (b_i, a_i) — ZERO RIM 2-PATHS!
    spokes = [(4*i, 4*i+1) for i in range(k_rim)] + [(4*i+1, 4*i) for i in range(k_rim)]
    v_tuples = sorted(set(spokes))

    ops = [()] + [((v, pi),) for v in verts for pi in range(6)]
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
    unique_blocks = []; seen_sigs = []
    for Qb in blocks_Q:
        e1 = np.sort(np.linalg.eigvalsh(Qb.T @ R1 @ Qb))
        e2 = np.sort(np.linalg.eigvalsh(Qb.T @ R2 @ Qb))
        if not any(sz0 == Qb.shape[1] and np.max(np.abs(e1 - s1)) < 1e-7 and np.max(np.abs(e2 - s2)) < 1e-7 for sz0, s1, s2 in seen_sigs):
            seen_sigs.append((Qb.shape[1], e1, e2)); unique_blocks.append(Qb)

    y_p = cp.Variable(n_free); t_p = cp.Variable(); cons_p = [t_p <= 1.0]
    for Qb in unique_blocks:
        bsz = Qb.shape[1]; M_blk = np.zeros((bsz * bsz, K_raw))
        for k in range(K_raw):
            mem = orbit_members[k]
            aa = np.array([m[0] for m in mem], dtype=np.int32); bb = np.array([m[1] for m in mem], dtype=np.int32)
            Qa = Qb[aa]; Qb_m = Qb[bb]; dm = (aa == bb); S = np.zeros((bsz, bsz))
            if np.any(dm): S += Qa[dm].T @ Qa[dm]
            if np.any(~dm): C = Qa[~dm].T @ Qb_m[~dm]; S += C + C.T
            if np.max(np.abs(S)) > 1e-13: M_blk[:, k] = S.ravel()
        B0 = 0.5 * ((M_blk @ x0).reshape((bsz, bsz)) + (M_blk @ x0).reshape((bsz, bsz)).T)
        M_free = M_blk @ Z_null
        nz_cols = np.where(np.max(np.abs(M_free), axis=0) > 1e-12)[0]
        if len(nz_cols) == 0: cons_p.append(t_p <= float(np.linalg.eigvalsh(B0)[0]))
        else: cons_p.append(B0 + cp.reshape(M_free[:, nz_cols] @ y_p[nz_cols], (bsz, bsz), order="C") >> t_p * np.eye(bsz))

    prob_p = cp.Problem(cp.Maximize(t_p), cons_p)
    prob_p.solve(solver=cp.CLARABEL)
    tv = float(t_p.value)
    tag = "3EC  " if k_rim % 2 == 0 else "SNARK"
    verdict = "INFEASIBLE (PURE PSD!!)" if tv < -1e-6 else "FEASIBLE"
    print(f"  [SPOKES-ONLY PURE-PSD J_{k_rim:2d} ({tag})] V={V:2d} N={N:3d} free={n_free:2d} max_blk={max(Q.shape[1] for Q in unique_blocks):2d} | t_opt={tv:+.7f} | k^2*|t|={k_rim**2*abs(tv):.4f} | {verdict} ({time.perf_counter()-t0:.2f}s)", flush=True)

    # Also test: ONLY THE PURELY COMMUTING SPOKES? Wait: check the 2-dim SIGN(1) operator explicitly on J_5!
    if inspect_ops and tv < -1e-6:
        print(f"    --- Inspecting the EXACT petal-0 coefficients of the active SOS vectors on J_{k_rim} ---", flush=True)
        for bi, c_psd in enumerate(cons_p[1:]):
            D = c_psd.dual_value
            if D is None or np.ndim(D) < 2: continue
            D = 0.5 * (D + D.T)
            if float(np.trace(D)) < 1e-3: continue
            ev, evec = np.linalg.eigh(D)
            v = unique_blocks[bi] @ evec[:, -1]
            # Show nonzero entries on petal 0 (vertices 0,1,2,3 and spokes (0,1),(1,0))!
            p0 = [(ops[i], round(float(v[i]), 4)) for i in range(N) if abs(v[i]) > 0.02 and all(vp[0] in (0,1,2,3) for vp in ops[i])]
            if p0:
                print(f"      blk={bi:2d} (sz={unique_blocks[bi].shape[1]}, Tr={np.trace(D):.4f}): petal-0 nonzero ({len(p0)} ops):", flush=True)
                for op, val in p0[:8]:
                    print(f"        {str(op):34s}: {val:+.4f}", flush=True)


def main():
    print("=== Probe 7H-v3: SPOKES-ONLY PURE-PSD (ZERO RIM-L2, ZERO NN!) ON J_4..J_13 ===", flush=True)
    for k in (4, 5, 6, 7, 8, 9, 11, 13):
        test_spokes_only(k, inspect_ops=(k == 5))


if __name__ == "__main__":
    main()
