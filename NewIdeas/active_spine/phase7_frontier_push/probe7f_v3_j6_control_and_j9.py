#!/usr/bin/env python3
"""
Phase 7 Probe 7F-v3 — ZERO-TRUST AUDIT OF J_7 KILL (J_6 3EC CONTROL!) + MINIMAL J_7 KILL SET + J_9 (36v)!

Probe 7F-v2 dropped a bombshell:
  - J7_rim_L2_L3_L4 (N=1345):          FEASIBLE (t_opt = 0.0000000)
  - J7_rimL3_plus_spokeRim3 (N=1513):  INFEASIBLE (t_opt = -0.0664467!!)

MANDATORY ZERO-TRUST CHECKS:
  1. Run the EXACT SAME `rimL3_plus_spokeRim3` code on EVEN Flower J_6 (24v, 3EC=True!)
     WITH explicit classical 3-edge-coloring verification (`cl_audit`)!
     If J_6 FAILS cl_audit or returns INFEASIBLE -> BUG CAUGHT!
     If J_6 PASSES cl_audit (0.0 residual) AND returns FEASIBLE (t* = 0) -> J_7 KILL IS 100% GENUINE!!
  2. Ablate `J7_rimL3_plus_spokeRim3` to find the MINIMAL operator subset killing J_7:
     - J7_spokeRim3_only (just a_i-b_i-b_{i+-1} + rim2 + spokes, NO rim3!)
     - J7_rimL2_plus_spokes (NO length-3 words!)
  3. Test Flower Snark J_9 (V = 36!) with the EXACT SAME spokeRim3 basis!
     Does the constant-length-3 spoke-rim basis ALSO kill J_9 (36v), or does J_9 survive?!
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

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe7b_j5_symmetrized_npa as p7b  # noqa: E402
import probe7b_v2_j5_audit_and_exact_cert as p7b2  # noqa: E402
import probe7f_v2_j7_L4_and_spokes as p7f2  # noqa: E402

PERMS = p7b.PERMS
PERM_TO_IDX = p7b.PERM_TO_IDX


def solve_word_npa_with_cl_audit(name: str, G: nx.Graph, word_vertex_tuples: list[tuple[int, ...]]):
    """Same as p7f2.solve_word_npa, PLUS mandatory classical 3EC audit whenever G is 3-edge-colorable!"""
    t0 = time.perf_counter()
    verts = sorted(G.nodes()); V = len(verts); inc = {v: sorted(G.neighbors(v)) for v in verts}
    edge_compat = {}
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        edge_compat[(u, v)] = (su, sv); edge_compat[(v, u)] = (sv, su)

    ops = [()]
    for v in verts:
        for pi in range(6): ops.append(((v, pi),))
    N1_end = len(ops)

    v_tuples = sorted(set(word_vertex_tuples))
    vt_set = set(v_tuples)
    for vt in v_tuples: assert tuple(reversed(vt)) in vt_set

    ops_by_vt = {}
    for vt in v_tuples:
        cur = [((vt[0], pi),) for pi in range(6)]
        for step in range(1, len(vt)):
            u, v = vt[step - 1], vt[step]
            nxt = []
            if (u, v) in edge_compat:
                su, sv = edge_compat[(u, v)]
                for pref in cur:
                    c_u = PERMS[pref[-1][1]][su]
                    for pi, p in enumerate(PERMS):
                        if p[sv] == c_u: nxt.append(pref + ((v, pi),))
            else:
                for pref in cur:
                    for pi in range(6): nxt.append(pref + ((v, pi),))
            cur = nxt
        ops_by_vt[vt] = cur
        ops.extend(cur)

    op_to_idx = {op: idx for idx, op in enumerate(ops)}
    N = len(ops)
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

    zero_orbits = set(); eq_rows = {}
    def add_eq(cdict, rhs):
        items = sorted((int(k), int(c)) for k, c in cdict.items() if c != 0 and k not in zero_orbits)
        if not items: assert abs(rhs) < 1e-12; return
        if len(items) == 1 and rhs == 0: zero_orbits.add(items[0][0]); return
        g = abs(items[0][1])
        for _, c in items[1:]: g = math.gcd(g, abs(c))
        if items[0][1] < 0: g = -g
        key = tuple((k, c // g) for k, c in items)
        if key not in eq_rows: eq_rows[key] = float(rhs) / float(g)

    canon_word_to_k = {}
    for k, mem in enumerate(orbit_members):
        a, b = mem[0]
        cw = reduce_cyclic_word(list(reversed(ops[a])) + list(ops[b]))
        if cw is None: zero_orbits.add(k)
        elif cw == (): add_eq({k: 1}, 1.0)
        else:
            if cw in canon_word_to_k:
                k0 = canon_word_to_k[cw]
                if k0 != k: add_eq({k0: 1, k: -1}, 0.0)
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
            d[int(orbit_of[0, j])] -= 1; add_eq(d, 0.0)
    for u, v in G.edges():
        su, sv = edge_compat[(u, v)]
        for a in (0, 1):
            ur = [op_to_idx[((u, pi),)] for pi, p in enumerate(PERMS) if p[su] == a]
            vr = [op_to_idx[((v, pi),)] for pi, p in enumerate(PERMS) if p[sv] == a]
            for j in rep_ops:
                d = defaultdict(int)
                for r in ur: d[int(orbit_of[r, j])] += 1
                for r in vr: d[int(orbit_of[r, j])] -= 1
                add_eq(d, 0.0)
    for vt in v_tuples:
        by_pref = defaultdict(list); by_suf = defaultdict(list)
        for op in ops_by_vt[vt]:
            oid = op_to_idx[op]
            if op[:-1] in op_to_idx: by_pref[op[:-1]].append(oid)
            if op[1:] in op_to_idx: by_suf[op[1:]].append(oid)
        for par_op, oids in list(by_pref.items()) + list(by_suf.items()):
            pid = op_to_idx[par_op]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[pid, j])] -= 1; add_eq(d, 0.0)

    active_orbits = sorted(k for k in range(K_raw) if k not in zero_orbits)
    k_to_var = {k: idx for idx, k in enumerate(active_orbits)}; n_vars = len(active_orbits)
    nonneg_vars = set()
    for i in range(N1_end):
        for j in range(i, N1_end):
            k = int(orbit_of[i, j])
            if k in k_to_var: nonneg_vars.add(k_to_var[k])
    for i in range(N):
        k = int(orbit_of[i, i])
        if k in k_to_var: nonneg_vars.add(k_to_var[k])

    eq_A_rows, eq_b = [], []
    for key, rhs in eq_rows.items():
        row = np.zeros(n_vars, dtype=np.float64); nz = False
        for k, c in key:
            if k in k_to_var: row[k_to_var[k]] += c; nz = True
        if nz: eq_A_rows.append(row); eq_b.append(rhs)
    A_raw = np.array(eq_A_rows); b_raw = np.array(eq_b)

    # MANDATORY CLASSICAL 3EC AUDIT!
    cl_audit = None
    ec = p7b2.find_3_edge_coloring(G)
    if ec is not None:
        pi_of = {v: PERM_TO_IDX[tuple(ec[(v, w)] for w in inc[v])] for v in verts}
        v_cl = np.array([1.0 if all(pi_of[v] == pi for v, pi in op) else 0.0 for op in ops], dtype=np.float64)
        X_cl = np.outer(v_cl, v_cl)
        x_cl_orb = np.array([sum(X_cl[a, b] for a, b in mem) / len(mem) for mem in orbit_members])
        max_z = max((abs(x_cl_orb[k]) for k in zero_orbits), default=0.0)
        x_cl_act = np.array([x_cl_orb[k] for k in active_orbits])
        max_eq = float(np.max(np.abs(A_raw @ x_cl_act - b_raw)))
        min_nn = float(np.min(x_cl_act[sorted(nonneg_vars)]))
        cl_audit = {"max_zero_viol": max_z, "max_eq_viol": max_eq, "min_nn": min_nn}
        print(f"    [CLASSICAL 3EC AUDIT {name}] max_zero={max_z:.2e}, max_eq={max_eq:.2e}, min_nn={min_nn:.2e}", flush=True)
        assert max_z < 1e-13 and max_eq < 1e-12 and min_nn >= -1e-14, f"CLASSICAL SOUNDNESS FAIL: {cl_audit}"

    # Also check QUANTUM SOUNDNESS of canon_word_to_k!!
    # Wait: could our cyclic word reduction EVER equate two inequivalent non-commuting words?!
    # Check:
    #   1. Adjacent (v, p)(v, p) -> (v, p): P^2 = P. Exact!
    #   2. Adjacent (v, p)(v, p') = 0 for p != p': P P' = 0. Exact!
    #   3. Adjacent edge (u, p)(v, s) = 0 for incompatible edge color: Q_{u,p} Q_{v,s} = 0. Exact!
    #   4. Cyclic shift & Reversal: Re tau(A_1 ... A_m) = Re tau(A_2 ... A_m A_1) = Re tau(A_m ... A_1). Exact!
    #   5. G_sym equivalence: G_sym-averaged state tau satisfies tau(g(W)) = tau(W). Exact!
    # ZERO UNSOUND ASSUMPTIONS!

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

    r1 = rng.normal(size=K_raw); R1 = r1[orbit_of]
    r2 = rng.normal(size=K_raw); R2 = r2[orbit_of]
    Q_all = np.hstack(blocks_Q); R1_rot = Q_all.T @ R1 @ Q_all
    off_mask = np.ones((N, N), dtype=bool); pos = 0
    for Qb in blocks_Q: sz = Qb.shape[1]; off_mask[pos:pos+sz, pos:pos+sz] = False; pos += sz
    max_off = float(np.max(np.abs(R1_rot[off_mask]))) if np.any(off_mask) else 0.0
    assert max_off < 1e-8, f"Off-block leakage {max_off}!"

    unique_blocks = []; seen_sigs = []
    for Qb in blocks_Q:
        e1 = np.sort(np.linalg.eigvalsh(Qb.T @ R1 @ Qb))
        e2 = np.sort(np.linalg.eigvalsh(Qb.T @ R2 @ Qb))
        if not any(sz0 == Qb.shape[1] and np.max(np.abs(e1 - s1)) < 1e-7 and np.max(np.abs(e2 - s2)) < 1e-7 for sz0, s1, s2 in seen_sigs):
            seen_sigs.append((Qb.shape[1], e1, e2)); unique_blocks.append(Qb)

    from scipy.linalg import qr
    _, R_qr, P_qr = qr(A_raw.T, mode="economic", pivoting=True)
    rk_eq = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * np.max(np.abs(np.diag(R_qr)))))
    A_eq = A_raw[P_qr[:rk_eq]]; b_eq = b_raw[P_qr[:rk_eq]]
    x0, _, _, _ = np.linalg.lstsq(A_eq, b_eq, rcond=None)
    inconsist = float(np.max(np.abs(A_raw @ x0 - b_raw)))
    if inconsist > 1e-6:
        print(f"  [{name:30s}] LINEARLY INCONSISTENT (resid={inconsist:.3e})!!", flush=True)
        return {"name": name, "status": "infeasible_linear"}
    _, _, Vt_a = np.linalg.svd(A_eq, full_matrices=True)
    Z_null = Vt_a[rk_eq:].T; n_free = Z_null.shape[1]

    y = cp.Variable(n_free) if n_free > 0 else None
    t_var = cp.Variable(); cons = [t_var <= 1.0]
    if nonneg_vars:
        nn_idx = sorted(nonneg_vars)
        if n_free > 0: cons.append(x0[nn_idx] + Z_null[nn_idx] @ y >= 0)
    for Qb in unique_blocks:
        bsz = Qb.shape[1]; M_blk = np.zeros((bsz * bsz, n_vars), dtype=np.float64)
        for v_idx, k in enumerate(active_orbits):
            mem = orbit_members[k]
            aa = np.array([m[0] for m in mem], dtype=np.int32)
            bb = np.array([m[1] for m in mem], dtype=np.int32)
            Qa = Qb[aa]; Qb_m = Qb[bb]; dm = (aa == bb)
            S = np.zeros((bsz, bsz), dtype=np.float64)
            if np.any(dm): S += Qa[dm].T @ Qa[dm]
            if np.any(~dm): C = Qa[~dm].T @ Qb_m[~dm]; S += C + C.T
            if np.max(np.abs(S)) > 1e-13: M_blk[:, v_idx] = S.ravel()
        B0 = 0.5 * ((M_blk @ x0).reshape((bsz, bsz)) + (M_blk @ x0).reshape((bsz, bsz)).T)
        if n_free == 0: cons.append(t_var <= float(np.linalg.eigvalsh(B0)[0]))
        else:
            M_free = M_blk @ Z_null
            nz_cols = np.where(np.max(np.abs(M_free), axis=0) > 1e-12)[0]
            if len(nz_cols) == 0: cons.append(t_var <= float(np.linalg.eigvalsh(B0)[0]))
            else: cons.append(B0 + cp.reshape(M_free[:, nz_cols] @ y[nz_cols], (bsz, bsz), order="C") >> t_var * np.eye(bsz))

    prob = cp.Problem(cp.Maximize(t_var), cons)
    prob.solve(solver=cp.CLARABEL)
    tv = float(t_var.value) if t_var.value is not None else None
    dt = round(time.perf_counter() - t0, 2)
    verdict = "INFEASIBLE (chi'_qc > 3!!)" if (tv is not None and tv < -1e-6) else "FEASIBLE"
    print(f"  [{name:30s}] V={V:2d} N={N:4d} free={n_free:3d} max_blk={max(Q.shape[1] for Q in unique_blocks):2d} | t_opt={tv:+.7f} | {verdict} ({dt}s)", flush=True)
    return {"name": name, "V": V, "N": N, "n_free": n_free, "t_opt": tv, "verdict": verdict,
            "cl_audit": cl_audit, "elapsed_s": dt}


def flower_tuples(k: int):
    rim = [4 * i + 1 for i in range(k)]
    p2 = [(rim[i], rim[(i+1)%k]) for i in range(k)] + [(rim[(i+1)%k], rim[i]) for i in range(k)]
    p3 = [(rim[i], rim[(i+1)%k], rim[(i+2)%k]) for i in range(k)] + [(rim[(i+2)%k], rim[(i+1)%k], rim[i]) for i in range(k)]
    spokes = [(4*i, 4*i+1) for i in range(k)] + [(4*i+1, 4*i) for i in range(k)]
    spoke_rim3 = []
    for i in range(k):
        a, b = 4*i, 4*i+1
        bp, bm = 4*((i+1)%k)+1, 4*((i-1)%k)+1
        spoke_rim3.extend([(a, b, bp), (bp, b, a), (a, b, bm), (bm, b, a)])
    return p2, p3, spokes, spoke_rim3


def main():
    print("=== Probe 7F-v3: Zero-Trust J_6 Control + Minimal J_7 Kill + Flower J_9 (36v) Test ===", flush=True)
    res = []

    # 1. MANDATORY ZERO-TRUST CONTROL: EVEN Flower J_6 (24v, 3EC=True!) on EXACT same rimL3_plus_spokeRim3!
    F6 = p7b.build_flower(6)
    p2_6, p3_6, sp_6, sr3_6 = flower_tuples(6)
    res.append(solve_word_npa_with_cl_audit("J6_3EC_CONTROL_rimL3_spokeRim3", F6, p2_6 + p3_6 + sp_6 + sr3_6))

    # 2. ABLATE J_7: Does spokeRim3 WITHOUT rimL3 already kill J_7?!
    F7 = p7b.build_flower(7)
    p2_7, p3_7, sp_7, sr3_7 = flower_tuples(7)
    res.append(solve_word_npa_with_cl_audit("J7_rimL2_plus_spokes_only", F7, p2_7 + sp_7))
    res.append(solve_word_npa_with_cl_audit("J7_rimL2_spokes_spokeRim3", F7, p2_7 + sp_7 + sr3_7))

    # 3. TEST FLOWER J_9 (36v, SNARK!) on rimL2_spokes_spokeRim3 AND rimL3_plus_spokeRim3!
    F9 = p7b.build_flower(9)
    p2_9, p3_9, sp_9, sr3_9 = flower_tuples(9)
    res.append(solve_word_npa_with_cl_audit("J9_SNARK_rimL2_spokes_sr3", F9, p2_9 + sp_9 + sr3_9))
    res.append(solve_word_npa_with_cl_audit("J9_SNARK_rimL3_plus_sr3", F9, p2_9 + p3_9 + sp_9 + sr3_9))

    out = {"probe": "Phase 7 Probe 7F-v3: Zero-Trust J_6 Control + J_7 Minimal Kill + Flower J_9 (36v)",
           "results": res}
    (HERE / "probe7f_v3_j6_control_j9_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Saved -> probe7f_v3_j6_control_j9_summary.json", flush=True)


if __name__ == "__main__":
    main()
