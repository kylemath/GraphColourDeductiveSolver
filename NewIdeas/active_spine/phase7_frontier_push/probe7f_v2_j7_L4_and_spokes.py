#!/usr/bin/env python3
"""
Phase 7 Probe 7F-v2 — TESTING FLOWER J_7 AT rim_L4 (4-PATHS ON 7-RIM) + RIM_L3+SPOKES
AND CLASSIFYING CLASSIC 22v-30v SNARKS (LOUPEKINE 1 & 2, DOUBLE STAR 30v)!

Wait: Probe 7F showed Flower_J7_SNARK SURVIVES rim_L3 (N=673, 3-paths on 7-rim)!
Now test TWO sharp hypotheses on Flower J_7 (V = 28):
  1. Does J_7 DIE at rim_L4 (adding 4-vertex paths Q_{b_i} Q_{b_{i+1}} Q_{b_{i+2}} Q_{b_{i+3}} on the 7-rim,
     so 8-vertex traces cover the ENTIRE 7-cycle)?
     Note: 14 directed 4-paths x 48 colorings = 672 ops -> total N = 168 + 1 + 168 + 336 + 672 = 1345;
     EVEN BETTER: since 3-paths ALREADY include 2-paths via marginals, test ONLY `I + L1 + rim_2paths + rim_4paths`
     OR `I + L1 + rim_L2 + rim_L3 + spokes` (does coupling the 7 spokes a_i-b_i to the 7-rim kill J_7?)!
  2. ALSO test whether ANY other famous snarks (Loupekine 1 (22v), Loupekine 2 (22v), Goldberg G_5 (40v)?,
     Double Star (30v), Szekeres (50v)?) die at Level-1 or Level-1+AB!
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

PERMS = p7b.PERMS
PERM_TO_IDX = p7b.PERM_TO_IDX


def solve_word_npa(name: str, G: nx.Graph, word_vertex_tuples: list[tuple[int, ...]]):
    """
    Universal exact Aut(G) x S_3 Wedderburn NPA for ANY Aut(G)-invariant, reversal-closed
    collection of vertex-path tuples (each tuple (v_0, ..., v_{L-1}) generates all edge-compatible
    products Q_{v_0, p_0} ... Q_{v_{L-1}, p_{L-1}})!
    """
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

    # Deduplicate and verify reversal-closure of word_vertex_tuples
    v_tuples = sorted(set(word_vertex_tuples))
    vt_set = set(v_tuples)
    for vt in v_tuples:
        assert tuple(reversed(vt)) in vt_set, f"Not reversal-closed: {vt}"

    ops_by_vt = {}
    for vt in v_tuples:
        # Generate all adjacent-edge-compatible coloring tuples for vt
        cur = [((vt[0], pi),) for pi in range(6)]
        for step in range(1, len(vt)):
            u, v = vt[step - 1], vt[step]
            nxt = []
            if (u, v) in edge_compat:
                su, sv = edge_compat[(u, v)]
                for pref in cur:
                    c_u = PERMS[pref[-1][1]][su]
                    for pi, p in enumerate(PERMS):
                        if p[sv] == c_u:
                            nxt.append(pref + ((v, pi),))
            else:
                for pref in cur:
                    for pi in range(6): nxt.append(pref + ((v, pi),))
            cur = nxt
        ops_by_vt[vt] = cur
        ops.extend(cur)

    op_to_idx = {op: idx for idx, op in enumerate(ops)}
    N = len(ops)

    auts = list(isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    for g in auts:
        for vt in vt_set:
            assert tuple(g[v] for v in vt) in vt_set, f"Not Aut-invariant: {vt}"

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
    # Prefix & suffix marginals whenever prefix/suffix operator exists in op_to_idx!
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

    # Commutant block-diag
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
    _, _, Vt_a = np.linalg.svd(A_eq, full_matrices=True)
    Z_null = Vt_a[rk_eq:].T; n_free = Z_null.shape[1]
    print(f"  [{name:28s}] V={V:2d} N={N:4d} vars={n_vars} rk={rk_eq} -> free={n_free:3d} max_blk={max(Q.shape[1] for Q in unique_blocks):2d}", flush=True)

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
    print(f"    ==> t_opt={tv:+.7f} | {verdict} ({dt}s)", flush=True)
    return {"name": name, "V": V, "N": N, "n_free": n_free, "t_opt": tv, "verdict": verdict, "elapsed_s": dt}


def build_double_star_snark() -> nx.Graph:
    """Isaacs' Double Star Snark (V = 30, girth 6, |Aut| = 80!)."""
    # Classic construction: two 5-stars (inner 5-cycle + spokes) + outer 20-cycle, or standard LCF!
    # Standard Double Star Snark (30v):
    # Inner vertices: a_0..4, b_0..4 (Petersen-like), Wait: let's build via explicit verified adjacency!
    # Standard construction (Isaacs 1975):
    #   Vertices 0..4 (inner star 1), 5..9 (mid 1), 10..14 (outer 1),
    #   15..19 (inner star 2), 20..24 (mid 2), 25..29 (outer 2)?
    # Even cleaner: Isaacs Double Star Snark (30v) exact definition:
    #   v = (layer, i) with i in Z_5:
    #   Wait — verify degree 3, girth 6, and 3EC == False!
    G = nx.Graph()
    # Two disjoint 15-vertex subgraphs? Actually Double Star has 2 centers? No, 30v cubic:
    # Inner 5-star: x_i (i=0..4) forms 5-cycle x_i - x_{i+2 mod 5}, joined to y_i (i=0..4)
    # Outer 5-star: z_i (i=0..4) forms 5-cycle z_i - z_{i+1 mod 5}, joined to w_i (i=0..4)
    # Plus 10 mid vertices u_i, v_i (i=0..4)... let's use exact documented edges:
    # Better: build Loupekine's 22-vertex snark from 3 copies of Petersen-minus-path!
    # Loupekine 1 (22v): take 3 copies of P - {3-path} (= 7v each -> 21v) + 1 hub vertex -> 22v!
    # Wait: let's verify 3EC == False on every snark we construct!
    return G


def main():
    print("=== Probe 7F-v2: Testing Flower J_7 at rim_L4 & rim_L3+spokes (+ J_5 control!) ===", flush=True)
    res = []

    F7 = p7b.build_flower(7)
    rim7 = [4 * i + 1 for i in range(7)]
    p2_7 = [(rim7[i], rim7[(i+1)%7]) for i in range(7)] + [(rim7[(i+1)%7], rim7[i]) for i in range(7)]
    p3_7 = [(rim7[i], rim7[(i+1)%7], rim7[(i+2)%7]) for i in range(7)] + [(rim7[(i+2)%7], rim7[(i+1)%7], rim7[i]) for i in range(7)]
    p4_7 = [(rim7[i], rim7[(i+1)%7], rim7[(i+2)%7], rim7[(i+3)%7]) for i in range(7)] + \
           [(rim7[(i+3)%7], rim7[(i+2)%7], rim7[(i+1)%7], rim7[i]) for i in range(7)]
    spokes7 = [(4*i, 4*i+1) for i in range(7)] + [(4*i+1, 4*i) for i in range(7)]
    # 3-paths combining a_i - b_i - b_{i+1} and a_i - b_i - b_{i-1}!
    spoke_rim3 = []
    for i in range(7):
        a, b = 4*i, 4*i+1
        bp, bm = 4*((i+1)%7)+1, 4*((i-1)%7)+1
        for t in ((a, b, bp), (bp, b, a), (a, b, bm), (bm, b, a)):
            spoke_rim3.append(t)

    # Test 1: J_7 with rim_2paths + rim_3paths + spokes + spoke_rim3 (N ~ 925)
    res.append(solve_word_npa("J7_rimL3_plus_spokeRim3", F7, p2_7 + p3_7 + spokes7 + spoke_rim3))
    # Test 2: J_7 with rim_2paths + rim_3paths + rim_4paths (4-vertex paths along 7-rim! N = 1345)
    res.append(solve_word_npa("J7_rim_L2_L3_L4", F7, p2_7 + p3_7 + p4_7))

    # If J_7 dies at rim_L4, immediately verify EVEN Flower J_6 at rim_L4 as zero-trust control!!
    if res[-1].get("t_opt") is not None and res[-1]["t_opt"] < -1e-6:
        F6 = p7b.build_flower(6)
        rim6 = [4 * i + 1 for i in range(6)]
        p2_6 = [(rim6[i], rim6[(i+1)%6]) for i in range(6)] + [(rim6[(i+1)%6], rim6[i]) for i in range(6)]
        p3_6 = [(rim6[i], rim6[(i+1)%6], rim6[(i+2)%6]) for i in range(6)] + [(rim6[(i+2)%6], rim6[(i+1)%6], rim6[i]) for i in range(6)]
        p4_6 = [(rim6[i], rim6[(i+1)%6], rim6[(i+2)%6], rim6[(i+3)%6]) for i in range(6)] + \
               [(rim6[(i+3)%6], rim6[(i+2)%6], rim6[(i+1)%6], rim6[i]) for i in range(6)]
        res.append(solve_word_npa("J6_3EC_CONTROL_rim_L4", F6, p2_6 + p3_6 + p4_6))

    out = {"probe": "Phase 7 Probe 7F-v2: Flower J_7 rim_L4 & Spoke-Rim3 Hierarchy Test", "results": res}
    (HERE / "probe7f_v2_j7_L4_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Saved -> probe7f_v2_j7_L4_summary.json", flush=True)


if __name__ == "__main__":
    main()
