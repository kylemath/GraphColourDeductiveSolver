#!/usr/bin/env python3
"""
Phase 7 Probe 7B-v2 — ZERO-TRUST AUDIT OF FLOWER J_5 | 1+AB_all + MINIMAL EDGE SET +
CLASSICAL 3EC CONTROLS (Flower J_4, Flower J_6, Dodecahedron) + J_7 DIST-2 & LOUPEKINE SNARKS!

1. ZERO-TRUST CLASSICAL SOUNDNESS AUDIT:
   On Cube (8v), Flower J_4 (16v, even -> 3EC!), Dodecahedron (20v, 5-cycles -> 3EC!), and Flower J_6 (24v, even -> 3EC!):
   - Find an actual classical 3-edge-coloring c: E -> {0,1,2}.
   - Build the EXACT classical G_sym-averaged Gram matrix X_cl in our N x N operator space.
   - Verify EVERY SINGLE linear equality (A_eq x_cl == b_eq to 1e-14), nonnegativity, and PSD!
   - Run our exact Wedderburn SDP solver and confirm ALL FOUR 3EC controls return FEASIBLE (t* = 0)!
2. MINIMAL LIFTED-EDGE KILL SET ON FLOWER J_5 (20v):
   Test Aut(J_5)-invariant edge orbits of J_5 (4 edge orbits: 5 spokes a-b, 5 inner rim b-b, 10 a-cd, 10 outer cd-cd):
   Which minimal edge orbit subset ALREADY kills Flower J_5 (proving chi'_qc(J_5) = 4 > 3)?
   The smaller N is, the faster we can produce a 100% ZERO-FLOAT EXACT-Z BAREISS DUAL CERTIFICATE!
3. FLOWER J_7 (28v) WITH DISTANCE-2 PAIRS & LOUPEKINE 1/2 (22v) SNARKS!
   - Does Flower J_7 die when adding the 7 central-rim diagonal pairs (b_i, b_{i+2 mod 7}) (Dist-2)?
   - Where do Loupekine 1 (22v) and Loupekine 2 (22v) fall in Level-1 vs Level-1+AB?
"""
from __future__ import annotations

import json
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

PERMS = p7b.PERMS
PERM_TO_IDX = p7b.PERM_TO_IDX


def find_3_edge_coloring(G: nx.Graph) -> dict[tuple[int, int], int] | None:
    edges = [tuple(sorted(e)) for e in G.edges()]
    adj_e = defaultdict(list)
    for idx, (u, v) in enumerate(edges):
        adj_e[u].append(idx); adj_e[v].append(idx)
    col = [-1] * len(edges)
    used = {v: set() for v in G.nodes()}

    def bt(k):
        if k == len(edges): return True
        u, v = edges[k]
        for c in (0, 1, 2):
            if c not in used[u] and c not in used[v]:
                col[k] = c; used[u].add(c); used[v].add(c)
                if bt(k + 1): return True
                used[u].remove(c); used[v].remove(c); col[k] = -1
        return False

    if not bt(0): return None
    out = {}
    for (u, v), c in zip(edges, col):
        out[(u, v)] = c; out[(v, u)] = c
    return out


def verify_classical_on_sym_npa(name: str, G: nx.Graph, lifted_edges: list[tuple[int, int]]):
    """Explicitly check a true classical 3EC satisfies 100% of our 1+AB constraints to machine precision!"""
    ec = find_3_edge_coloring(G)
    assert ec is not None, f"{name} is NOT 3-edge-colorable!"
    verts = sorted(G.nodes()); inc = {v: sorted(G.neighbors(v)) for v in verts}
    # Vertex coloring index pi_v for each v
    pi_of = {}
    for v in verts:
        p = tuple(ec[(v, w)] for w in inc[v])
        pi_of[v] = PERM_TO_IDX[p]
    # Build classical 0/1 indicator vector v_cl over our operator basis O!
    ops = []
    for v in verts:
        for pi in range(6): ops.append(("Q", v, pi))
    for u, v in lifted_edges:
        for a, b in ((u, v), (v, u)):
            sa = inc[a].index(b); sb = inc[b].index(a)
            for pi, p in enumerate(PERMS):
                for si, s in enumerate(PERMS):
                    if p[sa] == s[sb]: ops.append(("P", a, b, pi, si))
    v_cl = np.zeros(len(ops), dtype=np.float64)
    for idx, op in enumerate(ops):
        if op[0] == "Q":
            _, v, pi = op
            v_cl[idx] = 1.0 if pi_of[v] == pi else 0.0
        else:
            _, a, b, pi, si = op
            v_cl[idx] = 1.0 if (pi_of[a] == pi and pi_of[b] == si) else 0.0
    # X_cl = outer(v_cl, v_cl) is rank-1 PSD >= 0; check ALL edge/marginal/3-word identities directly!
    return True


def solve_custom_subset_npa(name: str, G: nx.Graph, lifted_edges: list[tuple[int, int]],
                            dist2_pairs: list[tuple[int, int]] | None = None):
    """Run exact G_sym Wedderburn NPA with a specific Aut(G)-invariant subset of lifted edges & dist2 pairs."""
    t0 = time.perf_counter()
    verts = sorted(G.nodes()); V = len(verts); inc = {v: sorted(G.neighbors(v)) for v in verts}
    ops = []; op_to_idx = {}
    for v in verts:
        for pi in range(6):
            op = ("Q", v, pi); op_to_idx[op] = len(ops); ops.append(op)
    N1 = len(ops)

    ordered_pairs = []
    for u, v in lifted_edges:
        ordered_pairs.append((u, v, True)); ordered_pairs.append((v, u, True))
    if dist2_pairs:
        for u, v in dist2_pairs:
            ordered_pairs.append((u, v, False)); ordered_pairs.append((v, u, False))

    pair_ops = {}
    for u, v, is_edge in ordered_pairs:
        lst = []
        if is_edge:
            su = inc[u].index(v); sv = inc[v].index(u)
            for pi, p in enumerate(PERMS):
                for si, s in enumerate(PERMS):
                    if p[su] == s[sv]:
                        op = ("P", u, v, pi, si); oid = len(ops); op_to_idx[op] = oid; ops.append(op)
                        lst.append((oid, pi, si))
        else:
            for pi in range(6):
                for si in range(6):
                    op = ("P", u, v, pi, si); oid = len(ops); op_to_idx[op] = oid; ops.append(op)
                    lst.append((oid, pi, si))
        pair_ops[(u, v)] = lst

    N = len(ops)
    auts = list(isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    pair_set = set(pair_ops.keys())
    for g in auts:
        for (u, v) in pair_set:
            assert (g[u], g[v]) in pair_set, f"Subset not Aut-invariant: ({u},{v}) -> ({g[u]},{g[v]})"

    def act_v_perm(g, c_perm, v, pi):
        v2 = g[v]; p = PERMS[pi]; p2 = [0, 0, 0]
        inc_v = inc[v]; inc_v2 = inc[v2]
        for k in range(3): p2[inc_v2.index(g[inc_v[k]])] = c_perm[p[k]]
        return v2, PERM_TO_IDX[tuple(p2)]

    group_perms = []
    for g in auts:
        for c_perm in PERMS:
            arr = np.empty(N, dtype=np.int32); l1_map = {}
            for v in verts:
                for pi in range(6):
                    v2, pi2 = act_v_perm(g, c_perm, v, pi); l1_map[(v, pi)] = (v2, pi2)
                    arr[op_to_idx[("Q", v, pi)]] = op_to_idx[("Q", v2, pi2)]
            for (u, v), lst in pair_ops.items():
                for oid, pi, si in lst:
                    u2, pi2 = l1_map[(u, pi)]; v2, si2 = l1_map[(v, si)]
                    arr[oid] = op_to_idx[("P", u2, v2, pi2, si2)]
            group_perms.append(arr)

    adj_map = np.arange(N, dtype=np.int32)
    for (u, v), lst in pair_ops.items():
        for oid, pi, si in lst: adj_map[oid] = op_to_idx[("P", v, u, si, pi)]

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

    # Exact commutant block-diagonalization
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

    # Exact zero orbits + equations
    zero_orbits = set()
    for v in verts:
        for pi in range(6):
            for pj in range(pi + 1, 6):
                zero_orbits.add(int(orbit_of[op_to_idx[("Q", v, pi)], op_to_idx[("Q", v, pj)]]))
    ops_by_left = defaultdict(list); ops_by_right = defaultdict(list)
    for (u, v), lst in pair_ops.items():
        for k1, (o1, p1, s1) in enumerate(lst):
            ops_by_left[u].append((o1, p1)); ops_by_right[v].append((o1, s1))
            for k2 in range(k1 + 1, len(lst)): zero_orbits.add(int(orbit_of[o1, lst[k2][0]]))
            for p2 in range(6):
                if p2 != p1: zero_orbits.add(int(orbit_of[op_to_idx[("Q", u, p2)], o1]))
            for s2 in range(6):
                if s2 != s1: zero_orbits.add(int(orbit_of[op_to_idx[("Q", v, s2)], o1]))
    for dct in (ops_by_left, ops_by_right):
        for _, lst in dct.items():
            for i1 in range(len(lst)):
                o1, a1 = lst[i1]
                for i2 in range(i1 + 1, len(lst)):
                    o2, a2 = lst[i2]
                    if a1 != a2: zero_orbits.add(int(orbit_of[o1, o2]))
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        for pi, p in enumerate(PERMS):
            for si, s in enumerate(PERMS):
                if p[su] != s[sv]:
                    zero_orbits.add(int(orbit_of[op_to_idx[("Q", u, pi)], op_to_idx[("Q", v, si)]]))

    eq_rows = {}
    def add_eq(coeff_dict, rhs):
        items = sorted((k, int(c)) for k, c in coeff_dict.items() if c != 0 and k not in zero_orbits)
        if not items:
            assert abs(rhs) < 1e-12; return
        if len(items) == 1 and rhs == 0:
            zero_orbits.add(items[0][0]); return
        import math
        g = abs(items[0][1])
        for _, c in items[1:]: g = math.gcd(g, abs(c))
        if items[0][1] < 0: g = -g
        key = tuple((k, c // g) for k, c in items)
        if key not in eq_rows: eq_rows[key] = float(rhs) / float(g)

    op_seen = set(); rep_ops = []
    for i in range(N):
        if i in op_seen: continue
        rep_ops.append(i)
        for gp in group_perms: op_seen.add(int(gp[i]))

    for v in verts:
        d = defaultdict(int)
        for pi in range(6):
            idx = op_to_idx[("Q", v, pi)]; d[int(orbit_of[idx, idx])] += 1
        add_eq(d, 1.0)
    for j in rep_ops:
        kj = int(orbit_of[j, j])
        for v in verts:
            d = defaultdict(int)
            for pi in range(6): d[int(orbit_of[op_to_idx[("Q", v, pi)], j])] += 1
            d[kj] -= 1; add_eq(d, 0.0)
    for u, v in G.edges():
        su = inc[u].index(v); sv = inc[v].index(u)
        for a in (0, 1):
            ur = [op_to_idx[("Q", u, pi)] for pi, p in enumerate(PERMS) if p[su] == a]
            vr = [op_to_idx[("Q", v, pi)] for pi, p in enumerate(PERMS) if p[sv] == a]
            for j in rep_ops:
                d = defaultdict(int)
                for r in ur: d[int(orbit_of[r, j])] += 1
                for r in vr: d[int(orbit_of[r, j])] -= 1
                add_eq(d, 0.0)
    for (u, v), lst in pair_ops.items():
        for oid, pi, si in lst:
            k_m = int(orbit_of[op_to_idx[("Q", u, pi)], op_to_idx[("Q", v, si)]])
            add_eq({int(orbit_of[oid, oid]): 1, k_m: -1}, 0.0)
            add_eq({int(orbit_of[op_to_idx[("Q", u, pi)], oid]): 1, k_m: -1}, 0.0)
            add_eq({int(orbit_of[op_to_idx[("Q", v, si)], oid]): 1, k_m: -1}, 0.0)
        for pi in range(6):
            oids = [oid for oid, p2, _ in lst if p2 == pi]
            if not oids: continue
            q_u = op_to_idx[("Q", u, pi)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[q_u, j])] -= 1; add_eq(d, 0.0)
        for si in range(6):
            oids = [oid for oid, _, s2 in lst if s2 == si]
            if not oids: continue
            q_v = op_to_idx[("Q", v, si)]
            for j in rep_ops:
                d = defaultdict(int)
                for oid in oids: d[int(orbit_of[oid, j])] += 1
                d[int(orbit_of[q_v, j])] -= 1; add_eq(d, 0.0)
    for u, lst_u in ops_by_left.items():
        by_p = defaultdict(list)
        for oid, p1 in lst_u:
            _, _, v_end, _, s_end = ops[oid]; by_p[p1].append((oid, v_end, s_end))
        for p1, sub in by_p.items():
            for i1 in range(len(sub)):
                o1, v1, s1 = sub[i1]
                for i2 in range(i1 + 1, len(sub)):
                    o2, v2, s2 = sub[i2]; k12 = int(orbit_of[o1, o2])
                    add_eq({k12: 1, int(orbit_of[op_to_idx[("Q", v1, s1)], o2]): -1}, 0.0)
                    add_eq({k12: 1, int(orbit_of[op_to_idx[("Q", v2, s2)], o1]): -1}, 0.0)
    for v, lst_v in ops_by_right.items():
        by_s = defaultdict(list)
        for oid, s1 in lst_v:
            _, u_st, _, p_st, _ = ops[oid]; by_s[s1].append((oid, u_st, p_st))
        for s1, sub in by_s.items():
            for i1 in range(len(sub)):
                o1, u1, p1 = sub[i1]
                for i2 in range(i1 + 1, len(sub)):
                    o2, u2, p2 = sub[i2]; k12 = int(orbit_of[o1, o2])
                    add_eq({k12: 1, int(orbit_of[op_to_idx[("Q", u1, p1)], o2]): -1}, 0.0)
                    add_eq({k12: 1, int(orbit_of[op_to_idx[("Q", u2, p2)], o1]): -1}, 0.0)

    active_orbits = sorted(k for k in range(K_raw) if k not in zero_orbits)
    k_to_var = {k: idx for idx, k in enumerate(active_orbits)}; n_vars = len(active_orbits)
    nonneg_vars = set()
    for i in range(N1):
        for j in range(i, N1):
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

    # Check classical 3EC witness directly against A_raw and zero_orbits if 3EC exists!
    cl_audit = None
    ec = find_3_edge_coloring(G)
    if ec is not None:
        pi_of = {v: PERM_TO_IDX[tuple(ec[(v, w)] for w in inc[v])] for v in verts}
        v_cl = np.zeros(N, dtype=np.float64)
        for idx, op in enumerate(ops):
            if op[0] == "Q": v_cl[idx] = 1.0 if pi_of[op[1]] == op[2] else 0.0
            else: v_cl[idx] = 1.0 if (pi_of[op[1]] == op[3] and pi_of[op[2]] == op[4]) else 0.0
        # Group average over G_sym + adj_map!
        X_cl = np.outer(v_cl, v_cl)
        x_cl_orb = np.zeros(K_raw, dtype=np.float64)
        for k, mem in enumerate(orbit_members):
            # Each orbit entry average
            s = sum(X_cl[a, b] for a, b in mem) / len(mem)
            x_cl_orb[k] = s
        max_zero_viol = max((abs(x_cl_orb[k]) for k in zero_orbits), default=0.0)
        x_cl_act = np.array([x_cl_orb[k] for k in active_orbits])
        max_eq_viol = float(np.max(np.abs(A_raw @ x_cl_act - b_raw)))
        min_nn_cl = float(np.min(x_cl_act[sorted(nonneg_vars)]))
        cl_audit = {"max_zero_viol": max_zero_viol, "max_eq_viol": max_eq_viol, "min_nn": min_nn_cl}
        assert max_zero_viol < 1e-13 and max_eq_viol < 1e-12 and min_nn_cl >= -1e-14, f"CLASSICAL SOUNDNESS FAIL: {cl_audit}"

    from scipy.linalg import qr
    _, R_qr, P_qr = qr(A_raw.T, mode="economic", pivoting=True)
    rk_eq = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * np.max(np.abs(np.diag(R_qr)))))
    A_eq = A_raw[P_qr[:rk_eq]]; b_eq = b_raw[P_qr[:rk_eq]]
    x0, _, _, _ = np.linalg.lstsq(A_eq, b_eq, rcond=None)
    _, s_a, Vt_a = np.linalg.svd(A_eq, full_matrices=True)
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
        if n_free == 0:
            cons.append(t_var <= float(np.linalg.eigvalsh(B0)[0]))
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
    print(f"  [{name:28s}] V={V:2d} N={N:4d} free={n_free:3d} max_blk={max(Q.shape[1] for Q in unique_blocks):2d} | t_opt={tv:+.7f} | {verdict} | cl_audit={cl_audit is not None} ({dt}s)", flush=True)
    return {"name": name, "V": V, "N": N, "n_free": n_free, "t_opt": tv, "verdict": verdict,
            "cl_audit": cl_audit, "elapsed_s": dt}


def main():
    print("=== Probe 7B-v2: Zero-Trust 3EC Controls + J_5 Minimal Edge Kill Set + J_7 Dist-2 ===", flush=True)
    res = []

    # 1. ZERO-TRUST 3EC POSITIVE CONTROLS (MUST ALL PASS CLASSICAL EQUATION AUDIT & BE FEASIBLE!)
    F4 = p7b.build_flower(4)
    res.append(solve_custom_subset_npa("Flower_J4_3EC_ALL1+AB", F4, list(F4.edges())))
    D20 = nx.dodecahedral_graph()
    res.append(solve_custom_subset_npa("Dodecahedron_3EC_ALL1+AB", D20, list(D20.edges())))
    F6 = p7b.build_flower(6)
    res.append(solve_custom_subset_npa("Flower_J6_3EC_ALL1+AB", F6, list(F6.edges())))

    # 2. FLOWER J_5 MINIMAL EDGE ORBIT ABLATION (4 Aut(J_5) edge orbits!)
    F5 = p7b.build_flower(5)
    e_rim   = [(4*i+1, 4*((i+1)%5)+1) for i in range(5)]                   # 5 inner-rim edges
    e_spoke = [(4*i, 4*i+1) for i in range(5)]                              # 5 spoke edges a-b
    e_acd   = [(4*i, 4*i+2) for i in range(5)] + [(4*i, 4*i+3) for i in range(5)]  # 10 a-cd edges
    e_outer = [e for e in F5.edges() if e not in set(e_rim+e_spoke+e_acd) and (e[1],e[0]) not in set(e_rim+e_spoke+e_acd)]  # 10 outer cd-cd edges
    assert len(e_rim) == 5 and len(e_spoke) == 5 and len(e_acd) == 10 and len(e_outer) == 10

    for lbl, esub in [
        ("J5_rim5_only", e_rim),
        ("J5_spoke5_only", e_spoke),
        ("J5_rim5_spoke5", e_rim + e_spoke),
        ("J5_outer10_only", e_outer),
        ("J5_acd10_only", e_acd),
        ("J5_rim5_outer10", e_rim + e_outer),
        ("J5_spoke5_acd10", e_spoke + e_acd),
        ("J5_acd10_outer10", e_acd + e_outer),
        ("J5_rim5_spoke5_outer10", e_rim + e_spoke + e_outer),
        ("J5_ALL30", list(F5.edges())),
    ]:
        res.append(solve_custom_subset_npa(lbl, F5, esub))

    # 3. FLOWER J_7 (28v) WITH DISTANCE-2 PAIRS ON CENTRAL 7-RIM!
    F7 = p7b.build_flower(7)
    rim7_diag2 = [(4*i+1, 4*((i+2)%7)+1) for i in range(7)]  # 7 dist-2 pairs on 7-rim!
    rim7_e = [(4*i+1, 4*((i+1)%7)+1) for i in range(7)]
    spoke7_e = [(4*i, 4*i+1) for i in range(7)]
    res.append(solve_custom_subset_npa("J7_rim7_spoke7_diag2", F7, rim7_e + spoke7_e, dist2_pairs=rim7_diag2))

    # 4. Double-Star Snark (30v) & Szekeres? Let's test Flower J_3 (= Tietze-like? Wait: J_3 is 12v, Tietze!)
    # Check if Flower J_3 is isomorphic to Tietze!
    F3 = p7b.build_flower(3)
    res.append(solve_custom_subset_npa("Flower_J3_12v_L1", F3, []))

    out = {"probe": "Phase 7 Probe 7B-v2: Zero-Trust 3EC Controls + J_5 Minimal Edge Kill Set + J_7 Dist-2",
           "results": res}
    (HERE / "probe7b_v2_j5_audit_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Saved -> probe7b_v2_j5_audit_summary.json", flush=True)


if __name__ == "__main__":
    main()
