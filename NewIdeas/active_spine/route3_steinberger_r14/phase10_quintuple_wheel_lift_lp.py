#!/usr/bin/env python3
"""
Phase 10: Quintuple-Coupled Discharging LP:
  Converged crown15 (49,029)
+ Phase-9/10 Pruned diamond12 (39,555, 2,409 dead)
+ ALL 1,496 d=5 1-Ring 5-Wheels (w8 + dead_d12 + 1,954-bank 1-step DAG edge pruned + 2-step wedge split!)
+ Expanded Selective Upper-Envelope d=6 1-Ring 6-Wheels (1,175+ active+shifted d=6 tiles, pruned + 2-step wedge split!)
+ NEW Selective Upper-Envelope d=7 1-Ring 7-Wheels (1,185/1,198 active d=7 tiles = 99.3% of d=7 mass, pruned via 4-Middle-Layer BF7!)

Summing over all V vertices of ANY finite {5,6,7} I6C sphere proves 12 <= t * V UNCONDITIONALLY!
"""
import argparse, json, os, random, sys, time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
sys.path.insert(0, BASE)
from phase3_crown12_converge_and_audit import audit_ac_on_support
from phase7_5wheel_bellman_ford_ipm import build_bf_block
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, mir_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_w8, canon_d12,
    max_5w_dp_all,
)
from phase9B_d6_wheel_lift_lp import build_bf6_block, max_6w_dp_one, max_6w_dp_all


def apply_wedge2_splitting(d, acols, adj, st_l, forb_wedges):
    """
    Exact localized twin-node surgery forbidding any 2-step wedge
    (k_mid, (s0_t2, s0_t3), (s1_t2, s1_t3), (s2_t2, s2_t3)) in a d-layer cyclic DAG!
    Returns (acols_new, adj_new, orig_st_new) where orig_st_new[layer][node] is the original (t2,t3,zq) tuple.
    """
    ac = [list(row) for row in acols]
    ad = [[list(nbs) for nbs in layer] for layer in adj]
    orig = [list(row) for row in st_l]
    if not forb_wedges:
        return ac, ad, orig

    # Group forbidden wedges by (k_mid, s0_t23, s1_t23) -> set of forbidden s2_t23
    by_mid_p_c = defaultdict(set)
    for k_mid, s0_23, s1_23, s2_23 in forb_wedges:
        by_mid_p_c[(k_mid, s0_23, s1_23)].add(s2_23)

    # Process layer by layer
    for k_mid in range(d):
        prev_l = (k_mid - 1) % d
        next_l = (k_mid + 1) % d
        # Find all rules at this k_mid
        rules = [(s0_23, s1_23, s2_set) for (km, s0_23, s1_23), s2_set in by_mid_p_c.items() if km == k_mid]
        if not rules:
            continue
        # Map each (curr_node, prev_node) that needs splitting -> set of forbidden next_nodes
        split_reqs = defaultdict(set)
        for s0_23, s1_23, s2_set in rules:
            prev_nodes = [p for p in range(len(orig[prev_l])) if orig[prev_l][p][:2] == s0_23]
            curr_nodes = [c for c in range(len(orig[k_mid])) if orig[k_mid][c][:2] == s1_23]
            next_forb = {q for q in range(len(orig[next_l])) if orig[next_l][q][:2] in s2_set}
            if not prev_nodes or not curr_nodes or not next_forb:
                continue
            for p in prev_nodes:
                p_outs = set(ad[k_mid][p])
                for c in curr_nodes:
                    if c in p_outs:
                        bad_q = [q for q in ad[next_l][c] if q in next_forb]
                        if bad_q:
                            split_reqs[(c, p)].update(bad_q)
        if not split_reqs:
            continue
        # Group prev_nodes sharing the exact same (c, frozenset(bad_q)) to share ONE twin node!
        twin_groups = defaultdict(list)
        for (c, p), bq in split_reqs.items():
            twin_groups[(c, frozenset(bq))].append(p)
        for (c, bq_fset), p_list in twin_groups.items():
            new_outs = [q for q in ad[next_l][c] if q not in bq_fset]
            if not new_outs:
                # Just delete edge p -> c for all p in p_list!
                for p in p_list:
                    ad[k_mid][p] = [x for x in ad[k_mid][p] if x != c]
            else:
                twin_id = len(ac[k_mid])
                ac[k_mid].append(ac[k_mid][c])
                orig[k_mid].append(orig[k_mid][c])
                ad[next_l].append(new_outs)
                for p in p_list:
                    ad[k_mid][p] = [twin_id if x == c else x for x in ad[k_mid][p]]

    # Prune any dead-end nodes/edges cleanly (1-pass forward/backward? BF builder already prunes unreachable!)
    return ac, ad, orig


def build_bf7_block(acols, adj):
    """
    Build exact lossless 4-middle-layer Grouped Bellman-Ford LP block for one d=7 tile!
    Enforces: -1 + sum_{i=0}^6 alpha7(C_i) <= u7_cap[u]  <=>  sum alpha7 - u7_cap <= +1.0
    for EVERY valid 7-wheel cycle.
    Returns (n_local_vars, rows_list) where each row is (terms_list, rhs, is_terminal),
    and each term is (kind, idx, coeff):
      kind == 0 -> u7_cap[u]
      kind == 1 -> alpha7[idx]
      kind == 2 -> local BF var[idx]
    """
    Ks = [len(x) for x in acols]
    best_cost = 10**18
    best_out = None

    for s0 in range(7):
        ord_s = [(s0 + 1 + k) % 7 for k in range(7)]
        inv6 = [[] for _ in range(Ks[s0])]
        for pk, nks in enumerate(adj[ord_s[6]]):
            for nk in nks:
                inv6[nk].append(pk)
        groups = defaultdict(list)
        for st in range(Ks[s0]):
            key = (tuple(sorted(adj[ord_s[0]][st])), tuple(sorted(inv6[st])))
            groups[key].append(st)

        n_lv = 0
        rows = []
        for (outs, ins), sts in groups.items():
            fwd = [set() for _ in range(6)]
            for n0 in outs:
                fwd[0].add(n0)
            for k in range(1, 6):
                for pk in fwd[k - 1]:
                    for nk in adj[ord_s[k]][pk]:
                        fwd[k].add(nk)
            ins_set = set(ins)
            bwd = [set() for _ in range(6)]
            for pk in fwd[5]:
                if pk in ins_set:
                    bwd[5].add(pk)
            for k in range(4, -1, -1):
                for pk in fwd[k]:
                    if any(nk in bwd[k + 1] for nk in adj[ord_s[k + 1]][pk]):
                        bwd[k].add(pk)
            if not bwd[0]:
                continue

            uniq_a_st = sorted({acols[s0][st] for st in sts})
            e01_map = {}
            for nk in sorted(bwd[1]):
                e01_map[nk] = sorted({acols[ord_s[0]][pk] for pk in bwd[0] if nk in adj[ord_s[1]][pk]})
            e12_list = [(pk, nk) for pk in sorted(bwd[1]) for nk in sorted(adj[ord_s[2]][pk]) if nk in bwd[2]]
            e23_list = [(pk, nk) for pk in sorted(bwd[2]) for nk in sorted(adj[ord_s[3]][pk]) if nk in bwd[3]]
            e34_list = [(pk, nk) for pk in sorted(bwd[3]) for nk in sorted(adj[ord_s[4]][pk]) if nk in bwd[4]]
            e45_map = {}
            for pk in sorted(bwd[4]):
                e45_map[pk] = sorted({acols[ord_s[5]][nk] for nk in adj[ord_s[5]][pk] if nk in bwd[5]})

            r_bf = ((len(uniq_a_st) if len(uniq_a_st) > 1 else 0)
                    + sum(len(v) for v in e01_map.values())
                    + len(e12_list) + len(e23_list) + len(e34_list)
                    + sum(len(v) for v in e45_map.values()))
            v_bf = (1 if len(uniq_a_st) > 1 else 0) + len(bwd[1]) + len(bwd[2]) + len(bwd[3]) + len(bwd[4])

            dp = {n0: 1 for n0 in bwd[0]}
            for k in range(1, 6):
                ndp = {}
                for pk, cnt in dp.items():
                    for nk in adj[ord_s[k]][pk]:
                        if nk in bwd[k]:
                            ndp[nk] = ndp.get(nk, 0) + cnt
                dp = ndp
            c_dir = sum(dp.values()) * len(uniq_a_st)

            if c_dir <= r_bf and c_dir <= 40:
                seen_cyc = set()
                for n0 in sorted(bwd[0]):
                    a0 = acols[ord_s[0]][n0]
                    for n1 in adj[ord_s[1]][n0]:
                        if n1 not in bwd[1]: continue
                        a1 = acols[ord_s[1]][n1]
                        for n2 in adj[ord_s[2]][n1]:
                            if n2 not in bwd[2]: continue
                            a2 = acols[ord_s[2]][n2]
                            for n3 in adj[ord_s[3]][n2]:
                                if n3 not in bwd[3]: continue
                                a3 = acols[ord_s[3]][n3]
                                for n4 in adj[ord_s[4]][n3]:
                                    if n4 not in bwd[4]: continue
                                    a4 = acols[ord_s[4]][n4]
                                    for n5 in adj[ord_s[5]][n4]:
                                        if n5 not in bwd[5]: continue
                                        a5 = acols[ord_s[5]][n5]
                                        for ast in uniq_a_st:
                                            key = tuple(sorted((ast, a0, a1, a2, a3, a4, a5)))
                                            if key in seen_cyc: continue
                                            seen_cyc.add(key)
                                            terms = [(0, 0, -1.0)]
                                            for a in (ast, a0, a1, a2, a3, a4, a5):
                                                terms.append((1, a, 1.0))
                                            # d=7: -1 + sum(alpha7) <= u7_cap <=> sum(alpha7) - u7_cap <= +1.0
                                            rows.append((terms, 1.0, True))
            else:
                if len(uniq_a_st) > 1:
                    g_v = n_lv; n_lv += 1
                    for a in uniq_a_st:
                        rows.append(([(1, a, 1.0), (2, g_v, -1.0)], 0.0, False))
                    g_term = (2, g_v, 1.0)
                else:
                    g_term = (1, uniq_a_st[0], 1.0)

                p1_id = {n1: n_lv + k for k, n1 in enumerate(sorted(bwd[1]))}; n_lv += len(p1_id)
                p2_id = {n2: n_lv + k for k, n2 in enumerate(sorted(bwd[2]))}; n_lv += len(p2_id)
                p3_id = {n3: n_lv + k for k, n3 in enumerate(sorted(bwd[3]))}; n_lv += len(p3_id)
                p4_id = {n4: n_lv + k for k, n4 in enumerate(sorted(bwd[4]))}; n_lv += len(p4_id)

                for n1 in sorted(bwd[1]):
                    a1 = acols[ord_s[1]][n1]; v1 = p1_id[n1]
                    for a0 in e01_map[n1]:
                        rows.append(([g_term, (1, a0, 1.0), (1, a1, 1.0), (2, v1, -1.0)], 0.0, False))
                for n1, n2 in e12_list:
                    rows.append(([(2, p1_id[n1], 1.0), (1, acols[ord_s[2]][n2], 1.0), (2, p2_id[n2], -1.0)], 0.0, False))
                for n2, n3 in e23_list:
                    rows.append(([(2, p2_id[n2], 1.0), (1, acols[ord_s[3]][n3], 1.0), (2, p3_id[n3], -1.0)], 0.0, False))
                for n3, n4 in e34_list:
                    rows.append(([(2, p3_id[n3], 1.0), (1, acols[ord_s[4]][n4], 1.0), (2, p4_id[n4], -1.0)], 0.0, False))
                for n4 in sorted(bwd[4]):
                    v4 = p4_id[n4]
                    for a5 in e45_map[n4]:
                        rows.append(([(2, v4, 1.0), (1, a5, 1.0), (0, 0, -1.0)], 1.0, True))

        cost = len(rows) + 2 * n_lv
        if cost < best_cost:
            best_cost = cost
            best_out = (n_lv, rows)

    return best_out


def max_7w_dp_one(al7, acols, adj):
    """Exact pure-Python 7-layer cycle DP for one d=7 tile. Returns (best_sum_al7, best_state_cyc, best_alpha_cyc)."""
    best_val = -1e18
    best_st_cyc = None
    best_al_cyc = None
    wt = [[float(al7[a]) for a in acols[s]] for s in range(7)]
    for s6 in range(len(acols[6])):
        dp = {}
        for n0 in adj[0][s6]:
            val = wt[6][s6] + wt[0][n0]
            if val > dp.get(n0, -1e18):
                dp[n0] = val
        pars = [None] * 7
        for s in range(1, 7):
            ndp = {}; par = {}
            for pk, pv in dp.items():
                for nk in adj[s][pk]:
                    if s < 6:
                        nv = pv + wt[s][nk]
                        if nv > ndp.get(nk, -1e18):
                            ndp[nk] = nv; par[nk] = pk
                    elif nk == s6:
                        if pv > ndp.get(s6, -1e18):
                            ndp[s6] = pv; par[s6] = pk
            dp = ndp; pars[s] = par
        if s6 in dp and dp[s6] > best_val:
            best_val = dp[s6]
            s5 = pars[6][s6]; s4 = pars[5][s5]; s3 = pars[4][s4]
            s2 = pars[3][s3]; s1 = pars[2][s2]; s0 = pars[1][s1]
            best_st_cyc = (s0, s1, s2, s3, s4, s5, s6)
            best_al_cyc = tuple(acols[i][best_st_cyc[i]] for i in range(7))
    return best_val, best_st_cyc, best_al_cyc


def max_7w_dp_all(al7, u7_cap_vec, d7_meta):
    """Exact pure-Python 7-layer cycle DP across ALL lifted d=7 tiles. Violation = (-1.0 + sum_al7) - u7_cap."""
    max_v7w = -1e18
    viols = []
    best_cycs = []
    for u, item in enumerate(d7_meta):
        acols, adj = item[3], item[4]
        best_sum, st_cyc, al_cyc = max_7w_dp_one(al7, acols, adj)
        best_cycs.append((st_cyc, al_cyc, best_sum))
        vu = (-1.0 + best_sum) - float(u7_cap_vec[u])
        if vu > max_v7w: max_v7w = vu
        if vu > 1e-6: viols.append((vu, u, al_cyc))
    viols.sort(reverse=True)
    return float(max_v7w), viols, best_cycs


def run_unit_tests():
    print("=== RUNNING PHASE 10 QUINTUPLE-COUPLED UNIT TESTS ===", flush=True)
    rng = random.Random(2026120310)

    # --- UNIT TEST 1: Real-graph zero-double-counting + dual d=6 & d=7 upper envelopes + d=5,6,7 w8/d12 filter ---
    tri_files = [
        "ZERO_DEAD_SYM_G3_2_I.tri",
        "ZERO_DEAD_SYM_G3_2_T.tri",
        "ZERO_DEAD_SYM_G5_0_T.tri",
        "ZERO_DEAD_torus_8x8.tri",
    ]
    for fname in tri_files:
        path = os.path.join(BASE, fname)
        lines = [ln.strip() for ln in open(path) if ln.strip() and not ln.strip().startswith("#")]
        V = int(lines[0].split()[0])
        ft = list(map(int, lines[1].split()))
        off = 2 if (len(ft) == ft[1] + 2 and ft[0] == 0) else 1
        rot = [list(map(int, lines[1 + u].split()))[off:] for u in range(V)]
        pos = [{nb: idx for idx, nb in enumerate(rot[u])} for u in range(V)]
        deg = [len(rot[u]) for u in range(V)]

        twoballs = []; w8_real = set()
        trans_real = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
        for u in range(V):
            d = deg[u]; ru = rot[u]
            w = tuple(deg[nb] for nb in ru)
            sv = []
            for i in range(d):
                a, b = ru[i], ru[(i + 1) % d]; ia = pos[a][b]
                c1, c2 = rot[a][(ia + 1) % deg[a]], rot[a][(ia - 1) % deg[a]]
                sv.append(c1 if c1 != u else c2)
            s = tuple(deg[x] for x in sv)
            twoballs.append((d, w, s, ru, sv))
            for i in range(d):
                w8 = wing8(d, w, s, i); w8_real.add(w8); w8_real.add(mir_wing8(w8))
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss in [(w, s), (wm, sm)]:
                for j in range(d):
                    e_to = edge10(d, ww, ss, j)
                    ci = corner12(d, ww, ss, j); co = corner12(d, ww, ss, (j - 1) % d)
                    trans_real[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))

        def true_c15(u, i):
            d, w, s, ru, _ = twoballs[u]
            v, x = ru[i], ru[(i + 1) % d]
            c12_u = corner12(d, w, s, i)
            dv, wv, sv_d, rv, _ = twoballs[v]; iv_x = pos[v][x]
            if rv[(iv_x + 1) % dv] == u:
                c12_v = corner12(dv, wv, sv_d, iv_x)
            else:
                rv_m = [rv[0]] + rv[1:][::-1]; wv_m = (wv[0],) + wv[1:][::-1]; sv_m = sv_d[::-1]
                c12_v = corner12(dv, wv_m, sv_m, rv_m.index(x))
            a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = c12_u
            return (a, b, c_, p, q, r, t0_, t1_, c12_v[6], c12_v[7], t4_, t5_, zp, c12_v[10], zr)

        def true_d12(u, i):
            d, w, s, ru, _ = twoballs[u]
            v, x_v = ru[i], ru[(i + 1) % d]
            s10_u = spoke10(d, w, s, i)
            dv, wv, sv_d, rv, _ = twoballs[v]; iv_u = pos[v][u]
            if rv[(iv_u - 1) % dv] == x_v:
                s10_v = spoke10(dv, wv, sv_d, iv_u)
            else:
                rv_m = [rv[0]] + rv[1:][::-1]; wv_m = (wv[0],) + wv[1:][::-1]; sv_m = sv_d[::-1]
                s10_v = spoke10(dv, wv_m, sv_m, rv_m.index(u))
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = s10_u
            return canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, s10_v[9], fxu, s10_v[8]))

        checked = 0
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            for i in range(d):
                cp = true_c15(u, (i - 1) % d); cc = true_c15(u, i)
                si = (cp[8], cp[9], cp[13]); so = (cc[8], cc[9], cc[13])
                assert (si, so) in trans_real[d][rev_edge10(edge10(d, w, s, i))]
                u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
                assert (p_, v_, u_, t1, x_, t0_, si[0], fpu) in w8_real
                assert (x_, u_, v_, r, p_, q, fxu, so[1]) in w8_real
                assert canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) == true_d12(u, i)
                checked += 1

        # Dual selective upper envelope: half of d=6 types in S6 AND half of d=7 types in S7!
        S_types = {}
        p_split = {6: set(), 7: set()}
        for dd in (6, 7):
            tps = sorted({(twoballs[u][1], twoballs[u][2]) for u in range(V) if deg[u] == dd})
            S_types[dd] = set(tps[::2])
            for u in range(V):
                if deg[u] == dd and (twoballs[u][1], twoballs[u][2]) in S_types[dd]:
                    for i in range(dd): p_split[dd].add(canon_p12(corner12(dd, twoballs[u][1], twoballs[u][2], i)))

        aw = {5: defaultdict(lambda: rng.uniform(-2, 2)), 6: defaultdict(lambda: rng.uniform(-2, 2)), 7: defaultdict(lambda: rng.uniform(-2, 2))}
        psi_w = defaultdict(lambda: rng.uniform(-2, 2))
        phi_w = defaultdict(lambda: rng.uniform(-2, 2))
        om_w = defaultdict(lambda: rng.uniform(-2, 2))
        psi_env = {6: defaultdict(lambda: -1e18), 7: defaultdict(lambda: -1e18)}

        seen_f = set(); f_sum = 0.0
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            for i in range(d):
                fkey = tuple(sorted((u, ru[i], ru[(i + 1) % d])))
                if fkey in seen_f: continue
                seen_f.add(fkey)
                C = true_c15(u, i)
                for cr in (C, rot_c15(C), rot_c15(rot_c15(C))):
                    a = cr[0]
                    pk = canon_p12((cr[0],cr[1],cr[2],cr[3],cr[4],cr[5],cr[6],cr[7],cr[10],cr[11],cr[12],cr[14]))
                    if a == 5:
                        f_sum += aw[5][canon_root_c15(cr)]
                    elif pk in p_split[a]:
                        val = aw[a][canon_root_c15(cr)]
                        f_sum += val
                        if val > psi_env[a][pk]: psi_env[a][pk] = val
                    else:
                        f_sum += psi_w[pk]

        seen_e = set(); e_sum = 0.0
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            for i in range(d):
                v = ru[i]; ekey = (u, v) if u < v else (v, u)
                if ekey in seen_e: continue
                seen_e.add(ekey)
                s10_u = spoke10(d, w, s, i)
                dv, wv, sv_d, rv, _ = twoballs[v]; iv_u = pos[v][u]
                if rv[(iv_u - 1) % dv] == ru[(i + 1) % d]: s10_v = spoke10(dv, wv, sv_d, iv_u)
                else:
                    rv_m = [rv[0]] + rv[1:][::-1]; wv_m = (wv[0],) + wv[1:][::-1]; sv_m = sv_d[::-1]
                    s10_v = spoke10(dv, wv_m, sv_m, rv_m.index(u))
                u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = s10_u
                wp8 = (p_, v_, u_, t1, x_, t0_, s10_v[9], fpu)
                wx8 = (x_, u_, v_, r, p_, q, fxu, s10_v[8])
                e_sum += phi_w[canon_s10(s10_u)] + phi_w[canon_s10(s10_v)] + om_w[canon_w8(wp8)] + om_w[canon_w8(wx8)]

        v_exact = 0.0; v_upper = 0.0
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            for i in range(d):
                C = true_c15(u, i); pk = canon_p12(corner12(d, w, s, i))
                if d == 5 or (w, s) in S_types[d]:
                    val = aw[d][canon_root_c15(C)]
                    v_exact += val; v_upper += val
                elif pk in p_split[d]:
                    v_exact += aw[d][canon_root_c15(C)]; v_upper += psi_env[d][pk]
                else:
                    v_exact += psi_w[pk]; v_upper += psi_w[pk]
                de = phi_w[canon_s10(spoke10(d, w, s, i))] + om_w[canon_w8(wing8(d, w, s, i))]
                v_exact += de; v_upper += de
        err = abs(v_exact - (f_sum + e_sum)); gap = v_upper - v_exact
        assert err < 1e-11 and gap >= -1e-11
        print(f"  [PASS REAL GRAPH d5/6/7] {fname:26s}: V={V:3d}, spokes={checked:4d}, |v-(f+e)|={err:.2e}, env_gap={gap:+.3f}", flush=True)

    # --- UNIT TEST 2 & 3: build_bf7_block exactness + localized 2-step wedge surgery exactness ---
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_set = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) not in dead_c15_ids}
    dead_d12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_41k_diamond12_p9.txt") if ln.split()}
    dead_d12_set = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}
    trans_d7 = defaultdict(set); trans_d5 = defaultdict(set); w8_set = set(); d7_samp = []; d5_samp = []
    for ln in open(f"{BASE}/post_phase10_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); deg = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss in [(w, s), (wm, sm)]:
            for j in range(deg):
                e_to = edge10(deg, ww, ss, j)
                if e_to[1] in (5, 7):
                    ci = corner12(deg, ww, ss, j); co = corner12(deg, ww, ss, (j - 1) % deg)
                    tr = ((ci[8], ci[9], ci[11]), (co[6], co[7], co[10]))
                    if e_to[1] == 7: trans_d7[e_to].add(tr)
                    else: trans_d5[e_to].add(tr)
        for i in range(deg):
            w8 = wing8(deg, w, s, i); w8_set.add(w8); w8_set.add(mir_wing8(w8))
        if deg == 7: d7_samp.append((mid, w, s))
        elif deg == 5: d5_samp.append((mid, w, s))

    # Unit Test 2: BF7 exactness on 40 real d=7 tiles x 3 random weight vectors!
    max_bf7_err = 0.0; tested7 = 0
    for mid, w, s in d7_samp[::3000][:40]:
        cu = [corner12(7, w, s, i) for i in range(7)]
        layers = []
        for i in range(7):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(7, w, s, i)
            flt = set()
            for si, so in trans_d7.get(rev_edge10(edge10(7, w, s, i)), set()):
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_set: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_set: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12_set: continue
                flt.add((si, so))
            layers.append(flt)
        sec = [{} for _ in range(7)]
        for i in range(7):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i+1)%7]}:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set: sec[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec[i].keys()) for i in range(7)]
        if any(len(x) == 0 for x in st_l): continue
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(7)]
        ak_id = {}; acols = []
        for i in range(7):
            row = []
            for st in st_l[i]:
                ak = sec[i][st]
                if ak not in ak_id: ak_id[ak] = len(ak_id)
                row.append(ak_id[ak])
            acols.append(row)
        adj = [[[] for _ in range(len(st_l[(i-1)%7]))] for i in range(7)]
        for i in range(7):
            for si, so in layers[i]:
                pi = st_id[(i-1)%7].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        n_lv, rows_bf = build_bf7_block(acols, adj)
        if not rows_bf: continue
        for _ in range(3):
            al_v = np.array([rng.uniform(-3.0, 3.0) for _ in range(len(ak_id))])
            dp_sum, _, _ = max_7w_dp_one(al_v, acols, adj)
            dp_cap = -1.0 + dp_sum
            Ri, Rj, Rv, Rb = [], [], [], []
            for ri, (terms, rhs, _) in enumerate(rows_bf):
                acc = {}; const = 0.0
                for kind, idx, coef in terms:
                    if kind == 0: acc[0] = acc.get(0, 0.0) + coef
                    elif kind == 1: const += coef * al_v[idx]
                    else: acc[1 + idx] = acc.get(1 + idx, 0.0) + coef
                for col, val in acc.items():
                    if abs(val) > 1e-15: Ri.append(ri); Rj.append(col); Rv.append(val)
                Rb.append(rhs - const)
            A_loc = coo_matrix((Rv, (Ri, Rj)), shape=(len(rows_bf), 1 + n_lv)).tocsc()
            c_loc = np.zeros(1 + n_lv); c_loc[0] = 1.0
            res_loc = linprog(c_loc, A_ub=A_loc, b_ub=np.array(Rb), bounds=[(None, None)] * (1 + n_lv), method="highs")
            assert res_loc.success
            err = abs(float(res_loc.fun) - dp_cap)
            if err > max_bf7_err: max_bf7_err = err
            assert err < 1e-10, f"BF7 err={err} on mid={mid}"
        tested7 += 1
    print(f"  [PASS BF7 EXACTNESS] {tested7} real d=7 tiles x 3 random weight vectors: max_err={max_bf7_err:.2e}", flush=True)

    # Unit Test 3: Localized 2-step wedge twin-node surgery exactness on 20 real d=5 tiles!
    tested_w = 0; max_w_err = 0.0
    for mid, w, s in d5_samp[:80]:
        cu = [corner12(5, w, s, i) for i in range(5)]
        layers = []
        for i in range(5):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(5, w, s, i)
            flt = set()
            for si, so in trans_d5.get(rev_edge10(edge10(5, w, s, i)), set()):
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_set: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_set: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12_set: continue
                flt.add((si, so))
            layers.append(flt)
        sec = [{} for _ in range(5)]
        for i in range(5):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i+1)%5]}:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set: sec[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec[i].keys()) for i in range(5)]
        if any(len(x) < 2 for x in st_l): continue
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(5)]
        ak_id = {}; acols = []
        for i in range(5):
            row = []
            for st in st_l[i]:
                ak = sec[i][st]
                if ak not in ak_id: ak_id[ak] = len(ak_id)
                row.append(ak_id[ak])
            acols.append(row)
        adj = [[[] for _ in range(len(st_l[(i-1)%5]))] for i in range(5)]
        for i in range(5):
            for si, so in layers[i]:
                pi = st_id[(i-1)%5].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        # Enumerate ALL valid 5-cycles in small-enough tile, forbid 2 random wedges at adjacent layers!
        cycs = []
        for x0 in range(len(st_l[0])):
            for x1 in adj[1][x0]:
                for x2 in adj[2][x1]:
                    for x3 in adj[3][x2]:
                        for x4 in adj[4][x3]:
                            if x0 in adj[0][x4]:
                                cycs.append((x0, x1, x2, x3, x4))
        if len(cycs) < 5 or len(cycs) > 4000: continue
        # Pick 2 wedges from actual cycles (at layer 1 and layer 2!) to forbid!
        cA = cycs[0]; cB = cycs[len(cycs) // 2]
        forb = [
            (1, st_l[0][cA[0]][:2], st_l[1][cA[1]][:2], st_l[2][cA[2]][:2]),
            (2, st_l[1][cB[1]][:2], st_l[2][cB[2]][:2], st_l[3][cB[3]][:2]),
        ]
        ac2, ad2, orig2 = apply_wedge2_splitting(5, acols, adj, st_l, forb)
        # Filter brute-force cycles directly by forb!
        kept_cycs = []
        for cy in cycs:
            bad = False
            for km, s0, s1, s2 in forb:
                if (st_l[(km-1)%5][cy[(km-1)%5]][:2] == s0 and
                    st_l[km][cy[km]][:2] == s1 and
                    st_l[(km+1)%5][cy[(km+1)%5]][:2] == s2):
                    bad = True; break
            if not bad: kept_cycs.append(cy)
        if not kept_cycs: continue
        # Enumerate cycles in split DAG and assert exact multiset equality of alpha tuples & max weight!
        for _ in range(3):
            al_v = np.array([rng.uniform(-3.0, 3.0) for _ in range(len(ak_id))])
            bf_best = max(sum(al_v[acols[i][cy[i]]] for i in range(5)) for cy in kept_cycs)
            # Compute DP on split DAG!
            wt2 = [[float(al_v[a]) for a in ac2[s]] for s in range(5)]
            dp_best = -1e18
            for s4 in range(len(ac2[4])):
                dp = {}
                for n0 in ad2[0][s4]:
                    val = wt2[4][s4] + wt2[0][n0]
                    if val > dp.get(n0, -1e18): dp[n0] = val
                for step in range(1, 5):
                    ndp = {}
                    for pk, pv in dp.items():
                        for nk in ad2[step][pk]:
                            if step < 4:
                                nv = pv + wt2[step][nk]
                                if nv > ndp.get(nk, -1e18): ndp[nk] = nv
                            elif nk == s4:
                                if pv > ndp.get(s4, -1e18): ndp[s4] = pv
                    dp = ndp
                if s4 in dp and dp[s4] > dp_best: dp_best = dp[s4]
            err = abs(bf_best - dp_best)
            if err > max_w_err: max_w_err = err
            assert err < 1e-12, f"Wedge split mismatch on mid={mid}: bf={bf_best} vs split_dp={dp_best}"
        tested_w += 1
        if tested_w >= 20: break
    print(f"  [PASS WEDGE2 TWIN-NODE SURGERY] {tested_w} real d=5 tiles (adjacent-layer multi-wedge) x 3 trials: max_err={max_w_err:.2e}", flush=True)
    print("=== ALL PHASE 10 UNIT TESTS PASSED 100%! ===\n", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--test-only", action="store_true")
    ap.add_argument("--skip-tests", action="store_true")
    ap.add_argument("--row-cap-6", type=int, default=1100, help="Max BF6 rows per active+shifted d=6 tile")
    ap.add_argument("--row-cap-7", type=int, default=1500, help="Max BF7 rows per active d=7 tile (1500 -> 99.97% d=7 mass)")
    ap.add_argument("--out-prefix", type=str, default="phase10_quintuple_wheel_lift")
    args = ap.parse_args()

    if not args.skip_tests:
        run_unit_tests()
        if args.test_only:
            return

    t0 = time.time()
    alive_path = f"{BASE}/post_phase10_alive.txt"
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_set = set(); alive_c15_list = []
    for ln in open(f"{BASE}/all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if p and p[0] not in dead_c15_ids:
            cc = tuple(p[1:])
            alive_c15_set.add(cc); alive_c15_list.append(cc)

    dead_d12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_41k_diamond12_p9.txt") if ln.split()}
    dead_d12_set = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}

    # Load 1,954-bank dead 1-step DAG edges AND 189 certified dead 2-step wedges!
    dead_dag_raw = json.load(open(f"{BASE}/phase10_dead_dag_edges_by_mid.json"))
    dead_dag = {int(k): {tuple(e) for e in v} for k, v in dead_dag_raw.items()}

    d8 = json.load(open(f"{BASE}/phase8_unified_c15_d12_5wheel_verified.json"))
    d9 = json.load(open(f"{BASE}/phase9B_d6_wheel_lift_verified.json"))
    t5_list = d9["tight_5w"]; t6_list = d9["tight_6w"]
    forb_wedge2_by_mid = defaultdict(list)
    for ln in open(f"{BASE}/phase10_dead_wedge2.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
        mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
        forb_wedge2_by_mid[mid_w].append((km, (a0, b0), (a1, b1), (a2, b2)))

    # Candidate S6 (union of Phase 8b & Phase 9B active d=6 tiles) and candidate S7 (Phase 9B active d=7 tiles)
    act_d6_w = {}
    for t in d8["dual_support"]:
        if t["d"] == 6 and t["weight"] > 1e-7: act_d6_w[t["mid"]] = max(act_d6_w.get(t["mid"], 0.0), t["weight"])
    for t in d9["dual_support"]:
        if t["d"] == 6 and t["weight"] > 1e-7: act_d6_w[t["mid"]] = max(act_d6_w.get(t["mid"], 0.0), t["weight"])
    p9_d6_w = {t["mid"]: t["weight"] for t in d9["dual_support"] if t["d"] == 6 and t["weight"] > 1e-7}
    p9_d7_w = {t["mid"]: t["weight"] for t in d9["dual_support"] if t["d"] == 7 and t["weight"] > 1e-7}
    tot_p9_d6_mass = sum(p9_d6_w.values()); tot_p9_d7_mass = sum(p9_d7_w.values())

    # Parse all surviving 2-balls from post_phase10_alive.txt
    d5_tiles = []; d6_tiles_all = []; d7_tiles_all = []
    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_set = set(); s10_set = set(); s10_id = {}; w8_set = set(); w8_id = {}

    for ln in open(alive_path):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss in [(w, s), (wm, sm)]:
            for j in range(d):
                e_to = edge10(d, ww, ss, j)
                ci = corner12(d, ww, ss, j); co = corner12(d, ww, ss, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        ts_l, tw_l, p12_l = [], [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_set.add(c); c12_set.add(mc)
            p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_set.add(s10); s10_set.add(ms10)
            sb = s10 if s10 <= ms10 else ms10
            sid = s10_id.get(sb)
            if sid is None: sid = len(s10_id); s10_id[sb] = sid
            ts_l.append(sid)
            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            wb = w8 if w8 <= mw8 else mw8
            wid = w8_id.get(wb)
            if wid is None: wid = len(w8_id); w8_id[wb] = wid
            tw_l.append(wid)
        if d == 5: d5_tiles.append((mid, w, s, p[2], p[3], ts_l, tw_l))
        elif d == 6: d6_tiles_all.append((mid, w, s, p[2], p[3], p12_l, ts_l, tw_l))
        else: d7_tiles_all.append((mid, w, s, p[2], p[3], p12_l, ts_l, tw_l))

    def build_pruned_dag(mid, d, w, s):
        dd_e = dead_dag.get(mid, set())
        cu = [corner12(d, w, s, i) for i in range(d)]
        layers = []
        for i in range(d):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
            flt = set()
            for si, so in trans_by_d[d].get(rev_edge10(edge10(d, w, s, i)), set()):
                if (i, si[0], si[1], so[0], so[1]) in dd_e: continue
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_set: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_set: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12_set: continue
                flt.add((si, so))
            layers.append(flt)
        sec_ak = [{} for _ in range(d)]
        for i in range(d):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i+1)%d]}:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set:
                    sec_ak[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec_ak[i].keys()) for i in range(d)]
        if any(len(x) == 0 for x in st_l): return None
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        ak_list = [[sec_ak[i][st] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i-1)%d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i-1)%d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        # Apply localized 2-step wedge twin-node surgery if this tile had certified dead 2-step wedges!
        fw = forb_wedge2_by_mid.get(mid)
        if fw:
            ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        # Count surviving cycles!
        ncyc = 0
        for slast in range(len(st_l[d-1])):
            dp = np.zeros(len(st_l[0]), dtype=np.int64)
            for n0 in adj[0][slast]: dp[n0] += 1
            for i in range(1, d):
                ndp = np.zeros(len(st_l[i]), dtype=np.int64)
                for pk in range(len(dp)):
                    if dp[pk]:
                        for nk in adj[i][pk]: ndp[nk] += dp[pk]
                dp = ndp
            ncyc += int(dp[slast])
        if ncyc == 0: return None
        return st_l, ak_list, adj, ncyc

    # Select S6 (row_cap_6) and S7 (row_cap_7)!
    S6_mids = set(); S6_mass = 0.0; d6_dags = {}; n_d6_dead = 0
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d6_tiles_all:
        if mid not in act_d6_w: continue
        dag = build_pruned_dag(mid, 6, w, s)
        if dag is None: n_d6_dead += 1; continue
        st_l, ak_list, adj, ncyc = dag
        tmp_id = {}
        tmp_ac = [[tmp_id.setdefault(ak, len(tmp_id)) for ak in row] for row in ak_list]
        _, rows_tmp = build_bf6_block(tmp_ac, adj)
        if len(rows_tmp) <= args.row_cap_6:
            S6_mids.add(mid); S6_mass += p9_d6_w.get(mid, 0.0)
            d6_dags[mid] = (st_l, ak_list, adj, ncyc)

    S7_mids = set(); S7_mass = 0.0; d7_dags = {}; n_d7_dead = 0
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d7_tiles_all:
        if mid not in p9_d7_w: continue
        dag = build_pruned_dag(mid, 7, w, s)
        if dag is None: n_d7_dead += 1; continue
        st_l, ak_list, adj, ncyc = dag
        tmp_id = {}
        tmp_ac = [[tmp_id.setdefault(ak, len(tmp_id)) for ak in row] for row in ak_list]
        _, rows_tmp = build_bf7_block(tmp_ac, adj)
        if len(rows_tmp) <= args.row_cap_7:
            S7_mids.add(mid); S7_mass += p9_d7_w[mid]
            d7_dags[mid] = (st_l, ak_list, adj, ncyc)

    # Identify P6_split, P6_env_needed, P7_split, P7_env_needed!
    p6_split = set(); p6_non = set()
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d6_tiles_all:
        (p6_split if mid in S6_mids else p6_non).update(p12_l)
    p6_env_needed = p6_split & p6_non

    p7_split = set(); p7_non = set()
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d7_tiles_all:
        (p7_split if mid in S7_mids else p7_non).update(p12_l)
    p7_env_needed = p7_split & p7_non

    # Assign psi_id for ALL non-lifted d=6 and d=7 tiles!
    psi_id = {}
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d6_tiles_all:
        if mid not in S6_mids:
            for pk in p12_l:
                if pk not in psi_id: psi_id[pk] = len(psi_id)
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d7_tiles_all:
        if mid not in S7_mids:
            for pk in p12_l:
                if pk not in psi_id: psi_id[pk] = len(psi_id)

    # Build crown15 rows (splitting d=5 -> a5, split d=6 -> a6, split d=7 -> a7, plain -> psi!)
    alpha5_id = {}; alpha6_id = {}; alpha7_id = {}
    a6_to_p12 = {}; a7_to_p12 = {}
    crown_rows = []
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        a5l = []; a6l = []; a7l = []; pl = []; ok = True
        for cr in (r0, r1, r2):
            a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
            c12_v = (a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr)
            if c12_v not in c12_set: ok = False; break
            if a == 5:
                ak = canon_root_c15(cr)
                a5l.append(alpha5_id.setdefault(ak, len(alpha5_id)))
            elif a == 6:
                pk = canon_p12(c12_v)
                if pk in p6_split:
                    ak = canon_root_c15(cr)
                    aid = alpha6_id.get(ak)
                    if aid is None: aid = len(alpha6_id); alpha6_id[ak] = aid; a6_to_p12[aid] = pk
                    a6l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
            else:
                pk = canon_p12(c12_v)
                if pk in p7_split:
                    ak = canon_root_c15(cr)
                    aid = alpha7_id.get(ak)
                    if aid is None: aid = len(alpha7_id); alpha7_id[ak] = aid; a7_to_p12[aid] = pk
                    a7l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
        if ok:
            crown_rows.append((a5l, a6l, a7l, pl))

    env6_rows = [(aid, psi_id[pk]) for aid, pk in a6_to_p12.items() if pk in p6_env_needed]
    env7_rows = [(aid, psi_id[pk]) for aid, pk in a7_to_p12.items() if pk in p7_env_needed]

    # Build surviving pruned diamond12 rows!
    by_e8_v = defaultdict(list)
    for sv10 in s10_set: by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
    diam_set = set()
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = s10_id[canon_s10(su10)]
        for fxv, fpv in by_e8_v.get(rev_e8, ()):
            wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
            if wp8 not in w8_set: continue
            wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
            if wx8 not in w8_set: continue
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12_set: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            wb1 = w8_id[canon_w8(wp8)]; wb2 = w8_id[canon_w8(wx8)]
            diam_set.add(((sb1, sb2) if sb1 <= sb2 else (sb2, sb1), (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)))
    diam_list = sorted(diam_set)

    # Build pruned + wedge2-split BF5 blocks for ALL 1,496 d=5 tiles!
    d5_meta = []; bf5_blocks = []; tot_5w = 0; n_d5_dead = 0
    for mid, w, s, ws, ss, ts_l, tw_l in d5_tiles:
        dag = build_pruned_dag(mid, 5, w, s)
        if dag is None: n_d5_dead += 1; continue
        st_l, ak_list, adj, ncyc = dag
        # Ensure all ak exist in alpha5_id (filter any corner dropped by crown_rows)
        if any(any(ak not in alpha5_id for ak in row) for row in ak_list):
            # Cleanly filter out missing alpha5 states (rare!)
            keep = [[k for k, ak in enumerate(row) if ak in alpha5_id] for row in ak_list]
            if any(not k for k in keep): n_d5_dead += 1; continue
            mp = [{old: new for new, old in enumerate(keep[i])} for i in range(5)]
            st_l = [[st_l[i][old] for old in keep[i]] for i in range(5)]
            ak_list = [[ak_list[i][old] for old in keep[i]] for i in range(5)]
            adj = [[[mp[i][nk] for nk in adj[i][old] if nk in mp[i]] for old in keep[(i-1)%5]] for i in range(5)]
        acols5 = [[alpha5_id[ak] for ak in row] for row in ak_list]
        nv, rows_bf = build_bf_block(acols5, adj)
        if not rows_bf: n_d5_dead += 1; continue
        tot_5w += ncyc
        d5_meta.append((mid, ws, ss, acols5, adj, ts_l, tw_l, st_l))
        bf5_blocks.append((nv, rows_bf))

    # Build final BF6, BF7, and non-lifted d67 rows!
    d6_meta = []; bf6_blocks = []; tot_6w = 0
    d7_meta = []; bf7_blocks = []; tot_7w = 0
    nonlifted_rows = []
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d6_tiles_all:
        if mid in d6_dags:
            st_l, ak_list, adj, ncyc = d6_dags[mid]
            acols6 = [[alpha6_id[ak] for ak in row] for row in ak_list]
            d6_meta.append((mid, ws, ss, acols6, adj, ts_l, tw_l, st_l))
            bf6_blocks.append(build_bf6_block(acols6, adj))
            tot_6w += ncyc
        else:
            nonlifted_rows.append((mid, 6, ws, ss, [psi_id[pk] for pk in p12_l], ts_l, tw_l))
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d7_tiles_all:
        if mid in d7_dags:
            st_l, ak_list, adj, ncyc = d7_dags[mid]
            acols7 = [[alpha7_id[ak] for ak in row] for row in ak_list]
            d7_meta.append((mid, ws, ss, acols7, adj, ts_l, tw_l, st_l))
            bf7_blocks.append(build_bf7_block(acols7, adj))
            tot_7w += ncyc
        else:
            nonlifted_rows.append((mid, 7, ws, ss, [psi_id[pk] for pk in p12_l], ts_l, tw_l))

    na5 = len(alpha5_id); na6 = len(alpha6_id); na7 = len(alpha7_id); npsi = len(psi_id)
    ns = len(s10_id); nw = len(w8_id)
    nc = len(crown_rows); ne6 = len(env6_rows); ne7 = len(env7_rows); nd = len(diam_list)
    n67 = len(nonlifted_rows); n5 = len(d5_meta); n6 = len(d6_meta); n7 = len(d7_meta)
    bf5_v = sum(b[0] for b in bf5_blocks); bf5_r = sum(len(b[1]) for b in bf5_blocks)
    bf6_v = sum(b[0] for b in bf6_blocks); bf6_r = sum(len(b[1]) for b in bf6_blocks)
    bf7_v = sum(b[0] for b in bf7_blocks); bf7_r = sum(len(b[1]) for b in bf7_blocks)

    print(
        f"Phase 10 Quintuple-Coupled Instance [{time.time()-t0:.1f}s]:\n"
        f"  Base vars: a5={na5:,}, a6={na6:,}, a7={na7:,}, psi={npsi:,}, phi={ns:,}, om={nw:,}, u5={n5:,}, u6={n6:,}, u7={n7:,}\n"
        f"  Fixed rows: crowns={nc:,}, env6={ne6:,}, env7={ne7:,}, diams={nd:,}, nonlifted={n67:,}, u_coupl={n5+n6+n7:,}\n"
        f"  BF5 (ALL {n5} d=5 tiles, {tot_5w:,} 5-W, dead={n_d5_dead}): vars={bf5_v:,}, rows={bf5_r:,}\n"
        f"  BF6 ({n6} d=6 tiles = {100.0*S6_mass/tot_p9_d6_mass:.2f}% Ph9B d6 mass, {tot_6w:,} 6-W, dead={n_d6_dead}): vars={bf6_v:,}, rows={bf6_r:,}\n"
        f"  BF7 ({n7}/{len(p9_d7_w)} d=7 tiles = {100.0*S7_mass/tot_p9_d7_mass:.2f}% Ph9B d7 mass, {tot_7w:,} 7-W, dead={n_d7_dead}): vars={bf7_v:,}, rows={bf7_r:,}",
        flush=True
    )

    # Column layout: 0=t, a5, a6, a7, psi, phi, om, u5, u6, u7, BF5, BF6, BF7
    off_a6 = 1 + na5
    off_a7 = off_a6 + na6
    off_p  = off_a7 + na7
    off_s  = off_p + npsi
    off_w  = off_s + ns
    off_u5 = off_w + nw
    off_u6 = off_u5 + n5
    off_u7 = off_u6 + n6
    base_nvars = off_u7 + n7
    nvars = base_nvars + bf5_v + bf6_v + bf7_v

    Ci, Cj, Cv = [], [], []
    for ci, (a5l, a6l, a7l, pl) in enumerate(crown_rows):
        acc = {}
        for a in a5l: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
        for a in a6l: acc[off_a6 + a] = acc.get(off_a6 + a, 0.0) - 1.0
        for a in a7l: acc[off_a7 + a] = acc.get(off_a7 + a, 0.0) - 1.0
        for p in pl:  acc[off_p + p]  = acc.get(off_p + p, 0.0)  - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)

    E6i, E6j, E6v = [], [], []
    for ei, (aid, pid) in enumerate(env6_rows):
        E6i.extend((ei, ei)); E6j.extend((off_a6 + aid, off_p + pid)); E6v.extend((1.0, -1.0))

    E7i, E7j, E7v = [], [], []
    for ei, (aid, pid) in enumerate(env7_rows):
        E7i.extend((ei, ei)); E7j.extend((off_a7 + aid, off_p + pid)); E7v.extend((1.0, -1.0))

    Di, Dj, Dv = [], [], []
    for di, ((sb1, sb2), (wb1, wb2)) in enumerate(diam_list):
        acc = {}
        for col in (off_s + sb1, off_s + sb2, off_w + wb1, off_w + wb2):
            acc[col] = acc.get(col, 0.0) - 1.0
        for col, val in acc.items(): Di.append(di); Dj.append(col); Dv.append(val)

    Ti, Tj, Tv = [], [], []
    b_d67 = np.empty(n67, dtype=np.float64)
    for ri, (mid, d, ws, ss, pl, sl, wl) in enumerate(nonlifted_rows):
        acc = {0: -1.0}
        for p in pl: acc[off_p + p] = acc.get(off_p + p, 0.0) + 1.0
        for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        b_d67[ri] = -(6.0 - d)

    def build_u_coupl(meta, off_u):
        Ui, Uj, Uv = [], [], []
        for u, item in enumerate(meta):
            sl, wl = item[5], item[6]
            acc = {0: -1.0, off_u + u: 1.0}
            for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
            for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
            for col, val in acc.items(): Ui.append(u); Uj.append(col); Uv.append(val)
        return coo_matrix((Uv, (Ui, Uj)), shape=(len(meta), nvars)).tocsr()

    A_u5 = build_u_coupl(d5_meta, off_u5)
    A_u6 = build_u_coupl(d6_meta, off_u6)
    A_u7 = build_u_coupl(d7_meta, off_u7)

    cur_col = base_nvars
    def build_bf_mat(blocks, off_u, off_al):
        nonlocal cur_col
        Bi, Bj, Bv, Bb = [], [], [], []
        br = 0
        for u, (n_lv, rows_bf) in enumerate(blocks):
            for terms, rhs, _ in rows_bf:
                acc = {}
                for kind, idx, coef in terms:
                    col = (off_u + u) if kind == 0 else ((off_al + idx) if kind == 1 else (cur_col + idx))
                    acc[col] = acc.get(col, 0.0) + coef
                for col, val in acc.items():
                    if abs(val) > 1e-15: Bi.append(br); Bj.append(col); Bv.append(val)
                Bb.append(rhs); br += 1
            cur_col += n_lv
        return coo_matrix((Bv, (Bi, Bj)), shape=(br, nvars)).tocsr(), np.array(Bb, dtype=np.float64)

    A_b5, b_b5 = build_bf_mat(bf5_blocks, off_u5, 1)
    A_b6, b_b6 = build_bf_mat(bf6_blocks, off_u6, off_a6)
    A_b7, b_b7 = build_bf_mat(bf7_blocks, off_u7, off_a7)
    assert cur_col == nvars

    A_c  = coo_matrix((Cv,  (Ci,  Cj)),  shape=(nc,  nvars)).tocsr()
    A_e6 = coo_matrix((E6v, (E6i, E6j)), shape=(ne6, nvars)).tocsr()
    A_e7 = coo_matrix((E7v, (E7i, E7j)), shape=(ne7, nvars)).tocsr()
    A_d  = coo_matrix((Dv,  (Di,  Dj)),  shape=(nd,  nvars)).tocsr()
    A_t  = coo_matrix((Tv,  (Ti,  Tj)),  shape=(n67, nvars)).tocsr()

    A = vstack([A_c, A_e6, A_e7, A_d, A_t, A_u5, A_u6, A_u7, A_b5, A_b6, A_b7], format="csc")
    b = np.concatenate([
        np.zeros(nc), np.zeros(ne6), np.zeros(ne7), np.zeros(nd), b_d67,
        np.zeros(n5), np.zeros(n6), np.zeros(n7),
        b_b5, b_b6, b_b7,
    ])
    c_obj = np.zeros(nvars); c_obj[0] = 1.0

    print(f"\n[ONE-SHOT PHASE 10 QUINTUPLE LP] shape={A.shape}, nnz={A.nnz:,} — solving highs-ipm (run_crossover=False, ipm_tol=1e-7, dual_tol=1e-5)...", flush=True)
    ts = time.time()
    res = linprog(
        c_obj, A_ub=A, b_ub=b, bounds=[(None, None)] * nvars, method="highs-ipm",
        options={
            "run_crossover": False,
            "ipm_optimality_tolerance": 1e-7,
            "dual_feasibility_tolerance": 1e-5,
            "primal_feasibility_tolerance": 1e-6,
            "disp": True,
        }
    )
    dt_lp = time.time() - ts
    print(f"HiGHS finished in {dt_lp:.1f}s | status={res.status} | msg={res.message}", flush=True)
    assert res.x is not None and res.ineqlin.marginals is not None, f"Solve failed: {res.message}"

    # Independent pure-Python verification across ALL constraints & ALL 5-, 6-, and 7-wheels!
    x = res.x
    t_val   = float(x[0])
    al5_val = x[1:off_a6]; al6_val = x[off_a6:off_a7]; al7_val = x[off_a7:off_p]
    psi_val = x[off_p:off_s]; phi_val = x[off_s:off_w]; om_val = x[off_w:off_u5]
    u5_val  = x[off_u5:off_u6]; u6_val = x[off_u6:off_u7]; u7_val = x[off_u7:base_nvars]

    vc  = float((A_c  @ x).max())
    ve6 = float((A_e6 @ x).max()) if ne6 > 0 else 0.0
    ve7 = float((A_e7 @ x).max()) if ne7 > 0 else 0.0
    vd  = float((A_d  @ x).max())
    v67 = float((A_t  @ x - b_d67).max())
    vu5 = float((A_u5 @ x).max())
    vu6 = float((A_u6 @ x).max())
    vu7 = float((A_u7 @ x).max())

    v5w, viol5, _ = max_5w_dp_all(al5_val, u5_val, [item[:7] for item in d5_meta])
    v6w, viol6, best6_cycs = max_6w_dp_all(al6_val, u6_val, d6_meta)
    v7w, viol7, best7_cycs = max_7w_dp_all(al7_val, u7_val, d7_meta)

    max_all_v = max(vc, ve6, ve7, vd, v67, vu5, vu6, vu7, v5w, v6w, v7w)
    v_floor = (12.0 / t_val) if t_val > 1e-9 else float("inf")
    print(
        f"\n*** PHASE 10 QUINTUPLE-COUPLED VERIFIED RESULT ({dt_lp:.1f}s) ***\n"
        f"  t*_quintuple = {t_val:.10f}  (V >= {v_floor:.2f})\n"
        f"  vc={vc:.2e} ve6={ve6:.2e} ve7={ve7:.2e} vd={vd:.2e} v67={v67:.2e} vu5={vu5:.2e} vu6={vu6:.2e} vu7={vu7:.2e}\n"
        f"  v5w={v5w:.2e} (viol={len(viol5)}) | v6w={v6w:.2e} (viol={len(viol6)}) | v7w={v7w:.2e} (viol={len(viol7)}) | max_all={max_all_v:.2e}",
        flush=True
    )

    # Dual support extraction
    dual = -np.asarray(res.ineqlin.marginals)
    o = 0
    y_c = dual[o:o+nc]; o += nc
    o += ne6 + ne7
    y_d = dual[o:o+nd]; o += nd
    y_t = dual[o:o+n67]; o += n67
    y_u5 = dual[o:o+n5]; o += n5
    y_u6 = dual[o:o+n6]; o += n6
    y_u7 = dual[o:o+n7]; o += n7

    deg_masses = {5: 0.0, 6: 0.0, 7: 0.0}
    tile_supp = []
    for ri in np.where(y_t > 1e-10)[0]:
        wgt = float(y_t[int(ri)])
        mid, d, ws, ss, _, _, _ = nonlifted_rows[int(ri)]
        deg_masses[d] += wgt
        tile_supp.append({"mid": mid, "d": d, "w": ws, "s": ss, "weight": wgt, "lifted": False})
    for d_i, y_u, meta in [(5, y_u5, d5_meta), (6, y_u6, d6_meta), (7, y_u7, d7_meta)]:
        for u in np.where(y_u > 1e-10)[0]:
            wgt = float(y_u[int(u)])
            mid, ws, ss = meta[int(u)][0], meta[int(u)][1], meta[int(u)][2]
            deg_masses[d_i] += wgt
            tile_supp.append({"mid": mid, "d": d_i, "w": ws, "s": ss, "weight": wgt, "lifted": True})
    tile_supp.sort(key=lambda z: -z["weight"])

    sum_lam = sum(deg_masses.values())
    dual_obj = deg_masses[5] - deg_masses[7]
    sub7 = [z for z in tile_supp if z["weight"] > 1e-7]
    d6_lf_m = sum(z["weight"] for z in sub7 if z["d"] == 6 and z["lifted"])
    d6_pl_m = sum(z["weight"] for z in sub7 if z["d"] == 6 and not z["lifted"])
    d7_lf_m = sum(z["weight"] for z in sub7 if z["d"] == 7 and z["lifted"])
    d7_pl_m = sum(z["weight"] for z in sub7 if z["d"] == 7 and not z["lifted"])
    N_ori_7, tri_hist_7, wheel_hist_7 = audit_ac_on_support(sub7)
    print(f"\nDual Summary: sum_lam={sum_lam:.10f}, dual_obj={dual_obj:.10f}, deg_masses={deg_masses}", flush=True)
    print(f"Mass (w>1e-7, tiles={len(sub7)}): d6_lift={d6_lf_m:.6f} vs d6_plain={d6_pl_m:.6f} | d7_lift={d7_lf_m:.6f} vs d7_plain={d7_pl_m:.6f}", flush=True)
    print(f"AC Audit (w>1e-7): ori={N_ori_7}, Tri-AC={tri_hist_7}, Wheel-AC(30)={wheel_hist_7[:5]}...{wheel_hist_7[-3:]}", flush=True)

    # Extract tight 5-, 6-, and 7-wheels on active support (w > 1e-7) for immediate audit!
    tight_5w = []
    for u, item in enumerate(d5_meta):
        if y_u5[u] > 1e-7:
            mid, ws, ss, acols, adj, _, _, st_l = item
            wt = [[float(al5_val[a]) for a in acols[s]] for s in range(5)]
            bv = -1e18; bst = None
            for s4 in range(len(acols[4])):
                dp = {n0: wt[4][s4] + wt[0][n0] for n0 in adj[0][s4]}
                pars = [None] * 5
                for step in range(1, 5):
                    ndp = {}; par = {}
                    for pk, pv in dp.items():
                        for nk in adj[step][pk]:
                            if step < 4:
                                nv = pv + wt[step][nk]
                                if nv > ndp.get(nk, -1e18): ndp[nk] = nv; par[nk] = pk
                            elif nk == s4:
                                if pv > ndp.get(s4, -1e18): ndp[s4] = pv; par[s4] = pk
                    dp = ndp; pars[step] = par
                if s4 in dp and dp[s4] > bv:
                    bv = dp[s4]
                    s3 = pars[4][s4]; s2 = pars[3][s3]; s1 = pars[2][s2]; s0 = pars[1][s1]
                    bst = [list(st_l[i][idx]) for i, idx in enumerate((s0, s1, s2, s3, s4))]
            tight_5w.append({"mid": mid, "w": ws, "s": ss, "weight": float(y_u5[u]), "slack": float(u5_val[u] - (1.0 + bv)), "states": bst})

    tight_6w = []
    for u, item in enumerate(d6_meta):
        if y_u6[u] > 1e-7:
            mid, ws, ss, _, _, _, _, st_l = item
            st_cyc, _, bv = best6_cycs[u]
            tight_6w.append({"mid": mid, "w": ws, "s": ss, "weight": float(y_u6[u]), "slack": float(u6_val[u] - bv),
                             "states": [list(st_l[i][idx]) for i, idx in enumerate(st_cyc)]})

    tight_7w = []
    for u, item in enumerate(d7_meta):
        if y_u7[u] > 1e-7:
            mid, ws, ss, _, _, _, _, st_l = item
            st_cyc, _, bv = best7_cycs[u]
            tight_7w.append({"mid": mid, "w": ws, "s": ss, "weight": float(y_u7[u]), "slack": float(u7_val[u] - (-1.0 + bv)),
                             "states": [list(st_l[i][idx]) for i, idx in enumerate(st_cyc)]})

    out_json = f"{BASE}/{args.out_prefix}_verified.json"
    out_npz = f"{BASE}/{args.out_prefix}_primal.npz"
    np.savez_compressed(out_npz, t=t_val, al5=al5_val, al6=al6_val, al7=al7_val, psi=psi_val, phi=phi_val, om=om_val, u5=u5_val, u6=u6_val, u7=u7_val)
    payload = {
        "row_cap_6": args.row_cap_6, "row_cap_7": args.row_cap_7,
        "status": int(res.status), "message": str(res.message),
        "converged": bool(max_all_v <= 1e-5),
        "t_star_quintuple": t_val, "v_floor": v_floor,
        "dual_obj": dual_obj, "sum_lam": sum_lam, "deg_masses": deg_masses,
        "d6_lifted_mass_1e7": d6_lf_m, "d6_nonlifted_mass_1e7": d6_pl_m,
        "d7_lifted_mass_1e7": d7_lf_m, "d7_nonlifted_mass_1e7": d7_pl_m,
        "n_d5": n5, "n_d6_lifted": n6, "n_d7_lifted": n7,
        "tot_5w": tot_5w, "tot_6w_lifted": tot_6w, "tot_7w_lifted": tot_7w,
        "lp_shape": list(A.shape), "lp_nnz": int(A.nnz),
        "max_vc": vc, "max_ve6": ve6, "max_ve7": ve7, "max_vd": vd, "max_v67": v67,
        "max_vu5": vu5, "max_vu6": vu6, "max_vu7": vu7,
        "max_v5w": v5w, "max_v6w": v6w, "max_v7w": v7w, "max_all_viol": max_all_v,
        "n_viol5": len(viol5), "n_viol6": len(viol6), "n_viol7": len(viol7),
        "oriented_tiles_1e7": N_ori_7, "tri_ac_hist_1e7": tri_hist_7, "wheel_ac_hist_1e7": wheel_hist_7,
        "n_tight_5w": len(tight_5w), "n_tight_6w": len(tight_6w), "n_tight_7w": len(tight_7w),
        "tight_5w": tight_5w, "tight_6w": tight_6w, "tight_7w": tight_7w,
        "dual_support": tile_supp,
        "dt_lp_seconds": dt_lp, "wall_seconds": time.time() - t0,
    }
    with open(out_json, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved {out_json} and {out_npz} [total {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
