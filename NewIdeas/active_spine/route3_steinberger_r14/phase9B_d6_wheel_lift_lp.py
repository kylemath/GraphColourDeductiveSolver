#!/usr/bin/env python3
"""
Phase 9B: Quadruple-Coupling Discharging LP:
  Converged crown15 (0-kill certified at r<=14)
+ Phase-9 Pruned diamond12 (2,409 dead / 39,555 alive, +45 newly killed!)
+ ALL 1,496 d=5 1-Ring 5-Wheels (w8 + dead_d12 filtered -> 12,082,477 5-wheels via Grouped BF5!)
+ Selective Upper-Envelope d=6 1-Ring 6-Wheels (w8 + dead_d12 filtered -> 788/840 active d=6 tiles = 97.9% of d=6 mass via 3-Middle-Layer Grouped BF6!)

Zero-Double-Counting + Upper-Envelope Primal Discharging Theorem (unit-tested on all 4 real triangulations!):
  Variables:
    t, alpha5(C) [d=5 crown15], alpha6(C) [split d=6 crown15],
    psi6_env(p) [upper envelope for split d=6 P12_bar also appearing outside S6],
    psi(p) [plain d=6 and all d=7 P12_bar],
    phi(S10_bar), omega(W8_bar) [diamond12],
    u5_cap[u] [all 1,496 d=5 tiles], u6_cap[u] [selected d=6 tiles S6],
    BF5 potentials, BF6 potentials.
  Inequalities:
    (1) crown15: sum(alpha5 / alpha6 / psi) >= 0  (NOTE: split d=6 corners use alpha6!)
    (2) upper envelope: alpha6(C) <= psi6_env(p(C))  for all split d=6 p appearing outside S6
    (3) diamond12: phi(u) + phi(v) + omega(p) + omega(x) >= 0
    (4) non-lifted d=6 & d=7 tiles: (6 - d) + sum(psi / psi6_env) + sum(phi) + sum(omega) <= t
    (5) d=5 coupling: u5_cap[u] + sum(phi) + sum(omega) <= t
    (6) d=6 lifted coupling (u in S6): u6_cap[u] + sum(phi) + sum(omega) <= t
    (7) ALL 1,496 d=5 5-wheels (BF5): 1 + sum_{i=0}^4 alpha5(C_i) <= u5_cap[u]
    (8) ALL selected d=6 6-wheels (BF6): 0 + sum_{i=0}^5 alpha6(C_i) <= u6_cap[u]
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


def build_bf6_block(acols, adj):
    """
    Build exact lossless 3-middle-layer Grouped Bellman-Ford LP block for one d=6 tile!
    Enforces: sum_{i=0}^5 alpha6(C_i) <= u6_cap[u] for EVERY valid 6-wheel cycle.
    Returns (n_local_vars, rows_list) where each row is (terms_list, rhs, is_terminal),
    and each term is (kind, idx, coeff):
      kind == 0 -> u6_cap[u]
      kind == 1 -> alpha6[idx]
      kind == 2 -> local BF var[idx]
    """
    Ks = [len(x) for x in acols]
    best_cost = 10**18
    best_out = None

    for s0 in range(6):
        ord_s = [(s0 + 1 + k) % 6 for k in range(6)]
        inv5 = [[] for _ in range(Ks[s0])]
        for pk, nks in enumerate(adj[ord_s[5]]):
            for nk in nks:
                inv5[nk].append(pk)
        groups = defaultdict(list)
        for st in range(Ks[s0]):
            key = (tuple(sorted(adj[ord_s[0]][st])), tuple(sorted(inv5[st])))
            groups[key].append(st)

        n_lv = 0
        rows = []
        for (outs, ins), sts in groups.items():
            fwd = [set() for _ in range(5)]
            for n0 in outs:
                fwd[0].add(n0)
            for k in range(1, 5):
                for pk in fwd[k - 1]:
                    for nk in adj[ord_s[k]][pk]:
                        fwd[k].add(nk)
            ins_set = set(ins)
            bwd = [set() for _ in range(5)]
            for pk in fwd[4]:
                if pk in ins_set:
                    bwd[4].add(pk)
            for k in range(3, -1, -1):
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
            e34_map = {}
            for pk in sorted(bwd[3]):
                e34_map[pk] = sorted({acols[ord_s[4]][nk] for nk in adj[ord_s[4]][pk] if nk in bwd[4]})

            r_bf = ((len(uniq_a_st) if len(uniq_a_st) > 1 else 0)
                    + sum(len(v) for v in e01_map.values())
                    + len(e12_list) + len(e23_list)
                    + sum(len(v) for v in e34_map.values()))
            v_bf = (1 if len(uniq_a_st) > 1 else 0) + len(bwd[1]) + len(bwd[2]) + len(bwd[3])

            dp = {n0: 1 for n0 in bwd[0]}
            for k in range(1, 5):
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
                        if n1 not in bwd[1]:
                            continue
                        a1 = acols[ord_s[1]][n1]
                        for n2 in adj[ord_s[2]][n1]:
                            if n2 not in bwd[2]:
                                continue
                            a2 = acols[ord_s[2]][n2]
                            for n3 in adj[ord_s[3]][n2]:
                                if n3 not in bwd[3]:
                                    continue
                                a3 = acols[ord_s[3]][n3]
                                for n4 in adj[ord_s[4]][n3]:
                                    if n4 not in bwd[4]:
                                        continue
                                    a4 = acols[ord_s[4]][n4]
                                    for ast in uniq_a_st:
                                        key = tuple(sorted((ast, a0, a1, a2, a3, a4)))
                                        if key in seen_cyc:
                                            continue
                                        seen_cyc.add(key)
                                        terms = [(0, 0, -1.0)]
                                        for a in (ast, a0, a1, a2, a3, a4):
                                            terms.append((1, a, 1.0))
                                        rows.append((terms, 0.0, True))
            else:
                if len(uniq_a_st) > 1:
                    g_v = n_lv
                    n_lv += 1
                    for a in uniq_a_st:
                        rows.append(([(1, a, 1.0), (2, g_v, -1.0)], 0.0, False))
                    g_term = (2, g_v, 1.0)
                else:
                    g_term = (1, uniq_a_st[0], 1.0)

                p1_id = {}
                for n1 in sorted(bwd[1]):
                    p1_id[n1] = n_lv
                    n_lv += 1
                p2_id = {}
                for n2 in sorted(bwd[2]):
                    p2_id[n2] = n_lv
                    n_lv += 1
                p3_id = {}
                for n3 in sorted(bwd[3]):
                    p3_id[n3] = n_lv
                    n_lv += 1

                for n1 in sorted(bwd[1]):
                    a1 = acols[ord_s[1]][n1]
                    v1 = p1_id[n1]
                    for a0 in e01_map[n1]:
                        rows.append(([g_term, (1, a0, 1.0), (1, a1, 1.0), (2, v1, -1.0)], 0.0, False))
                for n1, n2 in e12_list:
                    rows.append(([(2, p1_id[n1], 1.0), (1, acols[ord_s[2]][n2], 1.0), (2, p2_id[n2], -1.0)], 0.0, False))
                for n2, n3 in e23_list:
                    rows.append(([(2, p2_id[n2], 1.0), (1, acols[ord_s[3]][n3], 1.0), (2, p3_id[n3], -1.0)], 0.0, False))
                for n3 in sorted(bwd[3]):
                    v3 = p3_id[n3]
                    for a4 in e34_map[n3]:
                        rows.append(([(2, v3, 1.0), (1, a4, 1.0), (0, 0, -1.0)], 0.0, True))

        cost = len(rows) + 2 * n_lv
        if cost < best_cost:
            best_cost = cost
            best_out = (n_lv, rows)

    return best_out


def max_6w_dp_one(al6, acols, adj):
    """Exact pure-Python 6-layer cycle DP for one d=6 tile. Returns (best_val, best_state_cycle, best_alpha_cycle)."""
    best_val = -1e18
    best_st_cyc = None
    best_al_cyc = None
    wt = [[float(al6[a]) for a in acols[s]] for s in range(6)]
    for s5 in range(len(acols[5])):
        dp = {}
        for n0 in adj[0][s5]:
            val = wt[5][s5] + wt[0][n0]
            if val > dp.get(n0, -1e18):
                dp[n0] = val
        pars = [None] * 6
        for s in range(1, 6):
            ndp = {}
            par = {}
            for pk, pv in dp.items():
                for nk in adj[s][pk]:
                    if s < 5:
                        nv = pv + wt[s][nk]
                        if nv > ndp.get(nk, -1e18):
                            ndp[nk] = nv
                            par[nk] = pk
                    elif nk == s5:
                        if pv > ndp.get(s5, -1e18):
                            ndp[s5] = pv
                            par[s5] = pk
            dp = ndp
            pars[s] = par
        if s5 in dp and dp[s5] > best_val:
            best_val = dp[s5]
            st4 = pars[5][s5]
            st3 = pars[4][st4]
            st2 = pars[3][st3]
            st1 = pars[2][st2]
            st0 = pars[1][st1]
            best_st_cyc = (st0, st1, st2, st3, st4, s5)
            best_al_cyc = tuple(acols[i][best_st_cyc[i]] for i in range(6))
    return best_val, best_st_cyc, best_al_cyc


def max_6w_dp_all(al6, u6_cap_vec, d6_meta):
    """Exact pure-Python 6-layer cycle DP across ALL lifted d=6 tiles."""
    max_v6w = -1e18
    viols = []
    best_st_cycs = []
    for u, item in enumerate(d6_meta):
        acols = item[3]
        adj = item[4]
        best_val, st_cyc, al_cyc = max_6w_dp_one(al6, acols, adj)
        best_st_cycs.append((st_cyc, al_cyc, best_val))
        vu = best_val - float(u6_cap_vec[u])
        if vu > max_v6w:
            max_v6w = vu
        if vu > 1e-6:
            viols.append((vu, u, al_cyc))
    viols.sort(reverse=True)
    return float(max_v6w), viols, best_st_cycs


def run_unit_tests():
    """
    UNIT TEST 1: Exactness of build_bf6_block vs exact 6-layer cycle DP on real d=6 tiles (random alpha6 vectors).
    UNIT TEST 2: Real-graph zero-double-counting + upper-envelope + w8/diamond12 filter soundness on all 4 .tri graphs!
    """
    print("=== RUNNING PHASE 9B UNIT TESTS ===", flush=True)
    # --- UNIT TEST 2: Real triangulations ---
    tri_files = [
        "ZERO_DEAD_SYM_G3_2_I.tri",
        "ZERO_DEAD_SYM_G3_2_T.tri",
        "ZERO_DEAD_SYM_G5_0_T.tri",
        "ZERO_DEAD_torus_8x8.tri",
    ]
    rng = random.Random(20261203)
    for fname in tri_files:
        path = os.path.join(BASE, fname)
        lines = [ln.strip() for ln in open(path) if ln.strip() and not ln.strip().startswith("#")]
        V = int(lines[0].split()[0])
        first_toks = list(map(int, lines[1].split()))
        off = 2 if (len(first_toks) == first_toks[1] + 2 and first_toks[0] == 0) else 1
        rot = [list(map(int, lines[1 + u].split()))[off:] for u in range(V)]
        pos = [{nb: idx for idx, nb in enumerate(rot[u])} for u in range(V)]
        deg = [len(rot[u]) for u in range(V)]

        # Extract 2-ball (w, s) for every vertex u
        twoballs = []
        w8_real = set()
        trans_d5_real = defaultdict(set)
        trans_d6_real = defaultdict(set)
        for u in range(V):
            d = deg[u]
            ru = rot[u]
            w = tuple(deg[nb] for nb in ru)
            s_vids = []
            for i in range(d):
                a = ru[i]; b = ru[(i + 1) % d]
                ia = pos[a][b]
                c1 = rot[a][(ia + 1) % deg[a]]; c2 = rot[a][(ia - 1) % deg[a]]
                s_vids.append(c1 if c1 != u else c2)
            s = tuple(deg[sv] for sv in s_vids)
            twoballs.append((d, w, s, ru, s_vids))
            for i in range(d):
                w8 = wing8(d, w, s, i)
                w8_real.add(w8); w8_real.add(mir_wing8(w8))
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss in [(w, s), (wm, sm)]:
                for j in range(d):
                    e_to = edge10(d, ww, ss, j)
                    if e_to[1] in (5, 6):
                        c_in = corner12(d, ww, ss, j)
                        c_out = corner12(d, ww, ss, (j - 1) % d)
                        tr = ((c_in[8], c_in[9], c_in[11]), (c_out[6], c_out[7], c_out[10]))
                        if e_to[1] == 5:
                            trans_d5_real[e_to].add(tr)
                        else:
                            trans_d6_real[e_to].add(tr)

        # Extract exact crown15 for every oriented facial triangle (u, v, x) = (u, ru[i], ru[i+1])
        # and exact diamond12 for every undirected edge {u, v}!
        def true_corner15(u, i):
            d, w, s, ru, sv = twoballs[u]
            v = ru[i]; x = ru[(i + 1) % d]
            c12_u = corner12(d, w, s, i)
            iv_x = pos[v][x]
            # Around v: u = rot[v][(iv_x + 1)%dv] or (iv_x - 1)%dv; find exact sector of (v, x, u)
            dv, wv, sv_d, rv, _ = twoballs[v]
            if rv[(iv_x + 1) % dv] == u:
                c12_v = corner12(dv, wv, sv_d, iv_x)
            else:
                # mirror v!
                assert rv[(iv_x - 1) % dv] == u
                rv_m = [rv[0]] + rv[1:][::-1]
                wv_m = (wv[0],) + wv[1:][::-1]
                sv_m = sv_d[::-1]
                iv_xm = rv_m.index(x)
                assert rv_m[(iv_xm + 1) % dv] == u
                c12_v = corner12(dv, wv_m, sv_m, iv_xm)
            a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = c12_u
            # c12_v = (b, c_, a, q, r, p, t2_, t3_, t0_, t1_, zq, zp)
            assert (c12_v[0], c12_v[1], c12_v[2], c12_v[3], c12_v[4], c12_v[5]) == (b, c_, a, q, r, p)
            return (a, b, c_, p, q, r, t0_, t1_, c12_v[6], c12_v[7], t4_, t5_, zp, c12_v[10], zr)

        def true_edge_d12(u, i):
            d, w, s, ru, sv = twoballs[u]
            v = ru[i]; p_v = ru[(i - 1) % d]; x_v = ru[(i + 1) % d]
            s10_u = spoke10(d, w, s, i)
            dv, wv, sv_d, rv, _ = twoballs[v]
            iv_u = pos[v][u]
            if rv[(iv_u - 1) % dv] == x_v:
                s10_v = spoke10(dv, wv, sv_d, iv_u)
            else:
                assert rv[(iv_u + 1) % dv] == x_v
                rv_m = [rv[0]] + rv[1:][::-1]
                wv_m = (wv[0],) + wv[1:][::-1]
                sv_m = sv_d[::-1]
                iv_um = rv_m.index(u)
                s10_v = spoke10(dv, wv_m, sv_m, iv_um)
            # s10_u = (u, v, p, x, t1, q, t0, r, fpu, fxu)
            # s10_v = (v, u, x, p, r, t0, q, t1, fxv, fpv)
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = s10_u
            fxv, fpv = s10_v[8], s10_v[9]
            assert s10_v[:8] == (v_, u_, x_, p_, r, t0_, q, t1)
            return canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv))

        # Check (a): EVERY real d=5 and d=6 spoke transition matches w8_real AND exact true_edge_d12!
        checked_spokes = 0
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            if d not in (5, 6):
                continue
            tr_map = trans_d5_real if d == 5 else trans_d6_real
            for i in range(d):
                v = ru[i]
                c_prev = true_corner15(u, (i - 1) % d)
                c_curr = true_corner15(u, i)
                # si = (t2, t3, zq) of c_prev; so = (t2, t3, zq) of c_curr
                si = (c_prev[8], c_prev[9], c_prev[13])
                so = (c_curr[8], c_curr[9], c_curr[13])
                e_u = edge10(d, w, s, i)
                assert (si, so) in tr_map[rev_edge10(e_u)], f"Real transition missing in {fname} u={u} i={i}!"
                u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
                wp8 = (p_, v_, u_, t1, x_, t0_, si[0], fpu)
                wx8 = (x_, u_, v_, r, p_, q, fxu, so[1])
                assert wp8 in w8_real and wx8 in w8_real, f"Real wing8 missing in {fname} u={u} i={i}!"
                d12_from_trans = canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1]))
                d12_true = true_edge_d12(u, i)
                assert d12_from_trans == d12_true, f"d12 mismatch in {fname} u={u} i={i}: {d12_from_trans} vs {d12_true}"
                checked_spokes += 1

        # Check (b): Zero-Double-Counting + Selective Upper-Envelope Soundness!
        d6_types = sorted({(twoballs[u][1], twoballs[u][2]) for u in range(V) if deg[u] == 6})
        S6_types = set(d6_types[::2])  # pick half of d=6 types as S6!
        p6_split = set()
        for u in range(V):
            d, w, s, _, _ = twoballs[u]
            if d == 6 and (w, s) in S6_types:
                for i in range(6):
                    p6_split.add(canon_p12(corner12(6, w, s, i)))

        # Assign random primal weights
        a5_w = defaultdict(lambda: rng.uniform(-2.0, 2.0))
        a6_w = defaultdict(lambda: rng.uniform(-2.0, 2.0))
        psi_w = defaultdict(lambda: rng.uniform(-2.0, 2.0))
        phi_w = defaultdict(lambda: rng.uniform(-2.0, 2.0))
        om_w = defaultdict(lambda: rng.uniform(-2.0, 2.0))

        # First touch all crown15 corners to populate a6_w, then set exact tight upper envelope psi6_env!
        psi6_env = defaultdict(lambda: -1e18)
        face_triples = set()
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            for i in range(d):
                v = ru[i]; x = ru[(i + 1) % d]
                fkey = tuple(sorted((u, v, x)))
                if fkey not in face_triples:
                    face_triples.add(fkey)
                    C = true_corner15(u, i)
                    for cr in (C, rot_c15(C), rot_c15(rot_c15(C))):
                        if cr[0] == 6:
                            pk = canon_p12((cr[0],cr[1],cr[2],cr[3],cr[4],cr[5],cr[6],cr[7],cr[10],cr[11],cr[12],cr[14]))
                            if pk in p6_split:
                                val = a6_w[canon_root_c15(cr)]
                                if val > psi6_env[pk]:
                                    psi6_env[pk] = val

        # Sum faces (exact) + edges (exact)
        f_sum = 0.0
        seen_f = set()
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            for i in range(d):
                v = ru[i]; x = ru[(i + 1) % d]
                fkey = tuple(sorted((u, v, x)))
                if fkey in seen_f:
                    continue
                seen_f.add(fkey)
                C = true_corner15(u, i)
                for cr in (C, rot_c15(C), rot_c15(rot_c15(C))):
                    if cr[0] == 5:
                        f_sum += a5_w[canon_root_c15(cr)]
                    elif cr[0] == 6:
                        pk = canon_p12((cr[0],cr[1],cr[2],cr[3],cr[4],cr[5],cr[6],cr[7],cr[10],cr[11],cr[12],cr[14]))
                        f_sum += a6_w[canon_root_c15(cr)] if pk in p6_split else psi_w[pk]
                    else:
                        pk = canon_p12((cr[0],cr[1],cr[2],cr[3],cr[4],cr[5],cr[6],cr[7],cr[10],cr[11],cr[12],cr[14]))
                        f_sum += psi_w[pk]

        e_sum = 0.0
        seen_e = set()
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            for i in range(d):
                v = ru[i]
                ekey = (u, v) if u < v else (v, u)
                if ekey in seen_e:
                    continue
                seen_e.add(ekey)
                p_v = ru[(i - 1) % d]; x_v = ru[(i + 1) % d]
                s10_u = spoke10(d, w, s, i)
                dv, wv, sv_d, rv, _ = twoballs[v]
                iv_u = pos[v][u]
                if rv[(iv_u - 1) % dv] == x_v:
                    s10_v = spoke10(dv, wv, sv_d, iv_u)
                else:
                    rv_m = [rv[0]] + rv[1:][::-1]
                    wv_m = (wv[0],) + wv[1:][::-1]
                    sv_m = sv_d[::-1]
                    s10_v = spoke10(dv, wv_m, sv_m, rv_m.index(u))
                u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = s10_u
                fxv, fpv = s10_v[8], s10_v[9]
                wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
                wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
                e_sum += phi_w[canon_s10(s10_u)] + phi_w[canon_s10(s10_v)] + om_w[canon_w8(wp8)] + om_w[canon_w8(wx8)]

        # Sum vertices (exact vs upper-envelope bound!)
        v_exact = 0.0
        v_upper = 0.0
        for u in range(V):
            d, w, s, ru, _ = twoballs[u]
            for i in range(d):
                C = true_corner15(u, i)
                pk = canon_p12(corner12(d, w, s, i))
                if d == 5:
                    val = a5_w[canon_root_c15(C)]
                    v_exact += val; v_upper += val
                elif d == 6 and (w, s) in S6_types:
                    val = a6_w[canon_root_c15(C)]
                    v_exact += val; v_upper += val
                elif d == 6:
                    if pk in p6_split:
                        v_exact += a6_w[canon_root_c15(C)]
                        v_upper += psi6_env[pk]
                    else:
                        v_exact += psi_w[pk]; v_upper += psi_w[pk]
                else:
                    v_exact += psi_w[pk]; v_upper += psi_w[pk]
                v_exact += phi_w[canon_s10(spoke10(d, w, s, i))] + om_w[canon_w8(wing8(d, w, s, i))]
                v_upper += phi_w[canon_s10(spoke10(d, w, s, i))] + om_w[canon_w8(wing8(d, w, s, i))]

        err = abs(v_exact - (f_sum + e_sum))
        gap = v_upper - v_exact
        assert err < 1e-11, f"Double-counting mismatch on {fname}: err={err}"
        assert gap >= -1e-11, f"Upper-envelope violated on {fname}: gap={gap}"
        print(f"  [PASS REAL GRAPH] {fname:26s}: V={V:3d}, checked_spokes={checked_spokes:4d}, "
              f"|v_exact-(f+e)|={err:.2e}, env_gap={gap:+.3f} >= 0", flush=True)

    # --- UNIT TEST 1: Exactness of build_bf6_block vs exact 6-layer cycle DP ---
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_set = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) not in dead_c15_ids}
    dead_d12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_41k_diamond12_p9.txt") if ln.split()}
    dead_d12_set = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}
    trans_d6 = defaultdict(set); w8_set = set(); d6_sample = []
    for ln in open(f"{BASE}/post_phase9_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); deg = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss in [(w, s), (wm, sm)]:
            for j in range(deg):
                e_to = edge10(deg, ww, ss, j)
                if e_to[1] == 6:
                    c_in = corner12(deg, ww, ss, j)
                    c_out = corner12(deg, ww, ss, (j - 1) % deg)
                    trans_d6[e_to].add(((c_in[8], c_in[9], c_in[11]), (c_out[6], c_out[7], c_out[10])))
        for i in range(deg):
            w8 = wing8(deg, w, s, i)
            w8_set.add(w8); w8_set.add(mir_wing8(w8))
        if deg == 6:
            d6_sample.append((mid, w, s))

    # Pick 40 diverse d=6 tiles (including tiny, medium, and large!)
    test_tiles = [d6_sample[k] for k in range(0, min(len(d6_sample), 4000), 100)][:40]
    max_bf6_err = 0.0
    tested_blocks = 0
    for mid, w, s in test_tiles:
        cu = [corner12(6, w, s, i) for i in range(6)]
        layers = []
        for i in range(6):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(6, w, s, i)
            flt = set()
            for si, so in trans_d6.get(rev_edge10(edge10(6, w, s, i)), set()):
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_set: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_set: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12_set: continue
                flt.add((si, so))
            layers.append(flt)
        sec = [{} for _ in range(6)]
        for i in range(6):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i+1)%6]}:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set: sec[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec[i].keys()) for i in range(6)]
        if any(len(x) == 0 for x in st_l): continue
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(6)]
        ak_id = {}; acols = []
        for i in range(6):
            row = []
            for st in st_l[i]:
                ak = sec[i][st]
                if ak not in ak_id: ak_id[ak] = len(ak_id)
                row.append(ak_id[ak])
            acols.append(row)
        adj = [[[] for _ in range(len(st_l[(i-1)%6]))] for i in range(6)]
        for i in range(6):
            for si, so in layers[i]:
                pi = st_id[(i-1)%6].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        n_lv, rows_bf = build_bf6_block(acols, adj)
        if not rows_bf: continue
        # Test 3 random alpha6 vectors: min u6_cap s.t. BF6 rows hold!
        n_al = len(ak_id)
        for trial in range(3):
            al_vec = np.array([rng.uniform(-3.0, 3.0) for _ in range(n_al)], dtype=np.float64)
            dp_val, _, _ = max_6w_dp_one(al_vec, acols, adj)
            Ri, Rj, Rv, Rb = [], [], [], []
            for ri, (terms, rhs, _) in enumerate(rows_bf):
                acc = {}
                const = 0.0
                for kind, idx, coef in terms:
                    if kind == 0:
                        acc[0] = acc.get(0, 0.0) + coef
                    elif kind == 1:
                        const += coef * al_vec[idx]
                    else:
                        acc[1 + idx] = acc.get(1 + idx, 0.0) + coef
                for col, val in acc.items():
                    if abs(val) > 1e-15:
                        Ri.append(ri); Rj.append(col); Rv.append(val)
                Rb.append(rhs - const)
            A_loc = coo_matrix((Rv, (Ri, Rj)), shape=(len(rows_bf), 1 + n_lv)).tocsc()
            c_loc = np.zeros(1 + n_lv); c_loc[0] = 1.0
            res_loc = linprog(c_loc, A_ub=A_loc, b_ub=np.array(Rb), bounds=[(None, None)] * (1 + n_lv), method="highs")
            assert res_loc.success, f"Local BF6 LP failed on mid={mid}: {res_loc.message}"
            err = abs(float(res_loc.fun) - dp_val)
            if err > max_bf6_err:
                max_bf6_err = err
            assert err < 1e-10, f"BF6 mismatch on mid={mid} trial={trial}: lp={res_loc.fun} vs dp={dp_val}"
        tested_blocks += 1

    print(f"  [PASS BF6 EXACTNESS] {tested_blocks} real d=6 tiles x 3 random weight vectors: max_err={max_bf6_err:.2e} (< 1e-10!)", flush=True)
    print("=== ALL PHASE 9B UNIT TESTS PASSED 100%! ===\n", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--test-only", action="store_true", help="Run unit tests only and exit")
    ap.add_argument("--skip-tests", action="store_true", help="Skip unit tests")
    ap.add_argument("--row-cap", type=int, default=1500, help="Max BF6 rows per active d=6 tile (default 1500 -> 788/840 tiles = 97.9% mass)")
    ap.add_argument("--out-prefix", type=str, default="phase9B_d6_wheel_lift", help="Output filename prefix inside route3_steinberger_r14")
    args = ap.parse_args()

    if not args.skip_tests:
        run_unit_tests()
        if args.test_only:
            return

    t0 = time.time()
    alive_path = f"{BASE}/post_phase9_alive.txt"
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_set = set(); alive_c15_list = []
    for ln in open(f"{BASE}/all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if p and p[0] not in dead_c15_ids:
            cc = tuple(p[1:])
            alive_c15_set.add(cc); alive_c15_list.append(cc)

    dead_d12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_41k_diamond12_p9.txt") if ln.split()}
    dead_d12_set = set()
    for ln in open(f"{BASE}/all_41k_diamond12.txt"):
        p = list(map(int, ln.split()))
        if p and p[0] in dead_d12_ids:
            dead_d12_set.add(tuple(p[1:]))

    # Active d=6 tiles from Phase 8 Unified LP (w > 1e-7)
    d8 = json.load(open(f"{BASE}/phase8_unified_c15_d12_5wheel_verified.json"))
    act_d6_w = {t["mid"]: t["weight"] for t in d8["dual_support"] if t["d"] == 6 and t["weight"] > 1e-7}
    tot_act_d6_mass = sum(act_d6_w.values())

    # Pass 1: parse all surviving 2-balls from post_phase9_alive.txt
    d5_tiles = []; d6_tiles_all = []; d7_tiles_all = []
    trans_d5 = defaultdict(set); trans_d6 = defaultdict(set)
    c12_set = set(); s10_set = set(); s10_id = {}; w8_set = set(); w8_id = {}

    for ln in open(alive_path):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss in [(w, s), (wm, sm)]:
            for j in range(d):
                e_to_u = edge10(d, ww, ss, j)
                if e_to_u[1] in (5, 6):
                    c_in = corner12(d, ww, ss, j)
                    c_out = corner12(d, ww, ss, (j - 1) % d)
                    tr = ((c_in[8], c_in[9], c_in[11]), (c_out[6], c_out[7], c_out[10]))
                    if e_to_u[1] == 5:
                        trans_d5[e_to_u].add(tr)
                    else:
                        trans_d6[e_to_u].add(tr)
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
        if d == 5:
            d5_tiles.append((mid, w, s, p[2], p[3], ts_l, tw_l))
        elif d == 6:
            d6_tiles_all.append((mid, w, s, p[2], p[3], p12_l, ts_l, tw_l))
        else:
            d7_tiles_all.append((mid, w, s, p[2], p[3], p12_l, ts_l, tw_l))

    # Build temporary DAGs on ALL 840 active d=6 tiles to select S6 = {mid in act_d6 : BF6_rows <= row_cap}
    print(f"Building candidate BF6 blocks for {len(act_d6_w)} active d=6 tiles (row_cap={args.row_cap})...", flush=True)
    S6_mids = set()
    S6_mass = 0.0
    d6_cand_dags = {}
    n_d6_dead_wheel = 0
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d6_tiles_all:
        if mid not in act_d6_w:
            continue
        cu = [corner12(6, w, s, i) for i in range(6)]
        layers = []
        for i in range(6):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(6, w, s, i)
            flt = set()
            for si, so in trans_d6.get(rev_edge10(edge10(6, w, s, i)), set()):
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_set: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_set: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12_set: continue
                flt.add((si, so))
            layers.append(flt)
        sec_ak = [{} for _ in range(6)]
        for i in range(6):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i+1)%6]}:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set:
                    sec_ak[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec_ak[i].keys()) for i in range(6)]
        if any(len(x) == 0 for x in st_l):
            n_d6_dead_wheel += 1; continue
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(6)]
        tmp_ak_id = {}; tmp_acols = []
        for i in range(6):
            row = []
            for st in st_l[i]:
                ak = sec_ak[i][st]
                if ak not in tmp_ak_id: tmp_ak_id[ak] = len(tmp_ak_id)
                row.append(tmp_ak_id[ak])
            tmp_acols.append(row)
        adj = [[[] for _ in range(len(st_l[(i-1)%6]))] for i in range(6)]
        for i in range(6):
            for si, so in layers[i]:
                pi = st_id[(i-1)%6].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        # Count valid 6-wheels
        ncyc = 0
        for s5 in range(len(st_l[5])):
            dp = np.zeros(len(st_l[0]), dtype=np.int64)
            for n0 in adj[0][s5]: dp[n0] += 1
            for i in range(1, 6):
                ndp = np.zeros(len(st_l[i]), dtype=np.int64)
                for pk in range(len(dp)):
                    if dp[pk]:
                        for nk in adj[i][pk]: ndp[nk] += dp[pk]
                dp = ndp
            ncyc += int(dp[s5])
        if ncyc == 0:
            n_d6_dead_wheel += 1; continue
        nv_tmp, rows_tmp = build_bf6_block(tmp_acols, adj)
        if len(rows_tmp) <= args.row_cap:
            S6_mids.add(mid)
            S6_mass += act_d6_w[mid]
            d6_cand_dags[mid] = (st_l, sec_ak, adj, ncyc)

    # Identify P6_split (all d=6 P12_bar classes touching S6) and P6_env_needed (those ALSO touching d6 \ S6!)
    p6_split = set()
    p6_non_S6 = set()
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d6_tiles_all:
        if mid in S6_mids:
            p6_split.update(p12_l)
        else:
            p6_non_S6.update(p12_l)
    p6_env_needed = p6_split & p6_non_S6

    # Assign column IDs for alpha5, alpha6, psi (covers psi6_env, psi6_plain, psi7!)
    psi_id = {}
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d6_tiles_all:
        if mid not in S6_mids:
            for pk in p12_l:
                if pk not in psi_id: psi_id[pk] = len(psi_id)
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d7_tiles_all:
        for pk in p12_l:
            if pk not in psi_id: psi_id[pk] = len(psi_id)

    # Build surviving crown15 rows (exact split: d=5 -> alpha5; d=6 in p6_split -> alpha6; else -> psi!)
    alpha5_id = {}; alpha6_id = {}; alpha6_to_p12 = {}
    crown_rows = []
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        a5_cols = []; a6_cols = []; p_cols = []; ok = True
        for cr in (r0, r1, r2):
            a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
            c12_v = (a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr)
            if c12_v not in c12_set: ok = False; break
            if a == 5:
                ak = canon_root_c15(cr)
                aid = alpha5_id.get(ak)
                if aid is None: aid = len(alpha5_id); alpha5_id[ak] = aid
                a5_cols.append(aid)
            elif a == 6:
                pk = canon_p12(c12_v)
                if pk in p6_split:
                    ak6 = canon_root_c15(cr)
                    a6id = alpha6_id.get(ak6)
                    if a6id is None:
                        a6id = len(alpha6_id); alpha6_id[ak6] = a6id; alpha6_to_p12[a6id] = pk
                    a6_cols.append(a6id)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    p_cols.append(pid)
            else:
                pk = canon_p12(c12_v)
                pid = psi_id.get(pk)
                if pid is None: ok = False; break
                p_cols.append(pid)
        if ok:
            crown_rows.append((a5_cols, a6_cols, p_cols))

    # Build upper-envelope pairs: (a6id, psi_id[pk]) whenever pk in p6_env_needed!
    env_rows = []
    for a6id, pk in alpha6_to_p12.items():
        if pk in p6_env_needed:
            env_rows.append((a6id, psi_id[pk]))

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
            d12_can = canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv))
            if d12_can in dead_d12_set: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            wb1 = w8_id[canon_w8(wp8)]; wb2 = w8_id[canon_w8(wx8)]
            sk = (sb1, sb2) if sb1 <= sb2 else (sb2, sb1)
            wk = (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)
            diam_set.add((sk, wk))
    diam_list = sorted(diam_set)

    # Build exact w8 + dead_d12 filtered BF5 blocks for ALL 1,496 surviving d=5 tiles!
    d5_meta = []; bf5_blocks = []; tot_5w = 0; n_d5_dead = 0
    for mid, w, s, ws, ss, ts_l, tw_l in d5_tiles:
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
        sec_st_to_acol = [{} for _ in range(5)]
        for i in range(5):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i+1)%5]}:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set:
                    ak = canon_root_c15(C15)
                    if ak in alpha5_id: sec_st_to_acol[i][st] = alpha5_id[ak]
        st_l = [sorted(sec_st_to_acol[i].keys()) for i in range(5)]
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(5)]
        acols_sec = [[sec_st_to_acol[i][st] for st in st_l[i]] for i in range(5)]
        adj_l = [[] for _ in range(5)]
        ok = all(len(st_l[i]) > 0 for i in range(5))
        if ok:
            for i in range(5):
                adj_l[i] = [[] for _ in range(len(st_l[(i-1)%5]))]
                for si, so in layers[i]:
                    pi = st_id[(i-1)%5].get(si); ni = st_id[i].get(so)
                    if pi is not None and ni is not None: adj_l[i][pi].append(ni)
            ncyc = 0
            for s4 in range(len(st_l[4])):
                dp = np.zeros(len(st_l[0]), dtype=np.int64)
                for n0 in adj_l[0][s4]: dp[n0] += 1
                for i in range(1, 5):
                    ndp = np.zeros(len(st_l[i]), dtype=np.int64)
                    for pk in range(len(dp)):
                        if dp[pk]:
                            for nk in adj_l[i][pk]: ndp[nk] += dp[pk]
                    dp = ndp
                ncyc += int(dp[s4])
            if ncyc == 0: ok = False
            else: tot_5w += ncyc
        if ok:
            d5_meta.append((mid, ws, ss, acols_sec, adj_l, ts_l, tw_l, st_l))
            bf5_blocks.append(build_bf_block(acols_sec, adj_l))
        else:
            n_d5_dead += 1

    # Build final BF6 blocks (using global alpha6_id!) for S6 AND non-lifted d67 rows!
    d6_lifted_meta = []; bf6_blocks = []; tot_6w_lifted = 0
    nonlifted_d67_rows = []
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d6_tiles_all:
        if mid in d6_cand_dags:
            st_l, sec_ak, adj, ncyc = d6_cand_dags[mid]
            acols6 = [[alpha6_id[sec_ak[i][st]] for st in st_l[i]] for i in range(6)]
            d6_lifted_meta.append((mid, ws, ss, acols6, adj, ts_l, tw_l, st_l))
            bf6_blocks.append(build_bf6_block(acols6, adj))
            tot_6w_lifted += ncyc
        else:
            nonlifted_d67_rows.append((mid, 6, ws, ss, [psi_id[pk] for pk in p12_l], ts_l, tw_l))
    for mid, w, s, ws, ss, p12_l, ts_l, tw_l in d7_tiles_all:
        nonlifted_d67_rows.append((mid, 7, ws, ss, [psi_id[pk] for pk in p12_l], ts_l, tw_l))

    na5 = len(alpha5_id); na6 = len(alpha6_id); npsi = len(psi_id)
    ns = len(s10_id); nw = len(w8_id)
    nc = len(crown_rows); nenv = len(env_rows); nd = len(diam_list)
    n67 = len(nonlifted_d67_rows); n5 = len(d5_meta); n6 = len(d6_lifted_meta)
    bf5_v_tot = sum(b[0] for b in bf5_blocks); bf5_r_tot = sum(len(b[1]) for b in bf5_blocks)
    bf6_v_tot = sum(b[0] for b in bf6_blocks); bf6_r_tot = sum(len(b[1]) for b in bf6_blocks)

    print(
        f"Phase 9B Quadruple-Coupling Instance [{time.time()-t0:.1f}s]:\n"
        f"  Base vars: a5={na5:,}, a6={na6:,}, psi={npsi:,}, phi={ns:,}, om={nw:,}, u5={n5:,}, u6={n6:,}\n"
        f"  Fixed rows: crowns={nc:,}, env={nenv:,}, diams={nd:,}, nonlifted_d67={n67:,}, d5_coupl={n5:,}, d6_coupl={n6:,}\n"
        f"  BF5 (ALL {n5} d=5 tiles, {tot_5w:,} 5-wheels, dead={n_d5_dead}): vars={bf5_v_tot:,}, rows={bf5_r_tot:,}\n"
        f"  BF6 ({n6}/{len(act_d6_w)} active d=6 tiles = {100.0*S6_mass/tot_act_d6_mass:.2f}% d=6 mass, {tot_6w_lifted:,} 6-wheels, dead={n_d6_dead_wheel}): vars={bf6_v_tot:,}, rows={bf6_r_tot:,}",
        flush=True
    )

    # Column layout:
    # 0 = t
    # 1 .. 1+na5 = alpha5
    # off_a6 .. off_p = alpha6
    # off_p .. off_s = psi (includes psi6_env + psi6_plain + psi7)
    # off_s .. off_w = phi
    # off_w .. off_u5 = omega
    # off_u5 .. off_u6 = u5_cap
    # off_u6 .. base_nvars = u6_cap
    # base_nvars .. = BF5 vars, then BF6 vars
    off_a6 = 1 + na5
    off_p  = off_a6 + na6
    off_s  = off_p + npsi
    off_w  = off_s + ns
    off_u5 = off_w + nw
    off_u6 = off_u5 + n5
    base_nvars = off_u6 + n6
    nvars = base_nvars + bf5_v_tot + bf6_v_tot

    # Assemble all sparse blocks!
    Ci, Cj, Cv = [], [], []
    for ci, (a5l, a6l, pl) in enumerate(crown_rows):
        acc = {}
        for a in a5l: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
        for a in a6l: acc[off_a6 + a] = acc.get(off_a6 + a, 0.0) - 1.0
        for p in pl: acc[off_p + p] = acc.get(off_p + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)

    Ei, Ej, Ev = [], [], []
    for ei, (a6id, pid) in enumerate(env_rows):
        Ei.append(ei); Ej.append(off_a6 + a6id); Ev.append(1.0)
        Ei.append(ei); Ej.append(off_p + pid);   Ev.append(-1.0)

    Di, Dj, Dv = [], [], []
    for di, ((sb1, sb2), (wb1, wb2)) in enumerate(diam_list):
        acc = {}
        for col in (off_s + sb1, off_s + sb2, off_w + wb1, off_w + wb2):
            acc[col] = acc.get(col, 0.0) - 1.0
        for col, val in acc.items(): Di.append(di); Dj.append(col); Dv.append(val)

    Ti, Tj, Tv = [], [], []
    b_d67 = np.empty(n67, dtype=np.float64)
    for ri, (mid, d, ws, ss, pl, sl, wl) in enumerate(nonlifted_d67_rows):
        Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for p in pl: acc[off_p + p] = acc.get(off_p + p, 0.0) + 1.0
        for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        b_d67[ri] = -(6.0 - d)

    U5i, U5j, U5v = [], [], []
    for u, item in enumerate(d5_meta):
        sl, wl = item[5], item[6]
        acc = {0: -1.0, off_u5 + u: 1.0}
        for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        for col, val in acc.items(): U5i.append(u); U5j.append(col); U5v.append(val)

    U6i, U6j, U6v = [], [], []
    for u, item in enumerate(d6_lifted_meta):
        sl, wl = item[5], item[6]
        acc = {0: -1.0, off_u6 + u: 1.0}
        for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        for col, val in acc.items(): U6i.append(u); U6j.append(col); U6v.append(val)

    cur_col = base_nvars
    B5i, B5j, B5v, B5b = [], [], [], []
    br5 = 0
    for u, (n_lv, rows_bf) in enumerate(bf5_blocks):
        for terms, rhs, _ in rows_bf:
            acc = {}
            for kind, idx, coef in terms:
                col = (off_u5 + u) if kind == 0 else ((1 + idx) if kind == 1 else (cur_col + idx))
                acc[col] = acc.get(col, 0.0) + coef
            for col, val in acc.items():
                if abs(val) > 1e-15: B5i.append(br5); B5j.append(col); B5v.append(val)
            B5b.append(rhs)
            br5 += 1
        cur_col += n_lv

    B6i, B6j, B6v, B6b = [], [], [], []
    br6 = 0
    for u, (n_lv, rows_bf) in enumerate(bf6_blocks):
        for terms, rhs, _ in rows_bf:
            acc = {}
            for kind, idx, coef in terms:
                col = (off_u6 + u) if kind == 0 else ((off_a6 + idx) if kind == 1 else (cur_col + idx))
                acc[col] = acc.get(col, 0.0) + coef
            for col, val in acc.items():
                if abs(val) > 1e-15: B6i.append(br6); B6j.append(col); B6v.append(val)
            B6b.append(rhs)
            br6 += 1
        cur_col += n_lv
    assert cur_col == nvars

    A_c  = coo_matrix((Cv,  (Ci,  Cj)),  shape=(nc,  nvars)).tocsr()
    A_e  = coo_matrix((Ev,  (Ei,  Ej)),  shape=(nenv, nvars)).tocsr()
    A_d  = coo_matrix((Dv,  (Di,  Dj)),  shape=(nd,  nvars)).tocsr()
    A_t  = coo_matrix((Tv,  (Ti,  Tj)),  shape=(n67, nvars)).tocsr()
    A_u5 = coo_matrix((U5v, (U5i, U5j)), shape=(n5,  nvars)).tocsr()
    A_u6 = coo_matrix((U6v, (U6i, U6j)), shape=(n6,  nvars)).tocsr()
    A_b5 = coo_matrix((B5v, (B5i, B5j)), shape=(br5, nvars)).tocsr()
    A_b6 = coo_matrix((B6v, (B6i, B6j)), shape=(br6, nvars)).tocsr()
    A = vstack([A_c, A_e, A_d, A_t, A_u5, A_u6, A_b5, A_b6], format="csc")
    b = np.concatenate([
        np.zeros(nc), np.zeros(nenv), np.zeros(nd), b_d67,
        np.zeros(n5), np.zeros(n6),
        np.array(B5b, dtype=np.float64), np.array(B6b, dtype=np.float64),
    ])
    c_obj = np.zeros(nvars); c_obj[0] = 1.0

    print(f"\n[ONE-SHOT PHASE 9B QUADRUPLE LP] shape={A.shape}, nnz={A.nnz:,} — solving highs-ipm (run_crossover=False, ipm_tol=1e-7, dual_tol=1e-5)...", flush=True)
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

    # Independent pure-Python verification of ALL constraints (including ALL 12.08M 5-wheels AND ALL lifted 6-wheels!)
    x = res.x
    t_val   = float(x[0])
    al5_val = x[1:off_a6]
    al6_val = x[off_a6:off_p]
    psi_val = x[off_p:off_s]
    phi_val = x[off_s:off_w]
    om_val  = x[off_w:off_u5]
    u5_val  = x[off_u5:off_u6]
    u6_val  = x[off_u6:base_nvars]

    vc  = float((A_c  @ x).max())
    ve  = float((A_e  @ x).max()) if nenv > 0 else 0.0
    vd  = float((A_d  @ x).max())
    v67 = float((A_t  @ x - b_d67).max())
    vu5 = float((A_u5 @ x).max())
    vu6 = float((A_u6 @ x).max())

    d5_meta_7 = [item[:7] for item in d5_meta]
    v5w, viol5, best5_cycs = max_5w_dp_all(al5_val, u5_val, d5_meta_7)
    v6w, viol6, best6_cycs = max_6w_dp_all(al6_val, u6_val, d6_lifted_meta)

    max_all_v = max(vc, ve, vd, v67, vu5, vu6, v5w, v6w)
    v_floor = (12.0 / t_val) if t_val > 1e-9 else float("inf")
    print(
        f"\n*** PHASE 9B QUADRUPLE-COUPLING VERIFIED RESULT ({dt_lp:.1f}s) ***\n"
        f"  t*_d6_lift = {t_val:.10f}  (V >= {v_floor:.2f})\n"
        f"  vc={vc:.2e} ve={ve:.2e} vd={vd:.2e} v67={v67:.2e} vu5={vu5:.2e} vu6={vu6:.2e} v5w={v5w:.2e} v6w={v6w:.2e}\n"
        f"  viol5={len(viol5)}, viol6={len(viol6)}, max_all_viol={max_all_v:.2e}",
        flush=True
    )

    # Extract dual support!
    dual = -np.asarray(res.ineqlin.marginals)
    o = 0
    y_c = dual[o:o+nc]; o += nc
    y_e = dual[o:o+nenv]; o += nenv
    y_d = dual[o:o+nd]; o += nd
    y_t = dual[o:o+n67]; o += n67
    y_u5 = dual[o:o+n5]; o += n5
    y_u6 = dual[o:o+n6]; o += n6

    deg_counts = {5: 0, 6: 0, 7: 0}; deg_masses = {5: 0.0, 6: 0.0, 7: 0.0}
    tile_supp = []
    for ri in np.where(y_t > 1e-10)[0]:
        wgt = float(y_t[int(ri)])
        mid, d, ws, ss, _, _, _ = nonlifted_d67_rows[int(ri)]
        deg_counts[d] += 1; deg_masses[d] += wgt
        tile_supp.append({"mid": mid, "d": d, "w": ws, "s": ss, "weight": wgt, "lifted": False})
    for u in np.where(y_u5 > 1e-10)[0]:
        wgt = float(y_u5[int(u)])
        mid, ws, ss = d5_meta[int(u)][0], d5_meta[int(u)][1], d5_meta[int(u)][2]
        deg_counts[5] += 1; deg_masses[5] += wgt
        tile_supp.append({"mid": mid, "d": 5, "w": ws, "s": ss, "weight": wgt, "lifted": True})
    for u in np.where(y_u6 > 1e-10)[0]:
        wgt = float(y_u6[int(u)])
        mid, ws, ss = d6_lifted_meta[int(u)][0], d6_lifted_meta[int(u)][1], d6_lifted_meta[int(u)][2]
        deg_counts[6] += 1; deg_masses[6] += wgt
        tile_supp.append({"mid": mid, "d": 6, "w": ws, "s": ss, "weight": wgt, "lifted": True})
    tile_supp.sort(key=lambda z: -z["weight"])

    sum_lam = sum(deg_masses.values())
    dual_obj = deg_masses[5] - deg_masses[7]
    # Check AC at genuine positive-mass cutoff w > 1e-7 (avoiding IPX non-crossover dust!)
    tile_supp_1e7 = [z for z in tile_supp if z["weight"] > 1e-7]
    mass_1e7 = sum(z["weight"] for z in tile_supp_1e7)
    d6_lifted_mass = sum(z["weight"] for z in tile_supp_1e7 if z["d"] == 6 and z["lifted"])
    d6_nonlifted_mass = sum(z["weight"] for z in tile_supp_1e7 if z["d"] == 6 and not z["lifted"])
    N_ori_7, tri_hist_7, wheel_hist_7 = audit_ac_on_support(tile_supp_1e7)
    print(f"\nDual Summary: sum_lam={sum_lam:.10f}, dual_obj={dual_obj:.10f}, deg_masses={deg_masses}", flush=True)
    print(f"Support (w>1e-7, mass={mass_1e7:.6f}): tiles={len(tile_supp_1e7)} | d6_lifted_mass={d6_lifted_mass:.6f} vs d6_nonlifted_mass={d6_nonlifted_mass:.6f}", flush=True)
    print(f"AC Audit (w>1e-7): oriented={N_ori_7}, Tri-AC={tri_hist_7}, Wheel-AC={wheel_hist_7}", flush=True)

    # Extract exact tight 5-wheels (on active d=5 tiles w>1e-7) and exact tight 6-wheels (on active lifted d=6 tiles w>1e-7) for Step 2 lossless r<=14 audit!
    tight_5w = []
    for u, item in enumerate(d5_meta):
        if y_u5[u] > 1e-7:
            mid, ws, ss, acols, adj, _, _, st_l = item
            # Reconstruct exact tight state cycle via DP!
            wt = [[float(al5_val[a]) for a in acols[s]] for s in range(5)]
            bv = -1e18; bst = None
            for s4 in range(len(acols[4])):
                dp = {n0: wt[4][s4] + wt[0][n0] for n0 in adj[0][s4]}
                pars = [None] * 5
                for s in range(1, 5):
                    ndp = {}; par = {}
                    for pk, pv in dp.items():
                        for nk in adj[s][pk]:
                            if s < 4:
                                nv = pv + wt[s][nk]
                                if nv > ndp.get(nk, -1e18): ndp[nk] = nv; par[nk] = pk
                            elif nk == s4:
                                if pv > ndp.get(s4, -1e18): ndp[s4] = pv; par[s4] = pk
                    dp = ndp; pars[s] = par
                if s4 in dp and dp[s4] > bv:
                    bv = dp[s4]
                    s3 = pars[4][s4]; s2 = pars[3][s3]; s1 = pars[2][s2]; s0 = pars[1][s1]
                    bst = [list(st_l[i][idx]) for i, idx in enumerate((s0, s1, s2, s3, s4))]
            tight_5w.append({"mid": mid, "w": ws, "s": ss, "weight": float(y_u5[u]), "slack": float(u5_val[u] - (1.0 + bv)), "states": bst})

    tight_6w = []
    for u, item in enumerate(d6_lifted_meta):
        if y_u6[u] > 1e-7:
            mid, ws, ss, acols6, adj, _, _, st_l = item
            st_cyc, _, bv = best6_cycs[u]
            bst = [list(st_l[i][idx]) for i, idx in enumerate(st_cyc)]
            tight_6w.append({"mid": mid, "w": ws, "s": ss, "weight": float(y_u6[u]), "slack": float(u6_val[u] - bv), "states": bst})

    out_json = f"{BASE}/{args.out_prefix}_verified.json"
    out_npz = f"{BASE}/{args.out_prefix}_primal.npz"
    np.savez_compressed(out_npz, t=t_val, al5=al5_val, al6=al6_val, psi=psi_val, phi=phi_val, om=om_val, u5=u5_val, u6=u6_val)
    payload = {
        "row_cap": args.row_cap,
        "status": int(res.status),
        "message": str(res.message),
        "converged": bool(max_all_v <= 1e-5),
        "t_star_d6_lift": t_val,
        "v_floor": v_floor,
        "dual_obj": dual_obj,
        "sum_lam": sum_lam,
        "deg_masses": deg_masses,
        "d6_lifted_mass_1e7": d6_lifted_mass,
        "d6_nonlifted_mass_1e7": d6_nonlifted_mass,
        "S6_tile_count": n6,
        "S6_active_d6_total": len(act_d6_w),
        "S6_phase8_d6_mass_pct": 100.0 * S6_mass / tot_act_d6_mass,
        "tot_5w": tot_5w,
        "tot_6w_lifted": tot_6w_lifted,
        "lp_shape": list(A.shape),
        "lp_nnz": int(A.nnz),
        "max_vc": vc, "max_ve": ve, "max_vd": vd, "max_v67": v67,
        "max_vu5": vu5, "max_vu6": vu6, "max_v5w": v5w, "max_v6w": v6w,
        "max_all_viol": max_all_v,
        "n_viol5": len(viol5), "n_viol6": len(viol6),
        "oriented_tiles_1e7": N_ori_7,
        "tri_ac_hist_1e7": tri_hist_7,
        "wheel_ac_hist_1e7": wheel_hist_7,
        "n_tight_5w": len(tight_5w),
        "n_tight_6w": len(tight_6w),
        "tight_5w": tight_5w,
        "tight_6w": tight_6w,
        "dual_support": tile_supp,
        "dt_lp_seconds": dt_lp,
        "wall_seconds": time.time() - t0,
    }
    with open(out_json, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved {out_json} and {out_npz} [total {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
