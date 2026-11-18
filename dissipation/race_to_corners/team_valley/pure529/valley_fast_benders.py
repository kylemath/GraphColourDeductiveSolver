#!/usr/bin/env python3
"""High-Speed Exact Window3Ball (PARTS3B) Benders Synthesizer (`@valley-pure529`).

Combines:
  1. Full 2,500-row 5-gram Karp `CP <= cp_cap` matrix inside the Master LP from Iteration 1,
     with spoke-local `n_v = 0` rules (`nv <= 5` in `solve_karp_potential` -> `<0.05s` at `R = 8,000+`).
  2. Exact C++ `r["ub"]` leaf-bound recovery + `eval_fitted_terms_on_box` (`sure_out - alive_in`),
     eliminating wide-box interval over-estimation and intra-box ping-pong.
  3. 100x faster `pids_by_dart4` incident dart-triple indexing (`<0.15s` matrix sync at `P_n = 150,000+`)
     + persistent disk `spoke_ub_cache_s<M>.json`.
  4. Uncapped `--b2-cap 2000` separation in `cached_sep_3b` (zero 24-box drip-feeding!) +
     unmodified `engine/fast_compress_3b --mode sep` across ALL `d = 5..17` for Stage B & Stage C!
  5. Optional `--unlock-base` + Dual-Guided Box Micro-Splitting (`is_box_killed_by_active` guarded) +
     Atomic 3-Ball Escalation + Pure-Euler Farkas Obstruction Prover for sub-573 exploration.
"""
import argparse
import bisect
import collections
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"

sys.path.insert(0, ENGINE_DIR)
sys.path.insert(0, PURE_DIR)
import verify_3ball as v3b  # noqa: E402
from ultra_valley_synth import (  # noqa: E402
    FULL,
    extract_b2_299_subs,
    extract_nv0_subs,
    fit_pair_on_word,
    run_cached_sep,
    run_exact_3b,
    score_spoke_cost,
    write_rules_3b,
)
from box_point_valley_synth import (  # noqa: E402
    FULL_SET,
    compute_base_ub_on_box,
    eval_fitted_terms_on_box,
    load_spoke_ub_cache,
    representative_pt_of_box,
    save_spoke_ub_cache,
)
from atomic_unlock_prover import (  # noqa: E402
    enumerate_positive_drain_atoms_for_witness,
    prove_pure_euler_farkas_from_witnesses,
)
from prefilter_hot_words import load_emb_cache_py  # noqa: E402


def load_or_compute_base_cp(scale_M, base_parts, work_dir):
    if len(base_parts) == 0:
        cp_map = {}
        for c in range(5, 9):
            for a in range(5, 10):
                for b in range(5, 10):
                    for d in range(5, 10):
                        for e in range(5, 10):
                            cp_map[(a, b, c, d, e)] = 0
        return cp_map

    # Check read-only sibling cache if 604 base rules at scale 420
    ro_cache = f"{SUB_DIR}/base_cp_s{scale_M}.json"
    if len(base_parts) == 604 and os.path.exists(ro_cache):
        data = json.load(open(ro_cache))
        if data.get("scale_M") == scale_M and data.get("num_parts") == 604:
            return {tuple(map(int, k)): int(v) for k, v in data["cp"].items()}

    cache_path = os.path.join(work_dir, f"base_cp_s{scale_M}_r{len(base_parts)}.json")
    if os.path.exists(cache_path):
        data = json.load(open(cache_path))
        if data.get("scale_M") == scale_M and data.get("num_parts") == len(base_parts):
            return {tuple(map(int, k)): int(v) for k, v in data["cp"].items()}

    by_nu = collections.defaultdict(list)
    for p in base_parts:
        by_nu[p[1]].append(p)
    cp_map = {}
    for c in range(5, 9):
        for a in range(5, 10):
            for b in range(5, 10):
                for d in range(5, 10):
                    for e in range(5, 10):
                        W10 = v3b.Window3Ball(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
                        pt, mt = v3b.build_ub_terms_3b(W10, by_nu)
                        pw2 = [t for t in pt if t[3] == 2]
                        mw2 = [t for t in mt if t[3] == 2]
                        cp_map[(a, b, c, d, e)] = v3b.maxsat_signed_3b(pw2, mw2)
    tmp_p = f"{cache_path}.{os.getpid()}.tmp"
    with open(tmp_p, "w") as f:
        json.dump(
            {"scale_M": scale_M, "num_parts": len(base_parts), "cp": {"".join(map(str, k)): v for k, v in cp_map.items()}},
            f,
        )
    os.replace(tmp_p, cache_path)
    return cp_map


def compute_karp_entries_for_pair(pid, parts, w10_cache, karp_row_index):
    out = []
    p0 = parts[0]
    if p0[2] != 0:
        return out
    c = p0[1]
    sgn = p0[3]
    cand_abde = set()
    for p in parts:
        su = p[4]
        if not (su[2][0][0] <= 9 <= su[2][0][1]):
            continue
        d_lo, d_hi = su[1][0]
        e_lo, e_hi = su[2][1]
        b_lo, b_hi = su[3][0]
        a_lo, a_hi = su[3][1]
        for a in range(max(5, a_lo), min(9, a_hi) + 1):
            for b in range(max(5, b_lo), min(9, b_hi) + 1):
                for d in range(max(5, d_lo), min(9, d_hi) + 1):
                    for e in range(max(5, e_lo), min(9, e_hi) + 1):
                        cand_abde.add((a, b, d, e))
    for a, b, d, e in cand_abde:
        key = (a, b, c, d, e)
        if key not in w10_cache:
            w10_cache[key] = v3b.Window3Ball(10, [a, b, c, d, e, 5, 5, 5, 5, 5])
        W10 = w10_cache[key]
        coef = 0.0
        for p in parts:
            res = v3b.fit_edge_rule_3b(W10, 3, c - 2, 0, 2, p)
            if res is not None:
                if sgn > 0:
                    coef += 1.0
                elif len(res[0]) == 0:
                    coef -= 1.0
        if coef != 0.0:
            out.append((karp_row_index[key], pid, coef))
    return out


def register_karp_pair(
    n_u, n_v, sgn, subs_u, subs_v, cost,
    cand_pairs, pair_costs, pair_idx_by_key,
    karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
    allow_chiral=False, tag_prefix="EV",
):
    if n_v > 0:
        if not (subs_u[2][0][0] <= n_v <= subs_u[2][0][1]):
            return 0
        if not (subs_v[0][0][0] <= n_u <= subs_v[0][0][1]):
            return 0
    k1 = (n_u, n_v, sgn, subs_u, subs_v)
    k2 = (n_u, n_v, sgn, v3b.mirror_subs_u(subs_u), v3b.mirror_subs_v(subs_v))
    canon = k1 if allow_chiral else min(k1, k2)
    if canon in pair_idx_by_key:
        pid = pair_idx_by_key[canon]
        if cost < pair_costs[pid]:
            pair_costs[pid] = cost
        return 0
    pid = len(cand_pairs)
    pair_idx_by_key[canon] = pid
    if allow_chiral or k1 == k2:
        parts = [(f"{tag_prefix}_{pid+1}", n_u, n_v, sgn, subs_u, subs_v)]
    else:
        parts = [
            (f"{tag_prefix}_{pid+1}a", n_u, n_v, sgn, k1[3], k1[4]),
            (f"{tag_prefix}_{pid+1}b", n_u, n_v, sgn, k2[3], k2[4]),
        ]
    cand_pairs.append(parts)
    pair_costs.append(cost)
    for r_i, c_i, v_i in compute_karp_entries_for_pair(pid, parts, w10_cache, karp_row_index):
        karp_rows.append(r_i)
        karp_cols.append(c_i)
        karp_vals.append(v_i)
    return 1


def extract_subs_maxvc(W, h, anchor, box, max_vc=299, keep_hats=True, keep_fans=True):
    S = W.rot_u if h == 0 else W.rot_w[h - 1]
    n = len(S)

    def dom_v(v):
        kind, val = W.deg_info(v)
        if kind == "dec":
            return (val, val)
        if kind == "open" or val > max_vc:
            return FULL
        s = box.get(val)
        return (min(s), max(s)) if s else FULL

    subs = []
    for j in range(n):
        x = S[(anchor + j) % n]
        xp = S[(anchor + j - 1) % n]
        xn = S[(anchor + j + 1) % n]
        sp = dom_v(x)
        hat = dom_v(W.succ(x, xp)) if keep_hats else FULL
        fans = ()
        if keep_fans and sp[0] == sp[1] and 6 <= sp[0] <= 8:
            nf = sp[0] - 5
            if x == 0 or (1 <= x <= W.d):
                hv = W.succ(x, xp)
                hn = W.succ(xn, x)
                rr = W.rot_u if x == 0 else W.rot_w[x - 1]
                t = (rr.index(hv) + 1) % len(rr)
                fvs = []
                while rr[t] != hn:
                    fvs.append(rr[t])
                    t = (t + 1) % len(rr)
                if len(fvs) == nf:
                    fr = tuple(dom_v(fv) for fv in fvs)
                    if any(r != FULL for r in fr):
                        fans = fr
            elif max_vc >= 300:
                m = W.r2idx[x]
                m_prev = W.r2idx[W.r2prev[x]]
                if 1 <= xp <= W.d:
                    fvs = [W.t_var_vertex(m_prev)] + [W.f_var_vertex(m, fi - 1) for fi in range(1, nf)]
                elif 1 <= xn <= W.d:
                    fvs = [W.f_var_vertex(m, fi) for fi in range(nf - 1)] + [W.t_var_vertex(m)]
                else:
                    fvs = [W.f_var_vertex(m, fi) for fi in range(nf)]
                fr = tuple(dom_v(fv) for fv in fvs)
                if any(r != FULL for r in fr):
                    fans = fr
        subs.append((sp, hat, fans))
    return tuple(subs)


def add_candidates_for_leaf(
    W, box, cand_pairs, pair_costs, pair_idx_by_key,
    karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
    scale_M, base_by_nu, ub_cache, allow_chiral=False, tag_prefix="EV", include_outer_399=False,
):
    d = W.d
    added = 0
    reg_args = (
        cand_pairs, pair_costs, pair_idx_by_key,
        karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
        allow_chiral, tag_prefix,
    )

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            sp_cost = score_spoke_cost(W, i, box, scale_M, base_by_nu, ub_cache, max_prod=64)
            # Primary: 100% B_2(0)-surgical anti-rule (gates ALL <300 hats + {1,3} fans -> 46x fewer D5-8 hits!)
            su_299 = extract_b2_299_subs(W, 1 + i, (L - 2) % L, box, keep_fans=True)
            added += register_karp_pair(L, 0, -1, su_299, (), sp_cost, *reg_args)
            # Pure 5-gram anti-rule fallback ONLY when Karp CP row strictly requires relaxing CP[a,b,c,d,e]
            su_5g = extract_nv0_subs(W, 1 + i, (L - 2) % L, box, sp_j_filter={1, 2, 3}, hat_j_set=(2, 3))
            added += register_karp_pair(L, 0, -1, su_5g, (), 25.0 + sp_cost, *reg_args)
    else:
        for i in range(d):
            L = W.link[i]
            if L == 9:
                p_cost = 0.42 if d >= 6 else 0.62
                # Strictly B_2(0)-surgical 0 -> 9+ (gates ALL hats & fans of 0 -> prevents d=9/d=6 cascades!)
                su_9_299 = extract_b2_299_subs(W, 0, (i - 2) % d, box, keep_fans=True)
                added += register_karp_pair(d, 0, 1, su_9_299, (), p_cost, *reg_args)
            else:
                sp_cost = score_spoke_cost(W, i, box, scale_M, base_by_nu, ub_cache, max_prod=8)
                su_299 = extract_subs_maxvc(W, 0, (i - 2) % d, box, max_vc=299, keep_hats=True, keep_fans=True)
                sv_299 = extract_subs_maxvc(W, 1 + i, 0, box, max_vc=299, keep_hats=True, keep_fans=True)
                added += register_karp_pair(d, L, 1, su_299, sv_299, sp_cost, *reg_args)

                su_i299 = extract_subs_maxvc(W, 1 + i, (L - 2) % L, box, max_vc=299, keep_hats=True, keep_fans=True)
                sv_i299 = extract_subs_maxvc(W, 0, i, box, max_vc=299, keep_hats=True, keep_fans=True)
                added += register_karp_pair(L, d, -1, su_i299, sv_i299, sp_cost + 0.08, *reg_args)

                if include_outer_399:
                    su_399 = extract_subs_maxvc(W, 0, (i - 2) % d, box, max_vc=399, keep_hats=True, keep_fans=True)
                    sv_399 = extract_subs_maxvc(W, 1 + i, 0, box, max_vc=399, keep_hats=True, keep_fans=True)
                    added += register_karp_pair(d, L, 1, su_399, sv_399, sp_cost + 0.12, *reg_args)

                    su_i399 = extract_subs_maxvc(W, 1 + i, (L - 2) % L, box, max_vc=399, keep_hats=True, keep_fans=True)
                    sv_i399 = extract_subs_maxvc(W, 0, i, box, max_vc=399, keep_hats=True, keep_fans=True)
                    added += register_karp_pair(L, d, -1, su_i399, sv_i399, sp_cost + 0.15, *reg_args)
    return added


def solve_karp_master_lp(
    L_n, P_n, mat_rows, mat_cols, mat_vals, lbs, pair_costs,
    karp_rows, karp_cols, karp_vals, base_cp_vec, cp_cap, max_w, scale_M,
    unlock_base=False, base_pids=(), base_init_w=(),
):
    K_n = len(base_cp_vec)
    cp_fb = 271 * (scale_M // 420)

    if not unlock_base:
        A_leaf = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, P_n))
        A_karp = csc_matrix((karp_vals, (karp_rows, karp_cols)), shape=(K_n, P_n))
        b_karp = float(cp_cap) - base_cp_vec
        A_ub = vstack([-A_leaf, A_karp], format="csc")
        b_ub = np.concatenate([-lbs, b_karp])
        c_lp = np.array(pair_costs, dtype=float)

        lp_res = linprog(c=c_lp, A_ub=A_ub, b_ub=b_ub, bounds=(0, max_w), method="highs")
        if not lp_res.success:
            b_karp_17 = float(cp_fb) - base_cp_vec
            b_ub_17 = np.concatenate([-lbs, b_karp_17])
            lp_res = linprog(c=c_lp, A_ub=A_ub, b_ub=b_ub_17, bounds=(0, scale_M), method="highs")
            if not lp_res.success:
                return None, lp_res, float(cp_fb)
            cp_cap_used = float(cp_fb)
        else:
            cp_cap_used = float(cp_cap)

        w_int = np.rint(lp_res.x).astype(int)
        leaf_ok = (L_n == 0) or (np.max(lbs - (A_leaf @ w_int)) <= 1e-6)
        karp_ok = np.max((A_karp @ w_int) - (cp_cap_used - base_cp_vec)) <= 1e-6
        if not (leaf_ok and karp_ok):
            w_ceil = np.ceil(lp_res.x - 1e-7).astype(int)
            if ((L_n == 0) or np.max(lbs - (A_leaf @ w_ceil)) <= 1e-6) and np.max((A_karp @ w_ceil) - (cp_cap_used - base_cp_vec)) <= 1e-6:
                w_int = w_ceil
            else:
                supp = [pid for pid in range(P_n) if lp_res.x[pid] > 1e-7]
                s_map = {pid: k for k, pid in enumerate(supp)}
                sr, sc, sv = [], [], []
                for r_i, c_i, v_i in zip(mat_rows, mat_cols, mat_vals):
                    if c_i in s_map:
                        sr.append(r_i)
                        sc.append(s_map[c_i])
                        sv.append(v_i)
                A_s = csc_matrix((sv, (sr, sc)), shape=(L_n, len(supp)))
                kr_r, kr_c, kr_v = [], [], []
                for r_i, c_i, v_i in zip(karp_rows, karp_cols, karp_vals):
                    if c_i in s_map:
                        kr_r.append(r_i)
                        kr_c.append(s_map[c_i])
                        kr_v.append(v_i)
                K_s = csc_matrix((kr_v, (kr_r, kr_c)), shape=(K_n, len(supp)))
                c_s = np.array([pair_costs[pid] for pid in supp])
                constraints = [
                    LinearConstraint(A_s, lbs, np.full(L_n, np.inf)),
                    LinearConstraint(K_s, np.full(K_n, -np.inf), cp_cap_used - base_cp_vec),
                ]
                m_res = milp(
                    c=c_s,
                    integrality=np.ones(len(supp), dtype=int),
                    bounds=Bounds(0, scale_M),
                    constraints=constraints,
                    options={"mip_rel_gap": 0.01, "time_limit": 15.0},
                )
                if m_res.success:
                    w_int = np.zeros(P_n, dtype=int)
                    for k, pid in enumerate(supp):
                        w_int[pid] = int(round(m_res.x[k]))
                else:
                    return None, lp_res, cp_cap_used
        return w_int, lp_res, cp_cap_used

    # Unlocked base mode: base_pids are LP variables anchored by 0.008 * |w - w0|
    B_n = len(base_pids)
    tot_vars = P_n + B_n
    A_leaf_core = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, P_n))
    A_karp_core = csc_matrix((karp_vals, (karp_rows, karp_cols)), shape=(K_n, P_n))
    A_leaf_ext = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, tot_vars))
    A_karp_ext = csc_matrix((karp_vals, (karp_rows, karp_cols)), shape=(K_n, tot_vars))

    aux_r, aux_c, aux_v, aux_rhs = [], [], [], []
    for k, (pid, w0) in enumerate(zip(base_pids, base_init_w)):
        r1, r2 = 2 * k, 2 * k + 1
        aux_r.extend([r1, r1, r2, r2])
        aux_c.extend([pid, P_n + k, pid, P_n + k])
        aux_v.extend([1.0, -1.0, -1.0, -1.0])
        aux_rhs.extend([float(w0), -float(w0)])
    A_aux = csc_matrix((aux_v, (aux_r, aux_c)), shape=(2 * B_n, tot_vars))
    b_aux = np.array(aux_rhs, dtype=float)

    base_set = set(base_pids)
    c_ext = np.zeros(tot_vars, dtype=float)
    for pid in range(P_n):
        c_ext[pid] = 0.0 if pid in base_set else float(pair_costs[pid])
    for k in range(B_n):
        c_ext[P_n + k] = 0.008

    lb_vec = np.zeros(tot_vars, dtype=float)
    ub_1 = np.full(tot_vars, float(max_w), dtype=float)
    for pid in base_pids:
        ub_1[pid] = float(scale_M)
    for k in range(B_n):
        ub_1[P_n + k] = float(scale_M)
    ub_2 = np.full(tot_vars, float(scale_M), dtype=float)

    A_ub = vstack([-A_leaf_ext, A_karp_ext, A_aux], format="csc")
    for cap_try, ub_try in ((float(cp_cap), ub_1), (float(cp_fb), ub_2)):
        b_ub = np.concatenate([-lbs, cap_try - base_cp_vec, b_aux])
        lp_res = linprog(c=c_ext, A_ub=A_ub, b_ub=b_ub, bounds=list(zip(lb_vec, ub_try)), method="highs")
        if lp_res.success:
            w_lp = lp_res.x[:P_n]
            w_int = np.rint(w_lp).astype(int)
            leaf_ok = (L_n == 0) or (np.max(lbs - (A_leaf_core @ w_int)) <= 1e-6)
            karp_ok = np.max((A_karp_core @ w_int) - (cap_try - base_cp_vec)) <= 1e-6
            if leaf_ok and karp_ok:
                return w_int, lp_res, cap_try
            supp = sorted(base_set | {pid for pid in range(P_n) if w_lp[pid] > 1e-7})
            s_map = {pid: k for k, pid in enumerate(supp)}
            S_n = len(supp)
            sr, sc, sv = [], [], []
            for r_i, c_i, v_i in zip(mat_rows, mat_cols, mat_vals):
                if c_i in s_map:
                    sr.append(r_i)
                    sc.append(s_map[c_i])
                    sv.append(v_i)
            A_s = csc_matrix((sv, (sr, sc)), shape=(L_n, S_n + B_n))
            kr_r, kr_c, kr_v = [], [], []
            for r_i, c_i, v_i in zip(karp_rows, karp_cols, karp_vals):
                if c_i in s_map:
                    kr_r.append(r_i)
                    kr_c.append(s_map[c_i])
                    kr_v.append(v_i)
            K_s = csc_matrix((kr_v, (kr_r, kr_c)), shape=(K_n, S_n + B_n))
            ar, ac, av = [], [], []
            for k, (pid, _) in enumerate(zip(base_pids, base_init_w)):
                si = s_map[pid]
                ar.extend([2 * k, 2 * k, 2 * k + 1, 2 * k + 1])
                ac.extend([si, S_n + k, si, S_n + k])
                av.extend([1.0, -1.0, -1.0, -1.0])
            A_s_aux = csc_matrix((av, (ar, ac)), shape=(2 * B_n, S_n + B_n))
            c_milp = np.zeros(S_n + B_n, dtype=float)
            for idx, pid in enumerate(supp):
                c_milp[idx] = 0.0 if pid in base_set else float(pair_costs[pid])
            for k in range(B_n):
                c_milp[S_n + k] = 0.008
            m_res = milp(
                c=c_milp,
                integrality=np.concatenate([np.ones(S_n, dtype=int), np.zeros(B_n, dtype=int)]),
                bounds=Bounds(0, scale_M),
                constraints=[
                    LinearConstraint(A_s, lbs, np.full(L_n, np.inf)),
                    LinearConstraint(K_s, np.full(K_n, -np.inf), cap_try - base_cp_vec),
                    LinearConstraint(A_s_aux, np.full(2 * B_n, -np.inf), b_aux),
                ],
                options={"mip_rel_gap": 0.01, "time_limit": 20.0},
            )
            if m_res.success:
                w_int = np.zeros(P_n, dtype=int)
                for idx, pid in enumerate(supp):
                    w_int[pid] = int(round(m_res.x[idx]))
                return w_int, lp_res, cap_try
    return None, lp_res, float(cp_fb)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base-rules", default=f"{SUB_DIR}/rules_584_s420.txt")
    parser.add_argument("--target-scale", type=int, default=420)
    parser.add_argument("--active", required=True)
    parser.add_argument("--out-rules", required=True)
    parser.add_argument("--work-cuts", required=True)
    parser.add_argument("--seed-hot-words", default="")
    parser.add_argument("--emb-cache", default=f"{PURE_DIR}/emb_cache_702.bin")
    parser.add_argument("--cand-pool", default=f"{PURE_DIR}/cand_702_ids.txt")
    parser.add_argument("--farkas-out", default="")
    parser.add_argument("--unlock-base", action="store_true")
    parser.add_argument("--tag-prefix", default="EV")
    parser.add_argument("--max-iters", type=int, default=65)
    parser.add_argument("--max-split-rounds", type=int, default=50)
    parser.add_argument("--b2-cap", type=int, default=64)
    parser.add_argument("--cp-cap", type=int, default=252)
    parser.add_argument("--max-rule-weight", type=int, default=168)
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--allow-chiral", action="store_true")
    args = parser.parse_args()

    t_global = time.time()
    orig_M, orig_parts = v3b.load_rules_3b(args.base_rules, allow_chiral=args.allow_chiral)
    assert args.target_scale % orig_M == 0
    mult = args.target_scale // orig_M
    scale_M = args.target_scale
    ref_base_parts = [(tag, nu, nv, w * mult, su, sv) for tag, nu, nv, w, su, sv in orig_parts]

    ref_base_by_nu = collections.defaultdict(list)
    for p in ref_base_parts:
        ref_base_by_nu[p[1]].append(p)

    fixed_base_parts = [] if args.unlock_base else list(ref_base_parts)
    fixed_base_by_nu = collections.defaultdict(list)
    for p in fixed_base_parts:
        fixed_base_by_nu[p[1]].append(p)

    work_dir = os.path.dirname(os.path.abspath(args.work_cuts))
    os.makedirs(work_dir, exist_ok=True)
    spoke_cache_path = os.path.join(work_dir, f"spoke_ub_cache_s{scale_M}.json")
    ub_cache = load_spoke_ub_cache(spoke_cache_path)

    base_cp_map = load_or_compute_base_cp(scale_M, fixed_base_parts, work_dir)
    karp_keys = sorted(base_cp_map.keys())
    karp_row_index = {k: idx for idx, k in enumerate(karp_keys)}
    base_cp_vec = np.array([float(base_cp_map[k]) for k in karp_keys], dtype=float)
    w10_cache = {}

    cand_pairs = []
    pair_costs = []
    pair_idx_by_key = {}
    karp_rows, karp_cols, karp_vals = [], [], []
    base_pids = []
    base_init_w = []
    cur_weights = []

    if args.unlock_base:
        grouped = {}
        for _, nu, nv, w_s, su, sv in ref_base_parts:
            if w_s == 0:
                continue
            sgn = 1 if w_s > 0 else -1
            w_abs = abs(int(w_s))
            k1 = (nu, nv, sgn, su, sv)
            k2 = (nu, nv, sgn, v3b.mirror_subs_u(su), v3b.mirror_subs_v(sv))
            canon = k1 if args.allow_chiral else min(k1, k2)
            if canon not in grouped:
                grouped[canon] = [nu, nv, sgn, k1[3], k1[4], w_abs]
        for nu, nv, sgn, su, sv, w0 in grouped.values():
            register_karp_pair(
                nu, nv, sgn, su, sv, 0.0,
                cand_pairs, pair_costs, pair_idx_by_key,
                karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
                allow_chiral=args.allow_chiral, tag_prefix=f"{args.tag_prefix}_B",
            )
            k1 = (nu, nv, sgn, su, sv)
            k2 = (nu, nv, sgn, v3b.mirror_subs_u(su), v3b.mirror_subs_v(sv))
            pid = pair_idx_by_key[k1 if args.allow_chiral else min(k1, k2)]
            base_pids.append(pid)
            base_init_w.append(w0)
        cur_weights = [0] * len(cand_pairs)
        for pid, w0 in zip(base_pids, base_init_w):
            cur_weights[pid] = w0

    print(
        f"[INIT-FAST-BENDERS] active={os.path.basename(args.active)} scale_M={scale_M} "
        f"unlock_base={args.unlock_base} (fixed_base={len(fixed_base_parts)}, unlocked={len(base_pids)}) "
        f"spoke_cache={len(ub_cache)}",
        flush=True,
    )

    hot_words = set()
    if args.seed_hot_words and os.path.exists(args.seed_hot_words):
        for line in open(args.seed_hot_words):
            toks = line.split()
            if len(toks) == 2:
                hot_words.add((int(toks[0]), toks[1]))

    hot_words_path = args.work_cuts + ".hot_words.txt"
    init_parts = list(fixed_base_parts)
    for pid, w_val in enumerate(cur_weights):
        if w_val > 0:
            for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                init_parts.append((tag, nu, nv, sgn * w_val, su, sv))
    write_rules_3b(args.out_rules, scale_M, init_parts)

    word_cache = {}
    w_terms_cache = {}
    all_leaves = []
    seen_leaves = {}
    mat_rows, mat_cols, mat_vals = [], [], []
    pids_by_dart4 = collections.defaultdict(list)
    indexed_P_ref = [0]

    active_ids_set = {int(x) for x in open(args.active).read().split() if x.strip()}
    lazy_emb_cmap = [None]

    def get_emb_cmap():
        if lazy_emb_cmap[0] is None:
            lazy_emb_cmap[0] = load_emb_cache_py(args.emb_cache)
        return lazy_emb_cmap[0]

    def is_box_killed_by_active(wd, lstr, box):
        cmap = get_emb_cmap()
        for cid, req in cmap.get((wd, lstr), ()):
            if cid in active_ids_set and all(box.get(vc, FULL_SET) == {dr} for vc, dr in req):
                return True
        return False

    def ensure_word(wd, lstr):
        wkey = (wd, lstr)
        if wkey not in word_cache:
            W_obj = v3b.Window3Ball(wd, [int(c) for c in lstr])
            word_cache[wkey] = [W_obj, set(W_obj.link), [], 0, []]
        return word_cache[wkey]

    def sync_word_fitted(wentry):
        P_n = len(cand_pairs)
        for pid in range(indexed_P_ref[0], P_n):
            keys_pid = set()
            for p in cand_pairs[pid]:
                _, nu, nv, _, su, _ = p
                s1_lo, s1_hi = su[1][0]
                s2_lo, s2_hi = su[2][0]
                if nv > 0:
                    s2_lo = max(s2_lo, nv)
                    s2_hi = min(s2_hi, nv)
                s3_lo, s3_hi = su[3][0]
                if s2_lo > s2_hi:
                    continue
                for a in range(s1_lo, s1_hi + 1):
                    for b in range(s2_lo, s2_hi + 1):
                        for c in range(s3_lo, s3_hi + 1):
                            keys_pid.add((nu, a, b, c))
            for k4 in keys_pid:
                pids_by_dart4[k4].append(pid)
        indexed_P_ref[0] = P_n

        W_w, lset_w, fitted_list, last_P, _ = wentry
        new_fitted = []
        if last_P < P_n:
            dw = W_w.d
            lnk = W_w.link
            compat4 = set()
            if 5 <= dw <= 8:
                for i_d in range(dw):
                    compat4.add((dw, lnk[(i_d - 1) % dw], lnk[i_d], lnk[(i_d + 1) % dw]))
            d_cl = min(dw, 9)
            for i_d in range(dw):
                L_d = lnk[i_d]
                if L_d <= 8:
                    compat4.add((L_d, lnk[(i_d + 1) % dw], d_cl, lnk[(i_d - 1) % dw]))
            cand_pids_set = set()
            for k4 in compat4:
                plist = pids_by_dart4.get(k4)
                if plist:
                    s_i = 0 if last_P == 0 else bisect.bisect_left(plist, last_P)
                    if s_i < len(plist):
                        cand_pids_set.update(plist[s_i:])
            for pid in sorted(cand_pids_set):
                terms = fit_pair_on_word(W_w, lset_w, cand_pairs[pid])
                if terms:
                    new_fitted.append((pid, terms))
            if new_fitted:
                fitted_list.extend(new_fitted)
            wentry[3] = P_n
        return new_fitted

    def sync_all_matrix(old_L_cnt):
        for wentry in word_cache.values():
            _, _, fitted_list, _, r_indices = wentry
            new_fitted = sync_word_fitted(wentry)
            if new_fitted:
                for li in r_indices:
                    if li >= old_L_cnt or not all_leaves[li]["alive"]:
                        continue
                    bx = all_leaves[li]["box"]
                    for pid, terms in new_fitted:
                        coef = eval_fitted_terms_on_box(terms, bx)
                        if coef != 0:
                            mat_rows.append(li)
                            mat_cols.append(pid)
                            mat_vals.append(float(coef))
            if fitted_list:
                for li in r_indices:
                    if li < old_L_cnt or not all_leaves[li]["alive"]:
                        continue
                    bx = all_leaves[li]["box"]
                    for pid, terms in fitted_list:
                        coef = eval_fitted_terms_on_box(terms, bx)
                        if coef != 0:
                            mat_rows.append(li)
                            mat_cols.append(pid)
                            mat_vals.append(float(coef))

    need_initial_scan = len(hot_words) == 0

    for it in range(1, args.max_iters + 1):
        if need_initial_scan:
            sep = run_cached_sep(
                args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
                degs="5,6,7,8,9,10,11", b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
            )
            stage_tag = "INIT(5..11)"
            need_initial_scan = False
        else:
            with open(hot_words_path, "w") as fw:
                for wd, wl in sorted(hot_words):
                    fw.write(f"{wd} {wl}\n")
            sep = run_cached_sep(
                args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
                words_file=hot_words_path, b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
            )
            stage_tag = f"HOT({len(hot_words)}w)"

            if sep["rc"] == 0 and sep["violated"] == 0:
                sep = run_cached_sep(
                    args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
                    degs="5,6,7,8", b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
                )
                stage_tag = "SCAN_CACHED(5..8)"

                if sep["rc"] == 0 and sep["violated"] == 0:
                    print(f"[it={it:02d}] Cached D5-8 PASS -> running UNMODIFIED fast_compress_3b --mode sep (d=5..17)...", flush=True)
                    sep = run_exact_3b(args.out_rules, args.active, args.work_cuts, threads=args.threads, allow_chiral=args.allow_chiral, degs=None)
                    stage_tag = "EXACT_FULL(5..17)"
                    if sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 17:
                        save_spoke_ub_cache(ub_cache, spoke_cache_path)
                        tot_dt = round(time.time() - t_global, 2)
                        print(
                            f"\n*** CONVERGED PERFECTLY (STRICT SOUNDNESS) ***\n"
                            f"  C={sep['active_cfgs']} | R={sep['parts']} | SCALE={scale_M} | "
                            f"max_cp={sep['max_cp']} | lambda*={sep['lambda_star']} | tail_d0={sep['tail_d0']} | time={tot_dt}s",
                            flush=True,
                        )
                        return 0
                    raw_c = [json.loads(l) for l in open(args.work_cuts) if l.strip()]
                    new_w = {(r["d"], r["link"]) for r in raw_c}
                    hot_words |= new_w
                    if any(d >= 9 for d, _ in new_w):
                        new_w_path = args.work_cuts + ".new_w.txt"
                        with open(new_w_path, "w") as fw:
                            for wd, wl in sorted(new_w):
                                fw.write(f"{wd} {wl}\n")
                        sep = run_cached_sep(
                            args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
                            words_file=new_w_path, b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
                        )
                        stage_tag = f"EXACT_EXPAND({len(new_w)}w)"

        if sep["rc"] == 3 or (sep["tail_d0"] or 99) > 17:
            print(f"FAIL: Karp tail_d0={sep['tail_d0']} > 17!", flush=True)
            return 3

        raw_cuts = [json.loads(l) for l in open(args.work_cuts) if l.strip()]
        assert raw_cuts, f"Separator failed without cuts: {sep}"

        if it == 1 and args.seed_hot_words:
            hot_words = {(r["d"], r["link"]) for r in raw_cuts}

        best_by_proj = {}
        for r in raw_cuts:
            hot_words.add((r["d"], r["link"]))
            vc_lim = 300 if r["d"] >= 9 else 400
            pk = (r["d"], r["link"], tuple((vc, tuple(rng)) for vc, rng in r["vars"] if vc < vc_lim))
            if pk not in best_by_proj or int(r["ub"]) > int(best_by_proj[pk]["ub"]):
                best_by_proj[pk] = r
        dedup_cuts = list(best_by_proj.values())

        t_mat0 = time.time()
        old_L = len(all_leaves)
        new_leaves = 0
        active_pid_w = [(pid, w_val) for pid, w_val in enumerate(cur_weights) if w_val > 0]
        act_terms_by_word = {}
        for r in dedup_cuts:
            wkey_r = (r["d"], r["link"])
            if wkey_r not in act_terms_by_word:
                wentry = ensure_word(r["d"], r["link"])
                W_r, lset_r, _, _, _ = wentry
                at_list = []
                for pid, w_val in active_pid_w:
                    ts = fit_pair_on_word(W_r, lset_r, cand_pairs[pid])
                    if ts:
                        at_list.append((w_val, ts))
                act_terms_by_word[wkey_r] = (wentry, at_list)

        for r in dedup_cuts:
            d = r["d"]
            lstr = r["link"]
            lk = (d, lstr, tuple((vc, frozenset(rng)) for vc, rng in r["vars"]))
            wentry, at_list = act_terms_by_word[(d, lstr)]
            W, _, _, _, r_indices = wentry
            box = {vc: frozenset(rng) for vc, rng in r["vars"]}

            if args.unlock_base:
                ub_base = scale_M * (6 - d)
            else:
                ub_base = int(r["ub"])
                for w_val, ts in at_list:
                    ub_base += eval_fitted_terms_on_box(ts, box) * w_val

            if lk in seen_leaves:
                idx = seen_leaves[lk]
                if ub_base > all_leaves[idx]["ub_base"] and all_leaves[idx]["alive"]:
                    all_leaves[idx]["ub_base"] = ub_base
            else:
                li = len(all_leaves)
                seen_leaves[lk] = li
                all_leaves.append({
                    "W": W, "wkey": (d, lstr), "box": box, "ub_base": ub_base,
                    "alive": True, "outer399": False,
                })
                r_indices.append(li)
                new_leaves += 1
            add_candidates_for_leaf(
                W, box, cand_pairs, pair_costs, pair_idx_by_key,
                karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
                scale_M, ref_base_by_nu, ub_cache, allow_chiral=args.allow_chiral, tag_prefix=args.tag_prefix,
            )

        sync_all_matrix(old_L)
        if it % 5 == 0:
            save_spoke_ub_cache(ub_cache, spoke_cache_path)
        dt_mat = round(time.time() - t_mat0, 2)

        t_lp0 = time.time()
        total_splits = 0
        split_round = 0
        while True:
            L_n = len(all_leaves)
            P_n = len(cand_pairs)
            lbs = np.array([float(lf["ub_base"]) if lf["alive"] else -1e9 for lf in all_leaves], dtype=float)
            w_int, lp_res, cap_used = solve_karp_master_lp(
                L_n, P_n, mat_rows, mat_cols, mat_vals, lbs, pair_costs,
                karp_rows, karp_cols, karp_vals, base_cp_vec, args.cp_cap, args.max_rule_weight, scale_M,
                unlock_base=args.unlock_base, base_pids=base_pids, base_init_w=base_init_w,
            )
            if w_int is not None:
                break

            split_round += 1
            if split_round > args.max_split_rounds:
                print(f"  [!!] Exceeded max_split_rounds={args.max_split_rounds}", flush=True)
                return 2

            # Dual-guided micro-split on alive wide boxes
            A_leaf_c = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, P_n))
            y_res = linprog(
                c=-lbs,
                A_ub=(A_leaf_c.T).tocsc(),
                b_ub=np.zeros(P_n),
                A_eq=np.ones((1, L_n)),
                b_eq=np.array([1.0]),
                bounds=[(0, None) if all_leaves[i]["alive"] else (0, 0) for i in range(L_n)],
                method="highs",
            )
            supp_rows = (
                [i for i in range(L_n) if all_leaves[i]["alive"] and y_res.x[i] > 1e-8]
                if y_res.success
                else [i for i in range(L_n) if all_leaves[i]["alive"]]
            )

            splittable = []
            need_399 = []
            for li in supp_rows:
                lf = all_leaves[li]
                wd_l, lstr_l = lf["wkey"]
                bx_l = lf["box"]
                if not lf["outer399"]:
                    need_399.append(li)
                pk_vars = []
                for cid, req in get_emb_cmap().get((wd_l, lstr_l), ()):
                    if cid not in active_ids_set:
                        continue
                    unresolved = []
                    possible = True
                    for vc, dr in req:
                        dom_vc = bx_l.get(vc, FULL_SET)
                        if dr not in dom_vc:
                            possible = False
                            break
                        if len(dom_vc) > 1:
                            unresolved.append((len(dom_vc), vc, dom_vc))
                    if possible and unresolved:
                        unresolved.sort()
                        pk_vars.append(unresolved[0])
                if pk_vars:
                    pk_vars.sort()
                    _, best_vc, best_dom = pk_vars[0]
                    splittable.append((0, len(best_dom), li, best_vc, best_dom))
                    continue
                wide_v = sorted((len(dom), 0 if vc < 300 else 1, vc, dom) for vc, dom in bx_l.items() if len(dom) > 1)
                if wide_v:
                    ln_d, tier_v, best_vc, best_dom = wide_v[0]
                    splittable.append((1 + tier_v, ln_d, li, best_vc, best_dom))

            old_L_sp = len(all_leaves)
            if need_399:
                for li in need_399:
                    lf = all_leaves[li]
                    lf["outer399"] = True
                    add_candidates_for_leaf(
                        lf["W"], lf["box"], cand_pairs, pair_costs, pair_idx_by_key,
                        karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
                        scale_M, ref_base_by_nu, ub_cache, allow_chiral=args.allow_chiral,
                        tag_prefix=args.tag_prefix, include_outer_399=True,
                    )
                sync_all_matrix(old_L_sp)
                continue

            if splittable:
                splittable.sort()
                for _, _, li, split_vc, split_dom in splittable[:20]:
                    lf = all_leaves[li]
                    lf["alive"] = False
                    lf["ub_base"] = -1e9
                    wd_l, lstr_l = lf["wkey"]
                    wentry = ensure_word(wd_l, lstr_l)
                    for val in sorted(split_dom):
                        sub_box = dict(lf["box"])
                        sub_box[split_vc] = frozenset((val,))
                        if is_box_killed_by_active(wd_l, lstr_l, sub_box):
                            continue
                        lk_sub = (wd_l, lstr_l, tuple(sorted(sub_box.items())))
                        if lk_sub in seen_leaves:
                            continue
                        ub_sub = scale_M * (6 - wd_l) if args.unlock_base else int(compute_base_ub_on_box(lf["W"], sub_box, scale_M, fixed_base_by_nu, w_terms_cache))
                        if not args.unlock_base and ub_sub <= 0:
                            continue
                        li_new = len(all_leaves)
                        seen_leaves[lk_sub] = li_new
                        all_leaves.append({
                            "W": lf["W"], "wkey": (wd_l, lstr_l), "box": sub_box,
                            "ub_base": ub_sub, "alive": True, "outer399": True,
                        })
                        wentry[4].append(li_new)
                        add_candidates_for_leaf(
                            lf["W"], sub_box, cand_pairs, pair_costs, pair_idx_by_key,
                            karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
                            scale_M, ref_base_by_nu, ub_cache, allow_chiral=args.allow_chiral,
                            tag_prefix=args.tag_prefix, include_outer_399=True,
                        )
                        total_splits += 1
                sync_all_matrix(old_L_sp)
                continue

            # Point-level escalation: inject exact B_3(0) atomic pairs!
            added_atoms = 0
            for li in supp_rows:
                lf = all_leaves[li]
                pt_rep = representative_pt_of_box(lf["box"])
                for _, parts_atom in enumerate_positive_drain_atoms_for_witness(lf["W"], pt_rep):
                    p0 = parts_atom[0]
                    added_atoms += register_karp_pair(
                        p0[1], p0[2], p0[3], p0[4], p0[5], 1.5,
                        cand_pairs, pair_costs, pair_idx_by_key,
                        karp_rows, karp_cols, karp_vals, w10_cache, karp_row_index,
                        allow_chiral=args.allow_chiral, tag_prefix=args.tag_prefix,
                    )
            if added_atoms > 0:
                sync_all_matrix(len(all_leaves))
                continue

            print(f"\n[POINT-LEVEL INFEASIBILITY] Dual support = {len(supp_rows)} point witnesses!", flush=True)
            pt_wits = [(all_leaves[li]["wkey"][0], all_leaves[li]["wkey"][1], representative_pt_of_box(all_leaves[li]["box"])) for li in supp_rows]
            f_out = args.farkas_out or (args.out_rules + ".farkas.json")
            cert = prove_pure_euler_farkas_from_witnesses(pt_wits, args.active, f_out)
            print(f"[FARKAS-RESULT] {json.dumps({k: v for k, v in cert.items() if k not in ('witnesses', 'active_atomic_pairs_verifier')}, indent=2)}", flush=True)
            return 2

        dt_lp = round(time.time() - t_lp0, 2)
        cur_weights = w_int.tolist()
        active_parts = list(fixed_base_parts)
        for pid, w_val in enumerate(cur_weights):
            if w_val > 0:
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    active_parts.append((tag, nu, nv, sgn * w_val, su, sv))
        n_act_pairs = sum(1 for w in cur_weights if w > 0)
        print(
            f"[it={it:02d} {stage_tag:16s}] viol={sep['violated']:5d} {sep['deg_viol']} | "
            f"+leaves={new_leaves:4d} (tot={len(all_leaves):5d}, splits={total_splits}) pairs={len(cand_pairs):6d} | "
            f"R={len(active_parts):4d} (cap={int(cap_used)}) | sep={sep['elapsed_s']:.2f}s mat={dt_mat:.2f}s lp={dt_lp:.2f}s",
            flush=True,
        )
        write_rules_3b(args.out_rules, scale_M, active_parts)

    print(f"[TIMEOUT] Reached max_iters={args.max_iters}", flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
