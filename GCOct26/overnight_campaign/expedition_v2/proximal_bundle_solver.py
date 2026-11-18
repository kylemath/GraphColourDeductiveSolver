#!/usr/bin/env python3
"""Proximal-Bundle Step-Stone & Chiral Sniper (`proximal_bundle_solver.py`).

High-speed upgrades for both Discovery and Check:
  1. Lemarechal Proximal Bundle Master LP (`||w - w_incumbent||_1` Serious/Null steps):
     Updates `w_incumbent` ONLY when violation count hits a new low on the active word set,
     preventing Kelley cutting-plane oscillation (`viol=8 -> 650`) and converging smoothly to `0`.
  2. Fixed `SCALE 2520` (`= LCM(1..10, 12)`) + Dust Thresholding + Tight `[floor-3, ceil+3]` Support MILP:
     Eliminates `S=42000` numerical-dust bloat (`+1,050` tiny rules), keeping `R ~ 270..600` so
     C++ `cached_sep_3b` / `fast_compress_3b` checks run 10x-40x faster (`~0.6s-1.5s`/iter).
  3. Supports both Mirror-Closed (`Tier MC`) Step-Stone Ladders (`586 -> 585 -> 584 -> 583 -> 578 -> 573 -> 568`)
     AND Chiral (`Tier S2`, `--allow-chiral`) Deep Sniping with automatic `R + mirror(R)` convex
     symmetrization into strictly mirror-closed (`chiral=0`) certificates!
"""
import argparse
import collections
import datetime
import json
import math
import os
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

from exp_common import (
    PATHS,
    CoupledKarpManager,
    FastPointMatrix,
    extract_closed_b2_subs,
    extract_nv0_subs,
    extract_subs_maxvc_3b,
    register_coupled_twohop_pair,
    register_single_pair,
    run_cached_sep_portable,
    run_strict_zero_trust_sep,
    score_spoke_cost,
    suffix9_set,
    v3b,
    write_rules_3b,
)
from track_d_referee_compress import coalesce_identical_parts, fable_adjacent_hull_merge


def load_seed_into_pairs(seed_path, scale_M, allow_chiral, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr):
    orig_M, orig_parts = v3b.load_rules_3b(seed_path, allow_chiral=allow_chiral)
    ratio = float(scale_M) / float(orig_M)
    init_w_by_pid = {}
    ref_by_nu = collections.defaultdict(list)
    for tag, nu, nv, w_raw, su, sv in orig_parts:
        if w_raw == 0:
            continue
        ref_by_nu[nu].append((tag, nu, nv, int(round(w_raw * ratio)), su, sv))
        sgn = 1 if w_raw > 0 else -1
        w_abs = abs(float(w_raw)) * ratio
        register_single_pair(
            nu, nv, sgn, su, sv, 0.01,
            cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral=allow_chiral, tag_prefix="BASE",
        )
        k1 = ("SINGLE", nu, nv, sgn, su, sv)
        k2 = ("SINGLE", nu, nv, sgn, v3b.mirror_subs_u(su), v3b.mirror_subs_v(sv))
        canon = k1 if allow_chiral else min(k1, k2)
        pid = pair_idx_by_key[canon]
        init_w_by_pid[pid] = max(init_w_by_pid.get(pid, 0.0), w_abs)

    w0 = np.zeros(len(cand_pairs), dtype=float)
    for pid, val in init_w_by_pid.items():
        w0[pid] = val
    return w0, ref_by_nu, orig_M, orig_parts


def add_bundle_candidates(
    W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
    scale_M, ref_by_nu, ub_cache, allow_chiral=False, include_atomic_499=False,
):
    d = W.d
    added = 0
    suf_box = {vc: suffix9_set(cls) for vc, cls in box.items()}
    pt_box = {vc: {v} for vc, v in pt.items()}
    reg_s = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral, "PB")
    reg_th = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral, "PB2H")

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            sp_cost_suf = score_spoke_cost(W, i, suf_box, scale_M, ref_by_nu, ub_cache)
            hj1234 = {1, 2, 3, 4 % L}

            su_rot_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set={2, 3})
            su_rot_box = extract_nv0_subs(W, 1 + i, (L - 2) % L, box, sp_j_filter=None, hat_j_set={2, 3})
            su_adj_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set=hj1234)
            su_cb2_suf = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, suf_box, is_u_side=True, keep_fans=True)
            su_adj_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set=hj1234)
            su_cb2_pt = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, pt_box, is_u_side=True, keep_fans=True)

            # 1) Kirchhoff-conserved Two-Hop Pairs (box/suffix cheap; singleton pt_box expensive to avoid shattering)
            for base_c, su_cand in (
                (0.03, su_rot_suf),
                (0.035, su_rot_box),
                (0.045, su_adj_suf),
                (0.06, su_cb2_suf),
                (25.0, su_adj_pt),
                (28.0, su_cb2_pt),
            ):
                for delta in range(1, L):
                    sink_lo, sink_hi = su_cand[(2 + delta) % L][0]
                    if sink_hi <= 8:
                        sink_pen = 0.015 * max(0, sink_hi - 5)
                        added += register_coupled_twohop_pair(L, su_cand, delta, base_c + sink_pen, *reg_th)

            # 2) Guarded standalone retention
            pen = sp_cost_suf if sp_cost_suf <= 0.42 else (2.2 + sp_cost_suf)
            added += register_single_pair(L, 0, -1, su_rot_suf, (), pen, *reg_s)
            added += register_single_pair(L, 0, -1, su_adj_suf, (), pen + 0.03, *reg_s)
            added += register_single_pair(L, 0, -1, su_cb2_suf, (), pen + 0.06, *reg_s)
            added += register_single_pair(L, 0, -1, su_adj_pt, (), pen + 28.0, *reg_s)

            if include_atomic_499:
                su_499_suf = extract_subs_maxvc_3b(W, 1 + i, (L - 2) % L, suf_box, max_vc=499)
                su_499 = extract_subs_maxvc_3b(W, 1 + i, (L - 2) % L, pt_box, max_vc=499)
                added += register_single_pair(L, 0, -1, su_499_suf, (), 5.0, *reg_s)
                added += register_single_pair(L, 0, -1, su_499, (), 45.0, *reg_s)
    else:
        for i in range(d):
            L = W.link[i]
            if L == 9:
                p_cost = 0.16 if d >= 6 else 0.30
                hj1234 = {1, 2, 3, 4 % d}
                su_9_adj = extract_nv0_subs(W, 0, (i - 2) % d, suf_box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_box = extract_nv0_subs(W, 0, (i - 2) % d, box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_cb2 = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=True)
                su_9_pt = extract_nv0_subs(W, 0, (i - 2) % d, pt_box, sp_j_filter=None, hat_j_set=hj1234)
                added += register_single_pair(d, 0, 1, su_9_adj, (), p_cost, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_box, (), p_cost + 0.01, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_cb2, (), p_cost + 0.04, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_pt, (), p_cost + 28.0, *reg_s)
                if include_atomic_499:
                    su_9_499 = extract_subs_maxvc_3b(W, 0, (i - 2) % d, pt_box, max_vc=499)
                    added += register_single_pair(d, 0, 1, su_9_499, (), 45.0, *reg_s)
            else:
                sp_cost = score_spoke_cost(W, i, suf_box, scale_M, ref_by_nu, ub_cache)
                su_cs = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=True)
                sv_cs = extract_closed_b2_subs(W, 1 + i, 0, suf_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cs, sv_cs, sp_cost, *reg_s)

                su_cb = extract_closed_b2_subs(W, 0, (i - 2) % d, box, is_u_side=True, keep_fans=True)
                sv_cb = extract_closed_b2_subs(W, 1 + i, 0, box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cb, sv_cb, sp_cost + 0.01, *reg_s)

                su_cnf = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=False)
                sv_cnf = extract_closed_b2_subs(W, 1 + i, 0, suf_box, is_u_side=False, keep_fans=False)
                added += register_single_pair(d, L, 1, su_cnf, sv_cnf, sp_cost + 0.03, *reg_s)

                su_ics = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, suf_box, is_u_side=True, keep_fans=True)
                sv_ics = extract_closed_b2_subs(W, 0, i, suf_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_ics, sv_ics, sp_cost + 0.04, *reg_s)

                su_cp = extract_closed_b2_subs(W, 0, (i - 2) % d, pt_box, is_u_side=True, keep_fans=True)
                sv_cp = extract_closed_b2_subs(W, 1 + i, 0, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cp, sv_cp, sp_cost + 28.0, *reg_s)

                su_icp = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, pt_box, is_u_side=True, keep_fans=True)
                sv_icp = extract_closed_b2_subs(W, 0, i, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_icp, sv_icp, sp_cost + 30.0, *reg_s)

                if include_atomic_499:
                    su_499_suf = extract_subs_maxvc_3b(W, 0, (i - 2) % d, suf_box, max_vc=499)
                    sv_499_suf = extract_subs_maxvc_3b(W, 1 + i, 0, suf_box, max_vc=499)
                    added += register_single_pair(d, L, 1, su_499_suf, sv_499_suf, 5.5, *reg_s)
                    su_499 = extract_subs_maxvc_3b(W, 0, (i - 2) % d, pt_box, max_vc=499)
                    sv_499 = extract_subs_maxvc_3b(W, 1 + i, 0, pt_box, max_vc=499)
                    added += register_single_pair(d, L, 1, su_499, sv_499, 45.0, *reg_s)
                    su_i499 = extract_subs_maxvc_3b(W, 1 + i, (L - 2) % L, pt_box, max_vc=499)
                    sv_i499 = extract_subs_maxvc_3b(W, 0, i, pt_box, max_vc=499)
                    added += register_single_pair(L, d, -1, su_i499, sv_i499, 47.0, *reg_s)
    return added


def solve_proximal_bundle_lp(
    L_n, P_n, mat_rows, mat_cols, mat_vals, lbs,
    pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M,
    w0_anchor, w_incumbent, base_pen=4.0, prox_mu=0.75,
):
    """Lemarechal Proximal Bundle LP at `scale_M = 2520`:
    Penalizes L1 distance from BOTH `w0_anchor` (base stability) AND `w_incumbent` (Serious-Step center),
    adding auxiliary slack variables ONLY on nonzero support indices (`~200-500` vars -> <0.01s overhead!).
    """
    B_n = len(w0_anchor)
    # Build target center: for b < B_n, if w_incumbent is present use w_incumbent[b] with weight base_pen;
    # for p >= B_n with w_incumbent[p] > 0.5, penalize |w_p - w_incumbent[p]| with prox_mu!
    center_map = {}
    for b in range(B_n):
        val = float(w_incumbent[b]) if (w_incumbent is not None and b < len(w_incumbent)) else float(w0_anchor[b])
        if val > 0.25:
            center_map[b] = (val, base_pen)
    if w_incumbent is not None:
        for p in range(B_n, min(len(w_incumbent), P_n)):
            if w_incumbent[p] > 0.5:
                center_map[p] = (float(w_incumbent[p]), prox_mu)

    nz_list = sorted(center_map.keys())
    Z_n = len(nz_list)
    N_tot = P_n + Z_n

    A_leaf_ext = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, N_tot))

    if Z_n > 0:
        zr, zc, zv, zrhs = [], [], [], []
        for j, p in enumerate(nz_list):
            w_c, _ = center_map[p]
            r0, r1 = 2 * j, 2 * j + 1
            zr.extend([r0, r0, r1, r1])
            zc.extend([p, P_n + j, p, P_n + j])
            zv.extend([1.0, -1.0, -1.0, -1.0])
            zrhs.extend([w_c, -w_c])
        A_prox = csc_matrix((zv, (zr, zc)), shape=(2 * Z_n, N_tot))
        b_prox = np.array(zrhs, dtype=float)
    else:
        A_prox, b_prox = None, None

    c_ext = np.zeros(N_tot, dtype=float)
    for p in range(P_n):
        if p in center_map:
            c_ext[p] = 1e-4 if p < B_n else 0.15 * float(pair_costs[p])
        else:
            # For p not in center_map, w_inc[p] == 0 so |w_p - 0| == w_p!
            c_ext[p] = (0.5 * base_pen) if p < B_n else (float(pair_costs[p]) + 0.25 * prox_mu)
    for j, p in enumerate(nz_list):
        c_ext[P_n + j] = center_map[p][1]

    cap_use = float(cp_cap)
    ub_use = float(max_w)

    for _round in range(25):
        ub_vec = np.full(N_tot, ub_use, dtype=float)
        for p in center_map:
            ub_vec[p] = max(ub_use, center_map[p][0])
        ub_vec[P_n:] = float(scale_M)
        bounds_ext = list(zip(np.zeros(N_tot), ub_vec))

        K_n = len(karp_mgr.rows)
        blocks_A = [-A_leaf_ext]
        blocks_b = [-lbs]
        if K_n > 0:
            A_karp_ext = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, N_tot))
            b_karp = cap_use - np.array(karp_mgr.base_rhs_vals, dtype=float)
            blocks_A.append(A_karp_ext)
            blocks_b.append(b_karp)
        if Z_n > 0:
            blocks_A.append(A_prox)
            blocks_b.append(b_prox)

        A_ub = vstack(blocks_A, format="csc")
        b_ub = np.concatenate(blocks_b)

        lp_res = linprog(c=c_ext, A_ub=A_ub, b_ub=b_ub, bounds=bounds_ext, method="highs-ds")
        if not lp_res.success:
            if cap_use < cp_cap_fb or ub_use < scale_M:
                cap_use = float(cp_cap_fb)
                ub_use = float(scale_M)
                continue
            return None, 1, lp_res, cap_use

        w_cont = lp_res.x[:P_n]
        added_k, _ = karp_mgr.separate_exact_karp_violations(w_cont, cap_use)
        if added_k > 0:
            continue

        A_leaf_p = A_leaf_ext[:, :P_n]
        K_n = len(karp_mgr.rows)
        if K_n > 0:
            A_karp_p = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
            b_karp = cap_use - np.array(karp_mgr.base_rhs_vals, dtype=float)
        else:
            A_karp_p, b_karp = None, None

        # Zero out tiny numerical dust (< 0.15 at scale_M=2520, i.e. < 0.00006 unit charge) to prevent R bloat!
        w_clean = np.where(w_cont < 0.15, 0.0, w_cont)
        w_int = np.rint(w_clean).astype(int)
        K_mult = 1
        lok = (L_n == 0) or (np.max(lbs - (A_leaf_p @ w_int)) <= 1e-6)
        kok = (K_n == 0) or (np.max((A_karp_p @ w_int) - b_karp) <= 1e-6)

        if not (lok and kok):
            # Step 1: Compact tight-box MILP at K_mult=1 ONLY on active support `w_clean >= 0.15`!
            supp = np.where(w_cont >= 0.05)[0]
            solved_int = False
            if 0 < len(supp) <= 1200:
                A_s = A_leaf_p[:, supp] if L_n > 0 else None
                K_s = A_karp_p[:, supp] if K_n > 0 else None
                lb_s = np.maximum(0, np.floor(w_cont[supp]).astype(int) - 3)
                ub_s = np.minimum(int(max(ub_use, float(scale_M))), np.ceil(w_cont[supp]).astype(int) + 3)
                c_s = np.array([0.05 if p < B_n else float(pair_costs[p]) for p in supp], dtype=float)
                cons_s = []
                if L_n > 0:
                    cons_s.append(LinearConstraint(A_s, lbs, np.full(L_n, np.inf)))
                if K_n > 0:
                    cons_s.append(LinearConstraint(K_s, np.full(K_n, -np.inf), b_karp))
                m_res = milp(
                    c=c_s, integrality=np.ones(len(supp), dtype=int),
                    bounds=Bounds(lb_s, ub_s), constraints=cons_s,
                    options={"mip_rel_gap": 0.01, "time_limit": 5.0},
                )
                if m_res.success:
                    w_int = np.zeros(P_n, dtype=int)
                    w_int[supp] = np.rint(m_res.x).astype(int)
                    K_mult = 1
                    solved_int = True

            if not solved_int:
                # Step 2: Small rational multiplier K_mult in (2, 3, 4, 5, 6, 10, 12, 20) WITH dust filter!
                for k_try in (2, 3, 4, 5, 6, 10, 12, 20):
                    wk = np.rint(w_clean * float(k_try)).astype(int)
                    lok_k = (L_n == 0) or (np.max(lbs * float(k_try) - (A_leaf_p @ wk)) <= 1e-5)
                    kok_k = (K_n == 0) or (np.max((A_karp_p @ wk) - b_karp * float(k_try)) <= 1e-5)
                    if lok_k and kok_k:
                        w_int = wk
                        K_mult = k_try
                        solved_int = True
                        break

            if not solved_int:
                # Step 3: Exact K=10 fractional-only MILP on `supp` (still zeroing dust outside supp!)
                k_try = 10
                if 0 < len(supp) <= 2500:
                    w_sc = w_cont[supp] * float(k_try)
                    lb_s = np.maximum(0, np.floor(w_sc).astype(int) - 4)
                    ub_s = np.minimum(int(max(ub_use, float(scale_M)) * k_try), np.ceil(w_sc).astype(int) + 4)
                    A_s = A_leaf_p[:, supp] if L_n > 0 else None
                    K_s = A_karp_p[:, supp] if K_n > 0 else None
                    c_s = np.array([0.05 if p < B_n else float(pair_costs[p]) for p in supp], dtype=float)
                    cons_s = []
                    if L_n > 0:
                        cons_s.append(LinearConstraint(A_s, lbs * float(k_try), np.full(L_n, np.inf)))
                    if K_n > 0:
                        cons_s.append(LinearConstraint(K_s, np.full(K_n, -np.inf), b_karp * float(k_try)))
                    m_res = milp(
                        c=c_s, integrality=np.ones(len(supp), dtype=int),
                        bounds=Bounds(lb_s, ub_s), constraints=cons_s,
                        options={"mip_rel_gap": 0.01, "time_limit": 8.0},
                    )
                    if m_res.success:
                        w_int = np.zeros(P_n, dtype=int)
                        w_int[supp] = np.rint(m_res.x).astype(int)
                        K_mult = k_try
                        solved_int = True

            if not solved_int:
                if cap_use < cp_cap_fb or ub_use < scale_M:
                    cap_use = float(cp_cap_fb)
                    ub_use = float(scale_M)
                    continue
                return None, 1, lp_res, cap_use

        added_ki, _ = karp_mgr.separate_exact_karp_violations(w_int.astype(float) / float(K_mult), cap_use)
        if added_ki > 0:
            continue
        return w_int, K_mult, lp_res, cap_use

    return None, 1, lp_res, cap_use


def verify_and_symmetrize_pass(out_rules, active_path, work_cuts, allow_chiral, threads):
    """Run zero-trust unmodified `fast_compress_3b --mode sep`, plus S^2 mirror check and MC symmetrization!"""
    st = run_strict_zero_trust_sep(
        out_rules, active_path, work_cuts + ".strict.jsonl", threads=threads, allow_chiral=allow_chiral
    )
    if not st["strict_pass"]:
        return st, None

    scale_out, parts_out = v3b.load_rules_3b(out_rules, allow_chiral=allow_chiral)
    if not allow_chiral:
        merged = fable_adjacent_hull_merge(parts_out)
        if len(merged) < len(parts_out):
            fable_path = out_rules.replace(".txt", "_fable.txt")
            write_rules_3b(fable_path, scale_out, merged)
            st_f = run_strict_zero_trust_sep(fable_path, active_path, work_cuts + ".fable.jsonl", threads=threads)
            if st_f["strict_pass"]:
                return st_f, fable_path
        return st, out_rules

    # Chiral pass! 1) Check mirror(R) for full-S^2 Tier S2 soundness:
    mir_parts = [
        (f"{t}_m", nu, nv, w, v3b.mirror_subs_u(su), v3b.mirror_subs_v(sv))
        for t, nu, nv, w, su, sv in parts_out
    ]
    mir_path = out_rules.replace(".txt", "_mirror.txt")
    write_rules_3b(mir_path, scale_out, mir_parts)
    st_mir = run_strict_zero_trust_sep(
        mir_path, active_path, work_cuts + ".mir.jsonl", threads=threads, allow_chiral=True
    )
    st["tier_s2_mirror_pass"] = st_mir["strict_pass"]

    # 2) Convex symmetrization `R + mirror(R)` at `2 * SCALE` -> strictly mirror-closed (`chiral=0`)!
    sym_raw = []
    for idx, (t, nu, nv, w, su, sv) in enumerate(parts_out):
        msu, msv = v3b.mirror_subs_u(su), v3b.mirror_subs_v(sv)
        if su == msu and sv == msv:
            sym_raw.append((f"SYM_{idx+1}", nu, nv, 2 * int(w), su, sv))
        else:
            sym_raw.append((f"SYM_{idx+1}a", nu, nv, int(w), su, sv))
            sym_raw.append((f"SYM_{idx+1}b", nu, nv, int(w), msu, msv))
    sym_coal = fable_adjacent_hull_merge(coalesce_identical_parts(sym_raw))
    sym_path = out_rules.replace(".txt", "_sym_mc.txt")
    write_rules_3b(sym_path, 2 * scale_out, sym_coal)
    st_mc = run_strict_zero_trust_sep(
        sym_path, active_path, work_cuts + ".sym_mc.jsonl", threads=threads, allow_chiral=False
    )
    st["sym_mc_strict_pass"] = st_mc["strict_pass"]
    st["sym_mc_R"] = st_mc["parts"]
    if st_mc["strict_pass"]:
        print(
            f"*** [CONVEX SYMMETRIZATION -> TIER MC PASS!] {os.path.basename(sym_path)}: "
            f"C={st_mc['active_cfgs']} R={st_mc['parts']} chiral=0 tail_d0={st_mc['tail_d0']} ***",
            flush=True,
        )
    return st, out_rules


def run_bundle_stage(
    tag_name, seed_rules, active_path, out_rules, work_dir,
    allow_chiral=False, threads=7, max_iters=450, prox_mu=0.75,
):
    t_start = time.time()
    scale_M = 2520  # Fixed high-divisibility scale (6 * 420)
    karp_mgr = CoupledKarpManager(scale_M, base_parts=[], allow_chiral=allow_chiral)
    cand_pairs, pair_costs, pair_idx_by_key = [], [], {}
    w0_anchor, ref_by_nu, orig_M, orig_parts = load_seed_into_pairs(
        seed_rules, scale_M, allow_chiral, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr
    )
    karp_mgr.seed_base_tight_rows()

    os.makedirs(work_dir, exist_ok=True)
    work_cuts = os.path.join(work_dir, f"{tag_name}.cuts.jsonl")
    hot_words_path = work_cuts + ".hot_words.txt"
    write_rules_3b(out_rules, orig_M, orig_parts)

    mode_str = "CHIRAL-S2" if allow_chiral else "MIRROR-MC"
    print(
        f"\n=== [BUNDLE {mode_str}: {tag_name}] seed={os.path.basename(seed_rules)} "
        f"(R0={len(orig_parts)}) active={os.path.basename(active_path)} threads={threads} ===",
        flush=True,
    )

    hot_words_set = set()
    for deg_str in ("5,6,7,8", "9,10,11,12"):
        st0 = run_cached_sep_portable(
            out_rules, active_path, work_cuts, degs=deg_str, b2_cap=256, threads=threads, allow_chiral=allow_chiral
        )
        if os.path.exists(work_cuts):
            for line in open(work_cuts):
                if line.strip():
                    r = json.loads(line)
                    hot_words_set.add((r["d"], r["link"]))
        print(f"[BUNDLE SEED {deg_str}] viol={st0['violated']} ({st0['elapsed_s']}s)", flush=True)

    def flush_hot_words():
        with open(hot_words_path, "w") as fw:
            for wd, wl in sorted(hot_words_set):
                fw.write(f"{wd} {wl}\n")

    flush_hot_words()

    all_leaves = []
    seen_pts = set()
    ub_cache = {}
    lbs = []
    fmat = FastPointMatrix()
    b2_cap = 20
    cp_cap = 262 * 6     # 1572 -> tail_d0 <= 16
    cp_cap_fb = 285 * 6  # 1710 -> tail_d0 <= 19
    max_w = 260 * 6
    use_atomic_499 = False

    w_incumbent = w0_anchor.copy()
    last_hw_len = len(hot_words_set)
    stage_best_viol = 10**9
    last_w_unscaled = w0_anchor.copy()

    for it in range(1, max_iters + 1):
        cur_b2 = 5000 if stage_best_viol <= 200 else b2_cap
        if hot_words_set:
            st = run_cached_sep_portable(
                out_rules, active_path, work_cuts, words_file=hot_words_path,
                b2_cap=cur_b2, threads=threads, allow_chiral=allow_chiral,
            )
            stage = f"HOT({len(hot_words_set)}w)"
        else:
            st = {"rc": 0, "violated": 0, "elapsed_s": 0.0}
            stage = "HOT(0w)"

        if st["rc"] == 0 and st["violated"] == 0:
            st = run_cached_sep_portable(
                out_rules, active_path, work_cuts, degs="5,6,7,8",
                b2_cap=256, threads=threads, allow_chiral=allow_chiral,
            )
            stage = "D5-8"
            if st["rc"] == 0 and st["violated"] == 0:
                st = run_cached_sep_portable(
                    out_rules, active_path, work_cuts, degs="9,10,11,12,13,14,15,16,17,18,19",
                    b2_cap=256, threads=threads, allow_chiral=allow_chiral,
                )
                stage = "D9-19"
                if st["rc"] == 0 and st["violated"] == 0:
                    print(f"[BUNDLE {tag_name} it={it:03d}] Cached stages clean! Running ZERO-TRUST fast_compress_3b ...", flush=True)
                    st_v, best_path = verify_and_symmetrize_pass(
                        out_rules, active_path, work_cuts, allow_chiral, threads
                    )
                    stage = "EXACT-ALL"
                    if st_v["strict_pass"]:
                        dt_tot = round(time.time() - t_start, 2)
                        print(
                            f"\n*** [STRICT PASS: {tag_name}] mode={mode_str} C={st_v['active_cfgs']} R={st_v['parts']} "
                            f"scale={st_v['scale_M']} max_cp={st_v['max_cp']} tail_d0={st_v['tail_d0']} "
                            f"s2_mir={st_v.get('tier_s2_mirror_pass')} sym_mc={st_v.get('sym_mc_strict_pass')} ({dt_tot}s)! ***",
                            flush=True,
                        )
                        return True, best_path
                    st = st_v

        if st["rc"] not in (0, 1):
            print(f"[BUNDLE ERROR] {tag_name} rc={st['rc']} stderr={st['stderr']}", flush=True)
            return False, out_rules

        # Lemarechal Serious-Step vs Null-Step update of w_incumbent!
        if len(hot_words_set) != last_hw_len:
            last_hw_len = len(hot_words_set)
            stage_best_viol = st["violated"]
            w_incumbent = last_w_unscaled.copy()
            step_kind = "NEW-W"
        elif st["violated"] < stage_best_viol:
            stage_best_viol = st["violated"]
            w_incumbent = last_w_unscaled.copy()
            step_kind = "SERIOUS"
        else:
            step_kind = "NULL"

        raw_recs = []
        with open(work_cuts) as fc:
            for line in fc:
                if line.strip():
                    raw_recs.append(json.loads(line))
        raw_recs.sort(key=lambda r: -r.get("ub", 0))
        if len(raw_recs) > 900:
            raw_recs = raw_recs[:900]

        old_L = len(all_leaves)
        old_P = len(cand_pairs)
        new_words = 0

        for rec in raw_recs:
            wd, lstr = rec["d"], rec["link"]
            if (wd, lstr) not in hot_words_set:
                hot_words_set.add((wd, lstr))
                new_words += 1
            box = {vc: set(cls) for vc, cls in rec["vars"]}
            pt = {vc: max(cls) for vc, cls in rec["vars"]}
            pt_sig = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt.items() if v != 9)))
            if pt_sig in seen_pts:
                continue
            seen_pts.add(pt_sig)
            wentry = fmat.ensure_word(wd, lstr)
            W, lset = wentry[0], wentry[1]
            ub_euler = scale_M * (6 - wd)
            li_new = len(all_leaves)
            all_leaves.append((W, lset, pt, ub_euler))
            wentry[4].append(li_new)
            lbs.append(float(ub_euler))
            add_bundle_candidates(
                W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                scale_M, ref_by_nu, ub_cache, allow_chiral=allow_chiral, include_atomic_499=use_atomic_499,
            )

        if new_words > 0:
            flush_hot_words()

        L_n = len(all_leaves)
        P_n = len(cand_pairs)
        if L_n == old_L:
            # Scan uncapped if top-900 were already seen
            with open(work_cuts) as fc:
                for line in fc:
                    if not line.strip():
                        continue
                    rec = json.loads(line)
                    wd, lstr = rec["d"], rec["link"]
                    box = {vc: set(cls) for vc, cls in rec["vars"]}
                    pt = {vc: max(cls) for vc, cls in rec["vars"]}
                    pt_sig = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt.items() if v != 9)))
                    if pt_sig in seen_pts:
                        continue
                    seen_pts.add(pt_sig)
                    if (wd, lstr) not in hot_words_set:
                        hot_words_set.add((wd, lstr))
                        new_words += 1
                    wentry = fmat.ensure_word(wd, lstr)
                    W, lset = wentry[0], wentry[1]
                    ub_euler = scale_M * (6 - wd)
                    li_new = len(all_leaves)
                    all_leaves.append((W, lset, pt, ub_euler))
                    wentry[4].append(li_new)
                    lbs.append(float(ub_euler))
                    add_bundle_candidates(
                        W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                        scale_M, ref_by_nu, ub_cache, allow_chiral=allow_chiral, include_atomic_499=use_atomic_499,
                    )
            if new_words > 0:
                flush_hot_words()
            L_n = len(all_leaves)
            P_n = len(cand_pairs)
            if L_n == old_L:
                b2_cap = min(128, b2_cap * 2)
                continue

        t_m = time.time()
        fmat.sync(all_leaves, old_L, cand_pairs)
        dt_mat = round(time.time() - t_m, 2)

        t_lp = time.time()
        w_int, K_mult, _, cap_used = solve_proximal_bundle_lp(
            L_n, P_n, fmat.mat_rows, fmat.mat_cols, fmat.mat_vals, np.array(lbs, dtype=float),
            pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M,
            w0_anchor=w0_anchor, w_incumbent=w_incumbent, base_pen=4.0, prox_mu=prox_mu,
        )
        if w_int is None and not use_atomic_499:
            print(f"[BUNDLE ESCALATE] {tag_name} it={it}: escalating to max_vc=499 3-ball atoms!", flush=True)
            use_atomic_499 = True
            for W_e, _, pt_e, _ in all_leaves:
                pt_b = {vc: {v} for vc, v in pt_e.items()}
                add_bundle_candidates(
                    W_e, pt_b, pt_e, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                    scale_M, ref_by_nu, ub_cache, allow_chiral=allow_chiral, include_atomic_499=True,
                )
            P_n = len(cand_pairs)
            fmat.sync(all_leaves, L_n, cand_pairs)
            w_int, K_mult, _, cap_used = solve_proximal_bundle_lp(
                L_n, P_n, fmat.mat_rows, fmat.mat_cols, fmat.mat_vals, np.array(lbs, dtype=float),
                pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M,
                w0_anchor=w0_anchor, w_incumbent=w_incumbent, base_pen=4.0, prox_mu=prox_mu,
            )

        dt_lp = round(time.time() - t_lp, 2)
        if w_int is None:
            print(f"[BUNDLE INFEASIBLE] {tag_name} at iter {it} (L={L_n}, P={P_n})", flush=True)
            return False, out_rules

        last_w_unscaled = w_int.astype(float) / float(K_mult)
        new_parts = []
        n_act = 0
        for pid, wt in enumerate(w_int):
            if wt > 0:
                n_act += 1
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    new_parts.append((tag, nu, nv, int(sgn * wt), su, sv))
        write_rules_3b(out_rules, scale_M * K_mult, new_parts)
        print(
            f"[PB {tag_name} it={it:03d} {stage:10s} {step_kind:7s}] viol={st['violated']:5d} (best={stage_best_viol:5d}) {st['deg_viol']} | "
            f"+pts={L_n-old_L:4d} (tot={L_n:5d}) +pairs={P_n-old_P:4d} (tot={P_n:6d}) | "
            f"act={n_act:4d} R={len(new_parts):4d} (S={scale_M*K_mult}) | "
            f"sep={st['elapsed_s']:.2f}s mat={dt_mat:.2f}s lp={dt_lp:.2f}s",
            flush=True,
        )
    return False, out_rules


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["ladder_mc", "sniper_chiral", "ladder_chiral", "finish_endgame"], required=True)
    parser.add_argument("--threads", type=int, default=7)
    parser.add_argument("--max-iters", type=int, default=600)
    parser.add_argument("--prox-mu", type=float, default=0.75)
    args = parser.parse_args()

    out_dir = os.path.join(PATHS["EXP_DIR"], "out")
    work_dir = os.path.join(PATHS["EXP_DIR"], f"work_{args.mode}")
    os.makedirs(out_dir, exist_ok=True)

    sub_d = PATHS["SUB_DIR"]
    cand_d = os.path.join(PATHS["PURE_DIR"], "candidates")

    if args.mode in ("ladder_mc", "ladder_chiral"):
        allow_ch = (args.mode == "ladder_chiral")
        pf = "ch" if allow_ch else "mc"
        rungs = [
            (f"c586_drop1_{pf}", f"{sub_d}/active_586_drop593.txt"),
            (f"c585_drop2_{pf}", f"{sub_d}/active_585_drop593_627.txt"),
            (f"c584_drop3_{pf}", PATHS["ACTIVE_584_DROP3"]),
            (f"c584_sk2457_{pf}", PATHS["ACTIVE_584_SK2457"]),
            (f"c583_{pf}", f"{cand_d}/cand_583.txt"),
            (f"c578_{pf}", f"{cand_d}/cand_578.txt"),
            (f"c573_{pf}", PATHS["ACTIVE_573"]),
            (f"c568_{pf}", PATHS["ACTIVE_568"]),
        ]
        cur_seed = PATHS["BASE_MC_259"]
        for tag, act_p in rungs:
            if not os.path.exists(act_p):
                continue
            out_r = os.path.join(out_dir, f"rules_pb_{tag}.txt")
            ok, best_p = run_bundle_stage(
                tag, cur_seed, act_p, out_r, work_dir,
                allow_chiral=allow_ch, threads=args.threads, max_iters=args.max_iters, prox_mu=args.prox_mu,
            )
            if ok:
                cur_seed = best_p
    elif args.mode == "finish_endgame":
        # Resume directly from the 1-word (viol=20) C=585 MC checkpoint and 2-word (viol=40) C=584 Chiral checkpoint!
        ck_585 = os.path.join(out_dir, "rules_pb_c585_drop2_mc.txt")
        if os.path.exists(ck_585):
            out_585 = os.path.join(out_dir, "rules_pb_c585_finished_mc.txt")
            ok_585, best_585 = run_bundle_stage(
                "c585_finish_mc", ck_585, f"{sub_d}/active_585_drop593_627.txt",
                out_585, work_dir, allow_chiral=False, threads=args.threads,
                max_iters=args.max_iters, prox_mu=args.prox_mu,
            )
            if ok_585:
                out_584d = os.path.join(out_dir, "rules_pb_c584_from585_mc.txt")
                run_bundle_stage(
                    "c584_from585_mc", best_585, PATHS["ACTIVE_584_DROP3"],
                    out_584d, work_dir, allow_chiral=False, threads=args.threads,
                    max_iters=args.max_iters, prox_mu=args.prox_mu,
                )
        ck_584_ch = os.path.join(out_dir, "rules_pb_c584_sk2457_sniper_ch.txt")
        if os.path.exists(ck_584_ch):
            out_584c = os.path.join(out_dir, "rules_pb_c584_sk2457_finished_ch.txt")
            ok_584c, best_584c = run_bundle_stage(
                "c584_sk2457_finish_ch", ck_584_ch, PATHS["ACTIVE_584_SK2457"],
                out_584c, work_dir, allow_chiral=True, threads=args.threads,
                max_iters=args.max_iters, prox_mu=args.prox_mu,
            )
            seed_573 = best_584c if ok_584c else ck_584_ch
            out_573c = os.path.join(out_dir, "rules_pb_c573_from584_ch.txt")
            run_bundle_stage(
                "c573_from584_ch", seed_573, PATHS["ACTIVE_573"],
                out_573c, work_dir, allow_chiral=True, threads=args.threads,
                max_iters=args.max_iters, prox_mu=args.prox_mu,
            )
    else:
        # Direct Chiral Deep Sniper on C=584 (sk2457) -> C=573 -> C=568
        rungs = [
            ("c584_sk2457_sniper_ch", PATHS["ACTIVE_584_SK2457"]),
            ("c573_sniper_ch", PATHS["ACTIVE_573"]),
            ("c568_sniper_ch", PATHS["ACTIVE_568"]),
        ]
        cur_seed = PATHS["BASE_MC_259"]
        for tag, act_p in rungs:
            out_r = os.path.join(out_dir, f"rules_pb_{tag}.txt")
            ok, best_p = run_bundle_stage(
                tag, cur_seed, act_p, out_r, work_dir,
                allow_chiral=True, threads=args.threads, max_iters=args.max_iters, prox_mu=args.prox_mu,
            )
            if ok:
                cur_seed = best_p


if __name__ == "__main__":
    main()
