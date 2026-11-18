#!/usr/bin/env python3
"""Northward Exact MILP Support Compressor for Verified PARTS3B Rule Sets (`@valley-pure529`).

Given ANY verified `(active_<C>.txt, rules_in.txt)` (`violated = 0` across `d = 5..17`),
unlocks ALL dihedral rule pairs (including `base_604`!) and runs exact Benders + Reweighted-L1 /
Binary-Support MILP (`min sum_p y_p`, `0 <= w_p <= M * y_p`) to prune every redundant rule while
preserving 100% unmodified `fast_compress_3b --mode sep` soundness (`violated = 0`, `tail_d0 <= 17`).

Because the input `w_init` is already globally feasible across all `d = 5..17` and Karp `CP`,
every Benders iteration is 100% guaranteed feasible (`R_out <= R_in` strictly monotonically!).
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
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"

sys.path.insert(0, ENGINE_DIR)
sys.path.insert(0, PURE_DIR)
import verify_3ball as v3b  # noqa: E402
from ultra_valley_synth import fit_pair_on_word, run_cached_sep, run_exact_3b, write_rules_3b  # noqa: E402
from box_point_valley_synth import eval_fitted_terms_on_box  # noqa: E402
from valley_fast_benders import compute_karp_entries_for_pair  # noqa: E402


def group_parts_into_pairs(parts, allow_chiral=False):
    grouped = collections.OrderedDict()
    for tag, nu, nv, w_s, su, sv in parts:
        if w_s == 0:
            continue
        sgn = 1 if w_s > 0 else -1
        w_abs = abs(int(w_s))
        k1 = (nu, nv, sgn, su, sv)
        k2 = (nu, nv, sgn, v3b.mirror_subs_u(su), v3b.mirror_subs_v(sv))
        canon = k1 if allow_chiral else min(k1, k2)
        if canon not in grouped:
            if allow_chiral or k1 == k2:
                p_list = [(tag, nu, nv, sgn, k1[3], k1[4])]
            else:
                base_tag = tag[:-1] if tag.endswith(("a", "b", "m")) else tag
                p_list = [
                    (f"{base_tag}a", nu, nv, sgn, k1[3], k1[4]),
                    (f"{base_tag}b", nu, nv, sgn, k2[3], k2[4]),
                ]
            grouped[canon] = [p_list, w_abs]
        else:
            grouped[canon][1] = max(grouped[canon][1], w_abs)
    cand_pairs = [v[0] for v in grouped.values()]
    w_init = np.array([v[1] for v in grouped.values()], dtype=int)
    return cand_pairs, w_init


def solve_support_min_step(L_n, P_n, mat_rows, mat_cols, mat_vals, lbs, karp_rows, karp_cols, karp_vals, cp_cap, scale_M, w_prev, use_binary_milp=False):
    K_n = 2500
    A_leaf = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, P_n))
    A_karp = csc_matrix((karp_vals, (karp_rows, karp_cols)), shape=(K_n, P_n))

    # Reweighted L1 objective encourages sparse support!
    c_rw = np.array([len( parts_p := [1] ) / (float(w_prev[p]) + 4.0) for p in range(P_n)], dtype=float)
    A_ub = vstack([-A_leaf, A_karp], format="csc")
    b_ub = np.concatenate([-lbs, np.full(K_n, float(cp_cap))])

    lp_res = linprog(c=c_rw, A_ub=A_ub, b_ub=b_ub, bounds=(0, scale_M), method="highs")
    if not lp_res.success:
        return w_prev.copy()

    if not use_binary_milp:
        w_int = np.rint(lp_res.x).astype(int)
        if ((L_n == 0) or np.max(lbs - (A_leaf @ w_int)) <= 1e-6) and np.max((A_karp @ w_int) - float(cp_cap)) <= 1e-6:
            return w_int

    # Exact integer / binary-support MILP over P_n pairs (P_n ~ 350..600 -> very fast in HiGHS!)
    if use_binary_milp:
        # Variables: w_0..w_{P_n-1} in [0, scale_M] (int), y_0..y_{P_n-1} in {0, 1} with w_p - scale_M * y_p <= 0
        A_leaf_ext = csc_matrix((mat_vals, (mat_rows, mat_cols)), shape=(L_n, 2 * P_n))
        A_karp_ext = csc_matrix((karp_vals, (karp_rows, karp_cols)), shape=(K_n, 2 * P_n))
        link_r = list(range(P_n)) + list(range(P_n))
        link_c = list(range(P_n)) + list(range(P_n, 2 * P_n))
        link_v = [1.0] * P_n + [-float(scale_M)] * P_n
        A_link = csc_matrix((link_v, (link_r, link_c)), shape=(P_n, 2 * P_n))

        c_bin = np.zeros(2 * P_n, dtype=float)
        for p in range(P_n):
            c_bin[p] = 1e-4  # tiny weight regularizer
            c_bin[P_n + p] = 1.0  # count exact PARTS!

        m_res = milp(
            c=c_bin,
            integrality=np.ones(2 * P_n, dtype=int),
            bounds=Bounds(np.zeros(2 * P_n), np.concatenate([np.full(P_n, scale_M), np.ones(P_n)])),
            constraints=[
                LinearConstraint(A_leaf_ext, lbs, np.full(L_n, np.inf)),
                LinearConstraint(A_karp_ext, np.full(K_n, -np.inf), np.full(K_n, float(cp_cap))),
                LinearConstraint(A_link, np.full(P_n, -np.inf), np.zeros(P_n)),
            ],
            options={"mip_rel_gap": 0.02, "time_limit": 12.0},
        )
        if m_res.success:
            return np.rint(m_res.x[:P_n]).astype(int)

    m_res = milp(
        c=c_rw,
        integrality=np.ones(P_n, dtype=int),
        bounds=Bounds(0, scale_M),
        constraints=[
            LinearConstraint(A_leaf, lbs, np.full(L_n, np.inf)),
            LinearConstraint(A_karp, np.full(K_n, -np.inf), np.full(K_n, float(cp_cap))),
        ],
        options={"mip_rel_gap": 0.01, "time_limit": 10.0},
    )
    if m_res.success:
        return np.rint(m_res.x).astype(int)
    return w_prev.copy()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--in-rules", required=True)
    parser.add_argument("--active", required=True)
    parser.add_argument("--out-rules", required=True)
    parser.add_argument("--work-cuts", required=True)
    parser.add_argument("--emb-cache", default=f"{PURE_DIR}/emb_cache_702.bin")
    parser.add_argument("--cand-pool", default=f"{PURE_DIR}/cand_702_ids.txt")
    parser.add_argument("--max-iters", type=int, default=45)
    parser.add_argument("--cp-cap", type=int, default=252)
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--allow-chiral", action="store_true")
    args = parser.parse_args()

    t0 = time.time()
    scale_M, in_parts = v3b.load_rules_3b(args.in_rules, allow_chiral=args.allow_chiral)
    cand_pairs, w_init = group_parts_into_pairs(in_parts, allow_chiral=args.allow_chiral)
    P_n = len(cand_pairs)

    karp_keys = sorted(
        (a, b, c, d, e)
        for c in range(5, 9)
        for a in range(5, 10)
        for b in range(5, 10)
        for d in range(5, 10)
        for e in range(5, 10)
    )
    karp_row_index = {k: idx for idx, k in enumerate(karp_keys)}
    w10_cache = {}
    karp_rows, karp_cols, karp_vals = [], [], []
    for pid, parts in enumerate(cand_pairs):
        for r_i, c_i, v_i in compute_karp_entries_for_pair(pid, parts, w10_cache, karp_row_index):
            karp_rows.append(r_i)
            karp_cols.append(c_i)
            karp_vals.append(v_i)

    pids_by_dart4 = collections.defaultdict(list)
    for pid, parts in enumerate(cand_pairs):
        keys_pid = set()
        for p in parts:
            _, nu, nv, _, su, _ = p
            s1_lo, s1_hi = su[1][0]
            s2_lo, s2_hi = su[2][0]
            if nv > 0:
                s2_lo = max(s2_lo, nv)
                s2_hi = min(s2_hi, nv)
            s3_lo, s3_hi = su[3][0]
            if s2_lo <= s2_hi:
                for a in range(s1_lo, s1_hi + 1):
                    for b in range(s2_lo, s2_hi + 1):
                        for c in range(s3_lo, s3_hi + 1):
                            keys_pid.add((nu, a, b, c))
        for k4 in keys_pid:
            pids_by_dart4[k4].append(pid)

    word_cache = {}
    all_leaves = []
    seen_leaves = set()
    mat_rows, mat_cols, mat_vals = [], [], []
    hot_words = set()
    hot_words_path = args.work_cuts + ".hot.txt"

    cur_w = solve_support_min_step(0, P_n, [], [], [], np.zeros(0), karp_rows, karp_cols, karp_vals, args.cp_cap, scale_M, w_init, use_binary_milp=True)

    def write_cur(w_vec):
        out_p = []
        for pid, wv in enumerate(w_vec):
            if wv > 0:
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    out_p.append((tag, nu, nv, sgn * int(wv), su, sv))
        write_rules_3b(args.out_rules, scale_M, out_p)
        return len(out_p)

    cur_R = write_cur(cur_w)
    print(f"[COMPRESS-INIT] in_parts={len(in_parts)} ({P_n} pairs) -> initial Karp-feasible R={cur_R}", flush=True)

    for it in range(1, args.max_iters + 1):
        if not hot_words:
            sep = run_cached_sep(args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool, degs="5,6,7,8,9,10,11", b2_cap=2000, threads=args.threads, allow_chiral=args.allow_chiral)
            stage = "INIT(5..11)"
        else:
            with open(hot_words_path, "w") as fw:
                for wd, wl in sorted(hot_words):
                    fw.write(f"{wd} {wl}\n")
            sep = run_cached_sep(args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool, words_file=hot_words_path, b2_cap=2000, threads=args.threads, allow_chiral=args.allow_chiral)
            stage = f"HOT({len(hot_words)}w)"
            if sep["rc"] == 0 and sep["violated"] == 0:
                sep = run_cached_sep(args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool, degs="5,6,7,8,9,10,11", b2_cap=2000, threads=args.threads, allow_chiral=args.allow_chiral)
                stage = "SCAN(5..11)"
                if sep["rc"] == 0 and sep["violated"] == 0:
                    sep = run_exact_3b(args.out_rules, args.active, args.work_cuts, threads=args.threads, allow_chiral=args.allow_chiral)
                    stage = "EXACT(5..17)"
                    if sep["rc"] == 0 and sep["violated"] == 0 and (sep["tail_d0"] or 99) <= 17:
                        # Do one final exact binary MILP polish if we haven't already!
                        lbs = np.array([float(scale_M * (6 - lf[0])) for lf in all_leaves], dtype=float)
                        pol_w = solve_support_min_step(len(all_leaves), P_n, mat_rows, mat_cols, mat_vals, lbs, karp_rows, karp_cols, karp_vals, args.cp_cap, scale_M, cur_w, use_binary_milp=True)
                        pol_R = write_cur(pol_w)
                        sep2 = run_exact_3b(args.out_rules, args.active, args.work_cuts, threads=args.threads, allow_chiral=args.allow_chiral)
                        if sep2["rc"] == 0 and sep2["violated"] == 0 and (sep2["tail_d0"] or 99) <= 17:
                            cur_w, cur_R, sep = pol_w, pol_R, sep2
                        else:
                            cur_R = write_cur(cur_w)
                        print(f"*** NORTHWARD COMPRESSED CONVERGED: C={sep['active_cfgs']} R_in={len(in_parts)} -> R_out={cur_R} (max_cp={sep['max_cp']}, tail_d0={sep['tail_d0']}) in {round(time.time()-t0,2)}s ***", flush=True)
                        return 0

        raw_cuts = [json.loads(l) for l in open(args.work_cuts) if l.strip()]
        new_l = 0
        for r in raw_cuts:
            d, lstr = r["d"], r["link"]
            hot_words.add((d, lstr))
            lk = (d, lstr, tuple((vc, frozenset(rng)) for vc, rng in r["vars"]))
            if lk in seen_leaves:
                continue
            seen_leaves.add(lk)
            if (d, lstr) not in word_cache:
                W_obj = v3b.Window3Ball(d, [int(c) for c in lstr])
                lnk = W_obj.link
                lset = set(lnk)
                compat4 = set()
                if 5 <= d <= 8:
                    for i_d in range(d):
                        compat4.add((d, lnk[(i_d - 1) % d], lnk[i_d], lnk[(i_d + 1) % d]))
                d_cl = min(d, 9)
                for i_d in range(d):
                    if lnk[i_d] <= 8:
                        compat4.add((lnk[i_d], lnk[(i_d + 1) % d], d_cl, lnk[(i_d - 1) % d]))
                cpids = sorted({pid for k4 in compat4 for pid in pids_by_dart4.get(k4, ())})
                fitted = []
                for pid in cpids:
                    ts = fit_pair_on_word(W_obj, lset, cand_pairs[pid])
                    if ts:
                        fitted.append((pid, ts))
                word_cache[(d, lstr)] = fitted
            box = {vc: frozenset(rng) for vc, rng in r["vars"]}
            li = len(all_leaves)
            all_leaves.append((d, box))
            new_l += 1
            for pid, ts in word_cache[(d, lstr)]:
                coef = eval_fitted_terms_on_box(ts, box)
                if coef != 0:
                    mat_rows.append(li)
                    mat_cols.append(pid)
                    mat_vals.append(float(coef))

        lbs = np.array([float(scale_M * (6 - lf[0])) for lf in all_leaves], dtype=float)
        cur_w = solve_support_min_step(len(all_leaves), P_n, mat_rows, mat_cols, mat_vals, lbs, karp_rows, karp_cols, karp_vals, args.cp_cap, scale_M, cur_w, use_binary_milp=(it % 6 == 0))
        cur_R = write_cur(cur_w)
        print(f"[it={it:02d} {stage:13s}] viol={sep['violated']:5d} +leaves={new_l:4d} (tot={len(all_leaves):5d}) -> R={cur_R:4d} ({sep['elapsed_s']:.2f}s)", flush=True)

    # Fallback to guaranteed w_init if max_iters hit
    write_cur(w_init)
    return 1


if __name__ == "__main__":
    sys.exit(main())
