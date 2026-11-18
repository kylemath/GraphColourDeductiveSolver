#!/usr/bin/env python3
"""Track A — Surgical C=584 Sniper (`drop3` -> `sk2457`) with Kirchhoff Two-Hop Spokes & Sparse Simplex.

Seeds from verified `tier_mc_hull_c587_259.txt` (0 violations on d=5..8, 11..17; only 67 leaves on drop3),
prioritizes zero-net-spoke two-hop pairs (`P_ret + P_push`) whenever a spoke lacks guaranteed negative slack,
and applies Reweighted-L1 Simplex regularization to keep R compact.
"""
import argparse
import collections
import json
import os
import sys
import time
import numpy as np

from exp_common import (
    PATHS,
    CoupledKarpManager,
    FastPointMatrix,
    compute_base_ub_at_pt,
    extract_b2_299_subs,
    extract_closed_b2_subs,
    extract_nv0_subs,
    register_coupled_twohop_pair,
    register_single_pair,
    run_cached_sep_portable,
    run_strict_zero_trust_sep,
    score_spoke_cost,
    solve_sparse_simplex_master,
    suffix9_set,
    v3b,
    write_rules_3b,
)


def add_surgical_candidates(
    W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
    scale_M, base_by_nu, ub_cache, allow_chiral=False,
):
    d = W.d
    added = 0
    suf_box = {vc: suffix9_set(cls) for vc, cls in box.items()}
    pt_box = {vc: {v} for vc, v in pt.items()}
    reg_s = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral, "TA")
    reg_th = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral, "TA2H")

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            sp_cost_suf = score_spoke_cost(W, i, suf_box, scale_M, base_by_nu, ub_cache)
            sp_cost_box = score_spoke_cost(W, i, box, scale_M, base_by_nu, ub_cache)
            hj1234 = {1, 2, 3, 4 % L}

            su_rot_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set={2, 3})
            su_rot_box = extract_nv0_subs(W, 1 + i, (L - 2) % L, box, sp_j_filter=None, hat_j_set={2, 3})
            su_adj_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set=hj1234)
            su_rot_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set={2, 3})
            su_b2_suf = extract_b2_299_subs(W, 1 + i, (L - 2) % L, suf_box, keep_fans=True)

            # 1) Kirchhoff-conserved Two-Hop Pairs (zero net charge on intermediate spoke w_i!)
            for base_c, su_cand in (
                (0.04, su_rot_suf),
                (0.05, su_adj_suf),
                (0.06, su_b2_suf),
                (0.35, su_rot_pt),
            ):
                for delta in range(1, L):
                    sink_lo, sink_hi = su_cand[(2 + delta) % L][0]
                    if sink_hi <= 8:
                        # Prefer routing into lower-degree / pocket sinks
                        sink_pen = 0.02 * max(0, sink_hi - 5)
                        added += register_coupled_twohop_pair(L, su_cand, delta, base_c + sink_pen, *reg_th)

            # 2) Standalone spoke retention ONLY cheap if spoke w_i is proven safe (sp_cost <= 0.40);
            #    otherwise penalize heavily so LP strongly prefers zero-net-spoke two-hop routing!
            pen_suf = sp_cost_suf if sp_cost_suf <= 0.42 else (4.0 + sp_cost_suf)
            pen_box = sp_cost_box if sp_cost_box <= 0.42 else (4.0 + sp_cost_box)
            added += register_single_pair(L, 0, -1, su_rot_suf, (), pen_suf, *reg_s)
            added += register_single_pair(L, 0, -1, su_rot_box, (), pen_box, *reg_s)
            added += register_single_pair(L, 0, -1, su_adj_suf, (), pen_suf + 0.03, *reg_s)
            added += register_single_pair(L, 0, -1, su_rot_pt, (), pen_suf + 0.85, *reg_s)
    else:
        for i in range(d):
            L = W.link[i]
            if L == 9:
                p_cost = 0.22 if d >= 6 else 0.38
                hj1234 = {1, 2, 3, 4 % d}
                su_9_adj = extract_nv0_subs(W, 0, (i - 2) % d, suf_box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_pt = extract_nv0_subs(W, 0, (i - 2) % d, pt_box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_h23 = extract_nv0_subs(W, 0, (i - 2) % d, suf_box, sp_j_filter=None, hat_j_set={2, 3})
                added += register_single_pair(d, 0, 1, su_9_adj, (), p_cost, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_h23, (), p_cost + 0.05, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_pt, (), p_cost + 0.75, *reg_s)
            else:
                sp_cost = score_spoke_cost(W, i, suf_box, scale_M, base_by_nu, ub_cache)
                su_cs = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=True)
                sv_cs = extract_closed_b2_subs(W, 1 + i, 0, suf_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cs, sv_cs, sp_cost, *reg_s)

                su_cnf = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=False)
                sv_cnf = extract_closed_b2_subs(W, 1 + i, 0, suf_box, is_u_side=False, keep_fans=False)
                added += register_single_pair(d, L, 1, su_cnf, sv_cnf, sp_cost + 0.03, *reg_s)

                su_cp = extract_closed_b2_subs(W, 0, (i - 2) % d, pt_box, is_u_side=True, keep_fans=True)
                sv_cp = extract_closed_b2_subs(W, 1 + i, 0, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cp, sv_cp, sp_cost + 0.75, *reg_s)

                su_ics = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, suf_box, is_u_side=True, keep_fans=True)
                sv_ics = extract_closed_b2_subs(W, 0, i, suf_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_ics, sv_ics, sp_cost + 0.05, *reg_s)

                su_icp = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, pt_box, is_u_side=True, keep_fans=True)
                sv_icp = extract_closed_b2_subs(W, 0, i, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_icp, sv_icp, sp_cost + 0.80, *reg_s)

                su_299 = extract_b2_299_subs(W, 0, (i - 2) % d, suf_box, keep_fans=True)
                sv_299 = extract_b2_299_subs(W, 1 + i, 0, suf_box, keep_fans=True)
                added += register_single_pair(d, L, 1, su_299, sv_299, sp_cost + 0.90, *reg_s)
    return added


def solve_target(tag_name, base_rules_path, active_path, out_rules, work_dir, threads=6, max_iters=90, b2_cap=16):
    t_start = time.time()
    scale_M = 420
    orig_M, orig_parts = v3b.load_rules_3b(base_rules_path, allow_chiral=False)
    mult = scale_M // orig_M
    base_parts = [(tag, nu, nv, w * mult, su, sv) for tag, nu, nv, w, su, sv in orig_parts]
    base_by_nu = collections.defaultdict(list)
    for p in base_parts:
        base_by_nu[p[1]].append(p)

    cp_cap = 252
    cp_cap_fb = 271  # tail_d0 <= 17 (100% verified by fast_compress_3b d=5..17)
    max_w = 210

    karp_mgr = CoupledKarpManager(scale_M, base_parts, allow_chiral=False)
    os.makedirs(work_dir, exist_ok=True)
    work_cuts = os.path.join(work_dir, f"{tag_name}.cuts.jsonl")
    hot_words_path = work_cuts + ".hot_words.txt"

    write_rules_3b(out_rules, scale_M, base_parts)
    print(f"\n=== [TRACK A: {tag_name}] base={os.path.basename(base_rules_path)} (R={len(base_parts)}) active={os.path.basename(active_path)} ===", flush=True)

    # Seed hot words using exact d=9..14 scan (fast ~8s on tier_mc_hull_c587_259!)
    st0 = run_cached_sep_portable(
        out_rules, active_path, work_cuts, degs="9,10,11,12", b2_cap=b2_cap, threads=threads
    )
    hot_words_set = set()
    if os.path.exists(work_cuts):
        for line in open(work_cuts):
            if line.strip():
                r = json.loads(line)
                hot_words_set.add((r["d"], r["link"]))
    print(f"[TRACK A SEED] d=9..12 violated={st0['violated']} hot_words={len(hot_words_set)} ({st0['elapsed_s']}s)", flush=True)

    def flush_hot_words():
        with open(hot_words_path, "w") as fw:
            for wd, wl in sorted(hot_words_set):
                fw.write(f"{wd} {wl}\n")

    flush_hot_words()

    all_leaves = []
    seen_pts = set()
    cand_pairs = []
    pair_costs = []
    pair_idx_by_key = {}
    ub_cache = {}
    w_terms_cache = {}
    lbs = []
    w_prev = None
    fmat = FastPointMatrix()

    for it in range(1, max_iters + 1):
        if hot_words_set:
            st = run_cached_sep_portable(
                out_rules, active_path, work_cuts, words_file=hot_words_path, b2_cap=b2_cap, threads=threads
            )
            stage = f"HOT({len(hot_words_set)}w)"
        else:
            st = {"rc": 0, "violated": 0, "elapsed_s": 0.0}
            stage = "HOT(0w)"

        if st["rc"] == 0 and st["violated"] == 0:
            st = run_cached_sep_portable(
                out_rules, active_path, work_cuts, degs="5,6,7,8", b2_cap=b2_cap, threads=threads
            )
            stage = "D5-8"
            if st["rc"] == 0 and st["violated"] == 0:
                st = run_cached_sep_portable(
                    out_rules, active_path, work_cuts, degs="9,10,11,12,13,14,15,16,17", b2_cap=b2_cap, threads=threads
                )
                stage = "D9-17"
                if st["rc"] == 0 and st["violated"] == 0:
                    print(f"[TRACK A Iter {it:02d}] Cached stages clean! Running UNMODIFIED fast_compress_3b --mode sep ...", flush=True)
                    st = run_strict_zero_trust_sep(out_rules, active_path, work_cuts, threads=threads)
                    stage = "EXACT-ALL"
                    if st["strict_pass"]:
                        dt_tot = round(time.time() - t_start, 2)
                        print(
                            f"\n*** [TRACK A STRICT PASS: {tag_name}] C={st['active_cfgs']} R={st['parts']} "
                            f"max_cp={st['max_cp']} tail_d0={st['tail_d0']} in {dt_tot}s! ***",
                            flush=True,
                        )
                        return True, out_rules

        if st["rc"] not in (0, 1):
            print(f"[TRACK A ERROR] rc={st['rc']} stderr={st['stderr']}", flush=True)
            return False, out_rules

        raw_recs = []
        with open(work_cuts) as fc:
            for line in fc:
                if line.strip():
                    raw_recs.append(json.loads(line))
        # Sort worst UB first and cap per-iter intake so D5-8 never floods the LP in one shot
        raw_recs.sort(key=lambda r: -r.get("ub", 0))
        if len(raw_recs) > 800:
            raw_recs = raw_recs[:800]

        old_L = len(all_leaves)
        old_P = len(cand_pairs)
        new_words = 0

        for rec in raw_recs:
            wd, lstr = rec["d"], rec["link"]
            if (wd, lstr) not in hot_words_set:
                hot_words_set.add((wd, lstr))
                new_words += 1
            box = {vc: set(cls) for vc, cls in rec["vars"]}
            pt = {vc: (cls[0] if len(cls) == 1 else 9) for vc, cls in rec["vars"]}
            pt_sig = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt.items() if v != 9)))
            if pt_sig in seen_pts:
                continue
            seen_pts.add(pt_sig)
            wentry = fmat.ensure_word(wd, lstr)
            W, lset = wentry[0], wentry[1]
            ub_base = compute_base_ub_at_pt(W, pt, scale_M, base_by_nu, w_terms_cache)
            li_new = len(all_leaves)
            all_leaves.append((W, lset, pt, ub_base))
            wentry[4].append(li_new)
            lbs.append(float(ub_base))
            add_surgical_candidates(
                W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                scale_M, base_by_nu, ub_cache, allow_chiral=False,
            )

        if new_words > 0:
            flush_hot_words()

        L_n = len(all_leaves)
        P_n = len(cand_pairs)
        if L_n == old_L:
            # All capped top-800 were already seen; scan uncapped from file
            with open(work_cuts) as fc:
                for line in fc:
                    if not line.strip():
                        continue
                    rec = json.loads(line)
                    wd, lstr = rec["d"], rec["link"]
                    box = {vc: set(cls) for vc, cls in rec["vars"]}
                    pt = {vc: (cls[0] if len(cls) == 1 else 9) for vc, cls in rec["vars"]}
                    pt_sig = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt.items() if v != 9)))
                    if pt_sig in seen_pts:
                        continue
                    seen_pts.add(pt_sig)
                    if (wd, lstr) not in hot_words_set:
                        hot_words_set.add((wd, lstr))
                        new_words += 1
                    wentry = fmat.ensure_word(wd, lstr)
                    W, lset = wentry[0], wentry[1]
                    ub_base = compute_base_ub_at_pt(W, pt, scale_M, base_by_nu, w_terms_cache)
                    li_new = len(all_leaves)
                    all_leaves.append((W, lset, pt, ub_base))
                    wentry[4].append(li_new)
                    lbs.append(float(ub_base))
                    add_surgical_candidates(
                        W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                        scale_M, base_by_nu, ub_cache, allow_chiral=False,
                    )
            if new_words > 0:
                flush_hot_words()
            L_n = len(all_leaves)
            P_n = len(cand_pairs)
            if L_n == old_L:
                print(f"[TRACK A WARN] 0 new point witnesses at iter {it}; raising b2_cap {b2_cap} -> {b2_cap*2}", flush=True)
                b2_cap = min(128, b2_cap * 2)
                continue

        t_m = time.time()
        fmat.sync(all_leaves, old_L, cand_pairs)
        dt_mat = round(time.time() - t_m, 2)

        t_lp = time.time()
        tau = 0.0  # Stationary Dual Simplex objective prevents basis oscillation!
        w_int, _, cap_used = solve_sparse_simplex_master(
            L_n, P_n, fmat.mat_rows, fmat.mat_cols, fmat.mat_vals, np.array(lbs, dtype=float),
            pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M, w_prev=w_prev, rw_l1_tau=tau,
        )
        dt_lp = round(time.time() - t_lp, 2)
        if w_int is None:
            print(f"[TRACK A INFEASIBLE] {tag_name} at iter {it} (L={L_n}, P={P_n})", flush=True)
            return False, out_rules

        w_prev = w_int
        new_parts = list(base_parts)
        n_act = 0
        for pid, wt in enumerate(w_int):
            if wt > 0:
                n_act += 1
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    new_parts.append((tag, nu, nv, int(sgn * wt), su, sv))
        write_rules_3b(out_rules, scale_M, new_parts)
        print(
            f"[TA {tag_name} it={it:02d} {stage:10s}] viol={st['violated']:5d} {st['deg_viol']} | "
            f"+pts={L_n-old_L:4d} (tot={L_n:5d}) +pairs={P_n-old_P:4d} (tot={P_n:5d}) | "
            f"act={n_act:4d} R={len(new_parts):4d} (cap={int(cap_used)}) | "
            f"sep={st['elapsed_s']:.2f}s mat={dt_mat:.2f}s lp={dt_lp:.2f}s",
            flush=True,
        )
    return False, out_rules


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--max-iters", type=int, default=600)
    args = parser.parse_args()

    out_dir = os.path.join(PATHS["EXP_DIR"], "out")
    work_dir = os.path.join(PATHS["EXP_DIR"], "work_a")
    os.makedirs(out_dir, exist_ok=True)

    # Stage A1: C=584 drop3 from tier_mc_hull_c587_259
    out_drop3 = os.path.join(out_dir, "rules_ta_c584_drop3.txt")
    ok1, _ = solve_target(
        "c584_drop3", PATHS["BASE_MC_259"], PATHS["ACTIVE_584_DROP3"],
        out_drop3, work_dir, threads=args.threads, max_iters=args.max_iters,
    )

    # Stage A2: C=584 sk2457 (seeded from drop3 pass if ok1 else BASE_MC_259)
    seed2 = out_drop3 if ok1 else PATHS["BASE_MC_259"]
    out_sk = os.path.join(out_dir, "rules_ta_c584_sk2457.txt")
    solve_target(
        "c584_sk2457", seed2, PATHS["ACTIVE_584_SK2457"],
        out_sk, work_dir, threads=args.threads, max_iters=args.max_iters,
    )


if __name__ == "__main__":
    main()
