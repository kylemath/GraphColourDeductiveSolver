#!/usr/bin/env python3
"""Track C — Karp-Decoupled Exact Point-Split Sniper (`cp_cap=271..292`, `tail_d0 <= 17..20`).

Directly implements Intervention #3 of `todays_solver_surface_report.tex`:
  - Decouples degree-9 / degree-10 hubs from the restrictive `cp_cap=252` (`tail_d0=15`) ceiling
    by unlocking `cp_cap=271` (`tail_d0=17`) and fallback `292` (`tail_d0=20`, legally verified by
    unmodified `fast_compress_3b` which automatically scans `5 .. max(17, tail_d0)` up to 30!).
  - Combines fine point-split precision (`prefer_point_splits`) with Kirchhoff two-hop pairs
    on `C=573`, `C=584 (sk2457)`, and `C=568`.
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


def add_karp_decoupled_candidates(
    W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
    scale_M, base_by_nu, ub_cache, allow_chiral=False,
):
    d = W.d
    added = 0
    suf_box = {vc: suffix9_set(cls) for vc, cls in box.items()}
    pt_box = {vc: {v} for vc, v in pt.items()}
    reg_s = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral, "TC")
    reg_th = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral, "TC2H")

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            sp_cost_suf = score_spoke_cost(W, i, suf_box, scale_M, base_by_nu, ub_cache)
            hj1234 = {1, 2, 3, 4 % L}

            su_rot_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set={2, 3})
            su_rot_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set={2, 3})
            su_adj_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set=hj1234)
            su_adj_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set=hj1234)
            su_b2_pt = extract_b2_299_subs(W, 1 + i, (L - 2) % L, pt_box, keep_fans=True)

            # Fine point-split + suffix two-hop pairs
            for base_c, su_cand in (
                (0.025, su_adj_suf),
                (0.030, su_rot_suf),
                (0.035, su_adj_pt),
                (0.040, su_rot_pt),
                (0.050, su_b2_pt),
            ):
                for delta in range(1, L):
                    sink_lo, sink_hi = su_cand[(2 + delta) % L][0]
                    if sink_hi <= 8:
                        added += register_coupled_twohop_pair(
                            L, su_cand, delta, base_c + 0.01 * max(0, sink_hi - 5), *reg_th
                        )

            pen = sp_cost_suf if sp_cost_suf <= 0.40 else (2.5 + sp_cost_suf)
            added += register_single_pair(L, 0, -1, su_adj_suf, (), pen, *reg_s)
            added += register_single_pair(L, 0, -1, su_adj_pt, (), pen + 0.02, *reg_s)
            added += register_single_pair(L, 0, -1, su_rot_pt, (), pen + 0.03, *reg_s)
    else:
        for i in range(d):
            L = W.link[i]
            if L == 9:
                # Relaxed cp_cap=271..292 lets d=5..8 spokes shed excess back to non-bottleneck 9+ configurations!
                p_cost = 0.12 if d >= 6 else 0.22
                hj1234 = {1, 2, 3, 4 % d}
                su_9_adj = extract_nv0_subs(W, 0, (i - 2) % d, suf_box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_pt = extract_nv0_subs(W, 0, (i - 2) % d, pt_box, sp_j_filter=None, hat_j_set=hj1234)
                added += register_single_pair(d, 0, 1, su_9_adj, (), p_cost, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_pt, (), p_cost + 0.02, *reg_s)
            else:
                sp_cost = score_spoke_cost(W, i, suf_box, scale_M, base_by_nu, ub_cache)
                su_cs = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=True)
                sv_cs = extract_closed_b2_subs(W, 1 + i, 0, suf_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cs, sv_cs, sp_cost, *reg_s)

                su_cp = extract_closed_b2_subs(W, 0, (i - 2) % d, pt_box, is_u_side=True, keep_fans=True)
                sv_cp = extract_closed_b2_subs(W, 1 + i, 0, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cp, sv_cp, sp_cost + 0.02, *reg_s)

                su_icp = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, pt_box, is_u_side=True, keep_fans=True)
                sv_icp = extract_closed_b2_subs(W, 0, i, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_icp, sv_icp, sp_cost + 0.03, *reg_s)

                su_299 = extract_b2_299_subs(W, 0, (i - 2) % d, pt_box, keep_fans=True)
                sv_299 = extract_b2_299_subs(W, 1 + i, 0, pt_box, keep_fans=True)
                added += register_single_pair(d, L, 1, su_299, sv_299, sp_cost + 0.15, *reg_s)
    return added


def solve_karp_sniper(tag_name, base_rules_path, active_path, out_rules, work_dir, threads=8, max_iters=110):
    t_start = time.time()
    scale_M = 420
    orig_M, orig_parts = v3b.load_rules_3b(base_rules_path, allow_chiral=False)
    mult = scale_M // orig_M
    base_parts = [(tag, nu, nv, w * mult, su, sv) for tag, nu, nv, w, su, sv in orig_parts]
    base_by_nu = collections.defaultdict(list)
    for p in base_parts:
        base_by_nu[p[1]].append(p)

    # Decoupled Karp caps: 271 -> tail_d0=17; fallback 292 -> tail_d0=20 (both verified exactly by fast_compress_3b!)
    cp_cap = 271
    cp_cap_fb = 292
    max_w = 240

    karp_mgr = CoupledKarpManager(scale_M, base_parts, allow_chiral=False)
    os.makedirs(work_dir, exist_ok=True)
    work_cuts = os.path.join(work_dir, f"{tag_name}.cuts.jsonl")
    hot_words_path = work_cuts + ".hot_words.txt"

    write_rules_3b(out_rules, scale_M, base_parts)
    print(
        f"\n=== [TRACK C KARP-SNIPER: {tag_name}] base={os.path.basename(base_rules_path)} "
        f"(R={len(base_parts)}, cp_cap={cp_cap}..{cp_cap_fb}) active={os.path.basename(active_path)} ===",
        flush=True,
    )

    st0 = run_cached_sep_portable(out_rules, active_path, work_cuts, degs="9,10,11,12", b2_cap=16, threads=threads)
    hot_words_set = set()
    if os.path.exists(work_cuts):
        for line in open(work_cuts):
            if line.strip():
                r = json.loads(line)
                hot_words_set.add((r["d"], r["link"]))
    print(f"[TRACK C SEED] d=9..12 violated={st0['violated']} hot_words={len(hot_words_set)} ({st0['elapsed_s']}s)", flush=True)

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
    b2_cap = 20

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
                    out_rules, active_path, work_cuts, degs="9,10,11,12,13,14,15,16,17,18,19,20",
                    b2_cap=b2_cap, threads=threads
                )
                stage = "D9-20"
                if st["rc"] == 0 and st["violated"] == 0:
                    print(f"[TRACK C Iter {it:02d}] Cached stages clean! Running UNMODIFIED fast_compress_3b --mode sep ...", flush=True)
                    st = run_strict_zero_trust_sep(out_rules, active_path, work_cuts, threads=threads)
                    stage = "EXACT-ALL"
                    if st["strict_pass"]:
                        dt_tot = round(time.time() - t_start, 2)
                        print(
                            f"\n*** [TRACK C STRICT PASS: {tag_name}] C={st['active_cfgs']} R={st['parts']} "
                            f"max_cp={st['max_cp']} tail_d0={st['tail_d0']} in {dt_tot}s! ***",
                            flush=True,
                        )
                        return True, out_rules

        if st["rc"] not in (0, 1):
            print(f"[TRACK C ERROR] rc={st['rc']} stderr={st['stderr']}", flush=True)
            return False, out_rules

        raw_recs = []
        with open(work_cuts) as fc:
            for line in fc:
                if line.strip():
                    raw_recs.append(json.loads(line))
        raw_recs.sort(key=lambda r: -r.get("ub", 0))
        if len(raw_recs) > 1000:
            raw_recs = raw_recs[:1000]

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
            add_karp_decoupled_candidates(
                W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                scale_M, base_by_nu, ub_cache, allow_chiral=False,
            )

        if new_words > 0:
            flush_hot_words()

        L_n = len(all_leaves)
        P_n = len(cand_pairs)
        if L_n == old_L:
            b2_cap = min(128, b2_cap * 2)
            print(f"[TRACK C WARN] 0 new point witnesses at iter {it}; raising b2_cap -> {b2_cap}", flush=True)
            continue

        t_m = time.time()
        fmat.sync(all_leaves, old_L, cand_pairs)
        dt_mat = round(time.time() - t_m, 2)

        t_lp = time.time()
        tau = 2.5 if it >= 4 else 0.0
        w_int, _, cap_used = solve_sparse_simplex_master(
            L_n, P_n, fmat.mat_rows, fmat.mat_cols, fmat.mat_vals, np.array(lbs, dtype=float),
            pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M, w_prev=w_prev, rw_l1_tau=tau,
        )
        dt_lp = round(time.time() - t_lp, 2)
        if w_int is None:
            print(f"[TRACK C INFEASIBLE] {tag_name} at iter {it} (L={L_n}, P={P_n})", flush=True)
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
            f"[TC {tag_name} it={it:02d} {stage:10s}] viol={st['violated']:5d} {st['deg_viol']} | "
            f"+pts={L_n-old_L:4d} (tot={L_n:5d}) +pairs={P_n-old_P:4d} (tot={P_n:5d}) | "
            f"act={n_act:4d} R={len(new_parts):4d} (cap={int(cap_used)}) | "
            f"sep={st['elapsed_s']:.2f}s mat={dt_mat:.2f}s lp={dt_lp:.2f}s",
            flush=True,
        )
    return False, out_rules


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=8)
    parser.add_argument("--max-iters", type=int, default=120)
    args = parser.parse_args()

    out_dir = os.path.join(PATHS["EXP_DIR"], "out")
    work_dir = os.path.join(PATHS["EXP_DIR"], "work_c")
    os.makedirs(out_dir, exist_ok=True)

    # 1) C=584 sk2457 directly from BASE_MC_259 with decoupled Karp cap 271..292
    out_584 = os.path.join(out_dir, "rules_tc_c584_sk2457.txt")
    ok_584, _ = solve_karp_sniper(
        "c584_sk2457", PATHS["BASE_MC_259"], PATHS["ACTIVE_584_SK2457"],
        out_584, work_dir, threads=args.threads, max_iters=args.max_iters,
    )

    # 2) C=573 disjoint from BASE_MC_259 (or out_584 if passed)
    seed_573 = out_584 if ok_584 else PATHS["BASE_MC_259"]
    out_573 = os.path.join(out_dir, "rules_tc_c573.txt")
    ok_573, _ = solve_karp_sniper(
        "c573_sniper", seed_573, PATHS["ACTIVE_573"],
        out_573, work_dir, threads=args.threads, max_iters=args.max_iters,
    )

    # 3) C=568 drop5
    seed_568 = out_573 if ok_573 else PATHS["BASE_MC_259"]
    out_568 = os.path.join(out_dir, "rules_tc_c568.txt")
    solve_karp_sniper(
        "c568_sniper", seed_568, PATHS["ACTIVE_568"],
        out_568, work_dir, threads=args.threads, max_iters=args.max_iters,
    )


if __name__ == "__main__":
    main()
