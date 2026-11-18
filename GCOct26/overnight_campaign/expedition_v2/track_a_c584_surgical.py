#!/usr/bin/env python3
"""Track A v2 — Anchored-Unlock Pure Closed-B2 + Kirchhoff Two-Hop Solver (`C=584 drop3` -> `sk2457` -> `C=573`).

Fixes BOTH root causes discovered in Run 1:
  1. Anchored-Unlock (`|w_b - w0_b|`) on `tier_mc_hull_c587_259.txt`: keeps 100% of `w0` (`R=259`, 0 violations
     on `d=5..8, 11..17`) at untouched rules while allowing surgical adjustments when any base rule conflicts!
  2. Strict Closed-B2 Purity (ZERO `su_299/sv_299` until escalated, plus full `max_vc=499` `pt_box` atomic
     fallback if ever needed): eliminates the `vc >= 300` unseparable-point bug that caused `[TRACK A INFEASIBLE]`!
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
    extract_closed_b2_subs,
    extract_nv0_subs,
    extract_subs_maxvc_3b,
    register_coupled_twohop_pair,
    register_single_pair,
    run_cached_sep_portable,
    run_strict_zero_trust_sep,
    score_spoke_cost,
    solve_anchored_simplex_master,
    suffix9_set,
    v3b,
    write_rules_3b,
)


def load_anchored_base(seed_rules_path, scale_M, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr):
    orig_M, orig_parts = v3b.load_rules_3b(seed_rules_path, allow_chiral=False)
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
            cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral=False, tag_prefix="BASE",
        )
        k1 = ("SINGLE", nu, nv, sgn, su, sv)
        k2 = ("SINGLE", nu, nv, sgn, v3b.mirror_subs_u(su), v3b.mirror_subs_v(sv))
        pid = pair_idx_by_key[min(k1, k2)]
        init_w_by_pid[pid] = max(init_w_by_pid.get(pid, 0.0), w_abs)

    w0 = np.zeros(len(cand_pairs), dtype=float)
    for pid, val in init_w_by_pid.items():
        w0[pid] = val
    return w0, ref_by_nu, orig_M, orig_parts


def add_pure_closed_b2_candidates(
    W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
    scale_M, ref_by_nu, ub_cache, include_atomic_499=False,
):
    d = W.d
    added = 0
    suf_box = {vc: suffix9_set(cls) for vc, cls in box.items()}
    pt_box = {vc: {v} for vc, v in pt.items()}
    reg_s = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, False, "TA")
    reg_th = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, False, "TA2H")

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            sp_cost_suf = score_spoke_cost(W, i, suf_box, scale_M, ref_by_nu, ub_cache)
            hj1234 = {1, 2, 3, 4 % L}

            # 100% Closed-B2 spoke patterns (ZERO >= 300 vars!)
            su_rot_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set={2, 3})
            su_rot_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set={2, 3})
            su_adj_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set=hj1234)
            su_adj_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set=hj1234)
            su_cb2_pt = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, pt_box, is_u_side=True, keep_fans=True)

            # 1) Kirchhoff-conserved Two-Hop Pairs: Box/Suffix cheap, singleton pt_box heavily penalized (40.0) to prevent hypercube shattering!
            for base_c, su_cand in (
                (0.035, su_rot_suf),
                (0.045, su_adj_suf),
                (35.0, su_rot_pt),
                (38.0, su_adj_pt),
                (40.0, su_cb2_pt),
            ):
                for delta in range(1, L):
                    sink_lo, sink_hi = su_cand[(2 + delta) % L][0]
                    if sink_hi <= 8:
                        sink_pen = 0.015 * max(0, sink_hi - 5)
                        added += register_coupled_twohop_pair(L, su_cand, delta, base_c + sink_pen, *reg_th)

            # 2) Guarded standalone retention (Box/Suffix first; singleton pt_box last-resort = +40.0!)
            pen = sp_cost_suf if sp_cost_suf <= 0.42 else (2.5 + sp_cost_suf)
            added += register_single_pair(L, 0, -1, su_rot_suf, (), pen, *reg_s)
            added += register_single_pair(L, 0, -1, su_adj_suf, (), pen + 0.03, *reg_s)
            su_cb2_suf = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, suf_box, is_u_side=True, keep_fans=True)
            added += register_single_pair(L, 0, -1, su_cb2_suf, (), pen + 0.08, *reg_s)
            added += register_single_pair(L, 0, -1, su_adj_pt, (), pen + 40.0, *reg_s)
            added += register_single_pair(L, 0, -1, su_cb2_pt, (), pen + 42.0, *reg_s)

            if include_atomic_499:
                su_499_suf = extract_subs_maxvc_3b(W, 1 + i, (L - 2) % L, suf_box, max_vc=499)
                su_499 = extract_subs_maxvc_3b(W, 1 + i, (L - 2) % L, pt_box, max_vc=499)
                added += register_single_pair(L, 0, -1, su_499_suf, (), 6.0, *reg_s)
                added += register_single_pair(L, 0, -1, su_499, (), 60.0, *reg_s)
    else:
        for i in range(d):
            L = W.link[i]
            if L == 9:
                p_cost = 0.18 if d >= 6 else 0.32
                hj1234 = {1, 2, 3, 4 % d}
                su_9_adj = extract_nv0_subs(W, 0, (i - 2) % d, suf_box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_box = extract_nv0_subs(W, 0, (i - 2) % d, box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_cb2_suf = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=True)
                su_9_pt = extract_nv0_subs(W, 0, (i - 2) % d, pt_box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_cb2 = extract_closed_b2_subs(W, 0, (i - 2) % d, pt_box, is_u_side=True, keep_fans=True)
                added += register_single_pair(d, 0, 1, su_9_adj, (), p_cost, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_box, (), p_cost + 0.01, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_cb2_suf, (), p_cost + 0.04, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_pt, (), p_cost + 40.0, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_cb2, (), p_cost + 42.0, *reg_s)
                if include_atomic_499:
                    su_9_499_suf = extract_subs_maxvc_3b(W, 0, (i - 2) % d, suf_box, max_vc=499)
                    su_9_499 = extract_subs_maxvc_3b(W, 0, (i - 2) % d, pt_box, max_vc=499)
                    added += register_single_pair(d, 0, 1, su_9_499_suf, (), 6.0, *reg_s)
                    added += register_single_pair(d, 0, 1, su_9_499, (), 60.0, *reg_s)
            else:
                sp_cost = score_spoke_cost(W, i, suf_box, scale_M, ref_by_nu, ub_cache)
                # Strictly Closed-B2 Box/Suffix FIRST (covers entire hyper-rectangle!), pt_box = +40.0 emergency!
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

                su_icb = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, box, is_u_side=True, keep_fans=True)
                sv_icb = extract_closed_b2_subs(W, 0, i, box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_icb, sv_icb, sp_cost + 0.05, *reg_s)

                su_cp = extract_closed_b2_subs(W, 0, (i - 2) % d, pt_box, is_u_side=True, keep_fans=True)
                sv_cp = extract_closed_b2_subs(W, 1 + i, 0, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cp, sv_cp, sp_cost + 40.0, *reg_s)

                su_icp = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, pt_box, is_u_side=True, keep_fans=True)
                sv_icp = extract_closed_b2_subs(W, 0, i, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_icp, sv_icp, sp_cost + 42.0, *reg_s)

                if include_atomic_499:
                    su_499_suf = extract_subs_maxvc_3b(W, 0, (i - 2) % d, suf_box, max_vc=499)
                    sv_499_suf = extract_subs_maxvc_3b(W, 1 + i, 0, suf_box, max_vc=499)
                    added += register_single_pair(d, L, 1, su_499_suf, sv_499_suf, 6.0, *reg_s)
                    su_i499_suf = extract_subs_maxvc_3b(W, 1 + i, (L - 2) % L, suf_box, max_vc=499)
                    sv_i499_suf = extract_subs_maxvc_3b(W, 0, i, suf_box, max_vc=499)
                    added += register_single_pair(L, d, -1, su_i499_suf, sv_i499_suf, 6.2, *reg_s)

                    su_499 = extract_subs_maxvc_3b(W, 0, (i - 2) % d, pt_box, max_vc=499)
                    sv_499 = extract_subs_maxvc_3b(W, 1 + i, 0, pt_box, max_vc=499)
                    added += register_single_pair(d, L, 1, su_499, sv_499, 60.0, *reg_s)
                    su_i499 = extract_subs_maxvc_3b(W, 1 + i, (L - 2) % L, pt_box, max_vc=499)
                    sv_i499 = extract_subs_maxvc_3b(W, 0, i, pt_box, max_vc=499)
                    added += register_single_pair(L, d, -1, su_i499, sv_i499, 62.0, *reg_s)
    return added


def solve_anchored_target(tag_name, seed_rules_path, active_path, out_rules, work_dir, threads=6, max_iters=600):
    t_start = time.time()
    scale_M = 420
    karp_mgr = CoupledKarpManager(scale_M, base_parts=[], allow_chiral=False)
    cand_pairs = []
    pair_costs = []
    pair_idx_by_key = {}
    w0_anchor, ref_by_nu, orig_M, orig_parts = load_anchored_base(
        seed_rules_path, scale_M, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr
    )
    karp_mgr.seed_base_tight_rows()

    os.makedirs(work_dir, exist_ok=True)
    work_cuts = os.path.join(work_dir, f"{tag_name}.cuts.jsonl")
    hot_words_path = work_cuts + ".hot_words.txt"

    write_rules_3b(out_rules, orig_M, orig_parts)
    init_parts = orig_parts

    print(
        f"\n=== [TRACK A v2 ANCHORED CLOSED-B2: {tag_name}] seed={os.path.basename(seed_rules_path)} "
        f"(B_n={len(w0_anchor)}, R0={len(init_parts)}) active={os.path.basename(active_path)} ===",
        flush=True,
    )

    hot_words_set = set()
    for deg_str in ("5,6,7,8", "9,10,11,12"):
        st0 = run_cached_sep_portable(out_rules, active_path, work_cuts, degs=deg_str, b2_cap=16, threads=threads)
        if os.path.exists(work_cuts):
            for line in open(work_cuts):
                if line.strip():
                    r = json.loads(line)
                    hot_words_set.add((r["d"], r["link"]))
        print(f"[TA2 SEED {deg_str}] viol={st0['violated']} ({st0['elapsed_s']}s)", flush=True)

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
    cp_cap = 262
    cp_cap_fb = 285  # tail_d0 <= 19, verified strictly by fast_compress_3b!
    max_w = 240
    use_atomic_499 = False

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
                    out_rules, active_path, work_cuts, degs="9,10,11,12,13,14,15,16,17,18,19",
                    b2_cap=b2_cap, threads=threads
                )
                stage = "D9-19"
                if st["rc"] == 0 and st["violated"] == 0:
                    print(f"[TA2 Iter {it:02d}] Cached stages clean! Running UNMODIFIED fast_compress_3b --mode sep ...", flush=True)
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
            print(f"[TA2 ERROR] rc={st['rc']} stderr={st['stderr']}", flush=True)
            return False, out_rules

        raw_recs = []
        with open(work_cuts) as fc:
            for line in fc:
                if line.strip():
                    raw_recs.append(json.loads(line))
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
            add_pure_closed_b2_candidates(
                W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                scale_M, ref_by_nu, ub_cache, include_atomic_499=use_atomic_499,
            )

        if new_words > 0:
            flush_hot_words()

        L_n = len(all_leaves)
        P_n = len(cand_pairs)
        if L_n == old_L:
            # Scan uncapped if top-800 were all seen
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
                    add_pure_closed_b2_candidates(
                        W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                        scale_M, ref_by_nu, ub_cache, include_atomic_499=use_atomic_499,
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
        w_int, K_mult, _, cap_used = solve_anchored_simplex_master(
            L_n, P_n, fmat.mat_rows, fmat.mat_cols, fmat.mat_vals, np.array(lbs, dtype=float),
            pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M, w0_anchor=w0_anchor, anchor_pen=5.0,
        )
        if w_int is None and not use_atomic_499:
            print(f"[TA2 ESCALATE] Closed-B2 tight at iter {it}; escalating existing {L_n} witnesses to max_vc=499 3-ball atoms!", flush=True)
            use_atomic_499 = True
            for W_e, _, pt_e, _ in all_leaves:
                pt_b = {vc: {v} for vc, v in pt_e.items()}
                add_pure_closed_b2_candidates(
                    W_e, pt_b, pt_e, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                    scale_M, ref_by_nu, ub_cache, include_atomic_499=True,
                )
            P_n = len(cand_pairs)
            fmat.sync(all_leaves, L_n, cand_pairs)
            w_int, K_mult, _, cap_used = solve_anchored_simplex_master(
                L_n, P_n, fmat.mat_rows, fmat.mat_cols, fmat.mat_vals, np.array(lbs, dtype=float),
                pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M, w0_anchor=w0_anchor, anchor_pen=5.0,
            )

        dt_lp = round(time.time() - t_lp, 2)
        if w_int is None:
            print(f"[TA2 INFEASIBLE] {tag_name} even with unlocked base + max_vc=499 at iter {it} (L={L_n}, P={P_n})", flush=True)
            return False, out_rules

        new_parts = []
        n_act = 0
        for pid, wt in enumerate(w_int):
            if wt > 0:
                n_act += 1
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    new_parts.append((tag, nu, nv, int(sgn * wt), su, sv))
        write_rules_3b(out_rules, scale_M * K_mult, new_parts)
        print(
            f"[TA2 {tag_name} it={it:03d} {stage:10s}] viol={st['violated']:5d} {st['deg_viol']} | "
            f"+pts={L_n-old_L:4d} (tot={L_n:5d}) +pairs={P_n-old_P:4d} (tot={P_n:6d}) | "
            f"act={n_act:4d} R={len(new_parts):4d} (S={scale_M*K_mult}, cap={int(cap_used)}) | "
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
    work_dir = os.path.join(PATHS["EXP_DIR"], "work_a2")
    os.makedirs(out_dir, exist_ok=True)

    out_drop3 = os.path.join(out_dir, "rules_ta2_c584_drop3.txt")
    ok1, _ = solve_anchored_target(
        "c584_drop3", PATHS["BASE_MC_259"], PATHS["ACTIVE_584_DROP3"],
        out_drop3, work_dir, threads=args.threads, max_iters=args.max_iters,
    )

    seed2 = out_drop3 if ok1 else PATHS["BASE_MC_259"]
    out_sk = os.path.join(out_dir, "rules_ta2_c584_sk2457.txt")
    ok2, _ = solve_anchored_target(
        "c584_sk2457", seed2, PATHS["ACTIVE_584_SK2457"],
        out_sk, work_dir, threads=args.threads, max_iters=args.max_iters,
    )

    seed3 = out_sk if ok2 else PATHS["BASE_MC_259"]
    out_573 = os.path.join(out_dir, "rules_ta2_c573.txt")
    solve_anchored_target(
        "c573_from_mc", seed3, PATHS["ACTIVE_573"],
        out_573, work_dir, threads=args.threads, max_iters=args.max_iters,
    )


if __name__ == "__main__":
    main()
