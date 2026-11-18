#!/usr/bin/env python3
"""Track B v2 — Anchored-Unlock `rules_573_s420` + Kirchhoff Two-Hop + Full 3-Ball (`max_vc=499`) Solver.

Fixes the Iteration-1 cold-start wipeout (`R0=751 -> R=7`) in Track B v1:
  - Uses `solve_anchored_simplex_master` (`|w_b - w0_b|`) on `rules_573_s420.txt` (which ALREADY has
    `viol=0` on `d=9..12, 13..17` and `d=8`, and only `753` leaves on `d=5..7`!).
  - Keeps 100% of the working `rules_573_s420.txt` rules anchored at `w0` while surgically replacing
    leaky standalone `nv=0` spoke anti-rules with Kirchhoff Two-Hop (`P_ret + P_push`) pairs and
    `max_vc=499` 3-ball scalpel rules!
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
from track_a_c584_surgical import add_pure_closed_b2_candidates, load_anchored_base


def run_anchored_deep(tag_name, seed_rules, active_path, out_rules, work_dir, threads=6, max_iters=500):
    t_start = time.time()
    scale_M = 420
    karp_mgr = CoupledKarpManager(scale_M, base_parts=[], allow_chiral=False)
    cand_pairs = []
    pair_costs = []
    pair_idx_by_key = {}
    w0_anchor, ref_by_nu, orig_M, orig_parts = load_anchored_base(
        seed_rules, scale_M, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr
    )
    karp_mgr.seed_base_tight_rows()

    os.makedirs(work_dir, exist_ok=True)
    work_cuts = os.path.join(work_dir, f"{tag_name}.cuts.jsonl")
    hot_words_path = work_cuts + ".hot_words.txt"

    write_rules_3b(out_rules, orig_M, orig_parts)
    init_parts = orig_parts

    print(
        f"\n=== [TRACK B v2 ANCHORED DEEP: {tag_name}] seed={os.path.basename(seed_rules)} "
        f"(B_n={len(w0_anchor)}, R0={len(init_parts)}) active={os.path.basename(active_path)} ===",
        flush=True,
    )

    hot_words_set = set()
    # Pre-seed known d=9,10 hot words so d>=9 hubs stay guarded from Iteration 1 even when seed_rules clears them!
    hw_573 = os.path.join(PATHS["SUB_DIR"], "hot_words_573_d9_10.txt")
    if os.path.exists(hw_573):
        for line in open(hw_573):
            sp = line.split()
            if len(sp) == 2:
                hot_words_set.add((int(sp[0]), sp[1]))
    for deg_str in ("5,6,7,8", "9,10,11,12"):
        st0 = run_cached_sep_portable(out_rules, active_path, work_cuts, degs=deg_str, b2_cap=16, threads=threads)
        if os.path.exists(work_cuts):
            for line in open(work_cuts):
                if line.strip():
                    r = json.loads(line)
                    hot_words_set.add((r["d"], r["link"]))
        print(f"[TB2 SEED {deg_str}] viol={st0['violated']} ({st0['elapsed_s']}s)", flush=True)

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
    cp_cap = 271     # tail_d0 <= 17
    cp_cap_fb = 292  # tail_d0 <= 20
    max_w = 280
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
                    out_rules, active_path, work_cuts, degs="9,10,11,12,13,14,15,16,17,18,19,20",
                    b2_cap=b2_cap, threads=threads
                )
                stage = "D9-20"
                if st["rc"] == 0 and st["violated"] == 0:
                    print(f"[TB2 Iter {it:02d}] Cached stages clean! Running UNMODIFIED fast_compress_3b --mode sep ...", flush=True)
                    st = run_strict_zero_trust_sep(out_rules, active_path, work_cuts, threads=threads)
                    stage = "EXACT-ALL"
                    if st["strict_pass"]:
                        dt_tot = round(time.time() - t_start, 2)
                        print(
                            f"\n*** [TRACK B STRICT PASS: {tag_name}] C={st['active_cfgs']} R={st['parts']} "
                            f"max_cp={st['max_cp']} tail_d0={st['tail_d0']} in {dt_tot}s! ***",
                            flush=True,
                        )
                        return True, out_rules

        if st["rc"] not in (0, 1):
            print(f"[TB2 ERROR] rc={st['rc']} stderr={st['stderr']}", flush=True)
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
            b2_cap = min(128, b2_cap * 2)
            continue

        t_m = time.time()
        fmat.sync(all_leaves, old_L, cand_pairs)
        dt_mat = round(time.time() - t_m, 2)

        t_lp = time.time()
        # Strong anchor (4.0) keeps valid d=9..12 core rules intact unless forced by infeasibility!
        w_int, K_mult, _, cap_used = solve_anchored_simplex_master(
            L_n, P_n, fmat.mat_rows, fmat.mat_cols, fmat.mat_vals, np.array(lbs, dtype=float),
            pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M, w0_anchor=w0_anchor, anchor_pen=4.0,
        )
        if w_int is None and not use_atomic_499:
            print(f"[TB2 ESCALATE] Closed-B2 tight at iter {it}; escalating to max_vc=499 3-ball atoms!", flush=True)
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
                pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M, w0_anchor=w0_anchor, anchor_pen=4.0,
            )

        dt_lp = round(time.time() - t_lp, 2)
        if w_int is None:
            print(f"[TB2 INFEASIBLE] {tag_name} at iter {it} (L={L_n}, P={P_n})", flush=True)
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
            f"[TB2 {tag_name} it={it:03d} {stage:10s}] viol={st['violated']:5d} {st['deg_viol']} | "
            f"+pts={L_n-old_L:4d} (tot={L_n:5d}) +pairs={P_n-old_P:4d} (tot={P_n:6d}) karp={len(karp_mgr.rows):4d} | "
            f"act={n_act:4d} R={len(new_parts):4d} (S={scale_M*K_mult}, cap={int(cap_used)}) | "
            f"sep={st['elapsed_s']:.2f}s mat={dt_mat:.2f}s lp={dt_lp:.2f}s",
            flush=True,
        )
    return False, out_rules


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--max-iters", type=int, default=500)
    args = parser.parse_args()

    out_dir = os.path.join(PATHS["EXP_DIR"], "out")
    work_dir = os.path.join(PATHS["EXP_DIR"], "work_b2")
    os.makedirs(out_dir, exist_ok=True)

    out_573 = os.path.join(out_dir, "rules_tb2_c573.txt")
    ok_573, _ = run_anchored_deep(
        "c573_anchored", PATHS["RULES_573_S420"], PATHS["ACTIVE_573"],
        out_573, work_dir, threads=args.threads, max_iters=args.max_iters,
    )

    seed_568 = out_573 if ok_573 else PATHS["RULES_568_S420"]
    out_568 = os.path.join(out_dir, "rules_tb2_c568.txt")
    run_anchored_deep(
        "c568_anchored", seed_568, PATHS["ACTIVE_568"],
        out_568, work_dir, threads=args.threads, max_iters=args.max_iters,
    )


if __name__ == "__main__":
    main()
