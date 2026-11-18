#!/usr/bin/env python3
"""Track B — Unlocked CRAM+z Multi-Hop Deep Solver for C=573 & C=568.

Unlocks ALL base rules (`tier_mc_hull_c587_259.txt` or `rules_573_s420.txt`) inside the Simplex + Lazy-Karp
master LP so leaky standalone `nv=0` spoke anti-rules can be smoothly replaced by Kirchhoff-conserved
two-hop (`u_hub -> w_i -> v'_sink`) pairs without triggering d=5..7 receiver cascades.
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


def unlock_seed_into_pairs(seed_rules_path, scale_M, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr):
    orig_M, orig_parts = v3b.load_rules_3b(seed_rules_path, allow_chiral=False)
    mult = scale_M // orig_M
    init_w_by_pid = {}
    for _, nu, nv, w_raw, su, sv in orig_parts:
        if w_raw == 0:
            continue
        sgn = 1 if w_raw > 0 else -1
        w_abs = abs(int(w_raw)) * mult
        # Slightly penalize standalone nv=0 anti-rules so LP replaces leaky ones with two-hop pairs!
        if nv == 0 and sgn < 0:
            c0 = 0.25
        else:
            c0 = 0.02
        register_single_pair(
            nu, nv, sgn, su, sv, c0,
            cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, allow_chiral=False, tag_prefix="BASE",
        )
        k1 = ("SINGLE", nu, nv, sgn, su, sv)
        k2 = ("SINGLE", nu, nv, sgn, v3b.mirror_subs_u(su), v3b.mirror_subs_v(sv))
        pid = pair_idx_by_key[min(k1, k2)]
        init_w_by_pid[pid] = max(init_w_by_pid.get(pid, 0), w_abs)

    w0 = np.zeros(len(cand_pairs), dtype=int)
    for pid, val in init_w_by_pid.items():
        w0[pid] = val
    return w0


def add_cramz_candidates(
    W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
    scale_M, ref_by_nu, ub_cache,
):
    d = W.d
    added = 0
    suf_box = {vc: suffix9_set(cls) for vc, cls in box.items()}
    pt_box = {vc: {v} for vc, v in pt.items()}
    reg_s = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, False, "TB")
    reg_th = (cand_pairs, pair_costs, pair_idx_by_key, karp_mgr, False, "TB2H")

    if d >= 9:
        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            sp_cost_suf = score_spoke_cost(W, i, suf_box, scale_M, ref_by_nu, ub_cache)
            hj1234 = {1, 2, 3, 4 % L}

            su_rot_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set={2, 3})
            su_adj_suf = extract_nv0_subs(W, 1 + i, (L - 2) % L, suf_box, sp_j_filter=None, hat_j_set=hj1234)
            su_adj_pt = extract_nv0_subs(W, 1 + i, (L - 2) % L, pt_box, sp_j_filter=None, hat_j_set=hj1234)
            su_b2_suf = extract_b2_299_subs(W, 1 + i, (L - 2) % L, suf_box, keep_fans=True)
            su_b2_pt = extract_b2_299_subs(W, 1 + i, (L - 2) % L, pt_box, keep_fans=True)

            # Rich CRAM+z two-hop menu across all non-9+ exits around spoke w_i
            for base_c, su_cand in (
                (0.03, su_rot_suf),
                (0.04, su_adj_suf),
                (0.05, su_b2_suf),
                (0.20, su_adj_pt),
                (0.25, su_b2_pt),
            ):
                for delta in range(1, L):
                    sink_lo, sink_hi = su_cand[(2 + delta) % L][0]
                    if sink_hi <= 8:
                        # Opposite-across-spoke (delta in {L//2, (L+1)//2}) routes radially outward into 2-ring!
                        radial_bonus = 0.0 if delta in (L // 2, (L + 1) // 2) else 0.015
                        sink_pen = 0.015 * max(0, sink_hi - 5)
                        added += register_coupled_twohop_pair(
                            L, su_cand, delta, base_c + radial_bonus + sink_pen, *reg_th
                        )

            # Guarded standalone fallback
            pen = sp_cost_suf if sp_cost_suf <= 0.40 else (3.5 + sp_cost_suf)
            added += register_single_pair(L, 0, -1, su_rot_suf, (), pen, *reg_s)
            added += register_single_pair(L, 0, -1, su_adj_suf, (), pen + 0.03, *reg_s)
            added += register_single_pair(L, 0, -1, su_adj_pt, (), pen + 0.55, *reg_s)
    else:
        for i in range(d):
            L = W.link[i]
            if L == 9:
                p_cost = 0.20 if d >= 6 else 0.35
                hj1234 = {1, 2, 3, 4 % d}
                su_9_adj = extract_nv0_subs(W, 0, (i - 2) % d, suf_box, sp_j_filter=None, hat_j_set=hj1234)
                su_9_pt = extract_nv0_subs(W, 0, (i - 2) % d, pt_box, sp_j_filter=None, hat_j_set=hj1234)
                added += register_single_pair(d, 0, 1, su_9_adj, (), p_cost, *reg_s)
                added += register_single_pair(d, 0, 1, su_9_pt, (), p_cost + 0.45, *reg_s)
            else:
                sp_cost = score_spoke_cost(W, i, suf_box, scale_M, ref_by_nu, ub_cache)
                su_cs = extract_closed_b2_subs(W, 0, (i - 2) % d, suf_box, is_u_side=True, keep_fans=True)
                sv_cs = extract_closed_b2_subs(W, 1 + i, 0, suf_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cs, sv_cs, sp_cost, *reg_s)

                su_cp = extract_closed_b2_subs(W, 0, (i - 2) % d, pt_box, is_u_side=True, keep_fans=True)
                sv_cp = extract_closed_b2_subs(W, 1 + i, 0, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(d, L, 1, su_cp, sv_cp, sp_cost + 0.40, *reg_s)

                su_ics = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, suf_box, is_u_side=True, keep_fans=True)
                sv_ics = extract_closed_b2_subs(W, 0, i, suf_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_ics, sv_ics, sp_cost + 0.04, *reg_s)

                su_icp = extract_closed_b2_subs(W, 1 + i, (L - 2) % L, pt_box, is_u_side=True, keep_fans=True)
                sv_icp = extract_closed_b2_subs(W, 0, i, pt_box, is_u_side=False, keep_fans=True)
                added += register_single_pair(L, d, -1, su_icp, sv_icp, sp_cost + 0.45, *reg_s)

                su_299 = extract_b2_299_subs(W, 0, (i - 2) % d, suf_box, keep_fans=True)
                sv_299 = extract_b2_299_subs(W, 1 + i, 0, suf_box, keep_fans=True)
                added += register_single_pair(d, L, 1, su_299, sv_299, sp_cost + 0.70, *reg_s)
    return added


def run_unlocked_cramz(tag_name, seed_rules, active_path, out_rules, work_dir, threads=6, max_iters=110):
    t_start = time.time()
    scale_M = 420
    # Reference base_by_nu ONLY for heuristic spoke scoring (`score_spoke_cost`), NOT locked in LP!
    orig_M, orig_parts = v3b.load_rules_3b(PATHS["BASE_MC_259"], allow_chiral=False)
    mult = scale_M // orig_M
    ref_by_nu = collections.defaultdict(list)
    for tag, nu, nv, w, su, sv in orig_parts:
        ref_by_nu[nu].append((tag, nu, nv, w * mult, su, sv))

    # Empty fixed base -> 100% unlocked LP! Euler initial charge is simply `scale_M * (6 - d)`.
    karp_mgr = CoupledKarpManager(scale_M, base_parts=[], allow_chiral=False)
    cand_pairs = []
    pair_costs = []
    pair_idx_by_key = {}
    w_prev = unlock_seed_into_pairs(seed_rules, scale_M, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr)
    karp_mgr.seed_base_tight_rows()

    os.makedirs(work_dir, exist_ok=True)
    work_cuts = os.path.join(work_dir, f"{tag_name}.cuts.jsonl")
    hot_words_path = work_cuts + ".hot_words.txt"

    init_parts = []
    for pid, wt in enumerate(w_prev):
        if wt > 0:
            for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                init_parts.append((tag, nu, nv, int(sgn * wt), su, sv))
    write_rules_3b(out_rules, scale_M, init_parts)

    print(
        f"\n=== [TRACK B UNLOCKED CRAM+z: {tag_name}] seed={os.path.basename(seed_rules)} "
        f"(unlocked_pairs={len(cand_pairs)}, R0={len(init_parts)}) active={os.path.basename(active_path)} ===",
        flush=True,
    )

    # Seed hot words from BOTH d=5..8 and d=9..12 so unlocked LP immediately sees both hubs and receivers!
    hot_words_set = set()
    for deg_str in ("5,6,7,8", "9,10,11,12"):
        st0 = run_cached_sep_portable(out_rules, active_path, work_cuts, degs=deg_str, b2_cap=12, threads=threads)
        if os.path.exists(work_cuts):
            for line in open(work_cuts):
                if line.strip():
                    r = json.loads(line)
                    hot_words_set.add((r["d"], r["link"]))
        print(f"[TRACK B SEED {deg_str}] viol={st0['violated']} ({st0['elapsed_s']}s)", flush=True)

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
    b2_cap = 16
    cp_cap = 262     # tail_d0 <= 16
    cp_cap_fb = 271  # tail_d0 <= 17
    max_w = 280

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
                    print(f"[TRACK B Iter {it:02d}] Cached stages clean! Running UNMODIFIED fast_compress_3b --mode sep ...", flush=True)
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
            print(f"[TRACK B ERROR] rc={st['rc']} stderr={st['stderr']}", flush=True)
            return False, out_rules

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
            pt = {vc: (cls[0] if len(cls) == 1 else 9) for vc, cls in rec["vars"]}
            pt_sig = (wd, lstr, tuple(sorted((vc, v) for vc, v in pt.items() if v != 9)))
            if pt_sig in seen_pts:
                continue
            seen_pts.add(pt_sig)
            wentry = fmat.ensure_word(wd, lstr)
            W, lset = wentry[0], wentry[1]
            # Unlocked LP: base_parts is empty, so initial charge excess is pure Euler `scale_M * (6 - wd)`!
            ub_euler = scale_M * (6 - wd)
            li_new = len(all_leaves)
            all_leaves.append((W, lset, pt, ub_euler))
            wentry[4].append(li_new)
            lbs.append(float(ub_euler))
            add_cramz_candidates(
                W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
                scale_M, ref_by_nu, ub_cache,
            )

        if new_words > 0:
            flush_hot_words()

        L_n = len(all_leaves)
        P_n = len(cand_pairs)
        if L_n == old_L:
            b2_cap = min(128, b2_cap * 2)
            print(f"[TRACK B WARN] 0 new point witnesses at iter {it}; raising b2_cap -> {b2_cap}", flush=True)
            continue

        t_m = time.time()
        fmat.sync(all_leaves, old_L, cand_pairs)
        dt_mat = round(time.time() - t_m, 2)

        t_lp = time.time()
        tau = 4.0 if it >= 4 else 0.0
        w_int, _, cap_used = solve_sparse_simplex_master(
            L_n, P_n, fmat.mat_rows, fmat.mat_cols, fmat.mat_vals, np.array(lbs, dtype=float),
            pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M, w_prev=w_prev, rw_l1_tau=tau,
        )
        dt_lp = round(time.time() - t_lp, 2)
        if w_int is None:
            print(f"[TRACK B INFEASIBLE] {tag_name} at iter {it} (L={L_n}, P={P_n})", flush=True)
            return False, out_rules

        w_prev = w_int
        new_parts = []
        n_act = 0
        for pid, wt in enumerate(w_int):
            if wt > 0:
                n_act += 1
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    new_parts.append((tag, nu, nv, int(sgn * wt), su, sv))
        write_rules_3b(out_rules, scale_M, new_parts)
        print(
            f"[TB {tag_name} it={it:02d} {stage:10s}] viol={st['violated']:5d} {st['deg_viol']} | "
            f"+pts={L_n-old_L:4d} (tot={L_n:5d}) +pairs={P_n-old_P:4d} (tot={P_n:5d}) karp={len(karp_mgr.rows):4d} | "
            f"act={n_act:4d} R={len(new_parts):4d} (cap={int(cap_used)}) | "
            f"sep={st['elapsed_s']:.2f}s mat={dt_mat:.2f}s lp={dt_lp:.2f}s",
            flush=True,
        )
    return False, out_rules


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--max-iters", type=int, default=120)
    args = parser.parse_args()

    out_dir = os.path.join(PATHS["EXP_DIR"], "out")
    work_dir = os.path.join(PATHS["EXP_DIR"], "work_b")
    os.makedirs(out_dir, exist_ok=True)

    seed_573 = PATHS["RULES_573_S420"] if os.path.exists(PATHS["RULES_573_S420"]) else PATHS["BASE_MC_259"]
    out_573 = os.path.join(out_dir, "rules_tb_c573_cramz.txt")
    ok_573, _ = run_unlocked_cramz(
        "c573_cramz", seed_573, PATHS["ACTIVE_573"], out_573, work_dir,
        threads=args.threads, max_iters=args.max_iters,
    )

    seed_568 = out_573 if ok_573 else (PATHS["RULES_568_S420"] if os.path.exists(PATHS["RULES_568_S420"]) else PATHS["BASE_MC_259"])
    out_568 = os.path.join(out_dir, "rules_tb_c568_cramz.txt")
    run_unlocked_cramz(
        "c568_cramz", seed_568, PATHS["ACTIVE_568"], out_568, work_dir,
        threads=args.threads, max_iters=args.max_iters,
    )


if __name__ == "__main__":
    main()
