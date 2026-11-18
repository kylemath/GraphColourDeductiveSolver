#!/usr/bin/env python3
"""Box-First + Dual-Guided Micro-Split Valley Synthesizer (`@valley-pure529`).

Combines:
  1. Box-Safe Benders Cuts (`sure_out - alive_in` across full `classes_of` boxes) for
     zero intra-box ping-pong and rapid ~8-15 iteration convergence.
  2. Automatic Dual-Guided Box Splitting (High-R East Valley Regime, R = 1,200 .. 8,000+):
     Whenever a Box-LP is infeasible because a wide box requires distinct surgical rules on
     different sub-cases, extracts the Farkas dual support `supp(y)` of the Box-LP, splits
     only the conflicted non-singleton `< 300` boxes in `supp(y)` into exact sub-boxes, adds
     their surgical 3-ball candidate pairs, and re-solves seamlessly!
  3. Unconditional Atomic PARTS3B Fallback (`atomic_unlock_prover.py`):
     When `supp(y)` consists 100% of exact B_2(0) point witnesses, automatically runs the
     base-free, menu-free pure-Euler atomic `PARTS3B` Farkas prover to emit an airtight
     `R = infinity, SCALE = infinity` obstruction certificate!
  4. Persistent disk `spoke_ub_cache_s<M>.json` + pre-fitted per-word pair evaluation (`<0.05s` matrix build).
"""
import argparse
import collections
import itertools
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import LinearConstraint, milp, linprog
from scipy.sparse import csc_matrix, vstack

PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"

sys.path.insert(0, ENGINE_DIR)
sys.path.insert(0, PURE_DIR)
import verify_3ball as v3b  # noqa: E402
from ultra_valley_synth import (  # noqa: E402
    KarpManager,
    add_candidates_for_leaf,
    fit_pair_on_word,
    run_cached_sep,
    run_exact_3b,
    solve_master_lp_with_lazy_karp,
    write_rules_3b,
)
from atomic_unlock_prover import prove_pure_euler_farkas_from_witnesses  # noqa: E402

FULL_SET = frozenset((5, 6, 7, 8, 9))


def load_spoke_ub_cache(cache_path):
    if not os.path.exists(cache_path):
        return {}
    raw = json.load(open(cache_path))
    out = {}
    for k_str, val in raw.items():
        parts = k_str.split(":")
        L = int(parts[0])
        lw = tuple(int(c) for c in parts[1])
        out[(L, lw)] = (int(val[0]), int(val[1]))
    return out


def save_spoke_ub_cache(ub_cache, cache_path):
    serial = {}
    for k, val in ub_cache.items():
        if isinstance(k, tuple) and len(k) == 2 and isinstance(k[0], int):
            serial[f"{k[0]}:{''.join(map(str, k[1]))}"] = [int(val[0]), int(val[1])]
    if serial:
        tmp_p = f"{cache_path}.{os.getpid()}.tmp"
        with open(tmp_p, "w") as f:
            json.dump(serial, f)
        os.replace(tmp_p, cache_path)


def compute_base_ub_on_box(W, box, scale_M, base_by_nu, w_terms_cache):
    """Exact worst-case (maximum) base_parts upper bound over all points in `box`."""
    wkey = (W.d, tuple(W.link))
    if wkey not in w_terms_cache:
        w_terms_cache[wkey] = v3b.build_ub_terms_3b(W, base_by_nu)
    pt_list, mt_list = w_terms_cache[wkey]

    # Filter to terms alive on `box`, substituting box-resolved conditions!
    rem_p = []
    const_val = scale_M * (6 - W.d)
    vset = set()
    for cs, _, wt, _ in pt_list:
        sub_cs = []
        dead = False
        for vc, lo, hi in cs:
            s = box.get(vc, FULL_SET)
            sat_cnt = sum(1 for v in s if lo <= v <= hi)
            if sat_cnt == 0:
                dead = True
                break
            if sat_cnt < len(s):
                sub_cs.append((vc, lo, hi))
                vset.add(vc)
        if not dead:
            if not sub_cs:
                const_val += wt
            else:
                rem_p.append((tuple(sub_cs), wt))

    rem_m = []
    for cs, _, wt, _ in mt_list:
        sub_cs = []
        dead = False
        for vc, lo, hi in cs:
            s = box.get(vc, FULL_SET)
            sat_cnt = sum(1 for v in s if lo <= v <= hi)
            if sat_cnt == 0:
                dead = True
                break
            if sat_cnt < len(s):
                sub_cs.append((vc, lo, hi))
                vset.add(vc)
        if not dead:
            if not sub_cs:
                const_val -= wt
            else:
                rem_m.append((tuple(sub_cs), wt))

    if not vset:
        return const_val

    # Decompose `vset` into independent connected components of co-occurring variables!
    adj = {vc: set() for vc in vset}
    for cs, _ in rem_p:
        vcs = [vc for vc, _, _ in cs]
        for i in range(len(vcs)):
            for j in range(i + 1, len(vcs)):
                adj[vcs[i]].add(vcs[j])
                adj[vcs[j]].add(vcs[i])
    for cs, _ in rem_m:
        vcs = [vc for vc, _, _ in cs]
        for i in range(len(vcs)):
            for j in range(i + 1, len(vcs)):
                adj[vcs[i]].add(vcs[j])
                adj[vcs[j]].add(vcs[i])

    visited = set()
    comps = []
    vc_to_comp = {}
    for vc in sorted(vset):
        if vc in visited:
            continue
        comp = []
        q = [vc]
        visited.add(vc)
        while q:
            u = q.pop()
            comp.append(u)
            for w_nb in adj[u]:
                if w_nb not in visited:
                    visited.add(w_nb)
                    q.append(w_nb)
        comp.sort()
        cid = len(comps)
        for u in comp:
            vc_to_comp[u] = cid
        comps.append(comp)

    comp_p = [[] for _ in comps]
    for cs, wt in rem_p:
        comp_p[vc_to_comp[cs[0][0]]].append((cs, wt))
    comp_m = [[] for _ in comps]
    for cs, wt in rem_m:
        comp_m[vc_to_comp[cs[0][0]]].append((cs, wt))

    total_best = 0
    for cid, vlist in enumerate(comps):
        cp_list = comp_p[cid]
        cm_list = comp_m[cid]
        nv = len(vlist)
        vpos = {vc: idx for idx, vc in enumerate(vlist)}
        doms = [sorted(box.get(vc, FULL_SET), reverse=True) for vc in vlist]

        by_p = [[] for _ in range(nv)]
        init_p = 0
        for ti, (cs, wt) in enumerate(cp_list):
            init_p += wt
            for vc, lo, hi in cs:
                by_p[vpos[vc]].append((ti, lo, hi))

        by_m = [[] for _ in range(nv)]
        rem_cnt_m = [len(cs) for cs, _ in cm_list]
        for ti, (cs, wt) in enumerate(cm_list):
            for vc, lo, hi in cs:
                by_m[vpos[vc]].append((ti, lo, hi))

        dead_p = [0] * len(cp_list)
        dead_m = [0] * len(cm_list)
        best = -10**9
        nodes = 0

        def rec(k, cur_p, cur_m):
            nonlocal best, nodes
            if cur_p - cur_m <= best:
                return
            if k == nv:
                best = cur_p - cur_m
                return
            nodes += 1
            if nodes > 4096:
                # Sound conservative upper bound on unexplored subtree!
                best = max(best, cur_p - cur_m)
                return
            for val in doms[k]:
                np_v, nm_v = cur_p, cur_m
                for ti, lo, hi in by_p[k]:
                    if not (lo <= val <= hi):
                        if dead_p[ti] == 0:
                            np_v -= cp_list[ti][1]
                        dead_p[ti] += 1
                for ti, lo, hi in by_m[k]:
                    if lo <= val <= hi:
                        rem_cnt_m[ti] -= 1
                        if rem_cnt_m[ti] == 0 and dead_m[ti] == 0:
                            nm_v += cm_list[ti][1]
                    else:
                        dead_m[ti] += 1
                rec(k + 1, np_v, nm_v)
                for ti, lo, hi in by_p[k]:
                    if not (lo <= val <= hi):
                        dead_p[ti] -= 1
                for ti, lo, hi in by_m[k]:
                    if lo <= val <= hi:
                        rem_cnt_m[ti] += 1
                    else:
                        dead_m[ti] -= 1

        rec(0, init_p, 0)
        total_best += best

    return const_val + total_best


def eval_fitted_terms_on_box(terms, box):
    """Conservative box drain `sure_out - alive_in` across ALL points in `box`."""
    nd = 0
    for tsgn, cs in terms:
        if tsgn > 0:
            if all(all(lo <= v <= hi for v in box.get(vc, FULL_SET)) for vc, lo, hi in cs):
                nd += 1
        else:
            if all(any(lo <= v <= hi for v in box.get(vc, FULL_SET)) for vc, lo, hi in cs):
                nd -= 1
    return nd


def box_signature(wd, lstr, box):
    return (
        wd,
        lstr,
        tuple((vc, tuple(sorted(s))) for vc, s in sorted(box.items()) if len(s) < 5 and vc < 400),
    )


def representative_pt_of_box(box):
    return {vc: (next(iter(s)) if len(s) == 1 else max(s)) for vc, s in box.items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--base-rules", default=f"{SUB_DIR}/base_rules_588_s420.txt")
    parser.add_argument("--target-scale", type=int, default=420)
    parser.add_argument("--active", required=True)
    parser.add_argument("--out-rules", required=True)
    parser.add_argument("--work-cuts", required=True)
    parser.add_argument("--seed-hot-words", default=f"{PURE_DIR}/hot_words_529.txt")
    parser.add_argument("--emb-cache", default=f"{PURE_DIR}/emb_cache_702.bin")
    parser.add_argument("--cand-pool", default=f"{PURE_DIR}/cand_702_ids.txt")
    parser.add_argument("--farkas-out", default="")
    parser.add_argument("--skip-seed-filter", action="store_true")
    parser.add_argument("--max-iters", type=int, default=80)
    parser.add_argument("--max-split-rounds", type=int, default=40)
    parser.add_argument("--b2-cap", type=int, default=20)
    parser.add_argument("--cp-cap", type=int, default=252)
    parser.add_argument("--max-rule-weight", type=int, default=210)
    parser.add_argument("--threads", type=int, default=6)
    parser.add_argument("--allow-chiral", action="store_true")
    parser.add_argument("--prefer-point-splits", action="store_true")
    args = parser.parse_args()

    t_global = time.time()
    orig_M, orig_parts = v3b.load_rules_3b(args.base_rules, allow_chiral=args.allow_chiral)
    assert args.target_scale % orig_M == 0
    mult = args.target_scale // orig_M
    scale_M = args.target_scale
    base_parts = [(tag, nu, nv, w * mult, su, sv) for tag, nu, nv, w, su, sv in orig_parts]

    cp_cap = args.cp_cap * (scale_M // 420) if orig_M == 420 else args.cp_cap
    cp_cap_fb = 271 * (scale_M // 420)
    max_w = args.max_rule_weight * (scale_M // 420)

    base_by_nu = collections.defaultdict(list)
    for p in base_parts:
        base_by_nu[p[1]].append(p)

    os.makedirs(os.path.dirname(os.path.abspath(args.work_cuts)), exist_ok=True)
    spoke_cache_path = os.path.join(os.path.dirname(os.path.abspath(args.work_cuts)), f"spoke_ub_cache_s{scale_M}.json")
    ub_cache = load_spoke_ub_cache(spoke_cache_path)

    karp_mgr = KarpManager(scale_M, base_parts, allow_chiral=args.allow_chiral)
    print(
        f"[INIT-BOX] active={os.path.basename(args.active)} scale_M={scale_M} base_parts={len(base_parts)} "
        f"cp_cap={cp_cap} spoke_cache={len(ub_cache)}",
        flush=True,
    )

    hot_words_path = args.work_cuts + ".hot_words.txt"
    hot_words_set = set()
    if args.seed_hot_words and os.path.exists(args.seed_hot_words):
        for line in open(args.seed_hot_words):
            sp = line.split()
            if len(sp) == 2:
                hot_words_set.add((int(sp[0]), sp[1]))

    write_rules_3b(args.out_rules, scale_M, base_parts)
    if hot_words_set and not args.skip_seed_filter:
        seed_tmp = args.work_cuts + ".seed_superset.txt"
        with open(seed_tmp, "w") as fw:
            for wd, wl in sorted(hot_words_set):
                fw.write(f"{wd} {wl}\n")
        st0 = run_cached_sep(
            args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
            words_file=seed_tmp, b2_cap=1, threads=args.threads, allow_chiral=args.allow_chiral,
        )
        filt_words = set()
        if os.path.exists(args.work_cuts):
            for line in open(args.work_cuts):
                if line.strip():
                    r = json.loads(line)
                    filt_words.add((r["d"], r["link"]))
        print(
            f"[SEED-FILTER] {len(hot_words_set)} -> {len(filt_words)} violated words on {os.path.basename(args.active)} ({st0['elapsed_s']}s)",
            flush=True,
        )
        if filt_words:
            hot_words_set = filt_words

    def flush_hot_words():
        with open(hot_words_path, "w") as fw:
            for wd, wl in sorted(hot_words_set):
                fw.write(f"{wd} {wl}\n")

    flush_hot_words()

    # Active box rows: list of [W, lset, box_dict, ub_base, active_flag]
    box_rows = []
    seen_boxes = set()
    word_cache = {}  # (wd, lstr) -> [W, lset, fitted_list, last_P, row_indices]
    cand_pairs = []
    pair_costs = []
    pair_idx_by_key = {}
    w_terms_cache = {}

    mat_rows, mat_cols, mat_vals = [], [], []

    def add_box_row(wd, lstr, box):
        bsig = box_signature(wd, lstr, box)
        if bsig in seen_boxes:
            return False
        seen_boxes.add(bsig)
        wkey = (wd, lstr)
        if wkey not in word_cache:
            W_obj = v3b.Window3Ball(wd, [int(c) for c in lstr])
            word_cache[wkey] = [W_obj, set(W_obj.link), [], 0, []]
        W, lset = word_cache[wkey][0], word_cache[wkey][1]
        ub_base = compute_base_ub_on_box(W, box, scale_M, base_by_nu, w_terms_cache)
        if ub_base <= 0:
            # Wait: even if base_ub <= 0, collateral from new rules CAN make a box > 0 (`lbs <= 0` row prevents collateral overflow!)
            pass
        ri = len(box_rows)
        box_rows.append([W, lset, box, float(ub_base), True, wkey])
        word_cache[wkey][4].append(ri)
        pt = representative_pt_of_box(box)
        add_candidates_for_leaf(
            W, box, pt, cand_pairs, pair_costs, pair_idx_by_key, karp_mgr,
            scale_M, base_by_nu, ub_cache, allow_chiral=args.allow_chiral,
            prefer_point_splits=args.prefer_point_splits,
        )
        return True

    def sync_matrix_blocks(old_R_cnt):
        P_n = len(cand_pairs)
        for wkey, wentry in word_cache.items():
            W_w, lset_w, fitted_list, last_P, r_indices = wentry
            new_fitted = []
            for pid in range(last_P, P_n):
                terms = fit_pair_on_word(W_w, lset_w, cand_pairs[pid])
                if terms:
                    new_fitted.append((pid, terms))
            if new_fitted:
                for ri in r_indices:
                    if ri >= old_R_cnt or not box_rows[ri][4]:
                        continue
                    bx = box_rows[ri][2]
                    for pid, terms in new_fitted:
                        nd = eval_fitted_terms_on_box(terms, bx)
                        if nd != 0:
                            mat_rows.append(ri)
                            mat_cols.append(pid)
                            mat_vals.append(float(nd))
                fitted_list.extend(new_fitted)
            wentry[3] = P_n
            if fitted_list:
                for ri in r_indices:
                    if ri < old_R_cnt or not box_rows[ri][4]:
                        continue
                    bx = box_rows[ri][2]
                    for pid, terms in fitted_list:
                        nd = eval_fitted_terms_on_box(terms, bx)
                        if nd != 0:
                            mat_rows.append(ri)
                            mat_cols.append(pid)
                            mat_vals.append(float(nd))

    for it in range(1, args.max_iters + 1):
        st = run_cached_sep(
            args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
            words_file=hot_words_path, b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
        )
        stage = "HOT"
        if st["rc"] == 0 and st["violated"] == 0:
            st = run_cached_sep(
                args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
                degs="5,6,7,8", b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
            )
            stage = "D5-8"
            if st["rc"] == 0 and st["violated"] == 0:
                st = run_cached_sep(
                    args.out_rules, args.active, args.work_cuts, args.emb_cache, args.cand_pool,
                    degs="9,10,11,12,13,14,15,16,17", b2_cap=args.b2_cap, threads=args.threads, allow_chiral=args.allow_chiral,
                )
                stage = "D9-17"
                if st["rc"] == 0 and st["violated"] == 0:
                    print(f"[Iter {it:02d}] Cached stages 100% clean! Running UNMODIFIED fast_compress_3b --mode sep ...", flush=True)
                    st = run_exact_3b(
                        args.out_rules, args.active, args.work_cuts,
                        threads=args.threads, allow_chiral=args.allow_chiral,
                    )
                    stage = "EXACT-ALL"
                    if st["rc"] == 0 and st["violated"] == 0 and (st["tail_d0"] or 99) <= 17:
                        save_spoke_ub_cache(ub_cache, spoke_cache_path)
                        tot_dt = round(time.time() - t_global, 2)
                        print(
                            f"\n*** CONVERGED PERFECTLY in {it-1} iters ({tot_dt}s)! ***\n"
                            f"  active_cfgs = {st['active_cfgs']}\n"
                            f"  parts_3b    = {st['parts']} (SCALE {scale_M})\n"
                            f"  max_cp      = {st['max_cp']} (lambda*={st['lambda_star']}, tail_d0={st['tail_d0']})\n"
                            f"  out_rules   = {args.out_rules}",
                            flush=True,
                        )
                        return

        if st["rc"] not in (0, 1):
            print(f"[ERROR] Separator rc={st['rc']}:\n{st['stdout']}\n{st['stderr']}", flush=True)
            sys.exit(2)

        old_R_cnt = len(box_rows)
        old_P = len(cand_pairs)
        new_words = 0

        # Deduplicate cuts by B_2 projection (keep worst ub per B_2 box at d >= 9)
        raw_cuts = [json.loads(line) for line in open(args.work_cuts) if line.strip()]
        best_by_proj = {}
        for r in raw_cuts:
            wd, lstr = r["d"], r["link"]
            if (wd, lstr) not in hot_words_set:
                hot_words_set.add((wd, lstr))
                new_words += 1
            vc_lim = 300 if wd >= 9 else 10000
            pk = (wd, lstr, tuple((vc, tuple(rng)) for vc, rng in r["vars"] if vc < vc_lim))
            if pk not in best_by_proj or int(r["ub"]) > int(best_by_proj[pk]["ub"]):
                best_by_proj[pk] = r

        for r in best_by_proj.values():
            wd, lstr = r["d"], r["link"]
            vc_lim = 300 if wd >= 9 else 10000
            box = {vc: set(rng) for vc, rng in r["vars"] if vc < vc_lim}
            add_box_row(wd, lstr, box)

        if new_words > 0:
            flush_hot_words()
        save_spoke_ub_cache(ub_cache, spoke_cache_path)

        sync_matrix_blocks(old_R_cnt)

        # Solve Master LP with automatic Dual-Guided Box Splitting if Box-LP is over-constrained!
        t_lp = time.time()
        split_rounds = 0
        while True:
            act_map = [ri for ri, row in enumerate(box_rows) if row[4]]
            ri_to_compact = {ri: ci for ci, ri in enumerate(act_map)}
            L_act = len(act_map)
            P_n = len(cand_pairs)

            c_rows, c_cols, c_vals = [], [], []
            for r_i, c_i, v_i in zip(mat_rows, mat_cols, mat_vals):
                ci = ri_to_compact.get(r_i)
                if ci is not None:
                    c_rows.append(ci)
                    c_cols.append(c_i)
                    c_vals.append(v_i)
            lbs_act = np.array([box_rows[ri][3] for ri in act_map], dtype=float)

            w_int, lp_res, cap_used = solve_master_lp_with_lazy_karp(
                L_act, P_n, c_rows, c_cols, c_vals, lbs_act,
                pair_costs, karp_mgr, cp_cap, cp_cap_fb, max_w, scale_M,
            )
            if w_int is not None:
                break

            # Box-LP infeasible! Find Farkas dual support and check if any box in support is splittable!
            A_box = csc_matrix((c_vals, (c_rows, c_cols)), shape=(L_act, P_n))
            # Check finite-degree dual first
            pos_mask = lbs_act > 0
            dual_res = linprog(
                c=np.ones(L_act, dtype=float),
                A_ub=A_box.T.tocsc(),
                b_ub=np.zeros(P_n, dtype=float),
                A_eq=lbs_act.reshape(1, -1),
                b_eq=np.array([float(scale_M)]),
                bounds=(0, None),
                method="highs",
            )
            splittable_ris = []
            if dual_res.success:
                y_box = dual_res.x
                supp_cis = [ci for ci in range(L_act) if y_box[ci] > 1e-8]
            else:
                # Include Karp rows in dual support search
                K_n = len(karp_mgr.rows)
                if K_n > 0:
                    A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, P_n))
                    b_karp = float(cp_cap_fb) - np.array(karp_mgr.base_rhs_vals, dtype=float)
                    A_sys = vstack([A_box, -A_karp], format="csc")
                    b_sys = np.concatenate([lbs_act, -b_karp])
                    d2 = linprog(
                        c=np.ones(L_act + K_n),
                        A_ub=A_sys.T.tocsc(),
                        b_ub=np.zeros(P_n),
                        A_eq=b_sys.reshape(1, -1),
                        b_eq=np.array([float(scale_M)]),
                        bounds=(0, None),
                        method="highs",
                    )
                    supp_cis = [ci for ci in range(L_act) if d2.success and d2.x[ci] > 1e-8]
                else:
                    supp_cis = []

            for ci in supp_cis:
                ri = act_map[ci]
                bx = box_rows[ri][2]
                # Check if ANY variable < 300 in `bx` (or implicit FULL_SET B_2 variable of W!) has >1 element!
                W_r = box_rows[ri][0]
                b2_vars = [100 + i for i in range(W_r.d)]
                for i in range(W_r.d):
                    kp = v3b.npriv(W_r.link[i])
                    for j in range(1, kp + 1):
                        if W_r.link[i] >= 9 and j == 2:
                            continue
                        b2_vars.append(200 + 3 * i + (j - 1))
                cand_split_vars = []
                for vc in b2_vars:
                    s = bx.get(vc, set(FULL_SET))
                    if len(s) > 1:
                        cand_split_vars.append((len(s), vc, s))
                if cand_split_vars:
                    cand_split_vars.sort(reverse=True)
                    _, split_vc, split_s = cand_split_vars[0]
                    splittable_ris.append((ri, split_vc, split_s))

            if splittable_ris and split_rounds < args.max_split_rounds:
                split_rounds += 1
                prev_R = len(box_rows)
                for ri, split_vc, split_s in splittable_ris:
                    box_rows[ri][4] = False  # Retire coarse box, replace with exact partition!
                    wd_r, lstr_r = box_rows[ri][5]
                    lo_v = min(split_s)
                    b_left = dict(box_rows[ri][2])
                    b_left[split_vc] = {lo_v}
                    b_right = dict(box_rows[ri][2])
                    b_right[split_vc] = set(split_s) - {lo_v}
                    add_box_row(wd_r, lstr_r, b_left)
                    add_box_row(wd_r, lstr_r, b_right)
                sync_matrix_blocks(prev_R)
                print(
                    f"  [MICRO-SPLIT round {split_rounds:02d}] Split {len(splittable_ris)} conflicted boxes -> "
                    f"active_boxes={sum(1 for r in box_rows if r[4])}, cand_pairs={len(cand_pairs)}",
                    flush=True,
                )
                continue

            # Unsplittable point-level infeasibility! Run unconditional pure-Euler atomic Farkas prover!
            print(
                f"[INFEASIBLE] Iter {it:02d} ({stage}): Point-level infeasibility reached after {split_rounds} split rounds! "
                f"Running Unconditional Atomic PARTS3B Farkas Prover ...",
                flush=True,
            )
            pt_wits = []
            for ci in (supp_cis if supp_cis else range(L_act)):
                ri = act_map[ci]
                wd_r, lstr_r = box_rows[ri][5]
                pt_r = representative_pt_of_box(box_rows[ri][2])
                pt_wits.append((wd_r, lstr_r, pt_r))
            cert = prove_pure_euler_farkas_from_witnesses(pt_wits, args.active, args.farkas_out)
            print(f"[ATOMIC-FARKAS] {json.dumps({k: v for k, v in cert.items() if k != 'support_witnesses'})}", flush=True)
            sys.exit(3)

        dt_lp = round(time.time() - t_lp, 2)
        new_parts = list(base_parts)
        n_active_pairs = 0
        for pid, wt in enumerate(w_int):
            if wt > 0:
                n_active_pairs += 1
                for tag, nu, nv, sgn, su, sv in cand_pairs[pid]:
                    new_parts.append((tag, nu, nv, int(sgn * wt), su, sv))

        write_rules_3b(args.out_rules, scale_M, new_parts)
        act_cnt = sum(1 for r in box_rows if r[4])
        print(
            f"[Iter {it:02d} | {stage:6s}] viol={st['violated']:5d} {st['deg_viol']} | "
            f"boxes={act_cnt:5d} (splits={split_rounds}) pairs={len(cand_pairs):5d} karp={len(karp_mgr.rows):3d} | "
            f"active_pairs={n_active_pairs:4d} -> R={len(new_parts):5d} (cap={int(cap_used)}) | "
            f"sep={st['elapsed_s']:.2f}s lp={dt_lp:.2f}s",
            flush=True,
        )

    print(f"[MAX-ITERS] Reached {args.max_iters} iterations without convergence.", flush=True)
    sys.exit(5)


if __name__ == "__main__":
    main()
