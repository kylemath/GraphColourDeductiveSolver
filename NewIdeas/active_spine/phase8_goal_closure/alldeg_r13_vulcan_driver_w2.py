#!/usr/bin/env python3
"""Wave 2 continuation of all-degree r_max <= 13 4CT closure on Vulcan (seeded from Wave 1 checkpoint!)."""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, Set, Tuple
import numpy as np

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import alldeg_r13_vulcan_driver as drv  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import probe_dec_2hop_sub583 as pd2  # noqa: E402


def main() -> None:
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--max-iters", type=int, default=60)
    ap.add_argument("--time-budget", type=float, default=3200.0)
    args = ap.parse_args()

    t0 = time.perf_counter()
    res_dir = HERE / "results"; res_dir.mkdir(exist_ok=True)
    bin_path = HERE / "referee_r13_alldeg"
    pool_path, act_path, confs = drv.build_unified_r13_pool()
    active_fast_cfgs = [FastCfgPy(u, confs[u][0]) for u in range(len(confs))]

    seed_rules = res_dir / "checkpoint_alldeg_r13_rules.txt"
    scale_M = 420; cp_cap = 252.0
    work_rules = res_dir / "checkpoint_alldeg_r13_w2_rules.txt"
    work_cuts = HERE / "tmp_vulcan_w2_cuts.jsonl"
    work_sum = HERE / "tmp_vulcan_w2_sum.json"
    work_hot = HERE / "tmp_vulcan_w2_hot.txt"
    work_rules.write_text(seed_rules.read_text())

    # Start immediately from the 2 remaining Wave 1 hot words (fast 2-word scan!).
    # Once HOT(2w) hits 0, automatically sweeps FULL D5-8 (33,172w) and D9-14 (6,457w)!
    hot_words: Set[Tuple[int, str]] = {(7, "5566776"), (7, "5676776")}
    cand_cols, col_costs, col_idx, karp_mgr, w0_anchor = drv.build_base_from_rules(work_rules, scale_M)
    last_w_sol = w0_anchor.copy()
    all_leaves, rhs_list, seen_pts = [], [], set()
    pmat = bch.MultiPointMatrix2B()
    active_reqs_cache: Dict[Tuple[int, str], list] = {}
    history = []; certified_all = False

    def add_leaf_if_new(wd, lstr, wentry, pt_map, def_val):
        sig = (wd, lstr, def_val, tuple(sorted((vc, v) for vc, v in pt_map.items() if v != def_val)))
        if sig in seen_pts: return False
        seen_pts.add(sig)
        li = len(all_leaves); all_leaves.append((wd, lstr, dict(pt_map), def_val))
        rhs_list.append(float(scale_M * (6 - wd))); wentry[3].append(li)
        return True

    def compact_columns():
        nonlocal cand_cols, col_costs, col_idx, karp_mgr, w0_anchor, last_w_sol, pmat
        cand_cols, col_costs, col_idx, karp_mgr, w0_anchor = drv.build_base_from_rules(work_rules, scale_M)
        last_w_sol = w0_anchor.copy()
        pmat = bch.MultiPointMatrix2B()
        for li, (wd, lstr, _, _) in enumerate(all_leaves):
            pmat.ensure_word(wd, lstr)[3].append(li)
        pmat.sync(all_leaves, 0, cand_cols)
        print(f"  [COMPACT] -> {len(cand_cols)} active cols, {len(all_leaves)} leaves", flush=True)

    for it in range(1, args.max_iters + 1):
        if time.perf_counter() - t0 > args.time_budget:
            break
        work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
        st = drv.run_sep(bin_path, pool_path, work_rules, act_path, work_cuts, work_sum, args.threads, words_file=work_hot, max_emit=600)
        stage = f"HOT({len(hot_words)}w)"
        if st["rc"] == 0 and st["violated_boxes"] == 0:
            print(f"*** [IT {it:02d}] HOT({len(hot_words)}w) == 0!! SWEEPING FULL D5-8 (33,172 words)!! ***", flush=True)
            st = drv.run_sep(bin_path, pool_path, work_rules, act_path, work_cuts, work_sum, args.threads, degs="5,6,7,8", max_emit=300)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                print(f"*** [IT {it:02d}] FULL D5-8 == 0!! SWEEPING FULL D9-14 (6,457 words)!! ***", flush=True)
                st = drv.run_sep(bin_path, pool_path, work_rules, act_path, work_cuts, work_sum, args.threads, degs="9,10,11,12,13,14", max_emit=200)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_rul = res_dir / "verified_alldeg_r13_rules.txt"
                    _, final_parts = sh.load_rules_3b(work_rules)
                    g = scale_M
                    for _, _, _, w, _, _ in final_parts:
                        g = math.gcd(g, abs(w))
                    if g > 1:
                        final_parts = [(tg, nu, nv, w // g, su, sv) for tg, nu, nv, w, su, sv in final_parts]
                        sh.write_rules_3b(out_rul, scale_M // g, final_parts)
                    else:
                        out_rul.write_text(work_rules.read_text())
                    print(f"*** HISTORIC: ALL-DEGREE r_max <= 13 4CT CLOSED TO 0 VIOLATIONS ACROSS ALL 39,629 WORDS!! R={len(final_parts)}, scale={scale_M//g}, tail_d0={st.get('tail_d0')} ***", flush=True)
                    certified_all = True
                    history.append({"it": it, "stage": "ALL_CLOSED_D5_16", "viol": 0, "words": 0, "R": len(final_parts), "scale_M": scale_M // g})
                    break

        vb = int(st.get("violated_boxes", -1)); vw = int(st.get("violated_words", -1))
        raw_all = [json.loads(ln) for ln in work_cuts.read_text().splitlines() if ln.strip()] if work_cuts.exists() else []
        by_wk = {}
        for rec in raw_all:
            wk = (rec["d"], rec["link"]); hot_words.add(wk); by_wk.setdefault(wk, []).append(rec)
        for wl in by_wk.values():
            wl.sort(key=lambda r: -r.get("ub", 0))
        if len(cand_cols) > 15000:
            compact_columns()

        batch_lim = 400
        raw_recs = []; rk = 0
        while len(raw_recs) < batch_lim:
            any_a = False
            for wk in sorted(by_wk.keys()):
                if rk < len(by_wk[wk]):
                    raw_recs.append(by_wk[wk][rk]); any_a = True
                    if len(raw_recs) >= batch_lim:
                        break
            if not any_a:
                break
            rk += 1

        old_L = len(all_leaves)
        for rec in raw_recs:
            wd, lstr = rec["d"], rec["link"]
            wentry = pmat.ensure_word(wd, lstr)
            box, pt_hi, pt_lo = {}, {}, {}
            var_dom_list, grid_sz = [], 1
            for vc_raw, cls_raw in rec["vars"]:
                vc = int(vc_raw); s_cls = sorted(int(x) for x in cls_raw)
                box[vc] = set(s_cls); pt_lo[vc] = s_cls[0]; pt_hi[vc] = s_cls[-1]
                if len(s_cls) > 1:
                    var_dom_list.append((vc, s_cls)); grid_sz *= len(s_cls)
            add_leaf_if_new(wd, lstr, wentry, pt_hi, 9)
            if wd <= 6:
                add_leaf_if_new(wd, lstr, wentry, pt_lo, 5)
            elif vb <= 128 and 1 < grid_sz <= 64 and wd <= 8:
                if (wd, lstr) not in active_reqs_cache:
                    active_reqs_cache[(wd, lstr)] = sh.find_cfg_reqs_on_word(wentry[0], active_fast_cfgs)
                act_reqs = active_reqs_cache[(wd, lstr)]
                vcs_m = [vc for vc, _ in var_dom_list]; doms_m = [sc for _, sc in var_dom_list]
                added_i = 0
                for combo in itertools.product(*doms_m):
                    pt_c = dict(pt_hi)
                    for vc_k, val_k in zip(vcs_m, combo):
                        pt_c[vc_k] = val_k
                    if not pd2.pt_hits_any_req(pt_c, 9, act_reqs):
                        if add_leaf_if_new(wd, lstr, wentry, pt_c, 9):
                            added_i += 1
                            if added_i >= 10:
                                break
            if len(cand_cols) < 22000:
                bch.add_candidates_laser(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr, include_pt=False)
                if wd in (7, 8) and len(cand_cols) < 18000:
                    pd2.add_dec_2hop_candidates(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr)

        pmat.sync(all_leaves, old_L, cand_cols)
        w_sol, msg = bch.solve_gentle_proximal_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol, unlock_base=True,
        )
        history.append({"it": it, "stage": stage, "viol": vb, "words": vw, "leaves": len(all_leaves), "cols": len(cand_cols), "msg": msg})
        print(f"  [IT {it:02d} {stage:10s}] viol={vb:6d} ({vw:3d}w) | L={len(all_leaves):4d} C={len(cand_cols):5d} | {msg}", flush=True)
        if w_sol is None:
            break
        last_w_sol = w_sol
        sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(cand_cols, w_sol))
        (res_dir / "vulcan_alldeg_r13_w2_summary.json").write_text(
            json.dumps({"certified_all": certified_all, "history": history, "elapsed_s": round(time.perf_counter()-t0, 1)}, indent=2)
        )

    (res_dir / "vulcan_alldeg_r13_w2_summary.json").write_text(
        json.dumps({"certified_all": certified_all, "history": history, "elapsed_s": round(time.perf_counter()-t0, 1)}, indent=2)
    )


if __name__ == "__main__":
    main()
