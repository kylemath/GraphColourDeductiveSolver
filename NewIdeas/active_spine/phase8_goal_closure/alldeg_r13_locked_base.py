#!/usr/bin/env python3
"""
Honest, ZERO-CHEATING all-degree r_max <= 13 4CT test on Vulcan!
Key fix vs. Wave 1/2: `unlock_base = False` locks ALL 383 verified sub582 base rules
(incl. BASE_7 = 84, lambda* = 252, d=5: 0/377, d=6: 0/1505, d=9..16: 0/6457!),
so the LP can NEVER steal 28/420 from d=5!
Also verifies FULL D5-8 (33,172w) if HOT(222w) hits 0!
"""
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
    ap.add_argument("--max-iters", type=int, default=20)
    ap.add_argument("--time-budget", type=float, default=2400.0)
    args = ap.parse_args()

    t0 = time.perf_counter()
    res_dir = HERE / "results"; res_dir.mkdir(exist_ok=True)
    bin_path = HERE / "referee_r13_alldeg"
    pool_path, act_path, confs = drv.build_unified_r13_pool()
    active_fast_cfgs = [FastCfgPy(u, confs[u][0]) for u in range(len(confs))]

    seed_rules = HERE / "verified_dec2hop_rules_C582_champ_583to582_drop239_fb.txt"
    scale_M = 420; cp_cap = 252.0
    work_rules = res_dir / "checkpoint_alldeg_r13_locked_rules.txt"
    work_cuts = HERE / "tmp_locked_cuts.jsonl"
    work_sum = HERE / "tmp_locked_sum.json"
    work_hot = HERE / "tmp_locked_hot.txt"
    work_rules.write_text(seed_rules.read_text())

    # Initial D7-8 scan (already know 222 words from Wave 1, run fresh to get exact cuts!)
    st0 = drv.run_sep(bin_path, pool_path, work_rules, act_path, work_cuts, work_sum, args.threads, degs="7,8", max_emit=240)
    print(f"Initial locked D7-8 scan: viol={st0.get('violated_boxes')} ({st0.get('violated_words')}w) in {st0.get('elapsed_s')}s", flush=True)
    hot_words: Set[Tuple[int, str]] = set()
    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln); hot_words.add((rec["d"], rec["link"]))

    cand_cols, col_costs, col_idx, karp_mgr, w0_anchor = drv.build_base_from_rules(work_rules, scale_M)
    last_w_sol = w0_anchor.copy()
    all_leaves, rhs_list, seen_pts = [], [], set()
    pmat = bch.MultiPointMatrix2B()
    history = []; certified_d5_8 = False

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
        if it == 1:
            st = st0
        else:
            work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
            st = drv.run_sep(bin_path, pool_path, work_rules, act_path, work_cuts, work_sum, args.threads, words_file=work_hot, max_emit=220)
        stage = f"LOCKED({len(hot_words)}w)"
        if st["rc"] == 0 and st["violated_boxes"] == 0:
            print(f"*** [IT {it:02d}] LOCKED HOT == 0!! SWEEPING FULL D5-8 (33,172w)!! ***", flush=True)
            st = drv.run_sep(bin_path, pool_path, work_rules, act_path, work_cuts, work_sum, args.threads, degs="5,6,7,8", max_emit=220)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                certified_d5_8 = True
                print(f"*** [IT {it:02d}] HONEST LOCKED-BASE FULL D5-8 == 0!! (lambda*=252, BASE_7=84!) ***", flush=True)
                history.append({"it": it, "stage": "D5_8_ZERO", "viol": 0, "words": 0})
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

        batch_lim = 200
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
            for vc_raw, cls_raw in rec["vars"]:
                vc = int(vc_raw); s_cls = sorted(int(x) for x in cls_raw)
                box[vc] = set(s_cls); pt_lo[vc] = s_cls[0]; pt_hi[vc] = s_cls[-1]
            add_leaf_if_new(wd, lstr, wentry, pt_hi, 9)
            if wd <= 6:
                add_leaf_if_new(wd, lstr, wentry, pt_lo, 5)
            if len(cand_cols) < 22000:
                bch.add_candidates_laser(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr, include_pt=False)
                if wd in (7, 8) and len(cand_cols) < 18000:
                    pd2.add_dec_2hop_candidates(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr)

        pmat.sync(all_leaves, old_L, cand_cols)
        # KEY FIX: unlock_base = False locks ALL 383 verified sub582 base rules!
        w_sol, msg = bch.solve_gentle_proximal_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol, unlock_base=False,
        )
        history.append({"it": it, "stage": stage, "viol": vb, "words": vw, "leaves": len(all_leaves), "cols": len(cand_cols), "msg": msg})
        print(f"  [IT {it:02d} {stage:12s}] viol={vb:6d} ({vw:3d}w) | L={len(all_leaves):4d} C={len(cand_cols):5d} | {msg}", flush=True)
        if w_sol is None:
            print(f"  [STOP] Locked-base LP infeasible/failed at IT {it}: {msg}", flush=True)
            break
        last_w_sol = w_sol
        sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(cand_cols, w_sol))
        (res_dir / "vulcan_alldeg_r13_locked_summary.json").write_text(
            json.dumps({"certified_d5_8": certified_d5_8, "history": history, "elapsed_s": round(time.perf_counter()-t0, 1)}, indent=2)
        )

    (res_dir / "vulcan_alldeg_r13_locked_summary.json").write_text(
        json.dumps({"certified_d5_8": certified_d5_8, "history": history, "elapsed_s": round(time.perf_counter()-t0, 1)}, indent=2)
    )


if __name__ == "__main__":
    main()
