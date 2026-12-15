#!/usr/bin/env python3
"""
Dedicated High-Headroom DEC 2-Hop Sniper on RSST `cid = 239`
(`NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/sniper_dec2hop_drop239.py`)

In `probe_dec_2hop_sub583.py`, `pureRSST_drop239` cleared ALL of `D5-8` (`d = 5, 6, 7, 8`) to `0`
violated boxes at Iteration 7, then reached `64` boxes on `1` single word of `D5-8` at Iteration 9,
and only halted at Iteration 10/11 because `len(cand_cols) = 44,904` hit the conservative `42,000`
cutoff. This dedicated sniper raises `max_cols = 140,000` (`< 900 MB` RAM, `--threads 2`, `nice -n 10`)
and `max_iters = 32` to test whether `cid = 239` closes all the way to `0` boxes across all `d = 5..17`
(`tail_d0 <= 15`, `no_ext = True` 100% Lean-kernel compatible!) on:
  1. Pure-RSST `N = 584 -> 583 ⊂ 633` (`0` custom configs!), and
  2. Bundled Champion `N = 583 -> 582` (`51` below RSST's `633`)!
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))
sys.path.insert(0, str(HERE))

from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import probe_dec_2hop_sub583 as pd2  # noqa: E402

SUMMARY_JSON = HERE / "sniper_dec2hop_drop239_summary.json"


def run_sniper_239(
    label: str,
    seed_act_path: Path,
    seed_rul_path: Path,
    drop_cid: int,
    hot_init: Set[Tuple[int, str]],
    confs: list,
    unlock_base: bool,
    max_iters: int = 32,
    max_cols: int = 140000,
    max_leaves: int = 10000,
) -> Dict[str, Any]:
    t0 = time.time()
    scale_M = 420
    cp_cap = 252.0

    base_act = {int(x) for x in seed_act_path.read_text().split()}
    assert drop_cid in base_act, f"cid={drop_cid} not in {seed_act_path.name}"
    target_active_ids = base_act - {drop_cid}
    active_fast_cfgs = [FastCfgPy(u, confs[u][0]) for u in sorted(target_active_ids)]

    work_active = HERE / f"tmp_sn239_{label}_act.txt"
    work_rules = HERE / f"tmp_sn239_{label}_rul.txt"
    work_cuts = HERE / f"tmp_sn239_{label}_cuts.jsonl"
    work_sum = HERE / f"tmp_sn239_{label}_sum.json"
    work_hot = HERE / f"tmp_sn239_{label}_hot.txt"

    def cleanup() -> None:
        for p in (work_active, work_rules, work_cuts, work_sum, work_hot):
            p.unlink(missing_ok=True)

    work_active.write_text("".join(f"{c}\n" for c in sorted(target_active_ids)))

    orig_M, orig_parts = sh.load_rules_3b(seed_rul_path)
    mult = scale_M // orig_M
    karp_mgr = sh.Pure2BKarpManager()
    cand_cols: List[List[sh.Part3B]] = []
    col_costs: List[float] = []
    col_idx: Dict[tuple, int] = {}
    init_w_map: Dict[int, float] = {}

    sh._FORBIDDEN_NEG_BASE.clear()
    for _, nu, nv, w_raw, su, sv in orig_parts:
        if w_raw == 0:
            continue
        sgn = 1 if w_raw > 0 else -1
        w_scaled = abs(w_raw) * mult
        if nv == 0:
            sh.register_single_2b(nu, sgn, su, 0.01, cand_cols, col_costs, col_idx, karp_mgr, prefix="BASE")
            canon = min(("SINGLE", nu, sgn, su), ("SINGLE", nu, sgn, sh.mirror_subs_u(su)))
        else:
            sh.register_closed_b2(nu, nv, sgn, su, sv, 0.01, cand_cols, col_costs, col_idx, karp_mgr, prefix="BASECB")
            canon = min(("CB2", nu, nv, sgn, su, sv), ("CB2", nu, nv, sgn, sh.mirror_subs_u(su), sh.mirror_subs_v(sv)))
        pid = col_idx[canon]
        init_w_map[pid] = init_w_map.get(pid, 0.0) + float(w_scaled) / float(len(cand_cols[pid]))

    B_n = len(cand_cols)
    w0_anchor = np.zeros(B_n, dtype=float)
    for pid, val in init_w_map.items():
        w0_anchor[pid] = val
    karp_mgr.seed_all_default_5grams()
    last_w_sol = w0_anchor.copy()
    sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(cand_cols, w0_anchor))

    hot_words: Set[Tuple[int, str]] = set(hot_init)
    s_degs = sh.seed_degs_for_drops(confs, [drop_cid])
    st0 = pd2.run_sep_gentle(work_rules, work_active, work_cuts, work_sum, degs=s_degs, max_emit=160, no_ext=True)
    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln)
                hot_words.add((rec["d"], rec["link"]))

    seed_vboxes = int(st0.get("violated_boxes", -1))
    seed_vwords = int(st0.get("violated_words", -1))
    print(
        f"\n=== [SNIPER-239:{label}] C={len(target_active_ids)} (prev={len(base_act)}) | "
        f"unlock_base={unlock_base} | seed_viol={seed_vboxes} ({seed_vwords}w) ===",
        flush=True,
    )

    all_leaves: List[Tuple[int, str, Dict[int, int], int]] = []
    rhs_list: List[float] = []
    seen_pts: Set[Tuple[int, str, int, Tuple[Tuple[int, int], ...]]] = set()
    pmat = bch.MultiPointMatrix2B()
    active_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    min_d58_boxes = 999999
    min_d58_words = 999999
    last_residual_words: List[str] = []

    def add_leaf_if_new(wd: int, lstr: str, wentry: list, pt_map: Dict[int, int], def_val: int) -> bool:
        sig = (wd, lstr, def_val, tuple(sorted((vc, v) for vc, v in pt_map.items() if v != def_val)))
        if sig in seen_pts:
            return False
        seen_pts.add(sig)
        li = len(all_leaves)
        all_leaves.append((wd, lstr, dict(pt_map), def_val))
        rhs_list.append(float(scale_M * (6 - wd)))
        wentry[3].append(li)
        return True

    for it in range(1, max_iters + 1):
        work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
        st = pd2.run_sep_gentle(work_rules, work_active, work_cuts, work_sum, words_file=work_hot, max_emit=200, no_ext=True)
        stage = f"HOT({len(hot_words)}w)"

        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = pd2.run_sep_gentle(work_rules, work_active, work_cuts, work_sum, degs="5,6,7,8", max_emit=160, no_ext=True)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                min_d58_boxes = 0
                min_d58_words = 0
                st = pd2.run_sep_gentle(work_rules, work_active, work_cuts, work_sum, degs="9,10,11,12,13,14", max_emit=160, no_ext=True)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_act = HERE / f"verified_dec2hop_active_C{len(target_active_ids)}_{label}.txt"
                    out_rul = HERE / f"verified_dec2hop_rules_C{len(target_active_ids)}_{label}.txt"
                    out_act.write_text("".join(f"{c}\n" for c in sorted(target_active_ids)))
                    _, final_parts = sh.load_rules_3b(work_rules)
                    g = scale_M
                    for _, _, _, w, _, _ in final_parts:
                        g = math.gcd(g, abs(w))
                    if g > 1:
                        final_parts = [(tg, nu, nv, w // g, su, sv) for tg, nu, nv, w, su, sv in final_parts]
                        sh.write_rules_3b(out_rul, scale_M // g, final_parts)
                    else:
                        out_rul.write_text(work_rules.read_text())
                    st_full = pd2.run_sep_gentle(out_rul, out_act, work_cuts, work_sum, max_emit=8, no_ext=True)
                    if st_full["rc"] == 0 and st_full["violated_boxes"] == 0 and st_full["tail_d0"] <= 15:
                        cleanup()
                        dt = round(time.time() - t0, 2)
                        print(
                            f"  *** [SNIPER-239 CERTIFIED WIN! C={len(target_active_ids)}] "
                            f"R={st_full['parts']} SCALE={st_full['scale_M']} max_cp={st_full['max_cp']} tail_d0={st_full['tail_d0']} ({dt}s) ***",
                            flush=True,
                        )
                        return {
                            "label": label,
                            "status": "CERTIFIED_ZERO_BOXES",
                            "N": len(target_active_ids),
                            "R": st_full["parts"],
                            "scale_M": st_full["scale_M"],
                            "max_cp": st_full["max_cp"],
                            "tail_d0": st_full["tail_d0"],
                            "iters": it,
                            "elapsed_s": dt,
                            "active_file": out_act.name,
                            "rules_file": out_rul.name,
                        }
                    out_act.unlink(missing_ok=True)
                    out_rul.unlink(missing_ok=True)

        vb_now = int(st.get("violated_boxes", 999999))
        vw_now = int(st.get("violated_words", 999999))
        if stage == "D5-8":
            if vb_now < min_d58_boxes:
                min_d58_boxes = vb_now
                min_d58_words = vw_now

        if len(all_leaves) > max_leaves or len(cand_cols) > max_cols:
            print(f"  [SN239 {it:02d}] Reached budget cap (leaves={len(all_leaves)}, cols={len(cand_cols)}).", flush=True)
            break

        raw_all = [json.loads(ln) for ln in work_cuts.read_text().splitlines() if ln.strip()]
        by_wk: Dict[Tuple[int, str], List[dict]] = {}
        for rec in raw_all:
            wk = (rec["d"], rec["link"])
            hot_words.add(wk)
            by_wk.setdefault(wk, []).append(rec)
        last_residual_words = sorted([f"{w[0]}:{w[1]}" for w in by_wk.keys()])[:12]
        for wl_k in by_wk.values():
            wl_k.sort(key=lambda r: -r.get("ub", 0))

        raw_recs: List[dict] = []
        rk = 0
        while len(raw_recs) < 180:
            any_a = False
            for wk in sorted(by_wk.keys()):
                if rk < len(by_wk[wk]):
                    raw_recs.append(by_wk[wk][rk])
                    any_a = True
                    if len(raw_recs) >= 180:
                        break
            if not any_a:
                break
            rk += 1

        old_L = len(all_leaves)
        for rec in raw_recs:
            wd, lstr = rec["d"], rec["link"]
            wentry = pmat.ensure_word(wd, lstr)
            box: Dict[int, Set[int]] = {}
            pt_hi: Dict[int, int] = {}
            pt_lo: Dict[int, int] = {}
            var_dom_list: List[Tuple[int, List[int]]] = []
            grid_sz = 1
            for vc_raw, cls_raw in rec["vars"]:
                vc = int(vc_raw)
                s_cls = sorted(int(x) for x in cls_raw)
                box[vc] = set(s_cls)
                pt_lo[vc] = s_cls[0]
                pt_hi[vc] = s_cls[-1]
                if len(s_cls) > 1:
                    var_dom_list.append((vc, s_cls))
                    grid_sz *= len(s_cls)

            add_leaf_if_new(wd, lstr, wentry, pt_hi, 9)
            if vb_now <= 96 and 1 < grid_sz <= 64 and wd <= 8:
                if (wd, lstr) not in active_reqs_cache:
                    active_reqs_cache[(wd, lstr)] = sh.find_cfg_reqs_on_word(wentry[0], active_fast_cfgs)
                act_reqs = active_reqs_cache[(wd, lstr)]
                vcs_m = [vc for vc, _ in var_dom_list]
                doms_m = [s_cls for _, s_cls in var_dom_list]
                added_int = 0
                for combo in itertools.product(*doms_m):
                    pt_c = dict(pt_hi)
                    for vc_k, val_k in zip(vcs_m, combo):
                        pt_c[vc_k] = val_k
                    if not pd2.pt_hits_any_req(pt_c, 9, act_reqs):
                        if add_leaf_if_new(wd, lstr, wentry, pt_c, 9):
                            added_int += 1
                            if added_int >= 16:
                                break
            elif wd >= 8:
                pt_mid = {vc: (7 if 7 in cls_s else max(cls_s)) for vc, cls_s in box.items()}
                add_leaf_if_new(wd, lstr, wentry, pt_mid, 7)

            pd2.add_dec_2hop_candidates(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr)

        pmat.sync(all_leaves, old_L, cand_cols)
        old_P = len(cand_cols)
        w_sol, msg = bch.solve_gentle_proximal_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol,
            unlock_base=unlock_base,
        )
        if w_sol is None:
            print(f"  [SN239 {it:02d}] LP/MILP stopped ({msg}) | residual={last_residual_words}.", flush=True)
            cleanup()
            return {
                "label": label,
                "status": msg,
                "min_d58_boxes": min_d58_boxes,
                "min_d58_words": min_d58_words,
                "iters": it,
                "residual_words": last_residual_words,
                "elapsed_s": round(time.time() - t0, 2),
            }
        last_w_sol = w_sol
        new_parts = sh.materialize_parts(cand_cols, w_sol)
        sh.write_rules_3b(work_rules, scale_M, new_parts)
        print(
            f"  [SN239 {it:02d} {stage:10s}] viol={vb_now:5d} ({vw_now}w) | "
            f"leaves={len(all_leaves):4d} (+{len(all_leaves)-old_L}) cols={len(cand_cols):6d} | R={len(new_parts)} {last_residual_words[:3]}",
            flush=True,
        )

    cleanup()
    return {
        "label": label,
        "status": "max_iters_or_cols",
        "min_d58_boxes": min_d58_boxes,
        "min_d58_words": min_d58_words,
        "residual_words": last_residual_words,
        "elapsed_s": round(time.time() - t0, 2),
    }


def main() -> int:
    t0 = time.time()
    confs = load_pool_confs(bch.POOL_PATH)
    cfg_thin_words = bch.build_thin_word_index()

    hot_rsst = set(cfg_thin_words.get(299, set())) | set(cfg_thin_words.get(315, set())) | set(cfg_thin_words.get(239, set()))
    res_a_fb = run_sniper_239(
        "pureRSST_584to583_drop239_fb",
        HERE / "bonus_pureRSST_active_C584_pureRSST_drop315.txt",
        HERE / "bonus_pureRSST_rules_C584_pureRSST_drop315.txt",
        239,
        hot_rsst,
        confs,
        unlock_base=False,
    )
    results = [res_a_fb]

    hot_champ = hot_rsst | set(cfg_thin_words.get(167, set())) | set(cfg_thin_words.get(295, set()))
    res_b_fb = run_sniper_239(
        "champ_583to582_drop239_fb",
        HERE / "champion_active.txt",
        HERE / "champion_rules.txt",
        239,
        hot_champ,
        confs,
        unlock_base=False,
    )
    results.append(res_b_fb)

    summary = {"results": results, "elapsed_s": round(time.time() - t0, 2)}
    SUMMARY_JSON.write_text(json.dumps(summary, indent=2))
    print(f"[Sniper 239 Complete in {summary['elapsed_s']:.1f}s] -> {SUMMARY_JSON.name}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
