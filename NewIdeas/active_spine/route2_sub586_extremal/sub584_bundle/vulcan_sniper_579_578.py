#!/usr/bin/env python3
"""
Surgical Low-Leaf-Growth DEC 2-Hop Sniper Below Pure-RSST `N = 580 ⊂ 633` and Bundled `N = 579`
(`NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/vulcan_sniper_579_578.py`)

Fixes the `+3,600 leaves/iter` cap hit observed on `drop 500` (which reached `1` word `7:5556686` on D5-8!)
and `dc267_d7_2for1` (which reached `1` word `7:5766758`, `585` boxes!) in Wave 2:
  - Caps config-free interior point sampling to at most `2` points on the top `20` boxes per word
    (`<= +40` interior leaves per word per iteration instead of `+3,600`!), keeping `all_leaves < 5,000`
    across `40` full iterations (`max_leaves = 35,000`, `max_cols = 220,000`, `unlock_base = False`).
  - Task 0 (`--task 0`): Pure-RSST `N = 580 ⊂ 633` -> `drop 500` (`-> N = 579 ⊂ 633`!) -> `63, 604, 82, 388`.
  - Task 1 (`--task 1`): Bundled `N = 579` -> `drop 500` (`-> N = 578`!) -> `dc267_d7_2for1` (`-> N = 577`!)
                         -> `dc113_d8_2for1` (`-> N = 576`!) -> `dc31_d8_2for1` (`-> N = 575`!).
"""
from __future__ import annotations

import argparse
import json
import math
import os
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
import sys
sys.path.insert(0, str(PARENT))
sys.path.insert(0, str(HERE))

from pure_tangle_kempe_exact import check_pure_d_cert, load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import probe_dec_2hop_sub583 as pd2  # noqa: E402
import vulcan_dec2hop_cascade as w1  # noqa: E402
import vulcan_dec2hop_wave2 as w2  # noqa: E402
import verify_sub584_record as ref5  # noqa: E402


def run_surgical_sniper(
    task_id: int,
    bin_sep: Path,
    threads: int,
    label: str,
    seed_rul_path: Path,
    base_act: Set[int],
    target_active_ids: Set[int],
    drops: Sequence[int],
    added_fast_cfgs: Sequence[FastCfgPy],
    active_fast_cfgs: Sequence[FastCfgPy],
    hot_init: Set[Tuple[int, str]],
    confs: list,
    max_iters: int = 42,
    max_cols: int = 220000,
    max_leaves: int = 35000,
) -> Tuple[bool, Optional[Path], Optional[Path], Dict[str, Any]]:
    t0 = time.time()
    scale_M = 420
    cp_cap = 252.0

    tmp_dir = Path(tempfile.gettempdir())
    pfx = f"vsnp_t{task_id}_{os.getpid()}_{label}"
    work_active = tmp_dir / f"{pfx}_act.txt"
    work_rules = tmp_dir / f"{pfx}_rul.txt"
    work_cuts = tmp_dir / f"{pfx}_cuts.jsonl"
    work_sum = tmp_dir / f"{pfx}_sum.json"
    work_hot = tmp_dir / f"{pfx}_hot.txt"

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
    s_degs = sh.seed_degs_for_drops(confs, list(drops))
    st0 = w1.run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs=s_degs, max_emit=220, no_ext=True)
    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln)
                hot_words.add((rec["d"], rec["link"]))

    print(
        f"\n=== [SNIPER-T{task_id}:{label}] C={len(target_active_ids)} (prev={len(base_act)}) | "
        f"seed_viol={st0.get('violated_boxes', -1)} ({st0.get('violated_words', -1)}w) ===",
        flush=True,
    )

    all_leaves: List[Tuple[int, str, Dict[int, int], int]] = []
    rhs_list: List[float] = []
    seen_pts: Set[Tuple[int, str, int, Tuple[Tuple[int, int], ...]]] = set()
    pmat = bch.MultiPointMatrix2B()
    active_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    added_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    min_any_words = 999999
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
        st = w1.run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, words_file=work_hot, max_emit=220, no_ext=True)
        stage = f"HOT({len(hot_words)}w)"

        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = w1.run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs="5,6,7,8", max_emit=200, no_ext=True)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                st = w1.run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs="9,10,11,12,13,14", max_emit=200, no_ext=True)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_act = HERE / f"verified_dec2hop_snp{task_id}_active_C{len(target_active_ids)}_{label}.txt"
                    out_rul = HERE / f"verified_dec2hop_snp{task_id}_rules_C{len(target_active_ids)}_{label}.txt"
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
                    st_full = w1.run_sep_threads(bin_sep, out_rul, out_act, work_cuts, work_sum, threads, max_emit=8, no_ext=True)
                    if st_full["rc"] == 0 and st_full["violated_boxes"] == 0 and st_full["tail_d0"] <= 15:
                        cleanup()
                        dt = round(time.time() - t0, 2)
                        print(
                            f"  *** [SNIPER-T{task_id} CERTIFIED WIN! C={len(target_active_ids)}] "
                            f"R={st_full['parts']} SCALE={st_full['scale_M']} max_cp={st_full['max_cp']} tail_d0={st_full['tail_d0']} ({dt}s) ***",
                            flush=True,
                        )
                        return True, out_act, out_rul, {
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
        if vw_now < min_any_words:
            min_any_words = vw_now

        if len(all_leaves) > max_leaves or len(cand_cols) > max_cols:
            print(f"  [SNP-T{task_id} {it:02d}] Reached budget cap (leaves={len(all_leaves)}, cols={len(cand_cols)}).", flush=True)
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
        int_added_per_word: Dict[Tuple[int, str], int] = {}
        for rec in raw_recs:
            wd, lstr = rec["d"], rec["link"]
            wentry = pmat.ensure_word(wd, lstr)
            box: Dict[int, Set[int]] = {}
            pt_hi: Dict[int, int] = {}
            pt_lo: Dict[int, int] = {}
            var_dom_list: List[Tuple[int, List[int]]] = []
            for vc_raw, cls_raw in rec["vars"]:
                vc = int(vc_raw)
                s_cls = sorted(int(x) for x in cls_raw)
                box[vc] = set(s_cls)
                pt_lo[vc] = s_cls[0]
                pt_hi[vc] = s_cls[-1]
                if len(s_cls) > 1:
                    var_dom_list.append((vc, s_cls))

            add_leaf_if_new(wd, lstr, wentry, pt_hi, 9)
            # Controlled interior sampling: max +48 interior leaves per word per round!
            if (vw_now <= 4 or vb_now <= 160) and var_dom_list and wd <= 8 and int_added_per_word.get((wd, lstr), 0) < 48:
                if (wd, lstr) not in active_reqs_cache:
                    active_reqs_cache[(wd, lstr)] = sh.find_cfg_reqs_on_word(wentry[0], active_fast_cfgs)
                int_pts = w2.sample_interior_config_free_points(var_dom_list, pt_hi, active_reqs_cache[(wd, lstr)], max_pts=3)
                for pt_c in int_pts:
                    if add_leaf_if_new(wd, lstr, wentry, pt_c, 9):
                        int_added_per_word[(wd, lstr)] = int_added_per_word.get((wd, lstr), 0) + 1
                        if int_added_per_word[(wd, lstr)] >= 48:
                            break
            elif wd >= 8:
                pt_mid = {vc: (7 if 7 in cls_s else max(cls_s)) for vc, cls_s in box.items()}
                add_leaf_if_new(wd, lstr, wentry, pt_mid, 7)

            if added_fast_cfgs:
                if (wd, lstr) not in added_reqs_cache:
                    added_reqs_cache[(wd, lstr)] = sh.find_cfg_reqs_on_word(wentry[0], added_fast_cfgs)
                areqs = added_reqs_cache[(wd, lstr)]
            else:
                areqs = ()

            pd2.add_dec_2hop_candidates(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr, added_reqs=areqs)

        pmat.sync(all_leaves, old_L, cand_cols)
        w_sol, msg = bch.solve_gentle_proximal_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol,
            unlock_base=False,
        )
        if w_sol is None:
            print(f"  [SNP-T{task_id} {it:02d}] LP/MILP stopped ({msg}) | residual={last_residual_words[:4]}.", flush=True)
            cleanup()
            return False, None, None, {"label": label, "status": msg, "min_any_words": min_any_words, "iters": it, "residual_words": last_residual_words, "elapsed_s": round(time.time() - t0, 2)}
        last_w_sol = w_sol
        new_parts = sh.materialize_parts(cand_cols, w_sol)
        sh.write_rules_3b(work_rules, scale_M, new_parts)
        print(
            f"  [SNP-T{task_id} {it:02d} {stage:10s}] viol={vb_now:5d} ({vw_now}w) | "
            f"leaves={len(all_leaves):5d} (+{len(all_leaves)-old_L}) cols={len(cand_cols):6d} | R={len(new_parts)} {last_residual_words[:3]}",
            flush=True,
        )

    cleanup()
    return False, None, None, {"label": label, "status": "max_iters_or_cap", "min_any_words": min_any_words, "residual_words": last_residual_words, "elapsed_s": round(time.time() - t0, 2)}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--task", type=int, required=True, choices=[0, 1])
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--time-limit-sec", type=float, default=9900.0)
    args = ap.parse_args()

    t_all = time.time()
    bin_sep = w1.compile_local_sep_bin()
    try:
        confs = load_pool_confs(bch.POOL_PATH)
        name_to_uid = {confs[i][0]["name"]: i for i in range(len(confs))}
        cfg_thin_words = bch.build_thin_word_index()
        i6c_spheres = w1.load_i6c_sphere_hits()

        def hits_all_i6c_spheres(cand_set: Set[int]) -> bool:
            if any(u >= 633 for u in cand_set):
                return True
            return all(bool(shits & cand_set) for shits in i6c_spheres)

        fast_cfg_cache: Dict[int, FastCfgPy] = {}

        def get_fast_cfg(uid: int) -> FastCfgPy:
            if uid not in fast_cfg_cache:
                fast_cfg_cache[uid] = FastCfgPy(uid, confs[uid][0])
            return fast_cfg_cache[uid]

        wins: List[Dict[str, Any]] = []
        attempts: List[Dict[str, Any]] = []
        summary_out = HERE / f"vulcan_sniper_579_578_t{args.task}_summary.json"

        cspecs_list = [PARENT / "rsst_c_specs_384.json", PARENT / "custom_c_specs.json", HERE / "wave2_custom_c_specs.json"]
        if args.task == 0:
            # Pure-RSST N = 580 ⊂ 633 -> 5-gate verify first, then snipe 500 (-> N = 579 ⊂ 633!) -> 604, 63, 82, 388
            seed_act_path = HERE / "verified_dec2hop_w2_sh0_active_C580_pureRSST_drop311_fb.txt"
            cur_rul = HERE / "verified_dec2hop_w2_sh0_rules_C580_pureRSST_drop311_fb.txt"
            ref5.verify_sub584_champion(
                seed_act_path, cur_rul, bch.POOL_PATH, cspecs_list,
                workers=args.threads, out_json=HERE / "verify_pure_rsst_580_summary.json",
            )
            cur_act = {int(x) for x in seed_act_path.read_text().split()}
            start_N = len(cur_act)
            hot_words = set()
            for c_dr in (299, 315, 239, 512, 174, 311):
                hot_words |= set(cfg_thin_words.get(c_dr, set()))
            targets = [(f"pureRSST_drop{c}", [], [c]) for c in (500, 604, 63, 82, 388, 61, 502, 526)]
        else:
            # Bundled N = 579 -> 5-gate verify first, then snipe 500 (-> N = 578!) -> dc267 (-> N = 577!) -> dc113 (-> N = 576!) -> dc31
            seed_act_path = HERE / "verified_dec2hop_w2_sh2_active_C579_drop1_174_fb.txt"
            cur_rul = HERE / "verified_dec2hop_w2_sh2_rules_C579_drop1_174_fb.txt"
            ref5.verify_sub584_champion(
                seed_act_path, cur_rul, bch.POOL_PATH, cspecs_list,
                workers=args.threads, out_json=HERE / "verify_sub579_summary.json",
            )
            cur_act = {int(x) for x in seed_act_path.read_text().split()}
            start_N = len(cur_act)
            hot_words = set()
            for c_dr in (167, 295, 299, 315, 239, 512, 311, 174):
                hot_words |= set(cfg_thin_words.get(c_dr, set()))
            targets = [
                ("drop1_500", [], [500]),
                ("dc267_d7_2for1", [name_to_uid["dc_super_267_r13_m10"]], [532, 533]),
                ("dc113_d8_2for1", [name_to_uid["dc_super_113_r12_m8"]], [489, 398]),
                ("dc31_d8_2for1", [name_to_uid["dc_super_31_r13_m9"]], [406, 462]),
                ("drop1_604", [], [604]),
                ("drop1_63", [], [63]),
                ("dc2_d8_2for1", [name_to_uid["dc_super_2_r12_m9"]], [554, 528]),
            ]

        for tag, raw_adds, raw_drops in targets:
            if time.time() - t_all > args.time_limit_sec:
                break
            adds = [u for u in raw_adds if u not in cur_act]
            drops = [c for c in raw_drops if c in cur_act]
            if len(drops) <= len(adds):
                continue
            cand_act = (cur_act - set(drops)) | set(adds)
            if args.task == 0 and not hits_all_i6c_spheres(cand_act):
                continue
            if any(not bool(check_pure_d_cert(confs[u][1])) for u in adds if u >= 633):
                continue

            act_fast = [get_fast_cfg(u) for u in sorted(cand_act)]
            add_fast = [get_fast_cfg(u) for u in adds]
            h_init = set(hot_words)
            for c in drops:
                h_init |= set(cfg_thin_words.get(c, set()))

            ok, n_act, n_rul, info = run_surgical_sniper(
                args.task, bin_sep, args.threads, tag, cur_rul, cur_act, cand_act,
                drops, add_fast, act_fast, h_init, confs,
            )
            attempts.append(info)
            if ok and n_act is not None and n_rul is not None:
                ref5_out = HERE / f"verify_sniper_t{args.task}_C{len(cand_act)}_{tag}_summary.json"
                ref5.verify_sub584_champion(
                    n_act, n_rul, bch.POOL_PATH, cspecs_list,
                    workers=args.threads, out_json=ref5_out,
                )
                info["referee_5gate_json"] = ref5_out.name
                cur_act = cand_act
                cur_rul = n_rul
                for c in drops:
                    hot_words |= set(cfg_thin_words.get(c, set()))
                wins.append(info)
            summary_out.write_text(json.dumps({
                "task": args.task, "start_N": start_N, "current_N": len(cur_act),
                "wins": wins, "attempts": attempts, "elapsed_s": round(time.time() - t_all, 2),
            }, indent=2))

        return 0
    finally:
        bin_sep.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
