#!/usr/bin/env python3
"""
Wave 2 Parallel 16-Core DEC Zero-Splash 2-Hop Extremal Cascade for PAICE / Vulcan
(`NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/vulcan_dec2hop_wave2.py`)

Upgrades Wave 1 (`vulcan_dec2hop_cascade.py`, which scored 6 certified wins to Pure-RSST `N = 581 ⊂ 633`
and Bundled `N = 580`) with four targeted fixes from Wave 1's empirical logs:
  1. Disjoint-Shard Merge First:
       - Shards 0 & 1 start from Pure-RSST `N = 581 ⊂ 633` (`-{299,315,239,512,174}`) and merge Shard 1's
         independent `drop 311` (`-> N = 580 ⊂ 633` Pure-RSST!) + unblocked `61, 500, 63, 82, ...`.
       - Shards 2 & 3 start from Bundled `N = 580` (`-{167,295,299,315,239,512,311}`) and merge Shard 2's
         independent `drop 174` (`-> N = 579`, breaking the 580 barrier!) + unblocked `2-for-1` super-swaps.
  2. Word-Based Fast-Screen (`seed_vwords <= 10 or seed_vboxes <= 2500`):
       - Unblocks all `2-for-1` super-swaps (`dc31` 3w, `dc113` 3w, `dc267` 2w, `dc2` 3w, `dc184` 5w,
         `u5612` 5w, `u5458` 8w) and `61` (2w), `500` (4w) that Wave 1 skipped at `seed_vboxes > 650`.
  3. Few-Word Interior Config-Free Sampling (`vw_now <= 4` even when `grid_sz > 64`):
       - Eliminates single-word `4,096`-box stagnation loops (`7:5556676`, `7:5566866`) by sampling exact
         config-free interior witness points whenever `vw_now <= 4` (including random/strided interior
         probes on wide `grid_sz > 256` boxes).
  4. Hot-Stage `unlock_base = True` Escalation:
       - Triggers `unlock_base = True` whenever `unlock_base = False` reaches `<= 6` violated words
         (even in `HOT` stage before `D5-8`), preventing premature abandonment of 1-word residuals.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))
sys.path.insert(0, str(HERE))

from pure_tangle_kempe_exact import check_pure_d_cert, load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import probe_dec_2hop_sub583 as pd2  # noqa: E402
import vulcan_dec2hop_cascade as w1  # noqa: E402


def sample_interior_config_free_points(
    var_dom_list: List[Tuple[int, List[int]]],
    pt_hi: Dict[int, int],
    act_reqs: Sequence[Tuple[Tuple[int, int], ...]],
    max_pts: int = 20,
) -> List[Dict[int, int]]:
    """Deterministically sample up to `max_pts` config-free interior assignments (even when `grid_sz > 64`)."""
    if not var_dom_list:
        return []
    vcs_m = [vc for vc, _ in var_dom_list]
    doms_m = [s_cls for _, s_cls in var_dom_list]
    grid_sz = 1
    for s_cls in doms_m:
        grid_sz *= len(s_cls)

    out: List[Dict[int, int]] = []
    if grid_sz <= 512:
        for combo in itertools.product(*doms_m):
            pt_c = dict(pt_hi)
            for vc_k, val_k in zip(vcs_m, combo):
                pt_c[vc_k] = val_k
            if not pd2.pt_hits_any_req(pt_c, 9, act_reqs):
                out.append(pt_c)
                if len(out) >= max_pts:
                    break
        return out

    # Wide box (`grid_sz > 512`, e.g. 4^6 = 4,096 on `7:5556676`): test low/mid corners + single/pair flips from lo & mid!
    candidates: List[Dict[int, int]] = []
    pt_low = dict(pt_hi)
    pt_mid = dict(pt_hi)
    for vc_k, s_cls in var_dom_list:
        pt_low[vc_k] = s_cls[0]
        pt_mid[vc_k] = s_cls[len(s_cls) // 2]
    candidates.extend([pt_low, pt_mid])

    for base_pt in (pt_low, pt_mid, pt_hi):
        for vc_k, s_cls in var_dom_list:
            for val_k in s_cls:
                p1 = dict(base_pt)
                p1[vc_k] = val_k
                candidates.append(p1)
        # Pairwise low perturbations from base_pt
        for i in range(min(8, len(var_dom_list))):
            for j in range(i + 1, min(8, len(var_dom_list))):
                p2 = dict(base_pt)
                p2[var_dom_list[i][0]] = var_dom_list[i][1][0]
                p2[var_dom_list[j][0]] = var_dom_list[j][1][0]
                candidates.append(p2)

    seen_t: Set[Tuple[Tuple[int, int], ...]] = set()
    for pt_c in candidates:
        tk = tuple(sorted(pt_c.items()))
        if tk in seen_t:
            continue
        seen_t.add(tk)
        if not pd2.pt_hits_any_req(pt_c, 9, act_reqs):
            out.append(pt_c)
            if len(out) >= max_pts:
                break
    return out


def run_dec2hop_move_v2(
    shard: int,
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
    unlock_base: bool,
    max_iters: int = 38,
    max_cols: int = 190000,
    max_leaves: int = 15000,
) -> Tuple[bool, Optional[Path], Optional[Path], Dict[str, Any]]:
    t0 = time.time()
    scale_M = 420
    cp_cap = 252.0

    tmp_dir = Path(tempfile.gettempdir())
    pfx = f"vdec2_sh{shard}_{os.getpid()}_{label}"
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
    seed_vboxes = int(st0.get("violated_boxes", -1))
    seed_vwords = int(st0.get("violated_words", -1))
    if not unlock_base and seed_vwords > 10 and seed_vboxes > 2500:
        cleanup()
        return False, None, None, {
            "label": label,
            "status": "fast_screen_skip",
            "seed_vboxes": seed_vboxes,
            "seed_vwords": seed_vwords,
            "elapsed_s": round(time.time() - t0, 2),
        }

    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln)
                hot_words.add((rec["d"], rec["link"]))

    print(
        f"\n=== [W2-SH{shard} DEC2HOP:{label}] C={len(target_active_ids)} (prev={len(base_act)}) | "
        f"unlock={unlock_base} | seed_viol={seed_vboxes} ({seed_vwords}w) ===",
        flush=True,
    )

    all_leaves: List[Tuple[int, str, Dict[int, int], int]] = []
    rhs_list: List[float] = []
    seen_pts: Set[Tuple[int, str, int, Tuple[Tuple[int, int], ...]]] = set()
    pmat = bch.MultiPointMatrix2B()
    active_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    added_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    min_any_words = 999999
    min_d58_boxes = 999999
    last_residual_words: List[str] = []
    stagnant_1w_rounds = 0
    prev_vb = -1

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
                min_d58_boxes = 0
                min_any_words = 0
                st = w1.run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs="9,10,11,12,13,14", max_emit=200, no_ext=True)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_act = HERE / f"verified_dec2hop_w2_sh{shard}_active_C{len(target_active_ids)}_{label}.txt"
                    out_rul = HERE / f"verified_dec2hop_w2_sh{shard}_rules_C{len(target_active_ids)}_{label}.txt"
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
                            f"  *** [W2-SH{shard} CERTIFIED WIN! C={len(target_active_ids)}] "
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
                            "unlock_base": unlock_base,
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
        if stage == "D5-8" and vb_now < min_d58_boxes:
            min_d58_boxes = vb_now

        if vw_now <= 2 and vb_now == prev_vb:
            stagnant_1w_rounds += 1
        else:
            stagnant_1w_rounds = 0
        prev_vb = vb_now
        if stagnant_1w_rounds >= 5:
            print(f"  [W2-SH{shard} {it:02d}] Early stop on 5 identical stagnant rounds (viol={vb_now}, {vw_now}w).", flush=True)
            break

        if len(all_leaves) > max_leaves or len(cand_cols) > max_cols:
            print(f"  [W2-SH{shard} {it:02d}] Reached budget cap (leaves={len(all_leaves)}, cols={len(cand_cols)}).", flush=True)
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
            for vc_raw, cls_raw in rec["vars"]:
                vc = int(vc_raw)
                s_cls = sorted(int(x) for x in cls_raw)
                box[vc] = set(s_cls)
                pt_lo[vc] = s_cls[0]
                pt_hi[vc] = s_cls[-1]
                if len(s_cls) > 1:
                    var_dom_list.append((vc, s_cls))

            add_leaf_if_new(wd, lstr, wentry, pt_hi, 9)
            # Key Fix #3: Sample config-free interior points whenever vw_now <= 4 OR vb_now <= 256 (even if grid_sz == 4096)!
            if (vw_now <= 4 or vb_now <= 256) and var_dom_list and wd <= 8:
                if (wd, lstr) not in active_reqs_cache:
                    active_reqs_cache[(wd, lstr)] = sh.find_cfg_reqs_on_word(wentry[0], active_fast_cfgs)
                int_pts = sample_interior_config_free_points(var_dom_list, pt_hi, active_reqs_cache[(wd, lstr)], max_pts=20)
                for pt_c in int_pts:
                    add_leaf_if_new(wd, lstr, wentry, pt_c, 9)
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
            unlock_base=unlock_base,
        )
        if w_sol is None:
            print(f"  [W2-SH{shard} {it:02d}] LP/MILP stopped ({msg}) | min_w={min_any_words} | residual={last_residual_words[:4]}.", flush=True)
            cleanup()
            return False, None, None, {
                "label": label,
                "status": msg,
                "unlock_base": unlock_base,
                "min_any_words": min_any_words,
                "min_d58_boxes": min_d58_boxes,
                "iters": it,
                "residual_words": last_residual_words,
                "elapsed_s": round(time.time() - t0, 2),
            }
        last_w_sol = w_sol
        new_parts = sh.materialize_parts(cand_cols, w_sol)
        sh.write_rules_3b(work_rules, scale_M, new_parts)
        print(
            f"  [W2-SH{shard} {it:02d} {stage:10s}] viol={vb_now:5d} ({vw_now}w) | "
            f"leaves={len(all_leaves):4d} (+{len(all_leaves)-old_L}) cols={len(cand_cols):6d} | R={len(new_parts)} {last_residual_words[:3]}",
            flush=True,
        )

    cleanup()
    return False, None, None, {
        "label": label,
        "status": "max_iters_or_stagnant",
        "unlock_base": unlock_base,
        "min_any_words": min_any_words,
        "min_d58_boxes": min_d58_boxes,
        "residual_words": last_residual_words,
        "elapsed_s": round(time.time() - t0, 2),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", type=int, required=True, choices=[0, 1, 2, 3])
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--time-limit-sec", type=float, default=9900.0)
    args = ap.parse_args()

    t_all = time.time()
    bin_sep = w1.compile_local_sep_bin()
    try:
        confs = load_pool_confs(bch.POOL_PATH)
        name_to_uid = {confs[i][0]["name"]: i for i in range(len(confs))}
        verified_2c: Dict[int, bool] = {j: True for j in range(633)}
        for j in range(5430, len(confs)):
            verified_2c[j] = True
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

        prof_sum = json.loads((PARENT / "profile_586_summary.json").read_text())
        f1_boxes = {int(k): int(v) for k, v in prof_sum["forced1_boxes"].items()}
        f1_words = {int(k): int(v) for k, v in prof_sum["forced1_words"].items()}

        wins: List[Dict[str, Any]] = []
        attempts: List[Dict[str, Any]] = []
        summary_out = HERE / f"vulcan_dec2hop_wave2_sh{args.shard}_summary.json"

        def flush_summary(track_name: str, start_N: int, cur_N: int) -> None:
            summary_out.write_text(json.dumps({
                "shard": args.shard,
                "track": track_name,
                "start_N": start_N,
                "current_N": cur_N,
                "wins": wins,
                "attempts": attempts,
                "elapsed_s": round(time.time() - t_all, 2),
            }, indent=2))

        if args.shard in (0, 1):
            # ------------------------------------------------------------------
            # PURE-RSST WAVE 2: Start from N = 581 ⊂ 633 (`-{299,315,239,512,174}`)!
            # Shard 0 puts `311` FIRST (-> N = 580 ⊂ 633!), Shard 1 puts `61, 500, 311` FIRST!
            # ------------------------------------------------------------------
            seed_act_p = HERE / "verified_dec2hop_sh0_active_C581_pureRSST_drop174_fb.txt"
            seed_rul_p = HERE / "verified_dec2hop_sh0_rules_C581_pureRSST_drop174_fb.txt"
            cur_act = {int(x) for x in seed_act_p.read_text().split()}
            cur_rul = seed_rul_p
            start_N = len(cur_act)
            hot_words: Set[Tuple[int, str]] = set()
            for c_dr in (299, 315, 239, 512, 174):
                hot_words |= set(cfg_thin_words.get(c_dr, set()))

            base_cids: List[int] = []
            for cid, nb in sorted(f1_boxes.items(), key=lambda kv: (f1_words.get(kv[0], 99), kv[1])):
                if cid in cur_act and cid not in (64, 627) and nb <= 900:
                    mx_d = max(len(r) for r in confs[cid][0]["rot"])
                    if mx_d <= 9 and hits_all_i6c_spheres(cur_act - {cid}):
                        base_cids.append(cid)

            if args.shard == 0:
                head = [c for c in (311, 61, 63) if c in cur_act]
                tail = [c for idx, c in enumerate(base_cids) if c not in head and (idx % 2) == 0]
            else:
                head = [c for c in (61, 500, 311, 82) if c in cur_act]
                tail = [c for idx, c in enumerate(base_cids) if c not in head and (idx % 2) == 1]
            my_cids = head + tail
            print(f"[W2-SH{args.shard} PURE-RSST] Starting from N={start_N} ⊂ 633 | queued={len(my_cids)}: {my_cids[:12]}", flush=True)

            for cid in my_cids:
                if time.time() - t_all > args.time_limit_sec:
                    break
                if cid not in cur_act or not hits_all_i6c_spheres(cur_act - {cid}):
                    continue
                cand_act = cur_act - {cid}
                act_fast = [get_fast_cfg(u) for u in sorted(cand_act)]
                h_init = hot_words | set(cfg_thin_words.get(cid, set()))

                ok, n_act, n_rul, info = run_dec2hop_move_v2(
                    args.shard, bin_sep, args.threads, f"pureRSST_drop{cid}_fb",
                    cur_rul, cur_act, cand_act, [cid], (), act_fast, h_init, confs,
                    unlock_base=False,
                )
                info["drop_cid"] = cid
                attempts.append(info)
                if not ok and info.get("status") != "fast_screen_skip" and int(info.get("min_any_words", 999999)) <= 6:
                    ok2, n_act2, n_rul2, info2 = run_dec2hop_move_v2(
                        args.shard, bin_sep, args.threads, f"pureRSST_drop{cid}_ub",
                        cur_rul, cur_act, cand_act, [cid], (), act_fast, h_init, confs,
                        unlock_base=True,
                    )
                    info2["drop_cid"] = cid
                    attempts.append(info2)
                    if ok2:
                        ok, n_act, n_rul, info = ok2, n_act2, n_rul2, info2

                if ok and n_act is not None and n_rul is not None:
                    cur_act = cand_act
                    cur_rul = n_rul
                    hot_words |= set(cfg_thin_words.get(cid, set()))
                    wins.append(info)
                flush_summary("pure_rsst_wave2", start_N, len(cur_act))

            flush_summary("pure_rsst_wave2", start_N, len(cur_act))
        else:
            # ------------------------------------------------------------------
            # BUNDLED WAVE 2: Start from N = 580 (`-{167,295,299,315,239,512,311}`)!
            # Shard 2 puts `drop1_174` FIRST (-> N = 579!) + unblocked super-swaps!
            # Shard 3 puts `dc31_d8_2for1`, `drop1_61`, `drop1_174`, `dc113_d8_2for1`, `dc267_d7_2for1` FIRST!
            # ------------------------------------------------------------------
            seed_act_p = HERE / "verified_dec2hop_sh3_active_C580_drop1_311_fb.txt"
            seed_rul_p = HERE / "verified_dec2hop_sh3_rules_C580_drop1_311_fb.txt"
            cur_act = {int(x) for x in seed_act_p.read_text().split()}
            cur_rul = seed_rul_p
            start_N = len(cur_act)
            hot_words = set()
            for c_dr in (167, 295, 299, 315, 239, 512, 311):
                hot_words |= set(cfg_thin_words.get(c_dr, set()))

            tier_z_raw = [
                ("dc31_d8_2for1", [406, 462], ["dc_super_31_r13_m9"], 5.0),
                ("dc113_d8_2for1", [489, 398], ["dc_super_113_r12_m8"], 8.0),
                ("dc267_d7_2for1", [532, 533], ["dc_super_267_r13_m10"], 10.0),
                ("dc2_d8_2for1", [554, 528], ["dc_super_2_r12_m9"], 15.0),
                ("dc184_d9_2for1", [590, 596], ["dc_super_184_r13_m10"], 20.0),
                ("dc27_d8_2for1", [365, 337], ["dc_super_27_r12_m8"], 25.0),
                ("dc89_d8_2for1", [385, 361], ["dc_super_89_r13_m10"], 30.0),
                ("dc85_d7_2for1", [537, 565], ["dc_super_85_r13_m10"], 35.0),
                ("nl2704_3for1", [572, 594, 605], ["nl2704_r13"], 40.0),
            ]
            cands: List[Dict[str, Any]] = []
            for tg, drs, adds, sc in tier_z_raw:
                cands.append({"tag": tg, "add_uids": [name_to_uid[nm] for nm in adds], "drops": drs, "score": sc})

            for cid, nb in sorted(f1_boxes.items(), key=lambda kv: (f1_words.get(kv[0], 99), kv[1])):
                if cid in cur_act and cid < 633 and cid not in (64, 627) and nb <= 900:
                    mx_d = max(len(r) for r in confs[cid][0]["rot"])
                    if mx_d <= 9:
                        cands.append({"tag": f"drop1_{cid}", "add_uids": [], "drops": [cid], "score": 50.0 + float(f1_words.get(cid, 99)) * 10.0 + float(nb) * 0.01})

            tr_swaps = json.loads((HERE / "true_ranked_swaps.json").read_text())
            for sw in tr_swaps:
                cands.append({
                    "tag": f"u{sw['uid']}",
                    "add_uids": [int(sw["uid"])],
                    "drops": [int(x) for x in sw["drops"]],
                    "score": 45.0 + float(sw.get("true_boxes", 500)) * 0.05 / max(1, abs(int(sw.get("net", -1)))),
                })
            cands.sort(key=lambda c: c["score"])

            by_tag: Dict[str, Dict[str, Any]] = {}
            dedup_cands: List[Dict[str, Any]] = []
            seen_mk: Set[Tuple[Tuple[int, ...], Tuple[int, ...]]] = set()
            for c in cands:
                mk = (tuple(sorted(c["add_uids"])), tuple(sorted(c["drops"])))
                if mk not in seen_mk:
                    seen_mk.add(mk)
                    dedup_cands.append(c)
                    by_tag[c["tag"]] = c

            if args.shard == 2:
                prio_tags = ["drop1_174", "dc267_d7_2for1", "drop1_61", "dc113_d8_2for1", "drop1_500", "dc2_d8_2for1"]
                parity = 0
            else:
                prio_tags = ["dc31_d8_2for1", "drop1_61", "drop1_174", "dc113_d8_2for1", "dc267_d7_2for1", "drop1_500"]
                parity = 1

            head_c = [by_tag[t] for t in prio_tags if t in by_tag]
            head_tags = {c["tag"] for c in head_c}
            tail_c = [c for idx, c in enumerate(dedup_cands) if c["tag"] not in head_tags and (idx % 2) == parity]
            my_cands = head_c + tail_c
            print(f"[W2-SH{args.shard} BUNDLED] Starting from N={start_N} | queued={len(my_cands)}: {[c['tag'] for c in my_cands[:12]]}", flush=True)

            for cand in my_cands:
                if time.time() - t_all > args.time_limit_sec:
                    break
                adds = [u for u in cand["add_uids"] if u not in cur_act]
                drops = [c for c in cand["drops"] if c in cur_act]
                if len(drops) <= len(adds):
                    continue
                ok_2c = True
                for u in adds:
                    if u not in verified_2c:
                        verified_2c[u] = bool(check_pure_d_cert(confs[u][1]))
                    if not verified_2c[u]:
                        ok_2c = False
                        break
                if not ok_2c:
                    continue

                cand_act = (cur_act - set(drops)) | set(adds)
                act_fast = [get_fast_cfg(u) for u in sorted(cand_act)]
                add_fast = [get_fast_cfg(u) for u in adds]
                h_init = set(hot_words)
                for c in drops:
                    h_init |= set(cfg_thin_words.get(c, set()))

                ok, n_act, n_rul, info = run_dec2hop_move_v2(
                    args.shard, bin_sep, args.threads, f"{cand['tag']}_fb",
                    cur_rul, cur_act, cand_act, drops, add_fast, act_fast, h_init, confs,
                    unlock_base=False,
                )
                info["tag"] = cand["tag"]
                info["adds"] = adds
                info["drops"] = drops
                attempts.append(info)
                if not ok and info.get("status") != "fast_screen_skip" and int(info.get("min_any_words", 999999)) <= 6:
                    ok2, n_act2, n_rul2, info2 = run_dec2hop_move_v2(
                        args.shard, bin_sep, args.threads, f"{cand['tag']}_ub",
                        cur_rul, cur_act, cand_act, drops, add_fast, act_fast, h_init, confs,
                        unlock_base=True,
                    )
                    info2["tag"] = cand["tag"]
                    info2["adds"] = adds
                    info2["drops"] = drops
                    attempts.append(info2)
                    if ok2:
                        ok, n_act, n_rul, info = ok2, n_act2, n_rul2, info2

                if ok and n_act is not None and n_rul is not None:
                    cur_act = cand_act
                    cur_rul = n_rul
                    for c in drops:
                        hot_words |= set(cfg_thin_words.get(c, set()))
                    wins.append(info)
                flush_summary("bundled_wave2", start_N, len(cur_act))

            flush_summary("bundled_wave2", start_N, len(cur_act))

        print(f"=== [W2-SH{args.shard} COMPLETE in {time.time()-t_all:.1f}s] wins={len(wins)} -> {summary_out.name} ===", flush=True)
        return 0
    finally:
        bin_sep.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
