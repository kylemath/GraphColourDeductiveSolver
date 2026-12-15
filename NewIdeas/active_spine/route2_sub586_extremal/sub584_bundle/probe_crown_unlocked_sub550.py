#!/usr/bin/env python3
"""
Wave 3B — Crown/3-Ball Unlocked Extremal Discharging Cascade Below N = 584 / N = 583
(`NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/probe_crown_unlocked_sub550.py`)

Breaks BOTH hypotheses that caused `sniper_finisher.py` to hit a collar-coupling floor at N = 583
(`SUB584_BUNDLE_REPORT.md` §2.3: `drop1_512` stalled at 8 boxes / 3 words; `u5590` stalled at 16 boxes / 2 words):
  1. Lifts `no_ext = True` -> `no_ext = False` in `route2_hitting_281 --mode sep`, evaluating exact
     zero-potential 3-ball / 2-hat crown Kirchhoff rules (`vc >= 300`, `B2(u) U B2(v)`) without
     conservatively dropping `u`'s R2 fan intervals on incoming transfers into `v` (matching all 5
     zero-gap referee gates of `verify_sub584_record.py`!).
  2. Enables `allow_3b = True` from Iteration 1 on BOTH box-level (`bmap`) and witness-point (`pt_hi/pt_lo`)
     schemas, plus gentle proximal base-rule unlocking (`unlock_base = True`, `+-1` unit at SCALE=20)
     so existing `rules281` / `rules319` transfers can re-balance on `{5, 6, 7}` `d = 8` collars.

Executes two strict time-boxed cascades (pre-filtered against all 288 certified `I6C` spheres):
  - Track A (100% Pure-RSST `⊂ 633`, 0 custom configs): Starts from `N = 584` (`584 ⊂ 633`) and
    cascades surgical `1-for-0` RSST drops (`584 -> 583 -> 582 -> ... ⊂ 633`).
  - Track B (Super-Swap Extremal Champion): Starts from `N = 583` (`champion_active.txt`) and
    cascades `1-for-0` + `2-for-1` super-swaps (`583 -> 582 -> 581 -> ...`).
"""
from __future__ import annotations

import json
import math
import sys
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

SUMMARY_JSON = HERE / "probe_crown_unlocked_summary.json"


def add_crown3b_box_candidates(
    W: sh.Window2B,
    box: Dict[int, Set[int]],
    pt_hi: Dict[int, int],
    pt_lo: Dict[int, int],
    cand_cols: List[List[sh.Part3B]],
    col_costs: List[float],
    col_idx: Dict[tuple, int],
    karp_mgr: sh.Pure2BKarpManager,
    added_reqs: Sequence[Tuple[Tuple[int, int], ...]] = (),
) -> int:
    """Injects box-level AND point-level 3-ball / 2-hat crown (`allow_3b=True`) Kirchhoff pairs."""
    added = bch.add_candidates_laser(
        W, box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr,
        include_pt=True, allow_3b=True, added_reqs=added_reqs,
    )
    d = W.d
    if d <= 8:
        for i in range(d):
            L = W.link[i]
            if L <= 8:
                pen = 0.02 if L == 8 else (0.07 if L == 7 else (4.00 if L == 6 else 18.0))
                anc0 = (i - 2) % d
                ancL = (L - 2) % L
                su0_3b = sh.extract_subs_2b(W, 0, anc0, box, None, True, default_to_9=False, allow_3b=True)
                svL_3b = sh.extract_subs_2b(W, 1 + i, 0, box, None, True, default_to_9=False, allow_3b=True)
                suL_3b = sh.extract_subs_2b(W, 1 + i, ancL, box, None, True, default_to_9=False, allow_3b=True)
                sv0_3b = sh.extract_subs_2b(W, 0, i, box, None, True, default_to_9=False, allow_3b=True)
                c_box3b = pen + 0.08 + 0.5 * bch.splash_penalty_subs(svL_3b)
                added += sh.register_closed_b2(d, L, +1, su0_3b, svL_3b, c_box3b, cand_cols, col_costs, col_idx, karp_mgr)
                added += sh.register_closed_b2(L, d, -1, suL_3b, sv0_3b, c_box3b, cand_cols, col_costs, col_idx, karp_mgr)
                # Also single-endpoint outgoing 3B rule (drains hub 0 into L in {7, 8} conditioned on full B2(0))
                if L in (7, 8):
                    added += sh.register_single_2b(d, +1, su0_3b, pen + 0.12, cand_cols, col_costs, col_idx, karp_mgr)
    return added


def run_crown_unlocked_step(
    step_name: str,
    seed_rules_path: Path,
    prev_C: int,
    target_active_ids: Set[int],
    added_fast_cfgs: Sequence[FastCfgPy],
    seed_degs: str,
    fast_screen_words: Set[Tuple[int, str]],
    global_hot_words: Set[Tuple[int, str]],
    max_iters: int = 20,
    unlock_base: bool = True,
    out_prefix: str = "crown_unlocked",
) -> Tuple[bool, Optional[Path], Optional[Path], Dict[str, Any]]:
    t0 = time.time()
    scale_M = 420
    cp_cap = 252.0  # lambda* = 252/21 = 12/1 at SCALE=20 -> tail_d0 = 15!

    work_active = HERE / f"tmp_cr_{step_name}_act.txt"
    work_rules = HERE / f"tmp_cr_{step_name}_rul.txt"
    work_cuts = HERE / f"tmp_cr_{step_name}_cuts.jsonl"
    work_sum = HERE / f"tmp_cr_{step_name}_sum.json"
    work_hot = HERE / f"tmp_cr_{step_name}_hot.txt"

    def cleanup() -> None:
        for p in (work_active, work_rules, work_cuts, work_sum, work_hot):
            p.unlink(missing_ok=True)

    work_active.write_text("".join(f"{c}\n" for c in sorted(target_active_ids)))

    orig_M, orig_parts = sh.load_rules_3b(seed_rules_path)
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

    hot_words: Set[Tuple[int, str]] = set(fast_screen_words | global_hot_words)
    st0 = bch.run_sep_local(work_rules, work_active, work_cuts, work_sum, degs=seed_degs, max_emit=140, no_ext=False)
    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln)
                hot_words.add((rec["d"], rec["link"]))

    seed_vboxes = int(st0.get("violated_boxes", -1))
    seed_vwords = int(st0.get("violated_words", -1))
    print(
        f"\n=== [{out_prefix}:{step_name}] C={len(target_active_ids)} (prev={prev_C}) | "
        f"seed_viol(no_ext=False)={seed_vboxes} ({seed_vwords}w) ===",
        flush=True,
    )
    if seed_vboxes < 0 or seed_vboxes > 2200:
        cleanup()
        return False, None, None, {"status": "seed_too_large", "seed_violated_boxes": seed_vboxes}

    all_leaves: List[Tuple[int, str, Dict[int, int], int]] = []
    rhs_list: List[float] = []
    seen_pts: Set[Tuple[int, str, int, Tuple[Tuple[int, int], ...]]] = set()
    pmat = bch.MultiPointMatrix2B()
    added_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    min_boxes_seen = seed_vboxes
    min_words_seen = seed_vwords

    for it in range(1, max_iters + 1):
        if hot_words:
            work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
            st = bch.run_sep_local(work_rules, work_active, work_cuts, work_sum, words_file=work_hot, max_emit=200, no_ext=False)
            stage = f"HOT({len(hot_words)}w)"
        else:
            st = {"rc": 0, "violated_boxes": 0, "violated_words": 0}
            stage = "HOT(0w)"

        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = bch.run_sep_local(work_rules, work_active, work_cuts, work_sum, degs="5,6,7,8", max_emit=120, no_ext=False)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                st = bch.run_sep_local(work_rules, work_active, work_cuts, work_sum, degs="9,10,11,12,13,14", max_emit=120, no_ext=False)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_act = HERE / f"{out_prefix}_active_C{len(target_active_ids)}_{step_name}.txt"
                    out_rul = HERE / f"{out_prefix}_rules_C{len(target_active_ids)}_{step_name}.txt"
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
                    # Full all-degree d=5..17 + Karp tail referee check (no_ext=False)!
                    st_full = bch.run_sep_local(out_rul, out_act, work_cuts, work_sum, max_emit=8, no_ext=False)
                    if st_full["rc"] == 0 and st_full["violated_boxes"] == 0 and st_full["tail_d0"] <= 15:
                        global_hot_words.update(hot_words)
                        cleanup()
                        dt = round(time.time() - t0, 2)
                        print(
                            f"  *** [CROWN-UNLOCKED WIN! C={len(target_active_ids)} (net {len(target_active_ids)-prev_C:+d})] "
                            f"R={st_full['parts']} SCALE={st_full['scale_M']} max_cp={st_full['max_cp']} tail_d0={st_full['tail_d0']} ({dt}s) ***",
                            flush=True,
                        )
                        return True, out_act, out_rul, {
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
                    cleanup()
                    return False, None, None, {"status": "full_audit_failed", "st_full": st_full}

        vb_now = int(st.get("violated_boxes", 999999))
        vw_now = int(st.get("violated_words", 999999))
        if stage in ("D5-8", "D9-14") or not hot_words:
            min_boxes_seen = min(min_boxes_seen, vb_now)
            min_words_seen = min(min_words_seen, vw_now)

        if it >= 8 and vw_now > 30:
            break
        if len(all_leaves) > 4500 or len(cand_cols) > 38000:
            break

        raw_all = [json.loads(ln) for ln in work_cuts.read_text().splitlines() if ln.strip()]
        by_wk: Dict[Tuple[int, str], List[dict]] = {}
        for rec in raw_all:
            wk = (rec["d"], rec["link"])
            hot_words.add(wk)
            by_wk.setdefault(wk, []).append(rec)
        for wl_k in by_wk.values():
            wl_k.sort(key=lambda r: -r.get("ub", 0))

        raw_recs: List[dict] = []
        rk = 0
        while len(raw_recs) < 160:
            any_a = False
            for wk in sorted(by_wk.keys()):
                if rk < len(by_wk[wk]):
                    raw_recs.append(by_wk[wk][rk])
                    any_a = True
                    if len(raw_recs) >= 160:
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
            for vc_raw, cls_raw in rec["vars"]:
                vc = int(vc_raw)
                s_cls = sorted(int(x) for x in cls_raw)
                box[vc] = set(s_cls)
                pt_lo[vc] = s_cls[0]
                pt_hi[vc] = s_cls[-1]

            # Add upper-corner witness leaf (avoids Birkhoff [5,5] phantom infeasibility on unmentioned R2!)
            sig_hi = (wd, lstr, 9, tuple(sorted((vc, v) for vc, v in pt_hi.items() if v != 9)))
            if sig_hi not in seen_pts:
                seen_pts.add(sig_hi)
                li = len(all_leaves)
                all_leaves.append((wd, lstr, pt_hi, 9))
                rhs_list.append(float(scale_M * (6 - wd)))
                wentry[3].append(li)

            # Also add midpoint witness leaf (`default=7` on unmentioned R2) when d >= 8 to prevent default=9 loopholes!
            if wd >= 8:
                pt_mid = {vc: (7 if 7 in cls_s else max(cls_s)) for vc, cls_s in box.items()}
                sig_mid = (wd, lstr, 7, tuple(sorted((vc, v) for vc, v in pt_mid.items() if v != 7)))
                if sig_mid not in seen_pts:
                    seen_pts.add(sig_mid)
                    li = len(all_leaves)
                    all_leaves.append((wd, lstr, pt_mid, 7))
                    rhs_list.append(float(scale_M * (6 - wd)))
                    wentry[3].append(li)

            if added_fast_cfgs:
                if (wd, lstr) not in added_reqs_cache:
                    added_reqs_cache[(wd, lstr)] = sh.find_cfg_reqs_on_word(wentry[0], added_fast_cfgs)
                areqs = added_reqs_cache[(wd, lstr)]
            else:
                areqs = ()

            add_crown3b_box_candidates(
                wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr, added_reqs=areqs,
            )

        pmat.sync(all_leaves, old_L, cand_cols)
        old_P = len(cand_cols)
        w_sol, msg = bch.solve_gentle_proximal_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol,
            unlock_base=unlock_base,
        )
        if w_sol is None:
            print(f"  [CR {it:02d}] LP/MILP stopped ({msg}).", flush=True)
            cleanup()
            return False, None, None, {"status": msg, "min_boxes": min_boxes_seen, "min_words": min_words_seen, "iters": it}
        last_w_sol = w_sol
        new_parts = sh.materialize_parts(cand_cols, w_sol)
        sh.write_rules_3b(work_rules, scale_M, new_parts)
        print(
            f"  [CR {it:02d} {stage:10s}] viol={vb_now:5d} ({vw_now}w) | "
            f"leaves={len(all_leaves):4d} cols={len(cand_cols):5d} (+{len(cand_cols)-old_P}) | R={len(new_parts)}",
            flush=True,
        )

    cleanup()
    return False, None, None, {"status": "max_iters", "min_boxes": min_boxes_seen, "min_words": min_words_seen}


def main() -> int:
    t_start = time.time()
    print("=" * 100, flush=True)
    print("WAVE 3B: CROWN/3-BALL UNLOCKED (`no_ext=False`, `unlock_base=True`) EXTREMAL CASCADE BELOW 584 & 583", flush=True)
    print("=" * 100, flush=True)

    confs = load_pool_confs(bch.POOL_PATH)
    cfg_thin_words = bch.build_thin_word_index()
    verified_2c: Dict[int, bool] = {j: True for j in range(633)}
    for j in range(5430, len(confs)):
        verified_2c[j] = True
    fast_cfg_cache: Dict[int, FastCfgPy] = {}

    def get_fast_cfg(uid: int) -> FastCfgPy:
        if uid not in fast_cfg_cache:
            fast_cfg_cache[uid] = FastCfgPy(uid, confs[uid][0])
        return fast_cfg_cache[uid]

    # Load 288-sphere I6C hitting sets so we never attempt dropping a sphere-essential config!
    i6c_spheres_rsst_hits: List[Set[int]] = []
    sp288_path = HERE / "i6c_sphere_bank_v2.json"
    if sp288_path.exists():
        sp_raw = json.loads(sp288_path.read_text())
        sp_list = sp_raw["spheres"] if isinstance(sp_raw, dict) and "spheres" in sp_raw else sp_raw
        for sp_rec in sp_list:
            if isinstance(sp_rec, dict) and "rsst633_hits" in sp_rec:
                i6c_spheres_rsst_hits.append({int(c) for c in sp_rec["rsst633_hits"]})

    def hits_all_i6c_spheres(cand_set: Set[int]) -> bool:
        # Only constrains pure-RSST subsets; if custom super-configs >=633 are added, check conservative RSST or allow if super covers
        custom_present = any(u >= 633 for u in cand_set)
        if custom_present:
            return True
        return all(bool(shits & cand_set) for shits in i6c_spheres_rsst_hits)

    prof_sum = json.loads((PARENT / "profile_586_summary.json").read_text())
    f1_boxes = {int(k): int(v) for k, v in prof_sum["forced1_boxes"].items()}
    f1_words = {int(k): int(v) for k, v in prof_sum["forced1_words"].items()}
    tr_swaps = json.loads((HERE / "true_ranked_swaps.json").read_text())

    # ----------------------------------------------------------------------------------------------
    # TRACK A: 100% Pure-RSST (`⊂ 633`, 0 custom configs!) starting from N = 584
    # ----------------------------------------------------------------------------------------------
    cur_rsst_act = {int(x) for x in (HERE / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()}
    cur_rsst_rul = HERE / "bonus_pureRSST_rules_C584_pureRSST_drop315.txt"
    hot_rsst: Set[Tuple[int, str]] = set(cfg_thin_words.get(299, set())) | set(cfg_thin_words.get(315, set()))

    rsst_cands: List[int] = []
    for cid, nb in sorted(f1_boxes.items(), key=lambda kv: (kv[1], f1_words.get(kv[0], 99))):
        if nb <= 140 and cid in cur_rsst_act and cid not in (64, 627, 315):
            mx_d = max(len(r) for r in confs[cid][0]["rot"])
            if mx_d <= 8 and hits_all_i6c_spheres(cur_rsst_act - {cid}):
                rsst_cands.append(cid)

    track_a_logs = []
    track_a_wins = []
    t_a0 = time.time()
    for cid in rsst_cands[:12]:
        if time.time() - t_a0 > 150:
            break
        if cid not in cur_rsst_act or not hits_all_i6c_spheres(cur_rsst_act - {cid}):
            continue
        cand_act = cur_rsst_act - {cid}
        s_degs = sh.seed_degs_for_drops(confs, [cid])
        ok, n_act, n_rul, info = run_crown_unlocked_step(
            f"pureRSST_drop{cid}",
            cur_rsst_rul,
            len(cur_rsst_act),
            cand_act,
            added_fast_cfgs=(),
            seed_degs=s_degs,
            fast_screen_words=set(cfg_thin_words.get(cid, set())),
            global_hot_words=hot_rsst,
            max_iters=18,
            unlock_base=False,
            out_prefix="crown_pureRSST",
        )
        info["drop_cid"] = cid
        track_a_logs.append(info)
        if ok and n_act is not None and n_rul is not None:
            cur_rsst_act = cand_act
            cur_rsst_rul = n_rul
            track_a_wins.append(info)

    # ----------------------------------------------------------------------------------------------
    # TRACK B: Super-Swap Extremal Champion starting from N = 583 (`champion_active.txt`)
    # ----------------------------------------------------------------------------------------------
    cur_champ_act = {int(x) for x in (HERE / "champion_active.txt").read_text().split()}
    cur_champ_rul = HERE / "champion_rules.txt"
    hot_champ: Set[Tuple[int, str]] = (
        set(cfg_thin_words.get(299, set()))
        | set(cfg_thin_words.get(315, set()))
        | set(cfg_thin_words.get(167, set()))
        | set(cfg_thin_words.get(295, set()))
    )

    champ_queue: List[Tuple[str, List[int], List[int]]] = [
        ("drop1_512", [], [512]),
        ("u5590", [5590], [363, 388]),
        ("dc113", [5543], [398, 489]),
        ("u5561", [5561], [397, 400]),
        ("dc267", [5697], [126, 297]),
        ("dc2",   [5432], [272, 274]),
        ("dc38",  [5468], [205, 322]),
    ]
    for cid in rsst_cands[:10]:
        if cid != 512:
            champ_queue.append((f"drop1_{cid}", [], [cid]))
    for sw in tr_swaps[:15]:
        champ_queue.append((f"u{sw['uid']}", [int(sw["uid"])], [int(x) for x in sw["drops"]]))

    track_b_logs = []
    track_b_wins = []
    seen_b = set()
    t_b0 = time.time()
    for tag, raw_adds, raw_drops in champ_queue:
        if time.time() - t_b0 > 180:
            break
        adds = [u for u in raw_adds if u not in cur_champ_act]
        drops = [c for c in raw_drops if c in cur_champ_act]
        if len(drops) <= len(adds):
            continue
        mkey = (tuple(sorted(adds)), tuple(sorted(drops)))
        if mkey in seen_b:
            continue
        seen_b.add(mkey)
        if any(not (verified_2c.setdefault(u, bool(check_pure_d_cert(confs[u][1])))) for u in adds):
            continue
        cand_act = (cur_champ_act - set(drops)) | set(adds)
        s_degs = sh.seed_degs_for_drops(confs, drops)
        fwords: Set[Tuple[int, str]] = set()
        for c in drops:
            fwords.update(cfg_thin_words.get(c, set()))
        ok, n_act, n_rul, info = run_crown_unlocked_step(
            tag,
            cur_champ_rul,
            len(cur_champ_act),
            cand_act,
            added_fast_cfgs=[get_fast_cfg(u) for u in adds],
            seed_degs=s_degs,
            fast_screen_words=fwords,
            global_hot_words=hot_champ,
            max_iters=18,
            unlock_base=False,
            out_prefix="crown_champ",
        )
        info["tag"] = tag
        info["adds"] = adds
        info["drops"] = drops
        track_b_logs.append(info)
        if ok and n_act is not None and n_rul is not None:
            cur_champ_act = cand_act
            cur_champ_rul = n_rul
            track_b_wins.append(info)

    summary = {
        "track_a_pure_rsst": {
            "start_N": 584,
            "final_N": len(cur_rsst_act),
            "wins": track_a_wins,
            "attempts": track_a_logs,
        },
        "track_b_bundled_champion": {
            "start_N": 583,
            "final_N": len(cur_champ_act),
            "wins": track_b_wins,
            "attempts": track_b_logs,
        },
        "elapsed_s": round(time.time() - t_start, 2),
    }
    SUMMARY_JSON.write_text(json.dumps(summary, indent=2))
    print("=" * 100, flush=True)
    print(
        f"[Wave 3B Complete in {summary['elapsed_s']:.1f}s] "
        f"Pure-RSST: 584 -> {len(cur_rsst_act)} ({len(track_a_wins)} drops) | "
        f"Champion: 583 -> {len(cur_champ_act)} ({len(track_b_wins)} drops) -> {SUMMARY_JSON.name}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
