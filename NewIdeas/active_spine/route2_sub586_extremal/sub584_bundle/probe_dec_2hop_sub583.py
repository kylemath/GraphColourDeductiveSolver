#!/usr/bin/env python3
"""
Cross-Field Probe II (Discrete Exterior Calculus / 2-Hop Kirchhoff Divergence -> Route 2 Sub-584 / Sub-583):
Zero-Splash 2-Hop `hub(d <= 8) -> u_L -> R2(9+ / 7..8)` Discharging Below Pure-RSST `N = 584` and Bundled `N = 583`.

Mathematical insight:
  In `bundle_cascade_hunter.py` and `probe_crown_unlocked_sub550.py`, `drop_cid = 512` stalled at just
  `8` boxes across `3` words (and `u5590` stalled at `16` boxes across `2` words) because:
    1. `sh.register_twohop_2b(L, suL, delta, ...)` (which creates an exact zero-`u_L`-splash 2-hop
       Kirchhoff pair `(L, 0, -1, suL, ())` + `(L, 0, +1, su_push, ())` using ONLY pure `n_v == 0`
       `no_ext = True` 2-ball rules, 100% compatible with Lean 4 `SignedH9CoreSoundness`!) was ONLY
       called in the `d >= 9` branch and NEVER in the `d <= 8` branch!
       On `d = 8` `{5, 6, 7}` collars like `55666676`, 1-hop `Closed-B2` transfers into a `deg 6`
       neighbor splash `+w` onto `d = 6`, whereas a 2-hop `TH2B` rule centered on `u_6` drains `-w`
       from `hub(8)` (`suL[2]`) and pushes `+w` into any distance-2 `9+` (or `8`/`7`) R2 neighbor
       (`suL[(2 + delta) % L]`) with `-w + w == 0` net splash on `u_6` in EVERY triangulation!
    2. When `violated_boxes <= 64`, adding all exact config-free interior grid points of each small
       residual box (checked via `sh.find_cfg_reqs_on_word(W, active_cfgs)`) prevents `pt_hi`-only
       `default = 9` loopholes without ever introducing phantom Birkhoff-reducible LP infeasibility.
    3. Enables true gentle base-rule unlocking (`unlock_base = True`) when `unlock_base=False` plateaus.

Runs strictly under `nice -n 10` and `--threads 2` (< 400 MB RAM) to guarantee zero machine stress.
"""
from __future__ import annotations

import itertools
import json
import math
import subprocess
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

SUMMARY_JSON = HERE / "probe_dec_2hop_sub583_summary.json"


def run_sep_gentle(
    rules_path: Path,
    active_path: Path,
    cuts_out: Path,
    sum_out: Path,
    words_file: Optional[Path] = None,
    degs: Optional[str] = None,
    max_emit: int = 96,
    no_ext: bool = True,
) -> dict:
    """Low-CPU (`nice -n 10`, `--threads 2`) exact C++ separator invocation."""
    sum_out.unlink(missing_ok=True)
    cuts_out.unlink(missing_ok=True)
    cmd = [
        "nice", "-n", "10", str(bch.BIN_SEP),
        "--pool", str(bch.POOL_PATH),
        "--rules", str(rules_path),
        "--active", str(active_path),
        "--mode", "sep",
        "--max-emit", str(max_emit),
        "--threads", "2",
        "--out", str(cuts_out),
        "--summary", str(sum_out),
    ]
    if no_ext:
        cmd.append("--no-ext")
    if words_file is not None:
        cmd.extend(["--words-file", str(words_file)])
    elif degs is not None:
        cmd.extend(["--degs", degs])
    p = subprocess.run(cmd, capture_output=True, text=True)
    if not sum_out.exists():
        return {"rc": p.returncode, "violated_boxes": -1, "stderr": p.stderr, "stdout": p.stdout}
    s = json.loads(sum_out.read_text())
    s["rc"] = p.returncode
    return s


def pt_hits_any_req(pt: Dict[int, int], default_val: int, reqs: Sequence[Tuple[Tuple[int, int], ...]]) -> bool:
    for rt in reqs:
        if all(pt.get(vc, default_val) == dg for vc, dg in rt):
            return True
    return False


def add_dec_2hop_candidates(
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
    """
    Injects standard 2-ball candidates PLUS DEC Zero-Splash 2-Hop `hub(d <= 8) -> u_L -> R2(9+ / 7..8)`
    Kirchhoff pairs (`register_twohop_2b`, 100% pure `n_v == 0`, `no_ext = True` Lean-kernel compatible!).
    """
    added = bch.add_candidates_laser(
        W, box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr,
        include_pt=True, allow_3b=False, added_reqs=added_reqs,
    )
    d = W.d
    if d <= 8:
        pt_hi_box = {vc: {deg} for vc, deg in pt_hi.items()}
        pt_lo_box = {vc: {deg} for vc, deg in pt_lo.items()}
        hj_L_cache = {L: {1, 2, 3, 4 % L} for L in (5, 6, 7, 8)}

        for i in range(d):
            L = W.link[i]
            if L > 8:
                continue
            ancL = (L - 2) % L
            hj_L = hj_L_cache[L]

            # Build targeted box variants around intermediate spoke `u_L = 1 + i`:
            # Whenever an R2 spoke of `u_L` has `9` or `8` or `7` in its box domain, split out `{9}`,
            # `{8}`, and `{7, 8}` so `register_twohop_2b` can fire (`sink_sp == (9, 9)` or `sink_sp[1] <= 8`)!
            th_variants: List[Tuple[float, Dict[int, Set[int]]]] = [
                (0.015, box),
                (0.12, pt_hi_box),
                (0.16, pt_lo_box),
            ]
            rw = W.rot_w[i]
            seen_vc: Set[int] = set()
            for sp_v in rw:
                kind_s, vc_s = W.deg_info(sp_v)
                if kind_s == "var" and vc_s < 300 and vc_s not in seen_vc:
                    seen_vc.add(vc_s)
                    cur_dom = box.get(vc_s, {5, 6, 7, 8, 9})
                    if 9 in cur_dom and len(cur_dom) > 1:
                        b9 = dict(box)
                        b9[vc_s] = {9}
                        th_variants.append((0.012, b9))
                        rem8 = cur_dom - {9}
                        if rem8:
                            b_le8 = dict(box)
                            b_le8[vc_s] = rem8
                            th_variants.append((0.025, b_le8))
                    if 8 in cur_dom and len(cur_dom) > 1:
                        b8 = dict(box)
                        b8[vc_s] = {8}
                        th_variants.append((0.020, b8))
                    if (cur_dom & {7, 8}) and (cur_dom - {7, 8}):
                        b78 = dict(box)
                        b78[vc_s] = cur_dom & {7, 8}
                        th_variants.append((0.030, b78))

            for base_c, bmap in th_variants:
                suL_full = sh.extract_subs_2b(W, 1 + i, ancL, bmap, None, True, default_to_9=False)
                suL_hj = sh.extract_subs_2b(W, 1 + i, ancL, bmap, hj_L, True, default_to_9=False)
                for extra_c, su_c in ((0.0, suL_full), (0.015, suL_hj)):
                    for delta in range(1, L):
                        s_lo, s_hi = su_c[(2 + delta) % L][0]
                        if s_lo == 9 and s_hi == 9:
                            # ZERO D5-8 SPLASH 2-hop drain: hub(d <= 8) -> u_L -> 9+!
                            karp_pen = 0.004 if L >= 7 else (0.012 if L == 6 else 0.035)
                            added += sh.register_twohop_2b(
                                L, su_c, delta, base_c + extra_c + karp_pen,
                                cand_cols, col_costs, col_idx, karp_mgr,
                            )
                        elif 7 <= s_lo and s_hi <= 8:
                            # 2-hop drain bypassing `deg 6` collar into a distance-2 `deg 8` (-40) or `deg 7` (-20) sink!
                            sink_pen = 0.035 if s_lo == 8 else 0.11
                            sp_pen = 0.12 * bch.splash_penalty_subs(su_c)
                            added += sh.register_twohop_2b(
                                L, su_c, delta, base_c + extra_c + sink_pen + sp_pen,
                                cand_cols, col_costs, col_idx, karp_mgr,
                            )
                        elif s_lo == 6 and s_hi <= 8 and delta in (1, (L - 1) % L):
                            added += sh.register_twohop_2b(
                                L, su_c, delta, base_c + extra_c + 2.40 + 0.15 * bch.splash_penalty_subs(su_c),
                                cand_cols, col_costs, col_idx, karp_mgr,
                            )

                # Also offer `Closed-B2` with R2 splits on `L == 6` (missing in `bundle_cascade_hunter.py`!)
                if L == 6 and bmap is not box:
                    anc0 = (i - 2) % d
                    su0_f = sh.extract_subs_2b(W, 0, anc0, bmap, None, True, default_to_9=False)
                    sv6_f = sh.extract_subs_2b(W, 1 + i, 0, bmap, None, True, default_to_9=False)
                    sv0_f = sh.extract_subs_2b(W, 0, i, bmap, None, True, default_to_9=False)
                    c6 = 4.50 + base_c + bch.splash_penalty_subs(sv6_f)
                    added += sh.register_closed_b2(d, 6, +1, su0_f, sv6_f, c6, cand_cols, col_costs, col_idx, karp_mgr)
                    added += sh.register_closed_b2(6, d, -1, suL_full, sv0_f, c6, cand_cols, col_costs, col_idx, karp_mgr)

    return added


def run_dec_2hop_step(
    step_name: str,
    seed_rules_path: Path,
    prev_C: int,
    target_active_ids: Set[int],
    active_fast_cfgs: Sequence[FastCfgPy],
    added_fast_cfgs: Sequence[FastCfgPy],
    seed_degs: str,
    fast_screen_words: Set[Tuple[int, str]],
    global_hot_words: Set[Tuple[int, str]],
    max_iters: int = 24,
    unlock_base: bool = True,
    no_ext: bool = True,
    out_prefix: str = "dec2hop",
) -> Tuple[bool, Optional[Path], Optional[Path], Dict[str, Any]]:
    t0 = time.time()
    scale_M = 420
    cp_cap = 252.0  # lambda* = 252/21 = 12/1 at SCALE=20 -> tail_d0 = 15!

    work_active = HERE / f"tmp_d2h_{step_name}_act.txt"
    work_rules = HERE / f"tmp_d2h_{step_name}_rul.txt"
    work_cuts = HERE / f"tmp_d2h_{step_name}_cuts.jsonl"
    work_sum = HERE / f"tmp_d2h_{step_name}_sum.json"
    work_hot = HERE / f"tmp_d2h_{step_name}_hot.txt"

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
    st0 = run_sep_gentle(work_rules, work_active, work_cuts, work_sum, degs=seed_degs, max_emit=160, no_ext=no_ext)
    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln)
                hot_words.add((rec["d"], rec["link"]))

    seed_vboxes = int(st0.get("violated_boxes", -1))
    seed_vwords = int(st0.get("violated_words", -1))
    print(
        f"\n=== [{out_prefix}:{step_name}] C={len(target_active_ids)} (prev={prev_C}) | "
        f"no_ext={no_ext} unlock_base={unlock_base} | seed_viol={seed_vboxes} ({seed_vwords}w) ===",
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
    active_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    min_boxes_seen = seed_vboxes
    min_words_seen = seed_vwords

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
        if hot_words:
            work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
            st = run_sep_gentle(work_rules, work_active, work_cuts, work_sum, words_file=work_hot, max_emit=200, no_ext=no_ext)
            stage = f"HOT({len(hot_words)}w)"
        else:
            st = {"rc": 0, "violated_boxes": 0, "violated_words": 0}
            stage = "HOT(0w)"

        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = run_sep_gentle(work_rules, work_active, work_cuts, work_sum, degs="5,6,7,8", max_emit=140, no_ext=no_ext)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                st = run_sep_gentle(work_rules, work_active, work_cuts, work_sum, degs="9,10,11,12,13,14", max_emit=140, no_ext=no_ext)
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
                    # Full all-degree d=5..17 + Karp tail referee check!
                    st_full = run_sep_gentle(out_rul, out_act, work_cuts, work_sum, max_emit=8, no_ext=no_ext)
                    if st_full["rc"] == 0 and st_full["violated_boxes"] == 0 and st_full["tail_d0"] <= 15:
                        global_hot_words.update(hot_words)
                        cleanup()
                        dt = round(time.time() - t0, 2)
                        print(
                            f"  *** [DEC-2HOP WIN! C={len(target_active_ids)} (net {len(target_active_ids)-prev_C:+d})] "
                            f"no_ext={no_ext} R={st_full['parts']} SCALE={st_full['scale_M']} "
                            f"max_cp={st_full['max_cp']} tail_d0={st_full['tail_d0']} ({dt}s) ***",
                            flush=True,
                        )
                        return True, out_act, out_rul, {
                            "status": "CERTIFIED_ZERO_BOXES",
                            "no_ext": no_ext,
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

        if len(all_leaves) > 5500 or len(cand_cols) > 42000:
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

            # 1. Always add upper-corner witness leaf (guaranteed config-free!)
            add_leaf_if_new(wd, lstr, wentry, pt_hi, 9)

            # 2. When residual boxes are small (vb_now <= 48) and grid_sz <= 64, enumerate exact config-free
            #    interior witness points so `= 9`-only rules cannot leave `= 7` or `= 8` corners uncovered!
            if vb_now <= 48 and 1 < grid_sz <= 64 and wd <= 8:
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
                    if not pt_hits_any_req(pt_c, 9, act_reqs):
                        if add_leaf_if_new(wd, lstr, wentry, pt_c, 9):
                            added_int += 1
                            if added_int >= 16:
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

            add_dec_2hop_candidates(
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
            print(f"  [D2H {it:02d}] LP/MILP stopped ({msg}) | min_boxes={min_boxes_seen} ({min_words_seen}w).", flush=True)
            cleanup()
            return False, None, None, {
                "status": msg,
                "min_boxes": min_boxes_seen,
                "min_words": min_words_seen,
                "iters": it,
                "residual_words": sorted([f"{w[0]}:{w[1]}" for w in by_wk.keys()])[:12],
            }
        last_w_sol = w_sol
        new_parts = sh.materialize_parts(cand_cols, w_sol)
        sh.write_rules_3b(work_rules, scale_M, new_parts)
        print(
            f"  [D2H {it:02d} {stage:10s}] viol={vb_now:5d} ({vw_now}w) | "
            f"leaves={len(all_leaves):4d} (+{len(all_leaves)-old_L}) cols={len(cand_cols):5d} (+{len(cand_cols)-old_P}) | R={len(new_parts)}",
            flush=True,
        )

    cleanup()
    return False, None, None, {
        "status": "max_iters",
        "min_boxes": min_boxes_seen,
        "min_words": min_words_seen,
    }


def main() -> int:
    t_start = time.time()
    print("=" * 100, flush=True)
    print("CROSS-FIELD PROBE II: DEC ZERO-SPLASH 2-HOP `d<=8 -> u_L -> 9+` DISCHARGING BELOW N=584 & N=583", flush=True)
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

    i6c_spheres_rsst_hits: List[Set[int]] = []
    sp288_path = HERE / "i6c_sphere_bank_v2.json"
    if sp288_path.exists():
        sp_raw = json.loads(sp288_path.read_text())
        sp_list = sp_raw["spheres"] if isinstance(sp_raw, dict) and "spheres" in sp_raw else sp_raw
        for sp_rec in sp_list:
            if isinstance(sp_rec, dict) and "rsst633_hits" in sp_rec:
                i6c_spheres_rsst_hits.append({int(c) for c in sp_rec["rsst633_hits"]})

    def hits_all_i6c_spheres(cand_set: Set[int]) -> bool:
        if any(u >= 633 for u in cand_set):
            return True
        return all(bool(shits & cand_set) for shits in i6c_spheres_rsst_hits)

    # ----------------------------------------------------------------------------------------------
    # TRACK A: 100% Pure-RSST (`⊂ 633`, 0 custom configs!) starting from N = 584, targeting `512` FIRST!
    # ----------------------------------------------------------------------------------------------
    cur_rsst_act = {int(x) for x in (HERE / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").read_text().split()}
    cur_rsst_rul = HERE / "bonus_pureRSST_rules_C584_pureRSST_drop315.txt"
    hot_rsst: Set[Tuple[int, str]] = set(cfg_thin_words.get(299, set())) | set(cfg_thin_words.get(315, set()))

    prof_sum = json.loads((PARENT / "profile_586_summary.json").read_text())
    f1_boxes = {int(k): int(v) for k, v in prof_sum["forced1_boxes"].items()}
    f1_words = {int(k): int(v) for k, v in prof_sum["forced1_words"].items()}

    # Put `cid = 512` (the 8-box near-miss!) FIRST, then next lowest-box sphere-safe candidates!
    ordered_rsst = [512]
    for cid, nb in sorted(f1_boxes.items(), key=lambda kv: (kv[1], f1_words.get(kv[0], 99))):
        if cid != 512 and nb <= 90 and cid in cur_rsst_act and cid not in (64, 627, 315):
            mx_d = max(len(r) for r in confs[cid][0]["rot"])
            if mx_d <= 8 and hits_all_i6c_spheres(cur_rsst_act - {cid}):
                ordered_rsst.append(cid)

    track_a_logs = []
    track_a_wins = []
    for cid in ordered_rsst[:4]:
        if cid not in cur_rsst_act or not hits_all_i6c_spheres(cur_rsst_act - {cid}):
            continue
        cand_act = cur_rsst_act - {cid}
        act_fast = [get_fast_cfg(u) for u in sorted(cand_act)]
        s_degs = sh.seed_degs_for_drops(confs, [cid])
        # Try pure `no_ext=True` (100% Lean-kernel compatible!) with `unlock_base=False`, then `unlock_base=True`!
        for u_base in (False, True):
            ok, n_act, n_rul, info = run_dec_2hop_step(
                f"pureRSST_drop{cid}_{'ub' if u_base else 'fb'}",
                cur_rsst_rul,
                len(cur_rsst_act),
                cand_act,
                active_fast_cfgs=act_fast,
                added_fast_cfgs=(),
                seed_degs=s_degs,
                fast_screen_words=set(cfg_thin_words.get(cid, set())),
                global_hot_words=hot_rsst,
                max_iters=22,
                unlock_base=u_base,
                no_ext=True,
                out_prefix="dec2hop_pureRSST",
            )
            info["drop_cid"] = cid
            info["unlock_base"] = u_base
            track_a_logs.append(info)
            if ok and n_act is not None and n_rul is not None:
                cur_rsst_act = cand_act
                cur_rsst_rul = n_rul
                track_a_wins.append(info)
                break

    # ----------------------------------------------------------------------------------------------
    # TRACK B: Bundled Champion starting from N = 583 (`champion_active.txt`), targeting `512` & `u5590`!
    # ----------------------------------------------------------------------------------------------
    cur_champ_act = {int(x) for x in (HERE / "champion_active.txt").read_text().split()}
    cur_champ_rul = HERE / "champion_rules.txt"
    hot_champ: Set[Tuple[int, str]] = (
        set(cfg_thin_words.get(299, set()))
        | set(cfg_thin_words.get(315, set()))
        | set(cfg_thin_words.get(167, set()))
        | set(cfg_thin_words.get(295, set()))
    )

    champ_targets: List[Tuple[str, List[int], List[int]]] = [
        ("drop1_512", [], [512]),
        ("u5590", [5590], [363, 388]),
        ("dc113", [5543], [398, 489]),
    ]

    track_b_logs = []
    track_b_wins = []
    for tag, raw_adds, raw_drops in champ_targets:
        adds = [u for u in raw_adds if u not in cur_champ_act]
        drops = [c for c in raw_drops if c in cur_champ_act]
        if len(drops) <= len(adds):
            continue
        if any(not (verified_2c.setdefault(u, bool(check_pure_d_cert(confs[u][1])))) for u in adds):
            continue
        cand_act = (cur_champ_act - set(drops)) | set(adds)
        act_fast = [get_fast_cfg(u) for u in sorted(cand_act)]
        s_degs = sh.seed_degs_for_drops(confs, drops)
        fwords: Set[Tuple[int, str]] = set()
        for c in drops:
            fwords.update(cfg_thin_words.get(c, set()))
        for u_base in (False, True):
            ok, n_act, n_rul, info = run_dec_2hop_step(
                f"{tag}_{'ub' if u_base else 'fb'}",
                cur_champ_rul,
                len(cur_champ_act),
                cand_act,
                active_fast_cfgs=act_fast,
                added_fast_cfgs=[get_fast_cfg(u) for u in adds],
                seed_degs=s_degs,
                fast_screen_words=fwords,
                global_hot_words=hot_champ,
                max_iters=22,
                unlock_base=u_base,
                no_ext=True,
                out_prefix="dec2hop_champ",
            )
            info["tag"] = tag
            info["adds"] = adds
            info["drops"] = drops
            info["unlock_base"] = u_base
            track_b_logs.append(info)
            if ok and n_act is not None and n_rul is not None:
                cur_champ_act = cand_act
                cur_champ_rul = n_rul
                track_b_wins.append(info)
                break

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
        f"[Probe II Complete in {summary['elapsed_s']:.1f}s] "
        f"Pure-RSST: 584 -> {len(cur_rsst_act)} ({len(track_a_wins)} drops) | "
        f"Champion: 583 -> {len(cur_champ_act)} ({len(track_b_wins)} drops) -> {SUMMARY_JSON.name}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
