#!/usr/bin/env python3
"""
No Man's Land 3-Hop Zero-Splash DEC Sniper (`TH3B` + `TH2B` + `Closed-B2`)
===========================================================================
Pushes strictly below our lowest known proofs (`N = 579` bundled, `N = 580 ⊂ 633` pure-RSST)
by injecting algebraic 3-hop zero-splash Kirchhoff relays (`TH3B`, verified across all 288 `I6C`
spheres by `test_th3b_soundness.py`) into the exact `bin_sep --no-ext` column-generation loop.

Every `TH3B` column decomposes into 3 (or 6 if asymmetric) pure `n_v = 0` `Part3B` legs:
  - Leg 1 (`h0 -> u1`, `-w`): drains `-w` from violated hub `h0` into spoke `u1` (`L1 in 5..8`)
  - Leg 2 (`u1 -> u2`, `+w`): relays `+w` from `u1` to adjacent spoke `u2` (`L2 in 5..8`), canceling `u1`
  - Leg 3 (`u2 -> s`,  `+w`): pushes `+w` from `u2` to outer sink `s` (`9+`, `8`, or `7`), canceling `u2`

Because `N[u1] U N[u2]` lies 100% inside `Window2B` (`vc < 300`, `no_ext = True`), `TH3B` strictly
extends `TH2B` from 1-ball guards `N[u]` to 2-spoke union guards `N[u1] U N[u2]` with ZERO
intermediate splash on both `u1` and `u2` and 100% compatibility with Lean 4 `SignedH9DP`!

Runs gently on local Mac Studio (`nice -n 10 --threads 2`) or full-speed on PAICE/Vulcan.
"""
from __future__ import annotations

import argparse
import json
import math
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
BUNDLE = HERE.parent / "sub584_bundle"
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))
sys.path.insert(0, str(BUNDLE))
sys.path.insert(0, str(HERE))

from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import probe_dec_2hop_sub583 as pd2  # noqa: E402
import vulcan_dec2hop_cascade as w1  # noqa: E402
import vulcan_dec2hop_wave2 as w2  # noqa: E402
import test_th3b_soundness as th3  # noqa: E402

Range = Tuple[int, int]
SubType = Tuple[Range, Range, Tuple[Range, ...]]
FULL: Range = (5, 9)


def register_threehop_3b(
    L1: int,
    L2: int,
    su1: Tuple[SubType, ...],
    su2: Tuple[SubType, ...],
    delta1: int,
    delta2: int,
    cost: float,
    cand_cols: List[List[sh.Part3B]],
    col_costs: List[float],
    col_idx: Dict[tuple, int],
    karp_mgr: sh.Pure2BKarpManager,
    prefix: str = "TH3B",
) -> int:
    """Registers a mirror-closed 3-leg `TH3B` zero-splash column (`n_v == 0` ONLY)."""
    if not (5 <= L1 <= 8 and 5 <= L2 <= 8):
        return 0
    if not (1 <= delta1 < L1 and 1 <= delta2 < L2):
        return 0
    parts_tmp = th3.make_th3b_mirror_closed_parts("TMP", L1, L2, su1, su2, delta1, delta2, weight=1)
    # Canonical key invariant under mirroring and leg ordering
    sig = tuple(sorted((nu, nv, w, su, sv) for _, nu, nv, w, su, sv in parts_tmp))
    canon = ("TH3B", sig)
    if canon in col_idx:
        pid = col_idx[canon]
        if cost < col_costs[pid]:
            col_costs[pid] = cost
        return 0
    pid = len(cand_cols)
    col_idx[canon] = pid
    parts = th3.make_th3b_mirror_closed_parts(f"{prefix}_{pid+1}", L1, L2, su1, su2, delta1, delta2, weight=1)
    cand_cols.append(parts)
    col_costs.append(cost)
    karp_mgr.register_col(pid, parts)
    return 1


def _dom_range(W: sh.Window2B, v: int, bmap: Dict[int, Set[int]], default_to_9: bool = False) -> Range:
    kind, val = W.deg_info(v)
    if kind == "dec":
        return (val, val)
    if kind == "open" or val >= 300:
        return FULL
    s = bmap.get(val)
    if s:
        return (min(s), max(s))
    return (9, 9) if default_to_9 else FULL


def _extract_mode_a2_union(
    W: sh.Window2B,
    i1: int,
    i2: int,
    bmap: Dict[int, Set[int]],
) -> Optional[Tuple[int, int, List[Range], List[Range], int, List[int]]]:
    """
    Extracts `(L1, L2, u1_spokes, u2_outer, delta1, u2_outer_vids)` for adjacent spokes
    `u1 = 1 + i1`, `u2 = 1 + i2` of hub `0` in `Window2B`.
    Here `u1_spokes` has length `L1` with:
      slot 1 = b (right common neighbor of u1->u2)
      slot 2 = u2
      slot 3 = a (left common neighbor of u1->u2)
    and `u2_outer` has length `L2 - 3` (CCW around u2 strictly from b to a).
    """
    u1 = 1 + i1
    u2 = 1 + i2
    L1 = W.link[i1]
    L2 = W.link[i2]
    if not (5 <= L1 <= 8 and 5 <= L2 <= 8):
        return None
    R1 = W.rot_w[i1]
    R2 = W.rot_w[i2]
    if len(R1) != L1 or len(R2) != L2:
        return None
    if u2 not in R1 or u1 not in R2:
        return None

    idx_u2_in_R1 = R1.index(u2)
    # Anchor R1 so slot 2 = u2 -> anchor = (idx_u2_in_R1 - 2) % L1
    anc1 = (idx_u2_in_R1 - 2) % L1
    u1_vids = [R1[(anc1 + k) % L1] for k in range(L1)]
    if 0 not in u1_vids:
        return None
    slot_h0 = u1_vids.index(0)
    delta1 = (2 - slot_h0) % L1
    if delta1 == 0:
        return None

    b_vid = u1_vids[1]
    a_vid = u1_vids[3]
    if b_vid not in R2 or a_vid not in R2:
        return None

    idx_u1_in_R2 = R2.index(u1)
    # In R2 (CCW around u2): (..., a_vid, u1, b_vid, g_1, ..., g_{L2-3})
    # Verify orientation: succ(u2, u1) == b_vid and pred(u2, u1) == a_vid
    if R2[(idx_u1_in_R2 + 1) % L2] != b_vid or R2[(idx_u1_in_R2 - 1) % L2] != a_vid:
        return None

    u2_outer_vids = [R2[(idx_u1_in_R2 + 2 + k) % L2] for k in range(L2 - 3)]
    u1_spokes = [_dom_range(W, v, bmap) for v in u1_vids]
    u1_spokes[2] = (L2, L2)
    u2_outer = [_dom_range(W, v, bmap) for v in u2_outer_vids]
    return L1, L2, u1_spokes, u2_outer, delta1, u2_outer_vids


def add_th3b_candidates(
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
    """Adds standard `TH2B` + `Closed-B2` columns PLUS `TH3B` 3-hop zero-splash union columns."""
    added = pd2.add_dec_2hop_candidates(
        W, box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr, added_reqs=added_reqs
    )
    d = W.d
    if d > 9:
        return added

    b_suf = {vc: sh.suffix9_set(cls) for vc, cls in box.items()}
    b_hi = {vc: {v} for vc, v in pt_hi.items()}
    b_variants = [(0.0, box), (0.015, b_suf), (0.04, b_hi)]

    for i1 in range(d):
        if W.link[i1] > 8:
            continue
        for step in (+1, -1):
            i2 = (i1 + step) % d
            if W.link[i2] > 8:
                continue
            for base_c, bmap in b_variants:
                ext = _extract_mode_a2_union(W, i1, i2, bmap)
                if ext is None:
                    continue
                L1, L2, u1_spokes, u2_outer, delta1, u2_outer_vids = ext

                # Candidate sink indices in u2_outer (g_1 .. g_{L2-3}):
                # In su2: slot 0 = g_{L2-3}, slot 1 = a, slot 2 = u1, slot 3 = b, slot 4..L2-1 = g_1..g_{L2-4}
                # So u2_outer[m] (0 <= m < L2-3) sits at slot `(4 + m) % L2`, giving `delta2 = (2 + m) % L2`.
                for m, (s_lo, s_hi) in enumerate(u2_outer):
                    if u2_outer_vids[m] == 0:
                        continue
                    delta2 = (2 + m) % L2
                    if delta2 == 0:
                        continue
                    if s_lo == 9 and s_hi == 9:
                        sink_cost = 0.018 if (L1 >= 6 and L2 >= 6) else 0.045
                    elif 7 <= s_lo and s_hi <= 8:
                        sink_cost = 0.065 if s_lo == 8 else 0.14
                    else:
                        continue

                    # Variant 1: Full union guard `N[u1] U N[u2]`
                    su1, su2 = th3.build_edge_union_pair(L1, L2, u1_spokes, u2_outer)
                    added += register_threehop_3b(
                        L1, L2, su1, su2, delta1, delta2, base_c + sink_cost,
                        cand_cols, col_costs, col_idx, karp_mgr,
                    )

                    # Variant 2: Relaxed u1-outer (keep u1's R1/a/b/h0 + full u2_outer) for wider box coverage
                    u1_rel = list(u1_spokes)
                    slot_h0 = (2 - delta1) % L1
                    for k in range(L1):
                        if k not in (1, 2, 3, slot_h0):
                            u1_rel[k] = FULL
                    if u1_rel != u1_spokes:
                        su1_r, su2_r = th3.build_edge_union_pair(L1, L2, u1_rel, u2_outer)
                        added += register_threehop_3b(
                            L1, L2, su1_r, su2_r, delta1, delta2, base_c + sink_cost + 0.012,
                            cand_cols, col_costs, col_idx, karp_mgr,
                        )

                    # Variant 3: Relaxed u2-outer (keep only sink m + u1_spokes) for maximum transfer generality
                    u2_rel = [FULL] * len(u2_outer)
                    u2_rel[m] = (s_lo, s_hi)
                    if u2_rel != u2_outer:
                        su1_r2, su2_r2 = th3.build_edge_union_pair(L1, L2, u1_spokes, u2_rel)
                        added += register_threehop_3b(
                            L1, L2, su1_r2, su2_r2, delta1, delta2, base_c + sink_cost + 0.010,
                            cand_cols, col_costs, col_idx, karp_mgr,
                        )
    return added


def run_sep_nice(
    bin_sep: Path,
    rules_path: Path,
    active_path: Path,
    cuts_out: Path,
    sum_out: Path,
    threads: int,
    words_file: Optional[Path] = None,
    degs: Optional[str] = None,
    max_emit: int = 180,
    no_ext: bool = True,
    use_nice: bool = True,
) -> dict:
    sum_out.unlink(missing_ok=True)
    cuts_out.unlink(missing_ok=True)
    cmd = (["nice", "-n", "10"] if use_nice else []) + [
        str(bin_sep),
        "--pool", str(bch.POOL_PATH),
        "--rules", str(rules_path),
        "--active", str(active_path),
        "--mode", "sep",
        "--max-emit", str(max_emit),
        "--threads", str(max(1, int(threads))),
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
    if sum_out.exists():
        st = json.loads(sum_out.read_text())
        st["rc"] = p.returncode
        return st
    return {"rc": p.returncode, "violated_boxes": -1, "violated_words": -1, "stderr": p.stderr[-300:]}


def run_th3b_target(
    bin_sep: Path,
    label: str,
    seed_rules_path: Path,
    target_active_ids: Set[int],
    active_fast_cfgs: Sequence[FastCfgPy],
    added_fast_cfgs: Sequence[FastCfgPy],
    threads: int,
    max_iters: int = 32,
    max_leaves: int = 4000,
    max_cols: int = 65000,
    unlock_base: bool = False,
    use_nice: bool = True,
) -> Tuple[bool, Optional[Path], Optional[Path], Dict[str, Any]]:
    t0 = time.time()
    scale_M = 420
    cp_cap = 252.0  # lambda* = 12/1 at SCALE=20 -> tail_d0 = 15

    work_active = HERE / f"tmp_th3b_{label}_act.txt"
    work_rules = HERE / f"tmp_th3b_{label}_rul.txt"
    work_cuts = HERE / f"tmp_th3b_{label}_cuts.jsonl"
    work_sum = HERE / f"tmp_th3b_{label}_sum.json"
    work_hot = HERE / f"tmp_th3b_{label}_hot.txt"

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

    hot_words: Set[Tuple[int, str]] = set()
    st0 = run_sep_nice(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs="5,6,7,8", max_emit=180, no_ext=True, use_nice=use_nice)
    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln)
                hot_words.add((rec["d"], rec["link"]))
    print(
        f"=== [TH3B-SNIPER] {label} | target_N={len(target_active_ids)} | "
        f"seed_viol={st0.get('violated_boxes', -1)} ({st0.get('violated_words', -1)}w) | unlock={unlock_base} ===",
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
        st = run_sep_nice(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, words_file=work_hot, max_emit=200, no_ext=True, use_nice=use_nice)
        stage = f"HOT({len(hot_words)}w)"

        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = run_sep_nice(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs="5,6,7,8", max_emit=200, no_ext=True, use_nice=use_nice)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                st = run_sep_nice(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs="9,10,11,12,13,14", max_emit=200, no_ext=True, use_nice=use_nice)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_act = HERE / f"verified_th3b_active_C{len(target_active_ids)}_{label}.txt"
                    out_rul = HERE / f"verified_th3b_rules_C{len(target_active_ids)}_{label}.txt"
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
                    st_full = run_sep_nice(bin_sep, out_rul, out_act, work_cuts, work_sum, threads, max_emit=8, no_ext=True, use_nice=use_nice)
                    if st_full["rc"] == 0 and st_full["violated_boxes"] == 0 and st_full["tail_d0"] <= 15:
                        cleanup()
                        dt = round(time.time() - t0, 2)
                        n_th3b = sum(1 for tg, *_ in final_parts if tg.startswith("TH3B_"))
                        print(
                            f"  *** [TH3B CERTIFIED NO-MANS-LAND WIN! N={len(target_active_ids)}] "
                            f"R={st_full['parts']} (TH3B_legs={n_th3b}) SCALE={st_full['scale_M']} "
                            f"max_cp={st_full['max_cp']} tail_d0={st_full['tail_d0']} ({dt}s) ***",
                            flush=True,
                        )
                        return True, out_act, out_rul, {
                            "label": label,
                            "status": "CERTIFIED_ZERO_BOXES",
                            "N": len(target_active_ids),
                            "R": st_full["parts"],
                            "th3b_legs": n_th3b,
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
            print(f"  [TH3B {it:02d}] Reached budget cap (leaves={len(all_leaves)}, cols={len(cand_cols)}).", flush=True)
            break

        raw_all = [json.loads(ln) for ln in work_cuts.read_text().splitlines() if ln.strip()]
        by_wk: Dict[Tuple[int, str], List[dict]] = {}
        for rec in raw_all:
            wk = (rec["d"], rec["link"])
            hot_words.add(wk)
            by_wk.setdefault(wk, []).append(rec)
        last_residual_words = sorted([f"{w[0]}:{w[1]}" for w in by_wk.keys()])[:10]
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
        old_C = len(cand_cols)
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
            if (vw_now <= 5 or vb_now <= 180) and var_dom_list and wd <= 8 and int_added_per_word.get((wd, lstr), 0) < 48:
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

            add_th3b_candidates(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr, added_reqs=areqs)

        pmat.sync(all_leaves, old_L, cand_cols)
        w_sol, msg = bch.solve_gentle_proximal_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol,
            unlock_base=unlock_base,
        )
        if w_sol is None:
            print(f"  [TH3B {it:02d}] LP/MILP stopped ({msg}) | residual={last_residual_words[:4]}.", flush=True)
            cleanup()
            return False, None, None, {
                "label": label, "status": msg, "min_any_words": min_any_words,
                "iters": it, "residual_words": last_residual_words, "elapsed_s": round(time.time() - t0, 2),
            }
        last_w_sol = w_sol
        new_parts = sh.materialize_parts(cand_cols, w_sol)
        n_th3b_now = sum(1 for tg, *_ in new_parts if tg.startswith("TH3B_"))
        sh.write_rules_3b(work_rules, scale_M, new_parts)
        print(
            f"  [TH3B {it:02d} {stage:10s}] viol={vb_now:5d} ({vw_now}w) | "
            f"leaves={len(all_leaves):5d} (+{len(all_leaves)-old_L}) cols={len(cand_cols):6d} (+{len(cand_cols)-old_C}) | "
            f"R={len(new_parts)} (th3b={n_th3b_now}) {last_residual_words[:3]}",
            flush=True,
        )

    cleanup()
    return False, None, None, {
        "label": label, "status": "max_iters_or_cap", "min_any_words": min_any_words,
        "residual_words": last_residual_words, "elapsed_s": round(time.time() - t0, 2),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["bundled579", "pure580", "custom"], default="bundled579")
    ap.add_argument("--drop", type=int, default=500)
    ap.add_argument("--threads", type=int, default=2)
    ap.add_argument("--max-iters", type=int, default=28)
    ap.add_argument("--unlock-base", action="store_true")
    ap.add_argument("--no-nice", action="store_true")
    ap.add_argument("--seed-active", type=str, default="")
    ap.add_argument("--seed-rules", type=str, default="")
    args = ap.parse_args()

    bin_sep = HERE / "bin_sep"
    if not bin_sep.exists():
        bin_sep = w1.compile_local_sep_bin()

    confs = load_pool_confs(bch.POOL_PATH)
    fast_cfg_cache: Dict[int, FastCfgPy] = {}

    def get_fast_cfg(uid: int) -> FastCfgPy:
        if uid not in fast_cfg_cache:
            fast_cfg_cache[uid] = FastCfgPy(uid, confs[uid][0])
        return fast_cfg_cache[uid]

    if args.mode == "bundled579":
        seed_act = BUNDLE / "verified_dec2hop_w2_sh2_active_C579_drop1_174_fb.txt"
        seed_rul = BUNDLE / "verified_dec2hop_w2_sh2_rules_C579_drop1_174_fb.txt"
    elif args.mode == "pure580":
        seed_act = BUNDLE / "verified_dec2hop_w2_sh0_active_C580_pureRSST_drop311_fb.txt"
        seed_rul = BUNDLE / "verified_dec2hop_w2_sh0_rules_C580_pureRSST_drop311_fb.txt"
    else:
        seed_act = Path(args.seed_active)
        seed_rul = Path(args.seed_rules)

    base_active = {int(x) for x in seed_act.read_text().split() if x.strip()}
    if args.drop not in base_active:
        print(f"ERROR: drop {args.drop} not in seed active set ({len(base_active)} configs)!", flush=True)
        return 1
    target_active = set(base_active) - {args.drop}
    active_fcs = [get_fast_cfg(u) for u in sorted(target_active)]

    label = f"{args.mode}_drop{args.drop}{'_ul' if args.unlock_base else ''}"
    ok, out_act, out_rul, meta = run_th3b_target(
        bin_sep, label, seed_rul, target_active, active_fcs, (),
        threads=args.threads, max_iters=args.max_iters,
        unlock_base=args.unlock_base, use_nice=(not args.no_nice),
    )
    out_json = HERE / f"th3b_result_{label}.json"
    out_json.write_text(json.dumps(meta, indent=2))
    print(f"Saved result -> {out_json.name} (ok={ok})", flush=True)
    return 0 if ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
