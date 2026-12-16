#!/usr/bin/env python3
"""
4-Shard Parallel 16-Core DEC Zero-Splash 2-Hop Extremal Cascade for PAICE / Vulcan
(`NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/vulcan_dec2hop_cascade.py`)

Drives parallel cascading configuration reductions starting from our two new DEC 2-hop records:
  - Shards 0 & 1 (Pure-RSST Track, `0` custom configs):
      Starts from `N = 583 ⊂ 633` (`verified_dec2hop_active_C583_pureRSST_584to583_drop239_fb.txt`, `R = 357`)
      and cascades even/odd sphere-safe (`288 / 288` I6C spheres) RSST `1-for-0` drops (`583 -> 582 -> 581 -> ... ⊂ 633`).
  - Shards 2 & 3 (Bundled Extremal Track):
      Starts from `N = 582` (`verified_dec2hop_active_C582_champ_583to582_drop239_fb.txt`, `R = 383`, `51` below RSST)
      and cascades even/odd `1-for-0` drops + `2-for-1` / `3-for-1` / `4-for-1` super-swaps (`582 -> 581 -> 580 -> ...`).

Every step is 100% pure `no_ext = True` (`n_v == 0` / `CB2` 2-ball rules, Lean-kernel compatible) and is only
accepted after passing an unconditional `--mode sep --no-ext` zero-box + `tail_d0 <= 15` sweep across all degrees.
All temp and output files are shard-isolated (`sh{shard}`) for zero multi-node filesystem contention.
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


def compile_local_sep_bin() -> Path:
    """Compile `route2_hitting_281.cpp` into process-local `/tmp` so parallel nodes never race or hit Mach-O/ELF mismatch."""
    cpp_src = PARENT / "route2_hitting_281.cpp"
    assert cpp_src.is_file(), f"Missing {cpp_src}"
    out_bin = Path(tempfile.gettempdir()) / f"route2_hitting_281_{os.getpid()}"
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", "-pthread", str(cpp_src), "-o", str(out_bin)],
        check=True,
    )
    return out_bin


def run_sep_threads(
    bin_sep: Path,
    rules_path: Path,
    active_path: Path,
    cuts_out: Path,
    sum_out: Path,
    threads: int,
    words_file: Optional[Path] = None,
    degs: Optional[str] = None,
    max_emit: int = 160,
    no_ext: bool = True,
) -> dict:
    sum_out.unlink(missing_ok=True)
    cuts_out.unlink(missing_ok=True)
    cmd = [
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
    if not sum_out.exists():
        return {"rc": p.returncode, "violated_boxes": -1, "stderr": p.stderr, "stdout": p.stdout}
    s = json.loads(sum_out.read_text())
    s["rc"] = p.returncode
    return s


def load_i6c_sphere_hits() -> List[Set[int]]:
    spheres: List[Set[int]] = []
    for p in (
        HERE / "i6c_sphere_bank_v2.json",
        PARENT / "i6c_sphere_bank.json",
        PARENT / "i6c_sphere_bank_288.json",
        PARENT / "i6c_sphere_bank_44.json",
    ):
        if not p.exists():
            continue
        raw = json.loads(p.read_text())
        sp_list = raw["spheres"] if isinstance(raw, dict) and "spheres" in raw else raw
        for rec in sp_list:
            if isinstance(rec, dict) and "rsst633_hits" in rec:
                spheres.append({int(c) for c in rec["rsst633_hits"]})
    return spheres


def run_dec2hop_move(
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
    max_iters: int = 36,
    max_cols: int = 180000,
    max_leaves: int = 14000,
    fast_screen_cap: int = 650,
) -> Tuple[bool, Optional[Path], Optional[Path], Dict[str, Any]]:
    t0 = time.time()
    scale_M = 420
    cp_cap = 252.0

    tmp_dir = Path(tempfile.gettempdir())
    pfx = f"vdec_sh{shard}_{os.getpid()}_{label}"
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
    assert scale_M % orig_M == 0, f"scale_M={scale_M} not divisible by orig_M={orig_M}"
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
    st0 = run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs=s_degs, max_emit=200, no_ext=True)
    seed_vboxes = int(st0.get("violated_boxes", -1))
    seed_vwords = int(st0.get("violated_words", -1))
    if seed_vboxes > fast_screen_cap and not unlock_base:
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
        f"\n=== [SH{shard} DEC2HOP:{label}] C={len(target_active_ids)} (prev={len(base_act)}) | "
        f"unlock={unlock_base} | seed_viol={seed_vboxes} ({seed_vwords}w) ===",
        flush=True,
    )

    all_leaves: List[Tuple[int, str, Dict[int, int], int]] = []
    rhs_list: List[float] = []
    seen_pts: Set[Tuple[int, str, int, Tuple[Tuple[int, int], ...]]] = set()
    pmat = bch.MultiPointMatrix2B()
    active_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    added_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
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
        st = run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, words_file=work_hot, max_emit=200, no_ext=True)
        stage = f"HOT({len(hot_words)}w)"

        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs="5,6,7,8", max_emit=180, no_ext=True)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                min_d58_boxes = 0
                min_d58_words = 0
                st = run_sep_threads(bin_sep, work_rules, work_active, work_cuts, work_sum, threads, degs="9,10,11,12,13,14", max_emit=180, no_ext=True)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_act = HERE / f"verified_dec2hop_sh{shard}_active_C{len(target_active_ids)}_{label}.txt"
                    out_rul = HERE / f"verified_dec2hop_sh{shard}_rules_C{len(target_active_ids)}_{label}.txt"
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
                    st_full = run_sep_threads(bin_sep, out_rul, out_act, work_cuts, work_sum, threads, max_emit=8, no_ext=True)
                    if st_full["rc"] == 0 and st_full["violated_boxes"] == 0 and st_full["tail_d0"] <= 15:
                        cleanup()
                        dt = round(time.time() - t0, 2)
                        print(
                            f"  *** [SH{shard} CERTIFIED WIN! C={len(target_active_ids)}] "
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
        if stage == "D5-8" and vb_now < min_d58_boxes:
            min_d58_boxes = vb_now
            min_d58_words = vw_now

        if len(all_leaves) > max_leaves or len(cand_cols) > max_cols:
            print(f"  [SH{shard} {it:02d}] Reached budget cap (leaves={len(all_leaves)}, cols={len(cand_cols)}).", flush=True)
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
            if vb_now <= 128 and 1 < grid_sz <= 64 and wd <= 8:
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
            print(f"  [SH{shard} {it:02d}] LP/MILP stopped ({msg}) | min_d58={min_d58_boxes} | residual={last_residual_words[:4]}.", flush=True)
            cleanup()
            return False, None, None, {
                "label": label,
                "status": msg,
                "unlock_base": unlock_base,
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
            f"  [SH{shard} {it:02d} {stage:10s}] viol={vb_now:5d} ({vw_now}w) | "
            f"leaves={len(all_leaves):4d} (+{len(all_leaves)-old_L}) cols={len(cand_cols):6d} | R={len(new_parts)} {last_residual_words[:3]}",
            flush=True,
        )

    cleanup()
    return False, None, None, {
        "label": label,
        "status": "max_iters_or_cols",
        "unlock_base": unlock_base,
        "min_d58_boxes": min_d58_boxes,
        "min_d58_words": min_d58_words,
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
    bin_sep = compile_local_sep_bin()
    try:
        confs = load_pool_confs(bch.POOL_PATH)
        name_to_uid = {confs[i][0]["name"]: i for i in range(len(confs))}
        verified_2c: Dict[int, bool] = {j: True for j in range(633)}
        for j in range(5430, len(confs)):
            verified_2c[j] = True
        cfg_thin_words = bch.build_thin_word_index()
        i6c_spheres = load_i6c_sphere_hits()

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
        summary_out = HERE / f"vulcan_dec2hop_cascade_sh{args.shard}_summary.json"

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
            # PURE-RSST TRACK (0 custom configs): Start from N = 583 ⊂ 633!
            # ------------------------------------------------------------------
            seed_act_p = HERE / "verified_dec2hop_active_C583_pureRSST_584to583_drop239_fb.txt"
            seed_rul_p = HERE / "verified_dec2hop_rules_C583_pureRSST_584to583_drop239_fb.txt"
            cur_act = {int(x) for x in seed_act_p.read_text().split()}
            cur_rul = seed_rul_p
            start_N = len(cur_act)
            hot_words: Set[Tuple[int, str]] = (
                set(cfg_thin_words.get(299, set()))
                | set(cfg_thin_words.get(315, set()))
                | set(cfg_thin_words.get(239, set()))
            )

            ordered_cids: List[int] = [512] if 512 in cur_act else []
            for cid, nb in sorted(f1_boxes.items(), key=lambda kv: (kv[1], f1_words.get(kv[0], 99))):
                if cid not in ordered_cids and cid in cur_act and cid not in (64, 627) and nb <= 400:
                    mx_d = max(len(r) for r in confs[cid][0]["rot"])
                    if mx_d <= 9 and hits_all_i6c_spheres(cur_act - {cid}):
                        ordered_cids.append(cid)

            my_cids = [c for idx, c in enumerate(ordered_cids) if (idx % 2) == args.shard]
            print(f"[SH{args.shard} PURE-RSST] Starting from N={start_N} ⊂ 633 | {len(my_cids)} sphere-safe candidates queued: {my_cids[:12]}", flush=True)

            for cid in my_cids:
                if time.time() - t_all > args.time_limit_sec:
                    print(f"[SH{args.shard}] Reached clean time limit ({args.time_limit_sec}s).", flush=True)
                    break
                if cid not in cur_act or not hits_all_i6c_spheres(cur_act - {cid}):
                    continue
                cand_act = cur_act - {cid}
                act_fast = [get_fast_cfg(u) for u in sorted(cand_act)]
                h_init = hot_words | set(cfg_thin_words.get(cid, set()))

                ok, n_act, n_rul, info = run_dec2hop_move(
                    args.shard, bin_sep, args.threads, f"pureRSST_drop{cid}_fb",
                    cur_rul, cur_act, cand_act, [cid], (), act_fast, h_init, confs,
                    unlock_base=False,
                )
                info["drop_cid"] = cid
                attempts.append(info)
                if not ok and info.get("status") != "fast_screen_skip" and int(info.get("min_d58_boxes", 999999)) <= 128:
                    ok2, n_act2, n_rul2, info2 = run_dec2hop_move(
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
                flush_summary("pure_rsst", start_N, len(cur_act))

            flush_summary("pure_rsst", start_N, len(cur_act))
        else:
            # ------------------------------------------------------------------
            # BUNDLED EXTREMAL TRACK: Start from N = 582 (51 below RSST)!
            # ------------------------------------------------------------------
            seed_act_p = HERE / "verified_dec2hop_active_C582_champ_583to582_drop239_fb.txt"
            seed_rul_p = HERE / "verified_dec2hop_rules_C582_champ_583to582_drop239_fb.txt"
            cur_act = {int(x) for x in seed_act_p.read_text().split()}
            cur_rul = seed_rul_p
            start_N = len(cur_act)
            hot_words = (
                set(cfg_thin_words.get(299, set()))
                | set(cfg_thin_words.get(315, set()))
                | set(cfg_thin_words.get(167, set()))
                | set(cfg_thin_words.get(295, set()))
                | set(cfg_thin_words.get(239, set()))
            )

            tier_z_raw = [
                ("dc267_d7_2for1", [532, 533], ["dc_super_267_r13_m10"], 10.0),
                ("dc2_d8_2for1", [554, 528], ["dc_super_2_r12_m9"], 15.0),
                ("dc184_d9_2for1", [590, 596], ["dc_super_184_r13_m10"], 20.0),
                ("dc31_d8_2for1", [406, 462], ["dc_super_31_r13_m9"], 30.0),
                ("dc85_d7_2for1", [537, 565], ["dc_super_85_r13_m10"], 35.0),
                ("dc113_d8_2for1", [489, 398], ["dc_super_113_r12_m8"], 40.0),
                ("dc27_d8_2for1", [365, 337], ["dc_super_27_r12_m8"], 45.0),
                ("dc89_d8_2for1", [385, 361], ["dc_super_89_r13_m10"], 50.0),
                ("nl2651_4for1", [575, 579, 584, 585], ["nl2651_r12"], 55.0),
                ("nl2704_3for1", [572, 594, 605], ["nl2704_r13"], 60.0),
            ]
            cands: List[Dict[str, Any]] = []
            for tg, drs, adds, sc in tier_z_raw:
                cands.append({"tag": tg, "add_uids": [name_to_uid[nm] for nm in adds], "drops": drs, "score": sc})

            for cid, nb in sorted(f1_boxes.items(), key=lambda kv: (kv[1], f1_words.get(kv[0], 99))):
                if cid in cur_act and cid < 633 and cid not in (64, 627) and nb <= 260:
                    mx_d = max(len(r) for r in confs[cid][0]["rot"])
                    if mx_d <= 9:
                        cands.append({"tag": f"drop1_{cid}", "add_uids": [], "drops": [cid], "score": float(nb)})

            tr_swaps = json.loads((HERE / "true_ranked_swaps.json").read_text())
            for sw in tr_swaps:
                cands.append({
                    "tag": f"u{sw['uid']}",
                    "add_uids": [int(sw["uid"])],
                    "drops": [int(x) for x in sw["drops"]],
                    "score": float(sw.get("true_boxes", 500)) / max(1, abs(int(sw.get("net", -1)))),
                })
            cands.sort(key=lambda c: c["score"])

            seen_mkeys: Set[Tuple[Tuple[int, ...], Tuple[int, ...]]] = set()
            dedup_cands: List[Dict[str, Any]] = []
            for c in cands:
                mk = (tuple(sorted(c["add_uids"])), tuple(sorted(c["drops"])))
                if mk not in seen_mkeys:
                    seen_mkeys.add(mk)
                    dedup_cands.append(c)

            parity = args.shard - 2
            my_cands = [c for idx, c in enumerate(dedup_cands) if (idx % 2) == parity]
            print(f"[SH{args.shard} BUNDLED] Starting from N={start_N} | {len(my_cands)} moves queued: {[c['tag'] for c in my_cands[:12]]}", flush=True)

            for cand in my_cands:
                if time.time() - t_all > args.time_limit_sec:
                    print(f"[SH{args.shard}] Reached clean time limit ({args.time_limit_sec}s).", flush=True)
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

                ok, n_act, n_rul, info = run_dec2hop_move(
                    args.shard, bin_sep, args.threads, f"{cand['tag']}_fb",
                    cur_rul, cur_act, cand_act, drops, add_fast, act_fast, h_init, confs,
                    unlock_base=False,
                )
                info["tag"] = cand["tag"]
                info["adds"] = adds
                info["drops"] = drops
                attempts.append(info)
                if not ok and info.get("status") != "fast_screen_skip" and int(info.get("min_d58_boxes", 999999)) <= 128:
                    ok2, n_act2, n_rul2, info2 = run_dec2hop_move(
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
                flush_summary("bundled", start_N, len(cur_act))

            flush_summary("bundled", start_N, len(cur_act))

        print(f"=== [SH{args.shard} COMPLETE in {time.time()-t_all:.1f}s] wins={len(wins)} -> {summary_out.name} ===", flush=True)
        return 0
    finally:
        bin_sep.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
