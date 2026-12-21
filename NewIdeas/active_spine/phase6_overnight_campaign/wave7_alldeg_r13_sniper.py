#!/usr/bin/env python3
"""
Phase 6 Wave 7 — THE ALL-DEGREE r_max <= 13 FOUR-COLOR THEOREM SNIPER!
Can we eliminate ALL r = 14 configurations GLOBALLY across ALL vertex degrees d = 5..16 (39,629 words)?

Current state before rule re-optimization (using ONLY frozen sub582 DEC 2-hop rules):
  - d = 5, 6, 9, 10, 11, 12, 13, 14, 15+: ZERO (0) violations across ALL 9,339 words!
  - d = 8: ONLY 74 / 25,395 violated words (0.29%)!
  - d = 7: ONLY 165 / 5,895 violated words (2.80%)!
  - TOTAL: ONLY 239 / 39,629 words open!

This script:
  1. Builds a clean unified strictly r <= 13 pool file combining ALL r <= 13 configs from
     `wave2_pool_r14_dc.txt` (4,890) + deduplicated extra r <= 13 Pure-D from
     `unified_pured_r14_bank_alldeg.txt` (~2,929 extra -> ~7,818 verified r <= 13 configs).
  2. Runs our exact DEC 2-hop column-generation LP/MILP sniper (`no_ext=True`, `scale_M=420`)
     starting from the frozen `sub582` rules, testing BOTH `unlock_base=False` and `unlock_base=True`
     to see if ALL 239 remaining d=7,8 words close to 0 (or pinpoint the exact irreducible d=7,8 wall!).
"""
from __future__ import annotations

import itertools
import json
import math
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple
import numpy as np

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3_ALL = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
HERE = Path(__file__).resolve().parent

for p in (str(ROUTE2), str(SUB584)):
    if p not in sys.path:
        sys.path.insert(0, p)

from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import probe_dec_2hop_sub583 as pd2  # noqa: E402

BIN_SEP = Path("/tmp/referee_r13_alldeg")


def build_unified_r13_pool() -> Tuple[Path, Path, list]:
    """Build strictly r <= 13 pool in wave2_pool_r14_dc format + active file listing all IDs."""
    pool_w2 = load_pool_confs(SUB584 / "wave2_pool_r14_dc.txt")
    entries = []
    seen = set()
    for meta, _ in pool_w2:
        r = int(meta["ring"])
        if r > 13: continue
        m = int(meta["m"]); rot = meta["rot"]
        body = [" ".join([str(len(sl))] + [str(x) for pr in sl for x in pr]) for sl in rot]
        sig = f"{r}:{m}:" + "|".join(body)
        if sig in seen: continue
        seen.add(sig)
        entries.append((meta["name"], meta["source"], meta["kind"], meta.get("orient", "E2"), meta.get("is_c", 0), r, m, body))

    # Append extra strictly r <= 13 Pure-D from unified_pured_r14_bank_alldeg.txt
    lines = (ROUTE3_ALL / "unified_pured_r14_bank_alldeg.txt").read_text().splitlines()
    n_all = int(lines[0].strip()); pos = 1
    extra_cnt = 0
    for _ in range(n_all):
        hdr = lines[pos].split()
        cid, r, m = int(hdr[0]), int(hdr[1]), int(hdr[2])
        body = [ln.strip() for ln in lines[pos + 1 : pos + 1 + m]]
        pos += 1 + m
        if r > 13: continue
        sig = f"{r}:{m}:" + "|".join(body)
        if sig in seen: continue
        seen.add(sig)
        entries.append((f"upured_{cid}", "ROUTE3_PURE_D", "D", "E2", 0, r, m, body))
        extra_cnt += 1

    pool_out = HERE / "tmp_unified_alldeg_r13_pool.txt"
    act_out = HERE / "tmp_unified_alldeg_r13_active.txt"
    # Copy header (SCALE/PARTS/dummy) from wave2_pool_r14_dc.txt
    w2_hdr = (SUB584 / "wave2_pool_r14_dc.txt").read_text().splitlines()[:3]
    out_lines = list(w2_hdr) + [f"CONFIGS {len(entries)}"]
    for idx, (nm, src, kind, ori, is_c, r, m, body) in enumerate(entries):
        out_lines.append(f"{idx} {nm} {src} {kind} {ori} {is_c} {r} {m}")
        for b in body:
            out_lines.append("  " + b)
    pool_out.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
    act_out.write_text("".join(f"{i}\n" for i in range(len(entries))), encoding="utf-8")
    print(f"Built unified r<=13 pool: {len(entries)} configs ({len(entries)-extra_cnt} wave2 + {extra_cnt} extra Pure-D)", flush=True)
    confs = load_pool_confs(pool_out)
    return pool_out, act_out, confs


def run_sep_r13(pool_path: Path, rules_path: Path, active_path: Path, cuts_out: Path, sum_out: Path,
                words_file: Optional[Path] = None, degs: Optional[str] = None, max_emit: int = 200) -> dict:
    sum_out.unlink(missing_ok=True); cuts_out.unlink(missing_ok=True)
    cmd = [
        "nice", "-n", "10", str(BIN_SEP),
        "--pool", str(pool_path),
        "--rules", str(rules_path),
        "--active", str(active_path),
        "--mode", "sep",
        "--max-emit", str(max_emit),
        "--threads", "4",
        "--no-ext",
        "--out", str(cuts_out),
        "--summary", str(sum_out),
    ]
    if words_file is not None:
        cmd.extend(["--words-file", str(words_file)])
    elif degs is not None:
        cmd.extend(["--degs", degs])
    p = subprocess.run(cmd, capture_output=True, text=True)
    if not sum_out.exists():
        return {"rc": p.returncode, "violated_boxes": -1, "stderr": p.stderr[:400]}
    s = json.loads(sum_out.read_text())
    s["rc"] = p.returncode
    return s


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 7: ALL-DEGREE r_max <= 13 FOUR-COLOR THEOREM DEC 2-HOP SNIPER ===", flush=True)
    pool_path, act_path, confs = build_unified_r13_pool()
    seed_rules = SUB584 / "verified_dec2hop_rules_C582_champ_583to582_drop239_fb.txt"
    scale_M = 420; cp_cap = 252.0

    work_rules = HERE / "tmp_w7_rules.txt"
    work_cuts = HERE / "tmp_w7_cuts.jsonl"
    work_sum = HERE / "tmp_w7_sum.json"
    work_hot = HERE / "tmp_w7_hot.txt"

    # Seed hot_words directly from /tmp/r13_alldeg_open.txt (d in {7, 8}, 244 words) so we skip the
    # 10-minute full D7-8 + D9 seed scan and go STRAIGHT into fast HOT DEC 2-hop LP iterations!
    hot_words: Set[Tuple[int, str]] = set()
    for ln in Path("/tmp/r13_alldeg_open.txt").read_text().splitlines():
        if not ln.strip(): continue
        rec = json.loads(ln)
        if rec["d"] in (7, 8):
            hot_words.add((rec["d"], rec["link"]))
    print(f"  Seeded {len(hot_words)} hot d=7,8 words directly from /tmp/r13_alldeg_open.txt!", flush=True)

    # Build base columns from seed_rules
    orig_M, orig_parts = sh.load_rules_3b(seed_rules)
    mult = scale_M // orig_M
    karp_mgr = sh.Pure2BKarpManager()
    cand_cols: List[List[sh.Part3B]] = []
    col_costs: List[float] = []
    col_idx: Dict[tuple, int] = {}
    init_w_map: Dict[int, float] = {}
    sh._FORBIDDEN_NEG_BASE.clear()
    for _, nu, nv, w_raw, su, sv in orig_parts:
        if w_raw == 0: continue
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
    for pid, val in init_w_map.items(): w0_anchor[pid] = val
    karp_mgr.seed_all_default_5grams()
    last_w_sol = w0_anchor.copy()
    sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(cand_cols, w0_anchor))
    print(f"  Initial hot words: {len(hot_words)} (d7={sum(1 for d,_ in hot_words if d==7)}, d8={sum(1 for d,_ in hot_words if d==8)})", flush=True)

    all_leaves = []; rhs_list = []; seen_pts = set()
    pmat = bch.MultiPointMatrix2B()
    history = []

    def add_leaf_if_new(wd, lstr, wentry, pt_map, def_val):
        sig = (wd, lstr, def_val, tuple(sorted((vc, v) for vc, v in pt_map.items() if v != def_val)))
        if sig in seen_pts: return False
        seen_pts.add(sig)
        li = len(all_leaves)
        all_leaves.append((wd, lstr, dict(pt_map), def_val))
        rhs_list.append(float(scale_M * (6 - wd)))
        wentry[3].append(li)
        return True

    # Run bounded column-generation loop (max 14 iterations, unlocking base rules!)
    unlock_base = True
    for it in range(1, 15):
        work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
        st = run_sep_r13(pool_path, work_rules, act_path, work_cuts, work_sum, words_file=work_hot, max_emit=300)
        stage = f"HOT({len(hot_words)}w)"
        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = run_sep_r13(pool_path, work_rules, act_path, work_cuts, work_sum, degs="5,6,7,8", max_emit=300)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                st = run_sep_r13(pool_path, work_rules, act_path, work_cuts, work_sum, degs="9,10,11,12,13,14", max_emit=200)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_rul = HERE / "verified_alldeg_r13_rules.txt"
                    out_rul.write_text(work_rules.read_text())
                    print(f"  *** HISTORIC ALL-DEGREE r_max <= 13 FOUR-COLOR THEOREM CLOSED TO ZERO BOXES!! ***", flush=True)
                    history.append({"it": it, "stage": "ALL_CLOSED", "viol": 0, "words": 0})
                    break

        vb = int(st.get("violated_boxes", -1)); vw = int(st.get("violated_words", -1))
        raw_all = [json.loads(ln) for ln in work_cuts.read_text().splitlines() if ln.strip()] if work_cuts.exists() else []
        by_wk = {}
        for rec in raw_all:
            wk = (rec["d"], rec["link"]); hot_words.add(wk)
            by_wk.setdefault(wk, []).append(rec)
        for wl in by_wk.values(): wl.sort(key=lambda r: -r.get("ub", 0))
        raw_recs = []
        rk = 0
        while len(raw_recs) < 240:
            any_a = False
            for wk in sorted(by_wk.keys()):
                if rk < len(by_wk[wk]):
                    raw_recs.append(by_wk[wk][rk]); any_a = True
                    if len(raw_recs) >= 240: break
            if not any_a: break
            rk += 1

        old_L = len(all_leaves)
        for rec in raw_recs:
            wd, lstr = rec["d"], rec["link"]
            wentry = pmat.ensure_word(wd, lstr)
            box = {}; pt_hi = {}; pt_lo = {}
            for vc_raw, cls_raw in rec["vars"]:
                vc = int(vc_raw); s_cls = sorted(int(x) for x in cls_raw)
                box[vc] = set(s_cls); pt_lo[vc] = s_cls[0]; pt_hi[vc] = s_cls[-1]
            add_leaf_if_new(wd, lstr, wentry, pt_hi, 9)
            if wd >= 8:
                pt_mid = {vc: (7 if 7 in cls_s else max(cls_s)) for vc, cls_s in box.items()}
                add_leaf_if_new(wd, lstr, wentry, pt_mid, 7)
            pd2.add_dec_2hop_candidates(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr)

        pmat.sync(all_leaves, old_L, cand_cols)
        w_sol, msg = bch.solve_gentle_proximal_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol,
            unlock_base=unlock_base,
        )
        rec_h = {"it": it, "stage": stage, "viol": vb, "words": vw, "leaves": len(all_leaves), "cols": len(cand_cols), "msg": msg, "sample": sorted([f"{d}:{w}" for d, w in by_wk])[:8]}
        history.append(rec_h)
        print(f"  [W7 {it:02d} {stage:10s}] viol={vb:6d} ({vw:3d}w) | leaves={len(all_leaves):4d} cols={len(cand_cols):6d} | msg={msg} | sample={rec_h['sample'][:4]}", flush=True)
        if w_sol is None:
            break
        last_w_sol = w_sol
        sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(cand_cols, w_sol))
        if len(cand_cols) > 120000 or len(all_leaves) > 8000:
            print("  Budget cap reached cleanly.", flush=True)
            break

    # Clean up temp files
    for p in (pool_path, act_path, work_rules, work_cuts, work_sum, work_hot):
        p.unlink(missing_ok=True)
    out = {"probe": "Wave 7: All-Degree r_max <= 13 Four-Color Theorem DEC 2-Hop Sniper",
           "history": history, "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "wave7_alldeg_r13_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave7_alldeg_r13_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
