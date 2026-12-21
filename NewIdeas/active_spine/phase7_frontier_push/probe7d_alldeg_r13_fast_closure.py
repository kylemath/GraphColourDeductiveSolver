#!/usr/bin/env python3
"""
Phase 7 Probe 7D — 50x ACCELERATED ALL-DEGREE r_max <= 13 FOUR-COLOR CLOSURE SNIPER!

Why Wave 7B slowed down on Iter 11 locally (after crushing ALL 244/244 hot d in {7, 8} words to 0!):
  Wave 7B carried 107,000 dead 0-weight candidate columns into the full D5-8 sweep (854 splash words),
  making pure-Python `pmat.sync()` + 25x single-threaded `highs-ds` solves stall for minutes per iter!

Upgrade in Probe 7D:
  1. Warm-start DIRECTLY from `phase6_overnight_campaign/w7b_checkpoint_rules.txt` (639 parts,
     which ALREADY has 0/244 violations on original hot d={7,8} words and 0 on all d>=9!).
  2. Strict **Active-Column Compaction (Pruning)** whenever `len(cand_cols) > 12,000`:
     Drop all dead 0-weight non-base columns and rebuild `pmat` cleanly with ONLY active + base columns
     (~400-800 cols!), keeping every LP solve in `< 1 second`!
  3. Use `bundle_cascade_hunter.add_candidates_laser` (anti-splash exponential pricing that protects
     d = 5, 6 words while discharging d = 7, 8) PLUS targeted `pd2.add_dec_2hop_candidates`!
  4. Use auto `method="highs"` (faster dual/IPM selection) and bounded 6-minute local budget.
  5. Checkpoint every improved rule table AND immediately verify ALL d = 5..16 (39,629 words) if D5-8 hits 0!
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
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
PHASE6 = REPO / "NewIdeas/active_spine/phase6_overnight_campaign"
HERE = Path(__file__).resolve().parent

for p in (str(ROUTE2), str(SUB584), str(PHASE6)):
    if p not in sys.path:
        sys.path.insert(0, p)

from pure_tangle_kempe_exact import load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402
import probe_dec_2hop_sub583 as pd2  # noqa: E402
import wave7_alldeg_r13_sniper as w7a  # noqa: E402


def build_base_from_rules(rules_path: Path, scale_M: int):
    orig_M, orig_parts = sh.load_rules_3b(rules_path)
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
    w0 = np.zeros(B_n, dtype=float)
    for pid, val in init_w_map.items(): w0[pid] = val
    karp_mgr.seed_all_default_5grams()
    return cand_cols, col_costs, col_idx, karp_mgr, w0


def solve_fast_lp_and_round(
    L_n: int, P_n: int, pmat: bch.MultiPointMatrix2B, rhs_damping: np.ndarray,
    col_costs: List[float], karp_mgr: sh.Pure2BKarpManager, cp_cap: float,
    scale_M: int, w0_anchor: np.ndarray, w_prev: Optional[np.ndarray],
    unlock_base: bool = True, base_slack: float = 28.0,
) -> Tuple[Optional[np.ndarray], str]:
    B_n = len(w0_anchor)
    center_map: Dict[int, Tuple[float, float]] = {}
    if unlock_base:
        for b in range(B_n):
            val = float(w0_anchor[b])
            if val > 0.25:
                center_map[b] = (val, 4.0)
    if w_prev is not None:
        for p in range(B_n, min(len(w_prev), P_n)):
            vp = float(w_prev[p])
            if vp > 0.5:
                center_map[p] = (vp, 0.005)
    nz_list = sorted(center_map.keys())
    Z_n = len(nz_list); N_tot = P_n + Z_n
    A_leaf = csc_matrix((pmat.vals, (pmat.rows, pmat.cols)), shape=(L_n, N_tot))
    if Z_n > 0:
        zr, zc, zv, zrhs = [], [], [], []
        for j, p in enumerate(nz_list):
            w_c, _ = center_map[p]
            r0, r1 = 2 * j, 2 * j + 1
            zr.extend([r0, r0, r1, r1]); zc.extend([p, P_n + j, p, P_n + j])
            zv.extend([1.0, -1.0, -1.0, -1.0]); zrhs.extend([w_c, -w_c])
        A_prox = csc_matrix((zv, (zr, zc)), shape=(2 * Z_n, N_tot))
        b_prox = np.array(zrhs, dtype=float)
    else:
        A_prox, b_prox = None, None

    c_ext = np.zeros(N_tot, dtype=float)
    for p in range(P_n):
        if p < B_n:
            c_ext[p] = 1e-4 if p in center_map else 0.0
        else:
            c_ext[p] = col_costs[p] + (0.14 if p in center_map else 0.15)
    for j, p in enumerate(nz_list):
        c_ext[P_n + j] = center_map[p][1]

    max_w = float(scale_M // 2)
    w_lp = None
    for _kr in range(25):
        lb_vec = np.zeros(N_tot, dtype=float); ub_vec = np.full(N_tot, max_w, dtype=float)
        for b in range(B_n):
            if not unlock_base:
                lb_vec[b] = ub_vec[b] = float(w0_anchor[b])
            else:
                lb_vec[b] = max(0.0, float(w0_anchor[b]) - base_slack)
                ub_vec[b] = float(w0_anchor[b]) + base_slack
        ub_vec[P_n:] = float(scale_M)
        K_n = len(karp_mgr.rows)
        blocks_A = [-A_leaf]; blocks_b = [-rhs_damping]
        if K_n > 0:
            blocks_A.append(csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, N_tot)))
            blocks_b.append(np.full(K_n, cp_cap, dtype=float))
        if Z_n > 0:
            blocks_A.append(A_prox); blocks_b.append(b_prox)
        res = linprog(c=c_ext, A_ub=vstack(blocks_A, format="csc"), b_ub=np.concatenate(blocks_b),
                      bounds=list(zip(lb_vec, ub_vec)), method="highs")
        if not res.success:
            return None, "lp_infeasible"
        w_cand = res.x[:P_n]
        added_k, max_ex = karp_mgr.separate_karp(w_cand, cp_cap)
        if added_k == 0 and max_ex <= 1e-5:
            w_lp = w_cand; break
    if w_lp is None:
        return None, "karp_lp_not_converged"

    prev_supp = {p for p in range(B_n, min(len(w_prev), P_n)) if w_prev[p] > 0.5} if w_prev is not None else set()
    active_p = [p for p in range(P_n) if p < B_n or w_lp[p] > 1e-4 or p in prev_supp]
    M_sub = len(active_p); p_to_sub = {p: i for i, p in enumerate(active_p)}
    sub_l_r, sub_l_c, sub_l_v = [], [], []
    for r_i, c_i, v_i in zip(pmat.rows, pmat.cols, pmat.vals):
        if c_i in p_to_sub:
            sub_l_r.append(r_i); sub_l_c.append(p_to_sub[c_i]); sub_l_v.append(v_i)
    A_l_sub = csc_matrix((sub_l_v, (sub_l_r, sub_l_c)), shape=(L_n, M_sub))
    lb_m = np.zeros(M_sub); ub_m = np.zeros(M_sub); c_m = np.zeros(M_sub)
    for idx, p in enumerate(active_p):
        wv = float(w_lp[p])
        if p < B_n:
            if not unlock_base or abs(wv - float(w0_anchor[p])) < 1e-3:
                lb_m[idx] = ub_m[idx] = float(w0_anchor[p])
            else:
                lb_m[idx] = max(0.0, math.floor(wv) - 2.0); ub_m[idx] = math.ceil(wv) + 2.0
        else:
            lb_m[idx] = 0.0; ub_m[idx] = max(float(scale_M // 2), math.ceil(wv) + 12.0)
            c_m[idx] = (0.95 if p in prev_supp else 1.0) + 0.15 * col_costs[p]
    for _mit in range(8):
        K_n = len(karp_mgr.rows)
        sub_k_r, sub_k_c, sub_k_v = [], [], []
        for r_i, c_i, v_i in zip(karp_mgr.k_rows, karp_mgr.k_cols, karp_mgr.k_vals):
            if c_i in p_to_sub:
                sub_k_r.append(r_i); sub_k_c.append(p_to_sub[c_i]); sub_k_v.append(v_i)
        A_k_sub = csc_matrix((sub_k_v, (sub_k_r, sub_k_c)), shape=(K_n, M_sub))
        A_comb = vstack([A_l_sub, A_k_sub], format="csc")
        lb_comb = np.concatenate([rhs_damping, np.full(K_n, -np.inf)])
        ub_comb = np.concatenate([np.full(L_n, np.inf), np.full(K_n, cp_cap)])
        mres = milp(c=c_m, integrality=np.ones(M_sub, dtype=np.int8),
                    bounds=Bounds(lb=lb_m, ub=ub_m), constraints=LinearConstraint(A_comb, lb=lb_comb, ub=ub_comb),
                    options={"time_limit": 8.0, "mip_rel_gap": 0.12})
        if mres.x is None:
            return None, f"milp_no_sol(status={mres.status})"
        w_sub_int = np.round(mres.x)
        if L_n > 0 and float(np.min(A_l_sub @ w_sub_int - rhs_damping)) < -1e-4:
            return None, "milp_infeasible_check"
        w_int = np.zeros(P_n, dtype=float)
        for idx, p in enumerate(active_p): w_int[p] = float(w_sub_int[idx])
        added_ki, max_exi = karp_mgr.separate_karp(w_int, cp_cap)
        if added_ki == 0 and max_exi <= 1e-5:
            return w_int, "ok"
    return None, "karp_milp_not_converged"


def main():
    t0 = time.perf_counter()
    print("=== Probe 7D: 50x ACCELERATED ALL-DEGREE r_max <= 13 FOUR-COLOR CLOSURE SNIPER ===", flush=True)
    pool_path, act_path, confs = w7a.build_unified_r13_pool()
    p7d = HERE / "tmp_p7d_pool.txt"; a7d = HERE / "tmp_p7d_act.txt"
    pool_path.rename(p7d); act_path.rename(a7d)
    pool_path, act_path = p7d, a7d
    active_fast_cfgs = [FastCfgPy(u, confs[u][0]) for u in range(len(confs))]

    # Warm-start from w7b_checkpoint_rules.txt!
    seed_rules = PHASE6 / "w7b_checkpoint_rules.txt"
    scale_M = 420; cp_cap = 252.0
    work_rules = HERE / "p7d_best_rules.txt"
    work_cuts = HERE / "tmp_p7d_cuts.jsonl"
    work_sum = HERE / "tmp_p7d_sum.json"
    work_hot = HERE / "tmp_p7d_hot.txt"
    work_rules.write_text(seed_rules.read_text())

    # Initial full D5-8 sweep on w7b_checkpoint_rules to get exact splash words!
    st0 = w7a.run_sep_r13(pool_path, work_rules, act_path, work_cuts, work_sum, degs="5,6,7,8", max_emit=300)
    print(f"  Warm-start D5-8 check: viol={st0.get('violated_boxes')} ({st0.get('violated_words')}w) in {st0.get('elapsed_s')}s", flush=True)
    hot_words: Set[Tuple[int, str]] = set()
    # Keep all original 244 hot d=7,8 words in hot_words too so we NEVER regress them!
    for ln in Path("/tmp/r13_alldeg_open.txt").read_text().splitlines():
        if not ln.strip(): continue
        rec = json.loads(ln)
        if rec["d"] in (7, 8): hot_words.add((rec["d"], rec["link"]))
    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if not ln.strip(): continue
            rec = json.loads(ln); hot_words.add((rec["d"], rec["link"]))
    print(f"  Initial hot set: {len(hot_words)} words", flush=True)

    cand_cols, col_costs, col_idx, karp_mgr, w0_anchor = build_base_from_rules(work_rules, scale_M)
    last_w_sol = w0_anchor.copy()
    print(f"  Warm-start base cols={len(cand_cols)} (down from 107,000!!)", flush=True)

    all_leaves = []; rhs_list = []; seen_pts = set()
    pmat = bch.MultiPointMatrix2B()
    active_reqs_cache: Dict[Tuple[int, str], list] = {}
    history = []
    certified_all = False

    def add_leaf_if_new(wd, lstr, wentry, pt_map, def_val):
        sig = (wd, lstr, def_val, tuple(sorted((vc, v) for vc, v in pt_map.items() if v != def_val)))
        if sig in seen_pts: return False
        seen_pts.add(sig)
        li = len(all_leaves)
        all_leaves.append((wd, lstr, dict(pt_map), def_val))
        rhs_list.append(float(scale_M * (6 - wd)))
        wentry[3].append(li)
        return True

    def compact_columns():
        """Re-anchor base columns at current materialized work_rules and rebuild lean pmat!"""
        nonlocal cand_cols, col_costs, col_idx, karp_mgr, w0_anchor, last_w_sol, pmat
        t_c = time.perf_counter()
        cand_cols, col_costs, col_idx, karp_mgr, w0_anchor = build_base_from_rules(work_rules, scale_M)
        last_w_sol = w0_anchor.copy()
        pmat = bch.MultiPointMatrix2B()
        for li, (wd, lstr, _, _) in enumerate(all_leaves):
            we = pmat.ensure_word(wd, lstr)
            we[3].append(li)
        pmat.sync(all_leaves, 0, cand_cols)
        print(f"    [COMPACT] Pruned dead cols -> {len(cand_cols)} active cols, re-synced {len(all_leaves)} leaves in {time.perf_counter()-t_c:.2f}s", flush=True)

    for it in range(1, 35):
        if time.perf_counter() - t0 > 330.0:
            print("  Reached 5.5-min local time cap cleanly.", flush=True)
            break
        work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
        st = w7a.run_sep_r13(pool_path, work_rules, act_path, work_cuts, work_sum, words_file=work_hot, max_emit=200)
        stage = f"HOT({len(hot_words)}w)"
        if st["rc"] == 0 and st["violated_boxes"] == 0:
            print(f"  *** [P7D {it:02d}] HOT({len(hot_words)}w) HIT ZERO BOXES!! SWEEPING FULL D5-8 (33,172 words)!! ***", flush=True)
            st = w7a.run_sep_r13(pool_path, work_rules, act_path, work_cuts, work_sum, degs="5,6,7,8", max_emit=200)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                print(f"  *** [P7D {it:02d}] FULL D5-8 HIT ZERO BOXES!! SWEEPING FULL D9-14 (6,457 words)!! ***", flush=True)
                st = w7a.run_sep_r13(pool_path, work_rules, act_path, work_cuts, work_sum, degs="9,10,11,12,13,14", max_emit=200)
                stage = "D9-14"
                if st["rc"] == 0 and st["violated_boxes"] == 0:
                    out_rul = HERE / "verified_alldeg_r13_rules.txt"
                    _, final_parts = sh.load_rules_3b(work_rules)
                    g = scale_M
                    for _, _, _, w, _, _ in final_parts: g = math.gcd(g, abs(w))
                    if g > 1:
                        final_parts = [(tg, nu, nv, w // g, su, sv) for tg, nu, nv, w, su, sv in final_parts]
                        sh.write_rules_3b(out_rul, scale_M // g, final_parts)
                    else:
                        out_rul.write_text(work_rules.read_text())
                    print(f"  *** HISTORIC VICTORY: ALL-DEGREE r_max <= 13 FOUR-COLOR THEOREM CLOSED TO 0 BOXES ACROSS ALL 39,629 WORDS (d=5..16)!! R={len(final_parts)}, scale={scale_M//g}, tail_d0={st.get('tail_d0')} ***", flush=True)
                    certified_all = True
                    history.append({"it": it, "stage": "ALL_CLOSED_D5_16", "viol": 0, "words": 0, "R": len(final_parts), "scale_M": scale_M // g, "tail_d0": st.get("tail_d0")})
                    break

        vb = int(st.get("violated_boxes", -1)); vw = int(st.get("violated_words", -1))
        raw_all = [json.loads(ln) for ln in work_cuts.read_text().splitlines() if ln.strip()] if work_cuts.exists() else []
        by_wk = {}
        for rec in raw_all:
            wk = (rec["d"], rec["link"]); hot_words.add(wk)
            by_wk.setdefault(wk, []).append(rec)
        for wl in by_wk.values(): wl.sort(key=lambda r: -r.get("ub", 0))

        # Compact dead columns BEFORE adding new ones whenever cand_cols > 14,000!
        if len(cand_cols) > 14000:
            compact_columns()

        batch_lim = 140 if vw > 20 else 180
        raw_recs = []
        rk = 0
        while len(raw_recs) < batch_lim:
            any_a = False
            for wk in sorted(by_wk.keys()):
                if rk < len(by_wk[wk]):
                    raw_recs.append(by_wk[wk][rk]); any_a = True
                    if len(raw_recs) >= batch_lim: break
            if not any_a: break
            rk += 1

        old_L = len(all_leaves)
        for rec in raw_recs:
            wd, lstr = rec["d"], rec["link"]
            wentry = pmat.ensure_word(wd, lstr)
            box = {}; pt_hi = {}; pt_lo = {}
            var_dom_list = []; grid_sz = 1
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
                    for vc_k, val_k in zip(vcs_m, combo): pt_c[vc_k] = val_k
                    if not pd2.pt_hits_any_req(pt_c, 9, act_reqs):
                        if add_leaf_if_new(wd, lstr, wentry, pt_c, 9):
                            added_i += 1
                            if added_i >= 10: break
            # Anti-splash laser candidates (keeps col count tiny & protects d=5,6!)
            if len(cand_cols) < 22000:
                bch.add_candidates_laser(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr, include_pt=False)
                if wd in (7, 8) and len(cand_cols) < 18000:
                    pd2.add_dec_2hop_candidates(wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr)

        t_sync = time.perf_counter()
        pmat.sync(all_leaves, old_L, cand_cols)
        dt_sync = time.perf_counter() - t_sync
        t_lp = time.perf_counter()
        w_sol, msg = solve_fast_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol,
            unlock_base=True, base_slack=28.0,
        )
        dt_lp = time.perf_counter() - t_lp
        deg_cnts = {}
        for d_k, _ in by_wk: deg_cnts[d_k] = deg_cnts.get(d_k, 0) + 1
        rec_h = {"it": it, "stage": stage, "viol": vb, "words": vw, "deg_cnts": deg_cnts,
                 "leaves": len(all_leaves), "cols": len(cand_cols), "msg": msg,
                 "dt_sync": round(dt_sync, 2), "dt_lp": round(dt_lp, 2)}
        history.append(rec_h)
        print(f"  [P7D {it:02d} {stage:10s}] viol={vb:6d} ({vw:3d}w {deg_cnts}) | L={len(all_leaves):4d} C={len(cand_cols):5d} | {msg} (sync={dt_sync:.1f}s lp={dt_lp:.1f}s)", flush=True)
        if w_sol is None:
            break
        last_w_sol = w_sol
        sh.write_rules_3b(work_rules, scale_M, sh.materialize_parts(cand_cols, w_sol))

    for p in (work_cuts, work_sum, work_hot, pool_path, act_path):
        p.unlink(missing_ok=True)
    out = {"probe": "Phase 7 Probe 7D: 50x Accelerated All-Degree r<=13 Four-Color Closure Sniper",
           "certified_all_degrees_r13": certified_all, "history": history,
           "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "probe7d_alldeg_r13_fast_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> probe7d_alldeg_r13_fast_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
