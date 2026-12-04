#!/usr/bin/env python3
"""
Targeted Stage-1 Sniper Finisher (`sniper_finisher.py`) inside `sub584_bundle/`.

1. Certifies Pure-RSST `N = 584` (`active_585_rsst_only \ {315}`, `584 ⊂ 633`, 0 custom configs!).
2. Runs uncapped 26-iteration Stage-1 closure (`allow_3b=False`, `0.03` proximal anchor, `mip_rel_gap=0.015`,
   zero slow Stage 2) on the 4 near-zero finalists (`u5590` @ 16 D5-8 boxes, `dc113` @ 110, `u5561` @ 171,
   `u5543` @ 413) plus rapid Stage-1 sweep of untested candidates `#10..#120` (`5697 [126,297]`,
   `5432 [272,274]`, `u5431`, `u5465`, `u5502`, `u5450`, and top `d=7,8` `1-for-0` specialists).
"""

from __future__ import annotations
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))

from pure_tangle_kempe_exact import check_pure_d_cert, load_pool_confs  # noqa: E402
from verify_sub586 import FastCfgPy  # noqa: E402
import sub585_surgical_hunt as sh  # noqa: E402
import bundle_cascade_hunter as bch  # noqa: E402


def solve_sniper_lp_and_round(
    L_n: int,
    P_n: int,
    pmat: bch.MultiPointMatrix2B,
    rhs_damping: np.ndarray,
    col_costs: List[float],
    karp_mgr: sh.Pure2BKarpManager,
    cp_cap: float,
    scale_M: int,
    w0_anchor: np.ndarray,
    w_prev: Optional[np.ndarray],
) -> Optional[np.ndarray]:
    B_n = len(w0_anchor)
    center_map: Dict[int, Tuple[float, float]] = {}
    if w_prev is not None:
        lim_p = min(len(w_prev), P_n)
        for p in range(B_n, lim_p):
            vp = float(w_prev[p])
            if vp > 0.5:
                center_map[p] = (vp, 0.025)

    nz_list = sorted(center_map.keys())
    Z_n = len(nz_list)
    N_tot = P_n + Z_n

    A_leaf = csc_matrix((pmat.vals, (pmat.rows, pmat.cols)), shape=(L_n, N_tot))
    if Z_n > 0:
        zr, zc, zv, zrhs = [], [], [], []
        for j, p in enumerate(nz_list):
            w_c, _ = center_map[p]
            r0, r1 = 2 * j, 2 * j + 1
            zr.extend([r0, r0, r1, r1])
            zc.extend([p, P_n + j, p, P_n + j])
            zv.extend([1.0, -1.0, -1.0, -1.0])
            zrhs.extend([w_c, -w_c])
        A_prox = csc_matrix((zv, (zr, zc)), shape=(2 * Z_n, N_tot))
        b_prox = np.array(zrhs, dtype=float)
    else:
        A_prox, b_prox = None, None

    c_ext = np.zeros(N_tot, dtype=float)
    for p in range(P_n):
        c_ext[p] = 0.0 if p < B_n else (col_costs[p] + (0.12 if p in center_map else 0.16))
    for j, p in enumerate(nz_list):
        c_ext[P_n + j] = center_map[p][1]

    max_w = float(scale_M // 2)
    w_lp: Optional[np.ndarray] = None
    for _ in range(25):
        lb_vec = np.zeros(N_tot, dtype=float)
        ub_vec = np.full(N_tot, max_w, dtype=float)
        for b in range(B_n):
            lb_vec[b] = float(w0_anchor[b])
            ub_vec[b] = float(w0_anchor[b])
        ub_vec[P_n:] = float(scale_M)

        K_n = len(karp_mgr.rows)
        blocks_A = [-A_leaf]
        blocks_b = [-rhs_damping]
        if K_n > 0:
            A_karp = csc_matrix((karp_mgr.k_vals, (karp_mgr.k_rows, karp_mgr.k_cols)), shape=(K_n, N_tot))
            blocks_A.append(A_karp)
            blocks_b.append(np.full(K_n, cp_cap, dtype=float))
        if Z_n > 0:
            blocks_A.append(A_prox)
            blocks_b.append(b_prox)

        res = linprog(c=c_ext, A_ub=vstack(blocks_A, format="csc"), b_ub=np.concatenate(blocks_b), bounds=list(zip(lb_vec, ub_vec)), method="highs-ds")
        if not res.success:
            return None
        w_cand = res.x[:P_n]
        added_k, max_ex = karp_mgr.separate_karp(w_cand, cp_cap)
        if added_k == 0 and max_ex <= 1e-5:
            w_lp = w_cand
            break
    if w_lp is None:
        return None

    prev_supp = {p for p in range(B_n, min(len(w_prev), P_n)) if w_prev[p] > 0.5} if w_prev is not None else set()
    active_p = [p for p in range(P_n) if p < B_n or w_lp[p] > 1e-4 or p in prev_supp]
    M_sub = len(active_p)
    p_to_sub = {p: idx for idx, p in enumerate(active_p)}

    sub_l_r, sub_l_c, sub_l_v = [], [], []
    for r_i, c_i, v_i in zip(pmat.rows, pmat.cols, pmat.vals):
        if c_i in p_to_sub:
            sub_l_r.append(r_i)
            sub_l_c.append(p_to_sub[c_i])
            sub_l_v.append(v_i)
    A_l_sub = csc_matrix((sub_l_v, (sub_l_r, sub_l_c)), shape=(L_n, M_sub))

    lb_m = np.zeros(M_sub, dtype=float)
    ub_m = np.zeros(M_sub, dtype=float)
    c_m = np.zeros(M_sub, dtype=float)
    for idx, p in enumerate(active_p):
        wv = float(w_lp[p])
        if p < B_n:
            lb_m[idx] = float(w0_anchor[p])
            ub_m[idx] = float(w0_anchor[p])
            c_m[idx] = 0.0
        else:
            lb_m[idx] = 0.0
            ub_m[idx] = max(float(scale_M // 2), math.ceil(wv) + 12.0)
            c_m[idx] = (0.80 if p in prev_supp else 1.0) + 0.15 * col_costs[p]

    for _ in range(6):
        K_n = len(karp_mgr.rows)
        sub_k_r, sub_k_c, sub_k_v = [], [], []
        for r_i, c_i, v_i in zip(karp_mgr.k_rows, karp_mgr.k_cols, karp_mgr.k_vals):
            if c_i in p_to_sub:
                sub_k_r.append(r_i)
                sub_k_c.append(p_to_sub[c_i])
                sub_k_v.append(v_i)
        A_k_sub = csc_matrix((sub_k_v, (sub_k_r, sub_k_c)), shape=(K_n, M_sub))
        A_comb = vstack([A_l_sub, A_k_sub], format="csc")
        lb_comb = np.concatenate([rhs_damping, np.full(K_n, -np.inf)])
        ub_comb = np.concatenate([np.full(L_n, np.inf), np.full(K_n, cp_cap)])

        mres = milp(
            c=c_m,
            integrality=np.ones(M_sub, dtype=np.int8),
            bounds=Bounds(lb=lb_m, ub=ub_m),
            constraints=LinearConstraint(A_comb, lb=lb_comb, ub=ub_comb),
            options={"time_limit": 4.0, "mip_rel_gap": 0.015},
        )
        if mres.x is None:
            return None
        w_sub_int = np.round(mres.x)
        if L_n > 0 and float(np.min(A_l_sub @ w_sub_int - rhs_damping)) < -1e-4:
            return None
        w_int = np.zeros(P_n, dtype=float)
        for idx, p in enumerate(active_p):
            w_int[p] = float(w_sub_int[idx])
        added_ki, max_exi = karp_mgr.separate_karp(w_int, cp_cap)
        if added_ki == 0 and max_exi <= 1e-5:
            return w_int
    return None


def run_sniper_step(
    step_name: str,
    seed_rules_path: Path,
    prev_C: int,
    target_active_ids: Set[int],
    added_fast_cfgs: Sequence[FastCfgPy],
    seed_degs: str,
    fast_screen_words: Set[Tuple[int, str]],
    global_hot_words: Set[Tuple[int, str]],
    max_iters: int = 24,
    is_finalist: bool = False,
    out_prefix: str = "verified",
) -> Tuple[bool, Optional[Path], Optional[Path], Set[int], dict]:
    t0 = time.time()
    scale_M = 420
    cp_cap = 252.0
    work_active = HERE / f"tmp_sn_{step_name}_active.txt"
    work_rules = HERE / f"tmp_sn_{step_name}_rules.txt"
    work_cuts = HERE / f"tmp_sn_{step_name}_cuts.jsonl"
    work_sum = HERE / f"tmp_sn_{step_name}_sum.json"
    work_hot = HERE / f"tmp_sn_{step_name}_hot.txt"

    def cleanup() -> None:
        for p in (work_active, work_rules, work_cuts, work_sum, work_hot):
            p.unlink(missing_ok=True)

    work_active.write_text("".join(f"{c}\n" for c in sorted(target_active_ids)))
    net_headroom = prev_C - len(target_active_ids)
    budget_boxes = 650 * max(1, net_headroom)

    screen_w = fast_screen_words | global_hot_words
    if screen_w:
        work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(screen_w)))
        st_fast = bch.run_sep_local(seed_rules_path, work_active, work_cuts, work_sum, words_file=work_hot, max_emit=120, no_ext=True)
        if st_fast.get("violated_boxes", 0) > budget_boxes:
            cleanup()
            return False, None, None, set(), {"fast_skip": st_fast.get("violated_boxes")}
    else:
        st_fast = {"violated_boxes": 0}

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
        nsgn = -1 if w_raw > 0 else 1
        sh._FORBIDDEN_NEG_BASE.add((nu, nv, nsgn, su, sv))
        sh._FORBIDDEN_NEG_BASE.add((nu, nv, nsgn, sh.mirror_subs_u(su), sh.mirror_subs_v(sv) if nv > 0 else ()))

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
    if screen_w and st_fast.get("violated_boxes", 0) > 0:
        st0 = st_fast
    else:
        st0 = bch.run_sep_local(work_rules, work_active, work_cuts, work_sum, degs=seed_degs, max_emit=120, no_ext=True)

    if work_cuts.exists():
        for ln in work_cuts.read_text().splitlines():
            if ln.strip():
                rec = json.loads(ln)
                hot_words.add((rec["d"], rec["link"]))

    print(
        f"\n=== [{step_name}] C_seed={len(target_active_ids)} (prev={prev_C}) | R0={len(orig_parts)} "
        f"| seed_viol={st0.get('violated_boxes')} ({st0.get('violated_words')}w) ===",
        flush=True,
    )
    if st0.get("violated_boxes", 0) > budget_boxes:
        cleanup()
        return False, None, None, set(), {"seed_too_large": st0.get("violated_boxes")}

    all_leaves: List[Tuple[int, str, Dict[int, int], int]] = []
    rhs_list: List[float] = []
    seen_pts: Set[Tuple[int, str, int, Tuple[Tuple[int, int], ...]]] = set()
    pmat = bch.MultiPointMatrix2B()
    added_reqs_cache: Dict[Tuple[int, str], List[Tuple[Tuple[int, int], ...]]] = {}
    need_d9_init = any(int(x) >= 9 for x in seed_degs.split(",") if x)

    for it in range(1, max_iters + 1):
        if hot_words:
            work_hot.write_text("".join(f"{wd} {wl}\n" for wd, wl in sorted(hot_words)))
            st = bch.run_sep_local(work_rules, work_active, work_cuts, work_sum, words_file=work_hot, max_emit=200, no_ext=True)
            stage = f"HOT({len(hot_words)}w)"
        else:
            st = {"rc": 0, "violated_boxes": 0}
            stage = "HOT(0w)"

        if st["rc"] == 0 and st["violated_boxes"] == 0:
            st = bch.run_sep_local(work_rules, work_active, work_cuts, work_sum, degs="5,6,7,8", max_emit=80, no_ext=True)
            stage = "D5-8"
            if st["rc"] == 0 and st["violated_boxes"] == 0:
                has_nv0 = any(
                    last_w_sol[pid] > 0.5 and any(pt_r[2] == 0 for pt_r in cand_cols[pid])
                    for pid in range(B_n, len(last_w_sol))
                )
                if need_d9_init or has_nv0:
                    st = bch.run_sep_local(work_rules, work_active, work_cuts, work_sum, degs="9,10,11,12,13,14", max_emit=80, no_ext=True)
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
                    st_red = bch.run_sep_local(out_rul, out_act, work_cuts, work_sum, max_emit=8, no_ext=True)
                    if st_red["rc"] == 0 and st_red["violated_boxes"] == 0 and st_red["tail_d0"] <= 15:
                        global_hot_words.update(hot_words)
                        cleanup()
                        print(
                            f"  *** [CERTIFIED C={len(target_active_ids)} (net {len(target_active_ids)-prev_C:+d})] "
                            f"R={st_red['parts']} SCALE={st_red['scale_M']} max_cp={st_red['max_cp']} tail_d0={st_red['tail_d0']} ({time.time()-t0:.2f}s) ***",
                            flush=True,
                        )
                        return True, out_act, out_rul, set(target_active_ids), st_red
                    out_act.unlink(missing_ok=True)
                    out_rul.unlink(missing_ok=True)
                    cleanup()
                    return False, None, None, set(), {"final_failed": True}
            elif not is_finalist and it >= 4 and st.get("violated_words", 0) > 25:
                break

        if not is_finalist:
            if it >= 7 and st.get("violated_words", 0) > 18:
                break
            if it >= 8 and st.get("violated_boxes", 0) > 2200:
                break
        if len(all_leaves) > 4500 or len(cand_cols) > 36000:
            break

        raw_all = [json.loads(ln) for ln in work_cuts.read_text().splitlines() if ln.strip()]
        by_wk: Dict[Tuple[int, str], List[dict]] = {}
        for rec in raw_all:
            wk = (rec["d"], rec["link"])
            hot_words.add(wk)
            by_wk.setdefault(wk, []).append(rec)
        for wl_k in by_wk.values():
            wl_k.sort(key=lambda r: -r.get("ub", 0))

        # Ingest up to 160 leaves per iteration so newly splashed words don't starve!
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
        inc_pt = len(raw_all) <= 120
        allow_3b = is_finalist and it >= 14 and st.get("violated_boxes", 999) <= 25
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

            sig = (wd, lstr, 9, tuple(sorted((vc, v) for vc, v in pt_hi.items() if v != 9)))
            if sig not in seen_pts:
                seen_pts.add(sig)
                li = len(all_leaves)
                all_leaves.append((wd, lstr, pt_hi, 9))
                rhs_list.append(float(scale_M * (6 - wd)))
                wentry[3].append(li)

            if added_fast_cfgs:
                if (wd, lstr) not in added_reqs_cache:
                    added_reqs_cache[(wd, lstr)] = sh.find_cfg_reqs_on_word(wentry[0], added_fast_cfgs)
                areqs = added_reqs_cache[(wd, lstr)]
            else:
                areqs = ()

            bch.add_candidates_laser(
                wentry[0], box, pt_hi, pt_lo, cand_cols, col_costs, col_idx, karp_mgr,
                include_pt=inc_pt, allow_3b=allow_3b, added_reqs=areqs,
            )

        pmat.sync(all_leaves, old_L, cand_cols)
        old_P = len(cand_cols)
        w_sol = solve_sniper_lp_and_round(
            len(all_leaves), len(cand_cols), pmat, np.array(rhs_list, dtype=float),
            col_costs, karp_mgr, cp_cap, scale_M, w0_anchor, last_w_sol,
        )
        if w_sol is None:
            print(f"  [S1 {it:02d}] LP/MILP stopped.", flush=True)
            break
        last_w_sol = w_sol
        new_parts = sh.materialize_parts(cand_cols, w_sol)
        sh.write_rules_3b(work_rules, scale_M, new_parts)
        print(
            f"  [S1 {it:02d} {stage:10s}] viol={st['violated_boxes']:5d} ({st['violated_words']}w) | "
            f"leaves={len(all_leaves):4d} cols={len(cand_cols):5d} (+{len(cand_cols)-old_P}) | R={len(new_parts)}",
            flush=True,
        )

    cleanup()
    return False, None, None, set(), {"not_closed": True}


def main() -> None:
    t_start = time.time()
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

    # 1. Quick 20s Bonus Check: Pure-RSST `N = 584` (`585 \ {315}`, `584 ⊂ 633`, 0 custom configs!)
    rsst585 = {int(x) for x in (PARENT / "active_585_rsst_only.txt").read_text().split()}
    if 315 in rsst585 and not (HERE / "bonus_pureRSST_active_C584_pureRSST_drop315.txt").exists():
        gh_585 = set(cfg_thin_words.get(299, set())) | set(cfg_thin_words.get(315, set()))
        ok_p584, p_act, p_rul, _, st_p584 = run_sniper_step(
            "pureRSST_drop315",
            PARENT / "rules281_s20.txt",
            585,
            rsst585 - {315},
            added_fast_cfgs=(),
            seed_degs="7,8",
            fast_screen_words=set(cfg_thin_words.get(315, set())),
            global_hot_words=gh_585,
            max_iters=10,
            is_finalist=True,
            out_prefix="bonus_pureRSST",
        )
        if ok_p584:
            print(f"[BONUS WIN] Certified 100% Pure-RSST N=584 (584 ⊂ 633, 0 non-RSST configs): {p_act.name}, {p_rul.name}!", flush=True)

    # 2. Resume Bundled Cascade from `cascade_records.json` (`C = 583`)
    rec_file = HERE / "cascade_records.json"
    records = json.loads(rec_file.read_text())
    last_rec = records[-1]
    lp_act = Path(last_rec["active_path"]) if Path(last_rec["active_path"]).is_absolute() else (HERE / last_rec["active_path"])
    lp_rul = Path(last_rec["rules_path"]) if Path(last_rec["rules_path"]).is_absolute() else (HERE / last_rec["rules_path"])
    cur_active = {int(x) for x in lp_act.read_text().split()}
    cur_rules = lp_rul
    global_hot_words: Set[Tuple[int, str]] = set(cfg_thin_words.get(299, set()))
    for r_prev in records:
        for c_dr in r_prev["dropped"]:
            global_hot_words.update(cfg_thin_words.get(int(c_dr), set()))

    # Finalists first (uncapped 26 Stage-1 iterations!), followed by untested #10..#120 candidates!
    finalists = [
        ("dc267_true", [5697], [126, 297], False),
        ("dc2_true",   [5432], [272, 274], False),
        ("dc38_true",  [5468], [205, 322], False),
    ]

    tr_swaps = json.loads((HERE / "true_ranked_swaps.json").read_text())
    sc_swaps = json.loads((HERE / "scouted_swaps.json").read_text())
    prof_sum = json.loads((PARENT / "profile_586_summary.json").read_text())
    f1_boxes = {int(k): int(v) for k, v in prof_sum["forced1_boxes"].items()}
    f1_words = {int(k): int(v) for k, v in prof_sum["forced1_words"].items()}

    ess_set = set()
    sp44_p = PARENT / "i6c_sphere_bank_44.json"
    if sp44_p.exists():
        for sp in json.loads(sp44_p.read_text()):
            hs = [int(c) for c in sp["rsst633_hits"] if int(c) in cur_active]
            if len(hs) == 1:
                ess_set.add(hs[0])

    already_tried_skip = {
        ((5590,), (363, 388)),
        ((5543,), (398, 489)),
        ((5561,), (397, 400)),
        ((5543,), (489, 500)),
        ((5609,), (607, 609)),
        ((5619,), (607, 609)),
        ((5439,), (579, 584)),
        ((5566,), (381, 400)),
        ((5543,), (368, 489, 500)),
        ((1913,), (368, 489, 500)),
        ((), (64,)),
        ((), (627,)),
    }

    sweep: List[Tuple[str, List[int], List[int], bool]] = list(finalists)
    # Add low-box 1-for-0 drops on d <= 8 (`500, 388, 502, 311, 239, 237, 512, 61, 63, 526, 22, 397, 399, 532`)
    for cid, nb in sorted(f1_boxes.items(), key=lambda kv: (kv[1], f1_words.get(kv[0], 99))):
        if nb <= 110 and cid in cur_active and cid not in ess_set and cid not in (64, 627, 315):
            mx_d = max(len(r) for r in confs[cid][0]["rot"])
            if mx_d <= 8:
                sweep.append((f"drop1_{cid}", [], [cid], False))

    for sw in tr_swaps:
        sweep.append((f"u{sw['uid']}", [int(sw["uid"])], [int(x) for x in sw["drops"]], False))
    for sw in sc_swaps[:120]:
        sweep.append((f"u{sw['uid']}", [int(sw["uid"])], [int(x) for x in sw["drops"]], False))

    succeeded = len(records) - 1
    seen_keys = set(already_tried_skip)

    for tag, raw_adds, raw_drops, is_fin in sweep:
        if time.time() - t_start > 270:
            print("[TimeCap] Reached 4.5m rapid-sweep budget; stopping cleanly!", flush=True)
            break
        adds = [u for u in raw_adds if u not in cur_active]
        drops = [c for c in raw_drops if c in cur_active]
        if len(drops) <= len(adds):
            continue
        mkey = (tuple(sorted(adds)), tuple(sorted(drops)))
        if mkey in seen_keys:
            continue
        seen_keys.add(mkey)

        if any(not (verified_2c.setdefault(u, bool(check_pure_d_cert(confs[u][1])))) for u in adds):
            continue

        step_tag = f"s{succeeded+1:02d}_{tag}"
        s_degs = sh.seed_degs_for_drops(confs, drops)
        cand_active = (cur_active - set(drops)) | set(adds)
        fwords: Set[Tuple[int, str]] = set()
        for c in drops:
            fwords.update(cfg_thin_words.get(c, set()))

        ok, new_act_p, new_rul_p, new_set, st_info = run_sniper_step(
            step_tag,
            cur_rules,
            len(cur_active),
            cand_active,
            added_fast_cfgs=[get_fast_cfg(u) for u in adds],
            seed_degs=s_degs,
            fast_screen_words=fwords,
            global_hot_words=global_hot_words,
            max_iters=26 if is_fin else 11,
            is_finalist=is_fin,
        )
        if ok and new_act_p is not None and new_rul_p is not None:
            succeeded += 1
            act_dropped = sorted(cur_active - new_set)
            act_added = sorted(new_set - cur_active)
            for c in act_dropped:
                global_hot_words.update(cfg_thin_words.get(c, set()))
            cur_active = new_set
            cur_rules = new_rul_p
            records.append({
                "step_idx": succeeded,
                "step": step_tag,
                "C": len(cur_active),
                "dropped": act_dropped,
                "added_uids": act_added,
                "added_names": [confs[u][0]["name"] for u in act_added],
                "active_path": new_act_p.name,
                "rules_path": new_rul_p.name,
                "R": st_info["parts"],
                "scale_M": st_info["scale_M"],
                "max_cp": st_info["max_cp"],
                "tail_d0": st_info["tail_d0"],
            })
            rec_file.write_text(json.dumps(records, indent=2))
            (HERE / "champion_active.txt").write_text(new_act_p.read_text())
            (HERE / "champion_rules.txt").write_text(new_rul_p.read_text())

    print(f"\n=== SNIPER PASS COMPLETE: final C={len(cur_active)} ({time.time()-t_start:.1f}s) ===", flush=True)
    for r in records:
        print(f"  [{r['step_idx']:2d}] C={r['C']:3d} | R={r['R']:4d} | SCALE={r['scale_M']:3d} | tail_d0={r['tail_d0']:2d} | -{r['dropped']} +{r['added_names']}")


if __name__ == "__main__":
    main()
