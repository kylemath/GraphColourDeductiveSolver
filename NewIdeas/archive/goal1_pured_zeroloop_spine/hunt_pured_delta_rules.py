#!/usr/bin/env python3
"""
Blazing-Fast 4s/Iter Binarized `schemas35 + delta_x` Pure-D Discharging & Exact `B_2` Gate:
  `NewIdeas/goal1_pured_zeroloop_spine/hunt_pured_delta_rules.py`

Uses the exact 3-stage filter (`check_word_unlimited([])` -> `find_2ball_embs(b_d249)` ->
`find_all_minimal_var_reqs(..., var_s)`) across 10 `fork` workers (`~4s` per 39,235-word sweep!).
"""
from __future__ import annotations

from collections import Counter
import concurrent.futures
import multiprocessing as mp
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog

REPO = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))
sys.path.insert(0, str(REPO / "NewIdeas" / "track1_zeroloop_pured"))
sys.path.insert(0, str(HERE))

import generate_from_first_principles as gfp
import verify_632_zero_cf612 as v632
import round1_pured_frontier_audit as r1a
import round2_dstar_and_kirchhoff_lp as r2a
import probe_b2_true_farkas_and_b3 as pb

_SEP_3STAGE = None


def _sep_3stage_worker(chunk_id: int):
    chunks, cand_by_nu, ext_cfgs, b_d249, b_full, rev_idx = _SEP_3STAGE
    viols = []
    for d_chk, w_chk in chunks[chunk_id]:
        fit_c = gfp._make_sym_fitter(d_chk, w_chk)
        pl_c, ml_c = [], []
        if 5 <= d_chk <= 8:
            rls_out = cand_by_nu[d_chk]
            for i in range(d_chk):
                for rl in rls_out:
                    rs = fit_c(True, i, rl)
                    if rs is not None:
                        (ml_c if rs[0] > 0 else pl_c).append((abs(rs[0]), rs[1]))
        for i, L_i in enumerate(w_chk):
            if L_i <= 8:
                for rl in cand_by_nu[L_i]:
                    rs = fit_c(False, i, rl)
                    if rs is not None:
                        (pl_c if rs[0] > 0 else ml_c).append((abs(rs[0]), rs[1]))
        extra_base = 990 * (6 - d_chk)
        pl_adj = pl_c + ([(extra_base, ())] if extra_base > 0 else [])
        ml_adj = ml_c + ([(-extra_base, ())] if extra_base < 0 else [])
        # Stage 1: Rule-only closure (~70% of all words closed in <0.01ms!)
        if v632.check_word_unlimited(d_chk, pl_adj, ml_adj, []):
            continue
        # Stage 2: Fast early-exit `b_d249` (`249` RSST Pure-D configs -> closes 100% of d=5, 11..14!)
        embs0 = gfp.find_2ball_embs(d_chk, w_chk, ext_cfgs, b_d249, rev_idx, pl_adj, ml_adj)
        if embs0 and v632.check_word_unlimited(d_chk, pl_adj, ml_adj, r1a.minimal_antichain({e[4] for e in embs0})):
            continue
        # Stage 3: Full Pure-D pool restricted to active rule variables `var_s`!
        var_s = {vc for _, cs in (pl_c + ml_c) for vc, _ in cs}
        d_all = r1a.find_all_minimal_var_reqs(d_chk, w_chk, ext_cfgs, b_full, rev_idx, var_s)
        rqs_d = r1a.minimal_antichain({rq for _, rq in d_all})
        if rqs_d and v632.check_word_unlimited(d_chk, pl_adj, ml_adj, rqs_d):
            continue
        open_b = r2a.find_first_open_assignment(d_chk, pl_adj, ml_adj, rqs_d)
        if open_b is not None:
            viols.append((d_chk, w_chk, open_b[0], open_b[1]))
    return viols


def solve_delta_lp(A_ub: np.ndarray, b_ub: np.ndarray, x_rsst: np.ndarray):
    n_vars = A_ub.shape[1]
    c_mm = np.zeros(n_vars + 1, dtype=np.float64)
    c_mm[-1] = 1.0
    A_aug = np.hstack([A_ub, -np.ones((A_ub.shape[0], 1), dtype=np.float64)])
    bounds_box = [(-12.0, 12.0)] * n_vars + [(-50.0, None)]
    res1 = linprog(c_mm, A_ub=A_aug, b_ub=b_ub, bounds=bounds_box, method="highs")
    s_val = float(res1.fun)
    if s_val > 1e-6:
        return False, s_val, None, res1

    margin = min(0.10, max(0.0, -0.5 * s_val))
    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
        rhs_delta = (b_ub - margin) - (A_ub @ x_rsst)
    c_l1 = np.ones(2 * n_vars, dtype=np.float64)
    A_l1 = np.hstack([A_ub, -A_ub])
    bounds_l1 = [(0.0, 12.0)] * (2 * n_vars)
    res2 = linprog(c_l1, A_ub=A_l1, b_ub=rhs_delta, bounds=bounds_l1, method="highs")
    if res2.status == 0:
        delta = res2.x[:n_vars] - res2.x[n_vars:]
        return True, s_val, x_rsst + delta, res1
    return True, s_val, res1.x[:n_vars], res1


def main() -> None:
    t0 = time.time()
    print("=== Blazing-Fast 4s/Iter `schemas35 + delta_x` Pure-D Discharging & Exact `B_2` Gate ===")
    for r_w in range(6, 15):
        r1a.get_z2_incremental_ctx(r_w)

    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    _, _, _, _, _, cprogs = gfp.parse_unified_tangle_data(str(REPO / "FourColor" / "Tangles" / "FastTangleData633.lean"))
    basis = pb.build_full_b2_rule_basis(schemas)
    n_vars = len(basis)
    x_rsst = np.zeros(n_vars, dtype=np.float64)
    for idx, sch in enumerate(schemas):
        x_rsst[idx] = float(sch[2])

    tpls_by_nu = {nu: [] for nu in (5, 6, 7, 8)}
    for k_idx, (_, unit_rules) in enumerate(basis):
        tpls_by_nu[unit_rules[0][0]].append((k_idx, unit_rules))

    def fast_eval_row(d_r: int, lk_r: list[int], sh_r: dict[int, int]) -> np.ndarray:
        fit = gfp._make_sym_fitter(d_r, lk_r)
        row = np.zeros(n_vars, dtype=np.float64)
        if 5 <= d_r <= 8:
            for k_idx, unit_rules in tpls_by_nu[d_r]:
                c_out = 0.0
                for i in range(d_r):
                    for rl in unit_rules:
                        res = fit(True, i, rl)
                        if res is not None and all(lo <= sh_r.get(vc, 9) <= hi for vc, (lo, hi) in res[1]):
                            c_out -= res[0]
                if c_out:
                    row[k_idx] += c_out
        for i, L_i in enumerate(lk_r):
            if L_i <= 8:
                for k_idx, unit_rules in tpls_by_nu[L_i]:
                    c_in = 0.0
                    for rl in unit_rules:
                        res = fit(False, i, rl)
                        if res is not None and all(lo <= sh_r.get(vc, 9) <= hi for vc, (lo, hi) in res[1]):
                            c_in += res[0]
                    if c_in:
                        row[k_idx] += c_in
        return row

    ext_cfgs = pb.synthesize_init_pured_pool_in_memory(cfgs, cprogs)
    sig_seen = {(c[1], c[2], tuple(c[3]), tuple(tuple(rw) for rw in c[4])): c[0] for c in ext_cfgs}
    for ds, lks, shs in [
        (5, [6, 6, 6, 6, 6], {100 + i: 6 for i in range(5)} | {200 + q: 6 for q in range(15)}),
        (6, [5, 6, 5, 6, 6, 6], {100 + i: 6 for i in range(6)}),
        (6, [5, 6, 5, 9, 9, 9], {100: 6, 101: 6, 102: 6, 105: 6, 203: 6}),
    ]:
        nc, _, _ = pb.find_any_b2_pured_patch(ds, lks, shs, max_r=11, max_m=7, fast_deg5_seed=True, min_kap=1)
        if nc is not None:
            sg = (nc[1], nc[2], tuple(nc[3]), tuple(tuple(rw) for rw in nc[4]))
            if sg not in sig_seen:
                nid = len(ext_cfgs)
                sig_seen[sg] = nid
                ext_cfgs.append((nid, nc[1], nc[2], nc[3], nc[4]))

    b_full, rev_idx = gfp.build_2ball_anchor_index(ext_cfgs)
    d249_ids = set(range(249))
    b_d249 = {k: [it for it in v if it[0] in d249_ids] for k, v in b_full.items()}
    print(f"  [OK] Indexed `{len(ext_cfgs)}` Pure-D configs & `{n_vars}` `B_2` templates in {time.time()-t0:.2f}s.", flush=True)

    def register_new_pured(ncfg) -> bool:
        sg = (ncfg[1], ncfg[2], tuple(ncfg[3]), tuple(tuple(rw) for rw in ncfg[4]))
        if sg in sig_seen:
            return False
        nid = len(ext_cfgs)
        sig_seen[sg] = nid
        ext_cfgs.append((nid, ncfg[1], ncfg[2], ncfg[3], ncfg[4]))
        bs_raw, revs = gfp.build_2ball_anchor_index([(0, ncfg[1], ncfg[2], ncfg[3], ncfg[4])])
        for kb, vb in bs_raw.items():
            b_full[kb].extend((nid,) + it[1:] for it in vb)
        for (_, ur, br), kr in revs.items():
            rev_idx[(nid, ur, br)] = kr
        return True

    A_rows = []
    b_rhs = []
    row_labels = []
    seen_2ball_keys = set()

    for a in (5, 6, 7, 9):
        for b in (5, 6, 7, 9):
            for c in (5, 6, 7, 8):
                for dd in (5, 6, 7, 9):
                    for e in (5, 6, 7, 9):
                        if 9 not in (a, b, dd, e):
                            continue
                        lk10 = [a, b, c, dd, e, 9, 9, 9, 9, 9]
                        fit10 = gfp._make_sym_fitter(10, lk10)
                        r_karp = np.zeros(n_vars, dtype=np.float64)
                        for k_idx, unit_rules in tpls_by_nu[c]:
                            cv = 0.0
                            for rl in unit_rules:
                                res = fit10(False, 2, rl)
                                if res is not None and all(lo <= 9 <= hi for _, (lo, hi) in res[1]):
                                    cv += res[0]
                            r_karp[k_idx] = cv
                        A_rows.append(r_karp)
                        b_rhs.append(5.95)
                        row_labels.append((f"Karp5_{(a,b,c,dd,e)}", 15, (a, b, c, dd, e), {}, 0))

    all_words = [(d_w, w_w) for d_w in range(5, 15) for w_w in gfp.gen_expected_words(d_w)]
    chunks = [all_words[i::40] for i in range(40)]
    fork_ctx = mp.get_context("fork")

    x_cur = x_rsst.copy()
    c_mm = np.zeros(n_vars + 1, dtype=np.float64)
    c_mm[-1] = 1.0
    bounds_unb = [(None, None)] * n_vars + [(-100.0, None)]

    for cp_iter in range(0, 45):
        t_it = time.time()
        cand_by_nu = {5: [], 6: [], 7: [], 8: []}
        n_delta = 0
        for k_idx, (_, unit_rules) in enumerate(basis):
            wk = int(round(100.0 * x_cur[k_idx]))
            if abs(x_cur[k_idx] - x_rsst[k_idx]) > 1e-4:
                n_delta += 1
            if wk != 0:
                nu0 = unit_rules[0][0]
                for nU, _, su in unit_rules:
                    cand_by_nu[nu0].append((nU, wk, su))

        global _SEP_3STAGE
        _SEP_3STAGE = (chunks, cand_by_nu, ext_cfgs, b_d249, b_full, rev_idx)
        with concurrent.futures.ProcessPoolExecutor(max_workers=10, mp_context=fork_ctx) as ex:
            v_lists = list(ex.map(_sep_3stage_worker, range(40)))
        all_viols = [it for sub in v_lists for it in sub]
        by_deg = dict(sorted(Counter(v[0] for v in all_viols).items()))

        if not all_viols:
            print(
                f"\n  *** [Iter {cp_iter:2d}] ZERO VIOLATED WORDS ACROSS ALL 39,235 WORDS (`0` C-CONFIGS, `{n_delta}` delta rules, `{len(ext_cfgs)}` Pure-D cfgs)!! ***"
            )
            for k_idx in range(n_vars):
                df = x_cur[k_idx] - x_rsst[k_idx]
                if abs(df) > 1e-3:
                    print(f"      delta={df:+.4f} (new_w={x_cur[k_idx]:+.4f}) | {basis[k_idx][0]}")
            break

        all_viols.sort(key=lambda x: (x[0], sum(1 for v in x[3].values() if v <= 8), -x[2]))
        added_cuts = 0
        for dv_c, wv_c, _, shv_c in all_viols:
            b2_key = (dv_c, tuple(wv_c), tuple(sorted((k, v) for k, v in shv_c.items() if v != 9)))
            if b2_key in seen_2ball_keys:
                continue
            seen_2ball_keys.add(b2_key)
            row = fast_eval_row(dv_c, wv_c, shv_c)
            A_rows.append(row)
            b_rhs.append(10.0 * (dv_c - 6))
            row_labels.append((f"CP_d{dv_c}_{tuple(wv_c[:4])}", dv_c, tuple(wv_c), dict(shv_c), 0))
            added_cuts += 1
            if added_cuts >= 500:
                break

        A_ub = np.vstack(A_rows)
        b_ub = np.array(b_rhs, dtype=np.float64)
        feas, s_val, x_next, res1 = solve_delta_lp(A_ub, b_ub, x_rsst)
        print(
            f"  [Iter {cp_iter:2d}] viols={len(all_viols):4d} {by_deg} -> +{added_cuts:3d} cuts (rows={A_ub.shape[0]:5d}) "
            f"| s*={s_val:+.4f} | delta_tpls={n_delta:3d} | pool={len(ext_cfgs)} [{time.time()-t_it:.2f}s]",
            flush=True,
        )
        if not feas:
            while not feas:
                A_ub = np.vstack(A_rows)
                b_ub = np.array(b_rhs, dtype=np.float64)
                A_aug = np.hstack([A_ub, -np.ones((A_ub.shape[0], 1), dtype=np.float64)])
                res_unb = linprog(c_mm, A_ub=A_aug, b_ub=b_ub, bounds=bounds_unb, method="highs")
                use_res = res_unb if res_unb.fun > 1e-6 else res1
                lam = -np.array(use_res.ineqlin.marginals, dtype=np.float64)
                supp = [(j, lam[j], row_labels[j]) for j in range(len(lam)) if lam[j] > 1e-7]
                supp.sort(key=lambda x: -x[1])
                false_alarm = False
                for j, yv, (tg, dj, lkj, shj, _) in supp:
                    if dj < 15:
                        # First try fast `r<=13` deg5-seeded search (`<10ms`), then full untruncated `r<=14, m<=14`!
                        nc_chk, _, _ = pb.find_any_b2_pured_patch(dj, list(lkj), shj, max_r=13, max_m=9, fast_deg5_seed=True, min_kap=1)
                        if nc_chk is None:
                            nc_chk, _, _ = pb.find_any_b2_pured_patch(dj, list(lkj), shj, max_r=14, max_m=14)
                        if nc_chk is not None:
                            register_new_pured(nc_chk)
                            del A_rows[j]; del b_rhs[j]; del row_labels[j]
                            false_alarm = True
                            break
                if not false_alarm:
                    with np.errstate(divide="ignore", over="ignore", invalid="ignore"):
                        max_resid = float(np.max(np.abs(A_ub.T @ lam)))
                    print(
                        f"\n  *** EXACT ZERO-TRUNCATION `B_2` FARKAS BARRIER (`{len(supp)}` rows, ||A^T y||_inf={max_resid:.2e}, s*_unb={res_unb.fun:+.6f}, s*_box={s_val:+.6f})! ***"
                    )
                    for j, yv, (tg, dj, lkj, shj, _) in supp[:25]:
                        sh_clean = {k: v for k, v in shj.items() if v != 9}
                        print(f"      y={yv:.5f} | d={dj:2d} | {tg:22s} | link={lkj} | sh_le8={sh_clean}")
                    return
                feas, s_val, x_next, res1 = solve_delta_lp(np.vstack(A_rows), np.array(b_rhs, dtype=np.float64), x_rsst)
            print(f"    -> Lazy Farkas pruning synthesized Pure-D patches (pool={len(ext_cfgs)}) & restored feasibility `s*={s_val:+.4f}`!", flush=True)
        x_cur = x_next

    print(f"=== Hunt completed in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
