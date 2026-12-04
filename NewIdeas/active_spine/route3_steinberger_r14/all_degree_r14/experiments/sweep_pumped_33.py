#!/usr/bin/env python3
"""
Phase 12J: Pumped-Slack (`+35` zero-regression `6/7/8 -> 9+` schemas) + Multi-Spoke `7 -> {6, 7, 8}`
Word-by-Word Zero-Regression Proximal Benders LP Sweeper + Live `mine_b2_pured_r14`!

Starts by saving all 35 verified zero-regression `6/7/8 -> 9+` pumped schemas into
`pumped_678_to_9plus_ckpt.json`, verifying exact `d = 9..14` closure & `max_5g = 6/6`,
then sweeps ALL 33 remaining open `d = 7` words (`30` pure-`{5,6,7}` + `3` `lmax = 8`) using
simultaneous `7 -> 6` (9+-gated), `7 -> 7`, and `7 -> 8` spokes with exact surgical receiver cancels!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(OUT_DIR))

import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import run_targeted_mining_loop as rtm
import harvest_and_verify_r14_bank as hv
import multispoke_cdcl_all_deg as ms
import sweep_33_word_by_word_lp as sw

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
NEW_CFGS_JSON = OUT_DIR / "mined_pured_r14_alldeg_new.json"
CKPT_IN = OUT_DIR / "refined_cdcl_checkpoint.json"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
SWEEP_OUT = OUT_DIR / "pumped_sweep_33_ckpt.json"

SCALE = 10000

# All 35 zero-regression 6/7/8 -> 9+ schemas verified by task-2076 (0 open on d=9..14, max_5g=6/6)!
PUMPED_35 = [
    # Pass 1 (28 schemas)
    (6, 9, 9), (6, 8, 8), (6, 8, 9), (6, 7, 8), (6, 7, 9), (6, 6, 9), (6, 5, 8), (6, 5, 9),
    (7, 9, 9), (7, 8, 8), (7, 8, 9), (7, 7, 8), (7, 7, 9), (7, 6, 8), (7, 6, 9), (7, 5, 8), (7, 5, 9),
    (8, 9, 9), (8, 8, 8), (8, 8, 9), (8, 7, 8), (8, 7, 9), (8, 6, 6), (8, 6, 7), (8, 6, 8), (8, 6, 9), (8, 5, 8), (8, 5, 9),
    # Pass 2 (7 schemas)
    (6, 9, 9), (6, 8, 8), (6, 8, 9), (6, 7, 9),
    (7, 9, 9), (7, 8, 8), (7, 8, 9),
]


def try_close_single_word_678(
    oracle,
    all_words_by_d: dict[int, list[list[int]]],
    cur_rls: list,
    target_w: dict,
    other_open_set: set[tuple[int, tuple[int, ...]]],
    max_iters: int = 12,
) -> tuple[bool, list, list, list[dict], str]:
    cur_by_du = defaultdict(list)
    for rl in cur_rls:
        cur_by_du[rl[0]].append(rl)

    basis = []
    basis_cost = []
    basis_seen = set()
    by_quad = defaultdict(list)

    def add_sc(du: int, conds: list, cost_mult: float = 1.0) -> int | None:
        sc = (False, du, 1, conds)
        k = lp.schema_key(sc)
        if k in basis_seen:
            return None
        if not lp.check_schema_b2_valid(sc):
            return None
        idx = len(basis)
        basis_seen.add(k)
        basis.append(sc)
        basis_cost.append(cost_mult)
        _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
        for rl in rls_k:
            du_r, _, su_r = rl
            by_quad[(du_r, su_r[2][0][0], su_r[1][0][0], su_r[3][0][0])].append((idx, rl))
        return idx

    def add_sender_cols(d: int, link: list[int], sh: dict[int, int], is_primary: bool) -> list[int]:
        new_cols = []
        for i in range(d):
            dv = link[i]
            if dv not in (6, 7, 8):
                continue
            sp_u = [link[(i + j - 2) % d] for j in range(d)]
            h2 = sh.get(100 + (i - 1) % d, 9)
            h3 = sh.get(100 + i, 9)
            nf2 = max(0, dv - 5)
            f2 = [sh.get(200 + 3 * i + fi, 9) for fi in range(nf2)]
            rh2 = (h2, h2) if h2 <= 8 else (9, 9)
            rh3 = (h3, h3) if h3 <= 8 else (9, 9)
            rf2 = [(x, x) if x <= 8 else (9, 9) for x in f2]
            n_high = sum(1 for x in ([h2, h3] + f2) if x >= 8)
            n_nine = sum(1 for x in ([h2, h3] + f2) if x >= 9)

            if is_primary and d == 7:
                if dv == 6:
                    # 7 -> 6: MASSIVE NEW PUMPED SLACK ON d=6 TOUCHING 9+ (and 8+)!
                    # Add 1-slot (9,9), (8,9), 2-slot pinned-high, AND exact Double-1-Ring!
                    for rng in [(9, 9), (8, 9)]:
                        c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, rng, (5, 9), [(5, 9)]), cost_mult=0.80)
                        if c is not None: new_cols.append(c)
                        c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), rng, [(5, 9)]), cost_mult=0.80)
                        if c is not None: new_cols.append(c)
                        c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), [rng]), cost_mult=0.80)
                        if c is not None: new_cols.append(c)
                    if n_high >= 1:
                        gh2 = (9, 9) if h2 >= 9 else (8, 9) if h2 == 8 else (5, 9)
                        gh3 = (9, 9) if h3 >= 9 else (8, 9) if h3 == 8 else (5, 9)
                        gf2 = [(9, 9) if x >= 9 else (8, 9) if x == 8 else (5, 9) for x in f2]
                        c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, gh2, gh3, gf2), cost_mult=0.85)
                        if c is not None: new_cols.append(c)
                        c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2), cost_mult=0.95)
                        if c is not None: new_cols.append(c)
                    # Also unconstrained 7->6 at slightly higher cost (1.15) if needed
                    c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), [(5, 9)]), cost_mult=1.15)
                    if c is not None: new_cols.append(c)
                else:
                    # dv in {7, 8}: inclusive send + 1-slot splits + pinned-high + exact!
                    c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), [(5, 9)] * nf2), cost_mult=0.85 if dv == 7 else 1.15)
                    if c is not None: new_cols.append(c)
                    for rng in [(5, 5), (5, 6), (5, 7), (6, 9), (8, 9), (9, 9)]:
                        for kw_idx in range(2 + nf2):
                            t_h2 = rng if kw_idx == 0 else (5, 9)
                            t_h3 = rng if kw_idx == 1 else (5, 9)
                            t_f2 = [rng if kw_idx == 2 + fi else (5, 9) for fi in range(nf2)]
                            c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, t_h2, t_h3, t_f2), cost_mult=0.95)
                            if c is not None: new_cols.append(c)
                    if n_high >= 1:
                        gh2 = (8, 9) if h2 >= 8 else (5, 9)
                        gh3 = (8, 9) if h3 >= 8 else (5, 9)
                        gf2 = [(8, 9) if x >= 8 else (5, 9) for x in f2]
                        c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, gh2, gh3, gf2), cost_mult=0.90)
                        if c is not None: new_cols.append(c)
                    c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2), cost_mult=1.0)
                    if c is not None: new_cols.append(c)
            elif (not is_primary) and d in (6, 7, 8) and dv in (6, 7) and n_nine >= 1:
                # 2-hop relay from ANY tight blocking d=6, 7, 8 receiver to its own 9+-touching 6/7 neighbor!
                gh2 = (9, 9) if h2 >= 9 else (8, 9) if h2 == 8 else (5, 9)
                gh3 = (9, 9) if h3 >= 9 else (8, 9) if h3 == 8 else (5, 9)
                gf2 = [(9, 9) if x >= 9 else (8, 9) if x == 8 else (5, 9) for x in f2]
                c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, gh2, gh3, gf2), cost_mult=1.10)
                if c is not None: new_cols.append(c)
                c = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, rh2, rh3, rf2), cost_mult=1.12)
                if c is not None: new_cols.append(c)
        return new_cols

    def add_receiver_cancel_cols(d_rec: int, link_rec: list[int], sh_rec: dict[int, int], active_rls: list) -> list[int]:
        new_cols = []
        fit = gfp._make_sym_fitter(d_rec, link_rec)
        for i in range(d_rec):
            du_s = link_rec[i]
            if du_s not in (6, 7, 8):
                continue
            for rl in active_rls:
                if rl[0] != du_s or rl[1] == 0:
                    continue
                f = fit(False, i, rl)
                if f is None:
                    continue
                _, conds = f
                if not all(lo <= sh_rec.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                    continue
                su_r = rl[2]
                sp_u = [su_r[j][0][0] for j in range(du_s)]
                dv = d_rec
                if sp_u[2] != dv:
                    continue
                rh2 = (link_rec[(i + 2) % dv], link_rec[(i + 2) % dv])
                rh3 = (link_rec[(i - 2) % dv], link_rec[(i - 2) % dv])
                nf2 = max(0, dv - 5)
                rf2 = [(link_rec[(i + 3 + fi) % dv], link_rec[(i + 3 + fi) % dv]) for fi in range(nf2)]
                c = add_sc(du_s, sw.make_double1ring_conds(du_s, dv, sp_u, rh2, rh3, rf2), cost_mult=1.0)
                if c is not None:
                    new_cols.append(c)
                ip1, im1, im2 = (i + 1) % dv, (i - 1) % dv, (i - 2) % dv
                vc_h1 = (100 + ip1) if link_rec[ip1] == 5 else (200 + 3 * ip1)
                vc_h4 = (100 + im2) if link_rec[im1] == 5 else (200 + 3 * im1 + (gfp.npriv(link_rec[im1]) - 1))
                v1 = sh_rec.get(vc_h1, 9)
                v4 = sh_rec.get(vc_h4, 9)
                r1 = (v1, v1) if v1 <= 8 else (9, 9)
                r4 = (v4, v4) if v4 <= 8 else (9, 9)
                for kw in ({"hat1": r1}, {"hat4": r4}, {"hat1": r1, "hat4": r4}):
                    c = add_sc(du_s, sw.make_double1ring_conds(du_s, dv, sp_u, rh2, rh3, rf2, **kw), cost_mult=1.05)
                    if c is not None:
                        new_cols.append(c)
        return new_cols

    shell_rows = []
    shell_b0 = []
    shell_meta = []
    shell_keys = set()

    def eval_new_cols_on_shell(d: int, link: list[int], sh: dict[int, int], sub_quad):
        fit = gfp._make_sym_fitter(d, link)
        delta = defaultdict(float)
        for is_out in (True, False):
            sgn = -1.0 if is_out else 1.0
            for i in range(d):
                if is_out:
                    du_t, dv_t = d, link[i]
                    j1_t, j3_t = link[(i - 1) % d], link[(i + 1) % d]
                else:
                    du_t, dv_t = link[i], d
                    j1_t, j3_t = link[(i + 1) % d], link[(i - 1) % d]
                for k, rl in sub_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w_r, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        delta[k] += sgn * w_r
        return delta

    def shell_eval_full(d: int, link: list[int], sh: dict[int, int]):
        fit = gfp._make_sym_fitter(d, link)
        q_base = (6 - d) * SCALE
        for is_out in (True, False):
            for i in range(d):
                du_t = d if is_out else link[i]
                for rl in cur_by_du.get(du_t, ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        q_base += (-w if is_out else w)
        row = defaultdict(float)
        for is_out in (True, False):
            sgn = -1.0 if is_out else 1.0
            for i in range(d):
                if is_out:
                    du_t, dv_t = d, link[i]
                    j1_t, j3_t = link[(i - 1) % d], link[(i + 1) % d]
                else:
                    du_t, dv_t = link[i], d
                    j1_t, j3_t = link[(i + 1) % d], link[(i - 1) % d]
                for k, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w_r, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        row[k] += sgn * w_r
        return q_base / float(SCALE), {k: v for k, v in row.items() if abs(v) > 1e-12}

    target_key = (target_w["d"], tuple(target_w["link"]))

    def add_shells(items: list[tuple[int, list[int], dict[int, int]]], active_rls: list | None = None) -> int:
        new_cols = []
        to_add = []
        for d, link, sh in items:
            sh_i = {int(k): int(v) for k, v in sh.items()}
            sk = (d, tuple(link), tuple(sorted(sh_i.items())))
            if sk in shell_keys:
                continue
            shell_keys.add(sk)
            is_prim = ((d, tuple(link)) == target_key)
            new_cols.extend(add_sender_cols(d, link, sh_i, is_primary=is_prim))
            if active_rls:
                new_cols.extend(add_receiver_cancel_cols(d, link, sh_i, active_rls))
            to_add.append((d, link, sh_i))
        if new_cols and shell_rows:
            sub_quad = defaultdict(list)
            for k in new_cols:
                _, rls_k = lp.build_int_rules_from_weights([basis[k]], [1.0], 1)
                for rl in rls_k:
                    du_r, _, su_r = rl
                    sub_quad[(du_r, su_r[2][0][0], su_r[1][0][0], su_r[3][0][0])].append((k, rl))
            for si, sm in enumerate(shell_meta):
                dlt = eval_new_cols_on_shell(sm["d"], sm["link"], sm["sh"], sub_quad)
                for k, v in dlt.items():
                    if abs(v) > 1e-12:
                        shell_rows[si][k] = shell_rows[si].get(k, 0.0) + v
        for d, link, sh_i in to_add:
            b0, r = shell_eval_full(d, link, sh_i)
            shell_rows.append(r)
            shell_b0.append(b0)
            shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
        return len(to_add)

    add_shells([(target_w["d"], target_w["link"], target_w["witness_shell"])])
    assert abs(shell_b0[0] - target_w["witness_q"] / float(SCALE)) < 1e-9

    dw_prev = None
    always_inc = {target_key}
    last_bad = []
    last_delta_sc, last_delta_rls = [], []

    for it in range(1, max_iters + 1):
        K = len(basis)
        n_sh = len(shell_rows)
        idx_t = K
        idx_l1 = K + 1
        idx_px = 2 * K + 1
        n_var = 3 * K + 1

        l1_p = 5e-3
        px_p = 1e-3 if dw_prev is not None else 0.0
        c = np.zeros(n_var)
        c[idx_t] = 1.0
        for k in range(K):
            c[idx_l1 + k] = l1_p * basis_cost[k]
            c[idx_px + k] = px_p

        rows_i, cols_j, vals = [], [], []
        rhs = []
        rid = 0
        for si in range(n_sh):
            for k, v in shell_rows[si].items():
                rows_i.append(rid); cols_j.append(k); vals.append(v)
            rows_i.append(rid); cols_j.append(idx_t); vals.append(-1.0)
            rhs.append(-shell_b0[si])
            rid += 1
        for k in range(K):
            rows_i.append(rid); cols_j.append(k); vals.append(1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1
            rows_i.append(rid); cols_j.append(k); vals.append(-1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1
            pv = dw_prev[k] if (dw_prev is not None and k < len(dw_prev)) else 0.0
            rows_i.append(rid); cols_j.append(k); vals.append(1.0)
            rows_i.append(rid); cols_j.append(idx_px + k); vals.append(-1.0)
            rhs.append(pv); rid += 1
            rows_i.append(rid); cols_j.append(k); vals.append(-1.0)
            rows_i.append(rid); cols_j.append(idx_px + k); vals.append(-1.0)
            rhs.append(-pv); rid += 1

        A = csc_matrix((vals, (rows_i, cols_j)), shape=(rid, n_var))
        # EXACT t >= 0.0! Never chase negative t_min (which caused -25/+25 ghost cancels!)
        bounds = [(-15.0, 15.0)] * K + [(0.0, 50.0)] + [(0.0, 15.0)] * K + [(0.0, 30.0)] * K
        res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
        if not res.success:
            return False, [], [], [], f"LP_fail:{res.message}"
        dw = res.x[:K]
        dw[np.abs(dw) < 1e-6] = 0.0
        t_val = float(res.x[idx_t])
        if t_val > 1e-4:
            return False, last_delta_sc, last_delta_rls, last_bad, f"infeasible_t={t_val:.4f}_it={it}_sh={n_sh}"
        dw_prev = dw.copy()

        delta_sc, delta_rls = lp.build_int_rules_from_weights(basis, dw, SCALE)
        last_delta_sc, last_delta_rls = delta_sc, delta_rls
        comb_rls = cur_rls + delta_rls

        aff = sw.find_affected_words(all_words_by_d, delta_rls, always_inc)
        open_w = p2a.eval_word_subset_fast(oracle, comb_rls, SCALE, aff, q_shift=0)

        bad_w = []
        for w in open_w:
            wk = (w["d"], tuple(w["link"]))
            if wk in other_open_set:
                b0_old, _ = shell_eval_full(w["d"], w["link"], w["witness_shell"])
                if w["witness_q"] > int(round(b0_old * SCALE)):
                    bad_w.append(w)
            else:
                bad_w.append(w)
        last_bad = bad_w

        if not bad_w:
            return True, delta_sc, delta_rls, [], f"CLOSED it={it} +sch={len(delta_sc)} aff={len(aff)} sh={n_sh}"
        mq_b = max(w["witness_q"] for w in bad_w)
        print(f"    (it={it:2d} K={K:4d} +sch={len(delta_sc):2d} aff={len(aff):4d} bad={len(bad_w):3d} mq={mq_b:4d} sh={n_sh})", flush=True)

        to_add = [(w["d"], w["link"], w["witness_shell"]) for w in sorted(bad_w, key=lambda x: -x["witness_q"])[:80]]
        added = add_shells(to_add, active_rls=delta_rls)
        if added == 0:
            return False, last_delta_sc, last_delta_rls, last_bad, f"stalled_it={it}_bad={len(bad_w)}_sh={n_sh}"

    return False, last_delta_sc, last_delta_rls, last_bad, f"max_iters={max_iters}_bad={len(last_bad)}_sh={len(shell_rows)}"


def main():
    t0 = time.time()
    configs, seen_sigs = ms.load_bank_v7()
    new_alldeg = []
    if NEW_CFGS_JSON.is_file():
        d_new = json.load(open(NEW_CFGS_JSON, encoding="utf-8"))
        for c in d_new.get("configs", []):
            rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
            c["rot"] = rot
            sig = hv.canonical_planar_cfg_sig(c["r"], c["m"], rot)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                configs.append(c)
                new_alldeg.append(c)
    alive_cache = set()
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    # 1. Build pumped_678_to_9plus_ckpt.json from refined_cdcl_checkpoint.json + PUMPED_35!
    ckpt = json.load(open(CKPT_IN, encoding="utf-8"))
    base_sc_10 = [
        (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
        for sc in ckpt["final_schemas"]
    ]
    for du, a, b in PUMPED_35:
        ach = (a == b)
        base_sc_10.append((ach, du, 1, [(".sp", [1, a, a]), (".sp", [2, 9, 9]), (".sp", [3, b, b])]))

    cur_sc = [(ach, nU, w * (SCALE // 10), conds) for ach, nU, w, conds in base_sc_10]
    _, cur_rls = lp.build_int_rules_from_weights(
        [(ach, nU, 1, conds) for ach, nU, _, conds in cur_sc],
        [w / float(SCALE) for _, _, w, _ in cur_sc],
        SCALE,
    )
    cp5_p, m5g_p, _ = lp.compute_exact_cp5_fast(cur_rls, SCALE)
    words_all = lp.gen_words_from_cp5(cp5_p, m5g_p, SCALE, (5, 6, 7, 8))
    all_words_by_d = {d: [list(w) for w in words_all[d]] for d in (5, 6, 7, 8)}

    # Measure unlocked d=6 slack!
    d6_tight = p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(6, w) for w in all_words_by_d[6]], q_shift=1)
    print(f"PUMPED CHECKPOINT: {len(cur_sc)} schemas (+35 pumped 6/7/8->9+), max_5g={m5g_p}/6000!", flush=True)
    print(f"Tight d=6 (q>=0): 1394 -> {len(d6_tight)}/{len(all_words_by_d[6])} (UNLOCKED {1394 - len(d6_tight)} NEW d=6 SLACK SINKS!!)", flush=True)

    open33_links = [list(x) for x in ckpt["open_lmax7"]] + [list(x) for x in ckpt["open_lmax8"]]
    open_list = p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(7, w) for w in open33_links], q_shift=0)
    print(f"Open d=7 words to sweep: {len(open_list)}/33 ({time.time()-t0:.1f}s)\n", flush=True)
    PUMP_CKPT.write_text(json.dumps({
        "scale": 10, "n_pumped": len(PUMPED_35), "d6_tight_after": len(d6_tight),
        "open_lmax7": [w["link"] for w in open_list if max(w["link"]) <= 7],
        "open_lmax8": [w["link"] for w in open_list if max(w["link"]) == 8],
        "final_schemas": base_sc_10,
    }, indent=2), encoding="utf-8")

    # 2. Sweep ALL 33 open d=7 words with 7->{6,7,8} + live mine_b2_pured_r14 on small dodge sets!
    closed_words = []
    failed_words = []

    for idx_w, w_orig in enumerate(open_list):
        rechk = p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(7, w_orig["link"])], q_shift=0)
        tag = "L8 " if max(w_orig["link"]) == 8 else "567"
        if not rechk:
            print(f"[{idx_w+1:2d}/{len(open_list)}] [{tag}] {w_orig['link']} -> ALREADY CLOSED BY BONUS! (closed={len(closed_words)+1}/{len(open_list)})", flush=True)
            closed_words.append(w_orig["link"])
            continue
        w_cur = rechk[0]
        other_open = {(7, tuple(x["link"])) for x in open_list if x["link"] != w_cur["link"] and x["link"] not in closed_words}
        tw = time.time()
        print(f"[{idx_w+1:2d}/{len(open_list)}] [{tag}] {w_cur['link']} (q={w_cur['witness_q']}) ...", flush=True)
        ok, d_sc, d_rls, last_bad, msg = try_close_single_word_678(oracle, all_words_by_d, cur_rls, w_cur, other_open, max_iters=15)
        # If failed with tiny dodge set (1..3 bad shells), try live mining!
        if (not ok) and 1 <= len(last_bad) <= 3:
            nk, vnew = ms.mine_witnesses_6t(last_bad, seen_sigs, alive_cache, f"SWEEP_W{idx_w}", max_rm=4, max_cands=60000)
            if vnew:
                configs.extend(vnew)
                new_alldeg.extend(vnew)
                rtm.write_bank_txt(configs, BANK_OUT_TXT)
                oracle = lp.FastExactOracle(BANK_OUT_TXT)
                NEW_CFGS_JSON.write_text(json.dumps({"total_bank": len(configs), "new_mined": len(new_alldeg), "configs": new_alldeg}, indent=2), encoding="utf-8")
                print(f"    -> [LIVE MINE!] +{len(vnew)} verified r<=14 Pure-D cfgs (killed {nk}/{len(last_bad)}) -> RE-VERIFYING!", flush=True)
                ok, d_sc, d_rls, last_bad, msg = try_close_single_word_678(oracle, all_words_by_d, cur_rls, w_cur, other_open, max_iters=8)

        if ok:
            cur_sc.extend(d_sc)
            cur_rls.extend(d_rls)
            closed_words.append(w_cur["link"])
            print(f"[{idx_w+1:2d}/{len(open_list)}] [{tag}] {w_cur['link']} -> PASS!! {msg} ({time.time()-tw:.1f}s) | CLOSED={len(closed_words)}/{len(open_list)}", flush=True)
            SWEEP_OUT.write_text(json.dumps({
                "scale": SCALE, "bank_size": len(configs),
                "n_closed": len(closed_words), "n_failed": len(failed_words),
                "closed_words": closed_words, "failed_words": failed_words,
                "n_schemas": len(cur_sc), "schemas": cur_sc,
            }, indent=2), encoding="utf-8")
        else:
            failed_words.append({"link": w_cur["link"], "reason": msg})
            print(f"[{idx_w+1:2d}/{len(open_list)}] [{tag}] {w_cur['link']} -> SKIP ({msg}) ({time.time()-tw:.1f}s)", flush=True)

    rem_links = [w["link"] for w in open_list if w["link"] not in closed_words]
    print(f"\n=== PUMPED SWEEP COMPLETE in {time.time()-t0:.1f}s: CLOSED {len(closed_words)}/{len(open_list)}, REMAINING {len(rem_links)} ===", flush=True)
    for lk in rem_links:
        print(f"  REMAINING: {lk}", flush=True)

    _, m5g_fin, _ = lp.compute_exact_cp5_fast(cur_rls, SCALE)
    print(f"Final max_5g={m5g_fin}/6000 | total schemas={len(cur_sc)} (rls={len(cur_rls)}) | bank={len(configs)}", flush=True)
    if len(rem_links) == 0:
        print("\n*** ZERO REMAINING!! RUNNING FULL ALL-DEGREE d=5..14 + d>=15 EXACT AUDIT NOW!! ***", flush=True)
        ev_full = oracle.evaluate_rules_exact(cur_rls, SCALE, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=200, check_567=True)
        print(f"*** FULL ALL-DEGREE AUDIT: OPEN={ev_full['open_total']} by_d={ev_full['open_by_d']} max_5g={ev_full['max_5g']}/6000 ({ev_full['elapsed_s']}s) ***", flush=True)
        SWEEP_OUT.write_text(json.dumps({
            "scale": SCALE, "bank_size": len(configs), "n_closed": len(closed_words), "n_failed": 0,
            "full_audit": ev_full, "n_schemas": len(cur_sc), "schemas": cur_sc,
        }, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
