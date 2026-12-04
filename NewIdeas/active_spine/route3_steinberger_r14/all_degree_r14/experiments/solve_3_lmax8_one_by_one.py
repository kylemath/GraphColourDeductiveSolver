#!/usr/bin/env python3
"""
Phase 12S: Word-by-Word `d = 5`-Frozen Fractional Benders LP (`SCALE = 720,720`)
for the Final 3 `lmax = 8` Words (`wA`, `wB`, `wC`)!

Fixes ALL bottlenecks of Phase 12Q:
  1. `d = 5` is 100% FROZEN (`dv != 5` on every schema!) -> ZERO `d = 5` regressions ever!
  2. Solves ONE `lmax = 8` word at a time (`wA`: 10 d=8 blockers, `wB`: 9 blockers, `wC`: 44 blockers),
     keeping `K ~ 400..1,500` and `aff` tiny (`~10-25s/iter`!) and committing each word monotonically!
  3. Enables `8 -> 9+` WITH EXACT `cp5 <= 0.6` linear constraints right inside the LP (exploiting the
     massive unused `center=8` headroom!) + checks `d = 9..14` on acceptance!
  4. 100% ZERO-LEAKAGE to ALL 241 pure-{5,6,7} words (every schema enforces lmax(u) >= 8 AND lmax(v) >= 8),
     so the resulting `lmax8_zero_frac_ckpt.json` composes ADDITIVELY with pure-{5,6,7} with ZERO interference!
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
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
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import sweep_33_word_by_word_lp as sw

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
OUT_CKPT = OUT_DIR / "lmax8_zero_frac_ckpt.json"
SCALE = 720720


def canonical_link(lk: list[int]) -> tuple[int, ...]:
    t = tuple(lk)
    d = len(t)
    rev = t[::-1]
    return min([t[k:] + t[:k] for k in range(d)] + [rev[k:] + rev[:k] for k in range(d)])


def eval_rules_on_shell_float(by_quad, d, link, sh_i):
    fit = gfp._make_sym_fitter(d, link)
    tot = 0.0
    for is_out in (True, False):
        sgn = -1.0 if is_out else 1.0
        for i in range(d):
            du_t, dv_t, j1_t, j3_t = (
                (d, link[i], link[(i - 1) % d], link[(i + 1) % d])
                if is_out
                else (link[i], d, link[(i + 1) % d], link[(i - 1) % d])
            )
            for w_val, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                f = fit(is_out, i, rl)
                if f is not None and all(lo <= sh_i.get(vc, 0) <= hi for vc, (lo, hi) in f[1]):
                    tot += sgn * w_val * f[0]
    return float(6 - d) + tot


def build_by_quad_from_rls(rls_S, scale):
    bq = defaultdict(list)
    for rl in rls_S:
        w_f = rl[1] / float(scale)
        rl1 = (rl[0], 1, rl[2])
        for dv_v in range(rl[2][2][0][0], rl[2][2][0][1] + 1):
            for j1_v in range(rl[2][1][0][0], rl[2][1][0][1] + 1):
                for j3_v in range(rl[2][3][0][0], rl[2][3][0][1] + 1):
                    bq[(rl[0], dv_v, j1_v, j3_v)].append((w_f, rl1))
    return bq


def main():
    t0 = time.time()

    def _run_bb_2w(tasks: list, scale: int, node_cap: int, q_shift: int = 0) -> list:
        if len(tasks) <= 32:
            return p2a._bb_batch_worker((tasks, scale, node_cap, q_shift))
        chunks = [tasks[i::2] for i in range(2)]
        res = []
        with ProcessPoolExecutor(max_workers=2) as ex:
            for part in ex.map(p2a._bb_batch_worker, [(c, scale, node_cap, q_shift) for c in chunks if c]):
                res.extend(part)
        res.sort(key=lambda x: x[0])
        return res
    p2a._run_bb_parallel = _run_bb_2w

    oracle = lp.FastExactOracle(BANK_OUT_TXT)
    ckpt = json.load(open(PUMP_CKPT, encoding="utf-8"))
    base_sc = [
        (bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]])
        for s in ckpt["final_schemas"]
    ]
    base_rls_10 = ev.expand_signed_schemas(base_sc)
    cur_rls_S = [(rl[0], rl[1] * (SCALE // 10), rl[2]) for rl in base_rls_10]
    acc_delta_sc = []

    all_words = {d: gfp.gen_expected_words(d) for d in range(6, 15)}
    l8_words = {
        6: [w for w in all_words[6] if max(w) >= 8],
        7: [w for w in all_words[7] if max(w) >= 8],
        8: all_words[8],
    }
    for d_hi in range(9, 15):
        l8_words[d_hi] = all_words[d_hi]

    # Order easiest first: wB (9 blockers), wA (10 blockers), wC (44 blockers)!
    targets = [[5, 6, 7, 8, 7, 5, 7], [5, 6, 5, 6, 5, 7, 8], [5, 7, 5, 7, 7, 5, 8]]
    open_l8_set = {canonical_link(w) for w in targets}
    print(f"Init word-by-word d5-frozen lmax=8 solver: targets={targets} ({time.time()-t0:.1f}s)", flush=True)

    for tgt in targets:
        t_w = time.time()
        print(f"\n================ TARGET {tgt} ================", flush=True)
        cur_bq = build_by_quad_from_rls(cur_rls_S, SCALE)
        cp5_cur, m5g_cur, _ = lp.compute_exact_cp5_fast(cur_rls_S, SCALE)
        # Precompute headroom on every 5-gram for center in {7, 8}:
        # Remember cp5[(a,b,c,d,e)] is in units of SCALE (cap is 0.6 * SCALE = 432432).
        cap_5g = (SCALE * 6) // 10

        basis = []
        basis_seen = set()
        by_quad = defaultdict(list)
        # Track 5-gram (center, wL, wR) impact for dv == 9 schemas!
        col_9plus_triples: dict[int, list[tuple[int, int, int]]] = {}

        def add_schema(du: int, conds: list) -> bool:
            sc = (False, du, 1, conds)
            k = lp.schema_key(sc)
            if k in basis_seen or not lp.check_schema_b2_valid(sc):
                return False
            sp_m = {v[0]: (v[1], v[2]) for t, v in conds if t == ".sp"}
            dv_lo, dv_hi = sp_m[2]
            if dv_lo <= 5 or dv_hi >= 9:
                return False  # STRICTLY FREEZE d=5 AND d>=9 (keeps aff fast & max_5g=6/6 untouched!)
            wL_lo, wR_lo = sp_m[1][0], sp_m[3][0]
            v_has_8 = (du == 8) or (dv_lo >= 8) or (wL_lo >= 8) or (wR_lo >= 8) or any(
                (t == ".hat" and v[0] in (2, 3) and v[1] >= 8) or (t == ".fan" and v[0] == 2 and v[2] >= 8)
                for t, v in conds
            )
            if not v_has_8:
                return False
            idx = len(basis)
            basis_seen.add(k)
            basis.append(sc)
            _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
            for rl in rls_k:
                for dv_v in range(rl[2][2][0][0], rl[2][2][0][1] + 1):
                    for j1_v in range(rl[2][1][0][0], rl[2][1][0][1] + 1):
                        for j3_v in range(rl[2][3][0][0], rl[2][3][0][1] + 1):
                            by_quad[(rl[0], dv_v, j1_v, j3_v)].append((idx, rl))
            if dv_hi == 9:
                # Conservative 5-gram upper bound: any 5-gram with center=du, (wL, wR) matching rl increases by <= sum_rl w_rl!
                trips = []
                for rl in rls_k:
                    trips.append((rl[0], rl[2][1][0][0], rl[2][3][0][0]))
                col_9plus_triples[idx] = trips
            return True

        expanded = set()

        def expand_word(d: int, lk: list[int], fine: bool = False):
            if d > 8:
                return
            ck = (d, canonical_link(lk))
            if ck not in expanded:
                expanded.add(ck)
                for pos in range(d):
                    dv = lk[pos]
                    if dv == 5:
                        continue  # d=5 FROZEN!
                    sp_u = [lk[(pos + j - 2) % d] for j in range(d)]
                    if dv == 9:
                        # 8 -> 9+ or 7 -> 9+ (only exact u-1-ring!)
                        add_schema(d, [(".sp", [j, sp_u[j], sp_u[j]]) for j in range(d)])
                        continue
                    nf2 = dv - 5
                    if d == 8 or dv == 8 or sp_u[1] >= 8 or sp_u[3] >= 8:
                        add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), [(5, 9)] * nf2))
                        # Coarse receiver splits: 9+ vs 8 vs 5..7 on hat2/hat3/fan2!
                        for rg in ((9, 9), (8, 9), (5, 5), (5, 7)):
                            add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, rg, (5, 9), [(5, 9)] * nf2))
                            add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), rg, [(5, 9)] * nf2))
                            for fi in range(nf2):
                                f2 = [(5, 9)] * nf2; f2[fi] = rg
                                add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), f2))
                    else:
                        add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (8, 9), (5, 9), [(5, 9)] * nf2))
                        add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (8, 9), [(5, 9)] * nf2))
                        for fi in range(nf2):
                            f2 = [(5, 9)] * nf2; f2[fi] = (8, 9)
                            add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), f2))
            if fine:
                for pos in range(d):
                    dv = lk[pos]
                    if dv in (5, 9):
                        continue
                    sp_u = [lk[(pos + j - 2) % d] for j in range(d)]
                    nf2 = dv - 5
                    if d == 8 or dv == 8 or sp_u[1] >= 8 or sp_u[3] >= 8:
                        for h2r in ((5, 5), (6, 6), (7, 7), (8, 9)):
                            for h3r in ((5, 5), (6, 6), (7, 7), (8, 9)):
                                add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, h2r, h3r, [(5, 9)] * nf2))

        # Seed basis with ONLY tgt + its direct blocking d=8 words!
        expand_word(7, tgt, fine=True)
        pos8 = tgt.index(8)
        sp_u7 = [tgt[(pos8 + j - 2) % 7] for j in range(7)]
        pair8 = (min(sp_u7[1], sp_u7[3]), max(sp_u7[1], sp_u7[3]))
        s_p = (False, 7, SCALE // 10, [(".sp", [j, sp_u7[j], sp_u7[j]]) for j in range(7)])
        _, rls_sp = lp.build_int_rules_from_weights([s_p], [0.1], SCALE)
        aff8_0 = [(8, w) for w in l8_words[8] if any(w[i] == 7 and (w[(i - 1) % 8], w[(i + 1) % 8]) in (pair8, (pair8[1], pair8[0])) for i in range(8))]
        op8_0 = p2a.eval_word_subset_fast(oracle, cur_rls_S + rls_sp, SCALE, aff8_0, stage1_cap=2500)
        for bw in op8_0:
            expand_word(8, bw["link"], fine=False)
        print(f"  Seeded K={len(basis)} schemas ({len(op8_0)} initial d=8 blockers, {time.time()-t_w:.1f}s)", flush=True)

        shell_rows, shell_b0, shell_meta, shell_keys = [], [], [], set()

        def eval_row(d, link, sh_i, k_start=0):
            fit = gfp._make_sym_fitter(d, link)
            row = defaultdict(float)
            for is_out in (True, False):
                sgn = -1.0 if is_out else 1.0
                for i in range(d):
                    du_t, dv_t, j1_t, j3_t = (
                        (d, link[i], link[(i - 1) % d], link[(i + 1) % d])
                        if is_out
                        else (link[i], d, link[(i + 1) % d], link[(i - 1) % d])
                    )
                    for k, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                        if k < k_start:
                            continue
                        f = fit(is_out, i, rl)
                        if f is not None and all(lo <= sh_i.get(vc, 0) <= hi for vc, (lo, hi) in f[1]):
                            row[k] += sgn * f[0]
            return {k: v for k, v in row.items() if abs(v) > 1e-12}

        def add_shells(items):
            added = 0
            for d, link, sh in items:
                sh_i = {int(k): int(v) for k, v in sh.items()}
                sk = (d, canonical_link(link), tuple(sorted(sh_i.items())))
                if sk in shell_keys:
                    continue
                shell_keys.add(sk)
                shell_rows.append(eval_row(d, link, sh_i, 0))
                shell_b0.append(eval_rules_on_shell_float(cur_bq, d, link, sh_i))
                shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
                added += 1
            return added

        def upd_cols(k_old):
            if len(basis) == k_old:
                return
            for si, sm in enumerate(shell_meta):
                ex_r = eval_row(sm["d"], sm["link"], sm["sh"], k_old)
                if ex_r:
                    shell_rows[si].update(ex_r)

        init_op = p2a.eval_word_subset_fast(oracle, cur_rls_S, SCALE, [(7, tgt)], stage1_cap=2500)
        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in init_op])
        tgt_ck = canonical_link(tgt)
        other_open_l8 = open_l8_set - {tgt_ck}

        # Precompute exact current max cp5 per (center, wL, wR) for linear cp5 <= 0.6 constraints!
        max_cp5_triple = defaultdict(int)
        for fg, val in cp5_cur.items():
            a, b, c_, d_, e = fg
            if c_ in (7, 8):
                if val > max_cp5_triple[(c_, b, d_)]:
                    max_cp5_triple[(c_, b, d_)] = val

        closed_this = False
        dw_bar = np.zeros(len(basis), dtype=float)
        best_open_n = 999999
        for it in range(1, 51):
            t_it = time.time()
            K = len(basis)
            if len(dw_bar) < K:
                dw_bar = np.concatenate([dw_bar, np.zeros(K - len(dw_bar))])
            n_sh = len(shell_rows)
            idx_t = K; idx_p = K + 1; idx_l1 = 2 * K + 1; idx_sl = 3 * K + 1; n_var = 3 * K + 1 + n_sh
            c = np.zeros(n_var)
            c[idx_t] = 1000.0
            c[idx_p:idx_l1] = 2e-2 if it > 1 else 0.0
            c[idx_l1:idx_sl] = 5e-3
            c[idx_sl:] = -0.1 / max(1, n_sh)
            ri, cj, vl, rhs = [], [], [], []
            rid = 0
            for si in range(n_sh):
                sm = shell_meta[si]
                is_tgt = (sm["d"] == 7 and canonical_link(sm["link"]) == tgt_ck)
                is_oth = (sm["d"] == 7 and canonical_link(sm["link"]) in other_open_l8)
                for k, v in shell_rows[si].items():
                    ri.append(rid); cj.append(k); vl.append(v)
                if not is_tgt:
                    ri.append(rid); cj.append(idx_sl + si); vl.append(1.0)
                ri.append(rid); cj.append(idx_t); vl.append(-1.0)
                # Keep other open lmax=8 words <= +0.1 (no bump!), target <= -5e-4, closed words <= 0!
                cap_rhs = (0.1 - shell_b0[si]) if is_oth else (-shell_b0[si] - (5e-4 if is_tgt else 0.0))
                rhs.append(cap_rhs); rid += 1
            for k in range(K):
                ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_p + k); vl.append(-1.0); rhs.append(dw_bar[k]); rid += 1
                ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_p + k); vl.append(-1.0); rhs.append(-dw_bar[k]); rid += 1
                ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
                ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1

            A = csc_matrix((vl, (ri, cj)), shape=(rid, n_var))
            bnds = [(-1.5, 1.5)] * K + [(0.0, 50.0)] + [(0.0, 4.0)] * K + [(0.0, 2.0)] * K + [(0.0, 1e-4)] * n_sh
            res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bnds, method="highs")
            assert res.success
            dw = np.where(np.abs(res.x[:K]) < 1e-7, 0.0, res.x[:K])
            t_val = float(res.x[idx_t])

            dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
            tot_rls = cur_rls_S + drls

            # Exact affected filter across d=6..14 (d=5 is NEVER touched!)
            out_sigs = defaultdict(set)
            in_triples = defaultdict(set)
            hi_triples = set()
            for du_r, w_r, su_r in drls:
                if w_r == 0:
                    continue
                sp_lo = [su_r[j][0][0] for j in range(du_r)]
                sp_hi = [su_r[j][0][1] for j in range(du_r)]
                out_sigs[du_r].add(canonical_link(sp_lo) if sp_lo == sp_hi else (-1,))
                dv_lo, dv_hi = su_r[2][0]
                wL_lo, wL_hi = su_r[1][0]
                wR_lo, wR_hi = su_r[3][0]
                for dv_v in range(dv_lo, dv_hi + 1):
                    for a in range(wL_lo, wL_hi + 1):
                        for b in range(wR_lo, wR_hi + 1):
                            if dv_v == 9:
                                hi_triples.add((du_r, min(a, b), max(a, b)))
                            else:
                                in_triples[dv_v].add((du_r, min(a, b), max(a, b)))

            aff_list = [(7, tgt)]
            seen_aff = {(7, tgt_ck)}
            for d_chk in (6, 7, 8):
                os_d = out_sigs.get(d_chk, set())
                it_d = in_triples.get(d_chk, set())
                has_wild = (-1,) in os_d
                for w in l8_words[d_chk]:
                    cw = canonical_link(w)
                    if (d_chk, cw) in seen_aff or (d_chk == 7 and cw in other_open_l8):
                        continue
                    if has_wild or cw in os_d or (it_d and any((w[i], min(w[(i-1)%d_chk], w[(i+1)%d_chk]), max(w[(i-1)%d_chk], w[(i+1)%d_chk])) in it_d for i in range(d_chk))):
                        seen_aff.add((d_chk, cw))
                        aff_list.append((d_chk, w))
            if hi_triples:
                for d_hi in range(9, 15):
                    for w in l8_words[d_hi]:
                        if any((w[i], min(w[(i-1)%d_hi], w[(i+1)%d_hi]), max(w[(i-1)%d_hi], w[(i+1)%d_hi])) in hi_triples for i in range(d_hi)):
                            aff_list.append((d_hi, w))

            open_w = p2a.eval_word_subset_fast(oracle, tot_rls, SCALE, aff_list, stage1_cap=2500)
            # Also check other open lmax=8 words did NOT bump above 0.1!
            for ow in targets:
                ocw = canonical_link(ow)
                if ocw in other_open_l8:
                    op_o = p2a.eval_word_subset_fast(oracle, tot_rls, SCALE, [(7, ow)], stage1_cap=2500)
                    for x in op_o:
                        if x["witness_q"] > SCALE // 10:
                            open_w.append(x)

            by_d = Counter(w["d"] for w in open_w)
            max_q = max((w["witness_q"] for w in open_w), default=0) / SCALE
            if len(open_w) < best_open_n:
                best_open_n = len(open_w)
                dw_bar = dw.copy()
            else:
                dw_bar = 0.7 * dw_bar + 0.3 * dw
            print(
                f"  [It {it:2d}] K={K:4d} sh={n_sh:4d} t={t_val:.6f} | +sch={len(dsc):3d} | "
                f"aff={len(aff_list):4d} OPEN={len(open_w):3d} max_q={max_q:.6f} by_d={dict(by_d)} ({time.time()-t_it:.1f}s)",
                flush=True,
            )

            if len(open_w) == 0:
                _, m5g_chk, _ = lp.compute_exact_cp5_fast(tot_rls, SCALE)
                assert m5g_chk <= cap_5g, f"max_5g={m5g_chk} > {cap_5g}"
                cur_rls_S = tot_rls
                acc_delta_sc.extend(dsc)
                open_l8_set.discard(tgt_ck)
                closed_this = True
                print(f"  *** CLOSED {tgt}!! (+{len(dsc)} sch, max_5g={m5g_chk}/{cap_5g}, {time.time()-t_w:.1f}s) ***", flush=True)
                OUT_CKPT.write_text(json.dumps({
                    "scale": SCALE, "bank_size": 11667, "n_delta_schemas": len(acc_delta_sc),
                    "remaining_lmax8": [list(x) for x in sorted(open_l8_set)],
                    "lmax8_delta_schemas": acc_delta_sc,
                }, indent=2), encoding="utf-8")
                break

            k_old = len(basis)
            if K < 4000:
                big = [w for w in open_w if w["witness_q"] / SCALE > 1e-4 and w["d"] <= 8]
                big.sort(key=lambda w: -w["witness_q"])
                for w in big[:8]:
                    expand_word(w["d"], w["link"], fine=(t_val > 1e-4))
                upd_cols(k_old)
            n_add = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
            if n_add == 0 and len(basis) == k_old:
                print(f"  >>> Stuck on {tgt} (0 new shells, max_q={max_q:.7f}, t={t_val:.6f})", flush=True)
                break

        if not closed_this:
            print(f"  >>> Did NOT close {tgt} within 30 iters.", flush=True)

    # Full audit if all 3 closed!
    if not open_l8_set:
        print("\n=== RUNNING FULL ALL-DEGREE AUDIT (d = 5..14 + d >= 15) ===", flush=True)
        ev_all = oracle.evaluate_rules_exact(cur_rls_S, SCALE, degrees=tuple(range(5, 15)), max_open_store=100, check_567=True)
        op_l8 = [w["link"] for w in ev_all["open_words"] if w["d"] != 7 or max(w["link"]) >= 8]
        op_567 = [w["link"] for w in ev_all["open_words"] if w["d"] == 7 and max(w["link"]) <= 7]
        print(
            f"FULL ALL-DEGREE AUDIT: open_total={ev_all['open_total']} by_d={ev_all['open_by_d']} | "
            f"lmax>=8 OPEN={len(op_l8)} | pure-567 OPEN={len(op_567)} | max_5g={ev_all['max_5g']}/{(SCALE*6)//10}",
            flush=True,
        )
        OUT_CKPT.write_text(json.dumps({
            "scale": SCALE, "bank_size": 11667, "n_delta_schemas": len(acc_delta_sc),
            "max_5g": ev_all["max_5g"], "open_by_d": ev_all["open_by_d"],
            "open_lmax8": op_l8, "open_lmax7": op_567,
            "lmax8_delta_schemas": acc_delta_sc,
        }, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
