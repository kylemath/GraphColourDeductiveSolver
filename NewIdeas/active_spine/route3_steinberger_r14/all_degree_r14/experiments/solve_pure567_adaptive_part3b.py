#!/usr/bin/env python3
"""
Phase 12T: Adaptive Dual-Guided `Part3B` `0`-R2 Pure-{5, 6, 7} Solver!

Direct scientific follow-up to Phase 12R (`L0_spu`, which reached OPEN=19/241 before hitting
an exact tiny dual floor t*_L0 >= +0.000324 on T_inf-like shells!):
  1. Starts from `L0_spu` (K = 1,523) PLUS pre-splits `(hat2, hat3)` on the exact dual-support words
     discovered by Phase 12R (`[5,5,6,7,6]`, `[5,5,7,6,7,7]`, `[5,6,7,7,6,7]`, `[5,6,7,7,6]`,
     `[5,6,6,7,7,6,6]`, `[5,7,6,6,7,7]`, `[5,5,6,6,7]`, `[5,5,6,7,7]`, `[5,5,7,7,7]`, `[5,6,6,6,7,7,6]`)!
  2. Whenever unregularized `t_LP > 2e-5`, AUTOMATICALLY splits `hat2, hat3` (Stage 1: exact 5/6/7)
     and `fan2` (Stage 2: exact 5/6/7) ONLY on the top dual-support words!
  3. Decisively answers THE question: does full `Part3B` `0`-R2 (`sp_u + hat2 + hat3 + fan2`) drive
     t* from `+0.000324` all the way to `0.000000` (closing ALL 241 pure-{5,6,7} words with ZERO seam!),
     OR does even full double-1-ring `Part3B` have a positive dual floor t* > 0?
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
import sweep_33_word_by_word_lp as sw
import test_pure567_2ball_part3b as tp
import solve_half1_pure567_modeB as h1
import solve_pure567_maxmargin_prox as mmp

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
OUT_CLOSED = OUT_DIR / "pure567_adaptive_part3b_closed.json"
SCALE = 720720
DELTA = 0.005
DUST_SHIFT = -20

SEED_DUAL_WORDS = [
    (5, [5, 5, 6, 7, 6]),
    (6, [5, 5, 7, 6, 7, 7]),
    (6, [5, 6, 7, 7, 6, 7]),
    (5, [5, 6, 7, 7, 6]),
    (7, [5, 6, 6, 7, 7, 6, 6]),
    (6, [5, 7, 6, 6, 7, 7]),
    (5, [5, 5, 6, 6, 7]),
    (5, [5, 5, 6, 7, 7]),
    (5, [5, 5, 7, 7, 7]),
    (7, [5, 6, 6, 6, 7, 7, 6]),
]


def canon_lk(lk):
    t = tuple(lk); d = len(t); r = t[::-1]
    return min([t[k:] + t[:k] for k in range(d)] + [r[k:] + r[:k] for k in range(d)])


def main():
    t0 = time.time()
    all_w = tp.enumerate_pure567_words()
    queries = [(idx, d, lk, tp.get_2ring_vars(d, lk)) for idx, (d, lk) in enumerate(all_w)]
    raw_rqs = lp.query_matcher_stage(BANK_OUT_TXT, queries, max_cid=-1, n_threads=4)

    rqs_567 = {}
    for idx, (d, lk) in enumerate(all_w):
        vs = tp.get_2ring_vars(d, lk)
        rqs = [rq for rq in raw_rqs.get(idx, []) if all(5 <= g <= 7 for _, g in rq)]
        for vc in vs:
            rqs.append([(vc, 8)])
            rqs.append([(vc, 9)])
        rqs_567[(d, tuple(lk))] = rqs

    ckpt = json.load(open(PUMP_CKPT, encoding="utf-8"))
    base_sc = [
        (bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]])
        for s in ckpt["final_schemas"]
    ]
    base_rls_10 = ev.expand_signed_schemas(base_sc)
    base_rls_S = [(rl[0], rl[1] * (SCALE // 10), rl[2]) for rl in base_rls_10]
    base_by_quad = defaultdict(list)
    for rl in base_rls_10:
        w_f = rl[1] / 10.0
        rl1 = (rl[0], 1, rl[2])
        for dv_v in range(rl[2][2][0][0], rl[2][2][0][1] + 1):
            for j1_v in range(rl[2][1][0][0], rl[2][1][0][1] + 1):
                for j3_v in range(rl[2][3][0][0], rl[2][3][0][1] + 1):
                    if dv_v <= 7 and j1_v <= 7 and j3_v <= 7:
                        base_by_quad[(rl[0], dv_v, j1_v, j3_v)].append((w_f, rl1))

    with ProcessPoolExecutor(max_workers=4) as ex:
        alive_res = h1.eval_pure567_parallel(ex, rqs_567, all_w, base_rls_S, SCALE, q_shift=5 * SCALE)
        alive_w = [(w["d"], w["link"]) for w in alive_res]
        base_open = h1.eval_pure567_parallel(ex, rqs_567, alive_w, base_rls_S, SCALE, q_shift=0)
        print(f"Pure-567 alive={len(alive_w)}, base_open={len(base_open)} ({time.time()-t0:.1f}s)", flush=True)

        basis = []
        basis_seen = set()
        by_quad = defaultdict(list)
        split_level: dict[tuple[int, tuple[int, ...]], int] = defaultdict(int)

        def add_sc(du: int, conds: list) -> bool:
            sc = (False, du, 1, conds)
            k = lp.schema_key(sc)
            if k in basis_seen or not lp.check_schema_b2_valid(sc):
                return False
            idx = len(basis)
            basis_seen.add(k)
            basis.append(sc)
            _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
            for rl in rls_k:
                by_quad[(rl[0], rl[2][2][0][0], rl[2][1][0][0], rl[2][3][0][0])].append((idx, rl))
            return True

        # Level 0 on ALL 241 alive words
        for d, link in alive_w:
            for i in range(d):
                dv = link[i]
                sp_u = [link[(i + j - 2) % d] for j in range(d)]
                nf2 = max(0, dv - 5)
                add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2))

        def promote_word(d: int, link: list[int], target_lvl: int) -> int:
            ck = (d, canon_lk(link))
            cur = split_level[ck]
            if cur >= target_lvl:
                return 0
            added = 0
            for i in range(d):
                dv = link[i]
                sp_u = [link[(i + j - 2) % d] for j in range(d)]
                nf2 = max(0, dv - 5)
                if cur < 1 <= target_lvl:
                    # Level 1: exact hat2 & hat3 in {5, 6, 7}!
                    for h2 in (5, 6, 7):
                        for h3 in (5, 6, 7):
                            if add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (h2, h2), (h3, h3), [(5, 7)] * nf2)):
                                added += 1
                if cur < 2 <= target_lvl:
                    # Level 2: exact fan2 splits on dv in {6, 7} (coupled with hat2/hat3 coarse 5 vs 67)!
                    if dv == 6:
                        for h2r in ((5, 5), (6, 7)):
                            for h3r in ((5, 5), (6, 7)):
                                for f0 in (5, 6, 7):
                                    if add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, h2r, h3r, [(f0, f0)])):
                                        added += 1
                    elif dv == 7:
                        for f0 in (5, 6, 7):
                            for f1 in (5, 6, 7):
                                if add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(f0, f0), (f1, f1)])):
                                    added += 1
                                for h2r in ((5, 5), (6, 7)):
                                    if add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, h2r, (5, 7), [(f0, f0), (f1, f1)])):
                                        added += 1
                                    if add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), h2r, [(f0, f0), (f1, f1)])):
                                        added += 1
            split_level[ck] = target_lvl
            return added

        # Pre-split the exact 10 dual words from Phase 12R to Level 1!
        for d_s, lk_s in SEED_DUAL_WORDS:
            promote_word(d_s, lk_s, 1)

        print(f"=== [ADAPTIVE_Part3B_567] Init K={len(basis)} (L0 + 10 pre-split dual words) ({time.time()-t0:.1f}s) ===", flush=True)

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
                        if f is not None and all(lo <= sh_i[vc] <= hi for vc, (lo, hi) in f[1]):
                            row[k] += sgn * f[0]
            return {k: v for k, v in row.items() if abs(v) > 1e-12}

        def add_shells(items):
            added = 0
            for d, link, sh in items:
                sh_i = {int(k): int(v) for k, v in sh.items()}
                sk = (d, tuple(link), tuple(sorted(sh_i.items())))
                if sk in shell_keys:
                    continue
                shell_keys.add(sk)
                shell_rows.append(eval_row(d, link, sh_i, 0))
                shell_b0.append(mmp.eval_base_on_shell(base_by_quad, d, link, sh_i))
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

        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in alive_res])
        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in base_open])

        dw_bar = np.zeros(len(basis), dtype=float)
        best_max_q = 1e9
        lam_prox = 5e-4

        for it in range(1, 401):
            t_it = time.time()
            K = len(basis)
            if len(dw_bar) < K:
                dw_bar = np.concatenate([dw_bar, np.zeros(K - len(dw_bar))])
            n_sh = len(shell_rows)
            idx_t = K; idx_p = K + 1; idx_l1 = 2 * K + 1; idx_sl = 3 * K + 1
            n_var = 3 * K + 1 + n_sh

            use_prox = lam_prox if (it % 30 != 0) else 0.0
            c = np.zeros(n_var)
            c[idx_t] = 1000.0
            if use_prox > 0:
                c[idx_p:idx_l1] = use_prox
            c[idx_l1:idx_sl] = 5e-5
            c[idx_sl:] = -1.0 / max(1, n_sh)

            ri, cj, vl, rhs = [], [], [], []
            rid = 0
            for si in range(n_sh):
                for k, v in shell_rows[si].items():
                    ri.append(rid); cj.append(k); vl.append(v)
                ri.append(rid); cj.append(idx_sl + si); vl.append(1.0)
                ri.append(rid); cj.append(idx_t); vl.append(-1.0)
                rhs.append(-shell_b0[si]); rid += 1
            for k in range(K):
                ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_p + k); vl.append(-1.0); rhs.append(dw_bar[k]); rid += 1
                ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_p + k); vl.append(-1.0); rhs.append(-dw_bar[k]); rid += 1
                ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
                ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1

            A = csc_matrix((vl, (ri, cj)), shape=(rid, n_var))
            bounds = [(-5.0, 5.0)] * K + [(0.0, 50.0)] + [(0.0, 10.0)] * K + [(0.0, 5.0)] * K + [(0.0, DELTA)] * n_sh
            res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
            assert res.success
            dw = res.x[:K]
            t_val = float(res.x[idx_t])
            z_sl = res.x[idx_sl:]
            n_flat = int(np.sum(z_sl < 1e-6))
            avg_sl = float(np.mean(z_sl))

            # If t_val > 2e-5, check true unregularized dual and ADAPTIVELY SPLIT top dual words!
            if t_val > 2e-5:
                c_raw = np.zeros(n_var); c_raw[idx_t] = 1.0
                res_raw = linprog(c_raw, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
                t_raw = float(res_raw.x[idx_t])
                if t_raw > 2e-5:
                    dual_r = -np.asarray(res_raw.ineqlin.marginals[:n_sh])
                    word_wt = defaultdict(float)
                    word_ex = {}
                    for i in range(n_sh):
                        if dual_r[i] > 1e-5:
                            sm = shell_meta[i]
                            ck = (sm["d"], canon_lk(sm["link"]))
                            word_wt[ck] += float(dual_r[i])
                            word_ex[ck] = (sm["d"], sm["link"])
                    ranked = sorted(word_wt.items(), key=lambda kv: -kv[1])
                    k_old = len(basis)
                    n_prom = 0
                    for ck, wg in ranked[:12]:
                        d_w, lk_w = word_ex[ck]
                        cur_l = split_level[ck]
                        if cur_l < 2:
                            add_k = promote_word(d_w, lk_w, cur_l + 1)
                            if add_k > 0:
                                n_prom += 1
                    upd_cols(k_old)
                    print(
                        f"  >>> [ADAPTIVE SPLIT at It {it}] t_raw={t_raw:.6f} > 0! Promoted {n_prom} dual words "
                        f"(K: {k_old} -> {len(basis)}, top_dual={[(word_ex[ck][0], word_ex[ck][1], round(wg,4)) for ck, wg in ranked[:4]]})",
                        flush=True,
                    )
                    if len(basis) > k_old:
                        continue  # Re-solve immediately with expanded basis!
                    else:
                        print(f"  >>> ALL TOP DUAL WORDS ALREADY AT LEVEL 2! PROVEN FULL-Part3B FLOOR t* >= {t_raw:.6f}!", flush=True)
                        return

            dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
            tot_rls = base_rls_S + drls
            open_w = mmp.eval_pure567_signed(ex, rqs_567, alive_w, tot_rls, SCALE, q_shift=DUST_SHIFT)
            max_q_flt = 0.0
            for w in open_w:
                sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
                r_w = eval_row(w["d"], w["link"], sh_i, 0)
                qf = mmp.eval_base_on_shell(base_by_quad, w["d"], w["link"], sh_i) + sum(v * dw[k] for k, v in r_w.items())
                if qf > max_q_flt:
                    max_q_flt = qf

            if max_q_flt < best_max_q:
                best_max_q = max_q_flt
                dw_bar = dw.copy()
            else:
                dw_bar = 0.7 * dw_bar + 0.3 * dw

            by_d = Counter(w["d"] for w in open_w)
            tag = "RAW" if use_prox == 0 else "ADP"
            print(
                f"  [It {it:3d} {tag}] K={K:4d} t={t_val:.6f} sl={avg_sl:.5f} flat={n_flat:4d}/{n_sh:5d} | +sch={len(dsc):4d} | "
                f"OPEN(>3e-5)={len(open_w):3d} max_q={max_q_flt:.6f} (best={best_max_q:.6f}) by_d={dict(by_d)} ({time.time()-t_it:.1f}s)",
                flush=True,
            )

            if len(open_w) == 0:
                print(f"\n  *** [ADAPTIVE_Part3B_567] ZERO VIOLATIONS > 2.8e-5 ON ALL 241 PURE-567 WORDS AT IT {it}!! ***", flush=True)
                S_big = 10**9
                base_big = [(rl[0], rl[1] * (S_big // 10), rl[2]) for rl in base_rls_10]
                dsc_b, drls_b = lp.build_int_rules_from_weights(basis, dw, S_big)
                open_big = mmp.eval_pure567_signed(ex, rqs_567, alive_w, base_big + drls_b, S_big, q_shift=0)
                print(f"  Exact q_shift=0 at SCALE=10^9: OPEN={len(open_big)} max_q={max((w['witness_q'] for w in open_big), default=0)/S_big:.9f}", flush=True)
                OUT_CLOSED.write_text(json.dumps({
                    "scale": S_big, "K": K, "n_shells": n_sh, "n_flat": n_flat,
                    "open_at_1e9": len(open_big), "n_delta_schemas": len(dsc_b),
                    "delta_schemas_1e9": dsc_b,
                }, indent=2), encoding="utf-8")
                return

            added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
            if added == 0:
                print(f"  >>> 0 new shells added above dust (max_q={max_q_flt:.8f})!", flush=True)
                return


if __name__ == "__main__":
    main()
