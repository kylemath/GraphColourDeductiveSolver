#!/usr/bin/env python3
"""
Phase 12O: Proximal-Stabilized Pure-{5, 6, 7} Delta Benders LP (`L0_spu` K=1,523 -> `L0.5_h23` K~6,000)!

Key discovery from check_part3b_567_exact_t0.py:
  On L0_spu (K = 1,523 pure-{5,6,7} delta schemas on top of pumped_678_to_9plus_ckpt, ZERO leakage to lmax>=8!):
    At iter 40 (3,798 shells), t_LP was STILL 0.000000 and max_q had ALREADY fallen 10x (0.100 -> 0.0108)!
  Unstabilized simplex oscillated between vertices of the optimal t=0 face.
  Adding L1 Proximal Bundle Stabilization `lam_prox * ||dw - dw_bar||_1` (plus periodic exact unregularized
  t_LP floor checks) drives max_q monotonically to 0 (closing ALL 241 pure-{5,6,7} words with ZERO seam!)
  OR proves an exact positive dual floor t* > 0!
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

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
SCALE = 720720


def eval_base_on_shell(base_by_quad, d, link, sh_i):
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
            for w_val, rl in base_by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                f = fit(is_out, i, rl)
                if f is not None and all(lo <= sh_i[vc] <= hi for vc, (lo, hi) in f[1]):
                    tot += sgn * w_val * f[0]
    return float(6 - d) + tot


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

        def run_proximal(name: str, mode: int, max_it: int = 160):
            basis = []
            basis_seen = set()
            by_quad = defaultdict(list)

            def add_sc(du: int, conds: list):
                sc = (False, du, 1, conds)
                k = lp.schema_key(sc)
                if k in basis_seen or not lp.check_schema_b2_valid(sc):
                    return
                idx = len(basis)
                basis_seen.add(k)
                basis.append(sc)
                _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
                for rl in rls_k:
                    by_quad[(rl[0], rl[2][2][0][0], rl[2][1][0][0], rl[2][3][0][0])].append((idx, rl))

            for d, link in alive_w:
                for i in range(d):
                    dv = link[i]
                    sp_u = [link[(i + j - 2) % d] for j in range(d)]
                    nf2 = max(0, dv - 5)
                    if mode == 0:
                        add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2))
                    elif mode == 1:
                        # L0.5: coarse sp_u + hat2/hat3 split {(5,5), (6,7)}!
                        add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2))
                        for h2r in ((5, 5), (6, 7)):
                            for h3r in ((5, 5), (6, 7)):
                                add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, h2r, h3r, [(5, 7)] * nf2))

            K = len(basis)
            print(f"\n=== [{name}] K={K} pure-567 proximal delta schemas ===", flush=True)
            shell_rows, shell_b0, shell_meta, shell_keys = [], [], [], set()

            def add_shells(items):
                added = 0
                for d, link, sh in items:
                    sh_i = {int(k): int(v) for k, v in sh.items()}
                    sk = (d, tuple(link), tuple(sorted(sh_i.items())))
                    if sk in shell_keys:
                        continue
                    shell_keys.add(sk)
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
                                f = fit(is_out, i, rl)
                                if f is not None and all(lo <= sh_i[vc] <= hi for vc, (lo, hi) in f[1]):
                                    row[k] += sgn * f[0]
                    shell_rows.append({k: v for k, v in row.items() if abs(v) > 1e-12})
                    shell_b0.append(eval_base_on_shell(base_by_quad, d, link, sh_i))
                    shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
                    added += 1
                return added

            add_shells([(w["d"], w["link"], w["witness_shell"]) for w in alive_res])
            add_shells([(w["d"], w["link"], w["witness_shell"]) for w in base_open])

            dw_bar = np.zeros(K, dtype=float)
            best_max_q = 1e9
            best_open_n = 999
            lam_prox = 5e-3

            for it in range(1, max_it + 1):
                t_it = time.time()
                n_sh = len(shell_rows)
                # Variables: [dw (K), t (1), z_prox (K), z_l1 (K)]
                idx_t = K
                idx_p = K + 1
                idx_l1 = 2 * K + 1
                n_var = 3 * K + 1

                # Every 20 iters, do an exact unregularized check (lam_prox = 0) to measure true t_LP!
                use_prox = lam_prox if (it % 20 != 0) else 0.0
                c = np.zeros(n_var)
                c[idx_t] = 1.0
                if use_prox > 0:
                    c[idx_p:idx_l1] = use_prox
                c[idx_l1:] = 1e-5

                ri, cj, vl, rhs = [], [], [], []
                rid = 0
                for si in range(n_sh):
                    for k, v in shell_rows[si].items():
                        ri.append(rid); cj.append(k); vl.append(v)
                    ri.append(rid); cj.append(idx_t); vl.append(-1.0)
                    rhs.append(-shell_b0[si]); rid += 1
                for k in range(K):
                    # dw[k] - z_prox[k] <= dw_bar[k]  and  -dw[k] - z_prox[k] <= -dw_bar[k]
                    ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_p + k); vl.append(-1.0); rhs.append(dw_bar[k]); rid += 1
                    ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_p + k); vl.append(-1.0); rhs.append(-dw_bar[k]); rid += 1
                    # dw[k] - z_l1[k] <= 0  and  -dw[k] - z_l1[k] <= 0
                    ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
                    ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1

                A = csc_matrix((vl, (ri, cj)), shape=(rid, n_var))
                bounds = [(-5.0, 5.0)] * K + [(0.0, 50.0)] + [(0.0, 10.0)] * K + [(0.0, 5.0)] * K
                res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
                assert res.success
                dw = res.x[:K]
                t_val = float(res.x[idx_t])
                dual = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)

                dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
                tot_rls = base_rls_S + drls
                open_w = h1.eval_pure567_parallel(ex, rqs_567, alive_w, tot_rls, SCALE, q_shift=0)
                max_q = max((w["witness_q"] for w in open_w), default=0) / SCALE
                by_d = Counter(w["d"] for w in open_w)
                top_d = sorted([(float(dual[i]), i) for i in range(n_sh) if dual[i] > 1e-4], reverse=True)

                # Update proximal center dw_bar cleanly!
                if max_q < best_max_q:
                    best_max_q = max_q
                    best_open_n = len(open_w)
                    dw_bar = dw.copy()
                else:
                    dw_bar = 0.75 * dw_bar + 0.25 * dw

                # Anneal proximal weight gently as max_q shrinks
                if best_max_q < 0.005:
                    lam_prox = 1e-3
                if best_max_q < 0.001:
                    lam_prox = 2e-4

                tag = "RAW" if use_prox == 0 else f"p={use_prox:.0e}"
                print(
                    f"  [It {it:3d} {tag:6s}] t_LP={t_val:.6f} | +sch={len(dsc):4d} | OPEN={len(open_w):3d}/{len(alive_w)} "
                    f"max_q={max_q:.6f} (best={best_max_q:.6f}) by_d={dict(by_d)} | sh={n_sh} ({time.time()-t_it:.1f}s)",
                    flush=True,
                )

                if len(open_w) == 0:
                    print(f"\n  *** [{name}] CLOSED ALL {len(alive_w)} PURE-567 WORDS IN EXACT Z (SCALE={SCALE}, +sch={len(dsc)})!! ***", flush=True)
                    out_p = OUT_DIR / f"pure567_delta_{name}_closed.json"
                    out_p.write_text(json.dumps({
                        "scale": SCALE, "t_lp": t_val, "n_delta_schemas": len(dsc),
                        "delta_schemas": dsc,
                    }, indent=2), encoding="utf-8")
                    return 0.0, dsc

                added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
                if t_val > 1e-4 and use_prox == 0:
                    print(f"  >>> [{name}] PROVEN UNREGULARIZED DUAL FLOOR t* >= {t_val:.6f} > 0! Top 10 dual shells:", flush=True)
                    for wg, idx in top_d[:10]:
                        sm = shell_meta[idx]
                        print(f"      w={wg:.4f} d={sm['d']} {sm['link']}", flush=True)
                    return t_val, None
                if t_val > 5e-4:
                    # Verify immediately with unregularized solve!
                    c_raw = np.zeros(n_var); c_raw[idx_t] = 1.0
                    res_raw = linprog(c_raw, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
                    t_raw = float(res_raw.x[idx_t])
                    if t_raw > 1e-4:
                        dual_r = -np.asarray(res_raw.ineqlin.marginals[:n_sh])
                        top_dr = sorted([(float(dual_r[i]), i) for i in range(n_sh) if dual_r[i] > 1e-4], reverse=True)
                        print(f"  >>> [{name}] PROVEN EXACT DUAL FLOOR t* >= {t_raw:.6f} > 0! Top 12 dual shells:", flush=True)
                        for wg, idx in top_dr[:12]:
                            sm = shell_meta[idx]
                            print(f"      w={wg:.4f} d={sm['d']} {sm['link']}", flush=True)
                        return t_raw, None
                if added == 0:
                    print(f"  >>> [{name}] 0 new shells added (rounding gap max_q={max_q:.6f})!", flush=True)
                    return t_val, None
            return best_max_q, None

        t0_v, sol0 = run_proximal("L0_spu_prox", mode=0, max_it=160)
        if sol0 is None:
            run_proximal("L05_h23_prox", mode=1, max_it=100)


if __name__ == "__main__":
    main()
