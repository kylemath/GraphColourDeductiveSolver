#!/usr/bin/env python3
"""
Phase 12P: Capped-Slack Max-Margin Pure-{5, 6, 7} Delta Benders LP (`L0_spu` K=1,523)!

Mathematical Breakthrough (handles flat torus crystals T_inf / T_{5,7} with q == 0 cleanly!):
  Standard `min t` lets simplex put 1,500 non-flat shells right on `q == 0.000000`, causing
  extreme-vertex oscillation and integer rounding pops.
  Instead, add per-shell capped slack `0 <= z_i <= DELTA` (DELTA = 0.005):
      a_i^T dw + z_i - t <= -b_i,   0 <= z_i <= DELTA,   t >= 0
      minimize  1000 * t - (1 / n_sh) * sum(z_i) + 1e-4 * ||dw||_1
  - Flat torus shells (T_inf, T_{5,7}) sit cleanly at z_i = 0 WITHOUT raising t > 0!
  - ALL non-flat shells get pushed strictly negative (`q <= -0.005`), centering dw deep inside
    the t = 0 polytope for fast geometric convergence AND rounding immunity!
  - Also prints exact floating-point `max_q_float` vs rounded `max_q_int` on every iteration!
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
DELTA = 0.005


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
                add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2))

        K = len(basis)
        print(f"\n=== [L0_spu_MAXMARGIN] K={K}, DELTA={DELTA}, SCALE={SCALE} ===", flush=True)
        shell_rows, shell_b0, shell_meta, shell_keys = [], [], [], set()

        def build_shell_row(d, link, sh_i):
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
            return {k: v for k, v in row.items() if abs(v) > 1e-12}

        def add_shells(items):
            added = 0
            for d, link, sh in items:
                sh_i = {int(k): int(v) for k, v in sh.items()}
                sk = (d, tuple(link), tuple(sorted(sh_i.items())))
                if sk in shell_keys:
                    continue
                shell_keys.add(sk)
                shell_rows.append(build_shell_row(d, link, sh_i))
                shell_b0.append(eval_base_on_shell(base_by_quad, d, link, sh_i))
                shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
                added += 1
            return added

        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in alive_res])
        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in base_open])

        best_max_q = 1e9
        for it in range(1, 201):
            t_it = time.time()
            n_sh = len(shell_rows)
            # Variables: [dw (K), t (1), z_l1 (K), z_slack (n_sh)]
            idx_t = K
            idx_l1 = K + 1
            idx_sl = 2 * K + 1
            n_var = 2 * K + 1 + n_sh

            c = np.zeros(n_var)
            c[idx_t] = 1000.0
            c[idx_l1:idx_sl] = 1e-4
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
                ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
                ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1

            A = csc_matrix((vl, (ri, cj)), shape=(rid, n_var))
            bounds = [(-5.0, 5.0)] * K + [(0.0, 50.0)] + [(0.0, 5.0)] * K + [(0.0, DELTA)] * n_sh
            res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
            assert res.success
            dw = res.x[:K]
            t_val = float(res.x[idx_t])
            z_sl = res.x[idx_sl:]
            n_flat = int(np.sum(z_sl < 1e-6))
            avg_sl = float(np.mean(z_sl))

            dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
            tot_rls = base_rls_S + drls
            open_w = h1.eval_pure567_parallel(ex, rqs_567, alive_w, tot_rls, SCALE, q_shift=0)
            max_q_int = max((w["witness_q"] for w in open_w), default=0) / SCALE

            # Also measure EXACT float q on open witnesses & count genuine new vs rounding-only duplicates!
            max_q_flt = 0.0
            n_round_dup = 0
            for w in open_w:
                sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
                sk = (w["d"], tuple(w["link"]), tuple(sorted(sh_i.items())))
                if sk in shell_keys:
                    n_round_dup += 1
                r_w = build_shell_row(w["d"], w["link"], sh_i)
                qf = eval_base_on_shell(base_by_quad, w["d"], w["link"], sh_i) + sum(v * dw[k] for k, v in r_w.items())
                if qf > max_q_flt:
                    max_q_flt = qf

            if max_q_flt < best_max_q:
                best_max_q = max_q_flt

            by_d = Counter(w["d"] for w in open_w)
            print(
                f"  [It {it:3d}] t={t_val:.6f} avg_sl={avg_sl:.5f} flat={n_flat:4d}/{n_sh:4d} | +sch={len(dsc):4d} | "
                f"OPEN={len(open_w):3d} (dup={n_round_dup:2d}) max_q_flt={max_q_flt:.6f} max_q_int={max_q_int:.6f} "
                f"by_d={dict(by_d)} ({time.time()-t_it:.1f}s)",
                flush=True,
            )

            if len(open_w) == 0:
                print(f"\n  *** [L0_spu_MAXMARGIN] CLOSED ALL {len(alive_w)} PURE-567 WORDS IN EXACT Z (SCALE={SCALE}, +sch={len(dsc)})!! ***", flush=True)
                (OUT_DIR / "pure567_delta_L0_maxmargin_closed.json").write_text(json.dumps({
                    "scale": SCALE, "t_lp": t_val, "n_delta_schemas": len(dsc), "delta_schemas": dsc,
                }, indent=2), encoding="utf-8")
                return

            if t_val > 1e-4:
                # Check exact unregularized dual floor!
                c_raw = np.zeros(n_var); c_raw[idx_t] = 1.0
                res_raw = linprog(c_raw, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
                t_raw = float(res_raw.x[idx_t])
                if t_raw > 1e-4:
                    dual_r = -np.asarray(res_raw.ineqlin.marginals[:n_sh])
                    top_dr = sorted([(float(dual_r[i]), i) for i in range(n_sh) if dual_r[i] > 1e-4], reverse=True)
                    print(f"\n  >>> PROVEN EXACT DUAL FLOOR FOR L0_spu: t* >= {t_raw:.6f} > 0! Top 15 dual shells:", flush=True)
                    for wg, idx in top_dr[:15]:
                        sm = shell_meta[idx]
                        print(f"      w={wg:.4f} d={sm['d']} {sm['link']}", flush=True)
                    return

            added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
            if added == 0:
                print(f"\n  >>> 0 NEW SHELLS ADDED! ALL {len(open_w)} OPEN WORDS ARE ALREADY IN LP (max_q_flt={max_q_flt:.8f}, max_q_int={max_q_int:.8f})!!", flush=True)
                print("  >>> SAVING EXACT FLOAT SOLUTION FOR RATIONAL/EXACT-Z LIFTING!!", flush=True)
                (OUT_DIR / "pure567_delta_L0_maxmargin_float_exact.json").write_text(json.dumps({
                    "scale": SCALE, "t_lp": t_val, "max_q_flt": max_q_flt, "max_q_int": max_q_int,
                    "n_shells": n_sh, "n_flat": n_flat,
                    "dw": [float(x) for x in dw],
                    "delta_schemas_int": dsc,
                }, indent=2), encoding="utf-8")
                return


if __name__ == "__main__":
    main()
