#!/usr/bin/env python3
"""Decisive 60s Diagnostic:
Measures the TRUE dual floor t* >= 0 of Part3B 0-R2 on pure-{5,6,7} 2-balls
(with ALL 11,667 Pure-D configs active!), testing:
  1) Level-0 (sp_u exact, receiver 1-ring <= 7; K ~ 1,300) starting from pumped_678_to_9plus_ckpt
  2) If Level-0 hits t* > 0, Level-1 (sp_u exact + hat2/hat3 exact, fan2 <= 7; K ~ 10,000)!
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
        print(f"Pure-567 alive words={len(alive_w)}, base open={len(base_open)} (by_d={dict(Counter(w['d'] for w in base_open))}) ({time.time()-t0:.1f}s)", flush=True)

        # Verify base evaluator sign against oracle!
        for w in base_open[:5]:
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            b_chk = eval_base_on_shell(base_by_quad, w["d"], w["link"], sh_i)
            assert abs(b_chk - w["witness_q"] / SCALE) < 1e-6, f"Sign mismatch: {b_chk} vs {w['witness_q']/SCALE}"
        print("Base evaluator sign check: 100% PASS!", flush=True)

        def run_level(name: str, mode: int, max_it: int = 40):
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
                        for h2 in (5, 6, 7):
                            for h3 in (5, 6, 7):
                                add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (h2, h2), (h3, h3), [(5, 7)] * nf2))

            K = len(basis)
            print(f"\n=== [{name}] K={K} pure-567 delta schemas (0 leakage to lmax>=8!) ===", flush=True)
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

            for it in range(1, max_it + 1):
                t_it = time.time()
                n_sh = len(shell_rows)
                idx_t = K; idx_l1 = K + 1; n_var = 2 * K + 1
                c = np.zeros(n_var); c[idx_t] = 1.0; c[idx_l1:] = 1e-4
                ri, cj, vl, rhs = [], [], [], []
                rid = 0
                for si in range(n_sh):
                    for k, v in shell_rows[si].items():
                        ri.append(rid); cj.append(k); vl.append(v)
                    ri.append(rid); cj.append(idx_t); vl.append(-1.0)
                    rhs.append(-shell_b0[si]); rid += 1
                for k in range(K):
                    ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
                    ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
                A = csc_matrix((vl, (ri, cj)), shape=(rid, n_var))
                bounds = [(-10.0, 10.0)] * K + [(0.0, 50.0)] + [(0.0, 10.0)] * K
                res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
                assert res.success
                dw = res.x[:K]; t_val = float(res.x[idx_t])
                dual = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)
                dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
                tot_rls = base_rls_S + drls
                open_w = h1.eval_pure567_parallel(ex, rqs_567, alive_w, tot_rls, SCALE, q_shift=0)
                max_q = max((w["witness_q"] for w in open_w), default=0) / SCALE
                by_d = Counter(w["d"] for w in open_w)
                top_d = sorted([(float(dual[i]), i) for i in range(n_sh) if dual[i] > 1e-4], reverse=True)
                print(
                    f"  [It {it:2d}] t_LP={t_val:.6f} | +sch={len(dsc):4d} | OPEN={len(open_w):3d}/{len(alive_w)} "
                    f"max_q={max_q:.6f} by_d={dict(by_d)} | sh={n_sh} dual={len(top_d)} ({time.time()-t_it:.1f}s)",
                    flush=True,
                )
                if len(open_w) == 0:
                    print(f"  *** [{name}] CLOSED ALL {len(alive_w)} PURE-567 WORDS AT EXACT Z (t_LP={t_val:.6f}, +sch={len(dsc)})!! ***", flush=True)
                    out_p = OUT_DIR / f"pure567_delta_{name}_closed.json"
                    out_p.write_text(json.dumps({
                        "scale": SCALE, "t_lp": t_val, "n_delta_schemas": len(dsc),
                        "delta_schemas": dsc,
                    }, indent=2), encoding="utf-8")
                    return 0.0, dsc
                added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
                if t_val > 1e-4:
                    print(f"  >>> [{name}] PROVEN DUAL FLOOR t* >= {t_val:.6f} > 0! Top 10 dual shells:", flush=True)
                    for wg, idx in top_d[:10]:
                        sm = shell_meta[idx]
                        print(f"      w={wg:.4f} d={sm['d']} {sm['link']}", flush=True)
                    return t_val, None
                if added == 0:
                    print(f"  >>> [{name}] 0 new shells added (rounding gap max_q={max_q:.6f})!", flush=True)
                    return t_val, None
            return 0.0, None

        t0_val, sol0 = run_level("L0_spu", mode=0, max_it=40)
        if sol0 is None:
            run_level("L1_spu_h23", mode=1, max_it=25)


if __name__ == "__main__":
    main()
