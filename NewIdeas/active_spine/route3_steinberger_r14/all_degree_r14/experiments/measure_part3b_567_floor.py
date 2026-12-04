#!/usr/bin/env python3
"""20-second Exact Diagnostic:
Measures the TRUE dual floor `t*` of coarse `Part3B` `0`-R2 (`K ~ 1,350`, u-1-ring exact + receiver <= 7)
on genuine pure-{5,6,7} 2-balls (all 11,667 Pure-D configs active!), printing the EXACT dual obstruction if t* > 0!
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
import solve_signed_b2_r14_lp as lp
import sweep_33_word_by_word_lp as sw
import test_pure567_2ball_part3b as tp
import solve_half1_pure567_modeB as h1

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
SCALE = 720720


def main():
    t0 = time.time()
    all_w = tp.enumerate_pure567_words()
    queries = [(idx, d, lk, tp.get_2ring_vars(d, lk)) for idx, (d, lk) in enumerate(all_w)]
    raw_rqs = lp.query_matcher_stage(BANK_OUT_TXT, queries, max_cid=-1, n_threads=6)

    rqs_567 = {}
    for idx, (d, lk) in enumerate(all_w):
        vs = tp.get_2ring_vars(d, lk)
        rqs = [rq for rq in raw_rqs.get(idx, []) if all(5 <= g <= 7 for _, g in rq)]
        for vc in vs:
            rqs.append([(vc, 8)])
            rqs.append([(vc, 9)])
        rqs_567[(d, tuple(lk))] = rqs

    with ProcessPoolExecutor(max_workers=6) as ex:
        alive_res = h1.eval_pure567_parallel(ex, rqs_567, all_w, [], SCALE, q_shift=5 * SCALE)
        alive_w = [(w["d"], w["link"]) for w in alive_res]

        # Test Level 0: ONLY coarse u-1-ring (`sp_u` exact + receiver <= 7) -> K ~ 1,300!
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
        print(f"Level-0 Coarse u-1-ring basis: K={K} schemas, alive={len(alive_w)} ({time.time()-t0:.1f}s)", flush=True)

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
                        du_t, dv_t, j1_t, j3_t = (d, link[i], link[(i - 1) % d], link[(i + 1) % d]) if is_out else (link[i], d, link[(i + 1) % d], link[(i - 1) % d])
                        for k, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                            f = fit(is_out, i, rl)
                            if f is not None and all(lo <= sh_i[vc] <= hi for vc, (lo, hi) in f[1]):
                                row[k] += sgn * f[0]
                shell_rows.append({k: v for k, v in row.items() if abs(v) > 1e-12})
                shell_b0.append(float(6 - d))
                shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
                added += 1
            return added

        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in alive_res])

        for it in range(1, 201):
            t_it = time.time()
            n_sh = len(shell_rows)
            idx_t = K; idx_l1 = K + 1; n_var = 2 * K + 1
            c = np.zeros(n_var); c[idx_t] = 1.0; c[idx_l1:] = 1e-5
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
            bounds = [(-15.0, 15.0)] * K + [(-0.05, 50.0)] + [(0.0, 15.0)] * K
            res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
            assert res.success
            dw = res.x[:K]; t_val = float(res.x[idx_t])
            dual = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)
            dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
            open_w = h1.eval_pure567_parallel(ex, rqs_567, alive_w, drls, SCALE, q_shift=0)
            by_d = Counter(w["d"] for w in open_w)
            top_d = sorted([(float(dual[i]), i) for i in range(n_sh) if dual[i] > 1e-4], reverse=True)
            print(f"  [It {it:3d}] t_LP={t_val:+.6f} | +sch={len(dsc):4d} | OPEN={len(open_w):3d}/{len(alive_w)} by_d={dict(by_d)} | sh={n_sh} dual={len(top_d)} ({time.time()-t_it:.1f}s)", flush=True)
            if len(open_w) == 0:
                print(f"  *** LEVEL-0 COARSE CLOSED ALL PURE-567 2-BALLS (t_LP={t_val:+.6f})!! ***", flush=True)
                break
            added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
            if added == 0 or (t_val > 0.0005 and len(top_d) > 0):
                print(f"  >>> LEVEL-0 DUAL FLOOR: t_LP={t_val:+.6f} (added={added}), top 12 dual shells:", flush=True)
                for wg, idx in top_d[:12]:
                    sm = shell_meta[idx]
                    print(f"      w={wg:.4f} d={sm['d']} {sm['link']}", flush=True)
                if added == 0 or t_val > 0.01:
                    break


if __name__ == "__main__":
    main()
