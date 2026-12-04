#!/usr/bin/env python3
"""
60-second Exact Generalization Test: Compact Fixed `Part3B` `0`-R2 Basis (`K ~ 4,000`, ZERO exact-tuple overfitting!)
at `SCALE = 720720` (= lcm(1..16) -> exact representation of ALL fractions with denom <= 16, ZERO rounding overflow on T_57/T_inf!).

Answers definitively in < 90s:
  Does `Part3B` `0`-R2 (`valid_rule_pure`) ALONE close ALL pure-{5,6,7} 2-balls (`OPEN -> 0/241`, `t_LP == 0`),
  OR does it hit a genuine positive dual obstruction (`t_LP > 0`)?!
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
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
COMPACT_OUT = OUT_DIR / "half1_compact_pure567_ckpt.json"

SCALE = 720720  # lcm(1..16): exact integer for every fraction with denominator <= 16!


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

    ckpt = json.load(open(PUMP_CKPT, encoding="utf-8"))
    sc10 = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in ckpt["final_schemas"]]
    base_sc = [(a, n, w * (SCALE // 10), c) for a, n, w, c in sc10]
    _, base_rls = lp.build_int_rules_from_weights([(a, n, 1, c) for a, n, _, c in base_sc], [w / float(SCALE) for _, _, w, _ in base_sc], SCALE)
    base_by_du = defaultdict(list)
    for rl in base_rls:
        base_by_du[rl[0]].append(rl)

    with ProcessPoolExecutor(max_workers=6) as ex:
        alive_res = h1.eval_pure567_parallel(ex, rqs_567, all_w, [], SCALE, q_shift=5 * SCALE)
        alive_w = [(w["d"], w["link"]) for w in alive_res]
        open0 = h1.eval_pure567_parallel(ex, rqs_567, alive_w, base_rls, SCALE, q_shift=0)
        print(f"=== COMPACT FIXED Part3B TEST (SCALE={SCALE}): alive={len(alive_w)}/329, OPEN0={len(open0)} ({time.time()-t0:.1f}s) ===", flush=True)

        # Build COMPACT FIXED basis ONLY (coarse + 1-split on receiver + 1-split on hat1/hat4) — ZERO exact-tuple overfitting!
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
                # 1) Coarse pure-{5,6,7} (u full 1-ring + receiver <= 7)
                add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2))
                # 2) Single-slot splits on receiver (hat2, hat3, fan2[fi]) in {5, 6, 7}
                for g in (5, 6, 7):
                    add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (g, g), (5, 7), [(5, 7)] * nf2))
                    add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (g, g), [(5, 7)] * nf2))
                    for fi in range(nf2):
                        tf = [(5, 7)] * nf2; tf[fi] = (g, g)
                        add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), tf))
                    # 3) Single-slot splits on flanking hat1, hat4 (still receiver <= 7!)
                    add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2, hat1=(g, g)))
                    add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2, hat4=(g, g)))

        K = len(basis)
        print(f"Built COMPACT FIXED non-overfitting basis: K={K} schemas ({time.time()-t0:.1f}s)!", flush=True)

        shell_rows, shell_b0, shell_meta, shell_keys = [], [], [], set()

        def eval_full_sh(d, link, sh):
            fit = gfp._make_sym_fitter(d, link)
            qb = (6 - d) * SCALE
            for is_out in (True, False):
                for i in range(d):
                    du_t = d if is_out else link[i]
                    for rl in base_by_du.get(du_t, ()):
                        f = fit(is_out, i, rl)
                        if f is not None and all(lo <= sh[vc] <= hi for vc, (lo, hi) in f[1]):
                            qb += (-f[0] if is_out else f[0])
            row = defaultdict(float)
            for is_out in (True, False):
                sgn = -1.0 if is_out else 1.0
                for i in range(d):
                    du_t, dv_t, j1_t, j3_t = (d, link[i], link[(i - 1) % d], link[(i + 1) % d]) if is_out else (link[i], d, link[(i + 1) % d], link[(i - 1) % d])
                    for k, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                        f = fit(is_out, i, rl)
                        if f is not None and all(lo <= sh[vc] <= hi for vc, (lo, hi) in f[1]):
                            row[k] += sgn * f[0]
            return qb / float(SCALE), {k: v for k, v in row.items() if abs(v) > 1e-12}

        def add_shells(items):
            added = 0
            for d, link, sh in items:
                sh_i = {int(k): int(v) for k, v in sh.items()}
                sk = (d, tuple(link), tuple(sorted(sh_i.items())))
                if sk in shell_keys:
                    continue
                shell_keys.add(sk)
                b0, r = eval_full_sh(d, link, sh_i)
                shell_rows.append(r); shell_b0.append(b0); shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
                added += 1
            return added

        tight0 = h1.eval_pure567_parallel(ex, rqs_567, alive_w, base_rls, SCALE, q_shift=1)
        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in tight0])
        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open0])
        print(f"Seeded {len(shell_rows)} shells ({time.time()-t0:.1f}s)!", flush=True)

        best_open = len(open0)
        best_dsc = []

        for it in range(1, 61):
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
            # Let t go down to -0.02 so we see true optimal t_LP* (negative vs 0 vs positive!)
            bounds = [(-15.0, 15.0)] * K + [(-0.02, 50.0)] + [(0.0, 15.0)] * K
            res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
            assert res.success
            dw = res.x[:K]; dw[np.abs(dw) < 1e-8] = 0.0
            t_val = float(res.x[idx_t])
            dual = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)
            dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
            open_w = h1.eval_pure567_parallel(ex, rqs_567, alive_w, base_rls + drls, SCALE, q_shift=0)
            by_d = Counter(w["d"] for w in open_w)
            mq = max((w["witness_q"] for w in open_w), default=0)
            n_dup = sum(1 for w in open_w if (w["d"], tuple(w["link"]), tuple(sorted(w["witness_shell"].items()))) in shell_keys)
            top_d = sorted([(float(dual[i]), i) for i in range(n_sh) if dual[i] > 1e-4], reverse=True)
            print(
                f"  [It {it:2d}] t_LP={t_val:+.6f} | +sch={len(dsc):4d} | OPEN={len(open_w):3d}/{len(alive_w)} "
                f"by_d={dict(by_d)} mq={mq:6d} dup={n_dup} | sh={n_sh} dual={len(top_d)} ({time.time()-t_it:.1f}s)",
                flush=True,
            )
            if len(open_w) < best_open:
                best_open = len(open_w); best_dsc = dsc
            if len(open_w) == 0:
                print(f"\n*** COMPACT HALF 1 VICTORY!! 0/{len(alive_w)} OPEN, t_LP={t_val:+.6f}, +{len(dsc)} schemas!! ***", flush=True)
                best_open = 0; best_dsc = dsc
                break
            added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
            if added == 0 or t_val > 1e-4:
                print(f"\n=== TRUE DUAL FLOOR HIT: t_LP={t_val:+.6f}, OPEN={len(open_w)}, added={added}! Top 15 dual shells: ===", flush=True)
                for wg, idx in top_d[:15]:
                    sm = shell_meta[idx]
                    print(f"    w={wg:.4f} d={sm['d']} {sm['link']} b0={shell_b0[idx]:+.4f} sh={sm['sh']}", flush=True)
                if added == 0 or t_val > 0.005:
                    break

    COMPACT_OUT.write_text(json.dumps({
        "scale": SCALE, "K": K, "best_open": best_open, "n_delta_schemas": len(best_dsc),
        "delta_schemas": best_dsc,
    }, indent=2), encoding="utf-8")
    print(f"DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
