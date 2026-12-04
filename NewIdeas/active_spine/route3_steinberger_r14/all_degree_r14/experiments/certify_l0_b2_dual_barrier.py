#!/usr/bin/env python3
"""
Step 2: Exact Unregularized Minimax Benders + Rational Farkas Certification
of the Pure-B2 `L0_spu` (1-ring-around-u, K = 1,523) Dual Barrier on `{5, 6, 7}`!

Invokes Track 1's `diagnose_b2_dual_barrier.py` directly on the exact integer
matrix `A` and Euler charges `c(s) = 6 - d(s)` (ZERO regularization, ZERO dust
shift, ZERO floating-point tolerance in the final certificate), producing a
Caratheodory-minimal integer Farkas witness `n >= 0` with:
    A^T n == 0,   1^T n == N,   c^T n == P > 0   ==>   t*_{L0} >= P / N > 0.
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
import solve_pure567_maxmargin_prox as mmp
import diagnose_b2_dual_barrier as diag

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
OUT_JSON = OUT_DIR / "l0_b2_farkas_certificate.json"
SCALE = 720720


def main():
    t0 = time.time()
    print("=== STEP 2: EXACT RATIONAL FARKAS CERTIFICATION OF PURE-B2 L0_spu ===", flush=True)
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

    with ProcessPoolExecutor(max_workers=4) as ex:
        # Determine alive words (any surviving pure-{5,6,7} 2-ball exists under q_shift = +5*SCALE)
        alive_res = mmp.eval_pure567_signed(ex, rqs_567, all_w, [], SCALE, q_shift=5 * SCALE)
        alive_w = [(w["d"], w["link"]) for w in alive_res]
        word_to_id = {(d, tuple(lk)): wi for wi, (d, lk) in enumerate(alive_w)}
        print(f"Pure-{{5,6,7}} alive words: {len(alive_w)} ({time.time()-t0:.1f}s)", flush=True)

        # Build pure L0_spu basis (1-ring-around-u exact integer schemas, K = 1,523)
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
        print(f"Built pure L0_spu basis: K={K} exact integer dart-orbit schemas", flush=True)

        shell_rows: list[dict[int, int]] = []
        shell_c: list[int] = []
        shell_wids: list[int] = []
        shell_meta: list[tuple[int, tuple[int, ...], dict[int, int]]] = []
        shell_keys = set()

        def build_int_row(d: int, link: list[int], sh_i: dict[int, int]) -> dict[int, int]:
            fit = gfp._make_sym_fitter(d, link)
            row = defaultdict(int)
            for is_out in (True, False):
                sgn = -1 if is_out else 1
                for i in range(d):
                    du_t, dv_t, j1_t, j3_t = (
                        (d, link[i], link[(i - 1) % d], link[(i + 1) % d])
                        if is_out
                        else (link[i], d, link[(i + 1) % d], link[(i - 1) % d])
                    )
                    for k, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                        f = fit(is_out, i, rl)
                        if f is not None and all(lo <= sh_i[vc] <= hi for vc, (lo, hi) in f[1]):
                            row[k] += sgn * int(f[0])
            return {k: v for k, v in row.items() if v != 0}

        def add_shells(items) -> int:
            added = 0
            for d, link, sh in items:
                sh_i = {int(k): int(v) for k, v in sh.items()}
                sk = (d, tuple(link), tuple(sorted(sh_i.items())))
                if sk in shell_keys:
                    continue
                shell_keys.add(sk)
                shell_rows.append(build_int_row(d, link, sh_i))
                shell_c.append(6 - d)
                shell_wids.append(word_to_id[(d, tuple(link))])
                shell_meta.append((d, tuple(link), sh_i))
                added += 1
            return added

        # Seed from initial alive_res (all 241 words at x=0)
        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in alive_res])
        print(f"Seeded {len(shell_rows)} initial shells (1 per alive word)", flush=True)

        # Fast minimax Benders with tiny L1 sparsity tie-breaker ONLY for fast B&B cut-generation;
        # the actual barrier check & diagnose_b2_dual_barrier are 100% UNREGULARIZED & UNBOUNDED!
        x_cur = np.zeros(K, dtype=float)
        t_cur = 0.0
        for it in range(1, 151):
            ns = len(shell_rows)
            # Vars: [x_0..x_{K-1}, t, u_0..u_{K-1}] with -u_k <= x_k <= u_k, min t + 1e-4 * sum(u_k)
            ri, cj, vl = [], [], []
            for s, row in enumerate(shell_rows):
                for k, v in row.items():
                    ri.append(s); cj.append(k); vl.append(float(v))
                ri.append(s); cj.append(K); vl.append(-1.0)
            for k in range(K):
                r1 = ns + 2 * k; r2 = ns + 2 * k + 1
                ri.extend([r1, r1, r2, r2])
                cj.extend([k, K + 1 + k, k, K + 1 + k])
                vl.extend([1.0, -1.0, -1.0, -1.0])
            A_ub = csc_matrix((vl, (ri, cj)), shape=(ns + 2 * K, 2 * K + 1))
            b_ub = np.concatenate([np.array([-float(c) for c in shell_c], dtype=float), np.zeros(2 * K, dtype=float)])
            c_obj = np.zeros(2 * K + 1, dtype=float)
            c_obj[K] = 1.0
            c_obj[K + 1:] = 1e-4
            bounds = [(-0.5, 0.5)] * K + [(0.0, None)] + [(0.0, None)] * K
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
            assert res.success, f"LP failed at it {it}: {res.message}"
            x_cur = res.x[:K]
            t_cur = float(res.x[K])

            # Check if 100% UNBOUNDED, UNREGULARIZED LP ALREADY has positive t* > 1e-4!
            if t_cur > 1e-4:
                ri_u, cj_u, vl_u = [], [], []
                for s, row in enumerate(shell_rows):
                    for k, v in row.items():
                        ri_u.append(s); cj_u.append(k); vl_u.append(float(v))
                    ri_u.append(s); cj_u.append(K); vl_u.append(-1.0)
                A_u = csc_matrix((vl_u, (ri_u, cj_u)), shape=(ns, K + 1))
                b_u = np.array([-float(c) for c in shell_c], dtype=float)
                c_u = np.zeros(K + 1, dtype=float); c_u[K] = 1.0
                res_unb = linprog(
                    c_u, A_ub=A_u, b_ub=b_u,
                    bounds=[(None, None)] * (K + 1),
                    method="highs-ds",
                    options={"presolve": False, "dual_feasibility_tolerance": 1e-12, "primal_feasibility_tolerance": 1e-12},
                )
                t_unb = float(res_unb.x[K]) if res_unb.success else -1.0
                print(f"  [It {it:3d}] ns={ns:5d}, t_box={t_cur:+.6f}, t_UNBOUNDED={t_unb:+.6f} ({time.time()-t0:.1f}s)", flush=True)
                if t_unb > 1e-4:
                    print(f"  >>> POSITIVE UNBOUNDED DUAL BARRIER DETECTED AT It {it} (t_unb={t_unb:+.6f})! Running exact Farkas certifier...", flush=True)
                    break

            # Fast exact oracle cut generation: find shells with q > t_cur + 50/SCALE
            _, rls_cur = lp.build_int_rules_from_weights(basis, list(x_cur), SCALE)
            shift_int = -int(round(t_cur * SCALE)) - 50
            open_w = mmp.eval_pure567_signed(ex, rqs_567, alive_w, rls_cur, SCALE, q_shift=shift_int)
            added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
            max_q = max((w["witness_q"] / SCALE for w in open_w), default=t_cur)
            if it <= 10 or it % 5 == 0 or added == 0:
                print(
                    f"  [It {it:3d}] ns={ns:5d}, t_box={t_cur:+.6f}, nnz_rls={len(rls_cur):4d}, open={len(open_w):3d}, "
                    f"max_q={max_q:+.6f}, +{added} ({time.time()-t0:.1f}s)",
                    flush=True,
                )
            if added == 0:
                break

    # Now invoke Track 1's exact unregularized rational Farkas certifier!
    print(f"\nInvoking diagnose_b2_dual_barrier on ns={len(shell_rows)}, K={K}...", flush=True)
    tc = time.time()
    cert = diag.diagnose_b2_dual_barrier(
        euler_charges=shell_c,
        A=shell_rows,
        word_ids=shell_wids,
        tol=1e-8,
    )
    print(f"diagnose_b2_dual_barrier finished in {time.time()-tc:.2f}s!", flush=True)
    print(f"  status            = {cert.status}", flush=True)
    print(f"  lp_float_opt      = {cert.lp_float_opt:.10f}", flush=True)
    print(f"  exact_bound       = {cert.exact_bound} ({float(cert.exact_bound):.10f})", flush=True)
    print(f"  num_shells        = {cert.num_shells}", flush=True)
    print(f"  num_dart_orbits   = {cert.num_dart_orbits}", flush=True)
    print(f"  num_tight_shells  = {cert.num_tight_shells}", flush=True)
    print(f"  num_tight_words   = {cert.num_tight_words}", flush=True)

    payload = {
        "basis": "pure_L0_spu_1ring_around_u",
        "status": cert.status,
        "lp_float_opt": cert.lp_float_opt,
        "exact_bound_str": str(cert.exact_bound),
        "exact_bound_float": float(cert.exact_bound),
        "num_shells": cert.num_shells,
        "num_dart_orbits": cert.num_dart_orbits,
        "num_tight_shells": cert.num_tight_shells,
        "num_tight_words": cert.num_tight_words,
        "wall_seconds": round(time.time() - t0, 2),
    }

    if cert.status == "POSITIVE_DUAL_BARRIER":
        assert cert.dual_int_weights is not None
        print(f"  Farkas support    = {len(cert.dual_int_weights)} shells (Caratheodory-minimal!)", flush=True)
        print(f"  dual_numerator_P  = {cert.dual_numerator_P}", flush=True)
        print(f"  dual_denominator_N= {cert.dual_denominator_N}", flush=True)
        # Breakdown by center degree and word!
        by_deg = Counter()
        by_word = Counter()
        support_details = []
        for s_idx, wt in sorted(cert.dual_int_weights.items(), key=lambda kv: -kv[1]):
            d, lk, sh_i = shell_meta[s_idx]
            by_deg[d] += wt
            by_word[(d, lk)] += wt
            support_details.append({
                "shell_idx": int(s_idx),
                "weight": int(wt),
                "d": int(d),
                "link": list(lk),
                "euler_charge": int(6 - d),
                "shell_2ring": {str(k): int(v) for k, v in sorted(sh_i.items())},
            })
        print(f"  Degree mass (int) = {dict(sorted(by_deg.items()))}", flush=True)
        print(f"  Degree fractions  = { {d: round(w / cert.dual_denominator_N, 6) for d, w in sorted(by_deg.items())} }", flush=True)
        print("  Top words in Farkas witness:", flush=True)
        for (d, lk), wt in by_word.most_common(12):
            print(f"    d={d} {list(lk)}: {wt}/{cert.dual_denominator_N} ({100.0*wt/cert.dual_denominator_N:.2f}%)", flush=True)

        # Independent zero-trust re-verification of A^T n == 0 and c^T n == P > 0!
        N_chk = sum(cert.dual_int_weights.values())
        P_chk = sum(wt * shell_c[s] for s, wt in cert.dual_int_weights.items())
        assert N_chk == cert.dual_denominator_N and P_chk == cert.dual_numerator_P and P_chk > 0
        for k in range(K):
            bal = sum(wt * shell_rows[s].get(k, 0) for s, wt in cert.dual_int_weights.items())
            assert bal == 0, f"Column {k} balance mismatch: {bal}"
        print("  INDEPENDENT EXACT-Z FARKAS CHECK PASSED: A^T n == 0 (all 1,523 cols), c^T n == P > 0!", flush=True)

        payload.update({
            "dual_numerator_P": int(cert.dual_numerator_P),
            "dual_denominator_N": int(cert.dual_denominator_N),
            "farkas_support_size": len(cert.dual_int_weights),
            "degree_mass_int": {str(d): int(w) for d, w in sorted(by_deg.items())},
            "top_words": [
                {"d": int(d), "link": list(lk), "weight": int(wt), "pct": round(100.0 * wt / cert.dual_denominator_N, 3)}
                for (d, lk), wt in by_word.most_common(20)
            ],
            "support_details": support_details,
        })

    OUT_JSON.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"Saved {OUT_JSON} ({time.time()-t0:.1f}s)!", flush=True)


if __name__ == "__main__":
    main()
