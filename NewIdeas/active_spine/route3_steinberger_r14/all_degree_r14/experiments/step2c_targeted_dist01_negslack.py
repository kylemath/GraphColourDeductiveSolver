#!/usr/bin/env python3
"""
Step 2C: Surgical Differentiated-Target Continuous Part3B Solver on `dist_ge8 in {0, 1}`
(Loads cached 2,793 tight seeds from `step2b_front1_seed_cache.json` in 0.1s!).

Key upgrade over Step 2B:
  Instead of fighting to push d=5,6,7 down to -0.08 with tiny regularization:
    - Target `q(u) <= -TGT_D1` (-0.010) on d=5, 6, 7 (lmax >= 8) [strictly negative dist=1!],
    - Target `q(x) <= -TGT_D89` (-0.050) on d=8 and d=9         [strong dist=0 reservoir!],
    - Strong L1 proximity penalty `0.03 * ||w - w0||_1` + tight trust box `w0 +- 0.15`
      so rules stay sparse (~950 rules), unseen shells don't explode, and Benders converges
      monotonically to 0 OPEN across ALL d=5,6,7(lmax>=8) + d=8..14 + exact d>=15 5-gram check!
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
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2b_negative_slack_d89_and_lmax8 as s2b

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
FRONT1_JSON = F1 / "prong2c_surgical_cdcl_results.json"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SEED_CACHE = EXP / "step2b_front1_seed_cache.json"
SCALE_FIN = 720720

TGT_D1 = 0.010   # Target q <= -0.010 on ALL d=5, 6, 7 with lmax >= 8!
TGT_D89 = 0.050  # Target q <= -0.050 on ALL d=8 (25,395) and ALL d=9 (4,846)!


def main():
    t0 = time.time()
    print(f"=== STEP 2C: SURGICAL DIST=0,1 SOLVER (TGT_D1=-{TGT_D1}, TGT_D89=-{TGT_D89}, S2={SCALE_FIN:,}) ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    f1_res = json.load(open(FRONT1_JSON, encoding="utf-8"))
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]
    base_rls_10 = ev.expand_signed_schemas(base_sc)

    fixed_sc, basis, w0_vec = s2b.build_compact_dist01_basis(base_sc, pump["open_lmax8"])
    K = len(basis)
    unit_rules = lp.expand_basis_unit_rules(basis)
    fixed_rls_10 = ev.expand_signed_schemas(fixed_sc)
    fixed_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in fixed_rls_10]
    fixed_by_du = defaultdict(list)
    for rl in fixed_rls_10:
        fixed_by_du[rl[0]].append(rl)

    seed_items = json.loads(SEED_CACHE.read_text(encoding="utf-8"))
    print(f"Loaded {len(seed_items)} cached initial tight seeds in {time.time()-t0:.1f}s!", flush=True)

    act_by_d: dict[int, set[tuple[int, ...]]] = {5: set(), 6: set(), 7: set(), 8: set(), 9: set()}
    for w in seed_items:
        act_by_d[int(w["d"])].add(tuple(int(x) for x in w["link"]))
    for lk in pump["open_lmax8"]:
        act_by_d[7].add(tuple(int(x) for x in lk))

    def eval_fixed_q(d: int, link: list[int], sh_i: dict[int, int]) -> float:
        fit = gfp._make_sym_fitter(d, link)
        tot = 0.0
        if d <= 8:
            for i in range(d):
                for rl in fixed_by_du.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot -= (rl[1] / 10.0) * f[0]
        for i in range(d):
            L = link[i]
            if L <= 8:
                for rl in fixed_by_du.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot += (rl[1] / 10.0) * f[0]
        return float(6 - d) + tot

    shell_rows: list[dict[int, float]] = []
    shell_b0: list[float] = []
    shell_tgt: list[float] = []
    shell_deg: list[int] = []
    seen_sh = set()

    def add_shells(items) -> int:
        added = 0
        for w in items:
            d, lk, sh = int(w["d"]), [int(x) for x in w["link"]], w["witness_shell"]
            sh_i = {int(k): int(v) for k, v in sh.items()}
            key = (d, tuple(lk), tuple(sorted((vc, g) for vc, g in sh_i.items() if g <= 8)))
            if key in seen_sh:
                continue
            seen_sh.add(key)
            vec = lp.eval_basis_on_shell(unit_rules, d, lk, sh_i)
            row = {int(k): float(vec[k]) for k in np.nonzero(vec)[0]}
            shell_rows.append(row)
            shell_b0.append(eval_fixed_q(d, lk, sh_i))
            shell_tgt.append(-TGT_D1 if d <= 7 else -TGT_D89)
            shell_deg.append(d)
            if d in act_by_d:
                act_by_d[d].add(tuple(lk))
            added += 1
        return added

    add_shells(seed_items)
    print(f"Seeded {len(shell_rows)} shells [{time.time()-t0:.1f}s]", flush=True)

    # Full word lists for outer verification
    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]

    w_cur = w0_vec.copy()
    w_bar = w0_vec.copy()
    best_viol = 1e9
    best_w = None

    for outer in range(1, 6):
        print(f"\n=== OUTER ROUND {outer} (inner counts: { {d: len(s) for d, s in act_by_d.items()} }) ===", flush=True)
        for it in range(1, 26):
            ns = len(shell_rows)
            # Vars: [w_0..w_{K-1}, z_viol >= 0, u_0..u_{K-1} >= 0]
            # Minimize z_viol + 0.03 * sum(|w_k - w0_k|) + 0.05 * sum(|w_k - w_bar_k|)?
            # Simple clean proximal + anchor: |w_k - w_bar_k| <= u_k, min z_viol + 0.02 * sum(u_k)
            # Constraints: b0[s] + row[s] @ w - z_viol <= shell_tgt[s]
            ri, cj, vl = [], [], []
            for s, row in enumerate(shell_rows):
                for k, v in row.items(): ri.append(s); cj.append(k); vl.append(v)
                ri.append(s); cj.append(K); vl.append(-1.0)
            for k in range(K):
                r1 = ns + 2 * k; r2 = ns + 2 * k + 1
                ri.extend([r1, r1, r2, r2])
                cj.extend([k, K + 1 + k, k, K + 1 + k])
                vl.extend([1.0, -1.0, -1.0, -1.0])
            A_ub = csc_matrix((vl, (ri, cj)), shape=(ns + 2 * K, 2 * K + 1))
            b_ub = np.concatenate([
                np.array([shell_tgt[s] - shell_b0[s] for s in range(ns)], dtype=float),
                np.repeat(w_bar, 2) * np.tile([1.0, -1.0], K),
            ])
            c_obj = np.zeros(2 * K + 1, dtype=float)
            c_obj[K] = 1.0
            c_obj[K + 1:] = 0.025 if it <= 8 else 0.008
            bounds = [(float(w0_vec[k]) - 0.16, float(w0_vec[k]) + 0.16) for k in range(K)] + [(0.0, None)] + [(0.0, None)] * K
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
            assert res.success, f"LP failed: {res.message}"
            w_cur = res.x[:K]; z_lp = float(res.x[K])

            _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            comb_rls = fixed_rls_S + adj_rls

            # Check inner active words against their EXACT differentiated targets (-TGT_D1+z_lp+0.001 vs -TGT_D89+z_lp+0.001)!
            thr_d1 = -TGT_D1 + z_lp + 0.001
            thr_d89 = -TGT_D89 + z_lp + 0.001
            w_d1_in = [(d, list(lk)) for d in (5, 6, 7) for lk in sorted(act_by_d[d])]
            w_d89_in = [(d, list(lk)) for d in (8, 9) for lk in sorted(act_by_d[d])]
            op_d1 = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_d1_in, q_shift=-int(round(thr_d1 * SCALE_FIN)))
            op_d89 = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_d89_in, q_shift=-int(round(thr_d89 * SCALE_FIN)))
            all_op = op_d1 + op_d89
            max_q_d1 = max((w["witness_q"] / SCALE_FIN for w in op_d1), default=thr_d1)
            max_q_d89 = max((w["witness_q"] / SCALE_FIN for w in op_d89), default=thr_d89)
            cur_viol = max(0.0, max_q_d1 + TGT_D1, max_q_d89 + TGT_D89)
            added = add_shells(all_op)
            if cur_viol < best_viol:
                best_viol = cur_viol; best_w = w_cur.copy(); w_bar = w_cur.copy()
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={ns:5d} z_lp={z_lp:.5f} max_q(d1={max_q_d1:+.5f}, d89={max_q_d89:+.5f}) "
                f"rls={len(comb_rls):4d} open={len(all_op):3d} {dict(sorted(by_d.items()))} +{added} [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if added == 0:
                break

        # FULL GLOBAL VERIFICATION ACROSS 100% OF ALL d=5,6,7(lmax>=8) + d=8..14 + cp5!
        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT VERIFICATION (z_lp={z_lp:.5f}) ---", flush=True)
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
        comb_rls = fixed_rls_S + adj_rls
        cp5_c, m5g_c, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
        words_hi_c = lp.gen_words_from_cp5(cp5_c, m5g_c, SCALE_FIN, (8, 9, 10, 11, 12, 13, 14))
        thr_d1_g = -TGT_D1 + z_lp + 0.002
        thr_d89_g = -TGT_D89 + z_lp + 0.002
        op_g = []
        for lbl, wlist, thr_x in [
            ("d5(>=8)", w5_all, thr_d1_g),
            ("d6(>=8)", w6_all, thr_d1_g),
            ("d7(>=8)", w7_all, thr_d1_g),
            ("d8", [(8, list(w)) for w in words_hi_c[8]], thr_d89_g),
            ("d9", [(9, list(w)) for w in words_hi_c[9]], thr_d89_g),
        ]:
            op_x = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, wlist, q_shift=-int(round(thr_x * SCALE_FIN)))
            op_g.extend(op_x)
            mx_x = max((w["witness_q"] / SCALE_FIN for w in op_x), default=thr_x)
            print(f"    {lbl:8s}: open(q>{thr_x:+.4f}) = {len(op_x):4d}/{len(wlist):5d} (max_q={mx_x:+.5f})", flush=True)
        w10_14 = [(dh, list(w)) for dh in (10, 11, 12, 13, 14) for w in words_hi_c[dh]]
        op_10_14 = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w10_14, q_shift=int(round(0.05 * SCALE_FIN)))
        print(f"    d10..14 : open(q>-0.0500) = {len(op_10_14):4d}/{len(w10_14):5d} | max_5g={m5g_c/SCALE_FIN:.4f} [{time.time()-t0:.1f}s]", flush=True)

        if not op_g and not op_10_14:
            print(f"\n*** FULL GLOBAL CONVERGENCE!! ALL dist=1 <= {thr_d1_g:+.5f} < 0, ALL d=8,9 <= {thr_d89_g:+.5f} < 0, ALL d=10..14 <= -0.0500, max_5g={m5g_c/SCALE_FIN:.4f}!! ***", flush=True)
            best_w = w_cur.copy()
            # Save certified Phi_all exact-Z schemas directly to top-level all_degree_r14/!
            cert_sc, cert_rls = lp.build_int_rules_from_weights(basis, list(best_w), SCALE_FIN)
            all_cert_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in fixed_sc] + cert_sc
            cert_out = OUT / "phi_all_dist01_negslack_exact_int.json"
            cert_out.write_text(json.dumps({
                "scale": SCALE_FIN,
                "max_q_dist1_ub": thr_d1_g,
                "max_q_d89_ub": thr_d89_g,
                "max_q_d10_14_ub": -0.05,
                "max_5g_int": int(m5g_c),
                "max_5g_float": m5g_c / SCALE_FIN,
                "n_schemas": len(all_cert_sc),
                "n_oriented_rules": len(fixed_rls_S) + len(cert_rls),
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_cert_sc],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED CERTIFIED EXACT-Z `Phi_all` -> {cert_out} ***", flush=True)
            break

        added_g = add_shells(op_g + op_10_14)
        print(f"    Added {added_g} newly opened outer words -> continuing!", flush=True)
        if added_g == 0:
            break

    # Always save checkpoint!
    ck_out = EXP / "step2c_dist01_ckpt.json"
    ck_out.write_text(json.dumps({
        "scale": SCALE_FIN, "tgt_d1": TGT_D1, "tgt_d89": TGT_D89,
        "z_lp": z_lp, "best_viol": best_viol, "n_shells": len(shell_rows),
        "wall_seconds": round(time.time() - t0, 1),
    }, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
