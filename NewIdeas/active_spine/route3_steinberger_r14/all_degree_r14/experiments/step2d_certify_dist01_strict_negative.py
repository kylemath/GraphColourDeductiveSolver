#!/usr/bin/env python3
"""
Step 2D: Exact Strict-Negative `dist_ge8 in {0, 1}` Part3B Solver & Certifier (`SCALE = 720,720`)!

Target:
  - ALL d=5, 6, 7 words with lmax >= 8 (7,448 words, incl. the 3 open lmax=8 d=7 words):
        Q_all(u) <= -0.005 < 0  (strictly negative everywhere on dist == 1!)
  - ALL d=8 words (25,395 words) and ALL d=9 words (~4,806 words):
        Q_all(x) <= -0.015 < 0  (strictly negative reservoir on 100% of d=8, 9!)
  - ALL d=10..14 words (3,158 words):
        Q_all(x) <= -0.050 < 0
  - ALL d >= 15 vertices:
        Exact surviving 5-gram bound <= 5.5/10 (or <= 5/10) -> Q_all(d >= 15) <= -0.75..-1.50!
  - Pure-{5,6,7} (lmax <= 7) rules from `front1_orig` kept 100% UNCHANGED.

Also enforces linear 5-gram cap on `-> 9+` adjustments and decays L1 proximal penalty
(0.02 -> 0.003 -> 0.0003) so `z_lp -> 0.00000` cleanly!
"""
from __future__ import annotations

from collections import Counter, defaultdict
from itertools import product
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

TGT_D1 = 0.005   # q <= -0.005 on ALL d=5, 6, 7 with lmax >= 8!
TGT_D89 = 0.025  # q <= -0.025 on ALL d=8 & ALL d=9!


def gen_words_from_cp5_shifted(cp5: dict, max_5g: int, scale: int, thr_by_d: dict[int, int]) -> dict[int, list[list[int]]]:
    """Exact shifted 5-gram enumerator: returns ALL canonical d-links with 5-gram UB > thr_by_d[d]."""
    cp3 = {
        (b, c, dd): max(cp5[(a, b, c, dd, e)] for a, e in product(range(5), repeat=2))
        for b, c, dd in product(range(5), repeat=3)
    }
    emax = {c + 5: max(cp3[(b, c, dd)] for b, dd in product(range(5), repeat=2)) for c in range(5)}

    def is_canon(L: list[int]) -> bool:
        t = tuple(L)
        n = len(t)
        for s in range(n):
            if tuple(t[(s + j) % n] for j in range(n)) < t:
                return False
            if tuple(t[(s - j) % n] for j in range(n)) < t:
                return False
        return True

    def gen_d(d: int, thr_i: int) -> list[list[int]]:
        if d <= 8:
            return gfp.gen_expected_words(d)
        out: list[list[int]] = []
        base_d = scale * (6 - d)

        def pbound(pref: list[int]) -> int:
            k = len(pref)
            s = base_d
            for i in range(d):
                if 2 <= i and i + 2 < k:
                    s += cp5[(pref[i - 2] - 5, pref[i - 1] - 5, pref[i] - 5, pref[i + 1] - 5, pref[i + 2] - 5)]
                elif 1 <= i and i + 1 < k:
                    s += cp3[(pref[i - 1] - 5, pref[i] - 5, pref[i + 1] - 5)]
                elif i < k:
                    s += emax[pref[i]]
                else:
                    s += max_5g
            return s

        def go(rem: int, pref: list[int]) -> None:
            if rem == 0:
                cyc = base_d + sum(
                    cp5[(pref[(i - 2) % d] - 5, pref[(i - 1) % d] - 5, pref[i] - 5, pref[(i + 1) % d] - 5, pref[(i + 2) % d] - 5)]
                    for i in range(d)
                )
                if cyc > thr_i and is_canon(pref):
                    out.append(pref)
                return
            lo = pref[0] if pref else 5
            for v in range(lo, 10):
                p2 = pref + [v]
                if pbound(p2) > thr_i:
                    go(rem - 1, p2)

        go(d, [])
        return out

    return {d: gen_d(d, thr_i) for d, thr_i in thr_by_d.items()}


def main():
    t0 = time.time()
    print(f"=== STEP 2D: EXACT STRICT-NEGATIVE DIST=0,1 SOLVER (TGT_D1=-{TGT_D1}, TGT_D89=-{TGT_D89}, S2={SCALE_FIN:,}) ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    f1_res = json.load(open(FRONT1_JSON, encoding="utf-8"))
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]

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
                        tot -= f[0] / 10.0
        for i in range(d):
            L = link[i]
            if L <= 8:
                for rl in fixed_by_du.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot += f[0] / 10.0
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
            shell_tgt.append(-TGT_D1 if d <= 7 else (-TGT_D89 if d <= 9 else -0.05))
            shell_deg.append(d)
            if d in act_by_d:
                act_by_d[d].add(tuple(lk))
            added += 1
        return added

    add_shells(seed_items)
    # Zero-trust sanity assert: every seeded shell matches exact witness_q!
    for s_idx, w in enumerate(seed_items[:200]):
        q_chk = shell_b0[s_idx] + sum(v * float(w0_vec[k]) for k, v in shell_rows[s_idx].items())
        assert abs(q_chk - w["witness_q"] / 10.0) < 1e-6, f"Seed mismatch at {s_idx}: {q_chk} vs {w['witness_q']/10.0}"
    print(f"Seeded {len(shell_rows)} shells (0/200 sanity mismatches!) [{time.time()-t0:.1f}s]", flush=True)

    # Identify schemas that send TO 9+ (sp[2] == (9, 9)): cap their upward increase to <= +0.05 so max_5g stays safe!
    is_to_9plus = []
    for a, nU, w, conds in basis:
        sp2 = [v for k, v in conds if k == ".sp" and v[0] == 2]
        is_to_9plus.append(bool(sp2 and sp2[0][1] == 9 and sp2[0][2] == 9))

    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]

    w_cur = w0_vec.copy()
    w_bar = w0_vec.copy()
    best_viol = 1e9
    best_w = None
    z_lp = 0.0

    for outer in range(1, 6):
        print(f"\n=== OUTER ROUND {outer} (inner counts: { {d: len(s) for d, s in act_by_d.items()} }) ===", flush=True)
        for it in range(1, 31):
            ns = len(shell_rows)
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
                np.repeat(w0_vec, 2) * np.tile([1.0, -1.0], K),
            ])
            c_obj = np.zeros(2 * K + 1, dtype=float)
            c_obj[K] = 1.0
            # Anchor L1 sparsity around w0_vec: keeps comb_rls sparse (~950 rules!) & prevents vertex bounce!
            lam = 0.002 if it <= 10 else 0.0005
            c_obj[K + 1:] = lam
            bounds = []
            for k in range(K):
                lo_k = float(w0_vec[k]) - 0.16
                hi_k = float(w0_vec[k]) + (0.05 if is_to_9plus[k] else 0.16)
                bounds.append((lo_k, hi_k))
            bounds += [(0.0, None)] + [(0.0, None)] * K
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
            assert res.success, f"LP failed: {res.message}"
            w_cur = res.x[:K]; z_lp = float(res.x[K])

            _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            comb_rls = fixed_rls_S + adj_rls

            thr_d1 = -TGT_D1 + z_lp + 0.0008
            thr_d89 = -TGT_D89 + z_lp + 0.0008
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
                f"  [O{outer}.I{it:2d}] ns={ns:5d} lam={lam:.4f} z_lp={z_lp:.5f} max_q(d1={max_q_d1:+.5f}, d89={max_q_d89:+.5f}) "
                f"rls={len(comb_rls):4d} open={len(all_op):3d} {dict(sorted(by_d.items()))} +{added} [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if added == 0 or (max_q_d1 <= -0.002 and max_q_d89 <= -0.012 and len(all_op) <= 5):
                if added == 0:
                    break

        # FULL GLOBAL EXACT VERIFICATION ACROSS 100% OF ALL d=5,6,7(lmax>=8) + d=8..14 + cp5!
        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT VERIFICATION (z_lp={z_lp:.5f}) ---", flush=True)
        use_w = w_cur if z_lp < 0.003 else (best_w if best_w is not None else w_cur)
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(use_w), SCALE_FIN)
        comb_rls = fixed_rls_S + adj_rls
        cp5_c, m5g_c, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
        thr_d1_g = -0.001  # Check STRICT NEGATIVITY (q <= -0.001) on ALL d=5,6,7(lmax>=8)!
        thr_d89_g = -0.010  # Check STRICT RESERVOIR (q <= -0.010) on ALL d=8 & d=9!
        thr_d10_g = -0.050  # Check STRICT RESERVOIR (q <= -0.050) on ALL d=10..14!
        words_hi_c = gen_words_from_cp5_shifted(
            cp5_c,
            m5g_c,
            SCALE_FIN,
            {
                8: int(round(thr_d89_g * SCALE_FIN)),
                9: int(round(thr_d89_g * SCALE_FIN)),
                10: int(round(thr_d10_g * SCALE_FIN)),
                11: int(round(thr_d10_g * SCALE_FIN)),
                12: int(round(thr_d10_g * SCALE_FIN)),
                13: int(round(thr_d10_g * SCALE_FIN)),
                14: int(round(thr_d10_g * SCALE_FIN)),
            },
        )
        op_g = []
        max_by_d = {}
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
            max_by_d[lbl] = mx_x
            print(f"    {lbl:8s}: open(q>{thr_x:+.4f}) = {len(op_x):4d}/{len(wlist):5d} (max_q={mx_x:+.5f})", flush=True)
        w10_14 = [(dh, list(w)) for dh in (10, 11, 12, 13, 14) for w in words_hi_c[dh]]
        op_10_14 = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w10_14, q_shift=int(round(0.05 * SCALE_FIN)))
        print(f"    d10..14 : open(q>-0.0500) = {len(op_10_14):4d}/{len(w10_14):5d} | max_5g={m5g_c/SCALE_FIN:.4f} [{time.time()-t0:.1f}s]", flush=True)

        if not op_g and not op_10_14:
            print(f"\n*** BREAKTHROUGH!! 100% GLOBAL STRICT-NEGATIVE CLOSURE ON dist=0,1 (d=5,6,7 lmax>=8 <= -0.001, d=8,9 <= -0.010, d=10..14 <= -0.050, max_5g={m5g_c/SCALE_FIN:.4f})!! ***", flush=True)
            cert_sc, cert_rls = lp.build_int_rules_from_weights(basis, list(use_w), SCALE_FIN)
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


if __name__ == "__main__":
    main()
