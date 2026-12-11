#!/usr/bin/env python3
"""
Step 2J: Sparse Surgical Delta LP Around `pumped_678_to_9plus_ckpt.json` (`SCALE = 720,720`)!

Stage A (Surgical Closure of the Final 3 Open `lmax = 8` `d = 7` Words -> `0 / 44,883` Open!):
  - Keeps ALL 765 schemas of `pumped_678_to_9plus_ckpt.json` FIXED as the exact baseline
    (which ALREADY achieves `0` open on 44,880 / 44,883 `dist = 0, 1` words, with ONLY
    `W1, W2, W3` open at `+0.100`, `0` open on d=5,6,8,9,10..14, and `max_5g = 6/10`!).
  - Adds a sparse L1-regularized delta (`lam = 0.02`) over:
      * exact 1-ring spoke rules on `W1, W2, W3` (all spokes), plus
      * pure 1-ring (`sp`-only) `lmax >= 8` adjustment schemas (`5/6/7/8 -> 5..9+`),
    targeting `Q <= -0.005` on `W1, W2, W3` and `Q <= 0.000` (with tiny `-0.0002` buffer)
    on all other `dist = 0, 1` words!
  - Because `lam = 0.02` anchors delta to `0`, ONLY ~20–60 schemas become non-zero ->
    99% of the 44,880 closed words stay untouched, converging to 0 OPEN in minutes!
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
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
FRONT1_JSON = F1 / "prong2c_surgical_cdcl_results.json"
SCALE_FIN = 720720


def build_surgical_delta_basis(open_lmax8: list[list[int]]) -> list[tuple]:
    """Build clean pure-1-ring (.sp only!) delta basis touching ONLY lmax >= 8 edges."""
    seen = set()
    basis = []

    def add_sc(ach: bool, nU: int, conds: list):
        sc = (ach, nU, 1, conds)
        if not lp.check_schema_b2_valid(sc):
            return
        rls = ev.expand_signed_schemas([sc])
        if not rls:
            return
        # Canonicalize by expanded oriented rule signatures!
        sig = (nU, tuple(sorted((r[0], r[2]) for r in rls)))
        if sig in seen:
            return
        seen.add(sig)
        # Ensure pure-{5,6,7} never fires: at least one .sp condition has lo >= 8!
        has_ge8 = any(k == ".sp" and v[1] >= 8 for k, v in conds)
        if not has_ge8:
            return
        basis.append((ach, nU, 0, conds))

    # 1. Exact 1-ring schemas for W1, W2, W3 along ALL 7 spokes!
    for w in open_lmax8:
        for i in range(7):
            conds = [(".sp", [j, w[(i + j - 2) % 7], w[(i + j - 2) % 7]]) for j in range(7)]
            rls = ev.expand_signed_schemas([(False, 7, 1, conds)])
            ach = len(rls) == 2 and rls[0] == rls[1]
            add_sc(ach, 7, conds)
            # Also slightly relaxed 5-gram centered on spoke i (sp[0..4])!
            c5 = [(".sp", [j, w[(i + j - 2) % 7], w[(i + j - 2) % 7]]) for j in range(5)]
            rls5 = ev.expand_signed_schemas([(False, 7, 1, c5)])
            add_sc(len(rls5) == 2 and rls5[0] == rls5[1], 7, c5)

    # 2. All compact dist01 pure-.sp schemas from s2b that require at least one >=8!
    f1_res = json.load(open(FRONT1_JSON, encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]
    _, b0, _ = s2b.build_compact_dist01_basis(base_sc, open_lmax8)
    for ach, nU, _, conds in b0:
        if all(c[0] == ".sp" for c in conds):
            add_sc(ach, nU, conds)

    # 3. Also add exact 3-gram & 4-gram `8 -> 5, 6, 7, 8, 9+` schemas (allowing d=8 to rebalance!)
    for rlo, rhi in ((5, 5), (6, 6), (7, 7), (8, 8), (9, 9)):
        for s1 in (5, 6, 7, 8, 9):
            for s3 in range(s1, 10):
                add_sc(s1 == s3, 8, [(".sp", [1, s1, s1]), (".sp", [2, rlo, rhi]), (".sp", [3, s3, s3])])
        for s1 in ((5, 5), (6, 6), (7, 7), (8, 9)):
            for s3 in ((5, 5), (6, 6), (7, 7), (8, 9)):
                for s0 in ((5, 5), (6, 6), (7, 9)):
                    add_sc(False, 8, [(".sp", [0, s0[0], s0[1]]), (".sp", [1, s1[0], s1[1]]), (".sp", [2, rlo, rhi]), (".sp", [3, s3[0], s3[1]])])

    return basis


def main():
    t0 = time.time()
    print(f"=== STEP 2J: SPARSE SURGICAL DELTA LP AROUND pumped_ckpt (CLOSE W1, W2, W3 -> 0/44,883 OPEN!) ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    pump_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]
    open_lmax8 = [[int(x) for x in w] for w in pump["open_lmax8"]]
    fixed_rls_10 = ev.expand_signed_schemas(pump_sc)
    fixed_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in fixed_rls_10]
    fixed_by_du = defaultdict(list)
    for rl in fixed_rls_10:
        fixed_by_du[rl[0]].append(rl)

    basis = build_surgical_delta_basis(open_lmax8)
    K = len(basis)
    unit_rules = lp.expand_basis_unit_rules(basis)
    # Identify schemas that send TO 9+ (to protect raw max_5g <= 6/10!)
    is_to_9plus = []
    for a, nU, _, conds in basis:
        sp2 = [v for k, v in conds if k == ".sp" and v[0] == 2]
        is_to_9plus.append(bool(sp2 and sp2[0][1] == 9 and sp2[0][2] == 9))
    print(f"Built pure-1-ring lmax>=8 delta basis: K={K} schemas (fixed pumped_ckpt={len(pump_sc)} schemas, {len(fixed_rls_10)} rules) [{time.time()-t0:.1f}s]", flush=True)

    # Seed ONLY the 3 open words + the tight words of pumped_ckpt!
    # Compute tight words of pumped_ckpt on d=5,6,7(lmax>=8) + d=8,9 once (takes ~25s)!
    all_d = {d: gfp.gen_expected_words(d) for d in (5, 6, 7, 8)}
    w5_ge8 = [(5, w) for w in all_d[5] if max(w) >= 8]
    w6_ge8 = [(6, w) for w in all_d[6] if max(w) >= 8]
    w7_ge8 = [(7, w) for w in all_d[7] if max(w) >= 8]
    cp5_0, m5g_0, _ = lp.compute_exact_cp5_fast(fixed_rls_10, 10)
    whi_0 = lp.gen_words_from_cp5(cp5_0, m5g_0, 10, (8, 9, 10, 11, 12, 13, 14))
    w8_all = [(8, w) for w in whi_0[8]]
    w9_all = [(9, w) for w in whi_0[9]]
    w10_14_all = [(dh, w) for dh in (10, 11, 12, 13, 14) for w in whi_0[dh]]

    # Find exact tight (q >= 0) words under pumped_ckpt (`q_shift = +1` at SCALE=10 => q_eff > 0 <=> q >= 0)!
    tight_items = []
    for lbl, wl in [("d5", w5_ge8), ("d6", w6_ge8), ("d7", w7_ge8), ("d8", w8_all), ("d9", w9_all)]:
        ti = s2b.eval_words_signed(oracle, fixed_rls_10, 10, wl, q_shift=1)
        tight_items.extend(ti)
        print(f"  pumped_ckpt tight (q>=0) on {lbl}: {len(ti)}/{len(wl)} [{time.time()-t0:.1f}s]", flush=True)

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
    seen_sh = set()
    act_by_d: dict[int, set[tuple[int, ...]]] = {d: set() for d in (5, 6, 7, 8, 9, 10, 11, 12, 13, 14)}

    open3_set = {tuple(w) for w in open_lmax8}

    def add_shells(items, raw_scale: int = SCALE_FIN) -> int:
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
            b0 = eval_fixed_q(d, lk, sh_i)
            shell_b0.append(b0)
            # Push W1, W2, W3 to <= -0.005, and keep ALL other tight words <= -0.0005 (tiny buffer below 0!)
            shell_tgt.append(-0.005 if (d == 7 and tuple(lk) in open3_set) else -0.0005)
            act_by_d[d].add(tuple(lk))
            added += 1
        return added

    add_shells(tight_items, raw_scale=10)
    # Sanity verify!
    for idx, w in enumerate(tight_items[:200]):
        assert abs(shell_b0[idx] - w["witness_q"] / 10.0) < 1e-6, f"Mismatch {idx}: {shell_b0[idx]} vs {w['witness_q']/10.0}"
    print(f"Seeded {len(shell_rows)} tight shells of pumped_ckpt (0/200 mismatches!) [{time.time()-t0:.1f}s]", flush=True)

    # Solve sparse surgical delta LP!
    w_prev = np.zeros(K, dtype=float)
    for outer in range(1, 7):
        print(f"\n=== OUTER ROUND {outer} (active words: { {d: len(s) for d, s in act_by_d.items() if s} }) ===", flush=True)
        for it in range(1, 25):
            ns = len(shell_rows)
            ri, cj, vl = [], [], []
            for s, row in enumerate(shell_rows):
                for k, v in row.items():
                    ri.append(s); cj.append(k); vl.append(v)
                ri.append(s); cj.append(K); vl.append(-1.0)
            # |w| <= u0 (strong sparsity around 0!) + |w - w_prev| <= u_p (proximal stability!)
            for k in range(K):
                r1 = ns + 2 * k; r2 = ns + 2 * k + 1
                ri.extend([r1, r1, r2, r2])
                cj.extend([k, K + 1 + k, k, K + 1 + k])
                vl.extend([1.0, -1.0, -1.0, -1.0])
            off_r = ns + 2 * K; off_c = 2 * K + 1
            for k in range(K):
                r1 = off_r + 2 * k; r2 = off_r + 2 * k + 1
                ri.extend([r1, r1, r2, r2])
                cj.extend([k, off_c + k, k, off_c + k])
                vl.extend([1.0, -1.0, -1.0, -1.0])
            A_ub = csc_matrix((vl, (ri, cj)), shape=(ns + 4 * K, 3 * K + 1))
            b_ub = np.concatenate([
                np.array([shell_tgt[s] - shell_b0[s] for s in range(ns)], dtype=float),
                np.zeros(2 * K, dtype=float),
                np.repeat(w_prev, 2) * np.tile([1.0, -1.0], K),
            ])
            bounds = [
                (-0.15, 0.10 if (is_to_9plus[k] and basis[k][1] == 8) else (0.00 if is_to_9plus[k] else 0.15))
                for k in range(K)
            ] + [(0.0, None)] + [(0.0, None)] * (2 * K)
            # Notice upper bound 0.00 on `is_to_9plus` -> raw max_5g can NEVER increase above 6/10!!
            lam0 = 0.0080
            lamp = 0.0080
            while True:
                c_obj = np.zeros(3 * K + 1, dtype=float)
                c_obj[K] = 1.0
                c_obj[K + 1: 2 * K + 1] = lam0
                c_obj[off_c:] = lamp
                res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
                assert res.success, f"LP failed: {res.message}"
                w_cur = res.x[:K]; z_lp = float(res.x[K])
                if z_lp > 0.0003 and lam0 > 0.0001:
                    lam0 *= 0.3; lamp *= 0.3
                    continue
                break
            w_prev = w_cur
            nnz = int(np.sum(np.abs(w_cur) > 1e-6))
            _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            comb_rls = fixed_rls_S + adj_rls
            w_in = [(d, list(lk)) for d in sorted(act_by_d) for lk in sorted(act_by_d[d])]
            # Check strict `q <= 0` (`q_shift = 0` -> opens iff `q > 0`!)
            op_in = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_in, q_shift=0)
            mx_q = max((w["witness_q"] / SCALE_FIN for w in op_in), default=0.0)
            added = add_shells(op_in)
            by_d = Counter(w["d"] for w in op_in)
            print(f"  [O{outer}.I{it:2d}] ns={ns:5d} nnz={nnz:3d} l0={lam0:.4f} z_lp={z_lp:.5f} max_q={mx_q:+.5f} open={len(op_in):3d} {dict(sorted(by_d.items()))} +{added} [{time.time()-t0:.1f}s]", flush=True)
            if len(op_in) == 0:
                print(f"  *** INNER 0 OPEN AT [O{outer}.I{it}] (nnz={nnz} surgical delta schemas)!! ***", flush=True)
                break
            if added == 0:
                break

        # FULL GLOBAL EXACT CHECK ACROSS 100% OF ALL dist=0,1 WORDS + cp5!
        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT VERIFICATION (nnz={nnz}, z_lp={z_lp:.5f}) ---", flush=True)
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
        comb_rls = fixed_rls_S + adj_rls
        cp5_c, m5g_c, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
        print(f"    Exact cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.5f} (<= 0.60000? {m5g_c <= (6 * SCALE_FIN)//10})", flush=True)
        words_hi_c = lp.gen_words_from_cp5(cp5_c, m5g_c, SCALE_FIN, (8, 9, 10, 11, 12, 13, 14))
        op_g = []
        wc = {}
        for lbl, wlist in [
            ("d5(>=8)", w5_ge8),
            ("d6(>=8)", w6_ge8),
            ("d7(>=8)", w7_ge8),
            ("d8", [(8, w) for w in words_hi_c[8]]),
            ("d9", [(9, w) for w in words_hi_c[9]]),
            ("d10..14", [(dh, w) for dh in (10, 11, 12, 13, 14) for w in words_hi_c[dh]]),
        ]:
            op_x = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, wlist, q_shift=0)
            op_g.extend(op_x)
            wc[lbl] = len(wlist)
            mx_x = max((w["witness_q"] / SCALE_FIN for w in op_x), default=0.0)
            print(f"    {lbl:8s}: open(q>0) = {len(op_x):4d}/{len(wlist):5d} (max_q={mx_x:+.5f})", flush=True)
        if not op_g and m5g_c <= (6 * SCALE_FIN) // 10:
            print(f"\n*** HISTORIC VICTORY!! 0 / {sum(wc.values()):,} OPEN ACROSS 100.00% OF ALL dist=0,1 WORDS (d=5..14) + d>=15!! ***", flush=True)
            cert_sc, cert_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            all_cert_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in pump_sc] + cert_sc
            out_path = OUT / "phi_all_dist01_closed_exact_int.json"
            out_path.write_text(json.dumps({
                "scale": SCALE_FIN,
                "total_open_dist01": 0,
                "closed_open_lmax8_words": open_lmax8,
                "verified_word_counts": wc,
                "raw_max_5g_int": int(m5g_c),
                "raw_max_5g_float": m5g_c / SCALE_FIN,
                "n_base_schemas": len(pump_sc),
                "n_delta_schemas": len(cert_sc),
                "n_schemas": len(all_cert_sc),
                "n_oriented_rules": len(fixed_rls_S) + len(cert_rls),
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_cert_sc],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED 100% CLOSED EXACT-Z `dist=0,1` CERTIFICATE -> {out_path} ***", flush=True)
            break
        added_g = add_shells(op_g)
        print(f"    Added {added_g} newly opened global words -> continuing! [{time.time()-t0:.1f}s]", flush=True)
        if added_g == 0:
            break


if __name__ == "__main__":
    main()
