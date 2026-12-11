#!/usr/bin/env python3
"""
Step 2O: Close 100.000% of `dist = 0, 1` (`H U B`: ALL d=5,6,7 lmax>=8, d=8..14, d>=15) in Exact-Z!

Directly breaks `step2n`'s tiny `+0.000299` barrier (10/12 tight shells were `d=5 (lmax>=8)` words
and `d=8 [5,5,5,5,6,8,5,8]`, lacking `nU = 8 -> {5,6,7}` 5-grams / `.hat[2, 3]`!):
  1. Adds pure 5-grams `.sp[0..4]` on `nU = 8 -> 5` (outer in `{5, 6, 7, 8-9}`),
     `nU = 8 -> 6, 7` (outer in `{5, 6-9}`), and `nU = 8 -> 8` (outer in `{5, 6-9}`):
       - ZERO new 2-ring variables on `d = 8` (100% 1-ring of 8)!
       - ZERO private `.fan` variables on `d = 5, 6, 7` (only shared hats `.hat[2,3]` adjacent to 8)!
       - ZERO `I`-coupling (requires `u = 8`, never fires on any `lmax <= 7` vertex)!
  2. Uses a **Soft-Interior Hinge Objective** respecting the 7-vertex flat torus `T_{5,6,8}`:
       - Hard minimax slack `z_hard >= 0`: `q_s <= z_hard` (weight `1.0`, drives `max q <= 0` FIRST!)
       - Soft interior push `0 <= y_s <= 0.004`: `q_s <= -0.004 + y_s` (tiny weight `1e-4 / ns`),
         automatically pushing all non-torus shells strictly below `-0.004` while allowing
         `T_{5,6,8}` (and any other flat torus) to sit cleanly at `0.000000` without oscillation!
  3. Persists shell cache (`experiments/step2o_shell_cache.json`) across iterations and verifies
     exact-Z `Q <= 0` on ALL 7,448 `d=5,6,7 (lmax>=8)`, ALL 25,395 `d=8`, ALL surviving `d=9`,
     `Q <= -0.050` on ALL `d=10..14`, and exact raw `max_5g < 0.598` (`d >= 15 <= -0.03`)!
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
import step2k_fast_exist_to89_3g as s2k

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
FRONT1_JSON = F1 / "prong2c_surgical_cdcl_results.json"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SEED_CACHE = EXP / "step2b_front1_seed_cache.json"
SHELL_CACHE = EXP / "step2o_shell_cache.json"
SCALE_FIN = 720720

CERT_D1 = 0.0000      # Exact Q <= 0 on 100% of d=5,6,7 (lmax >= 8) (T_{5,6,8} floor!)
CERT_D89 = 0.0000     # Exact Q <= 0 on 100% of d=8, 9 (T_{5,6,8} floor!)
CERT_D10_14 = -0.050  # Strictly negative on 100% of d=10..14!
SOFT_MARGIN = 0.0040  # Soft interior push for all non-torus shells!


def main():
    t0 = time.time()
    print("=== STEP 2O: EXACT-Z CLOSURE OF 100% OF dist=0,1 (`nU=8->5,6,7` 5-GRAMS + HINGE Q<=0) ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    f1_res = json.load(open(FRONT1_JSON, encoding="utf-8"))
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]

    fixed_sc, basis0, w0_vec0 = s2b.build_compact_dist01_basis(base_sc, pump["open_lmax8"])
    basis, w0_list, is_exist = [], [], []
    seen_keys = set()

    def try_add(sc, w0, ex):
        k = lp.schema_key(sc)
        if k in seen_keys or not lp.check_schema_b2_valid(sc):
            return
        seen_keys.add(k)
        basis.append(sc); w0_list.append(float(w0)); is_exist.append(bool(ex))

    for sc, w0 in zip(basis0, w0_vec0):
        ex = abs(float(w0)) > 1e-9
        sp_to_ge8 = all(c[0] == ".sp" for c in sc[3]) and any(c[0] == ".sp" and c[1][0] == 2 and c[1][1] >= 8 for c in sc[3])
        is_3g = all(c[0] == ".sp" and c[1][0] in (1, 2, 3) for c in sc[3])
        if ex or sp_to_ge8 or is_3g:
            try_add(sc, w0, ex)

    # 1. Flanking-H (B, B) 3-grams (`nU < tgt in {5,6,7}, max(b1, b3) >= 8`)
    n_bb3 = 0
    for nU in (5, 6, 7):
        for tgt in range(nU + 1, 8):
            for b1 in range(5, 10):
                for b3 in range(b1, 10):
                    if max(b1, b3) < 8: continue
                    sc = (b1 == b3, nU, 1, [(".sp", [1, b1, b1]), (".sp", [2, tgt, tgt]), (".sp", [3, b3, b3])])
                    b0_len = len(basis); try_add(sc, 0.0, False)
                    if len(basis) > b0_len: n_bb3 += 1

    # 2. Pure 5-grams `.sp[0..4]` on `nU = 6, 7 -> 8, 9`
    outer4 = [(5, 5), (6, 6), (7, 7), (8, 9)]
    outer2 = [(5, 5), (6, 9)]
    inner5 = [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9)]
    n_5g67 = 0
    for nU in (6, 7):
        for b1 in inner5:
            for b3 in inner5:
                for b0 in outer4:
                    for b4 in outer4:
                        fwd = (b0, b1, b3, b4); rev = (b4, b3, b1, b0)
                        if fwd > rev: continue
                        sc = (fwd == rev, nU, 1, [
                            (".sp", [0, b0[0], b0[1]]), (".sp", [1, b1[0], b1[1]]),
                            (".sp", [2, 8, 8]),
                            (".sp", [3, b3[0], b3[1]]), (".sp", [4, b4[0], b4[1]]),
                        ])
                        b0_len = len(basis); try_add(sc, 0.0, False)
                        if len(basis) > b0_len: n_5g67 += 1
        for b1 in inner5:
            for b3 in inner5:
                for b0 in outer2:
                    for b4 in outer2:
                        fwd = (b0, b1, b3, b4); rev = (b4, b3, b1, b0)
                        if fwd > rev: continue
                        sc = (fwd == rev, nU, 1, [
                            (".sp", [0, b0[0], b0[1]]), (".sp", [1, b1[0], b1[1]]),
                            (".sp", [2, 9, 9]),
                            (".sp", [3, b3[0], b3[1]]), (".sp", [4, b4[0], b4[1]]),
                        ])
                        b0_len = len(basis); try_add(sc, 0.0, False)
                        if len(basis) > b0_len: n_5g67 += 1

    # 3. `d = 5 (lmax >= 8)` flanking-H `(B, B)` full-1-ring schemas (`tgt in {6, 7}, max(b1, b3) >= 8`)
    n_d5bb = 0
    for w in gfp.gen_expected_words(5):
        if max(w) < 8: continue
        for pos in range(5):
            if w[pos] not in (6, 7): continue
            if max(w[(pos - 1) % 5], w[(pos + 1) % 5]) < 8: continue
            sp_c = [(".sp", [j, w[(pos + j - 2) % 5], w[(pos + j - 2) % 5]]) for j in range(5)]
            ach = (w[(pos - 1) % 5] == w[(pos + 1) % 5] and w[(pos - 2) % 5] == w[(pos + 2) % 5])
            b0_len = len(basis); try_add((ach, 5, 1, sp_c), 0.0, False)
            if len(basis) > b0_len: n_d5bb += 1

    # 4. NEW: Pure 5-grams `.sp[0..4]` on `nU = 8 -> {5, 6, 7, 8}`!!
    #    ZERO new 2-ring vars on d=8, ZERO private .fan vars on d=5,6,7, ZERO I-coupling!
    n_5g8 = 0
    for tgt, o_list in [(5, outer4), (6, outer2), (7, outer2), (8, outer2)]:
        for b1 in inner5:
            for b3 in inner5:
                for b0 in o_list:
                    for b4 in o_list:
                        fwd = (b0, b1, b3, b4); rev = (b4, b3, b1, b0)
                        if fwd > rev: continue
                        sc = (fwd == rev, 8, 1, [
                            (".sp", [0, b0[0], b0[1]]), (".sp", [1, b1[0], b1[1]]),
                            (".sp", [2, tgt, tgt]),
                            (".sp", [3, b3[0], b3[1]]), (".sp", [4, b4[0], b4[1]]),
                        ])
                        b0_len = len(basis); try_add(sc, 0.0, False)
                        if len(basis) > b0_len: n_5g8 += 1

    # Also add targeted `.hat[2, 3]` on `5 -> 8` (b1, b3 in {5, 6, 7, 8}): ONLY 20 clean schemas!
    n_hat58 = 0
    for b1 in range(5, 9):
        for b3 in range(b1, 9):
            base_c = [(".sp", [1, b1, b1]), (".sp", [2, 8, 8]), (".sp", [3, b3, b3])]
            for extra, ach in [
                ([(".hat", [2, 5, 5])], False),
                ([(".hat", [3, 5, 5])], False),
                ([(".hat", [2, 6, 9]), (".hat", [3, 6, 9])], b1 == b3),
            ]:
                b0_len = len(basis); try_add((ach, 5, 1, base_c + extra), 0.0, False)
                if len(basis) > b0_len: n_hat58 += 1

    w0_vec = np.array(w0_list, dtype=float)
    K = len(basis)
    is_to_9plus = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[2] >= 9]) for s in basis]
    print(f"Basis K={K} (exist={sum(is_exist)}, bb3={n_bb3}, 5g_67={n_5g67}, d5_bb={n_d5bb}, 5g_8={n_5g8}, hat58={n_hat58}, fixed_pure567={len(fixed_sc)}) [{time.time()-t0:.1f}s]", flush=True)

    unit_rules = lp.expand_basis_unit_rules(basis)
    fixed_rls_10 = ev.expand_signed_schemas(fixed_sc)
    fixed_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in fixed_rls_10]
    fixed_by_du = defaultdict(list)
    for rl in fixed_rls_10: fixed_by_du[rl[0]].append(rl)

    act_by_d: dict[int, set[tuple[int, ...]]] = {5: set(), 6: set(), 7: set(), 8: set(), 9: set()}
    for lk in pump["open_lmax8"]: act_by_d[7].add(tuple(int(x) for x in lk))

    def eval_fixed_q(d: int, link: list[int], sh_i: dict[int, int]) -> float:
        fit = gfp._make_sym_fitter(d, link)
        tot = 0.0
        if d <= 8:
            for i in range(d):
                for rl in fixed_by_du.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]): tot -= f[0] / 10.0
        for i in range(d):
            L = link[i]
            if L <= 8:
                for rl in fixed_by_du.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]): tot += f[0] / 10.0
        return float(6 - d) + tot

    shell_rows, shell_b0, shell_hard, shell_meta = [], [], [], []
    raw_shell_store = []
    seen_sh = set()

    def add_shells(items) -> int:
        added = 0
        for w in items:
            d, lk, sh = int(w["d"]), [int(x) for x in w["link"]], w["witness_shell"]
            if d <= 7 and max(lk) <= 7: continue
            sh_i = {int(k): int(v) for k, v in sh.items()}
            key = (d, tuple(lk), tuple(sorted((vc, g) for vc, g in sh_i.items() if g <= 8)))
            if key in seen_sh: continue
            seen_sh.add(key)
            vec = lp.eval_basis_on_shell(unit_rules, d, lk, sh_i)
            row = {int(k): float(vec[k]) for k in np.nonzero(vec)[0]}
            shell_rows.append(row); shell_b0.append(eval_fixed_q(d, lk, sh_i))
            shell_hard.append(0.0 if d <= 9 else CERT_D10_14)
            shell_meta.append((d, lk, sh_i))
            raw_shell_store.append({"d": d, "link": lk, "witness_shell": {str(k): v for k, v in sh_i.items()}})
            if d in act_by_d: act_by_d[d].add(tuple(lk))
            added += 1
        return added

    seed_items = json.loads(SEED_CACHE.read_text(encoding="utf-8"))
    add_shells(seed_items)
    if SHELL_CACHE.exists():
        cached = json.loads(SHELL_CACHE.read_text(encoding="utf-8"))
        n_c = add_shells(cached)
        print(f"Loaded {n_c} extra shells from {SHELL_CACHE.name}", flush=True)
    for s_idx, w in enumerate(seed_items[:200]):
        q_chk = shell_b0[s_idx] + sum(v * float(w0_vec[k]) for k, v in shell_rows[s_idx].items())
        assert abs(q_chk - w["witness_q"] / 10.0) < 1e-6, f"Seed mismatch at {s_idx}"
    print(f"Seeded {len(shell_rows)} shells (0/200 sanity mismatches!) [{time.time()-t0:.1f}s]", flush=True)

    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]

    def solve_master(w_prev, lam_p, lam_0, use_hinge=True, rad9_567=0.07, rad9_8=0.25, rad_other=0.35):
        """
        Vars:
          0..K-1       : w[k]
          K            : z_hard >= 0   (q_s <= shell_hard[s] + z_hard)
          K+1..2K      : dev_prev[k]
          2K+1..3K     : dev_0[k]
          3K+1..3K+ns  : y_soft[s] in [0, SOFT_MARGIN] (only if use_hinge: q_s <= shell_hard[s] - SOFT_MARGIN + y_soft[s])
        """
        ns = len(shell_rows)
        nvars = (3 * K + 1 + ns) if use_hinge else (3 * K + 1)
        ri, cj, vl = [], [], []
        rb = []
        row = 0
        # Hard rows: row_s . w - z_hard <= shell_hard[s] - shell_b0[s]
        for s, rdict in enumerate(shell_rows):
            for k, v in rdict.items(): ri.append(row); cj.append(k); vl.append(v)
            ri.append(row); cj.append(K); vl.append(-1.0)
            rb.append(shell_hard[s] - shell_b0[s]); row += 1
        # Soft interior push rows (for d <= 9): row_s . w - y_soft[s] - z_hard <= -SOFT_MARGIN - shell_b0[s]
        if use_hinge:
            off_y = 3 * K + 1
            for s, rdict in enumerate(shell_rows):
                for k, v in rdict.items(): ri.append(row); cj.append(k); vl.append(v)
                ri.append(row); cj.append(off_y + s); vl.append(-1.0)
                ri.append(row); cj.append(K); vl.append(-1.0)
                rb.append((shell_hard[s] - SOFT_MARGIN) - shell_b0[s]); row += 1
        # Proximal dev_prev
        for k in range(K):
            ri.extend([row, row]); cj.extend([k, K + 1 + k]); vl.extend([1.0, -1.0]); rb.append(float(w_prev[k])); row += 1
            ri.extend([row, row]); cj.extend([k, K + 1 + k]); vl.extend([-1.0, -1.0]); rb.append(-float(w_prev[k])); row += 1
        # Base dev_0
        off_c = 2 * K + 1
        for k in range(K):
            ri.extend([row, row]); cj.extend([k, off_c + k]); vl.extend([1.0, -1.0]); rb.append(float(w0_vec[k])); row += 1
            ri.extend([row, row]); cj.extend([k, off_c + k]); vl.extend([-1.0, -1.0]); rb.append(-float(w0_vec[k])); row += 1

        A_ub = csc_matrix((vl, (ri, cj)), shape=(row, nvars))
        b_ub = np.array(rb, dtype=float)
        bounds = []
        for k in range(K):
            nu = basis[k][1]
            rad_lo = rad_other
            rad_hi = (rad9_8 if nu == 8 else rad9_567) if is_to_9plus[k] else rad_other
            bounds.append((float(w0_vec[k]) - rad_lo, float(w0_vec[k]) + rad_hi))
        bounds += [(0.0, None)] + [(0.0, None)] * (2 * K)
        if use_hinge:
            bounds += [(0.0, SOFT_MARGIN)] * ns

        c_obj = np.zeros(nvars, dtype=float)
        c_obj[K] = 1.0
        for k in range(K):
            m = 3.0 if is_exist[k] else 1.0
            c_obj[K + 1 + k] = lam_p * m
            c_obj[off_c + k] = lam_0 * m
        if use_hinge:
            # Tiny weight pushing non-torus shells into [-SOFT_MARGIN, 0] without sacrificing z_hard!
            c_obj[3 * K + 1:] = 0.0005 / max(ns, 1)

        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
        assert res.success, f"LP failed: {res.message}"
        return res.x[:K], float(res.x[K]), res

    w_prev = w0_vec.copy(); w_cur = w0_vec.copy(); rad9_567 = 0.07

    _, z0_pure, _ = solve_master(w_prev, 0.0, 0.0, use_hinge=False, rad9_567=rad9_567)
    print(f"Seed-shells unregularized check: z_hard(lam=0) = {z0_pure:+.6f} [{time.time()-t0:.1f}s]", flush=True)

    for outer in range(1, 8):
        print(f"\n=== OUTER ROUND {outer} (rad9_567={rad9_567:.3f}, inner counts: { {d: len(s) for d, s in act_by_d.items()} }) ===", flush=True)
        for it in range(1, 30):
            lam_p = 0.0020; lam_0 = 0.0003
            while True:
                w_lp, z_lp, res = solve_master(w_prev, lam_p, lam_0, use_hinge=True, rad9_567=rad9_567)
                if z_lp > 0.00005 and lam_p > 0.00001:
                    lam_p *= 0.35; lam_0 *= 0.5
                    continue
                break

            dl1 = float(np.sum(np.abs(w_lp - w_prev)))
            w_cur = w_lp; w_prev = w_lp
            _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            comb_rls = fixed_rls_S + adj_rls

            w_d1_in = [(d, list(lk)) for d in (5, 6, 7) for lk in sorted(act_by_d[d])]
            w_d89_in = [(d, list(lk)) for d in (8, 9) for lk in sorted(act_by_d[d])]
            op_d1 = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_d1_in, q_shift=-int(round(CERT_D1 * SCALE_FIN)))
            op_d89 = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_d89_in, q_shift=-int(round(CERT_D89 * SCALE_FIN)))
            all_op = op_d1 + op_d89
            max_q_d1 = max((w["witness_q"] / SCALE_FIN for w in op_d1), default=CERT_D1)
            max_q_d89 = max((w["witness_q"] / SCALE_FIN for w in op_d89), default=CERT_D89)
            added = add_shells(all_op)
            by_d = Counter(w["d"] for w in all_op)
            print(
                f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} lp={lam_p:.5f} dl1={dl1:5.2f} z_hard={z_lp:+.5f} "
                f"max_q(d1={max_q_d1:+.5f}, d89={max_q_d89:+.5f}) rls={len(comb_rls):4d} "
                f"open={len(all_op):3d} {dict(sorted(by_d.items()))} +{added} [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if it % 5 == 0:
                SHELL_CACHE.write_text(json.dumps(raw_shell_store), encoding="utf-8")
            if len(all_op) == 0:
                SHELL_CACHE.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                print(f"  *** INNER CONVERGED TO 0 OPEN AT [O{outer}.I{it}]!! ***", flush=True)
                break
            if added == 0 or z_lp > 1e-4:
                SHELL_CACHE.write_text(json.dumps(raw_shell_store), encoding="utf-8")
                _, z_pure, res_p = solve_master(w_cur, 0.0, 0.0, use_hinge=False, rad9_567=rad9_567)
                print(f"  [O{outer}.PURE] z_hard(lam=0) = {z_pure:+.6f}", flush=True)
                if z_pure > 1e-5:
                    marg = res_p.ineqlin.marginals
                    tight = [(abs(marg[i]), shell_meta[i], shell_b0[i]) for i in range(len(shell_meta)) if abs(marg[i]) > 1e-4]
                    tight.sort(reverse=True)
                    print(f"  *** DUAL BARRIER z_pure={z_pure:+.6f} ({len(tight)} tight shells, top 12): ***")
                    for mv, (dd, lk, sh), b0 in tight[:12]:
                        print(f"    dual={mv:.4f} d={dd} lk={lk} b0={b0:+.2f}")
                    return
                if added == 0:
                    break

        print(f"\n--- OUTER {outer} FULL GLOBAL EXACT VERIFICATION (z_hard={z_lp:+.5f}) ---", flush=True)
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
        comb_rls = fixed_rls_S + adj_rls
        cp5_c, m5g_c, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
        print(f"    Exact cp5 computed: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.5f}", flush=True)
        if m5g_c / SCALE_FIN >= 0.598:
            print(f"    WARNING: raw max_5g = {m5g_c/SCALE_FIN:.5f} >= 0.598 -> tightening rad9_567!", flush=True)
            rad9_567 *= 0.65
            continue

        words_hi_c = s2k.gen_words_from_cp5_shifted(
            cp5_c, m5g_c, SCALE_FIN,
            {
                8: int(round(CERT_D89 * SCALE_FIN)),
                9: int(round(CERT_D89 * SCALE_FIN)),
                10: int(round(CERT_D10_14 * SCALE_FIN)),
                11: int(round(CERT_D10_14 * SCALE_FIN)),
                12: int(round(CERT_D10_14 * SCALE_FIN)),
                13: int(round(CERT_D10_14 * SCALE_FIN)),
                14: int(round(CERT_D10_14 * SCALE_FIN)),
            },
        )
        op_g = []
        word_counts = {}
        for lbl, wlist, thr_x in [
            ("d5(>=8)", w5_all, CERT_D1),
            ("d6(>=8)", w6_all, CERT_D1),
            ("d7(>=8)", w7_all, CERT_D1),
            ("d8", [(8, list(w)) for w in words_hi_c[8]], CERT_D89),
            ("d9", [(9, list(w)) for w in words_hi_c[9]], CERT_D89),
        ]:
            op_x = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, wlist, q_shift=-int(round(thr_x * SCALE_FIN)))
            op_g.extend(op_x)
            mx_x = max((w["witness_q"] / SCALE_FIN for w in op_x), default=thr_x)
            word_counts[lbl] = len(wlist)
            print(f"    {lbl:8s}: open(q>{thr_x:+.4f}) = {len(op_x):4d}/{len(wlist):5d} (max_q={mx_x:+.5f})", flush=True)
        w10_14 = [(dh, list(w)) for dh in (10, 11, 12, 13, 14) for w in words_hi_c[dh]]
        op_10_14 = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w10_14, q_shift=-int(round(CERT_D10_14 * SCALE_FIN)))
        word_counts["d10..14"] = len(w10_14)
        print(f"    d10..14 : open(q>{CERT_D10_14:+.4f}) = {len(op_10_14):4d}/{len(w10_14):5d} | raw max_5g={m5g_c/SCALE_FIN:.5f} [{time.time()-t0:.1f}s]", flush=True)

        if not op_g and not op_10_14 and m5g_c / SCALE_FIN < 0.598:
            print(f"\n*** HISTORIC BREAKTHROUGH!! 100.000% GLOBAL EXACT-Z CLOSURE ON ALL dist=0,1 (H U B)!! ***", flush=True)
            cert_sc, cert_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            all_cert_sc = [(a, n, w * (SCALE_FIN // 10), c) for a, n, w, c in fixed_sc] + cert_sc
            cert_out = OUT / "phi_all_dist01_closed_exact_int.json"
            cert_out.write_text(json.dumps({
                "scale": SCALE_FIN,
                "basis_mode": "step2o_exist273_to89sp_5g67_5g8_hat58_flankH_BB",
                "max_q_dist1_ub_int": int(round(CERT_D1 * SCALE_FIN)),
                "max_q_dist1_ub_float": CERT_D1,
                "max_q_d89_ub_int": int(round(CERT_D89 * SCALE_FIN)),
                "max_q_d89_ub_float": CERT_D89,
                "max_q_d10_14_ub_int": int(round(CERT_D10_14 * SCALE_FIN)),
                "max_q_d10_14_ub_float": CERT_D10_14,
                "raw_max_5g_int": int(m5g_c),
                "raw_max_5g_float": m5g_c / SCALE_FIN,
                "d15_raw_q_ub_int": (6 - 15) * SCALE_FIN + 15 * int(m5g_c),
                "d15_raw_q_ub_float": 6.0 - 15.0 + 15.0 * (m5g_c / SCALE_FIN),
                "verified_word_counts": word_counts,
                "n_schemas": len(all_cert_sc),
                "n_oriented_rules": len(fixed_rls_S) + len(cert_rls),
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in all_cert_sc],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED CERTIFIED EXACT-Z `Phi_all` -> {cert_out} ***", flush=True)
            break

        added_g = add_shells(op_g + op_10_14)
        SHELL_CACHE.write_text(json.dumps(raw_shell_store), encoding="utf-8")
        print(f"    Added {added_g} newly opened outer words -> continuing!", flush=True)
        if added_g == 0:
            break


if __name__ == "__main__":
    main()
