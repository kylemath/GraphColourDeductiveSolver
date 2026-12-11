#!/usr/bin/env python3
"""
BREAKTHROUGH TEST (`~20s`!): Exact Benders on `H U B` with Flanking-`H` `(B, B)` 3-Grams!

Key theorem:
  Any `{5,6,7} -> {5,6,7}` 3-gram rule `.sp[1, 2, 3]` with `max(b1, b3) >= 8` (one of the two
  common flanking neighbors `p` or `x` has degree `>= 8`) guarantees that BOTH endpoints `u` and `v`
  are adjacent to `>= 8`, hence BOTH `u, v in B`!
  Therefore:
    - It NEVER fires on any `(I, I)` or `(B, I)` edge (ZERO coupling to `I`!).
    - It adds ZERO new 2-ring variables (pure 3-gram `.sp[1, 2, 3]` -> Benders converges in ~5 iters!).
    - On `W1`, `W2`, `W3`, and EVERY `B`-vertex, the two edges flanking `h >= 8` become FREE!

Runs two modes (`sys.argv[1]`):
  - `rsst8`  : Fixed `{5,6,7}` = pure 8-rule `phi_rsst8` (100% inside `spoke10`, ZERO `.fan/.hat`!)
               + FREE `to89_3g` + FREE flanking-`H` `BB_3g`!
  - `pumped` : Fixed `{5,6,7}` = `pumped(567)` + FREE `to89_3g` + FREE flanking-`H` `BB_3g`!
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
import step2k_fast_exist_to89_3g as s2k

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SEED_CACHE = EXP / "step2b_front1_seed_cache.json"
SCALE_FIN = 720720


def build_basis(pump_sc: list, mode: str) -> tuple[list, list, np.ndarray]:
    fixed_567 = []
    basis_map = {}

    def add_basis(ach, nU, conds, w0):
        c_norm = tuple(sorted((k, tuple(v)) for k, v in conds))
        key = (bool(ach), int(nU), c_norm)
        if key in basis_map:
            sc_old, w_old = basis_map[key]
            basis_map[key] = (sc_old, w_old + w0)
        else:
            basis_map[key] = ((bool(ach), int(nU), 1, [(k, list(v)) for k, v in conds]), w0)

    for ach, nU, w, conds in pump_sc:
        if nU == 8:
            add_basis(ach, nU, conds, w / 10.0)
            continue
        ti = [i for i, (k, v) in enumerate(conds) if k == ".sp" and v[0] == 2][0]
        lo, hi = conds[ti][1][1], conds[ti][1][2]
        if hi >= 8:
            c8 = list(conds); c8[ti] = (".sp", [2, max(lo, 8), hi])
            add_basis(ach, nU, c8, w / 10.0)
        if lo <= 7:
            c7 = list(conds); c7[ti] = (".sp", [2, lo, min(hi, 7)])
            if mode == "pumped":
                # Keep pumped(567) fixed if it can touch I, OR make pure-B schemas free!
                sp_ge8 = any(k == ".sp" and v[1] >= 8 for k, v in c7)
                if sp_ge8:
                    add_basis(ach, nU, c7, w / 10.0)
                else:
                    fixed_567.append((ach, nU, w, c7))
            elif mode == "rsst8":
                # ONLY the 8 pure .sp[0..4] RSST rules touch I! (100% inside spoke10!)
                if not any(k in (".fan", ".hat") for k, _ in conds) and {v[0] for k, v in conds if k == ".sp"}.issubset({0, 1, 2, 3, 4}):
                    fixed_567.append((ach, nU, w, c7))

    exact5 = [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9)]
    # 1. Pure 3-grams `.sp[1, 2, 3]` on >= 8 edges (`(H, B)` and `(H, H)`)
    for nU in (5, 6, 7, 8):
        tgts = ((8, 8), (9, 9)) if nU <= 7 else ((5, 5), (6, 6), (7, 7), (8, 8), (9, 9))
        for tgt in tgts:
            for i1, b1 in enumerate(exact5):
                for i3 in range(i1, len(exact5)):
                    b3 = exact5[i3]
                    add_basis(i1 == i3, nU, [
                        (".sp", [1, b1[0], b1[1]]),
                        (".sp", [2, tgt[0], tgt[1]]),
                        (".sp", [3, b3[0], b3[1]]),
                    ], 0.0)

    # 2. Pure 3-grams `.sp[1, 2, 3]` on FLANKING-`H` `(B, B)` edges (`max(b1, b3) >= 8`)!
    #    GUARANTEED ZERO firing on any `(I, I)` or `(B, I)` edge!
    #    Use canonical direction nU < tgt (or nU <= tgt; note nU == tgt is antisymmetric=0 for 3-grams,
    #    so nU < tgt is exact without redundancy; include both (nU, tgt) with nU < tgt).
    for nU in (5, 6, 7):
        for tgt in range(nU + 1, 8):
            for i1, b1 in enumerate(exact5):
                for i3 in range(i1, len(exact5)):
                    b3 = exact5[i3]
                    if max(b1[0], b3[0]) < 8:
                        continue  # Must flank an H-vertex so BOTH endpoints are GUARANTEED in B!
                    add_basis(i1 == i3, nU, [
                        (".sp", [1, b1[0], b1[1]]),
                        (".sp", [2, tgt, tgt]),
                        (".sp", [3, b3[0], b3[1]]),
                    ], 0.0)

    basis = [v[0] for v in basis_map.values()]
    w0_vec = np.array([v[1] for v in basis_map.values()], dtype=float)
    return fixed_567, basis, w0_vec


def main():
    t0 = time.time()
    mode = sys.argv[1] if len(sys.argv) > 1 else "rsst8"
    print(f"=== FLANKING-H (B,B) 3-GRAM BENDERS: mode={mode} (ZERO I-COUPLING!) ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    pump_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]

    fixed_567, basis, w0_vec = build_basis(pump_sc, mode)
    K = len(basis)
    print(f"[1] Fixed I-touching={len(fixed_567)}, Free (H + flanking-H BB) basis K={K} [{time.time()-t0:.1f}s]", flush=True)

    unit_rules = lp.expand_basis_unit_rules(basis)
    fixed_rls_10 = ev.expand_signed_schemas(fixed_567)
    fixed_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in fixed_rls_10]
    fixed_by_du = defaultdict(list)
    for rl in fixed_rls_10: fixed_by_du[rl[0]].append(rl)

    # Sound 5-gram linearizer on 9+
    fg_list = list(product(range(5), repeat=5))
    fg_idx = {fg: i for i, fg in enumerate(fg_list)}
    M5_pos = defaultdict(dict); M5_neg = defaultdict(dict)
    for k in range(K):
        sc = basis[k]
        tgt = [v[1:] for ck, v in sc[3] if ck == ".sp" and v[0] == 2]
        if not tgt or tgt[0][1] < 9: continue
        cp5_p, _, _ = lp.compute_exact_cp5_fast(unit_rules[k], 1000)
        for fg, val in cp5_p.items():
            if val != 0: M5_pos[fg_idx[fg]][k] = val / 1000.0
        neg_u = [(rl[0], -rl[1], rl[2]) for rl in unit_rules[k]]
        cp5_n, _, _ = lp.compute_exact_cp5_fast(neg_u, 1000)
        for fg, val in cp5_n.items():
            if val != 0: M5_neg[fg_idx[fg]][k] = val / 1000.0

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

    act_by_d: dict[int, set[tuple[int, ...]]] = {5: set(), 6: set(), 7: set(), 8: set(), 9: set()}
    shell_rows, shell_b0, shell_meta = [], [], []
    seen_sh = set()

    def add_shells(items) -> int:
        added = 0
        for w in items:
            d, lk, sh = int(w["d"]), [int(x) for x in w["link"]], w["witness_shell"]
            if d <= 7 and max(lk) <= 7: continue
            if d in act_by_d: act_by_d[d].add(tuple(lk))
            sh_i = {int(k): int(v) for k, v in sh.items()}
            key = (d, tuple(lk), tuple(sorted((vc, g) for vc, g in sh_i.items() if g <= 8)))
            if key in seen_sh: continue
            seen_sh.add(key)
            vec = lp.eval_basis_on_shell(unit_rules, d, lk, sh_i)
            row = {int(k): float(vec[k]) for k in np.nonzero(vec)[0]}
            shell_rows.append(row); shell_b0.append(eval_fixed_q(d, lk, sh_i)); shell_meta.append((d, lk, sh_i))
            added += 1
        return added

    seed_items = json.loads(SEED_CACHE.read_text(encoding="utf-8"))
    add_shells(seed_items)
    for lk in pump["open_lmax8"]: act_by_d[7].add(tuple(int(x) for x in lk))

    _, adj0 = lp.build_int_rules_from_weights(basis, list(w0_vec), SCALE_FIN)
    w_all_b = [(d, lk) for d in (5, 6, 7) for lk in gfp.gen_expected_words(d) if max(lk) >= 8]
    op0 = s2b.eval_words_signed(oracle, fixed_rls_S + adj0, SCALE_FIN, w_all_b, q_shift=0)
    add_shells(op0)
    print(f"[2] Seeded {len(shell_rows)} total shells (incl. {len(op0)} initial open B-words) [{time.time()-t0:.1f}s]", flush=True)

    col_t = 3 * K; nvars = 3 * K + 1

    def solve_master_lp(w_ref, lam_val, fg_cap=0.590):
        Ri, Rj, Rv, Rb = [], [], [], []
        row = 0
        for ri in range(len(shell_rows)):
            for k, v in shell_rows[ri].items():
                Ri.extend((row, row)); Rj.extend((k, K + k)); Rv.extend((v, -v))
            Ri.append(row); Rj.append(col_t); Rv.append(-1.0)
            Rb.append(-shell_b0[ri]); row += 1
        for k in range(K):
            wr = float(w_ref[k])
            Ri.extend((row, row, row)); Rj.extend((k, K + k, 2*K + k)); Rv.extend((1.0, -1.0, -1.0)); Rb.append(wr); row += 1
            Ri.extend((row, row, row)); Rj.extend((k, K + k, 2*K + k)); Rv.extend((-1.0, 1.0, -1.0)); Rb.append(-wr); row += 1
        for g_i in range(len(fg_list)):
            mp = M5_pos.get(g_i); mn = M5_neg.get(g_i)
            if not mp and not mn: continue
            if mp:
                for k, v in mp.items(): Ri.append(row); Rj.append(k); Rv.append(v)
            if mn:
                for k, v in mn.items(): Ri.append(row); Rj.append(K + k); Rv.append(v)
            Rb.append(fg_cap); row += 1
        A_lp = csc_matrix((Rv, (Ri, Rj)), shape=(row, nvars))
        b_lp = np.array(Rb, dtype=float)
        c_lp = np.zeros(nvars); c_lp[col_t] = 1.0; c_lp[2*K:3*K] = lam_val
        bnds = [(0.0, 0.80)] * K + [(0.0, 0.80)] * K + [(0.0, None)] * K + [(-0.50, None)]
        res = linprog(c_lp, A_ub=A_lp, b_ub=b_lp, bounds=bnds, method="highs")
        assert res.x is not None, f"LP failed: {res.message}"
        return float(res.x[col_t]), res.x[:K] - res.x[K:2*K], res

    w_cur = w0_vec.copy()
    for outer in range(1, 5):
        print(f"\n================ OUTER {outer} ================", flush=True)
        for it in range(1, 12):
            lam = 0.002 if (outer == 1 and it <= 2) else (0.0002 if it <= 5 else 0.0)
            t_opt, w_cur, res = solve_master_lp(w_cur, lam, fg_cap=0.590)
            _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            comb_rls = fixed_rls_S + adj_rls
            w_act = [(d, list(lk)) for d in (5, 6, 7, 8, 9) for lk in sorted(act_by_d[d])]
            op_act = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_act, q_shift=0)
            added = add_shells(op_act)
            by_d = Counter(w["d"] for w in op_act)
            max_q = max((w["witness_q"] / SCALE_FIN for w in op_act), default=0.0)
            print(f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} lam={lam:.5f} t_LP={t_opt:+.5f} open_act={len(op_act):4d} {dict(sorted(by_d.items()))} max_q={max_q:+.4f} +{added} [{time.time()-t0:.1f}s]", flush=True)
            if lam == 0.0 and t_opt > 1e-5:
                marg = res.ineqlin.marginals
                tight = [(abs(marg[i]), shell_meta[i], shell_b0[i]) for i in range(len(shell_meta)) if abs(marg[i]) > 1e-4]
                tight.sort(reverse=True)
                print(f"  *** EXACT DUAL BARRIER AT t_LP = {t_opt:+.6f} > 0 ({len(tight)} tight shells, top 15): ***", flush=True)
                for mv, (dd, lk, sh), b0 in tight[:15]:
                    print(f"    dual={mv:.4f} d={dd} lk={lk} b0={b0:+.2f}")
                return
            if len(op_act) == 0 or added == 0:
                if lam > 0.0:
                    t_chk, w_cur, res_chk = solve_master_lp(w_cur, 0.0, fg_cap=0.590)
                    print(f"  [O{outer}.PURE] t_LP(lam=0) = {t_chk:+.6f} [{time.time()-t0:.1f}s]", flush=True)
                    if t_chk > 1e-5:
                        marg = res_chk.ineqlin.marginals
                        tight = [(abs(marg[i]), shell_meta[i], shell_b0[i]) for i in range(len(shell_meta)) if abs(marg[i]) > 1e-4]
                        tight.sort(reverse=True)
                        print(f"  *** EXACT DUAL BARRIER AT t_LP = {t_chk:+.6f} > 0 ({len(tight)} tight shells, top 15): ***", flush=True)
                        for mv, (dd, lk, sh), b0 in tight[:15]:
                            print(f"    dual={mv:.4f} d={dd} lk={lk} b0={b0:+.2f}")
                        return
                break

        # Full global check across ALL d = 5..14 (lmax>=8 for d<=7) + 5-gram check for d >= 15!
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
        comb_rls = fixed_rls_S + adj_rls
        cp5, max_5g, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
        thr = {d: 0 for d in range(5, 15)}
        words_all = s2k.gen_words_from_cp5_shifted(cp5, max_5g, SCALE_FIN, thr)
        w_global = [(d, lk) for d in (5, 6, 7) for lk in words_all[d] if max(lk) >= 8] + [(d, lk) for d in range(8, 15) for lk in words_all[d]]
        op_glob = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_global, q_shift=0)
        by_dg = Counter(w["d"] for w in op_glob)
        max_qg = max((w["witness_q"] / SCALE_FIN for w in op_glob), default=0.0)
        add_g = add_shells(op_glob)
        print(f"  [OUTER {outer} GLOBAL] max_5g={max_5g/SCALE_FIN:.5f} | checked={len(w_global):,} | OPEN={len(op_glob)} {dict(sorted(by_dg.items()))} max_q={max_qg:+.5f} +{add_g} [{time.time()-t0:.1f}s]", flush=True)
        if len(op_glob) == 0 and max_5g / SCALE_FIN < 0.598:
            t_pure, w_pure, _ = solve_master_lp(w_cur, 0.0, fg_cap=0.590)
            print(f"\n*** GLOBAL H U B CLOSURE ACHIEVED ({mode})!! 0 OPEN ACROSS ALL d=5..14 & d>=15! exact t*_HB = {t_pure:+.6f} ***", flush=True)
            np.savez_compressed(EXP / f"HB_{mode}_BB3g_closed_sol.npz", w=w_cur, w_pure=w_pure, t_pure=t_pure, max_5g=max_5g / SCALE_FIN)
            break


if __name__ == "__main__":
    main()
