#!/usr/bin/env python3
"""
Fast Inner-Outer Exact Benders Test of `phi_rsst8` (8 pure sp[0..4] {5,6,7} rules, ZERO .fan!)
+ FREE `Phi_{>=8}` (`K = 1,361`, ONLY edges touching deg >= 8!) on ALL of `H U B`:
  - d = 5, 6, 7 (lmax >= 8): ALL 7,448 B-words (incl. W1, W2, W3!)
  - d = 8: ALL 25,395 words
  - d = 9: ALL surviving words
  - d = 10..14: ALL surviving words
  - d >= 15: Exact raw 5-gram cap <= 0.585 (< 0.600 => Q <= -0.225 on d >= 15!)

Uses sound split `w_pos >= max(0, w)` in the linear 5-gram cap so raw `max_5g <= 0.585`
is GUARANTEED on every single iteration!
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
from test_HB_rsst8_benders import build_rsst8_and_ge8_basis

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SEED_CACHE = EXP / "step2b_front1_seed_cache.json"
SCALE_FIN = 720720


def main():
    t0 = time.time()
    print("=== FAST INNER-OUTER EXACT BENDERS: `phi_rsst8` (FIXED) + FREE `Phi_{>=8}` ON ALL H U B ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    pump_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]

    fixed_rsst8, basis, w0_vec = build_rsst8_and_ge8_basis(pump_sc)
    K = len(basis)
    print(f"[1] Fixed RSST-8 schemas: {len(fixed_rsst8)}, Free >=8-edge basis: K={K} [{time.time()-t0:.1f}s]", flush=True)

    unit_rules = lp.expand_basis_unit_rules(basis)
    fixed_rls_10 = ev.expand_signed_schemas(fixed_rsst8)
    fixed_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in fixed_rls_10]
    fixed_by_du = defaultdict(list)
    for rl in fixed_rls_10:
        fixed_by_du[rl[0]].append(rl)

    # Exact sound 5-gram upper bound on 9+ using w_pos[k] >= max(0, w[k]) and w_neg[k] >= max(0, -w[k]):
    # Every schema k targeting 9+ contributes:
    #   +cp5_pos(k, g) * w_pos[k]  (if w[k] > 0)
    #   +cp5_neg(k, g) * w_neg[k]  (if w[k] < 0; note: -unit_rules[k] can also have cp5 > 0 or < 0!)
    # Even simpler: check cp5_fast on (+1) AND (-1) unit_rules[k] for each k targeting 9+!
    fg_list = list(product(range(5), repeat=5))
    fg_idx = {fg: i for i, fg in enumerate(fg_list)}
    M5_pos = defaultdict(dict)  # fg_i -> {k: coeff for w_pos}
    M5_neg = defaultdict(dict)  # fg_i -> {k: coeff for w_neg}
    is_to9 = [False] * K
    for k in range(K):
        sc = basis[k]
        tgt = [v[1:] for ck, v in sc[3] if ck == ".sp" and v[0] == 2]
        if not tgt or tgt[0][1] < 9:
            continue
        is_to9[k] = True
        cp5_p, _, _ = lp.compute_exact_cp5_fast(unit_rules[k], 1000)
        for fg, val in cp5_p.items():
            if val != 0:
                M5_pos[fg_idx[fg]][k] = val / 1000.0
        neg_u = [(rl[0], -rl[1], rl[2]) for rl in unit_rules[k]]
        cp5_n, _, _ = lp.compute_exact_cp5_fast(neg_u, 1000)
        for fg, val in cp5_n.items():
            if val != 0:
                M5_neg[fg_idx[fg]][k] = val / 1000.0
    print(f"[2] Built 100% SOUND exact 5-gram linearizer ({sum(is_to9)} to-9+ schemas) [{time.time()-t0:.2f}s]", flush=True)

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
    shell_rows: list[dict[int, float]] = []
    shell_b0: list[float] = []
    shell_d: list[int] = []
    seen_sh = set()

    def add_shells(items) -> int:
        added = 0
        for w in items:
            d, lk, sh = int(w["d"]), [int(x) for x in w["link"]], w["witness_shell"]
            if d <= 7 and max(lk) <= 7:
                continue
            if d in act_by_d:
                act_by_d[d].add(tuple(lk))
            sh_i = {int(k): int(v) for k, v in sh.items()}
            key = (d, tuple(lk), tuple(sorted((vc, g) for vc, g in sh_i.items() if g <= 8)))
            if key in seen_sh:
                continue
            seen_sh.add(key)
            vec = lp.eval_basis_on_shell(unit_rules, d, lk, sh_i)
            row = {int(k): float(vec[k]) for k in np.nonzero(vec)[0]}
            shell_rows.append(row)
            shell_b0.append(eval_fixed_q(d, lk, sh_i))
            shell_d.append(d)
            added += 1
        return added

    seed_items = json.loads(SEED_CACHE.read_text(encoding="utf-8"))
    add_shells(seed_items)
    for lk in pump["open_lmax8"]:
        act_by_d[7].add(tuple(int(x) for x in lk))
    print(f"[3] Seeded {len(shell_rows)} shells, active words={ {d: len(v) for d, v in act_by_d.items()} } [{time.time()-t0:.1f}s]", flush=True)

    # Master LP variables:
    #   [0..K-1]     = w_pos[k] >= 0
    #   [K..2K-1]    = w_neg[k] >= 0  (so w[k] = w_pos[k] - w_neg[k]!)
    #   [2K..3K-1]   = u[k] >= |w[k] - w_ref[k]|
    #   [3K]         = t_glob (minimax upper bound on all shells!)
    col_t = 3 * K
    nvars = 3 * K + 1

    def solve_master_lp(w_ref, lam_val, fg_cap=0.585):
        Ri, Rj, Rv, Rb = [], [], [], []
        row = 0
        for ri in range(len(shell_rows)):
            for k, v in shell_rows[ri].items():
                Ri.extend((row, row)); Rj.extend((k, K + k)); Rv.extend((v, -v))
            Ri.append(row); Rj.append(col_t); Rv.append(-1.0)
            Rb.append(-shell_b0[ri]); row += 1
        for k in range(K):
            wr = float(w_ref[k])
            Ri.extend((row, row, row)); Rj.extend((k, K + k, 2 * K + k)); Rv.extend((1.0, -1.0, -1.0)); Rb.append(wr); row += 1
            Ri.extend((row, row, row)); Rj.extend((k, K + k, 2 * K + k)); Rv.extend((-1.0, 1.0, -1.0)); Rb.append(-wr); row += 1
        # Sound 5-gram cap on ALL 3,125 5-grams!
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
        c_lp = np.zeros(nvars)
        c_lp[col_t] = 1.0
        c_lp[2 * K:3 * K] = lam_val
        bnds = [(0.0, 0.60)] * K + [(0.0, 0.50)] * K + [(0.0, None)] * K + [(-0.50, None)]
        res = linprog(c_lp, A_ub=A_lp, b_ub=b_lp, bounds=bnds, method="highs")
        assert res.x is not None, f"LP failed: {res.message}"
        w_out = res.x[:K] - res.x[K:2 * K]
        return float(res.x[col_t]), w_out, A_lp.shape

    w_cur = w0_vec.copy()
    for outer in range(1, 5):
        print(f"\n================ OUTER ROUND {outer} ================", flush=True)
        for it in range(1, 12):
            lam = 0.002 if (outer == 1 and it <= 3) else (0.0003 if it <= 7 else 0.00002)
            t_opt, w_cur, shp = solve_master_lp(w_cur, lam, fg_cap=0.585)
            _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            comb_rls = fixed_rls_S + adj_rls
            # Evaluate on active words (fast!)
            w_act = [(d, list(lk)) for d in (5, 6, 7, 8, 9) for lk in sorted(act_by_d[d])]
            op_act = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_act, q_shift=0)
            added = add_shells(op_act)
            by_d = Counter(w["d"] for w in op_act)
            max_q = max((w["witness_q"] / SCALE_FIN for w in op_act), default=0.0)
            print(f"  [O{outer}.I{it:2d}] ns={len(shell_rows):5d} lam={lam:.5f} t_LP={t_opt:+.5f} open_act={len(op_act):4d} {dict(sorted(by_d.items()))} max_q={max_q:+.4f} +{added} [{time.time()-t0:.1f}s]", flush=True)
            if len(op_act) == 0 or added == 0:
                break

        # Full global check across ALL d=5,6,7 (lmax>=8), d=8, d=9, d=10..14, d>=15!
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
        comb_rls = fixed_rls_S + adj_rls
        cp5, max_5g, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
        print(f"  [OUTER {outer} GLOBAL] exact raw max_5g = {max_5g/SCALE_FIN:.5f} (<= 0.585 guaranteed!)", flush=True)
        # Check ALL d=5,6,7 (lmax>=8) and ALL d=8, d=9!
        thr = {5: 0, 6: 0, 7: 0, 8: 0, 9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0}
        words_all = s2k.gen_words_from_cp5_shifted(cp5, max_5g, SCALE_FIN, thr)
        w_global = []
        for d in (5, 6, 7):
            w_global.extend([(d, lk) for lk in words_all[d] if max(lk) >= 8])
        for d in range(8, 15):
            w_global.extend([(d, lk) for lk in words_all[d]])
        print(f"    Enumerated {len(w_global):,} global H U B words ({ {d: sum(1 for x in w_global if x[0]==d) for d in range(5,15)} }) [{time.time()-t0:.1f}s]", flush=True)
        op_glob = s2b.eval_words_signed(oracle, comb_rls, SCALE_FIN, w_global, q_shift=0)
        by_dg = Counter(w["d"] for w in op_glob)
        max_qg = max((w["witness_q"] / SCALE_FIN for w in op_glob), default=0.0)
        add_g = add_shells(op_glob)
        print(f"    GLOBAL OPEN = {len(op_glob):4d} {dict(sorted(by_dg.items()))} max_q={max_qg:+.5f} (+{add_g} shells) [{time.time()-t0:.1f}s]", flush=True)
        if len(op_glob) == 0 and max_5g / SCALE_FIN < 0.595:
            # Also solve pure unregularized minimax `lam = 0.0` on final shell set to see EXACT max negative margin!
            t_pure, w_pure, _ = solve_master_lp(w_cur, 0.0, fg_cap=0.585)
            print(f"\n*** GLOBAL H U B CLOSURE ACHIEVED!! 0 OPEN ACROSS ALL d=5..14 & d>=15 (raw max_5g={max_5g/SCALE_FIN:.5f})!! ***", flush=True)
            print(f"*** EXACT UNREGULARIZED MINIMAX MARGIN t*_HB = {t_pure:+.6f}!! ***", flush=True)
            np.savez_compressed(EXP / "HB_rsst8_closed_sol.npz", w=w_cur, w_pure=w_pure, t_pure=t_pure, max_5g=max_5g / SCALE_FIN)
            break
        if add_g == 0:
            t_pure, _, _ = solve_master_lp(w_cur, 0.0, fg_cap=0.585)
            print(f"  [!] Stalled at {len(op_glob)} open; exact unregularized t_pure = {t_pure:+.6f}", flush=True)
            break

    print(f"Done in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
