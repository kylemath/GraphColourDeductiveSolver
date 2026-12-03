#!/usr/bin/env python3
"""
Step 2b: Monotone-Anchored Surgical Signed `Part3B` (`B₂-Std` vs `B₂-Diamond12`) Benders LP
Across ALL Degrees `d = 5..14` + `d >= 15` (`0` C-Configs, `10,144` Verified `r <= 14` Pure-D Bank!).

Why Monotone-Anchored Works Immediately (Zero `d = 5` / `d = 6` Chaos!):
  - Freezes `rules66`'s `nU = 5` base rules (`schemas[0..2]`): `d = 5` (`0/377`) AND `c = 5`
    5-gram ceiling (`<= 0.60`) stay MATHEMATICALLY INVARIANT!
  - Freezes `rules66`'s `nU = 6` base rules (`schemas[3..8]`) and allows ONLY nonnegative additive
    `nU = 6` collar deltas (`w_k >= 0`): ZERO closed `d = 6` words can ever re-open, and the
    `45` open `(5,6,5)` collar words drop straight toward `0 / 1,505`!
  - Allows FULL signed `nU = 7` and `nU = 8` optimization (both `B₂-Std` and `B₂-Diamond12`
    `fan[2]` receiver-1-ring lookahead, `100%` `validRulePure`, ZERO `R2` `>= 300` vars!).
  - Evaluates EVERY converged solution from scratch across ALL `d = 5..14` + ALL `3,125` 5-grams
    at `SCALE = 10`, `20`, and `60`, plus exact `{5,6,7}`-world vs `deg >= 8` decomposition!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp  # noqa: E402
import eval_r14_bank_on_frontier as ev  # noqa: E402
import run_targeted_mining_loop as rtm  # noqa: E402
import solve_signed_b2_r14_lp as base_lp  # noqa: E402

EXP_BANK_TXT = HERE / "unified_pured_r14_bank_expanded.txt"
OUT_JSON = HERE / "monotone_surgical_lp_results.json"


def build_monotone_basis(include_diamond12: bool) -> tuple[list, list[float], list[tuple[float, float]]]:
    """
    Build clean `Part3B` basis (`0` `R2` vars) with:
      - `schemas[0..2]` (`nU=5`): FROZEN at `rules66` (`lo == hi == w0`)!
      - `schemas[3..8]` (`nU=6` base): FROZEN at `rules66` (`lo == hi == w0`)!
      - New `nU=6` collar rules: nonnegative additive (`[0.0, 0.25]`)!
      - `schemas[9..34]` (`nU=7,8` base) + new `nU=7,8` rules: signed (`[-0.25, +0.25]` around `w0`)!
    """
    full_basis, full_w0 = base_lp.build_basis_schemas(include_diamond12=include_diamond12)

    basis = []
    w0_list = []
    bounds = []
    seen = set()

    def add_item(sc, w0: float, lo: float, hi: float) -> None:
        k = base_lp.schema_key(sc)
        if k in seen:
            return
        if not base_lp.check_schema_b2_valid(sc):
            return
        seen.add(k)
        basis.append(sc)
        w0_list.append(w0)
        bounds.append((lo, hi))

    # First 35 are schemas35
    for idx in range(35):
        sc = full_basis[idx]
        w0 = full_w0[idx]
        if idx < 9:
            # Freeze nU=5 (0..2) and base nU=6 (3..8)
            add_item(sc, w0, w0, w0)
        else:
            # Allow schemas[9..34] (nU=7, 8) to adjust cleanly (e.g. turning down schema[17]/[23]!)
            add_item(sc, w0, max(0.0, w0 - 0.10), w0 + 0.15)

    # Add remaining schemas from full_basis with nU >= 6
    for idx in range(35, len(full_basis)):
        sc = full_basis[idx]
        nU = sc[1]
        if nU == 5:
            continue  # nU=5 frozen in Stage 1!
        elif nU == 6:
            # Nonnegative additive nU=6 collar rules (monotone on d=6!)
            add_item(sc, 0.0, 0.0, 0.25)
        else:
            # Signed nU=7, 8 rules!
            add_item(sc, 0.0, -0.20, 0.20)

    # Add extra surgical `nU=7 -> 7, 8, 9+` pentagon-count patterns to crush remaining d=7 words!
    # For a deg-7 vertex with 1, 2, or 3 pentagons at any positions != 2:
    for rlo, rhi in ((7, 7), (8, 8), (9, 9)):
        for p0 in (0, 1, 3, 4, 5, 6):
            add_item((False, 7, 1, [(".sp", [p0, 5, 5]), (".sp", [2, rlo, rhi])]), 0.0, -0.20, 0.20)
            if include_diamond12 and rlo == 7:
                add_item((False, 7, 1, [(".sp", [p0, 5, 5]), (".sp", [2, 7, 7]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])]), 0.0, -0.20, 0.20)
                add_item((False, 7, 1, [(".sp", [p0, 5, 5]), (".sp", [2, 7, 7]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])]), 0.0, -0.20, 0.20)
                add_item((False, 7, 1, [(".sp", [p0, 5, 5]), (".sp", [2, 7, 7]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])]), 0.0, -0.20, 0.20)
                add_item((False, 7, 1, [(".sp", [p0, 5, 5]), (".sp", [2, 7, 7]), (".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5])]), 0.0, -0.20, 0.20)
                add_item((False, 7, 1, [(".sp", [p0, 5, 5]), (".sp", [2, 7, 7]), (".hat", [3, 5, 5]), (".fan", [2, 1, 5, 5])]), 0.0, -0.20, 0.20)
            if include_diamond12 and rlo == 8:
                add_item((False, 7, 1, [(".sp", [p0, 5, 5]), (".sp", [2, 8, 8]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])]), 0.0, -0.20, 0.20)
                add_item((False, 7, 1, [(".sp", [p0, 5, 5]), (".sp", [2, 8, 8]), (".fan", [2, 1, 6, 9])]), 0.0, -0.20, 0.20)
        # 3-pentagon patterns on nU=7
        triples = [
            (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6),
            (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 4, 5), (0, 4, 6), (0, 5, 6),
            (1, 3, 4), (1, 3, 5), (1, 3, 6), (1, 4, 5), (1, 4, 6), (1, 5, 6),
        ]
        for a, b, c in triples:
            conds = [(".sp", [a, 5, 5]), (".sp", [b, 5, 5]), (".sp", [c, 5, 5]), (".sp", [2, rlo, rhi])]
            add_item((False, 7, 1, conds), 0.0, -0.20, 0.20)
            if include_diamond12 and rlo == 7:
                add_item((False, 7, 1, conds + [(".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])]), 0.0, -0.20, 0.20)
                add_item((False, 7, 1, conds + [(".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])]), 0.0, -0.20, 0.20)
            if include_diamond12 and rlo == 8:
                add_item((False, 7, 1, conds + [(".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])]), 0.0, -0.20, 0.20)
                add_item((False, 7, 1, conds + [(".fan", [2, 1, 6, 9])]), 0.0, -0.20, 0.20)

    # Extra surgical `nU=6` (5,6,5) collar patterns for the 6 pure-{5,6,7} d=6 words (e.g. [5,6,5,6,6,7])
    for s0, s1, s3, s4, s5 in [
        ((6, 6), (5, 5), (6, 6), (6, 6), (5, 5)),
        ((6, 6), (5, 5), (7, 9), (7, 9), (5, 5)),
        ((6, 6), (5, 5), (6, 6), (7, 9), (5, 5)),
        ((6, 6), (5, 5), (7, 9), (6, 6), (5, 5)),
        ((5, 5), (6, 6), (6, 6), (5, 5), (6, 6)),
        ((5, 5), (6, 6), (7, 9), (5, 5), (6, 6)),
        ((5, 5), (5, 5), (6, 6), (6, 6), (5, 5)),
    ]:
        base6 = [
            (".sp", [0, s0[0], s0[1]]), (".sp", [1, s1[0], s1[1]]),
            (".sp", [3, s3[0], s3[1]]), (".sp", [4, s4[0], s4[1]]), (".sp", [5, s5[0], s5[1]]),
        ]
        for rlo, rhi in ((7, 7), (8, 8), (9, 9)):
            add_item((False, 6, 1, base6 + [(".sp", [2, rlo, rhi])]), 0.0, 0.0, 0.25)
            if include_diamond12 and rlo == 7:
                add_item((False, 6, 1, base6 + [(".sp", [2, 7, 7]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])]), 0.0, 0.0, 0.25)
                add_item((False, 6, 1, base6 + [(".sp", [2, 7, 7]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])]), 0.0, 0.0, 0.25)
                add_item((False, 6, 1, base6 + [(".sp", [2, 7, 7]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 6, 9])]), 0.0, 0.0, 0.25)
                add_item((False, 6, 1, base6 + [(".sp", [2, 7, 7]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 5, 5])]), 0.0, 0.0, 0.25)
            if include_diamond12 and rlo == 8:
                add_item((False, 6, 1, base6 + [(".sp", [2, 8, 8]), (".fan", [2, 1, 6, 9])]), 0.0, 0.0, 0.25)

    return basis, w0_list, bounds


def run_monotone_experiment(
    name: str,
    include_diamond12: bool,
    oracle: base_lp.FastExactOracle,
    seed_shells: list[dict],
    max_iters: int = 12,
    focus_non567: bool = True,
) -> dict:
    t0 = time.time()
    basis, w0_list, w_bounds = build_monotone_basis(include_diamond12=include_diamond12)
    K = len(basis)
    unit_rules = base_lp.expand_basis_unit_rules(basis)
    print(f"\n======================================================================")
    print(f"[{name}] Monotone Basis K={K} (nU=5 frozen, nU=6 additive, nU=7,8 signed; diamond12={include_diamond12}, focus_non567={focus_non567})")
    print(f"======================================================================")

    shell_rows: list[np.ndarray] = []
    shell_b0: list[float] = []
    shell_meta: list[dict] = []
    seen_shells: set[tuple] = set()

    def add_shell(d: int, link: list[int], sh: dict[int, int]) -> bool:
        fin = tuple(sorted((int(vc), int(g)) for vc, g in sh.items() if 5 <= int(g) <= 8))
        key = (d, tuple(link), fin)
        if key in seen_shells:
            return False
        seen_shells.add(key)
        sh_int = {int(k): int(v) for k, v in sh.items()}
        shell_rows.append(base_lp.eval_basis_on_shell(unit_rules, d, link, sh_int))
        shell_b0.append(float(6 - d))
        is_567 = (d <= 7 and max(link) <= 7 and all(g <= 7 for _, g in fin))
        shell_meta.append({"d": d, "link": link, "sh": sh_int, "is_567": is_567})
        return True

    for s in seed_shells:
        add_shell(s["d"], s["link"], s["witness_shell"])

    g5_rows: list[np.ndarray] = []
    seen_g5: set[tuple] = set()

    def add_g5(g5: tuple, sh10: dict[int, int]) -> bool:
        key = (g5, tuple(sorted((int(k), int(v)) for k, v in sh10.items())))
        if key in seen_g5:
            return False
        seen_g5.add(key)
        g5_rows.append(base_lp.eval_basis_on_5gram_shell(unit_rules, g5, sh10))
        return True

    # Seed c in {1, 2, 3} (nU = 6, 7, 8 -> 9+) 5-grams; c=0 (nU=5) is already frozen at rules66 <= 0.60!
    for a in (0, 1, 4):
        for b in (0, 1, 4):
            for c in (1, 2, 3):
                for dd in (0, 1, 4):
                    for e in (0, 1, 4):
                        add_g5((a, b, c, dd, e), {})
                        add_g5((a, b, c, dd, e), {101: 5, 102: 5, 206: 5, 207: 5, 208: 5})

    print(f"  Seeded {len(shell_rows)} active shells (d={dict(sorted(Counter(m['d'] for m in shell_meta).items()))}) + {len(g5_rows)} 5-gram cuts")

    def solve_lp() -> tuple[np.ndarray, float, float]:
        n_sh = len(shell_rows)
        n_g5 = len(g5_rows)
        n_vars = 2 * K + 2 + n_sh
        idx_th, idx_t5, idx_e0 = 2 * K, 2 * K + 1, 2 * K + 2

        c_obj = np.zeros(n_vars, dtype=np.float64)
        c_obj[K:2 * K] = 0.005
        if focus_non567:
            c_obj[idx_th] = 200.0
            c_obj[idx_t5] = 10.0
            for r_i in range(n_sh):
                c_obj[idx_e0 + r_i] = 0.5 if shell_meta[r_i]["is_567"] else 8.0
        else:
            c_obj[idx_th] = 50.0
            c_obj[idx_t5] = 50.0
            for r_i in range(n_sh):
                c_obj[idx_e0 + r_i] = 2.0

        n_rows = 2 * n_sh + n_g5 + 2 * K
        A = lil_matrix((n_rows, n_vars), dtype=np.float64)
        b_ub = np.zeros(n_rows, dtype=np.float64)
        rp = 0
        for r_i in range(n_sh):
            vec = shell_rows[r_i]
            for j in np.nonzero(vec)[0]:
                A[rp, j] = vec[j]
            A[rp, idx_e0 + r_i] = -1.0
            b_ub[rp] = -shell_b0[r_i]
            rp += 1
        for r_i in range(n_sh):
            A[rp, idx_e0 + r_i] = 1.0
            A[rp, idx_t5 if (focus_non567 and shell_meta[r_i]["is_567"]) else idx_th] = -1.0
            b_ub[rp] = 0.0
            rp += 1
        for g_i in range(n_g5):
            vec = g5_rows[g_i]
            for j in np.nonzero(vec)[0]:
                A[rp, j] = vec[j]
            b_ub[rp] = 0.60  # exact 0.60 ceiling (rules66 already hits 0.60 on some c=6 5-grams!)
            rp += 1
        for k in range(K):
            A[rp, k] = 1.0
            A[rp, K + k] = -1.0
            b_ub[rp] = w0_list[k]
            rp += 1
            A[rp, k] = -1.0
            A[rp, K + k] = -1.0
            b_ub[rp] = -w0_list[k]
            rp += 1

        bounds = list(w_bounds) + [(0.0, None)] * K + [(0.0, 2.0), (0.0, 2.0)] + [(0.0, 2.0)] * n_sh
        res = linprog(c_obj, A_ub=A.tocsc(), b_ub=b_ub, bounds=bounds, method="highs")
        assert res.success, f"LP failed: {res.message}"
        return res.x[:K], float(res.x[idx_th]), float(res.x[idx_t5])

    history = []
    best = None
    best_w = None

    for it in range(1, max_iters + 1):
        for _ in range(10):
            w_sol, t_hi, t_567 = solve_lp()
            sc60, rls60 = base_lp.build_int_rules_from_weights(basis, w_sol, 60)
            _, max_5g, viols_5g = base_lp.compute_exact_cp5_fast(rls60, 60)
            if max_5g <= 36:
                break
            added_g = sum(1 for g5, sh10, _ in viols_5g[:60] if add_g5(g5, sh10))
            if added_g == 0:
                break

        # Because nU=5 is frozen, d=5 is ALWAYS 0/377; check d=6,7,8 (+ 9,10 every 4th iter)
        degs = (6, 7, 8, 9, 10) if (max_5g <= 36 and (it % 4 == 0 or it == max_iters)) else (6, 7, 8)
        ev_res = oracle.evaluate_rules_exact(rls60, 60, degrees=degs, max_open_store=600)
        obd = ev_res["open_by_d"]
        n_open = ev_res["open_total"]
        n_non7 = sum(cnt for dk, cnt in obd.items() if dk != 7)

        print(
            f"  [Iter {it:2d}] LP(t_hi={t_hi:.5f}, t_567={t_567:.5f}) | sch={len(sc60)} rls={len(rls60)} "
            f"| 5g={max_5g}/36 | OPEN({degs[0]}..{degs[-1]})={n_open} by_d={obd} ({ev_res['elapsed_s']}s)"
        )
        history.append({
            "iter": it, "t_hi": round(t_hi, 6), "t_567": round(t_567, 6),
            "n_schemas": len(sc60), "n_rules": len(rls60), "max_5g": max_5g,
            "degs": list(degs), "open_total": n_open, "open_by_d": obd, "elapsed_s": ev_res["elapsed_s"],
        })

        if max_5g <= 36:
            score = (n_non7, n_open) if focus_non567 else (n_open, n_non7)
            if best is None or score < best["score"]:
                best = {"score": score, "iter": it, "t_hi": t_hi, "t_567": t_567}
                best_w = w_sol.copy()

        if n_open == 0 and max_5g <= 36:
            print("  >>> 0 OPEN WORDS!! RUNNING FULL d=5..14 AUDIT! <<<")
            break

        # Add balanced cuts across every open degree
        added_sh = 0
        by_d_open = defaultdict(list)
        for w in ev_res["open_words"]:
            by_d_open[w["d"]].append(w)
        for dk in sorted(by_d_open.keys()):
            sub_w = sorted(by_d_open[dk], key=lambda w: -w["witness_q"])
            for w in sub_w[:150]:
                if add_shell(w["d"], w["link"], w["witness_shell"]):
                    added_sh += 1
        print(f"    -> +{added_sh} shell cuts (total cuts: {len(shell_rows)} sh, {len(g5_rows)} g5)")
        if added_sh == 0:
            break

    # Final 100% FROM-SCRATCH FULL AUDIT across ALL d = 5..14 + ALL 3,125 5-grams at SCALE = 60, 20, 10!
    audits = {}
    if best_w is not None:
        for sc_val in (60, 20, 10):
            scs, rls = base_lp.build_int_rules_from_weights(basis, best_w, sc_val)
            _, m5g, _ = base_lp.compute_exact_cp5_fast(rls, sc_val)
            cap = (6 * sc_val) // 10
            if m5g <= cap:
                fa = oracle.evaluate_rules_exact(
                    rls, sc_val, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
                )
                audits[f"scale_{sc_val}"] = {"schemas": scs, "audit": fa}
                print(
                    f"\n  [FULL AUDIT SCALE={sc_val:2d}] sch={len(scs)} rls={len(rls)} 5g={fa['max_5g']}/{cap} "
                    f"| ALL d=5..14 ({fa['total_words']} words): OPEN={fa['open_total']} "
                    f"by_d={fa['open_by_d']} | 567_only={fa['has_567_by_d']} ({fa['elapsed_s']}s)"
                )
                print(f"    link_max breakdown: {fa['link_max_by_d']}")
            else:
                print(f"  [FULL AUDIT SCALE={sc_val:2d}] skipped (5g={m5g}>{cap})")

    return {
        "name": name,
        "include_diamond12": include_diamond12,
        "focus_non567": focus_non567,
        "basis_size": K,
        "total_elapsed_s": round(time.time() - t0, 2),
        "history": history,
        "audits": audits,
    }


def main() -> None:
    t_all = time.time()
    oracle = base_lp.FastExactOracle(EXP_BANK_TXT)

    # Quick exact parity self-test on rules66 d=5..8!
    t_st = time.time()
    r66 = rtm.build_rules66()
    st = oracle.evaluate_rules_exact(r66, 10, degrees=(5, 6, 7, 8), check_567=True)
    print(f"[PARITY CHECK rules66 d=5..8] OPEN={st['open_total']} by_d={st['open_by_d']} 567={st['has_567_by_d']} ({time.time()-t_st:.2f}s)")
    assert st["open_by_d"] == {6: 45, 7: 216, 8: 4}, f"Parity mismatch: {st['open_by_d']}"

    m = json.load(open(HERE / "mining_loop_results.json", encoding="utf-8"))
    seed_shells = m["rules66_open"] + m["rules_74_open"]
    print(f"Loaded {len(seed_shells)} post-mining open shells (bank: {EXP_BANK_TXT.name})")

    experiments = {}
    for key, name, d12, focus, iters in [
        ("Monotone_Diamond12_Non567", "Monotone-B2-Diamond12 (Non-567 Focus)", True, True, 12),
        ("Monotone_Std_Non567", "Monotone-B2-Std (No fan[2], Non-567 Focus)", False, True, 10),
        ("Monotone_Diamond12_All", "Monotone-B2-Diamond12 (All-Degree Minimax)", True, False, 12),
    ]:
        res = run_monotone_experiment(name, d12, oracle, seed_shells, max_iters=iters, focus_non567=focus)
        experiments[key] = res
        OUT_JSON.write_text(
            json.dumps({"total_elapsed_s": round(time.time() - t_all, 2), "experiments": experiments}, indent=2),
            encoding="utf-8",
        )
        print(f"  [Saved checkpoint -> {OUT_JSON.name}]")

    print(f"\nALL MONOTONE SURGICAL LP EXPERIMENTS FINISHED in {time.time()-t_all:.1f}s!")


if __name__ == "__main__":
    main()
