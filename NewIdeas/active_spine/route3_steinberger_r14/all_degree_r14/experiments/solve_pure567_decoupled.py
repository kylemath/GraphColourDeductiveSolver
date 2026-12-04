#!/usr/bin/env python3
"""
Exact Decoupled Pure-{5,6,7} `Part3B` (`0`-R2 `valid_rule_pure`) Benders Cutting-Plane LP
with dynamic Double-1-Ring + flanking (hat1/hat4/fan1/fan3) column generation!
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
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
CKPT_IN = OUT_DIR / "refined_cdcl_checkpoint.json"
OUT_JSON = OUT_DIR / "pure567_decoupled_lp_results.json"


def enumerate_pure567_canonical_words() -> list[tuple[int, list[int]]]:
    out = []
    for d in (5, 6, 7):
        seen = set()
        for tup in product((5, 6, 7), repeat=d):
            rots = [tup[k:] + tup[:k] for k in range(d)]
            rev = tup[::-1]
            rots += [rev[k:] + rev[:k] for k in range(d)]
            can = min(rots)
            if can not in seen:
                seen.add(can)
                out.append((d, list(can)))
    return out


def make_p567_conds(
    du: int,
    dv: int,
    sp_u: list[int],
    hat2: tuple[int, int] = (5, 7),
    hat3: tuple[int, int] = (5, 7),
    fan2: list[tuple[int, int]] | None = None,
    hat1: tuple[int, int] | None = None,
    hat4: tuple[int, int] | None = None,
    fan1: list[tuple[int, int]] | None = None,
    fan3: list[tuple[int, int]] | None = None,
) -> list:
    assert len(sp_u) == du and sp_u[2] == dv
    conds = [(".sp", [j, sp_u[j], sp_u[j]]) for j in range(du)]
    conds.append((".hat", [2, hat2[0], hat2[1]]))
    conds.append((".hat", [3, hat3[0], hat3[1]]))
    nf2 = max(0, dv - 5)
    f2 = list(fan2) if fan2 is not None else [(5, 7)] * nf2
    for fi, (lo, hi) in enumerate(f2):
        conds.append((".fan", [2, fi, lo, hi]))
    if hat1 is not None:
        conds.append((".hat", [1, hat1[0], hat1[1]]))
    if hat4 is not None:
        conds.append((".hat", [4 % du, hat4[0], hat4[1]]))
    if fan1 is not None:
        for fi, (lo, hi) in enumerate(fan1):
            conds.append((".fan", [1, fi, lo, hi]))
    if fan3 is not None:
        for fi, (lo, hi) in enumerate(fan3):
            conds.append((".fan", [3, fi, lo, hi]))
    return conds


def main():
    t0 = time.time()
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    ckpt = json.load(open(CKPT_IN, encoding="utf-8"))
    ckpt_sc = [
        (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
        for sc in ckpt["final_schemas"]
    ]
    SCALE = 1000
    base_sc = [(ach, nU, w * 100, conds) for ach, nU, w, conds in ckpt_sc]
    _, base_rls = lp.build_int_rules_from_weights(
        [(ach, nU, 1, conds) for ach, nU, _, conds in base_sc],
        [w / float(SCALE) for _, _, w, _ in base_sc],
        SCALE,
    )

    all_p567 = enumerate_pure567_canonical_words()
    # Find ALL alive pure-{5,6,7} words (huge q_shift so every word with ANY alive 2-ball shell shows up!)
    alive_res = p2a.eval_word_subset_fast(oracle, base_rls, SCALE, all_p567, q_shift=50000)
    alive_words = [(w["d"], w["link"]) for w in alive_res]
    print(
        f"Alive pure-{{5,6,7}} canonical words: {len(alive_words)}/{len(all_p567)} "
        f"by_d={dict(Counter(d for d, _ in alive_words))} ({time.time()-t0:.1f}s)",
        flush=True,
    )

    open0 = p2a.eval_word_subset_fast(oracle, base_rls, SCALE, alive_words, q_shift=0)
    print(f"Baseline checkpoint: pure-{{5,6,7}} OPEN = {len(open0)}/{len(alive_words)} by_d={dict(Counter(w['d'] for w in open0))}", flush=True)
    n_2ring_ge8 = sum(1 for w in open0 if any(v >= 8 for v in w["witness_shell"].values()))
    print(f"  -> Of {len(open0)} baseline open witnesses, {n_2ring_ge8} have at least one 2-ring var >= 8!", flush=True)

    # Basis management with dynamic column generation!
    basis = []
    basis_seen = set()
    by_quad = defaultdict(list)

    def add_sc(du: int, conds: list) -> int | None:
        sc = (False, du, 1, conds)
        k = lp.schema_key(sc)
        if k in basis_seen:
            return None
        if not lp.check_schema_b2_valid(sc):
            return None
        idx = len(basis)
        basis_seen.add(k)
        basis.append(sc)
        _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
        for rl in rls_k:
            du_r, w_r, su_r = rl
            by_quad[(du_r, su_r[2][0][0], su_r[1][0][0], su_r[3][0][0])].append((idx, rl))
        return idx

    # Seed compact basis ONLY on alive pure-{5,6,7} words
    for d, link in alive_words:
        for i in range(d):
            dv = link[i]
            sp_u = [link[(i + j - 2) % d] for j in range(d)]
            nf2 = max(0, dv - 5)
            add_sc(d, make_p567_conds(d, dv, sp_u))
            for g in (5, 6, 7):
                add_sc(d, make_p567_conds(d, dv, sp_u, hat2=(g, g)))
                add_sc(d, make_p567_conds(d, dv, sp_u, hat3=(g, g)))
                for fi in range(nf2):
                    f2 = [(5, 7)] * nf2
                    f2[fi] = (g, g)
                    add_sc(d, make_p567_conds(d, dv, sp_u, fan2=f2))
            for g2 in (5, 6, 7):
                for g3 in (5, 6, 7):
                    add_sc(d, make_p567_conds(d, dv, sp_u, hat2=(g2, g2), hat3=(g3, g3)))
            for rng in [(5, 5), (6, 6), (7, 7), (8, 9)]:
                add_sc(d, make_p567_conds(d, dv, sp_u, hat1=rng))
                add_sc(d, make_p567_conds(d, dv, sp_u, hat4=rng))

    print(f"Initial compact pure-{{5,6,7}} basis: K={len(basis)} schemas ({time.time()-t0:.1f}s)", flush=True)

    base_by_du = defaultdict(list)
    for rl in base_rls:
        base_by_du[rl[0]].append(rl)

    shell_rows = []
    shell_b0 = []
    shell_meta = []
    shell_keys = set()

    def eval_rule_list_on_shell(d: int, link: list[int], sh: dict[int, int], new_cols: list[int]):
        fit = gfp._make_sym_fitter(d, link)
        # Collect rules only for new_cols
        sub_quad = defaultdict(list)
        for k in new_cols:
            _, rls_k = lp.build_int_rules_from_weights([basis[k]], [1.0], 1)
            for rl in rls_k:
                du_r, _, su_r = rl
                sub_quad[(du_r, su_r[2][0][0], su_r[1][0][0], su_r[3][0][0])].append((k, rl))
        delta = defaultdict(float)
        for is_out in (True, False):
            sgn = -1.0 if is_out else 1.0
            for i in range(d):
                if is_out:
                    du_t, dv_t = d, link[i]
                    j1_t, j3_t = link[(i - 1) % d], link[(i + 1) % d]
                else:
                    du_t, dv_t = link[i], d
                    j1_t, j3_t = link[(i + 1) % d], link[(i - 1) % d]
                for k, rl in sub_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w_r, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        delta[k] += sgn * w_r
        return delta

    def harvest_exact_cols_from_shell(d: int, link: list[int], sh: dict[int, int]) -> list[int]:
        """Dynamically add exact Double-1-Ring (+hat1/hat4/fan1/fan3) pure-{5,6,7} columns matching this shell!"""
        new_cols = []
        for i in range(d):
            dv = link[i]
            h2 = sh.get(100 + (i - 1) % d, 9)
            h3 = sh.get(100 + i, 9)
            nf2 = max(0, dv - 5)
            f2 = [sh.get(200 + 3 * i + fi, 9) for fi in range(nf2)]
            if h2 > 7 or h3 > 7 or any(x > 7 for x in f2):
                continue
            sp_u = [link[(i + j - 2) % d] for j in range(d)]
            c_idx = add_sc(d, make_p567_conds(d, dv, sp_u, hat2=(h2, h2), hat3=(h3, h3), fan2=[(x, x) for x in f2]))
            if c_idx is not None:
                new_cols.append(c_idx)
            # Also add +hat1, +hat4 exact on top of exact Double-1-Ring!
            h1 = sh.get(100 + (i - 2) % d, 9)
            h4 = sh.get(100 + (i + 1) % d, 9)
            r_h1 = (h1, h1) if h1 <= 7 else (8, 9)
            r_h4 = (h4, h4) if h4 <= 7 else (8, 9)
            for kw in ({"hat1": r_h1}, {"hat4": r_h4}, {"hat1": r_h1, "hat4": r_h4}):
                c_idx = add_sc(d, make_p567_conds(d, dv, sp_u, hat2=(h2, h2), hat3=(h3, h3), fan2=[(x, x) for x in f2], **kw))
                if c_idx is not None:
                    new_cols.append(c_idx)
            # Also add fan1, fan3 if wL or wR in {6,7}
            wL_i = (i - 1) % d
            wR_i = (i + 1) % d
            if link[wL_i] in (6, 7):
                f1 = [sh.get(200 + 3 * wL_i + fi, 9) for fi in range(link[wL_i] - 5)]
                r_f1 = [(x, x) if x <= 7 else (8, 9) for x in f1]
                c_idx = add_sc(d, make_p567_conds(d, dv, sp_u, hat2=(h2, h2), hat3=(h3, h3), fan2=[(x, x) for x in f2], fan1=r_f1))
                if c_idx is not None:
                    new_cols.append(c_idx)
            if link[wR_i] in (6, 7):
                f3 = [sh.get(200 + 3 * wR_i + fi, 9) for fi in range(link[wR_i] - 5)]
                r_f3 = [(x, x) if x <= 7 else (8, 9) for x in f3]
                c_idx = add_sc(d, make_p567_conds(d, dv, sp_u, hat2=(h2, h2), hat3=(h3, h3), fan2=[(x, x) for x in f2], fan3=r_f3))
                if c_idx is not None:
                    new_cols.append(c_idx)
        return new_cols

    def shell_eval_full(d: int, link: list[int], sh: dict[int, int]):
        fit = gfp._make_sym_fitter(d, link)
        q_base = (d - 6) * SCALE
        for is_out in (True, False):
            for i in range(d):
                du_t = d if is_out else link[i]
                for rl in base_by_du.get(du_t, ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        q_base += (-w if is_out else w)
        row = defaultdict(float)
        for is_out in (True, False):
            sgn = -1.0 if is_out else 1.0
            for i in range(d):
                if is_out:
                    du_t, dv_t = d, link[i]
                    j1_t, j3_t = link[(i - 1) % d], link[(i + 1) % d]
                else:
                    du_t, dv_t = link[i], d
                    j1_t, j3_t = link[(i + 1) % d], link[(i - 1) % d]
                for k, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w_r, conds = f
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in conds):
                        row[k] += sgn * w_r
        return q_base / float(SCALE), {k: v for k, v in row.items() if abs(v) > 1e-12}

    def add_shells_batch(items: list[tuple[int, list[int], dict[int, int]]]) -> int:
        # First harvest any new columns across the batch
        new_cols = []
        to_add = []
        for d, link, sh in items:
            sh_i = {int(k): int(v) for k, v in sh.items()}
            sk = (d, tuple(link), tuple(sorted(sh_i.items())))
            if sk in shell_keys:
                continue
            shell_keys.add(sk)
            new_cols.extend(harvest_exact_cols_from_shell(d, link, sh_i))
            to_add.append((d, link, sh_i))
        # Backfill new columns into existing shells!
        if new_cols and shell_rows:
            for si, sm in enumerate(shell_meta):
                dlt = eval_rule_list_on_shell(sm["d"], sm["link"], sm["sh"], new_cols)
                for k, v in dlt.items():
                    if abs(v) > 1e-12:
                        shell_rows[si][k] = shell_rows[si].get(k, 0.0) + v
        # Evaluate new shells on full basis
        for d, link, sh_i in to_add:
            b0, r = shell_eval_full(d, link, sh_i)
            shell_rows.append(r)
            shell_b0.append(b0)
            shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
        return len(to_add)

    seed_items = [(w["d"], w["link"], w["witness_shell"]) for w in alive_res]
    seed_items += [(w["d"], w["link"], w["witness_shell"]) for w in open0]
    add_shells_batch(seed_items)
    print(f"Seeded {len(shell_rows)} shells, K={len(basis)} schemas ({time.time()-t0:.1f}s)!", flush=True)

    def solve_lp_pure567(l1_pen: float = 1e-4):
        K = len(basis)
        n_sh = len(shell_rows)
        idx_t = K
        idx_l1 = K + 1
        n_var = 2 * K + 1

        c = np.zeros(n_var)
        c[idx_t] = 1.0
        c[idx_l1:] = l1_pen

        rows_i, cols_j, vals = [], [], []
        rhs = []
        rid = 0
        for si in range(n_sh):
            for k, v in shell_rows[si].items():
                rows_i.append(rid); cols_j.append(k); vals.append(v)
            rows_i.append(rid); cols_j.append(idx_t); vals.append(-1.0)
            rhs.append(-shell_b0[si])
            rid += 1
        for k in range(K):
            rows_i.append(rid); cols_j.append(k); vals.append(1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1
            rows_i.append(rid); cols_j.append(k); vals.append(-1.0)
            rows_i.append(rid); cols_j.append(idx_l1 + k); vals.append(-1.0)
            rhs.append(0.0); rid += 1

        A = csc_matrix((vals, (rows_i, cols_j)), shape=(rid, n_var))
        bounds = [(-15.0, 15.0)] * K + [(-0.005, 50.0)] + [(0.0, 15.0)] * K
        res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
        assert res.success, f"LP failed: {res.message}"
        dual = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)
        return res.x[:K], float(res.x[idx_t]), dual

    best_open = len(open0)
    best_delta_sc = []
    history = []

    for it in range(1, 51):
        dw, t_val, dual = solve_lp_pure567(l1_pen=1e-4 if it <= 25 else 1e-5)
        delta_sc, delta_rls = lp.build_int_rules_from_weights(basis, dw, SCALE)
        comb_rls = base_rls + delta_rls
        open_w = p2a.eval_word_subset_fast(oracle, comb_rls, SCALE, alive_words, q_shift=0)
        by_d = Counter(w["d"] for w in open_w)
        n_ge8 = sum(1 for w in open_w if any(v >= 8 for v in w["witness_shell"].values()))
        top_dual = sorted([(float(dual[i]), i) for i in range(len(dual)) if dual[i] > 1e-4], reverse=True)
        print(
            f"[Iter {it:2d}] t_LP={t_val:+.6f} | K={len(basis)} +sch={len(delta_sc):4d} | pure567 OPEN={len(open_w):2d}/{len(alive_words)} "
            f"by_d={dict(by_d)} (2ring>=8:{n_ge8}) | sh={len(shell_rows)} dual={len(top_dual)}",
            flush=True,
        )
        history.append({"iter": it, "t_lp": round(t_val, 6), "K": len(basis), "delta_sch": len(delta_sc), "open": len(open_w), "by_d": dict(by_d), "shells": len(shell_rows)})

        if len(open_w) < best_open:
            best_open = len(open_w)
            best_delta_sc = delta_sc

        if len(open_w) == 0:
            print("\n*** BOOM!! 0 / 329 PURE-{5,6,7} OPEN WORDS WITH IDENTICALLY ZERO SEAM LEAKAGE!! ***", flush=True)
            best_open = 0
            best_delta_sc = delta_sc
            break

        added = add_shells_batch([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
        if added == 0:
            print(f"\nConverged at t_LP={t_val:+.6f} with {len(open_w)} open words! Top dual support:", flush=True)
            for wg, idx in top_dual[:20]:
                sm = shell_meta[idx]
                ge8_keys = {k: v for k, v in sm["sh"].items() if v >= 8}
                print(f"  w={wg:.4f} d={sm['d']} link={sm['link']} b0={shell_b0[idx]:+.3f} ge8={ge8_keys}", flush=True)
            break

    if best_delta_sc:
        _, best_delta_rls = lp.build_int_rules_from_weights(
            [(ach, nU, 1, conds) for ach, nU, _, conds in best_delta_sc],
            [w / float(SCALE) for _, _, w, _ in best_delta_sc],
            SCALE,
        )
        _, max_5g, _ = lp.compute_exact_cp5_fast(base_rls + best_delta_rls, SCALE)
        print(f"Invariance check: max_5g = {max_5g}/600 (base was 600/600)", flush=True)

    OUT_JSON.write_text(json.dumps({
        "best_open_pure567": best_open,
        "scale": SCALE,
        "bank_size": 11667,
        "n_delta_schemas": len(best_delta_sc),
        "history": history,
        "delta_schemas": best_delta_sc,
    }, indent=2), encoding="utf-8")
    print(f"Saved {OUT_JSON.name} in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
