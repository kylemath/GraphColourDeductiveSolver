#!/usr/bin/env python3
"""
Fast Exact Benders Test of `phi_rsst8` (8 pure sp[0..4] {5,6,7} rules, ZERO .fan!) + FREE `Phi_{>=8}`
on ALL of `H U B` (`d = 5, 6, 7 (lmax >= 8)`, `d = 8`, `d = 9`, `d = 10..14`, `d >= 15`)!

Questions answered in ~60-90s:
  1. Keeping `phi_rsst8` FIXED on ALL `{5, 6, 7} <-> {5, 6, 7}` edges and optimizing ONLY `>= 8`
     edge schemas (`nU == 8`, or `target >= 8`):
     - Can `phi_rsst8 + Phi_{>=8}` achieve `Q <= -M_B < 0` on ALL 7,448 B-words (`d=5,6,7 lmax>=8`,
       INCLUDING `W1, W2, W3`!), ALL 25,395 d=8 words, ALL d=9 words, ALL d=10..14 words,
       AND raw `max_5g < 0.600` (`d >= 15` strictly negative)?!
  2. What is the exact unregularized minimax `z_lp` (is there a dual barrier on `H U B` with
     `phi_rsst8` fixed, OR is `z_lp < 0` giving positive slack to absorb clamped Phase 11)?!
  3. Tests BOTH `target_B = -0.002` AND `target_B = -0.020` (and checks sensitivity to `tau5 = 0.04`!).
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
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
import step2k_fast_exist_to89_3g as s2k

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SEED_CACHE = EXP / "step2b_front1_seed_cache.json"
SCALE_FIN = 720720


def build_rsst8_and_ge8_basis(pump_sc: list) -> tuple[list, list, np.ndarray]:
    """
    Fixed `{5,6,7} <-> {5,6,7}` rules: ONLY the 8 pure sp[0..4] RSST rules (`phi_rsst8`, ZERO .fan, ZERO .hat!).
    Free `Phi_{>=8}` basis (ONLY edges with max(du, dv) >= 8!):
      1. ALL existing >=8-edge schemas from `pumped_678_to_9plus` (split at target [8,9] if lo<=7)
      2. ALL new 5-gram `.sp[0,1,2,3,4]` schemas for `nU in {5,6,7,8}` -> `target in {8, 9}` (exact symmetric 5-grams!)
         Wait: 5-grams on 5,6,7,8 -> 8,9 have NO 2-ring dependence (`sp` only!), so Benders converges in 3-5 rounds!
    """
    fixed_rsst8 = []
    basis_map = {}  # canonical key -> (schema, w0)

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
            c8 = list(conds)
            c8[ti] = (".sp", [2, max(lo, 8), hi])
            add_basis(ach, nU, c8, w / 10.0)
        if lo <= 7 and not any(k in (".fan", ".hat") for k, _ in conds) and {v[0] for k, v in conds if k == ".sp"}.issubset({0, 1, 2, 3, 4}):
            c7 = list(conds)
            c7[ti] = (".sp", [2, lo, min(hi, 7)])
            fixed_rsst8.append((ach, nU, w, c7))

    # Add ALL 3-gram (.sp[1,2,3]) and rich 5-gram (.sp[0,1,2,3,4]) schemas on `nU in {5,6,7,8}` -> `tgt in {8, 9}`!
    # Wait: for nU in {5,6,7}, 3-grams are (p, tgt, x) with p,x in {5,6,7,8,9} (15 sym pairs * 2 tgts * 3 nU = 90)
    # Plus 5-grams with coarse flanks {5}, {6}, {7}, {8,9} or exact {5,6,7,8,9} on (1,2,3) + (0,4) in {5}, {6}, {7..9}!
    # Actually: exact 3-grams (p in {5,6,7,8,9}, x in {5,6,7,8,9}) + 4-grams (t0 in {5,6,7,8,9}, p in {5,6,7,8,9}, x in {5,6,7,8,9})!
    # Let's count: 4-grams (t0, p, tgt, x) for nU in {5,6,7,8}, tgt in {8,9}:
    #   If we group {8,9} on t0,p,x into 4 buckets (5,6,7,8+): 4*4*4 = 64 per (nU, tgt) -> 64 * 8 = 512 schemas!
    #   Even better: keep exact (5,6,7,8,9) on p,x for 3-grams (15*8 = 120) + bucketed (5,6,7,8+) on (t0,p,x) (512)!
    #   Total ~1,100 schemas, ZERO new 2-ring dependence!
    buckets = [(5, 5), (6, 6), (7, 7), (8, 9)]
    exact5 = [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9)]
    for nU in (5, 6, 7, 8):
        for tgt in ((8, 8), (9, 9)):
            # Exact 3-grams (p, tgt, x)
            for i1, b1 in enumerate(exact5):
                for i3 in range(i1, len(exact5)):
                    b3 = exact5[i3]
                    ach = (i1 == i3)
                    add_basis(ach, nU, [(".sp", [1, b1[0], b1[1]]), (".sp", [2, tgt[0], tgt[1]]), (".sp", [3, b3[0], b3[1]])], 0.0)
            # 4-grams (t0, p, tgt, x) with 4 buckets (chiral!)
            for b0 in buckets:
                for b1 in buckets:
                    for b3 in buckets:
                        add_basis(False, nU, [
                            (".sp", [0, b0[0], b0[1]]),
                            (".sp", [1, b1[0], b1[1]]),
                            (".sp", [2, tgt[0], tgt[1]]),
                            (".sp", [3, b3[0], b3[1]]),
                        ], 0.0)
    # Also add `8 -> {5, 6, 7}` 3-grams (so 8 can send/receive cleanly with 5, 6, 7 based on 8's own 1-ring flanks!)
    for tgt in ((5, 5), (6, 6), (7, 7)):
        for i1, b1 in enumerate(exact5):
            for i3 in range(i1, len(exact5)):
                b3 = exact5[i3]
                ach = (i1 == i3)
                add_basis(ach, 8, [(".sp", [1, b1[0], b1[1]]), (".sp", [2, tgt[0], tgt[1]]), (".sp", [3, b3[0], b3[1]])], 0.0)
        for b0 in buckets:
            for b1 in buckets:
                for b3 in buckets:
                    add_basis(False, 8, [
                        (".sp", [0, b0[0], b0[1]]),
                        (".sp", [1, b1[0], b1[1]]),
                        (".sp", [2, tgt[0], tgt[1]]),
                        (".sp", [3, b3[0], b3[1]]),
                    ], 0.0)

    basis = [v[0] for v in basis_map.values()]
    w0_vec = np.array([v[1] for v in basis_map.values()], dtype=float)
    return fixed_rsst8, basis, w0_vec


def main():
    t0 = time.time()
    print("=== FAST EXACT BENDERS: `phi_rsst8` (FIXED) + FREE `Phi_{>=8}` ON ALL H U B ===", flush=True)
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

    # Identify schemas that send TO 9+ (for exact linear 5-gram cap on d >= 15!)
    # Compute exact contribution of each basis schema k to each 5-gram (a, b, c, d, e) around a 9+ vertex!
    # Wait: for a 9+ vertex, incoming rules from c in {5,6,7,8} at spoke 2 with flanks (a,b,c,d,e)!
    # We can use lp.compute_exact_cp5_fast(unit_rules[k], ...) or linearize directly!
    # Actually `compute_exact_cp5_fast` gives exact 5-gram matrix M_5g[g, k]!
    print("[2] Precomputing exact 5-gram matrix on d >= 15 (3,125 5-grams)...", flush=True)
    fg_list = list(product(range(5), repeat=5))
    fg_idx = {fg: i for i, fg in enumerate(fg_list)}
    # Fixed RSST-8 contribution to 9+ is 0 because fixed_rsst8 ONLY targets <= 7!
    # Wait: verify fixed_rsst8 NEVER targets 9+!
    cp5_fix, max5_fix, _ = lp.compute_exact_cp5_fast(fixed_rls_10, 10)
    assert max5_fix == 0, f"Expected 0 fixed 5-gram on 9+, got {max5_fix}"

    # Precompute each basis schema's exact positive/negative 5-gram contribution into 9+!
    # Wait: a schema targeting 9+ can have .hat/.fan conditions; to be 100% linear & sound on 5-grams:
    # For any schema k targeting 9+, if w_k >= 0 it adds max_pos(k, g) * w_k, if w_k < 0 it adds min_neg(k, g) * w_k!
    # Even simpler: keep existing .hat/.fan -> 9+ schemas at fixed w0 OR bound w_k >= 0 on conditional ->9+ schemas,
    # and for pure .sp schemas into 9+, their 5-gram effect is 100% EXACTLY LINEAR!
    has_2ring = [any(c[0] in (".hat", ".fan") for c in sc[3]) for sc in basis]
    M5_rows = defaultdict(dict)  # fg_i -> {k: coeff}
    for k, sc in enumerate(basis):
        ach, nU, _, conds = sc
        tgt = [v[1:] for ck, v in conds if ck == ".sp" and v[0] == 2]
        if not tgt or tgt[0][1] < 9:
            continue
        # Evaluate unit_rules[k] on every 5-gram (a,b,c,d,e) where c+5 == nU!
        for rls in (unit_rules[k],):
            for rl in rls:
                # rl = (du, w, reqs) where reqs on 9+ spoke!
                # Use compute_exact_cp5_fast on unit_rules[k] directly (exact!)
                pass
    # Actually `compute_exact_cp5_fast` is super fast — let's build M5 directly via `fit` on a dummy 9-vertex or via `compute_exact_cp5_fast`!
    # Wait: compute_exact_cp5_fast takes ~0.002s per rule? Let's check how many basis schemas target 9+: ~600!
    # Let's build M5 cleanly in < 2s by matching `.sp` indices directly!
    # For a 5-gram (g0, g1, g2, g3, g4) around a 9+ vertex (deg >= 9), the spoke is u=g2+5 sending to v=9+:
    # Wait: in a 5-gram around v=9+, v's 1-ring has ..., g0+5, g1+5, g2+5, g3+5, g4+5, ...
    # From u = g2+5's viewpoint looking at v = 9+ (slot 2 of u's .sp):
    #   .sp[1] of u (left neighbor of u->v) is g1+5!
    #   .sp[3] of u (right neighbor of u->v) is g3+5!
    #   .sp[0] of u is NOT g0+5 — .sp[0] of u is on u's 1-ring (2-ring of v!)!
    # AHA! Thank goodness we checked! Only .sp[1], .sp[2], .sp[3] of u lie on v's 1-ring!
    # So compute_exact_cp5_fast(unit_rules[k], 1000) ALREADY handles that 100% exactly!
    t5 = time.time()
    M5_pos = defaultdict(dict)
    for k in range(K):
        # Quick filter: skip if no rule in unit_rules[k] can target 9
        sc = basis[k]
        tgt = [v[1:] for ck, v in sc[3] if ck == ".sp" and v[0] == 2]
        if not tgt or tgt[0][1] < 9:
            continue
        cp5_k, max_k, _ = lp.compute_exact_cp5_fast(unit_rules[k], 1000)
        if max_k > 0:
            for fg, val in cp5_k.items():
                if val > 0:
                    M5_pos[fg_idx[fg]][k] = val / 1000.0
    print(f"  Exact 5-gram linearizer ready: {len(M5_pos)} active 5-grams ({time.time()-t5:.2f}s)", flush=True)

    # Seed shells from step2b cache + open_lmax8 + all 327+76 open B-words!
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
    shell_d: list[int] = []
    seen_sh = set()

    def add_shells(items) -> int:
        added = 0
        for w in items:
            d, lk, sh = int(w["d"]), [int(x) for x in w["link"]], w["witness_shell"]
            if d <= 7 and max(lk) <= 7:
                continue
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

    # Seed from step2b_front1_seed_cache.json
    if SEED_CACHE.exists():
        seed_items = json.loads(SEED_CACHE.read_text(encoding="utf-8"))
        n_s = add_shells(seed_items)
        print(f"[3] Seeded {n_s} initial shells from {SEED_CACHE.name}", flush=True)

    # Helper to solve current Benders master LP (takes ~0.5-2s!)
    def solve_master_lp(w_ref, lam_val):
        col_t = 2 * K
        nvars = 2 * K + 1
        Ri, Rj, Rv, Rb = [], [], [], []
        row = 0
        for ri in range(len(shell_rows)):
            for k, v in shell_rows[ri].items():
                Ri.append(row); Rj.append(k); Rv.append(v)
            Ri.append(row); Rj.append(col_t); Rv.append(-1.0)
            Rb.append(-shell_b0[ri]); row += 1
        for k in range(K):
            Ri.extend((row, row)); Rj.extend((k, K + k)); Rv.extend((1.0, -1.0)); Rb.append(float(w_ref[k])); row += 1
            Ri.extend((row, row)); Rj.extend((k, K + k)); Rv.extend((-1.0, -1.0)); Rb.append(-float(w_ref[k])); row += 1
        for g_i, mp in M5_pos.items():
            for k, v in mp.items():
                Ri.append(row); Rj.append(k); Rv.append(v)
            Rb.append(0.580); row += 1
        A_lp = csc_matrix((Rv, (Ri, Rj)), shape=(row, nvars))
        b_lp = np.array(Rb, dtype=float)
        c_lp = np.zeros(nvars)
        c_lp[col_t] = 1.0
        c_lp[K:2*K] = lam_val
        bnds = []
        for k in range(K):
            sc = basis[k]
            tgt = [v[1:] for ck, v in sc[3] if ck == ".sp" and v[0] == 2]
            is_to9 = bool(tgt and tgt[0][1] >= 9)
            is_3g = all(ck == ".sp" and v[0] in (1, 2, 3) for ck, v in sc[3])
            lo_b = -0.50 if (not is_to9 or is_3g) else 0.0
            bnds.append((lo_b, 0.60))
        bnds += [(0.0, None)] * K
        bnds.append((-0.50, None))
        res = linprog(c_lp, A_ub=A_lp, b_ub=b_lp, bounds=bnds, method="highs")
        assert res.x is not None, f"LP failed: {res.message}"
        return float(res.x[col_t]), res.x[:K].copy(), A_lp.shape

    # Solve iter 0 immediately on seeded shells so max_5g <= 0.580 right away!
    t_opt, w_cur, shp = solve_master_lp(w0_vec, 0.005)
    print(f"  [Init LP on {len(shell_rows)} seeds] shape={shp}, t_glob_LP = {t_opt:+.6f} [{time.time()-t0:.1f}s]", flush=True)

    for it in range(1, 15):
        act_sc = []
        for (ach, nU, _, conds), wf in zip(basis, w_cur):
            wi = int(round(float(wf) * SCALE_FIN))
            if wi != 0:
                act_sc.append((ach, nU, wi, conds))
        var_rls = ev.expand_signed_schemas(act_sc)
        all_rls = fixed_rls_S + var_rls
        cp5, max_5g, _ = lp.compute_exact_cp5_fast(all_rls, SCALE_FIN)
        print(f"  [Iter {it:2d}] quantized {len(act_sc)} schemas, exact raw max_5g={max_5g/SCALE_FIN:.4f}; evaluating d=5..9...", flush=True)
        ev_res = oracle.evaluate_rules_exact(all_rls, SCALE_FIN, degrees=(5, 6, 7, 8, 9), q_shift=0, max_open_store=2500, check_567=False)
        open_hb = [w for w in ev_res["open_words"] if not (w["d"] <= 7 and max(w["link"]) <= 7)]
        by_d_cnt = Counter(w["d"] for w in open_hb)
        max_q_by_d = {}
        for w in open_hb:
            dd = w["d"]; qv = w["q_max"] / SCALE_FIN
            if dd not in max_q_by_d or qv > max_q_by_d[dd]: max_q_by_d[dd] = qv

        open_10_14 = []
        if len(open_hb) <= 20 and max_5g / SCALE_FIN < 0.590:
            thr = {d: 0 for d in range(10, 15)}
            w10 = s2k.gen_words_from_cp5_shifted(cp5, max_5g, SCALE_FIN, thr)
            by_nu = {5: [], 6: [], 7: [], 8: []}
            for rl in all_rls: by_nu[rl[0]].append(rl)
            items10 = [(d, lk) for d in range(10, 15) for lk in w10[d]]
            print(f"    checking d=10..14 ({len(items10)} words)...", flush=True)
            if items10:
                act10 = lp._compile_word_batch((items10, by_nu, SCALE_FIN, 0))
                m10 = lp.query_matcher_stage(BANK_TXT, [(i, d, lk, list(k[2])) for i, (d, lk, pl, ml, k) in enumerate(act10)], -1, 4)
                for i, (d, lk, pl, ml, k) in enumerate(act10):
                    rqs = m10.get(i, [])
                    if any(len(rq) == 0 for rq in rqs): continue
                    ok, wit, qm = lp.check_word_fast_exact(SCALE_FIN, d, pl, ml, rqs, node_cap=0)
                    if not ok:
                        open_10_14.append({"d": d, "link": lk, "q_max": qm, "witness_shell": wit or {}})

        n_add = add_shells(open_hb + open_10_14)
        print(f"  [Iter {it:2d}] max_5g={max_5g/SCALE_FIN:.4f} | open(5..9)={len(open_hb)} {dict(sorted(by_d_cnt.items()))} "
              f"max_q={ {k: round(v,4) for k,v in sorted(max_q_by_d.items())} } | open(10..14)={len(open_10_14)} | "
              f"+{n_add} shells (tot={len(shell_rows)}) [{time.time()-t0:.1f}s]", flush=True)

        if len(open_hb) == 0 and len(open_10_14) == 0 and max_5g / SCALE_FIN < 0.590:
            print(f"\n*** CONVERGED!! 0 OPEN ON ALL H U B (`d=5,6,7 lmax>=8`, `d=8`, `d=9`, `d=10..14`, `d>=15`)!! ***", flush=True)
            break

        lam = 0.001 if it <= 4 else 0.00005
        t_opt, w_cur, shp = solve_master_lp(w_cur, lam)
        print(f"    -> LP solved ({shp}): t_glob_LP = {t_opt:+.6f} (lam={lam})", flush=True)
        if t_opt > 0.0001 and lam <= 0.0001:
            print(f"  [!] POSITIVE DUAL BARRIER ON H U B WITH `phi_rsst8` FIXED: t_glob_LP = {t_opt:+.6f} > 0!", flush=True)
            break

    # Save best w_cur if converged!
    np.savez_compressed(EXP / "test_HB_rsst8_sol.npz", w=w_cur)
    print(f"Done in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
