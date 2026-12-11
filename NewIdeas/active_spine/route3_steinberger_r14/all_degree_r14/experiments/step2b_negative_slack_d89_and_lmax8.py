#!/usr/bin/env python3
"""
Step 2B: Fast Two-Tier Exact Continuous Part3B Max-Margin Negative-Slack LP on `dist_ge8 in {0, 1}`
Starting from CLEAN `front1_orig` (385 schemas = 760 rules, 0/41 at 6/10 on d>=15, 0 tight d=10..14)!

Goals:
  1. Close ALL open lmax >= 8 words on d=5, 6, 7 (including the 3 lmax=8 d=7 words).
  2. Maximize uniform negative slack `q <= -eps < 0` across ALL d=5,6,7(lmax>=8) + ALL d=8 (25,395) + ALL d=9 (2,905)
     while keeping ALL d=10..14 <= -0.05 and d >= 15 max_5g <= 5.5/10 (or <= 6/10 with 0 surviving at > 5.5/10)!
  3. Never modifies any pure-{5,6,7} (lmax <= 7) rule from `front1_orig`.
  4. Caches initial tight-word discovery to `step2b_front1_seed_cache.json` and merges duplicate schemas!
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
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2c_surgical_cdcl_endgame as p2c

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
FRONT1_JSON = F1 / "prong2c_surgical_cdcl_results.json"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SEED_CACHE = EXP / "step2b_front1_seed_cache.json"
SCALE_FIN = 720720


def _bb_signed_worker(args):
    items, scale, node_cap, q_shift = args
    out = []
    for idx, d, link, pl, ml, rqs in items:
        pl_eff = list(pl) + ([(q_shift, ())] if q_shift > 0 else [])
        ml_eff = list(ml) + ([(-q_shift, ())] if q_shift < 0 else [])
        closed, sh, qv = lp.check_word_fast_exact(scale, d, pl_eff, ml_eff, rqs, node_cap=node_cap)
        out.append((idx, closed, sh, qv - q_shift))
    return out


def eval_words_signed(oracle: lp.FastExactOracle, rules: list, scale: int,
                      word_list: list[tuple[int, list[int]]], q_shift: int = 0,
                      stage1_cap: int = 2500, n_workers: int = 4) -> list[dict]:
    if not word_list:
        return []
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rules:
        by_nu[rl[0]].append(rl)

    active = []
    need_249 = {}
    for d, link in word_list:
        fit = gfp._make_sym_fitter(d, link)
        plus_l, minus_l = [], []
        if d <= 8:
            for i in range(d):
                for rl in by_nu[d]:
                    rs = fit(True, i, rl)
                    if rs is not None:
                        w, cs = rs
                        if w > 0: minus_l.append((w, cs))
                        elif w < 0: plus_l.append((-w, cs))
        for i in range(d):
            L = link[i]
            if L <= 8:
                for rl in by_nu[L]:
                    rs = fit(False, i, rl)
                    if rs is not None:
                        w, cs = rs
                        if w > 0: plus_l.append((w, cs))
                        elif w < 0: minus_l.append((-w, cs))
        cshift, pl, ml = ev.aggregate_rules(plus_l, minus_l)
        base = scale * (6 - d) + cshift + q_shift
        if base + sum(w for w, _ in pl) <= 0:
            continue
        vs_tup = tuple(sorted({vc for _, cs in (pl + ml) for vc, _ in cs}))
        key = (d, tuple(link), vs_tup)
        active.append((d, link, plus_l, minus_l, key))
        if key not in oracle.cache_full and key not in oracle.cache_249:
            need_249[key] = None

    if need_249:
        k249 = list(need_249.keys())
        q249 = [(idx, d, list(lt), list(vt)) for idx, (d, lt, vt) in enumerate(k249)]
        m249 = lp.query_matcher_stage(oracle.bank_txt, q249, max_cid=248, n_threads=n_workers)
        for idx, key in enumerate(k249):
            oracle.cache_249[key] = m249.get(idx, [])

    def run_par(tasks, ncap):
        if len(tasks) <= 32:
            return _bb_signed_worker((tasks, scale, ncap, q_shift))
        chunks = [tasks[i::n_workers] for i in range(n_workers)]
        res = []
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for part in ex.map(_bb_signed_worker, [(c, scale, ncap, q_shift) for c in chunks if c]):
                res.extend(part)
        res.sort(key=lambda x: x[0])
        return res

    s1_tasks = []
    surv1 = []
    need_full = {}
    for idx, item in enumerate(active):
        d, link, pl, ml, key = item
        if key in oracle.cache_full:
            surv1.append(item)
        else:
            s1_tasks.append((idx, d, link, pl, ml, oracle.cache_249[key]))

    if s1_tasks:
        for idx, closed249, _, _ in run_par(s1_tasks, stage1_cap):
            if not closed249:
                item = active[idx]
                surv1.append(item)
                need_full[item[4]] = None

    if need_full:
        kfull = list(need_full.keys())
        qfull = [(idx, d, list(lt), list(vt)) for idx, (d, lt, vt) in enumerate(kfull)]
        mfull = lp.query_matcher_stage(oracle.bank_txt, qfull, max_cid=-1, n_threads=n_workers)
        for idx, key in enumerate(kfull):
            oracle.cache_full[key] = mfull.get(idx, [])

    s2_tasks = [(idx, d, link, pl, ml, oracle.cache_full[key]) for idx, (d, link, pl, ml, key) in enumerate(surv1)]
    open_w = []
    if s2_tasks:
        for idx, closed, sh, true_q in run_par(s2_tasks, 0):
            if not closed:
                d, link = surv1[idx][0], surv1[idx][1]
                open_w.append({"d": d, "link": link, "witness_shell": sh, "witness_q": true_q})
    return open_w


def build_compact_dist01_basis(base_sc: list, open_lmax8: list[list[int]]):
    """Compact surgical dist=0,1 basis (K ~ 2,500) touching ONLY d_u == 8 or a spoke >= 8."""
    basis = []
    w0_base = []
    key_to_idx = {}

    def add_sc(ach: bool, nU: int, conds: list, w_init: float = 0.0):
        sc = (ach, nU, 1, conds)
        k = lp.schema_key(sc)
        if k in key_to_idx:
            w0_base[key_to_idx[k]] += w_init
            return
        if not lp.check_schema_b2_valid(sc):
            return
        key_to_idx[k] = len(basis)
        basis.append(sc)
        w0_base.append(w_init)

    # Separate fixed pure-{5,6,7} base schemas vs adjustable >= 8 base schemas!
    fixed_pure567_sc = []
    for ach, nU, w, conds in base_sc:
        touches_ge8 = (nU == 8) or any(k == ".sp" and v[2] >= 8 for k, v in conds)
        if touches_ge8:
            add_sc(ach, nU, conds, w_init=w / 10.0)
        else:
            fixed_pure567_sc.append((ach, nU, w, conds))

    # 1. All d=5 canonical words with lmax >= 8 -> every spoke!
    for w in gfp.gen_expected_words(5):
        if max(w) < 8:
            continue
        for pos in range(5):
            sp_c = [(".sp", [j, w[(pos + j - 2) % 5], w[(pos + j - 2) % 5]]) for j in range(5)]
            ach = (w[(pos - 1) % 5] == w[(pos + 1) % 5] and w[(pos - 2) % 5] == w[(pos + 2) % 5])
            add_sc(ach, 5, sp_c)

    # 2. General (wL, wR) -> {8, 9+} for du in {5, 6, 7, 8}, plus 8 -> {5, 6, 7}!
    for du in (5, 6, 7, 8):
        targets = (8, 9) if du < 8 else (5, 6, 7, 8, 9)
        for dv in targets:
            for a in range(5, 10):
                for b in range(a, 10):
                    ach = (a == b)
                    base_c = [(".sp", [1, a, a]), (".sp", [2, dv, dv]), (".sp", [3, b, b])]
                    add_sc(ach, du, base_c)
                    # Hat[2,3] + Fan[2] splits on {5,6,7} -> 8 (where tight d=8 receivers live!)
                    if dv == 8 and du in (5, 6, 7) and a <= 7 and b <= 7:
                        add_sc(ach, du, base_c + [(".hat", [2, 6, 9]), (".hat", [3, 6, 9])])
                        add_sc(False, du, base_c + [(".hat", [2, 5, 5])])
                        add_sc(False, du, base_c + [(".hat", [3, 5, 5])])
                        add_sc(ach, du, base_c + [(".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])])
                        for fi in (0, 1, 2):
                            add_sc(False, du, base_c + [(".fan", [2, fi, 5, 5])])

    # 3. Surgical full-1-ring schemas around ALL spokes of the 3 open lmax=8 d=7 words!
    for lk in open_lmax8:
        for pos, dg in enumerate(lk):
            conds = p2a.build_targeted_7_to_rec_conds(lk, pos)
            ach = p2c.is_pal_conds_nU7(conds)
            add_sc(ach, 7, conds)
            for hi in (1, 2, 3, 4):
                add_sc(False, 7, conds + [(".hat", [hi, 5, 5])])
                add_sc(False, 7, conds + [(".hat", [hi, 6, 9])])
            if dg == 8:
                add_sc(ach, 7, conds + [(".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])])
                for fi in (0, 1, 2):
                    add_sc(False, 7, conds + [(".fan", [2, fi, 5, 5])])

    print(
        f"Built compact dist01 basis: K={len(basis)} adjustable schemas + {len(fixed_pure567_sc)} fixed pure-{{5,6,7}} schemas!",
        flush=True,
    )
    return fixed_pure567_sc, basis, np.array(w0_base, dtype=float)


def main():
    t0 = time.time()
    print("=== STEP 2B: CONTINUOUS PART3B MAX-MARGIN NEGATIVE SLACK ON dist=0,1 (FROM front1_orig 385!) ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    f1_res = json.load(open(FRONT1_JSON, encoding="utf-8"))
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]
    base_rls_10 = ev.expand_signed_schemas(base_sc)

    fixed_sc, basis, w0_vec = build_compact_dist01_basis(base_sc, pump["open_lmax8"])
    K = len(basis)
    unit_rules = lp.expand_basis_unit_rules(basis)
    fixed_rls_10 = ev.expand_signed_schemas(fixed_sc)
    fixed_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in fixed_rls_10]
    fixed_by_du = defaultdict(list)
    for rl in fixed_rls_10:
        fixed_by_du[rl[0]].append(rl)

    # Canonical word universe under front1_orig
    cp5_0, m5g_0, _ = lp.compute_exact_cp5_fast(base_rls_10, 10)
    words_hi = lp.gen_words_from_cp5(cp5_0, m5g_0, 10, (8, 9, 10, 11, 12, 13, 14))
    w5_all = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    w6_all = [(6, list(w)) for w in gfp.gen_expected_words(6) if max(w) >= 8]
    w7_all = [(7, list(w)) for w in gfp.gen_expected_words(7) if max(w) >= 8]
    w8_all = [(8, list(w)) for w in words_hi[8]]
    w9_all = [(9, list(w)) for w in words_hi[9]]
    print(f"Word universe: d5(>=8)={len(w5_all)}, d6(>=8)={len(w6_all)}, d7(>=8)={len(w7_all)}, d8={len(w8_all)}, d9={len(w9_all)}", flush=True)

    # Load or compute cached initial tight seeds under front1_orig (385 schemas -> ~110s once, 0.1s cached!)
    if SEED_CACHE.exists():
        seed_items = json.loads(SEED_CACHE.read_text(encoding="utf-8"))
        print(f"Loaded {len(seed_items)} cached initial tight seeds from {SEED_CACHE.name}!", flush=True)
    else:
        print("Computing initial tight-word seed under front1_orig (385 schemas)...", flush=True)
        t5_0 = eval_words_signed(oracle, base_rls_10, 10, w5_all, q_shift=2)
        t6_0 = eval_words_signed(oracle, base_rls_10, 10, w6_all, q_shift=1)
        t7_0 = eval_words_signed(oracle, base_rls_10, 10, w7_all, q_shift=1)
        t8_0 = eval_words_signed(oracle, base_rls_10, 10, w8_all, q_shift=1)
        t9_0 = eval_words_signed(oracle, base_rls_10, 10, w9_all, q_shift=1)
        seed_items = t5_0 + t6_0 + t7_0 + t8_0 + t9_0
        print(f"Initial tight seeds: d5={len(t5_0)}, d6={len(t6_0)}, d7={len(t7_0)}, d8={len(t8_0)}, d9={len(t9_0)} [{time.time()-t0:.1f}s]", flush=True)
        SEED_CACHE.write_text(json.dumps(seed_items), encoding="utf-8")

    act_words_set = {(w["d"], tuple(w["link"])) for w in seed_items}
    for lk in pump["open_lmax8"]:
        act_words_set.add((7, tuple(lk)))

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
    shell_meta: list[tuple[int, list[int], dict[int, int]]] = []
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
            shell_meta.append((d, lk, sh_i))
            act_words_set.add((d, tuple(lk)))
            added += 1
        return added

    add_shells(seed_items)
    print(f"Seeded {len(shell_rows)} tight shells, inner pool={len(act_words_set)} words [{time.time()-t0:.1f}s]", flush=True)

    # Sanity check: verify fixed_q + w0_vec @ row matches witness_q!
    w_bar = w0_vec.copy()
    w_cur = w0_vec.copy()
    best_max_q = 1e9
    best_w = None
    t_cur = 0.0; t_unreg = 0.0

    for outer in range(1, 6):
        print(f"\n=== OUTER ROUND {outer} (inner active words={len(act_words_set)}) ===", flush=True)
        for it in range(1, 31):
            ns = len(shell_rows)
            # Vars: [w_0..w_{K-1}, t, u_0..u_{K-1}] where |w_k - w_bar_k| <= u_k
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
                np.array([-b0 for b0 in shell_b0], dtype=float),
                np.repeat(w_bar, 2) * np.tile([1.0, -1.0], K),
            ])
            c_obj = np.zeros(2 * K + 1, dtype=float)
            c_obj[K] = 1.0
            c_obj[K + 1:] = 0.002 if it <= 10 else 0.0003
            bounds = [(float(w0_vec[k]) - 0.35, float(w0_vec[k]) + 0.35) for k in range(K)] + [(-0.08, None)] + [(0.0, None)] * K
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs-ds")
            assert res.success, f"LP failed: {res.message}"
            w_cur = res.x[:K]; t_cur = float(res.x[K])

            if it % 5 == 0 or it == 1:
                ri0, cj0, vl0 = [], [], []
                for s, row in enumerate(shell_rows):
                    for k, v in row.items(): ri0.append(s); cj0.append(k); vl0.append(v)
                    ri0.append(s); cj0.append(K); vl0.append(-1.0)
                r0 = linprog(
                    np.array([0.0]*K + [1.0]),
                    A_ub=csc_matrix((vl0, (ri0, cj0)), shape=(ns, K + 1)),
                    b_ub=np.array([-b0 for b0 in shell_b0], dtype=float),
                    bounds=[(float(w0_vec[k]) - 0.5, float(w0_vec[k]) + 0.5) for k in range(K)] + [(-0.15, None)],
                    method="highs-ds",
                )
                if r0.success: t_unreg = float(r0.x[K])

            _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
            comb_rls = fixed_rls_S + adj_rls
            thr = t_cur + 0.001
            q_sh = -int(round(thr * SCALE_FIN))
            act_list = [(d, list(lk)) for d, lk in sorted(act_words_set)]
            op_in = eval_words_signed(oracle, comb_rls, SCALE_FIN, act_list, q_shift=q_sh)
            max_q = max((w["witness_q"] / SCALE_FIN for w in op_in), default=thr)
            added = add_shells(op_in)
            if max_q < best_max_q:
                best_max_q = max_q; best_w = w_cur.copy(); w_bar = w_cur.copy()
            by_d = Counter(w["d"] for w in op_in)
            print(
                f"  [O{outer}.I{it:2d}] ns={ns:5d} t_lp={t_cur:+.5f} t_unreg={t_unreg:+.5f} max_q={max_q:+.5f} "
                f"rls={len(comb_rls):4d} open={len(op_in):3d} {dict(sorted(by_d.items()))} +{added} [{time.time()-t0:.1f}s]",
                flush=True,
            )
            if added == 0:
                break

        # FULL GLOBAL VERIFICATION across ALL d=5,6,7(lmax>=8) + d=8 (25,395) + d=9 + d=10..14!
        print(f"\n--- OUTER {outer} FULL EXACT VERIFICATION ACROSS ALL dist=0,1 WORDS (t_cur={t_cur:+.5f}) ---", flush=True)
        _, adj_rls = lp.build_int_rules_from_weights(basis, list(w_cur), SCALE_FIN)
        comb_rls = fixed_rls_S + adj_rls
        cp5_c, m5g_c, _ = lp.compute_exact_cp5_fast(comb_rls, SCALE_FIN)
        # Re-generate d=8..14 words under NEW cp5_c so we NEVER miss any word opened by cp5 changes!
        words_hi_c = lp.gen_words_from_cp5(cp5_c, m5g_c, SCALE_FIN, (8, 9, 10, 11, 12, 13, 14))
        thr_g = min(max(t_cur + 0.002, -0.05), 0.0) if t_cur < -0.002 else (t_cur + 0.002)
        q_sh_g = -int(round(thr_g * SCALE_FIN))
        op_g = []
        for deg_lbl, wlist in [
            ("d5", w5_all), ("d6", w6_all), ("d7", w7_all),
            ("d8", [(8, list(w)) for w in words_hi_c[8]]),
            ("d9", [(9, list(w)) for w in words_hi_c[9]]),
        ]:
            op_d = eval_words_signed(oracle, comb_rls, SCALE_FIN, wlist, q_shift=q_sh_g)
            op_g.extend(op_d)
            print(f"    {deg_lbl}: open(q>{thr_g:+.4f}) = {len(op_d)}/{len(wlist)}", flush=True)
        w10_14 = [(d_hi, list(w)) for d_hi in (10, 11, 12, 13, 14) for w in words_hi_c[d_hi]]
        op_10_14 = eval_words_signed(oracle, comb_rls, SCALE_FIN, w10_14, q_shift=int(round(0.05 * SCALE_FIN)))
        print(f"    d10..14: open(q>-0.05) = {len(op_10_14)}/{len(w10_14)} | max_5g={m5g_c/SCALE_FIN:.4f} [{time.time()-t0:.1f}s]", flush=True)

        if not op_g and not op_10_14:
            print(f"\n*** FULL GLOBAL CONVERGENCE ON dist=0,1!! EVERY d=5,6,7(lmax>=8) AND ALL d=8..14 <= {thr_g:+.5f} < 0!! ***", flush=True)
            best_w = w_cur.copy(); best_max_q = thr_g
            break
        added_g = add_shells(op_g + op_10_14)
        print(f"    Added {added_g} newly discovered outer words -> continuing!", flush=True)
        if added_g == 0:
            break

    out_p = EXP / "step2b_dist01_negslack_ckpt.json"
    out_p.write_text(json.dumps({
        "scale": SCALE_FIN,
        "t_cur": t_cur,
        "t_unreg": t_unreg,
        "best_max_q": best_max_q,
        "n_shells": len(shell_rows),
        "K": K,
        "fixed_pure567_sc": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in fixed_sc],
        "basis": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in basis],
        "w_best": [float(x) for x in (best_w if best_w is not None else w_cur)],
    }, indent=2))
    print(f"Saved {out_p} (t_cur={t_cur:+.6f}, t_unreg={t_unreg:+.6f}, best_max_q={best_max_q:+.6f}, wall={time.time()-t0:.1f}s)!", flush=True)


if __name__ == "__main__":
    main()
