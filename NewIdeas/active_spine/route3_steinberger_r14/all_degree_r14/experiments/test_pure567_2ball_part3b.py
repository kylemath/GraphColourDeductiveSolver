#!/usr/bin/env python3
"""
20-second Critical Experiment 1:
Can `Part3B` `0`-R2 (`valid_rule_pure` Double-1-Ring + flanking hat1/hat4/fan1/fan3)
with our 11,667-config r<=14 Pure-D bank close ALL genuine pure-{5,6,7} 2-balls
(all 1-ring AND 2-ring degrees in {5, 6, 7}) to `t* <= 0`?!

We test BOTH:
  (A) Standalone pure-{5,6,7} Part3B LP (base = 0, ALL weights free!)
  (B) Decoupled Delta over `pumped_678_to_9plus_ckpt` (base = pumped_ckpt, pure-{5,6,7} deltas!)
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
sys.path.insert(0, str(OUT_DIR))

import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp
import sweep_33_word_by_word_lp as sw

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
SCALE = 10000


def enumerate_pure567_words():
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


def get_2ring_vars(d: int, link: list[int]) -> list[int]:
    vs = [100 + i for i in range(d)]
    for i in range(d):
        for fi in range(max(0, link[i] - 5)):
            vs.append(200 + 3 * i + fi)
    return sorted(vs)


def eval_pure567_2balls(rqs_by_word: dict, words: list[tuple[int, list[int]]], rls: list, scale: int, q_shift: int = 0):
    """Exact Branch-and-Bound over pure-{5,6,7} 2-balls ONLY (all 2-ring vars forced into {5,6,7}!)."""
    by_du = defaultdict(list)
    for rl in rls:
        by_du[rl[0]].append(rl)
    open_w = []
    for d, link in words:
        fit = gfp._make_sym_fitter(d, link)
        plus_l, minus_l = [], []
        for is_out in (True, False):
            for i in range(d):
                du_t = d if is_out else link[i]
                for rl in by_du.get(du_t, ()):
                    f = fit(is_out, i, rl)
                    if f is None:
                        continue
                    w, conds = f
                    # Shift sign: effective contribution to q = (6-d)*scale - out + in
                    eff = -w if is_out else w
                    if eff > 0:
                        plus_l.append((eff, conds))
                    elif eff < 0:
                        minus_l.append((-eff, conds))
        # Force EVERY 2-ring variable vc into var_set (net 0 on {5,6,7}!) so ALL 11,667 Pure-D configs
        # remain active and wit_sh ALWAYS assigns every 2-ring variable explicitly in {5, 6, 7}!
        vs_all = get_2ring_vars(d, link)
        for vc in vs_all:
            plus_l.append((1, ((vc, (5, 5)),)))
            plus_l.append((1, ((vc, (6, 7)),)))
            minus_l.append((1, ()))
        if q_shift > 0:
            plus_l.append((q_shift, ()))
        rqs = rqs_by_word[(d, tuple(link))]
        ok_closed, wit_sh, _ = lp.check_word_fast_exact(scale, d, plus_l, minus_l, rqs, node_cap=0)
        if not ok_closed:
            # Compute exact q on wit_sh (excluding dummy +1/-1 pairs which sum to 0 on {5,6,7})
            assert all(5 <= wit_sh[vc] <= 7 for vc in vs_all), f"Incomplete or >7 wit_sh: {wit_sh}"
            q_val = (6 - d) * scale
            for w, conds in plus_l:
                if all(lo <= wit_sh[vc] <= hi for vc, (lo, hi) in conds):
                    q_val += w
            for w, conds in minus_l:
                if all(lo <= wit_sh[vc] <= hi for vc, (lo, hi) in conds):
                    q_val -= w
            q_val -= q_shift
            open_w.append({"d": d, "link": list(link), "witness_q": q_val, "witness_shell": wit_sh})
    return open_w


def main():
    t0 = time.time()
    all_w = enumerate_pure567_words()

    # Query b2_emb_matcher ONCE for all 329 pure-{5,6,7} words (takes ~2s!)
    queries = []
    for idx, (d, lk) in enumerate(all_w):
        queries.append((idx, d, lk, get_2ring_vars(d, lk)))
    raw_rqs = lp.query_matcher_stage(BANK_OUT_TXT, queries, max_cid=-1, n_threads=6)

    # Append domain-restriction clauses [(vc, 8)], [(vc, 9)] so EVERY 2-ring var MUST be in {5, 6, 7}!
    rqs_567 = {}
    for idx, (d, lk) in enumerate(all_w):
        vs = get_2ring_vars(d, lk)
        # Filter existing rqs to keep those satisfiable in {5,6,7} + add [(vc, 8)], [(vc, 9)]
        rqs = [rq for rq in raw_rqs.get(idx, []) if all(5 <= g <= 7 for _, g in rq)]
        for vc in vs:
            rqs.append([(vc, 8)])
            rqs.append([(vc, 9)])
        rqs_567[(d, tuple(lk))] = rqs

    # Find ALL alive pure-{5,6,7} words (with pure-{5,6,7} 2-ball!)
    alive_res = eval_pure567_2balls(rqs_567, all_w, [], SCALE, q_shift=50000)
    alive_w = [(w["d"], w["link"]) for w in alive_res]
    print(f"Alive genuine pure-{{5,6,7}} 2-ball words: {len(alive_w)}/{len(all_w)} by_d={dict(Counter(d for d,_ in alive_w))} ({time.time()-t0:.1f}s)", flush=True)

    # Test BOTH modes: Mode A (base = 0, standalone pure-{5,6,7} Part3B LP!) and Mode B (base = pumped_ckpt!)
    ckpt = json.load(open(PUMP_CKPT, encoding="utf-8"))
    sc10 = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in ckpt["final_schemas"]]
    _, pumped_rls = lp.build_int_rules_from_weights([(a, n, 1, c) for a, n, _, c in sc10], [w / 10.0 for _, _, w, _ in sc10], SCALE)

    for mode_name, base_rls in [("MODE_A_STANDALONE_PURE567", []), ("MODE_B_DELTA_OVER_PUMPED", pumped_rls)]:
        print(f"\n==================== {mode_name} ====================", flush=True)
        base_by_du = defaultdict(list)
        for rl in base_rls:
            base_by_du[rl[0]].append(rl)

        open0 = eval_pure567_2balls(rqs_567, alive_w, base_rls, SCALE, q_shift=0)
        print(f"Initial open pure-{{5,6,7}} 2-balls: {len(open0)}/{len(alive_w)} by_d={dict(Counter(w['d'] for w in open0))}", flush=True)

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
                du_r, _, su_r = rl
                by_quad[(du_r, su_r[2][0][0], su_r[1][0][0], su_r[3][0][0])].append((idx, rl))
            return idx

        def harvest(d: int, link: list[int], sh: dict[int, int]) -> list[int]:
            nc = []
            for i in range(d):
                dv = link[i]
                sp_u = [link[(i + j - 2) % d] for j in range(d)]
                h2 = sh.get(100 + (i - 1) % d, 5)
                h3 = sh.get(100 + i, 5)
                nf2 = max(0, dv - 5)
                f2 = [sh.get(200 + 3 * i + fi, 5) for fi in range(nf2)]
                h1 = sh.get(100 + (i - 2) % d, 5)
                h4 = sh.get(100 + (i + 1) % d, 5)
                # Coarse pure-{5,6,7} + exact Double-1-Ring + flanking hat1/hat4/fan1/fan3!
                for c_try in [
                    sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2),
                    sw.make_double1ring_conds(d, dv, sp_u, (h2, h2), (h3, h3), [(x, x) for x in f2]),
                    sw.make_double1ring_conds(d, dv, sp_u, (h2, h2), (h3, h3), [(x, x) for x in f2], hat1=(h1, h1)),
                    sw.make_double1ring_conds(d, dv, sp_u, (h2, h2), (h3, h3), [(x, x) for x in f2], hat4=(h4, h4)),
                    sw.make_double1ring_conds(d, dv, sp_u, (h2, h2), (h3, h3), [(x, x) for x in f2], hat1=(h1, h1), hat4=(h4, h4)),
                ]:
                    ci = add_sc(d, c_try)
                    if ci is not None:
                        nc.append(ci)
                # Also fan1/fan3
                wL_i, wR_i = (i - 1) % d, (i + 1) % d
                if link[wL_i] in (6, 7):
                    f1 = [(sh.get(200 + 3 * wL_i + fi, 5), sh.get(200 + 3 * wL_i + fi, 5)) for fi in range(link[wL_i] - 5)]
                    ci = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (h2, h2), (h3, h3), [(x, x) for x in f2], fan1=f1))
                    if ci is not None: nc.append(ci)
                if link[wR_i] in (6, 7):
                    f3 = [(sh.get(200 + 3 * wR_i + fi, 5), sh.get(200 + 3 * wR_i + fi, 5)) for fi in range(link[wR_i] - 5)]
                    ci = add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (h2, h2), (h3, h3), [(x, x) for x in f2], fan3=f3))
                    if ci is not None: nc.append(ci)
            return nc

        shell_rows, shell_b0, shell_meta, shell_keys = [], [], [], set()

        def eval_cols_on_sh(d, link, sh, sub_quad):
            fit = gfp._make_sym_fitter(d, link)
            dlt = defaultdict(float)
            for is_out in (True, False):
                sgn = -1.0 if is_out else 1.0
                for i in range(d):
                    if is_out:
                        du_t, dv_t, j1_t, j3_t = d, link[i], link[(i - 1) % d], link[(i + 1) % d]
                    else:
                        du_t, dv_t, j1_t, j3_t = link[i], d, link[(i + 1) % d], link[(i - 1) % d]
                    for k, rl in sub_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                        f = fit(is_out, i, rl)
                        if f is not None and all(lo <= sh.get(vc, 5) <= hi for vc, (lo, hi) in f[1]):
                            dlt[k] += sgn * f[0]
            return dlt

        def eval_full_sh(d, link, sh):
            fit = gfp._make_sym_fitter(d, link)
            qb = (6 - d) * SCALE
            for is_out in (True, False):
                for i in range(d):
                    du_t = d if is_out else link[i]
                    for rl in base_by_du.get(du_t, ()):
                        f = fit(is_out, i, rl)
                        if f is not None and all(lo <= sh.get(vc, 5) <= hi for vc, (lo, hi) in f[1]):
                            qb += (-f[0] if is_out else f[0])
            row = eval_cols_on_sh(d, link, sh, by_quad)
            return qb / float(SCALE), {k: v for k, v in row.items() if abs(v) > 1e-12}

        def add_shells(items):
            nc = []
            to_add = []
            for d, link, sh in items:
                sh_i = {int(k): int(v) for k, v in sh.items()}
                # Fill any missing 2-ring vars with 5 (strictly in {5,6,7}!)
                for vc in get_2ring_vars(d, link):
                    sh_i.setdefault(vc, 5)
                sk = (d, tuple(link), tuple(sorted(sh_i.items())))
                if sk in shell_keys:
                    continue
                shell_keys.add(sk)
                nc.extend(harvest(d, link, sh_i))
                to_add.append((d, link, sh_i))
            if nc and shell_rows:
                sq = defaultdict(list)
                for k in nc:
                    _, rk = lp.build_int_rules_from_weights([basis[k]], [1.0], 1)
                    for rl in rk:
                        sq[(rl[0], rl[2][2][0][0], rl[2][1][0][0], rl[2][3][0][0])].append((k, rl))
                for si, sm in enumerate(shell_meta):
                    for k, v in eval_cols_on_sh(sm["d"], sm["link"], sm["sh"], sq).items():
                        if abs(v) > 1e-12:
                            shell_rows[si][k] = shell_rows[si].get(k, 0.0) + v
            for d, link, sh_i in to_add:
                b0, r = eval_full_sh(d, link, sh_i)
                shell_rows.append(r); shell_b0.append(b0); shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
            return len(to_add)

        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in alive_res])
        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open0])

        for it in range(1, 31):
            K = len(basis)
            n_sh = len(shell_rows)
            idx_t = K; idx_l1 = K + 1; n_var = 2 * K + 1
            c = np.zeros(n_var); c[idx_t] = 1.0; c[idx_l1:] = 1e-5
            ri, cj, vl, rhs = [], [], [], []
            rid = 0
            for si in range(n_sh):
                for k, v in shell_rows[si].items():
                    ri.append(rid); cj.append(k); vl.append(v)
                ri.append(rid); cj.append(idx_t); vl.append(-1.0)
                rhs.append(-shell_b0[si]); rid += 1
            for k in range(K):
                ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
                ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
            A = csc_matrix((vl, (ri, cj)), shape=(rid, n_var))
            bounds = [(-15.0, 15.0)] * K + [(-0.05, 50.0)] + [(0.0, 15.0)] * K
            res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
            assert res.success
            dw = res.x[:K]; t_val = float(res.x[idx_t])
            dual = -np.asarray(res.ineqlin.marginals[:n_sh]) if res.ineqlin is not None else np.zeros(n_sh)
            dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
            open_w = eval_pure567_2balls(rqs_567, alive_w, base_rls + drls, SCALE, q_shift=0)
            by_d = Counter(w["d"] for w in open_w)
            top_d = sorted([(float(dual[i]), i) for i in range(n_sh) if dual[i] > 1e-4], reverse=True)
            print(f"  [It {it:2d}] t_LP={t_val:+.6f} | K={K:4d} +sch={len(dsc):4d} | OPEN={len(open_w):2d}/{len(alive_w)} by_d={dict(by_d)} | sh={n_sh} dual={len(top_d)}", flush=True)
            if len(open_w) == 0:
                print(f"  *** {mode_name}: CLOSED ALL PURE-{{5,6,7}} 2-BALLS TO 0/{len(alive_w)} (t_LP={t_val:+.6f})!! ***", flush=True)
                break
            added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
            if added == 0 or t_val > 1e-4:
                print(f"  Converged/obstructed at t_LP={t_val:+.6f}! Top 10 dual shells:", flush=True)
                for wg, idx in top_d[:10]:
                    sm = shell_meta[idx]
                    print(f"    w={wg:.4f} d={sm['d']} link={sm['link']} b0={shell_b0[idx]:+.3f} sh={sm['sh']}", flush=True)
                if added == 0:
                    break


if __name__ == "__main__":
    main()
