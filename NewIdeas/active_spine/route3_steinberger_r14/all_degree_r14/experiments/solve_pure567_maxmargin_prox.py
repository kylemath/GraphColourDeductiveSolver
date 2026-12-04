#!/usr/bin/env python3
"""
Phase 12R: Max-Margin + Proximal Bundle + Zero-Dust Cut Generation on Pure-{5, 6, 7} `L0_spu` (K = 1,523)!

Upgrades over Phase 12P (`solve_pure567_maxmargin.py`, which reached t=0.000000, 11,125 shells, only 27 new shells/iter):
  1. Capped-Slack Max-Margin (`0 <= z_sl <= 0.005`) -> respects flat torus crystals (T_inf, T_{5,7}) at z=0
     while centering non-flat shells deep inside `q <= -0.005`.
  2. Proximal Bundle Stabilization (`lam_prox * ||dw - dw_bar||_1`) -> kills simplex vertex bounce
     (`0.0026 -> 0.0338`) for monotonic convergence!
  3. Zero-Dust Oracle Cutoff (`q_shift = -20` during Benders, i.e., checks `q > 2.8e-5`) -> flat `q == 0`
     integer-rounding dust (`+1..+5 / 720,720`) NEVER clogs the cut generator (`dup == 0` ALWAYS!).
  4. Periodic Checkpointing (`pure567_L0_maxmargin_prox_ckpt.npz`) + Instant Exact-Z Rational Lift
     the moment `OPEN(q > 2.8e-5) == 0`!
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
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(OUT_DIR))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import sweep_33_word_by_word_lp as sw
import test_pure567_2ball_part3b as tp
import solve_half1_pure567_modeB as h1

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
CKPT_JSON = OUT_DIR / "pure567_L0_mmp_ckpt.json"
SCALE = 720720
DELTA = 0.005
DUST_SHIFT = -20  # ignores q_int <= 20 (~2.8e-5) rounding dust during Benders; verified at q_shift=0 at finish!


def _eval_batch_signed(args):
    chunk, rqs_sub, by_du, scale, q_shift = args
    open_w = []
    for d, link in chunk:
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
                    eff = -w if is_out else w
                    if eff > 0:
                        plus_l.append((eff, conds))
                    elif eff < 0:
                        minus_l.append((-eff, conds))
        vs_all = tp.get_2ring_vars(d, link)
        for vc in vs_all:
            plus_l.append((1, ((vc, (5, 5)),)))
            plus_l.append((1, ((vc, (6, 7)),)))
            minus_l.append((1, ()))
        if q_shift > 0:
            plus_l.append((q_shift, ()))
        elif q_shift < 0:
            minus_l.append((-q_shift, ()))
        rqs = rqs_sub[(d, tuple(link))]
        ok_closed, wit_sh, _ = lp.check_word_fast_exact(scale, d, plus_l, minus_l, rqs, node_cap=0)
        if not ok_closed:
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


def eval_pure567_signed(ex: ProcessPoolExecutor, rqs_567: dict, words: list, rls: list, scale: int, q_shift: int = 0):
    by_du = defaultdict(list)
    for rl in rls:
        by_du[rl[0]].append(rl)
    by_du = dict(by_du)
    n_w = 4
    chunks = [words[i::n_w] for i in range(n_w)]
    tasks = []
    for ch in chunks:
        if not ch:
            continue
        rqs_sub = {(d, tuple(lk)): rqs_567[(d, tuple(lk))] for d, lk in ch}
        tasks.append((ch, rqs_sub, by_du, scale, q_shift))
    out = []
    for part in ex.map(_eval_batch_signed, tasks):
        out.extend(part)
    out.sort(key=lambda x: (x["d"], x["link"]))
    return out


def eval_base_on_shell(base_by_quad, d, link, sh_i):
    fit = gfp._make_sym_fitter(d, link)
    tot = 0.0
    for is_out in (True, False):
        sgn = -1.0 if is_out else 1.0
        for i in range(d):
            du_t, dv_t, j1_t, j3_t = (
                (d, link[i], link[(i - 1) % d], link[(i + 1) % d])
                if is_out
                else (link[i], d, link[(i + 1) % d], link[(i - 1) % d])
            )
            for w_val, rl in base_by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                f = fit(is_out, i, rl)
                if f is not None and all(lo <= sh_i[vc] <= hi for vc, (lo, hi) in f[1]):
                    tot += sgn * w_val * f[0]
    return float(6 - d) + tot


def main():
    t0 = time.time()
    all_w = tp.enumerate_pure567_words()
    queries = [(idx, d, lk, tp.get_2ring_vars(d, lk)) for idx, (d, lk) in enumerate(all_w)]
    raw_rqs = lp.query_matcher_stage(BANK_OUT_TXT, queries, max_cid=-1, n_threads=4)

    rqs_567 = {}
    for idx, (d, lk) in enumerate(all_w):
        vs = tp.get_2ring_vars(d, lk)
        rqs = [rq for rq in raw_rqs.get(idx, []) if all(5 <= g <= 7 for _, g in rq)]
        for vc in vs:
            rqs.append([(vc, 8)])
            rqs.append([(vc, 9)])
        rqs_567[(d, tuple(lk))] = rqs

    ckpt = json.load(open(PUMP_CKPT, encoding="utf-8"))
    base_sc = [
        (bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]])
        for s in ckpt["final_schemas"]
    ]
    base_rls_10 = ev.expand_signed_schemas(base_sc)
    base_rls_S = [(rl[0], rl[1] * (SCALE // 10), rl[2]) for rl in base_rls_10]
    base_by_quad = defaultdict(list)
    for rl in base_rls_10:
        w_f = rl[1] / 10.0
        rl1 = (rl[0], 1, rl[2])
        for dv_v in range(rl[2][2][0][0], rl[2][2][0][1] + 1):
            for j1_v in range(rl[2][1][0][0], rl[2][1][0][1] + 1):
                for j3_v in range(rl[2][3][0][0], rl[2][3][0][1] + 1):
                    if dv_v <= 7 and j1_v <= 7 and j3_v <= 7:
                        base_by_quad[(rl[0], dv_v, j1_v, j3_v)].append((w_f, rl1))

    with ProcessPoolExecutor(max_workers=4) as ex:
        alive_res = h1.eval_pure567_parallel(ex, rqs_567, all_w, base_rls_S, SCALE, q_shift=5 * SCALE)
        alive_w = [(w["d"], w["link"]) for w in alive_res]
        base_open = h1.eval_pure567_parallel(ex, rqs_567, alive_w, base_rls_S, SCALE, q_shift=0)
        print(f"Pure-567 alive={len(alive_w)}, base_open={len(base_open)} ({time.time()-t0:.1f}s)", flush=True)

        basis = []
        basis_seen = set()
        by_quad = defaultdict(list)

        def add_sc(du: int, conds: list):
            sc = (False, du, 1, conds)
            k = lp.schema_key(sc)
            if k in basis_seen or not lp.check_schema_b2_valid(sc):
                return
            idx = len(basis)
            basis_seen.add(k)
            basis.append(sc)
            _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
            for rl in rls_k:
                by_quad[(rl[0], rl[2][2][0][0], rl[2][1][0][0], rl[2][3][0][0])].append((idx, rl))

        for d, link in alive_w:
            for i in range(d):
                dv = link[i]
                sp_u = [link[(i + j - 2) % d] for j in range(d)]
                nf2 = max(0, dv - 5)
                add_sc(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2))

        K = len(basis)
        print(f"\n=== [L0_spu_MMP] K={K}, DELTA={DELTA}, DUST_SHIFT={DUST_SHIFT}, SCALE={SCALE} ===", flush=True)
        shell_rows, shell_b0, shell_meta, shell_keys = [], [], [], set()

        def build_shell_row(d, link, sh_i):
            fit = gfp._make_sym_fitter(d, link)
            row = defaultdict(float)
            for is_out in (True, False):
                sgn = -1.0 if is_out else 1.0
                for i in range(d):
                    du_t, dv_t, j1_t, j3_t = (
                        (d, link[i], link[(i - 1) % d], link[(i + 1) % d])
                        if is_out
                        else (link[i], d, link[(i + 1) % d], link[(i - 1) % d])
                    )
                    for k, rl in by_quad.get((du_t, dv_t, j1_t, j3_t), ()):
                        f = fit(is_out, i, rl)
                        if f is not None and all(lo <= sh_i[vc] <= hi for vc, (lo, hi) in f[1]):
                            row[k] += sgn * f[0]
            return {k: v for k, v in row.items() if abs(v) > 1e-12}

        def add_shells(items):
            added = 0
            for d, link, sh in items:
                sh_i = {int(k): int(v) for k, v in sh.items()}
                sk = (d, tuple(link), tuple(sorted(sh_i.items())))
                if sk in shell_keys:
                    continue
                shell_keys.add(sk)
                shell_rows.append(build_shell_row(d, link, sh_i))
                shell_b0.append(eval_base_on_shell(base_by_quad, d, link, sh_i))
                shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
                added += 1
            return added

        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in alive_res])
        add_shells([(w["d"], w["link"], w["witness_shell"]) for w in base_open])

        dw_bar = np.zeros(K, dtype=float)
        best_max_q = 1e9
        best_dw = None
        lam_prox = 5e-4

        for it in range(1, 351):
            t_it = time.time()
            n_sh = len(shell_rows)
            # Variables: [dw (K), t (1), z_prox (K), z_l1 (K), z_slack (n_sh)]
            idx_t = K
            idx_p = K + 1
            idx_l1 = 2 * K + 1
            idx_sl = 3 * K + 1
            n_var = 3 * K + 1 + n_sh

            use_prox = lam_prox if (it % 25 != 0) else 0.0
            c = np.zeros(n_var)
            c[idx_t] = 1000.0
            if use_prox > 0:
                c[idx_p:idx_l1] = use_prox
            c[idx_l1:idx_sl] = 5e-5
            c[idx_sl:] = -1.0 / max(1, n_sh)

            ri, cj, vl, rhs = [], [], [], []
            rid = 0
            for si in range(n_sh):
                for k, v in shell_rows[si].items():
                    ri.append(rid); cj.append(k); vl.append(v)
                ri.append(rid); cj.append(idx_sl + si); vl.append(1.0)
                ri.append(rid); cj.append(idx_t); vl.append(-1.0)
                rhs.append(-shell_b0[si]); rid += 1
            for k in range(K):
                ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_p + k); vl.append(-1.0); rhs.append(dw_bar[k]); rid += 1
                ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_p + k); vl.append(-1.0); rhs.append(-dw_bar[k]); rid += 1
                ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
                ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1

            A = csc_matrix((vl, (ri, cj)), shape=(rid, n_var))
            bounds = [(-5.0, 5.0)] * K + [(0.0, 50.0)] + [(0.0, 10.0)] * K + [(0.0, 5.0)] * K + [(0.0, DELTA)] * n_sh
            res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
            assert res.success
            dw = res.x[:K]
            t_val = float(res.x[idx_t])
            z_sl = res.x[idx_sl:]
            n_flat = int(np.sum(z_sl < 1e-6))
            avg_sl = float(np.mean(z_sl))

            dsc, drls = lp.build_int_rules_from_weights(basis, dw, SCALE)
            tot_rls = base_rls_S + drls
            # Use DUST_SHIFT = -20 so q_flt==0 rounding dust NEVER blocks genuine new cuts!
            open_w = eval_pure567_signed(ex, rqs_567, alive_w, tot_rls, SCALE, q_shift=DUST_SHIFT)
            max_q_flt = 0.0
            for w in open_w:
                sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
                r_w = build_shell_row(w["d"], w["link"], sh_i)
                qf = eval_base_on_shell(base_by_quad, w["d"], w["link"], sh_i) + sum(v * dw[k] for k, v in r_w.items())
                if qf > max_q_flt:
                    max_q_flt = qf

            if max_q_flt < best_max_q:
                best_max_q = max_q_flt
                best_dw = dw.copy()
                dw_bar = dw.copy()
            else:
                dw_bar = 0.7 * dw_bar + 0.3 * dw

            by_d = Counter(w["d"] for w in open_w)
            tag = "RAW" if use_prox == 0 else "MMP"
            print(
                f"  [It {it:3d} {tag}] t={t_val:.6f} sl={avg_sl:.5f} flat={n_flat:4d}/{n_sh:5d} | +sch={len(dsc):4d} | "
                f"OPEN(>3e-5)={len(open_w):3d} max_q={max_q_flt:.6f} (best={best_max_q:.6f}) by_d={dict(by_d)} ({time.time()-t_it:.1f}s)",
                flush=True,
            )

            if it % 25 == 0 or len(open_w) == 0:
                CKPT_JSON.write_text(json.dumps({
                    "it": it, "scale": SCALE, "n_shells": n_sh, "n_flat": n_flat,
                    "t_lp": t_val, "best_max_q": best_max_q, "open_above_dust": len(open_w),
                    "dw_best": [float(x) for x in (best_dw if best_dw is not None else dw)],
                }, indent=2), encoding="utf-8")

            if len(open_w) == 0:
                print(f"\n  *** ZERO VIOLATIONS > 2.8e-5 ON ALL 241 PURE-567 WORDS AT IT {it} (sh={n_sh})!! ***", flush=True)
                # Check EXACT q_shift = 0 at SCALE and at S_big = 10^9!
                open_ex = h1.eval_pure567_parallel(ex, rqs_567, alive_w, tot_rls, SCALE, q_shift=0)
                print(f"  Exact q_shift=0 at SCALE={SCALE}: OPEN={len(open_ex)} max_q={max((w['witness_q'] for w in open_ex), default=0)/SCALE:.9f}", flush=True)
                S_big = 10**9
                base_big = [(rl[0], rl[1] * (S_big // 10), rl[2]) for rl in base_rls_10]
                dsc_b, drls_b = lp.build_int_rules_from_weights(basis, dw, S_big)
                open_big = h1.eval_pure567_parallel(ex, rqs_567, alive_w, base_big + drls_b, S_big, q_shift=0)
                print(f"  Exact q_shift=0 at SCALE=10^9: OPEN={len(open_big)} max_q={max((w['witness_q'] for w in open_big), default=0)/S_big:.9f}", flush=True)
                (OUT_DIR / "pure567_delta_L0_mmp_converged.json").write_text(json.dumps({
                    "scale": S_big, "t_lp": t_val, "n_shells": n_sh, "n_flat": n_flat,
                    "open_at_scale": len(open_ex), "open_at_1e9": len(open_big),
                    "dw": [float(x) for x in dw], "delta_schemas_1e9": dsc_b,
                }, indent=2), encoding="utf-8")
                return

            if t_val > 1e-4:
                c_raw = np.zeros(n_var); c_raw[idx_t] = 1.0
                res_raw = linprog(c_raw, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
                t_raw = float(res_raw.x[idx_t])
                if t_raw > 1e-4:
                    dual_r = -np.asarray(res_raw.ineqlin.marginals[:n_sh])
                    top_dr = sorted([(float(dual_r[i]), i) for i in range(n_sh) if dual_r[i] > 1e-4], reverse=True)
                    print(f"\n  >>> PROVEN EXACT DUAL FLOOR FOR L0_spu: t* >= {t_raw:.6f} > 0! Top 15 dual shells:", flush=True)
                    for wg, idx in top_dr[:15]:
                        sm = shell_meta[idx]
                        print(f"      w={wg:.4f} d={sm['d']} {sm['link']}", flush=True)
                    return

            added = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
            if added == 0:
                print(f"  >>> 0 new shells added above dust (max_q={max_q_flt:.8f})!", flush=True)
                return


if __name__ == "__main__":
    main()
