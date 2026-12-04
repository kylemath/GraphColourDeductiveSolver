#!/usr/bin/env python3
"""
Phase 12Q: Fractional (`SCALE = 720,720`) Zero-Leakage Local Benders LP for the Final 3 `lmax = 8` Words!

100% Decoupled by Construction:
  - Every delta schema has `dv <= 8` -> ZERO firing on `d = 9..14` and ZERO effect on `max_5g = 6/6` (`d >= 15`)!
  - Every delta schema enforces BOTH `lmax(u) >= 8` AND `lmax(v) >= 8` -> ZERO firing on ALL 241 pure-{5,6,7} words!
  - Therefore its solution composes ADDITIVELY with ANY pure-{5,6,7} delta (zero interference!) and touches
    ONLY `lmax >= 8` words in `d in {5, 6, 7, 8}`!
  - Uses `SCALE = 720,720` continuous LP (destroying the `SCALE = 10` quantization barrier!) + dynamic
    double-1-ring column generation on any tight `(u, v)` blocker pair!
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
import prong2a_crush_70_deg89_d7 as p2a
import sweep_33_word_by_word_lp as sw

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
OUT_CKPT = OUT_DIR / "lmax8_zero_frac_ckpt.json"
SCALE = 720720
MARGIN = 1e-4


def canonical_link(lk: list[int]) -> tuple[int, ...]:
    t = tuple(lk)
    d = len(t)
    rev = t[::-1]
    return min([t[k:] + t[:k] for k in range(d)] + [rev[k:] + rev[:k] for k in range(d)])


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
                if f is not None and all(lo <= sh_i.get(vc, 0) <= hi for vc, (lo, hi) in f[1]):
                    tot += sgn * w_val * f[0]
    return float(6 - d) + tot


def main():
    t0 = time.time()
    # Cap p2a parallel pool to 2 workers (stays <= 6 threads alongside concurrent pure-567 run)
    def _run_bb_2w(tasks: list, scale: int, node_cap: int, q_shift: int = 0) -> list:
        if len(tasks) <= 32:
            return p2a._bb_batch_worker((tasks, scale, node_cap, q_shift))
        chunks = [tasks[i::2] for i in range(2)]
        res = []
        with ProcessPoolExecutor(max_workers=2) as ex:
            for part in ex.map(p2a._bb_batch_worker, [(c, scale, node_cap, q_shift) for c in chunks if c]):
                res.extend(part)
        res.sort(key=lambda x: x[0])
        return res
    p2a._run_bb_parallel = _run_bb_2w

    oracle = lp.FastExactOracle(BANK_OUT_TXT)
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
                    base_by_quad[(rl[0], dv_v, j1_v, j3_v)].append((w_f, rl1))

    all_words = {d: gfp.gen_expected_words(d) for d in (5, 6, 7, 8)}
    # All lmax >= 8 words (d=8 ALWAYS has lmax>=8? Wait: d=8 has du=8 so it is NOT pure-567!)
    # For d in {5, 6, 7}, ONLY lmax >= 8 words can EVER be affected!
    l8_words = {
        5: [w for w in all_words[5] if max(w) >= 8],
        6: [w for w in all_words[6] if max(w) >= 8],
        7: [w for w in all_words[7] if max(w) >= 8],
        8: all_words[8],
    }

    target_l8 = [list(x) for x in ckpt["open_lmax8"]]
    print(f"Target 3 lmax=8 words: {target_l8} ({time.time()-t0:.1f}s)", flush=True)

    # Dynamic basis: starts with coarse spokes on target_l8 + their initial blocking d=8 words,
    # and expands on-demand with spokes of any open word + double-1-ring splits for active edges!
    basis = []
    basis_seen = set()
    by_quad = defaultdict(list)

    def add_schema(du: int, conds: list) -> bool:
        sc = (False, du, 1, conds)
        k = lp.schema_key(sc)
        if k in basis_seen or not lp.check_schema_b2_valid(sc):
            return False
        # STRICT 0-LEAKAGE GUARD: dv <= 8 AND (du == 8 or dv == 8 or max(wL, wR) >= 8 or some hat2/hat3/fan2 >= 8)
        sp_m = {v[0]: (v[1], v[2]) for t, v in conds if t == ".sp"}
        dv_lo, dv_hi = sp_m[2]
        assert dv_hi <= 8, f"Refused dv_hi={dv_hi} > 8!"
        wL_lo, wR_lo = sp_m[1][0], sp_m[3][0]
        v_has_8 = (du == 8) or (dv_lo == 8) or (wL_lo >= 8) or (wR_lo >= 8) or any(
            (t == ".hat" and v[0] in (2, 3) and v[1] >= 8) or (t == ".fan" and v[0] == 2 and v[2] >= 8)
            for t, v in conds
        )
        assert v_has_8, f"Refused pure-567-leaking schema: du={du}, conds={conds}"
        idx = len(basis)
        basis_seen.add(k)
        basis.append(sc)
        _, rls_k = lp.build_int_rules_from_weights([sc], [1.0], 1)
        for rl in rls_k:
            for dv_v in range(rl[2][2][0][0], rl[2][2][0][1] + 1):
                for j1_v in range(rl[2][1][0][0], rl[2][1][0][1] + 1):
                    for j3_v in range(rl[2][3][0][0], rl[2][3][0][1] + 1):
                        by_quad[(rl[0], dv_v, j1_v, j3_v)].append((idx, rl))
        return True

    expanded_words: set[tuple[int, tuple[int, ...]]] = set()

    def expand_word_spokes(d: int, lk: list[int], add_h23_splits: bool = False) -> int:
        key = (d, canonical_link(lk))
        added = 0
        if key not in expanded_words:
            expanded_words.add(key)
            for pos in range(d):
                dv = lk[pos]
                if dv > 8:
                    continue
                sp_u = [lk[(pos + j - 2) % d] for j in range(d)]
                nf2 = max(0, dv - 5)
                if d == 8 or dv == 8 or sp_u[1] >= 8 or sp_u[3] >= 8:
                    # Coarse u-1-ring spoke (all of v's 1-ring unconstrained, 0 leakage because u=8 or v=8 or wL/wR>=8!)
                    if add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), [(5, 9)] * nf2)):
                        added += 1
                    # Also add coarse receiver-type splits: v has a 9+ vs v has 8 vs v <= 7 (for dv in {6,7,8})!
                    if dv in (6, 7, 8):
                        for hi_r in ((8, 9), (5, 7)):
                            if add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, hi_r, (5, 9), [(5, 9)] * nf2)):
                                added += 1
                            if add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), hi_r, [(5, 9)] * nf2)):
                                added += 1
                            for fi in range(nf2):
                                f2 = [(5, 9)] * nf2
                                f2[fi] = hi_r
                                if add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), f2)):
                                    added += 1
                else:
                    # d <= 7, dv <= 7, wL/wR <= 7 (but max(lk) >= 8): gate on hat2/hat3/fan2 >= 8 for 0 pure-567 leakage!
                    if add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (8, 9), (5, 9), [(5, 9)] * nf2)):
                        added += 1
                    if add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (8, 9), [(5, 9)] * nf2)):
                        added += 1
                    for fi in range(nf2):
                        f2 = [(5, 9)] * nf2
                        f2[fi] = (8, 9)
                        if add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, (5, 9), (5, 9), f2)):
                            added += 1
        if add_h23_splits:
            # Fine (hat2, hat3) splits on dv in {5, 6, 7, 8} when a word persists open!
            for pos in range(d):
                dv = lk[pos]
                if dv > 8:
                    continue
                sp_u = [lk[(pos + j - 2) % d] for j in range(d)]
                nf2 = max(0, dv - 5)
                if d == 8 or dv == 8 or sp_u[1] >= 8 or sp_u[3] >= 8:
                    for h2r in ((5, 5), (6, 6), (7, 7), (8, 9)):
                        for h3r in ((5, 5), (6, 6), (7, 7), (8, 9)):
                            if add_schema(d, sw.make_double1ring_conds(d, dv, sp_u, h2r, h3r, [(5, 9)] * nf2)):
                                added += 1
        return added

    # Seed initial basis with target_l8 spokes + initial blocking d=8 words!
    for lk in target_l8:
        expand_word_spokes(7, lk, add_h23_splits=True)
        pos8 = lk.index(8)
        conds = p2a.build_targeted_7_to_rec_conds(lk, pos8)
        s_p = (False, 7, 1, conds)
        sp_u7 = [lk[(pos8 + j - 2) % 7] for j in range(7)]
        pair8 = (min(sp_u7[1], sp_u7[3]), max(sp_u7[1], sp_u7[3]))
        aff8 = [(8, w) for w in l8_words[8] if any(w[i] == 7 and (w[(i - 1) % 8], w[(i + 1) % 8]) in (pair8, (pair8[1], pair8[0])) for i in range(8))]
        tr = ev.expand_signed_schemas(base_sc + [s_p])
        op8 = p2a.eval_word_subset_fast(oracle, tr, 10, aff8, stage1_cap=2500)
        for bw in op8:
            expand_word_spokes(8, bw["link"], add_h23_splits=False)

    print(f"Initial local basis: K={len(basis)} schemas, expanded_words={len(expanded_words)} ({time.time()-t0:.1f}s)", flush=True)

    shell_rows: list[dict[int, float]] = []
    shell_b0: list[float] = []
    shell_meta: list[dict] = []
    shell_keys: set = set()

    def eval_row_full(d, link, sh_i, k_start=0):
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
                    if k < k_start:
                        continue
                    f = fit(is_out, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 0) <= hi for vc, (lo, hi) in f[1]):
                        row[k] += sgn * f[0]
        return {k: v for k, v in row.items() if abs(v) > 1e-12}

    def add_shells(items):
        added = 0
        for d, link, sh in items:
            sh_i = {int(k): int(v) for k, v in sh.items()}
            sk = (d, canonical_link(link), tuple(sorted(sh_i.items())))
            if sk in shell_keys:
                continue
            shell_keys.add(sk)
            shell_rows.append(eval_row_full(d, link, sh_i, k_start=0))
            shell_b0.append(eval_base_on_shell(base_by_quad, d, link, sh_i))
            shell_meta.append({"d": d, "link": list(link), "sh": sh_i})
            added += 1
        return added

    def update_existing_rows_for_new_cols(k_old: int):
        if len(basis) == k_old:
            return
        for si, sm in enumerate(shell_meta):
            extra = eval_row_full(sm["d"], sm["link"], sm["sh"], k_start=k_old)
            if extra:
                shell_rows[si].update(extra)

    # Seed initial shells from target_l8!
    init_op = p2a.eval_word_subset_fast(oracle, base_rls_S, SCALE, [(7, w) for w in target_l8], stage1_cap=2500)
    add_shells([(w["d"], w["link"], w["witness_shell"]) for w in init_op])
    # Verify sign check!
    for w in init_op:
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        b_chk = eval_base_on_shell(base_by_quad, w["d"], w["link"], sh_i)
        assert abs(b_chk - w["witness_q"] / SCALE) < 1e-5, f"Sign mismatch: {b_chk} vs {w['witness_q']/SCALE}"
    print(f"Sign check PASS! Seeded {len(shell_rows)} target shells.", flush=True)

    always_inc = {(7, canonical_link(w)) for w in target_l8}

    for it in range(1, 61):
        t_it = time.time()
        K = len(basis)
        n_sh = len(shell_rows)
        # Capped-Slack Max-Margin: 0 <= z_sl <= 1e-4 on non-target shells so q_base == 0 words NEVER ripple!
        # Target 3 lmax=8 words get strict margin -5e-4!
        idx_t = K; idx_l1 = K + 1; idx_sl = 2 * K + 1; n_var = 2 * K + 1 + n_sh
        c = np.zeros(n_var); c[idx_t] = 1000.0; c[idx_l1:idx_sl] = 1e-3; c[idx_sl:] = -0.1 / max(1, n_sh)
        ri, cj, vl, rhs = [], [], [], []
        rid = 0
        for si in range(n_sh):
            sm = shell_meta[si]
            is_tgt = (sm["d"], canonical_link(sm["link"])) in always_inc
            for k, v in shell_rows[si].items():
                ri.append(rid); cj.append(k); vl.append(v)
            if not is_tgt:
                ri.append(rid); cj.append(idx_sl + si); vl.append(1.0)
            ri.append(rid); cj.append(idx_t); vl.append(-1.0)
            rhs.append(-shell_b0[si] - (5e-4 if is_tgt else 0.0)); rid += 1
        for k in range(K):
            ri.append(rid); cj.append(k); vl.append(1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1
            ri.append(rid); cj.append(k); vl.append(-1.0); ri.append(rid); cj.append(idx_l1 + k); vl.append(-1.0); rhs.append(0.0); rid += 1

        A = csc_matrix((vl, (ri, cj)), shape=(rid, n_var))
        bounds = [(-2.0, 2.0)] * K + [(0.0, 50.0)] + [(0.0, 2.0)] * K + [(0.0, 1e-4)] * n_sh
        res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
        assert res.success
        dw = res.x[:K]
        t_val = float(res.x[idx_t])

        # Clean near-zero float noise before integer rounding so zero-weight rules don't pollute aff_list!
        dw_clean = np.where(np.abs(dw) < 1e-7, 0.0, dw)
        dsc, drls = lp.build_int_rules_from_weights(basis, dw_clean, SCALE)
        tot_rls = base_rls_S + drls

        # Find ALL potentially affected words in l8_words (fast exact 3-gram + out-signature filter!)
        aff_set = set(always_inc)
        out_sigs = defaultdict(set)
        in_triples = defaultdict(set)  # dv -> set of (du, a, b) with a <= b
        for du_r, w_r, su_r in drls:
            if w_r == 0:
                continue
            sp_lo = [su_r[j][0][0] for j in range(du_r)]
            sp_hi = [su_r[j][0][1] for j in range(du_r)]
            if sp_lo == sp_hi:
                out_sigs[du_r].add(canonical_link(sp_lo))
            else:
                out_sigs[du_r].add((-1,))
            dv_lo, dv_hi = su_r[2][0]
            wL_lo, wL_hi = su_r[1][0]
            wR_lo, wR_hi = su_r[3][0]
            for dv_v in range(dv_lo, dv_hi + 1):
                for a in range(wL_lo, wL_hi + 1):
                    for b in range(wR_lo, wR_hi + 1):
                        in_triples[dv_v].add((du_r, min(a, b), max(a, b)))

        aff_list = []
        for d_chk in (5, 6, 7, 8):
            os_d = out_sigs.get(d_chk, set())
            it_d = in_triples.get(d_chk, set())
            has_wild = (-1,) in os_d
            for w in l8_words[d_chk]:
                cw = canonical_link(w)
                if (d_chk, cw) in aff_set or has_wild or cw in os_d:
                    aff_list.append((d_chk, w))
                    continue
                if it_d:
                    hit = False
                    for i in range(d_chk):
                        du_c = w[i]
                        if du_c in (5, 6, 7, 8):
                            a, b = w[(i - 1) % d_chk], w[(i + 1) % d_chk]
                            if (du_c, min(a, b), max(a, b)) in it_d:
                                hit = True
                                break
                    if hit:
                        aff_list.append((d_chk, w))

        open_w = p2a.eval_word_subset_fast(oracle, tot_rls, SCALE, aff_list, stage1_cap=2500)
        by_d = Counter(w["d"] for w in open_w)
        max_q = max((w["witness_q"] for w in open_w), default=0) / SCALE
        print(
            f"  [It {it:2d}] K={K:4d} sh={n_sh:4d} t={t_val:.6f} | +sch={len(dsc):3d} | "
            f"aff={len(aff_list):4d} OPEN={len(open_w):3d} max_q={max_q:.6f} by_d={dict(by_d)} ({time.time()-t_it:.1f}s)",
            flush=True,
        )

        if len(open_w) == 0:
            print(f"\n*** ZERO OPEN lmax>=8 WORDS ACHIEVED IN {it} ITERS (+{len(dsc)} delta schemas, SCALE={SCALE})!! ***", flush=True)
            # FULL UNFILTERED VERIFICATION ON ALL d=5..14 + max_5g!
            print("Running FULL unfiltered audit on d=5,6,7,8 (and max_5g check)...", flush=True)
            _, m5g_f, _ = lp.compute_exact_cp5_fast(tot_rls, SCALE)
            assert m5g_f <= (SCALE * 6) // 10, f"max_5g regression: {m5g_f}"
            ev58 = oracle.evaluate_rules_exact(tot_rls, SCALE, degrees=(5, 6, 7, 8), max_open_store=100, check_567=True)
            op_l8 = [w["link"] for w in ev58["open_words"] if w["d"] != 7 or max(w["link"]) >= 8]
            op_567 = [w["link"] for w in ev58["open_words"] if w["d"] == 7 and max(w["link"]) <= 7]
            print(
                f"FULL d=5..8 AUDIT: open_total={ev58['open_total']} by_d={ev58['open_by_d']} | "
                f"lmax>=8 OPEN={len(op_l8)} | pure-567 OPEN={len(op_567)} | max_5g={m5g_f}/{(SCALE*6)//10}",
                flush=True,
            )
            assert len(op_l8) == 0 and len(op_567) == 30, f"Unexpected open counts: l8={len(op_l8)}, 567={len(op_567)}"
            OUT_CKPT.write_text(json.dumps({
                "scale": SCALE, "bank_size": 11667, "n_base_schemas": len(base_sc),
                "n_lmax8_delta_schemas": len(dsc), "max_5g": m5g_f,
                "open_lmax8": op_l8, "open_lmax7": op_567,
                "lmax8_delta_schemas": dsc,
            }, indent=2), encoding="utf-8")
            print(f"SAVED {OUT_CKPT.name}!! 0 OPEN lmax>=8 WORDS ACROSS ALL d=5..infinity!!", flush=True)
            return

        # Expand basis ONLY for genuinely violated words (> 1e-4) and cap K so iterations stay fast (~20s)!
        k_old = len(basis)
        if K < 8000:
            big_open = [w for w in open_w if w["witness_q"] / SCALE > 1e-4]
            big_open.sort(key=lambda w: -w["witness_q"])
            for w in big_open[:10]:
                expand_word_spokes(w["d"], w["link"], add_h23_splits=(t_val > 1e-4))
            update_existing_rows_for_new_cols(k_old)
        n_add_sh = add_shells([(w["d"], w["link"], w["witness_shell"]) for w in open_w])
        if n_add_sh == 0 and len(basis) == k_old:
            print(f"  >>> 0 new shells added (max_q={max_q:.8f}, t={t_val:.6f}) — trying SCALE*10 exact rational lift!", flush=True)
            # Check exact rational lift with zero rounding!
            S_big = SCALE * 1000
            base_big = [(rl[0], rl[1] * (S_big // 10), rl[2]) for rl in base_rls_10]
            dsc_b, drls_b = lp.build_int_rules_from_weights(basis, dw_clean, S_big)
            op_b = p2a.eval_word_subset_fast(oracle, base_big + drls_b, S_big, aff_list, stage1_cap=2500)
            print(f"  >>> S_big={S_big} OPEN={len(op_b)} max_q={max((w['witness_q'] for w in op_b), default=0)/S_big:.9f}", flush=True)
            if len(op_b) == 0:
                OUT_CKPT.write_text(json.dumps({
                    "scale": S_big, "bank_size": 11667, "n_base_schemas": len(base_sc),
                    "n_lmax8_delta_schemas": len(dsc_b), "lmax8_delta_schemas": dsc_b,
                }, indent=2), encoding="utf-8")
                print(f"  *** SAVED EXACT ZERO-OPEN {OUT_CKPT.name} AT SCALE={S_big}!! ***", flush=True)
                return
            break


if __name__ == "__main__":
    main()
