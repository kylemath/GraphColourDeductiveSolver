#!/usr/bin/env python3
"""
10-second Diagnostic: Evaluate `Q_{B2}^max(mid)` across ALL 144,479 surviving `{5, 6, 7}`
2-balls in `post_phase11_alive.txt` using our already-computed `pure567_L0_mmp_ckpt.json`
(`Phi_B2 = pumped_678_to_9plus + L0_spu`, SCALE = 720,720)!

Key question:
  1. For each surviving 2-ball `mid = (d, w, s)`, what is the EXACT upper bound `Q_{B2}^max(mid)`
     over all possible 2-ring private neighbors `f2` of `w[i]` (where `f2` is constrained by
     compatibility with surviving tiles in `post_phase11_alive.txt` — or even unconstrained `f2 in {5,6,7}`!)?
  2. How many of the 144,479 tiles have `Q_{B2}^max(mid) > -0.001`?
  If `max Q_{B2}^max(mid) ~ +0.002..+0.01`, then solving the RESIDUAL Phase 11 `om == 0` LP
  on top of `Phi_B2` will crush `B_face_neg` & `B_edge_jump` from `0.067 / 0.044` down to `~0.001`!!
"""
from __future__ import annotations

import json, sys, time
from collections import defaultdict
from pathlib import Path
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import sweep_33_word_by_word_lp as sw
import test_pure567_2ball_part3b as tp
import verify_steinberger_567_r14_exact_int as v567

SCALE = 720720


def main():
    t0 = time.time()
    print("=== EVALUATING Q_{B2}^max(mid) OVER ALL 144,479 SURVIVING {5,6,7} 2-BALLS ===", flush=True)

    # 1. Reconstruct exact `Phi_B2 = pumped_678_to_9plus + L0_spu(dw_best)`!
    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]
    base_rls_10 = ev.expand_signed_schemas(base_sc)
    base_rls_S = [(rl[0], rl[1] * (SCALE // 10), rl[2]) for rl in base_rls_10]

    # Reconstruct L0_spu basis in EXACT same order as `solve_pure567_maxmargin_prox.py`!
    mmp_ck = json.load(open(EXP / "pure567_L0_mmp_ckpt.json"))
    dw_best = mmp_ck["dw_best"]
    all_w = tp.enumerate_pure567_words()
    queries = [(idx, d, lk, tp.get_2ring_vars(d, lk)) for idx, (d, lk) in enumerate(all_w)]
    raw_rqs = lp.query_matcher_stage(OUT / "unified_pured_r14_bank_alldeg.txt", queries, max_cid=-1, n_threads=1)
    alive_w = []
    for idx, (d, lk) in enumerate(all_w):
        vs = tp.get_2ring_vars(d, lk)
        rqs = [rq for rq in raw_rqs.get(idx, []) if all(5 <= g <= 7 for _, g in rq)]
        for vc in vs:
            rqs.append([(vc, 8)]); rqs.append([(vc, 9)])
        # Quick check if ANY pure-{5,6,7} shell survives!
        ok_cl, _, _ = lp.check_word_fast_exact(1, d, [(10, ())], [], rqs, node_cap=0)
        if not ok_cl:
            alive_w.append((d, lk))

    basis = []; basis_seen = set()
    for d, link in alive_w:
        for i in range(d):
            dv = link[i]
            sp_u = [link[(i + j - 2) % d] for j in range(d)]
            nf2 = max(0, dv - 5)
            sc = (False, d, 1, sw.make_double1ring_conds(d, dv, sp_u, (5, 7), (5, 7), [(5, 7)] * nf2))
            k = lp.schema_key(sc)
            if k not in basis_seen and lp.check_schema_b2_valid(sc):
                basis_seen.add(k); basis.append(sc)
    assert len(basis) == len(dw_best), f"Basis mismatch: {len(basis)} vs {len(dw_best)}"
    _, l0_rls_S = lp.build_int_rules_from_weights(basis, dw_best, SCALE)
    all_rls_S = base_rls_S + l0_rls_S
    print(f"Reconstructed exact Phi_B2: K={len(basis)}, base_rls={len(base_rls_S)}, l0_rls={len(l0_rls_S)} [{time.time()-t0:.1f}s]", flush=True)

    # 2. Pre-index Phi_B2 transfers!
    # Notice: for ANY directed dart (u -> v) inside a {5,6,7} 2-ball:
    #   - Outgoing transfer from u along spoke i depends ONLY on u's 2-ball (d, w, s)
    #     AND possibly f1 of w_k (only in base_rls_S? Let's check if base_rls_S has .fan on pure-567!).
    #   - Incoming transfer from v=w[i] to u depends ONLY on v's 2-ball (dv, w_v, s_v) —
    #     and since v MUST ALSO be a surviving tile in `post_phase11_alive.txt` sharing edge10(u -> v),
    #     we can precompute the EXACT outgoing transfer `out_val(tile_v, spoke_j)` for EVERY surviving
    #     tile `tile_v` in `post_phase11_alive.txt`, and then take `max` over ALL compatible neighbor
    #     tiles `tile_v` matching `rev_edge10(edge10(u -> v))`!!
    # Check whether any rule in all_rls_S uses .fan when du<=7 and dv<=7!
    fan_567 = 0
    for nU, w, su in all_rls_S:
        if nU > 7: continue
        if su[2][0][0] <= 7 and any(bool(x[2]) for x in su):
            fan_567 += 1
    print(f"Rules in Phi_B2 firing on {{5,6,7}} using .fan: {fan_567}", flush=True)

    # For each rule in all_rls_S with nU <= 7 and dv <= 7, index by (nU, dv, j1, j3)
    by_quad = defaultdict(list)
    for nU, w, su in all_rls_S:
        if nU > 7 or w == 0: continue
        if su[2][0][0] > 7 or su[1][0][0] > 7 or su[3][0][0] > 7: continue
        for dv_v in range(su[2][0][0], min(7, su[2][0][1]) + 1):
            for j1_v in range(su[1][0][0], min(7, su[1][0][1]) + 1):
                for j3_v in range(su[3][0][0], min(7, su[3][0][1]) + 1):
                    by_quad[(nU, dv_v, j1_v, j3_v)].append((w, su))

    # Evaluate exact outgoing transfer range [lo_out, hi_out] on EVERY oriented spoke of EVERY surviving 2-ball!
    # Wait: if fan_567 == 0, outgoing transfer from a 2-ball (d, w, s) along spoke i is 100% DETERMINISTIC!
    # If fan_567 > 0, take exact min/max over fan degrees in {5, 6, 7} (at most 3^2 = 9 combos, tiny!).
    tiles = []
    max_in_by_e10 = defaultdict(lambda: -10**18)
    min_out_by_tile = []  # list of lists: out_lo[tid][i]

    def eval_out_spoke_bounds(d, w, s, i):
        # Returns (min_out, max_out) sent FROM u=(d,w,s) ALONG spoke i to v=w[i] over fan in {5,6,7}
        dv = w[i]; j1 = w[(i - 1) % d]; j3 = w[(i + 1) % d]
        rls = by_quad.get((d, dv, j1, j3))
        if not rls:
            return 0, 0
        # Check which rules match (w, s) first!
        fixed_sum = 0
        fan_terms = []
        for w_int, su in rls:
            ok = True
            fconds = []
            for j in range(d):
                k = (i + d - 2 + j) % d
                sp_r, hat_r, fans_r = su[j]
                if not (sp_r[0] <= w[k] <= sp_r[1]): ok = False; break
                if not (hat_r[0] <= s[(k - 1) % d] <= hat_r[1]): ok = False; break
                if fans_r:
                    for fi, fr in enumerate(fans_r):
                        if fr != (5, 9) and not (fr[0] <= 5 and fr[1] >= 7):
                            fconds.append(((k, fi), fr))
            if not ok: continue
            if not fconds:
                fixed_sum += w_int
            else:
                fan_terms.append((w_int, fconds))
        if not fan_terms:
            return fixed_sum, fixed_sum
        # Conservative exact bounds (or enumerate distinct fan vars if <= 4)
        fvars = sorted({v for _, fc in fan_terms for v, _ in fc})
        if len(fvars) <= 4:
            lo_f, hi_f = 10**18, -10**18
            from itertools import product
            for vals in product((5, 6, 7), repeat=len(fvars)):
                amap = dict(zip(fvars, vals))
                tot = fixed_sum
                for w_int, fc in fan_terms:
                    if all(fr[0] <= amap[v] <= fr[1] for v, fr in fc):
                        tot += w_int
                if tot < lo_f: lo_f = tot
                if tot > hi_f: hi_f = tot
            return lo_f, hi_f
        lo_f = fixed_sum + sum(w_int for w_int, _ in fan_terms if w_int < 0)
        hi_f = fixed_sum + sum(w_int for w_int, _ in fan_terms if w_int > 0)
        return lo_f, hi_f

    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        # Register max_out for BOTH orientations into max_in_by_e10[e10_u_to_v]!
        out_los = []
        for i in range(d):
            lo_o, hi_o = eval_out_spoke_bounds(d, w, s, i)
            out_los.append(lo_o)
            e = v567.edge10(d, w, s, i)
            if hi_o > max_in_by_e10[e]: max_in_by_e10[e] = hi_o
        for i in range(d):
            _, hi_om = eval_out_spoke_bounds(d, wm, sm, i)
            em = v567.edge10(d, wm, sm, i)
            if hi_om > max_in_by_e10[em]: max_in_by_e10[em] = hi_om
        tiles.append((mid, d, w, s, out_los))

    # Now compute exact Q_{B2}^max(mid) = (6-d)*SCALE + sum_i (max_in[rev_edge10(e_i)] - out_lo[i])!
    qs = []
    by_d_max = {5: -1e9, 6: -1e9, 7: -1e9}
    n_pos = 0; n_gt_m1e3 = 0; n_gt_m4e3 = 0
    for mid, d, w, s, out_los in tiles:
        q_int = (6 - d) * SCALE
        for i in range(d):
            re = v567.rev_edge10(v567.edge10(d, w, s, i))
            q_int += max_in_by_e10[re] - out_los[i]
        qf = q_int / SCALE
        qs.append(qf)
        if qf > by_d_max[d]: by_d_max[d] = qf
        if qf > 0.0: n_pos += 1
        if qf > -0.001: n_gt_m1e3 += 1
        if qf > -0.004: n_gt_m4e3 += 1

    arr = np.array(qs)
    print(f"\n=== Q_{{B2}}^max(mid) ACROSS ALL {len(tiles):,} SURVIVING {{5,6,7}} 2-BALLS ({time.time()-t0:.1f}s) ===", flush=True)
    print(f"  max by degree: { {d: round(v, 6) for d, v in by_d_max.items()} }", flush=True)
    print(f"  percentiles  : p50={np.percentile(arr,50):+.5f}, p90={np.percentile(arr,90):+.5f}, p99={np.percentile(arr,99):+.5f}, max={arr.max():+.6f}", flush=True)
    print(f"  counts       : >0: {n_pos:,}, >-0.001: {n_gt_m1e3:,}, >-0.004: {n_gt_m4e3:,} (out of 144,479!)", flush=True)


if __name__ == "__main__":
    main()
