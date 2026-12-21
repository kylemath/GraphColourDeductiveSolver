#!/usr/bin/env python3
"""
probe8c_rmax13_ebc_etinf_closure.py

THE MOMENT OF TRUTH FOR TARGET #1 (Y1) — SHATTERING RSST's 30-YEAR r_max = 14 RING CEILING ON {5, 6, 7}!
  - Probe 8  (r <= 13, no E_BC):        t* = 0.00000000 — ONLY 3-tile crystal T_{5,7} remained!
  - Probe 8B (r <= 13, complete + E_BC): t* = 0.00000000 — ONLY 4-tile crystal T_inf remained!
  - Probe 8C (r <= 13, complete + E_BC + E_TINF):
      Adds the 4-scalar mirror-closed double-2-ball exclusion E_TINF (U6a <-> U7),
      forbidden by the verified r = 13, m = 10 Pure-D killer CFG 4 (`6667557556`),
      using the EXACT zero-omission complete crown15 (42,174) & diamond12 (35,577) sets
      and zero-preload strictly r <= 13 dead sets saved by Probe 8B!
  - If t* < -1e-5 strictly:
      Immediately solves an interior-safe LP (with ONLY the dart-reversible T_6 pinned to 0)
      and rounds to EXACT ARBITRARY-PRECISION PYTHON `int` (Z), verifying with ZERO floats:
        * min_crown15_Z >= 0  (all 41,615 surviving complete r<=13 crowns)
        * min_diam12_Z  >= 0  (all 34,408 surviving complete r<=13 diamonds)
        * min_ebc_Z     >= 0  (all 3 allowed E_BC pairs)
        * min_etinf_Z   >= 0  (all 3 allowed E_TINF pairs)
        * q_T6_Z        == 0  (exact algebraic identity on flat T_6)
        * max_q6_nonT6  <= 0  (all other d=6 tiles)
        * max_q57_Z     <= -1 (STRICTLY NEGATIVE on EVERY surviving d=5 and d=7 tile!)
      By Euler's formula sum_{u in V} (6 - deg(u)) = 12, on ANY finite {5,6,7} I6C planar triangulation:
        12 * SCALE <= sum q_final(u) <= max_q57_Z * (|V_5| + |V_7|) <= 12 * max_q57_Z < 0, CONTRADICTION!
      (WITH ZERO WHEEL-LIFTING AND STRICTLY r_max <= 13!!)
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Set, Tuple

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"
HERE = Path(__file__).resolve().parent

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(HERE)):
    if p not in sys.path:
        sys.path.insert(0, p)

import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import probe6_rmax13_crown_diamond_lp as p6  # noqa: E402
import probe8b_rmax13_complete_closure as p8b  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402

B7_CANON = p1b.canon_2ball((5, 7, 5, 7, 7, 7, 7), (5, 5, 5, 5, 7, 5, 5))
C7_CANON = p1b.canon_2ball((5, 5, 7, 5, 5, 7, 7), (5, 7, 7, 5, 7, 7, 7))

U6A_CANON = p1b.canon_2ball((5, 5, 7, 6, 7, 7), (5, 6, 6, 6, 7, 6))
U7_CANON  = p1b.canon_2ball((5, 6, 6, 6, 7, 7, 6), (5, 7, 7, 5, 6, 6, 5))

E_TINF = frozenset({
    (6, 7, 6, 7, 6, 7, 7, 5, 0, 0),
    (6, 7, 7, 6, 7, 6, 5, 7, 0, 0),
})
REV_E_TINF = frozenset({v567.rev_edge10(e) for e in E_TINF})


def main():
    t0 = time.perf_counter()
    assert v567.E_BC.isdisjoint(v567.REV_E_BC)
    assert E_TINF.isdisjoint(REV_E_TINF)
    print("=== Probe 8C: COMPLETE r <= 13 {5,6,7} CLOSURE WITH E_BC + E_TINF (ZERO WHEEL-LIFTING!) ===", flush=True)

    # 1. Load Wheel-AC alive 2-balls at r <= 13 (exact same 126,334 tiles as Probe 8B)
    bank_path, _ = p1b.build_combined_matcher_bank(13)
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = p1b.query_b2_matcher(bank_path, [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)])
    if bank_path.exists(): bank_path.unlink()
    word_cl = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(idx, [])] for idx in range(len(words_567))}
    raw_tiles = []
    for idx, (d, w) in enumerate(words_567):
        cl = word_cl[idx]
        if any(len(c) == 0 for c in cl): continue
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            if any(all(s[pos] == g for pos, g in c) for c in cl): continue
            cs = p1b.canon_2ball(w, s)
            if cs not in seen_s:
                seen_s.add(cs); raw_tiles.append((d, w, s))
    alive_tiles = p6.wheel_ac_prune(raw_tiles)

    # 2. Enumerate COMPLETE crown15 & diamond12 and load Probe 8B's strictly r<=13 dead sets!
    c15_list, d12_list, c12_set, s10_set, w8_set = p8b.enumerate_complete_crown15_and_diamond12(alive_tiles)
    dead_c15_ids = {int(ln.strip()) for ln in (HERE / "r13_567_dead_c15_ids.txt").read_text().splitlines() if ln.strip()}
    dead_d12_ids = {int(ln.strip()) for ln in (HERE / "r13_567_dead_d12_ids.txt").read_text().splitlines() if ln.strip()}
    print(f"Loaded strictly r<=13 dead sets from Probe 8B: dead_c15={len(dead_c15_ids)}, dead_d12={len(dead_d12_ids)}", flush=True)

    # 3. Build variables: psi, phi, om, E_BC (4), E_TINF (4), t (1)
    psi_id: Dict[Tuple, int] = {}; phi_id: Dict[Tuple, int] = {}; om_id: Dict[Tuple, int] = {}
    psi_keys: List[Tuple] = []; phi_keys: List[Tuple] = []; om_keys: List[Tuple] = []
    tile_p12, tile_s10, tile_w8 = [], [], []
    tile_bc_meta = []     # (is_B7, is_C7, kL_bc, kR_bc)
    tile_tinf_meta = []   # (is_U6a, is_U7, kL_ti, kR_ti)

    b7_n = c7_n = u6a_n = u7_n = 0
    for d, w, s in alive_tiles:
        p_l, s_l, w_l = [], [], []
        for i in range(d):
            pk = v567.canon_p12(v567.corner12(d, w, s, i))
            if pk not in psi_id: psi_id[pk] = len(psi_id); psi_keys.append(pk)
            p_l.append(psi_id[pk])
            sk = v567.canon_s10(v567.spoke10(d, w, s, i))
            if sk not in phi_id: phi_id[sk] = len(phi_id); phi_keys.append(sk)
            s_l.append(phi_id[sk])
            wk = v567.canon_w8(v567.wing8(d, w, s, i))
            if wk not in om_id: om_id[wk] = len(om_id); om_keys.append(wk)
            w_l.append(om_id[wk])
        tile_p12.append(p_l); tile_s10.append(s_l); tile_w8.append(w_l)

        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        kL_bc1 = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.E_BC)
        kL_bc2 = sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in v567.E_BC)
        kR_bc1 = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.REV_E_BC)
        kR_bc2 = sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in v567.REV_E_BC)
        assert kL_bc1 == kL_bc2 and kR_bc1 == kR_bc2

        kL_ti1 = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in E_TINF)
        kL_ti2 = sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in E_TINF)
        kR_ti1 = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in REV_E_TINF)
        kR_ti2 = sum(1 for i in range(d) if v567.edge10(d, wm, sm, i) in REV_E_TINF)
        assert kL_ti1 == kL_ti2 and kR_ti1 == kR_ti2

        c2 = p1b.canon_2ball(w, s)
        is_b7 = (d == 7 and c2 == B7_CANON)
        is_c7 = (d == 7 and c2 == C7_CANON)
        is_u6a = (d == 6 and c2 == U6A_CANON)
        is_u7 = (d == 7 and c2 == U7_CANON)
        b7_n += is_b7; c7_n += is_c7; u6a_n += is_u6a; u7_n += is_u7
        tile_bc_meta.append((is_b7, is_c7, kL_bc1, kR_bc1))
        tile_tinf_meta.append((is_u6a, is_u7, kL_ti1, kR_ti1))

    assert (b7_n, c7_n, u6a_n, u7_n) == (1, 1, 1, 1), (b7_n, c7_n, u6a_n, u7_n)
    n_psi, n_phi, n_om = len(psi_id), len(phi_id), len(om_id)
    off_phi = n_psi
    off_om = n_psi + n_phi
    off_bc = n_psi + n_phi + n_om      # 4 vars
    off_ti = off_bc + 4                # 4 vars
    off_t = off_ti + 4
    n_vars = off_t + 1

    # Crown15 rows
    c15_r, c15_c, c15_v = [], [], []
    c15_row_ids: List[int] = []
    c15_row_cols: List[Tuple[int, int, int]] = []
    for cid, cc in enumerate(c15_list):
        if cid in dead_c15_ids: continue
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        pks = []
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            pks.append(psi_id[v567.canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))])
        r_idx = len(c15_row_ids)
        c15_row_ids.append(cid); c15_row_cols.append((pks[0], pks[1], pks[2]))
        for col, val in Counter(pks).items():
            c15_r.append(r_idx); c15_c.append(col); c15_v.append(-float(val))
    n_c15 = len(c15_row_ids)
    A_c15 = csr_matrix((c15_v, (c15_r, c15_c)), shape=(n_c15, n_vars), dtype=float)

    # Diamond12 rows
    d12_r, d12_c, d12_v = [], [], []
    d12_row_ids: List[int] = []
    d12_row_cols: List[Tuple[int, int, int, int]] = []
    for did, dc in enumerate(d12_list):
        if did in dead_d12_ids: continue
        u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv = dc
        su10 = (u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu)
        sv10 = (v_, u_, x_, p_, r, t0_, q, t1, fxv, fpv)
        wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
        wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
        if su10 not in s10_set or sv10 not in s10_set or wp8 not in w8_set or wx8 not in w8_set:
            for sym in (
                (u_, v_, x_, p_, r, q, t1, t0_, fxu, fxv, fpu, fpv),
                (v_, u_, x_, p_, q, r, t0_, t1, fxv, fxu, fpv, fpu),
                (v_, u_, p_, x_, t1, t0_, r, q, fpv, fpu, fxv, fxu),
            ):
                u2, v2, p2, x2, t02, t12, q2, r2, fpu2, fpv2, fxu2, fxv2 = sym
                su = (u2, v2, p2, x2, t12, q2, t02, r2, fpu2, fxu2)
                sv = (v2, u2, x2, p2, r2, t02, q2, t12, fxv2, fpv2)
                wp = (p2, v2, u2, t12, x2, t02, fpv2, fpu2)
                wx = (x2, u2, v2, r2, p2, q2, fxu2, fxv2)
                if su in s10_set and sv in s10_set and wp in w8_set and wx in w8_set:
                    su10, sv10, wp8, wx8 = su, sv, wp, wx; break
        c_s1 = phi_id[v567.canon_s10(su10)]; c_s2 = phi_id[v567.canon_s10(sv10)]
        c_w1 = om_id[v567.canon_w8(wp8)]; c_w2 = om_id[v567.canon_w8(wx8)]
        r_idx = len(d12_row_ids)
        d12_row_ids.append(did); d12_row_cols.append((c_s1, c_s2, c_w1, c_w2))
        cols = (off_phi + c_s1, off_phi + c_s2, off_om + c_w1, off_om + c_w2)
        for col, val in Counter(cols).items():
            d12_r.append(r_idx); d12_c.append(col); d12_v.append(-float(val))
    n_d12 = len(d12_row_ids)
    A_d12 = csr_matrix((d12_v, (d12_r, d12_c)), shape=(n_d12, n_vars), dtype=float)

    # E_BC (3 rows) + E_TINF (3 rows)
    pair_r = [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5]
    pair_c = [
        off_bc + 0, off_bc + 3, off_bc + 1, off_bc + 2, off_bc + 1, off_bc + 3,
        off_ti + 0, off_ti + 3, off_ti + 1, off_ti + 2, off_ti + 1, off_ti + 3,
    ]
    pair_v = [-1.0] * 12
    A_pairs = csr_matrix((pair_v, (pair_r, pair_c)), shape=(6, n_vars), dtype=float)

    # Tile rows (d in {5, 7}: q_final <= t; d == 6: q_final <= 0)
    n_tiles = len(alive_tiles)
    t_r, t_c, t_v = [], [], []
    b_tiles = np.zeros(n_tiles, dtype=float)
    t6_tile_idx = None
    for ti, (d, w, s) in enumerate(alive_tiles):
        if d == 6 and w == (6,) * 6 and s == (6,) * 6:
            t6_tile_idx = ti
        b_tiles[ti] = float(d - 6)
        cnt = Counter()
        for pi in tile_p12[ti]: cnt[pi] += 1
        for si in tile_s10[ti]: cnt[off_phi + si] += 1
        for wi in tile_w8[ti]: cnt[off_om + wi] += 1
        is_b7, is_c7, kL_bc, kR_bc = tile_bc_meta[ti]
        if kL_bc: cnt[off_bc + (0 if is_b7 else 1)] += kL_bc
        if kR_bc: cnt[off_bc + (2 if is_c7 else 3)] += kR_bc
        is_u6a, is_u7, kL_ti, kR_ti = tile_tinf_meta[ti]
        if kL_ti: cnt[off_ti + (0 if is_u6a else 1)] += kL_ti
        if kR_ti: cnt[off_ti + (2 if is_u7 else 3)] += kR_ti
        for col, val in cnt.items():
            t_r.append(ti); t_c.append(col); t_v.append(float(val))
        if d != 6:
            t_r.append(ti); t_c.append(off_t); t_v.append(-1.0)
    A_tiles = csr_matrix((t_v, (t_r, t_c)), shape=(n_tiles, n_vars), dtype=float)

    A_full = vstack([A_tiles, A_c15, A_d12, A_pairs], format="csr")
    b_full = np.concatenate([b_tiles, np.zeros(n_c15), np.zeros(n_d12), np.zeros(6)])
    c_obj = np.zeros(n_vars); c_obj[off_t] = 1.0
    bounds = [(None, None)] * off_t + [(-2.0, 2.0)]

    print(
        f"Solving COMPLETE r<=13 LP {A_full.shape} (tiles={n_tiles:,}, c15={n_c15:,}, d12={n_d12:,}, E_BC+E_TINF, nnz={A_full.nnz:,})...",
        flush=True,
    )
    t_lp = time.perf_counter()
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
    assert res.success, res.message
    t_val = float(res.x[off_t])
    vt = A_tiles.dot(res.x) - b_tiles
    vc = A_c15.dot(res.x)
    vd = A_d12.dot(res.x)
    vp = A_pairs.dot(res.x)
    marg = -np.asarray(res.ineqlin.marginals)
    supp_t = np.where(marg[:n_tiles] > 1e-8)[0]
    supp_c = np.where(marg[n_tiles:n_tiles + n_c15] > 1e-8)[0]
    supp_d = np.where(marg[n_tiles + n_c15:n_tiles + n_c15 + n_d12] > 1e-8)[0]
    top_tiles = sorted(
        [(float(marg[i]), alive_tiles[i][0], list(alive_tiles[i][1]), list(alive_tiles[i][2])) for i in supp_t],
        reverse=True,
    )[:25]
    print(
        f"\n>>> [PROBE 8C: COMPLETE r<=13 + E_BC + E_TINF] t* = {t_val:+.8f} "
        f"| viol=({vt.max():.1e}, {vc.max():.1e}, {vd.max():.1e}, {vp.max():.1e}) "
        f"| dual_supp=(tiles:{len(supp_t)}, c15:{len(supp_c)}, d12:{len(supp_d)}) [{time.perf_counter()-t_lp:.1f}s]",
        flush=True,
    )
    if top_tiles:
        print("Top dual support tiles:", flush=True)
        for wgt, dd, ww, ss in top_tiles[:10]:
            print(f"  w={wgt:.6f}  d={dd}  w={''.join(map(str,ww))}  s={''.join(map(str,ss))}", flush=True)

    exact_Z_cert = None
    if t_val < -1e-5:
        print(f"\n*** BREAKTHROUGH!! STRICTLY NEGATIVE t* = {t_val:+.8f} < 0 AT r <= 13 WITH ZERO WHEEL-LIFTING!! ***", flush=True)
        c12_T6 = v567.canon_p12(v567.corner12(6, (6,) * 6, (6,) * 6, 0))
        s10_T6 = v567.canon_s10(v567.spoke10(6, (6,) * 6, (6,) * 6, 0))
        w8_T6 = v567.canon_w8(v567.wing8(6, (6,) * 6, (6,) * 6, 0))
        pi_T6 = psi_id[c12_T6]; si_T6 = phi_id[s10_T6]; wi_T6 = om_id[w8_T6]

        # Test interior-safe LP for EXACT arbitrary-precision Z rounding!
        # Keep ONLY T_6 pinned to 0; give every non-T_6 conservation row +eps margin AND every non-T_6 d=6 tile <= -eps!
        for eps in (1e-5, 1e-6):
            b_tiles_safe = b_tiles.copy()
            for ti, (d, _, _) in enumerate(alive_tiles):
                if d == 6 and ti != t6_tile_idx:
                    b_tiles_safe[ti] = -eps
            b_c15_safe = np.full(n_c15, -eps, dtype=float)
            for ri, cols3 in enumerate(c15_row_cols):
                if cols3 == (pi_T6, pi_T6, pi_T6): b_c15_safe[ri] = 0.0
            b_d12_safe = np.full(n_d12, -eps, dtype=float)
            for ri, cols4 in enumerate(d12_row_cols):
                if cols4 == (si_T6, si_T6, wi_T6, wi_T6): b_d12_safe[ri] = 0.0
            b_pairs_safe = np.full(6, -eps, dtype=float)
            b_safe = np.concatenate([b_tiles_safe, b_c15_safe, b_d12_safe, b_pairs_safe])
            bounds_safe = list(bounds)
            bounds_safe[pi_T6] = (0.0, 0.0)
            bounds_safe[off_phi + si_T6] = (0.0, 0.0)
            bounds_safe[off_om + wi_T6] = (0.0, 0.0)
            print(f"Re-solving interior-safe LP (eps={eps}, T_6 pinned to 0) for EXACT Z rounding...", flush=True)
            res_s = linprog(c_obj, A_ub=A_full, b_ub=b_safe, bounds=bounds_safe, method="highs-ipm")
            if not (res_s.success and float(res_s.x[off_t]) < -1e-5):
                print(f"  eps={eps} failed (success={res_s.success}, t*={res_s.x[off_t] if res_s.success else None})", flush=True)
                continue
            xs = res_s.x
            SCALE = 100_000_000
            psi_Z = [0 if j == pi_T6 else int(round(xs[j] * SCALE)) for j in range(n_psi)]
            phi_Z = [0 if j == si_T6 else int(round(xs[off_phi + j] * SCALE)) for j in range(n_phi)]
            om_Z = [0 if j == wi_T6 else int(round(xs[off_om + j] * SCALE)) for j in range(n_om)]
            bc_Z = [int(round(xs[off_bc + j] * SCALE)) for j in range(4)]
            ti_Z = [int(round(xs[off_ti + j] * SCALE)) for j in range(4)]

            min_c15_Z = min(psi_Z[a] + psi_Z[b] + psi_Z[c] for a, b, c in c15_row_cols)
            min_d12_Z = min(phi_Z[s1] + phi_Z[s2] + om_Z[w1] + om_Z[w2] for s1, s2, w1, w2 in d12_row_cols)
            min_ebc_Z = min(bc_Z[0] + bc_Z[3], bc_Z[1] + bc_Z[2], bc_Z[1] + bc_Z[3])
            min_etinf_Z = min(ti_Z[0] + ti_Z[3], ti_Z[1] + ti_Z[2], ti_Z[1] + ti_Z[3])

            max_q57_Z = None; max_q6_nonT6_Z = None; q_T6_Z = None
            for ti, (d, _, _) in enumerate(alive_tiles):
                q = (
                    SCALE * (6 - d)
                    + sum(psi_Z[p] for p in tile_p12[ti])
                    + sum(phi_Z[s] for s in tile_s10[ti])
                    + sum(om_Z[w] for w in tile_w8[ti])
                )
                is_b7, is_c7, kL_bc, kR_bc = tile_bc_meta[ti]
                q += kL_bc * (bc_Z[0] if is_b7 else bc_Z[1]) + kR_bc * (bc_Z[2] if is_c7 else bc_Z[3])
                is_u6a, is_u7, kL_ti, kR_ti = tile_tinf_meta[ti]
                q += kL_ti * (ti_Z[0] if is_u6a else ti_Z[1]) + kR_ti * (ti_Z[2] if is_u7 else ti_Z[3])
                if d != 6:
                    if max_q57_Z is None or q > max_q57_Z: max_q57_Z = q
                elif ti == t6_tile_idx:
                    q_T6_Z = q
                else:
                    if max_q6_nonT6_Z is None or q > max_q6_nonT6_Z: max_q6_nonT6_Z = q

            all_ok = (
                min_c15_Z >= 0 and min_d12_Z >= 0 and min_ebc_Z >= 0 and min_etinf_Z >= 0
                and max_q57_Z < 0 and (max_q6_nonT6_Z is None or max_q6_nonT6_Z <= 0) and q_T6_Z == 0
            )
            print(
                f"  >>> EXACT Z VERIFICATION (eps={eps}, SCALE={SCALE:,}): {'PASS!!' if all_ok else 'FAIL'}\n"
                f"      min_crown15_Z  = {min_c15_Z} (>= 0)\n"
                f"      min_diam12_Z   = {min_d12_Z} (>= 0)\n"
                f"      min_ebc_Z      = {min_ebc_Z} (>= 0)\n"
                f"      min_etinf_Z    = {min_etinf_Z} (>= 0)\n"
                f"      max_q57_Z      = {max_q57_Z} (< 0 !!)\n"
                f"      max_q6_nonT6_Z = {max_q6_nonT6_Z} (<= 0 !!)\n"
                f"      q_T6_Z         = {q_T6_Z} (== 0 !!)",
                flush=True,
            )
            exact_Z_cert = {
                "pass_exact_Z": all_ok,
                "eps": eps,
                "scale": SCALE,
                "safe_lp_t_star": float(res_s.x[off_t]),
                "min_crown15_Z": min_c15_Z,
                "min_diam12_Z": min_d12_Z,
                "min_ebc_Z": min_ebc_Z,
                "min_etinf_Z": min_etinf_Z,
                "max_q57_Z": max_q57_Z,
                "max_q6_nonT6_Z": max_q6_nonT6_Z,
                "q_T6_Z": q_T6_Z,
                "bc_Z": bc_Z,
                "tinf_Z": ti_Z,
            }
            if all_ok:
                cert_path = HERE / "r13_567_exact_int_certificate.npz"
                np.savez_compressed(
                    cert_path,
                    scale=np.int64(SCALE),
                    p_keys=np.array(psi_keys, dtype=np.int16),
                    psi=np.array(psi_Z, dtype=np.int64),
                    s_keys=np.array(phi_keys, dtype=np.int16),
                    phi=np.array(phi_Z, dtype=np.int64),
                    w_keys=np.array(om_keys, dtype=np.int16),
                    om=np.array(om_Z, dtype=np.int64),
                    bc=np.array(bc_Z, dtype=np.int64),
                    tinf=np.array(ti_Z, dtype=np.int64),
                )
                print(f"  *** SAVED EXACT Z CERTIFICATE TO {cert_path} ***", flush=True)
                break

    summary = {
        "probe": "Probe 8C: COMPLETE r <= 13 {5,6,7} Closure with E_BC + E_TINF (Zero Wheel-Lifting!)",
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "t_star": t_val,
        "n_tiles": n_tiles,
        "n_c15": n_c15,
        "n_d12": n_d12,
        "supp_tiles": len(supp_t),
        "supp_c15": len(supp_c),
        "supp_d12": len(supp_d),
        "top_tiles": top_tiles,
        "exact_Z_cert": exact_Z_cert,
    }
    out = HERE / "probe8c_rmax13_ebc_etinf_summary.json"
    out.write_text(json.dumps(summary, indent=2))
    print(f"\n=== Probe 8C DONE in {summary['elapsed_s']}s! Saved {out} ===", flush=True)


if __name__ == "__main__":
    main()
