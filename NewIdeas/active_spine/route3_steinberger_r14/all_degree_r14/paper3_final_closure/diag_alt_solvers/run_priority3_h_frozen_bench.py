#!/usr/bin/env python3
"""
Track B Priority 3 (Part 1): Isolated Decomposition & Solver Benchmarking.

Benchmarks on `paper3_v8_state.pkl` (read-only) with all M=45+ certified EPs:
  1. `H_FROZEN_BB_ONLY`: Freeze all `hitsH | is_nu8` at exact C++-verified `w_hfixed` (0 open d=8..inf),
     solve ONLY `B -> B` + `9BB + BBB` + `M` EPs on all `d <= 7` B-shells (`~133k` shells).
     Quantifies whether `B <-> H` coupling is mathematically necessary!
  2. `H_FROZEN_PLUS_1RING_H`: Allow pure 1-ring `H23` (`k >= K_base`) + `8BB` crown + `Fg9 <= 0.59880`
     while freezing all 2-ring `B -> H` rules (`loc_hitsH & ~loc_is_h23`), testing if 2-ring `B->H`
     coupling is what closes the gap.
  3. IPM tolerance / active-set sizing benchmark (`tol = 1e-4` vs `2e-5`, `na = 12k` vs `24k`).
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import pickle
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, vstack as sp_vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"
NEW_EPS = P3 / "new_dw_eps"
ALT = P3 / "diag_alt_solvers"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    cpp_cp5,
    cpp_eval_words_per_shift,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB
from solve_paper3_v8_zero_gap_5g_dw import VETTED_TPL_NAMES, load_ep_from_npz, FG_CACHE_PKL, STATE_PKL

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
SCALE_FIN = 720_720


def main() -> None:
    t0 = time.time()
    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_rls_10 = ev.expand_signed_schemas(br.build_phi_rsst8_schemas())
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]

    # 1. Build exact H-closed w_full_hf (same as diag_32b: nudge H23 so cpp_cp5 <= 0.59880)
    _, adj0 = lp.build_int_rules_from_weights(hb_basis, list(hb_w0_arr), SCALE_FIN)
    cp5_0, m5g_0 = cpp_cp5(rsst8_rls_S + adj0, SCALE_FIN)
    h23_ks = list(range(K_base, K_full))
    n_h23 = len(h23_ks)
    ri, cj, vl, rb = [], [], [], []; rs = 0
    for g5 in sorted(cp5_0.keys()):
        if g5[2] >= 9:
            continue
        c0 = float(cp5_0[g5]) / SCALE_FIN
        fit10 = gfp._make_sym_fitter(10, [g5[0], g5[1], g5[2], g5[3], g5[4], 5, 5, 5, 5, 5])
        row_d = {}
        for idx_h, k in enumerate(h23_ks):
            if unit_rules_full[k][0][0] != g5[2]:
                continue
            for rl in unit_rules_full[k]:
                if fit10(False, 2, rl) is not None:
                    row_d[idx_h] = row_d.get(idx_h, 0.0) + 1.0
        if c0 > 0.59880 or row_d:
            for idx_h, mult in row_d.items():
                ri.append(rs); cj.append(idx_h); vl.append(mult)
            rb.append(0.59880 - c0); rs += 1
    A_h = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, n_h23))
    A_pm = csc_matrix(np.hstack([A_h.toarray(), -A_h.toarray()]))
    res_h = linprog(np.ones(2 * n_h23), A_ub=A_pm, b_ub=np.array(rb), bounds=[(0.0, 0.05)] * (2 * n_h23), method="highs")
    w_full_hf = hb_w0_arr.copy()
    if res_h.success:
        dh23 = res_h.x[:n_h23] - res_h.x[n_h23:]
        w_full_hf[K_base:] += dh23
    else:
        hits9_f = np.array([any(ck == ".sp" and v[0] == 2 and v[2] >= 9 for ck, v in sc[3]) for sc in hb_basis])
        w_full_hf[hits9_f & (w_full_hf > 0)] *= 0.9980
    _, adj_hf = lp.build_int_rules_from_weights(hb_basis, list(w_full_hf), SCALE_FIN)
    comb_hf = rsst8_rls_S + adj_hf
    cp5_hf, m5g_hf = cpp_cp5(comb_hf, SCALE_FIN)
    wh_hf = s2k.gen_words_from_cp5_shifted(cp5_hf, m5g_hf, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    op8_hf, _ = cpp_eval_words_per_shift(BANK_TXT, comb_hf, SCALE_FIN, [(8, list(w), 0) for w in gfp.gen_expected_words(8)], n_threads=8, max_wits=1)
    op9_14_hf = 0
    for dd in range(9, 15):
        opd, _ = cpp_eval_words_per_shift(BANK_TXT, comb_hf, SCALE_FIN, [(dd, list(w), 0) for w in wh_hf[dd]], n_threads=8, max_wits=1)
        op9_14_hf += len(opd)
    print(f"w_full_hf C++ H-verify (node_cap=0): m5g={m5g_hf/SCALE_FIN:.6f}, open_d8={len(op8_hf)}, open_d9..14={op9_14_hf} [{time.time()-t0:.1f}s]", flush=True)

    # 2. Load v8 state + ALL M=45+ EPs
    with open(STATE_PKL, "rb") as f:
        st = pickle.load(f)
    shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]
    shell_seams = [list(r) for r in st["shell_seams"]]; shell_meta = st["shell_meta"]
    raw_shell_store = st["raw_shell_store"]; st_ep_names = list(st["ep_names"])
    ns = len(shell_rows)

    _, eks, fks, ep_data_all = load_tightened_eps()
    by_name = {ep["name"]: ep for ep in ep_data_all}
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in by_name: by_name[name] = load_ep_from_npz(p, eks, fks)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in by_name: by_name[p.name] = load_ep_from_npz(p, eks, fks)
    ep_data = [by_name[nm] for nm in st_ep_names]
    seen_ep = set(st_ep_names); extra_eps = []
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen_ep:
            ep_data.append(by_name[p.name]); extra_eps.append(by_name[p.name]); seen_ep.add(p.name)
    if extra_eps:
        ep_wc = {}
        for idx, raw in enumerate(raw_shell_store):
            d = int(raw["d"]); lk = list(raw["link"]); sh_i = raw["witness_shell"]
            for ep in extra_eps:
                if d <= 7 and max(lk) >= 8:
                    wk = (ep["name"], d, tuple(lk))
                    if wk not in ep_wc: ep_wc[wk] = exact_seam_terms_for_word(d, lk, ep["be_lp"], ep["bf_lp"], ep["tau_lp"])
                    val = sum(ws for ws, cs in ep_wc[wk] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
                else:
                    val = 0.0
                shell_seams[idx].append(val)
    M = len(ep_data)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    is_nu8_f = np.array([hb_basis[k][1] == 8 for k in range(K_full)], dtype=bool)
    hits_8_f = np.zeros(K_full, dtype=bool); hits_9_f = np.zeros(K_full, dtype=bool)
    has_sp3_f = np.zeros(K_full, dtype=bool); has_hf_f = np.zeros(K_full, dtype=bool)
    tier_f = np.zeros(K_full, dtype=np.int32); is_hat5_only_f = np.zeros(K_full, dtype=bool)
    for k, sc in enumerate(hb_basis):
        for ck, v in sc[3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8_f[k] = True
                if v[2] >= 9: hits_9_f[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3_f[k] = True
            if ck in (".hat", ".fan"): has_hf_f[k] = True
        if has_hf_f[k]:
            is_b = all((v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9))
                       for ck, v in sc[3] if ck in (".hat", ".fan"))
            tier_f[k] = 2 if is_b else 3
            if tier_f[k] == 3:
                is_hat5_only_f[k] = all(
                    ((v[1], v[2]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9))) if ck == ".hat"
                    else ((v[2], v[3]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9)))
                    for ck, v in sc[3] if ck in (".hat", ".fan")
                )
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]):
            tier_f[k] = 1
    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    is_hbw0_nz_f = (np.arange(K_full) < K_base) & (np.abs(hb_w0_arr) > 1e-9)
    active_nb = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f | is_hbw0_nz_f)).tolist()
    active_ks = active_nb + list(range(K_base, K_full))
    K_nb = len(active_nb); K = len(active_ks)
    loc_is_nu8 = is_nu8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_hitsH = (hits_8_f | hits_9_f)[active_ks]; loc_is_h23 = np.arange(K) >= K_nb
    loc_w_hf = w_full_hf[active_ks].copy()
    loc_is_w0nz = np.abs(hb_w0_arr[active_ks]) > 1e-9
    loc_broad = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    # Test 1: H_FROZEN_BB_ONLY on B-shells ONLY (d <= 7)
    b_idx = [i for i, m in enumerate(shell_meta) if m[0] <= 7]
    nsB = len(b_idx); nf_9B = n_c9 + n_cb
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for ii in b_idx:
        for k, v in shell_rows[ii][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in shell_fcnts[ii].items():
            if cid >= n_c8: fix.append(cid - n_c8); fdt.append(float(mult))
        fip.append(len(fix))
    SB = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(nsB, K))
    FB_9B = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(nsB, nf_9B))
    b0_B = np.array([shell_rows[ii][1] for ii in b_idx], dtype=np.float64)
    sm_B = np.array([shell_seams[ii] for ii in b_idx], dtype=np.float64)

    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    FC_9B = csc_matrix(csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), nf_9B)))
    b_fc_9B = np.array(rb_fc)

    free_b = np.flatnonzero((~loc_hitsH) & (~loc_is_nu8)).astype(np.int32)
    fixed_b = np.flatnonzero(loc_hitsH | loc_is_nu8).astype(np.int32)
    Kfb = len(free_b)
    b0_eff_B = b0_B + (SB[:, fixed_b] @ loc_w_hf[fixed_b])
    SB_free = SB[:, free_b].tocsr()

    off_w = 0; off_f = Kfb; off_al = Kfb + nf_9B; off_z = off_al + M; nvars = off_z + 1
    c_b = np.zeros(nvars); c_b[off_z] = 1.0
    bnds_b = [(float(loc_w_hf[k] - 2.60), float(loc_w_hf[k] + 2.60)) for k in free_b] + [(-0.8, 0.8)] * nf_9B + [(0.0, 1.0)] * M + [(0.0, None)]
    A_eq_b = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
    FCa = FC_9B.tocoo()
    A_fc_b = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(FC_9B.shape[0], nvars))

    v0_b = (SB @ loc_w_hf) + b0_B + sm_B[:, -1]
    act_b = set(np.argsort(-v0_b)[:5000].tolist())
    ts_b = time.time(); z_hf_b = 1.0
    for rnd in range(10):
        idx_a = np.array(sorted(act_b), dtype=np.int32); na = len(idx_a)
        Sa = SB_free[idx_a].tocoo(); Fa = FB_9B[idx_a].tocoo(); sma = sm_B[idx_a]; sr, sc = np.nonzero(sma)
        A_sh = csc_matrix(
            (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
             (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
              np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
            shape=(na, nvars),
        )
        res = linprog(c_b, A_ub=sp_vstack([A_sh, A_fc_b], format="csc"), b_ub=np.concatenate([-b0_eff_B[idx_a], b_fc_9B]),
                      A_eq=A_eq_b, b_eq=np.array([1.0]), bounds=bnds_b, method="highs-ipm",
                      options={"run_crossover": False, "ipm_optimality_tolerance": 2e-5, "threads": 4})
        assert res.x is not None, res.message
        x = res.x
        z_hf_b = float(x[off_z])
        a_b = np.maximum(0.0, x[off_al:off_al + M]); a_b /= a_b.sum()
        v_sh = (SB_free @ x[:Kfb]) + (FB_9B @ x[off_f:off_f + nf_9B]) + b0_eff_B + (sm_B @ a_b) - z_hf_b
        nsh = [int(i) for i in np.flatnonzero(v_sh > 3e-5) if int(i) not in act_b]
        nsh.sort(key=lambda i: -v_sh[i])
        print(f"  [H_FROZEN_BB_ONLY.{rnd}] ok={res.success} st={res.status} na={na:5d} z_pure={z_hf_b:+.6f} +nsh={len(nsh[:3500])} mv_all={v_sh.max():+.4e} [{time.time()-ts_b:.1f}s]", flush=True)
        if not nsh:
            break
        act_b.update(nsh[:3500])
    dt_hf_b = time.time() - ts_b

    # Test 2: Also allow ALL 1-ring H23 + pure 1-ring tier==0 hitsH rules (freeze ONLY 2-ring B->H rules!)
    # on ALL 169,509 shells!
    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for idx in range(ns):
        for k, v in shell_rows[idx][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in shell_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
    b0_all = np.array([r[1] for r in shell_rows], dtype=np.float64)
    sm_all = np.array(shell_seams, dtype=np.float64)

    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for ka, kb, kc in alive_8bb:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    FC_pure = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_pure = np.array(rb_fc, dtype=np.float64)

    with open(FG_CACHE_PKL, "rb") as f:
        fg_data = pickle.load(f)
    Fg9_all = fg_data["Fg9"]; c0_9 = fg_data["c0_9"]; arg9 = fg_data["arg9"]

    loc_tier = tier_f[active_ks]
    # Freeze 2-ring B->H rules: loc_hitsH & (loc_tier >= 1) & (~loc_is_h23)
    allow_1r = (~loc_hitsH) | (loc_tier == 0) | loc_is_h23
    w_lo_1r = np.empty(K); w_hi_1r = np.empty(K)
    for k in range(K):
        w0 = float(loc_w_hf[k])
        if not allow_1r[k]:
            w_lo_1r[k] = w0; w_hi_1r[k] = w0
        elif loc_is_nu8[k] and not loc_is_h23[k]:
            if loc_h9[k]: w_lo_1r[k] = 0.0; w_hi_1r[k] = max(0.0, w0)
            else: w_lo_1r[k] = w0; w_hi_1r[k] = w0
        else:
            w_lo_1r[k] = w0 - 2.60
            w_hi_1r[k] = min(w0, w0 + 2.60) if loc_broad[k] else (w0 + 2.60)
    free_1r = np.flatnonzero(w_hi_1r > w_lo_1r + 1e-12).astype(np.int32)
    fixed_1r = np.flatnonzero(w_hi_1r <= w_lo_1r + 1e-12).astype(np.int32)
    Kf1 = len(free_1r)
    w_base_1r = np.clip(loc_w_hf, w_lo_1r, w_hi_1r)
    b0_eff_1r = b0_all + (S_all[:, fixed_1r] @ w_base_1r[fixed_1r])
    S_free_1r = S_all[:, free_1r].tocsr()
    Fg9_free_1r = Fg9_all[:, free_1r].tocsr()
    Fg9_fix_1r = Fg9_all[:, fixed_1r] @ w_base_1r[fixed_1r]

    off_w = 0; off_f = Kf1; off_al = Kf1 + n_f_tot; off_z = off_al + M; nvars_1r = off_z + 1
    c_1r = np.zeros(nvars_1r); c_1r[off_z] = 1.0
    bnds_1r = [(float(w_lo_1r[k]), float(w_hi_1r[k])) for k in free_1r] + [(-0.8, 0.8)] * n_f_tot + [(0.0, 1.0)] * M + [(0.0, None)]
    A_eq_1r = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars_1r))

    act_sh = set(np.argsort(-((S_all @ w_base_1r) + b0_all + sm_all[:, -1]))[:6000].tolist())
    act_fc = set(range(len(alive_8bb), FC_pure.shape[0])) | set(range(0, len(alive_8bb), 4))
    act_g9 = set(arg9.tolist())
    ts_1r = time.time(); z_1r = 1.0
    for rnd in range(12):
        idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
        idx_fc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(idx_fc)
        idx_g9 = np.array(sorted(act_g9), dtype=np.int32); ng9 = len(idx_g9)
        Sa = S_free_1r[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_all[idx_a]; sr, sc = np.nonzero(sma)
        A_sh = csc_matrix(
            (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
             (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
              np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
            shape=(na, nvars_1r),
        )
        FCa = FC_pure[idx_fc].tocoo()
        A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars_1r))
        G9a = Fg9_free_1r[idx_g9].tocoo()
        A_g9 = csc_matrix((G9a.data, (G9a.row, off_w + G9a.col)), shape=(ng9, nvars_1r))
        res = linprog(c_1r, A_ub=sp_vstack([A_sh, A_fc, A_g9], format="csc"),
                      b_ub=np.concatenate([-b0_eff_1r[idx_a], b_fc_pure[idx_fc], (0.59880 - c0_9 - Fg9_fix_1r)[idx_g9]]),
                      A_eq=A_eq_1r, b_eq=np.array([1.0]), bounds=bnds_1r, method="highs-ipm",
                      options={"run_crossover": False, "ipm_optimality_tolerance": 2e-5, "threads": 4})
        assert res.x is not None, res.message
        x = res.x
        w_out = w_base_1r.copy(); w_out[free_1r] = x[:Kf1]
        f_out = x[off_f:off_f + n_f_tot]
        a_out = np.maximum(0.0, x[off_al:off_al + M]); a_out /= a_out.sum()
        z_1r = float(x[off_z])
        v_sh = (S_free_1r @ x[:Kf1] + F_all @ f_out + b0_eff_1r + sm_all @ a_out) - z_1r
        v_fc = (FC_pure @ f_out) - b_fc_pure
        v_g9 = (Fg9_all @ w_out + c0_9) - 0.59880
        add_s = [int(i) for i in np.flatnonzero(v_sh > 3e-5) if int(i) not in act_sh]
        add_f = [int(i) for i in np.flatnonzero(v_fc > 3e-5) if int(i) not in act_fc]
        add_g = [int(i) for i in np.flatnonzero(v_g9 > 3e-5) if int(i) not in act_g9]
        add_s.sort(key=lambda i: -v_sh[i]); add_f.sort(key=lambda i: -v_fc[i]); add_g.sort(key=lambda i: -v_g9[i])
        print(f"  [NO_2RING_BH.{rnd}] ok={res.success} st={res.status} na={na:5d} z_pure={z_1r:+.6f} +({len(add_s[:4000])},{len(add_f[:3500])},{len(add_g[:1500])}) mv_all=({v_sh.max():+.2e},{v_fc.max():+.2e},{v_g9.max():+.2e}) [{time.time()-ts_1r:.1f}s]", flush=True)
        if not add_s and not add_f and not add_g:
            break
        act_sh.update(add_s[:4000]); act_fc.update(add_f[:3500]); act_g9.update(add_g[:1500])
    dt_1r = time.time() - ts_1r

    summary = {
        "M": M,
        "w_full_hf_open_d8": len(op8_hf),
        "w_full_hf_open_d9_14": op9_14_hf,
        "w_full_hf_m5g": m5g_hf / SCALE_FIN,
        "H_FROZEN_BB_ONLY": {"Kf": int(Kfb), "nsB": nsB, "z_pure": z_hf_b, "wall_s": round(dt_hf_b, 2)},
        "NO_2RING_BH": {"Kf": int(Kf1), "ns": ns, "z_pure": z_1r, "wall_s": round(dt_1r, 2)},
    }
    (ALT / "priority3_h_frozen_bench.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nDONE Priority 3 H-frozen bench: {summary}", flush=True)


if __name__ == "__main__":
    main()
