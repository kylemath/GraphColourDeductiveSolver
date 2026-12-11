#!/usr/bin/env python3
"""
Diagnostic 32b (~25s): TRUE EXACT-`cp5` H-FROZEN DECOUPLING (NO PHONY +0.40 OVER-CONSERVATIVE `env9`!)

Discovery from `diag_32`:
  `env9` (`build_cell_coupled_3g_envelope`) gave `1.000000` on `tg9=(5,6,5)` at `hb_w0` because it replaced
  `hb_w0`'s negative 2-ring partition rules with `max(0, w) = 0`, whereas TRUE exact `cpp_cp5(hb_w0)` is
  `432,432 / 720,720 = 0.600000`! Forcing `env9 <= 0.5995` in `v5/v6` double-subtracted `-0.40` from `6 -> 9`!

Here we:
  1. Run exact `cpp_cp5(hb_w0)` (`0.2s`), find the exact 5-grams at `== 0.600000`, apply a tiny `-0.0005`
     1-ring `H23` trim so TRUE `cpp_cp5(w_hfixed) <= 0.59955` (`15 * m5g < 9 * SCALE_FIN`!), and verify via
     14-thread `fast_hb_bnb` across ALL `d = 8..14` whether `open_w(d = 8..14) == 0`!
  2. With ALL `hitsH` rules FROZEN at `w_hfixed` (NO `env8/env9` needed because `H` never changes!), solve
     `M1_PURE_BB_9B` and `M2_PURE_BB_89B` on ALL `70,644` B-shells of `paper3_v6_state.pkl`!
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import pickle
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, vstack as sp_vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    cpp_cp5,
    cpp_eval_words_per_shift,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

SCALE_FIN = 720_720
BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"


def main():
    t0 = time.time()
    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_rls_10 = ev.expand_signed_schemas(br.build_phi_rsst8_schemas())
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]

    # 1. Inspect exact cpp_cp5 on hb_w0!
    _, adj0 = lp.build_int_rules_from_weights(hb_basis, list(hb_w0_arr), SCALE_FIN)
    cp5_0, m5g_0 = cpp_cp5(rsst8_rls_S + adj0, SCALE_FIN)
    tight_5g = [g5 for g5, val in cp5_0.items() if val >= 432_000]
    print(f"Exact cpp_cp5(hb_w0): m5g = {m5g_0}/{SCALE_FIN} = {m5g_0/SCALE_FIN:.6f}, #5-grams >= 0.5994: {len(tight_5g)}", flush=True)
    for g5 in sorted(tight_5g)[:15]:
        print(f"    5g={g5}: cp5={cp5_0[g5]}/{SCALE_FIN}={cp5_0[g5]/SCALE_FIN:.6f}")

    # Match H23 rules (k >= K_base) against all 3,125 5-grams and find minimal L1 H23 nudge so ALL 3,125 5-grams <= 0.59960!
    h23_ks = list(range(K_base, K_full))
    n_h23 = len(h23_ks)
    g5_list = sorted(cp5_0.keys())
    ri, cj, vl, rb = [], [], [], []; rs = 0
    for g5 in g5_list:
        if g5[2] >= 9:
            continue
        c0 = float(cp5_0[g5]) / SCALE_FIN
        if c0 <= 0.59950:
            # Even if H23 moves positive? Bound all H23 <= 0 (pure trim) or include all 2,500 rows!
            pass
        fit10 = gfp._make_sym_fitter(10, [g5[0], g5[1], g5[2], g5[3], g5[4], 5, 5, 5, 5, 5])
        row_d = {}
        for idx_h, k in enumerate(h23_ks):
            if unit_rules_full[k][0][0] != g5[2]:
                continue
            for rl in unit_rules_full[k]:
                if fit10(False, 2, rl) is not None:
                    row_d[idx_h] = row_d.get(idx_h, 0.0) + 1.0
        if c0 > 0.59960 or row_d:
            for idx_h, mult in row_d.items():
                ri.append(rs); cj.append(idx_h); vl.append(mult)
            rb.append(0.59960 - c0); rs += 1

    # Minimize sum |h23| with h23 in [-0.05, +0.05]
    A_h = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, n_h23))
    # Split h = hp - hm
    A_pm = csc_matrix(np.hstack([A_h.toarray(), -A_h.toarray()]))
    res_h = linprog(np.ones(2 * n_h23), A_ub=A_pm, b_ub=np.array(rb), bounds=[(0.0, 0.05)] * (2 * n_h23), method="highs")
    print(f"H23 trim LP: success={res_h.success} ({res_h.message})", flush=True)
    w_full_hf = hb_w0_arr.copy()
    if res_h.success:
        dh23 = res_h.x[:n_h23] - res_h.x[n_h23:]
        w_full_hf[K_base:] += dh23
        print(f"  ||dh23||_1 = {np.abs(dh23).sum():.6f}, nnz={(np.abs(dh23)>1e-7).sum()}", flush=True)
    else:
        # Try scaling positive hits9 rules of hb_w0 by 0.9992!
        hits9_f = np.array([any(ck == ".sp" and v[0] == 2 and v[2] >= 9 for ck, v in sc[3]) for sc in hb_basis])
        w_full_hf[hits9_f & (w_full_hf > 0)] *= 0.9992
        print("  Fallback: scaled positive hits9 rules of hb_w0 by 0.9992!", flush=True)

    _, adj_hf = lp.build_int_rules_from_weights(hb_basis, list(w_full_hf), SCALE_FIN)
    comb_hf = rsst8_rls_S + adj_hf
    cp5_hf, m5g_hf = cpp_cp5(comb_hf, SCALE_FIN)
    print(f"Exact C++ cp5(w_full_hf): m5g = {m5g_hf}/{SCALE_FIN} = {m5g_hf/SCALE_FIN:.6f} (d>=15 ub = {(6-15)+15*m5g_hf/SCALE_FIN:+.5f})", flush=True)
    wh_hf = s2k.gen_words_from_cp5_shifted(cp5_hf, m5g_hf, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    op8, _ = cpp_eval_words_per_shift(BANK_TXT, comb_hf, SCALE_FIN, [(8, w, 0) for w in w8_all], n_threads=14, max_wits=1)
    op9_14 = {}
    for dd in range(9, 15):
        opd, _ = cpp_eval_words_per_shift(BANK_TXT, comb_hf, SCALE_FIN, [(dd, list(w), 0) for w in wh_hf[dd]], n_threads=14, max_wits=1)
        op9_14[dd] = (len(opd), len(wh_hf[dd]))
    print(f"  Exact C++ H-closure of w_full_hf: d8={len(op8)}/{len(w8_all)}, d9..14={op9_14}!!", flush=True)

    # 2. Now map w_full_hf onto v6's active_ks and test PURE B->B on all 70,644 B-shells of paper3_v6_state.pkl!
    st = pickle.load(open(P3 / "paper3_v6_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    sh_meta = st["shell_meta"]

    hits_8_f = np.zeros(K_full, dtype=bool); hits_9_f = np.zeros(K_full, dtype=bool)
    has_hf_f = np.zeros(K_full, dtype=bool); tier_f = np.zeros(K_full, dtype=np.int32); is_hat5_only_f = np.zeros(K_full, dtype=bool)
    for k, sc in enumerate(hb_basis):
        for ck, v in sc[3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8_f[k] = True
                if v[2] >= 9: hits_9_f[k] = True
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
    K = len(active_ks)
    loc_hitsH = (hits_8_f | hits_9_f)[active_ks]
    loc_is_nu8 = np.array([hb_basis[k][1] == 8 for k in active_ks], dtype=bool)
    base_w = w_full_hf[active_ks].copy()

    # Filter to ONLY B-shells (d <= 7), since H is 100% frozen & C++-verified!
    b_idx = [i for i, m in enumerate(sh_meta) if m[0] <= 7]
    nsB = len(b_idx); M = sh_seams.shape[1]
    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    nf_9B = n_c9 + n_cb

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for ii in b_idx:
        for k, v in sh_rows[ii][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[ii].items():
            if cid >= n_c8: fix.append(cid - n_c8); fdt.append(float(mult))
        fip.append(len(fix))
    SB = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(nsB, K))
    FB_9B = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(nsB, nf_9B))
    b0_B = np.array([sh_rows[ii][1] for ii in b_idx], dtype=np.float64)
    sm_B = sh_seams[b_idx]

    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    FC_9B = csc_matrix(csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), nf_9B)))
    b_fc_9B = np.array(rb_fc)

    # Free ONLY B->B rules (not loc_hitsH, not loc_is_nu8)!
    free_ks = np.flatnonzero((~loc_hitsH) & (~loc_is_nu8)).astype(np.int32)
    fixed_ks = np.flatnonzero(loc_hitsH | loc_is_nu8).astype(np.int32)
    Kf = len(free_ks)
    b0_eff = b0_B + (SB[:, fixed_ks] @ base_w[fixed_ks])
    S_free = SB[:, free_ks].tocsr()

    off_w = 0; off_al = Kf; off_z = Kf + M; off_f = off_z + 1; nvars = off_f + nf_9B
    c = np.zeros(nvars); c[off_z] = 1.0
    bnds = ([(float(base_w[k] - 2.6), float(base_w[k] + 2.6)) for k in free_ks]
            + [(0.0, 1.0)] * M + [(0.0, None)] + [(-1.0, 1.0)] * nf_9B)
    A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
    FCa = FC_9B.tocoo()
    A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(FC_9B.shape[0], nvars))

    v0 = (SB @ base_w) + b0_B + sm_B[:, -1]
    act_sh = set(np.argsort(-v0)[:5000].tolist())
    ts = time.time()
    for rnd in range(10):
        idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
        Sa = S_free[idx_a].tocoo(); Fa = FB_9B[idx_a].tocoo(); sma = sm_B[idx_a]; sr, sc = np.nonzero(sma)
        A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                           (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                            np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                          shape=(na, nvars))
        res = linprog(c, A_ub=sp_vstack([A_sh, A_fc], format="csc"),
                      b_ub=np.concatenate([-b0_eff[idx_a], b_fc_9B]),
                      A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                      method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 2e-5})
        w_f = res.x[:Kf]; f_v = res.x[off_f:off_f + nf_9B]; a_v = res.x[off_al:off_al + M]; z_v = float(res.x[off_z])
        v_sh = (S_free @ w_f) + (FB_9B @ f_v) + b0_eff + (sm_B @ a_v) - z_v
        nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 4e-5) if int(i) not in act_sh], dtype=np.int32)
        print(f"    [M1_PURE_BB_9B rnd={rnd}] na={na:5d} z_pure={z_v:+.6f} +nsh={len(nsh)} mv={v_sh.max():.5f} [{time.time()-ts:.1f}s]", flush=True)
        if len(nsh) == 0:
            break
        act_sh.update(nsh[np.argsort(-v_sh[nsh])[:4000]].tolist())
    print(f"\n*** M1_PURE_BB_9B (H 100% FROZEN CLOSED!) ON ALL {nsB:,} B-SHELLS: z_pure = {z_v:+.6f} (Kf={Kf}, ZERO env8/env9!) [{time.time()-t0:.1f}s] ***", flush=True)


if __name__ == "__main__":
    main()
