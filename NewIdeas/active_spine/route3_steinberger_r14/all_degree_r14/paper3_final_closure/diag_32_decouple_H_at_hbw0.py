#!/usr/bin/env python3
"""
Diagnostic 32 (~45s): CAN WE FREEZE `H = {8..inf}` 100% CLOSED AT `hb_w0` AND SOLVE `B = {5,6,7}` CLEANLY?!

1. Tests nudging `hb_w0` slightly on `H23` (or scaling `hb_w0` by `0.9995`) so `15 * raw_max_5g < 9 * SCALE_FIN`
   AND checks with `fast_hb_bnb` across ALL `d = 8..14` whether `open_w(d = 8..14) == 0`!
2. Tests 3 ultra-clean `H`-decoupled regimes on ALL `75,798` v6 shells:
   - `M1_PURE_BB_ONLY`      : ALL `hitsH` rules 100% FROZEN at `hb_w0_Hclosed`!
                              Free ONLY: `B -> B` (`~4,360` rules) + `9BB + BBB` crowns + `39` DW EPs!
                              (If `z_pure == 0`, `d = 8..inf` NEVER EVEN NEEDS TO BE TOUCHED!)
   - `M2_BB_PLUS_8BB_CROWN` : `M1` + `8BB` 1-ring crown (`d = 9..inf` STILL 100% untouched!)
   - `M3_BB_PLUS_1RING_H`   : `M2` + pure 1-ring `t0 + H23` (`0` 2-ring `B -> H` changes -> ZERO 2-ring H whack-a-mole!)
"""
from __future__ import annotations

from collections import Counter, defaultdict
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
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
    cpp_cp5,
    cpp_eval_words_per_shift,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

SCALE_FIN = 720_720
BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
CAP_5G = 0.59950


def main():
    t0 = time.time()
    st = pickle.load(open(P3 / "paper3_v6_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams = np.array(st["shell_seams"], dtype=np.float64)
    sh_meta = st["shell_meta"]
    ns, M = sh_seams.shape
    d_sh = np.array([m[0] for m in sh_meta], dtype=np.int32)
    b_mask_sh = d_sh <= 7
    print(f"Loaded v6 state: ns={ns:,} shells (B-shells={int(b_mask_sh.sum()):,}, H-shells={int((~b_mask_sh).sum()):,}), M={M} [{time.time()-t0:.1f}s]", flush=True)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_rls_10 = ev.expand_signed_schemas(br.build_phi_rsst8_schemas())
    rsst8_rls_S = [(rl[0], rl[1] * (SCALE_FIN // 10), rl[2]) for rl in rsst8_rls_10]
    rsst8_plain = defaultdict(list)
    for rl in rsst8_rls_10: rsst8_plain[rl[0]].append(rl)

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
    active_h23 = list(range(K_base, K_full))
    active_ks = active_nb + active_h23
    K_nb = len(active_nb); K = len(active_ks)
    loc_basis = [hb_basis[k] for k in active_ks]; loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hitsH = (loc_h8 | loc_h9)
    loc_is_h23 = np.arange(K) >= K_nb
    loc_w0 = hb_w0_arr[active_ks].copy()
    loc_is_w0nz = np.abs(loc_w0) > 1e-9
    loc_2r_bh = loc_hitsH & (loc_tier >= 1) & (~loc_is_h23)
    loc_neg_bh = loc_2r_bh & (loc_w0 < -1e-9)
    loc_pos_bh = loc_2r_bh & (loc_w0 >= -1e-9)
    loc_broad = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    # 1. Check which 5-gram gives raw_max_5g == 0.600000 at hb_w0, and find minimal H23 trim to get < 0.59980 with 0 open on d=8..14!
    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, m0)
    print(f"At exact hb_w0: max M0[9] = {M0_base[9][1].max():.6f}, top 5 tg9:", flush=True)
    for idx9 in np.argsort(-M0_base[9][1])[:8]:
        inv9 = {v: k for k, v in M0_base[9][0].items()}
        print(f"    tg9={inv9[int(idx9)]}: m9={M0_base[9][1][idx9]:.6f}")

    # Find minimal H23 / hb_w0 perturbation that drops max_5g <= 0.59960 while keeping d=8..14 0 open!
    envs = {}
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_basis[:K_nb], loc_units[:K_nb], rsst8_plain)
        seen = {}
        for tid, r8_c, rd in rows:
            rd_w = {}
            for (kind, iv), val in rd.items():
                if kind == "u":
                    kk = ek[iv]
                    if loc_neg_bh[kk]: continue
                    rd_w[kk] = rd_w.get(kk, 0.0) + val
                else:
                    rd_w[iv] = rd_w.get(iv, 0.0) + val
            sig = (tid, tuple(sorted(rd_w.items())))
            if sig not in seen or r8_c > seen[sig]: seen[sig] = r8_c
        envs[td] = (tg, tid_m, [(tid, r8_c, dict(terms)) for (tid, terms), r8_c in seen.items()])
    tg8, tid8_m, env8_rows = envs[8]; tg9, tid9_m, env9_rows = envs[9]
    n_m8, n_m9 = len(tg8), len(tg9)
    _, _, fg_rows = build_exact_5g_h23_coupling(loc_units, K_nb, tid9_m)

    # Tiny LP on ONLY H23 + 272 hb_w0 minimizing ||w - loc_w0||_1 s.t. fg5 <= 0.59960 and env8 <= M0[8]!
    h_ks = np.flatnonzero(loc_is_h23 | (loc_is_w0nz & loc_hitsH)).astype(np.int32)
    Kh = len(h_ks); k2h = np.full(K, -1, dtype=np.int32); k2h[h_ks] = np.arange(Kh, dtype=np.int32)
    ri, cj, vl, rb = [], [], [], []; rs = 0
    off_dp = 0; off_dm = Kh; off_m8 = 2 * Kh; off_m9 = off_m8 + n_m8; nv_h = off_m9 + n_m9
    for off_mt, rows_t in ((off_m8, env8_rows), (off_m9, env9_rows)):
        for tid, r8_c, rd_w in rows_t:
            cst = r8_c + sum(val * float(loc_w0[k]) for k, val in rd_w.items())
            for k, val in rd_w.items():
                hk = int(k2h[k])
                if hk >= 0: ri.extend([rs, rs]); cj.extend([off_dp + hk, off_dm + hk]); vl.extend([val, -val])
            ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0); rb.append(-cst); rs += 1
    for fid, (tid, h23_terms) in enumerate(fg_rows):
        cst = sum(float(mult) * float(loc_w0[k_h]) for k_h, mult in h23_terms)
        ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
        for k_h, mult in h23_terms:
            hk = int(k2h[k_h])
            if hk >= 0: ri.extend([rs, rs]); cj.extend([off_dp + hk, off_dm + hk]); vl.extend([float(mult), -float(mult)])
        rb.append(0.59960 - cst); rs += 1
    m8_exact0 = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
    bnds_h = []
    for k in h_ks:
        w0 = float(loc_w0[k])
        hi = 0.0 if loc_neg_bh[k] else (w0 + 0.5)
        lo = 0.0 if loc_pos_bh[k] else (w0 - 0.5)
        if loc_is_nu8[k] and not loc_is_h23[k]: lo = w0; hi = w0
        bnds_h.append((0.0, max(0.0, hi - w0)))
    for k in h_ks:
        w0 = float(loc_w0[k])
        hi = 0.0 if loc_neg_bh[k] else (w0 + 0.5)
        lo = 0.0 if loc_pos_bh[k] else (w0 - 0.5)
        if loc_is_nu8[k] and not loc_is_h23[k]: lo = w0; hi = w0
        bnds_h.append((0.0, max(0.0, w0 - lo)))
    bnds_h += [(-2.0, float(m8_exact0[i]) + 1e-6) for i in range(n_m8)] + [(-2.0, 3.0)] * n_m9
    c_h = np.zeros(nv_h); c_h[:2 * Kh] = 1.0
    res_h = linprog(c_h, A_ub=csc_matrix((np.array(vl), (np.array(ri), np.array(cj))), shape=(rs, nv_h)),
                    b_ub=np.array(rb), bounds=bnds_h, method="highs")
    w_hfixed = loc_w0.copy()
    if res_h.success:
        dh = res_h.x[:Kh] - res_h.x[Kh:2 * Kh]
        w_hfixed[h_ks] += dh
        print(f"Found exact H-closed anchor w_hfixed: ||w_hfixed - hb_w0||_1 = {np.abs(dh).sum():.6f} (nnz_dh={(np.abs(dh)>1e-6).sum()})!", flush=True)
        _, adj_hf = lp.build_int_rules_from_weights(loc_basis, list(w_hfixed), SCALE_FIN)
        comb_hf = rsst8_rls_S + adj_hf
        cp5_hf, m5g_hf = cpp_cp5(comb_hf, SCALE_FIN)
        wh_hf = s2k.gen_words_from_cp5_shifted(cp5_hf, m5g_hf, SCALE_FIN, {9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
        op8, _ = cpp_eval_words_per_shift(BANK_TXT, comb_hf, SCALE_FIN, [(8, list(w), 0) for w in gfp.gen_expected_words(8)], n_threads=12, max_wits=1)
        op9_14 = []
        for dd in range(9, 15):
            opd, _ = cpp_eval_words_per_shift(BANK_TXT, comb_hf, SCALE_FIN, [(dd, list(w), 0) for w in wh_hf[dd]], n_threads=12, max_wits=1)
            op9_14.extend(opd)
        print(f"  Exact C++ verify of w_hfixed: raw_max_5g={m5g_hf}/{SCALE_FIN}={m5g_hf/SCALE_FIN:.6f} (d>=15 ub={(6-15)+15*m5g_hf/SCALE_FIN:+.5f}), "
              f"open(d=8)={len(op8)}, open(d=9..14)={len(op9_14)}!!", flush=True)
    else:
        print("w_hfixed LP infeasible:", res_h.message, flush=True)

    # Build shell matrices & FC matrices
    m8_b = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8], dtype=np.float64)
    for i, tg in enumerate(tg8):
        if tg in ((7,7,7),(6,7,7),(7,6,7),(7,7,8),(7,7,9),(7,6,8),(7,6,9)): m8_b[i] = max(m8_b[i], 0.24)
        elif tg[1] <= 7 and min(tg[0], tg[2]) >= 8: m8_b[i] = max(m8_b[i], 0.50)

    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_b[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
        q_stat = -2.0 + inc
        sl = (-q_stat - 0.002) if q_stat < -0.002 else 0.0
        c8_cnt = corner_c6_ids_for_word(8, lk, c6_id)
        if c8_cnt:
            sig = tuple(sorted(c8_cnt.items()))
            if sig not in pat_min_slack or sl < pat_min_slack[sig]: pat_min_slack[sig] = sl

    ip_fc = [0]; ix_fc = []; dt_fc = []; rb_fc = []
    for ka, kb, kc in alive_8bb:
        for cid, mult in Counter((ka, kb, kc)).items(): ix_fc.append(cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    n_alive_8bb = len(alive_8bb)
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    n_alive_fc = len(rb_fc)
    for sig, sl in sorted(pat_min_slack.items()):
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(float(sl))
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc, dtype=np.float64)
    FC_9B = FC_all[n_alive_8bb:n_alive_fc, n_c8:].tocsr()
    b_fc_9B = b_fc_all[n_alive_8bb:n_alive_fc].copy()

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for idx in range(ns):
        for k, v in sh_rows[idx][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
    b0_all = np.array([r[1] for r in sh_rows], dtype=np.float64)

    def run_m(name: str, col_mask: np.ndarray, use_8bb: bool, base_w: np.ndarray):
        ts = time.time()
        w_lo = np.empty(K); w_hi = np.empty(K)
        for k in range(K):
            w0 = float(base_w[k])
            if not col_mask[k]:
                w_lo[k] = w0; w_hi[k] = w0
            elif loc_is_nu8[k] and not loc_is_h23[k]:
                if loc_h9[k]: w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
                else: w_lo[k] = w0; w_hi[k] = w0
            elif loc_neg_bh[k]:
                w_lo[k] = w0 - 2.6; w_hi[k] = 0.0
            elif loc_pos_bh[k]:
                w_lo[k] = 0.0; w_hi[k] = min(w0, w0 + 2.6) if loc_broad[k] else (w0 + 2.6)
            else:
                w_lo[k] = w0 - 2.6; w_hi[k] = min(w0, w0 + 2.6) if loc_broad[k] else (w0 + 2.6)
        free_ks = np.flatnonzero(w_hi > w_lo + 1e-12).astype(np.int32)
        Kf = len(free_ks); k2f = np.full(K, -1, dtype=np.int32); k2f[free_ks] = np.arange(Kf, dtype=np.int32)
        FC_u = FC_all if use_8bb else FC_9B
        b_fcu = b_fc_all if use_8bb else b_fc_9B
        F_u = F_all if use_8bb else F_all[:, n_c8:].tocsr()
        nf = n_f_tot if use_8bb else (n_c9 + n_cb)

        off_w = 0; off_al = Kf; off_z = Kf + M
        off_m8 = off_z + 1; off_m9 = off_m8 + n_m8; off_f = off_m9 + n_m9; nvars = off_f + nf
        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = ([(float(w_lo[k]), float(w_hi[k])) for k in free_ks]
                + [(0.0, 1.0)] * M + [(0.0, None)]
                + [(-2.0, float(m8_b[i])) for i in range(n_m8)]
                + [(-2.0, 3.0)] * n_m9
                + [(-1.0, 1.0)] * nf)

        ri = []; cj = []; vl = []; rb = []; rs = 0
        for off_mt, rows_t in ((off_m8, env8_rows), (off_m9, env9_rows)):
            for tid, r8_c, rd_w in rows_t:
                cst = r8_c
                for k, val in rd_w.items():
                    fk = int(k2f[k])
                    if fk >= 0: ri.append(rs); cj.append(off_w + fk); vl.append(val)
                    else: cst += val * float(base_w[k])
                ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0); rb.append(-cst); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            cst = 0.0
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms:
                fk = int(k2f[k_h])
                if fk >= 0: ri.append(rs); cj.append(off_w + fk); vl.append(float(mult))
                else: cst += float(mult) * float(base_w[k_h])
            rb.append(0.59960 - cst); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        fixed_ks = np.flatnonzero(k2f < 0).astype(np.int32)
        b0_eff = b0_all + (S_all[:, fixed_ks] @ base_w[fixed_ks])
        S_free = S_all[:, free_ks].tocsr()

        v0 = (S_all @ base_w) + b0_all + sh_seams[:, -1]
        act_sh = set(np.argsort(-v0)[:5000].tolist())
        act_fc = set(range(FC_u.shape[0])) if not use_8bb else set(range(0, FC_u.shape[0], 2))
        res = None; idx_a = np.array([], dtype=np.int32)
        for rnd in range(10):
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(idx_fc)
            Sa = S_free[idx_a].tocoo(); Fa = F_u[idx_a].tocoo(); sma = sh_seams[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                               (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                              shape=(na, nvars))
            FCa = FC_u[idx_fc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([-b0_eff[idx_a], b_fcu[idx_fc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 3e-5})
            if res.x is None:
                print(f"  [{name:28s}] Kf={Kf:4d} INFEASIBLE ({res.message}) [{time.time()-ts:.1f}s]", flush=True)
                return
            w_f = res.x[:Kf]; f_v = res.x[off_f:off_f + nf]; a_v = res.x[off_al:off_al + M]; z_v = float(res.x[off_z])
            v_sh = (S_free @ w_f) + (F_u @ f_v) + b0_eff + (sh_seams @ a_v) - z_v
            v_fc = (FC_u @ f_v) - b_fcu
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
            nfc_new = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            if len(nsh) == 0 and len(nfc_new) == 0: break
            act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
            act_fc.update(nfc_new[np.argsort(-v_fc[nfc_new])[:4500]].tolist())
        by_d = Counter()
        if res is not None and res.ineqlin is not None and res.ineqlin.marginals is not None and z_v > 1e-5:
            ym = -res.ineqlin.marginals[:len(idx_a)]
            for pos, ii in enumerate(idx_a):
                if ym[pos] > 1e-6: by_d[sh_meta[int(ii)][0]] += float(ym[pos])
        print(f"  [{name:28s}] Kf={Kf:4d} z_pure={z_v:+.6f} na={len(idx_a):5d} |f|={np.abs(f_v).max():.3f} "
              f"by_d={ {d: round(v,3) for d,v in sorted(by_d.items())} } [{time.time()-ts:.1f}s]", flush=True)

    print("\n=== EXACT H-FROZEN DECOUPLING TESTS ON ALL 75,798 SHELLS ===", flush=True)
    run_m("M1_PURE_BB_ONLY", ~loc_hitsH, use_8bb=False, base_w=w_hfixed)
    run_m("M2_BB_PLUS_8BB_CROWN", ~loc_hitsH, use_8bb=True, base_w=w_hfixed)
    run_m("M3_BB_PLUS_1RING_H", (~loc_hitsH) | (loc_tier == 0) | loc_is_h23, use_8bb=True, base_w=w_hfixed)
    print(f"\nDone diag_32 in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
