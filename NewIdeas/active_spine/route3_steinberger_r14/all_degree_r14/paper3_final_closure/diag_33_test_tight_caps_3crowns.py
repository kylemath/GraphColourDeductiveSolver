#!/usr/bin/env python3
"""
Fast 60-second diagnostic on `paper3_v7_state.pkl` (137k+ shells, read-only):
Tests whether `step2u`'s HARD `m8_caps` (+0.03/+0.18) + HARD `fg_caps` (`_tight9`) +
exact 1,062-var `u8/u9` (no sign-lock restriction!) + ALL 3 CROWNS (`8BB+9BB+BBB`) +
`M=39` exact-Z DW EPs + `step2u`-balanced regularization achieves `z = 0.000000`
and how many `d = 5..14` words remain open in exact C++ B&B!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import math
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

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2k_fast_exist_to89_3g as s2k
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
    cpp_cp5,
    cpp_eval_words_per_shift,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import (
    load_crown12_9BB, load_crown12_BBB,
    corner_9bb_ids_for_word, corner_bbb_ids_for_word,
)
from solve_paper3_v7_staticH_prox_dw import VETTED_TPL_NAMES, load_ep_from_npz

SCALE_FIN = 720_720
CAP_5G = 0.59850
BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"


def main() -> None:
    t0 = time.time()
    _, eks, fks, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    ep_data = []; seen = set()
    for ep in ep_data_all:
        if ep["name"] in base_keep or ("fullbf" in ep["name"]) or ("oneshot_r" in ep["name"]):
            ep_data.append(ep); seen.add(ep["name"])
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in seen:
            ep_data.append(load_ep_from_npz(p, eks, fks)); seen.add(name)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen:
            ep_data.append(load_ep_from_npz(p, eks, fks)); seen.add(p.name)
    M = len(ep_data)

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    hb_w0_arr = np.array([float(x) for x in hb_w0], dtype=np.float64)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_sc = br.build_phi_rsst8_schemas()
    rsst8_rls_10 = ev.expand_signed_schemas(rsst8_sc)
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
            is_b = all((v[1], v[2]) in ((5, 7), (8, 9)) if ck == ".hat" else (v[2], v[3]) in ((5, 7), (8, 9)) for ck, v in sc[3] if ck in (".hat", ".fan"))
            tier_f[k] = 2 if is_b else 3
            if tier_f[k] == 3:
                is_hat5_only_f[k] = all(((v[1], v[2]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9))) if ck == ".hat" else ((v[2], v[3]) in ((5, 5), (5, 7), (6, 7), (6, 9), (8, 9))) for ck, v in sc[3] if ck in (".hat", ".fan"))
        elif any(ck == ".sp" and v[0] not in (1, 2, 3) for ck, v in sc[3]): tier_f[k] = 1

    is_bb_hat5_f = (np.arange(K_full) >= K_8367) & (np.arange(K_full) < K_base) & (tier_f == 3) & is_hat5_only_f
    is_hbw0_nz_f = (np.arange(K_full) < K_base) & (np.abs(hb_w0_arr) > 1e-9)
    active_nb = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f | is_hbw0_nz_f)).tolist()
    active_ks = active_nb + list(range(K_base, K_full))
    K_nb = len(active_nb); K = len(active_ks)

    loc_basis = [hb_basis[k] for k in active_ks]
    loc_units = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]
    loc_is_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_is_h23 = np.arange(K) >= K_nb
    loc_w0 = hb_w0_arr[active_ks].copy()
    loc_broad = (loc_h8 | loc_h9) & has_hf_f[active_ks] & (~has_sp3_f[active_ks])

    # Exact envelopes WITH u8 (751) and u9 (311) — NO sign-locking needed!
    envs = {td: build_cell_coupled_3g_envelope(td, loc_basis[:K_nb], loc_units[:K_nb], rsst8_plain) for td in (8, 9)}
    ek8, tg8, tid8_m, rows8 = envs[8]
    ek9, tg9, tid9_m, rows9 = envs[9]
    n_u8, n_m8 = len(ek8), len(tg8)
    n_u9, n_m9 = len(ek9), len(tg9)
    fg_list, fg_id, fg_rows = build_exact_5g_h23_coupling(loc_units, K_nb, tid9_m)
    n_fg = len(fg_rows)

    M0 = {}
    for td in (8, 9):
        ek_t, tg_t, _, rows_t = envs[td]
        m0 = np.full(len(tg_t), -1e9)
        for tid, r8_c, rd in rows_t:
            v = r8_c + sum(val * (max(0.0, float(loc_w0[ek_t[iv]])) if kind == "u" else float(loc_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0[td] = np.minimum(m0, CAP_5G if td == 9 else 10.0)

    _tight9 = {
        (7, 5, 7): CAP_5G, (7, 6, 7): 0.320, (6, 5, 7): CAP_5G, (7, 7, 7): 0.320,
        (5, 5, 7): CAP_5G, (6, 7, 7): 0.450, (7, 5, 9): 0.350,  (5, 5, 9): 0.550,
        (7, 6, 9): 0.160,  (6, 6, 7): 0.420, (5, 5, 6): CAP_5G, (7, 6, 8): 0.140,
        (6, 5, 6): 0.520,  (5, 6, 7): CAP_5G, (5, 7, 7): CAP_5G, (6, 7, 6): 0.540,
        (6, 5, 9): 0.350,  (7, 5, 8): 0.350, (6, 5, 8): 0.350,  (5, 5, 8): 0.550,
    }
    m8_caps = np.array([float(M0[8][i]) + (0.18 if max(a, c) >= 8 else 0.03) for i, (a, b, c) in enumerate(tg8)])
    fg_caps = np.array([
        min(CAP_5G, max(float(M0[9][tid9_m[(min(b1, b3), b2, max(b1, b3))]]),
                        _tight9.get((min(b1, b3), b2, max(b1, b3)), float(M0[9][tid9_m[(min(b1, b3), b2, max(b1, b3))]]) + 0.02)))
        for b0, b1, b2, b3, b4 in fg_list
    ])

    st = pickle.load(open(P3 / "paper3_v7_state.pkl", "rb"))
    shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]; shell_seams = st["shell_seams"]
    ns = len(shell_rows)
    print(f"Loaded {ns:,} shells from paper3_v7_state.pkl [{time.time()-t0:.1f}s]", flush=True)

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

    # FC_all: 8BB + 9BB + BBB + d8 pat_min_slack under m8_caps!
    w8_all = [list(w) for w in gfp.gen_expected_words(8)]
    pat_min_slack = {}
    for lk in w8_all:
        inc = sum(float(m8_caps[tid8_m[(min(lk[(i-1)%8],lk[(i+1)%8]), lk[i], max(lk[(i-1)%8],lk[(i+1)%8]))]]) for i in range(8) if lk[i] <= 8)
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
    for kb, kc in alive_9bb:
        for cid, mult in Counter((kb, kc)).items(): ix_fc.append(n_c8 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for tup in alive_bbb:
        for cid, mult in Counter(tup).items(): ix_fc.append(n_c8 + n_c9 + cid); dt_fc.append(-float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(0.0)
    for sig, sl in sorted(pat_min_slack.items()):
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(float(sl))
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc, dtype=np.float64)

    # Box bounds WITH NO SIGN-LOCKING on B->H (full [-2.6, +2.6] around loc_w0 except nu=8 & broad_hat!)
    w_lo = np.empty(K); w_hi = np.empty(K)
    for k in range(K):
        w0 = float(loc_w0[k])
        if loc_is_nu8[k] and not loc_is_h23[k]:
            if loc_h9[k]: w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
            else: w_lo[k] = w0; w_hi[k] = w0
        else:
            w_lo[k] = w0 - 2.60
            w_hi[k] = min(w0, w0 + 2.60) if loc_broad[k] else (w0 + 2.60)
    free_ks = np.flatnonzero(w_hi > w_lo + 1e-12).astype(np.int32)
    Kf = len(free_ks); k2f = np.full(K, -1, dtype=np.int32); k2f[free_ks] = np.arange(Kf, dtype=np.int32)

    # Variables: wp[Kf], wm[Kf], fp[n_f_tot], fm[n_f_tot], al[M], z[1], u8[n_u8], m8[n_m8], u9[n_u9], m9[n_m9], fg[n_fg], dm8[n_m8], dm9[n_fg]
    off_wp = 0; off_wm = Kf; off_fp = 2 * Kf; off_fm = 2 * Kf + n_f_tot; off_al = 2 * Kf + 2 * n_f_tot; off_z = off_al + M
    off_u8 = off_z + 1; off_m8 = off_u8 + n_u8; off_u9 = off_m8 + n_m8; off_m9 = off_u9 + n_u9; off_fg = off_m9 + n_m9
    off_dm8 = off_fg + n_fg; off_dm9 = off_dm8 + n_m8; nvars = off_dm9 + n_fg

    # step2u-style sparse L1 objective directly around loc_w0!
    tier_m = np.array([1.0, 2.0, 8.0, 20.0])[loc_tier].astype(np.float64)
    for k in range(K):
        if loc_is_h23[k]: tier_m[k] = 1.5
        elif loc_h8[k] or loc_h9[k]: tier_m[k] *= 1.5
    c = np.zeros(nvars)
    c[off_z] = 250000.0
    c[off_wp:off_wp + Kf] = 0.005 * tier_m[free_ks]
    c[off_wm:off_wm + Kf] = 0.005 * tier_m[free_ks]
    c[off_fp:off_fp + n_c8] = 0.0008; c[off_fm:off_fm + n_c8] = 0.0008
    c[off_fp + n_c8:off_fp + n_f_tot] = 0.00003; c[off_fm + n_c8:off_fm + n_f_tot] = 0.00003
    c[off_dm8:off_dm8 + n_m8] = 0.08
    c[off_dm9:off_dm9 + n_fg] = 0.004

    bnds = (
        [(0.0, float(w_hi[k] - loc_w0[k])) for k in free_ks]
        + [(0.0, float(loc_w0[k] - w_lo[k])) for k in free_ks]
        + [(0.0, 0.75)] * (2 * n_f_tot)
        + [(0.0, 1.0)] * M + [(0.0, None)]
        + [(0.0, None)] * n_u8 + [(-2.0, float(m8_caps[i])) for i in range(n_m8)]
        + [(0.0, None)] * n_u9 + [(-2.0, 2.5)] * n_m9
        + [(-2.0, float(fg_caps[i])) for i in range(n_fg)]
        + [(0.0, None)] * (n_m8 + n_fg)
    )

    ri = []; cj = []; vl = []; rb = []; rs = 0
    for off_ut, off_mt, ek_t, rows_t in ((off_u8, off_m8, ek8, rows8), (off_u9, off_m9, ek9, rows9)):
        for i, k in enumerate(ek_t):
            fk = int(k2f[k])
            if fk >= 0: ri.extend([rs, rs]); cj.extend([off_wp + fk, off_wm + fk]); vl.extend([1.0, -1.0])
            ri.append(rs); cj.append(off_ut + i); vl.append(-1.0); rb.append(-float(loc_w0[k])); rs += 1
        for tid, r8_c, rd in rows_t:
            cst = r8_c
            for (kind, iv), val in rd.items():
                if kind == "w":
                    cst += val * float(loc_w0[iv])
                    fk = int(k2f[iv])
                    if fk >= 0: ri.extend([rs, rs]); cj.extend([off_wp + fk, off_wm + fk]); vl.extend([val, -val])
                else:
                    ri.append(rs); cj.append(off_ut + iv); vl.append(val)
            ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0); rb.append(-cst); rs += 1
    for fid, (tid, h23_terms) in enumerate(fg_rows):
        cst = 0.0
        ri.extend([rs, rs]); cj.extend([off_m9 + tid, off_fg + fid]); vl.extend([1.0, -1.0])
        for k_h, mult in h23_terms:
            cst += float(mult) * float(loc_w0[k_h])
            fk = int(k2f[k_h])
            if fk >= 0: ri.extend([rs, rs]); cj.extend([off_wp + fk, off_wm + fk]); vl.extend([float(mult), -float(mult)])
        rb.append(-cst); rs += 1
    for i in range(n_m8):
        ri.extend([rs, rs]); cj.extend([off_m8 + i, off_dm8 + i]); vl.extend([1.0, -1.0]); rb.append(float(M0[8][i])); rs += 1
    for fid, (tid, _) in enumerate(fg_rows):
        ri.extend([rs, rs]); cj.extend([off_fg + fid, off_dm9 + fid]); vl.extend([1.0, -1.0]); rb.append(float(M0[9][tid])); rs += 1

    A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
    b_core = np.array(rb, dtype=np.float64)
    A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
    b_eq = np.array([1.0])
    print(f"Built compact A_core with u8/u9 + HARD step2u m8_caps & fg_caps: {rs} rows, {nvars} vars [{time.time()-t0:.1f}s]", flush=True)

    S_free = S_all[:, free_ks].tocsr()
    b_sh_all = -0.0003 - b0_all - (S_all @ loc_w0)
    idx_init = [i for i, e in enumerate(ep_data) if e["name"] == "p3_dw_ep_01.npz"][0]
    a0 = np.zeros(M); a0[idx_init] = 1.0
    v0 = (S_all @ loc_w0) + b0_all + (sm_all @ a0)
    act_sh = set(np.argsort(-v0)[:18000].tolist())
    act_fc = set(range(len(alive_8bb), len(alive_8bb) + len(alive_9bb) + len(alive_bbb))) | set(range(0, FC_all.shape[0], 3))

    for rnd in range(10):
        ts = time.time()
        idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
        idx_fc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(idx_fc)
        Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_all[idx_a]; sr, sc = np.nonzero(sma)
        A_sh = csc_matrix(
            (np.concatenate([Sa.data, -Sa.data, Fa.data, -Fa.data, sma[sr, sc], np.full(na, -1.0)]),
             (np.concatenate([Sa.row, Sa.row, Fa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
              np.concatenate([off_wp + Sa.col, off_wm + Sa.col, off_fp + Fa.col, off_fm + Fa.col,
                              (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
            shape=(na, nvars),
        )
        FCa = FC_all[idx_fc].tocoo()
        A_fc = csc_matrix(
            (np.concatenate([FCa.data, -FCa.data]), (np.concatenate([FCa.row, FCa.row]), np.concatenate([off_fp + FCa.col, off_fm + FCa.col]))),
            shape=(nfc, nvars),
        )
        res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"), b_ub=np.concatenate([b_sh_all[idx_a], b_fc_all[idx_fc], b_core]),
                      A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm",
                      options={"threads": 6, "run_crossover": False, "ipm_optimality_tolerance": 2e-5})
        assert res.x is not None, res.message
        x = res.x
        w_out = loc_w0.copy(); w_out[free_ks] += (x[off_wp:off_wp + Kf] - x[off_wm:off_wm + Kf])
        f_out = x[off_fp:off_fp + n_f_tot] - x[off_fm:off_fm + n_f_tot]
        a_out = np.maximum(0.0, x[off_al:off_al + M]); a_out /= a_out.sum()
        z_out = float(x[off_z])
        v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_all @ a_out) + 0.0003 - z_out
        v_fc = (FC_all @ f_out) - b_fc_all
        ns_add = [int(i) for i in np.flatnonzero(v_sh > 2e-4) if int(i) not in act_sh]
        nf_add = [int(i) for i in np.flatnonzero(v_fc > 2e-4) if int(i) not in act_fc]
        ns_add.sort(key=lambda i: -v_sh[i]); nf_add.sort(key=lambda i: -v_fc[i])
        print(f"  [diag33.{rnd}] na={na:5d} nfc={nfc:5d} z={z_out:+.6f} ||dw||_1={np.abs(w_out-loc_w0).sum():.1f} "
              f"+({len(ns_add[:6500])},{len(nf_add[:4500])}) mv=({v_sh.max():.4f},{v_fc.max():.4f}) [{time.time()-ts:.1f}s]", flush=True)
        if not ns_add and not nf_add: break
        act_sh.update(ns_add[:6500]); act_fc.update(nf_add[:4500])

    # Run full C++ evaluation across ALL d=5..14!!
    f8 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_out[:n_c8].tolist()]
    min8 = min(f8[ka] + f8[kb] + f8[kc] for ka, kb, kc in alive_8bb)
    if min8 < 0: f8 = [x + ((-min8 + 2) // 3) for x in f8]
    f9 = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_out[n_c8:n_c8 + n_c9].tolist()]
    min9 = min(f9[kb] + f9[kc] for kb, kc in alive_9bb)
    if min9 < 0: f9 = [x + ((-min9 + 1) // 2) for x in f9]
    fb = [int(math.ceil((float(v) + 1e-6) * SCALE_FIN)) for v in f_out[n_c8 + n_c9:].tolist()]
    minb = min(sum(fb[c] for c in tup) for tup in alive_bbb)
    if minb < 0: fb = [x + (-minb) for x in fb]
    f_all_i = f8 + f9 + fb

    be = sum(float(a_out[m]) * ep_data[m]["be"] for m in range(M))
    bf = sum(float(a_out[m]) * ep_data[m]["bf"] for m in range(M))
    tau = sum(float(a_out[m]) * ep_data[m]["tau"] for m in range(M))
    seam_theta = (
        {eks[i]: int(math.ceil(float(be[i]) * SCALE_FIN)) + 1 for i in range(len(eks))},
        {fks[i]: max(0, 2 * (int(math.ceil(float(bf[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))},
        [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau.tolist()],
    )
    _, adj_rls = lp.build_int_rules_from_weights(loc_basis, list(w_out), SCALE_FIN)
    comb_rls = rsst8_rls_S + adj_rls
    cp5_c, m5g_c = cpp_cp5(comb_rls, SCALE_FIN)
    print(f"\nExact C++ cp5: raw max_5g = {m5g_c}/{SCALE_FIN} = {m5g_c/SCALE_FIN:.6f} (d>=15 ub = {(6-15)+15*m5g_c/SCALE_FIN:+.5f})", flush=True)
    words_hi = s2k.gen_words_from_cp5_shifted(cp5_c, m5g_c, SCALE_FIN, {8: 0, 9: 0, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0})
    print("words_hi candidate counts:", {d: len(words_hi[d]) for d in range(8, 15)}, flush=True)

    def comb_cnt(d, lk):
        out = {}
        if d <= 8:
            for c_, m_ in corner_c6_ids_for_word(d, lk, c6_id).items(): out[c_] = out.get(c_, 0) + m_
        if d <= 7:
            for c_, m_ in corner_9bb_ids_for_word(d, lk, k9_id).items(): out[n_c8 + c_] = out.get(n_c8 + c_, 0) + m_
            for c_, m_ in corner_bbb_ids_for_word(d, lk, kb_id).items(): out[n_c8 + n_c9 + c_] = out.get(n_c8 + n_c9 + c_, 0) + m_
        return sum(m_ * f_all_i[c_] for c_, m_ in out.items())

    for lbl, ws in [
        ("d5", [(5, list(w), comb_cnt(5, list(w))) for w in gfp.gen_expected_words(5) if max(w) >= 8]),
        ("d6", [(6, list(w), comb_cnt(6, list(w))) for w in gfp.gen_expected_words(6) if max(w) >= 8]),
        ("d7", [(7, list(w), comb_cnt(7, list(w))) for w in gfp.gen_expected_words(7) if max(w) >= 8]),
        ("d8_ALL", [(8, list(w), comb_cnt(8, list(w))) for w in w8_all]),
        ("d9", [(9, list(w), 0) for w in words_hi[9]]),
        ("d10..14", [(dh, list(w), 0) for dh in range(10, 15) for w in words_hi[dh]]),
    ]:
        op, _ = cpp_eval_words_per_shift(BANK_TXT, comb_rls, SCALE_FIN, ws, n_threads=10, max_wits=1, seam_theta=seam_theta)
        nw = len({(w["d"], tuple(w["link"])) for w in op})
        mq = max((w["witness_q_with_seam"] / SCALE_FIN for w in op), default=0.0)
        print(f"  {lbl:8s}: open_w = {nw:4d}/{len(ws):5d} (max_q={mq:+.4f})", flush=True)


if __name__ == "__main__":
    main()
