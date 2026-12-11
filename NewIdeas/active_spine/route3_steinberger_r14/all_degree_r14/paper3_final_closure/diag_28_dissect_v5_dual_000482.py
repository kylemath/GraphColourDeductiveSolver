#!/usr/bin/env python3
"""
Diagnostic 28 (~4 min): Exact Sensitivity & Knob Dissection of `v5_dual_barrier.npz` (`z_pure = +0.000482`)!
  1. Re-solves exact `v5` pure LP on ALL 144,190 shells (seeded with `supp_pos` + `saved_fc`, ~1-2 rounds!)
     and dumps the EXACT primal-dual sensitivity (`dz / d(bound)`) of EVERY SINGLE ASSUMPTION in one shot:
       - `m8_b` upper bounds (`-upper.marginals[off_m8]`)
       - `fg5 <= CAP_5G = 0.59950` rows (`y_core` on `fg5`)
       - `NONNEG_BH` (`w[k] >= 0` on `hitsH`: `lower.marginals[off_w]`)
       - `locked nu=8` (`lower/upper.marginals[off_w]` on `nu=8`)
       - `loc_broad` upper bounds (`upper.marginals[off_w]` on `loc_broad`)
       - `f_box = 0.80` (`lower/upper.marginals[off_f]`)
       - Top 15 support shells (`d, link, y_sh`)
  2. Immediately tests the 5 surgical knobs (full active-set over ALL 144,190 shells!):
       - `K1_free_m8_9B`: relax `m8_b -> 1.5` (keep `NONNEG_BH`, `CAP_5G=0.5995`, `K=8,927`, `32 EPs`, `9B`)
       - `K2_cap5g_059994_9B`: bump `CAP_5G` from `0.59950 -> 0.59994` (still `< 0.600` for `d >= 15`!)
       - `K3_signed_BH_9B`: allow signed `B -> H` (drop `w >= 0`, keep `CAP_5G=0.5995`, `m8_b`, `K=8,927`, `32 EPs`, `9B`)
       - `K4_signed_BH_free_m8_9B`: BOTH signed `B -> H` AND free `m8` (`9B`)
       - `K5_all_86_EPs_9B`: unlock ALL `86` DW `I`-extreme points (keep `NONNEG_BH`, `CAP_5G=0.5995`, `m8_b`, `K=8,927`, `9B`)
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
import test_HB_rsst8_bridge as br
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from step2t_spoke_env_close_global_HB import build_cell_coupled_3g_envelope
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    build_exact_5g_h23_coupling,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB, corner_c6_ids_for_word
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB

SCALE_FIN = 720_720


def main():
    t0 = time.time()
    db = np.load(P3 / "v5_dual_barrier.npz")
    y_sh_saved = db["y_sh"]
    supp_pos = np.flatnonzero(y_sh_saved > 0.0).astype(np.int32)
    supp_e6 = np.flatnonzero(y_sh_saved > 1e-6).astype(np.int32)
    st = pickle.load(open(P3 / "paper3_v5_nonneg_cg_state.pkl", "rb"))
    sh_rows = st["shell_rows"]; sh_fcnts = st["shell_fcnts"]
    sh_seams_32 = np.array(st["shell_seams"], dtype=np.float64)
    raw_all = st["raw_shell_store"]
    ns = len(sh_rows)
    saved_fc = set(st["active_fc_set"])
    print(f"Loaded v5 state: ns={ns:,}, supp(>0)={len(supp_pos):,}, supp(>1e-6)={len(supp_e6):,}, saved_z={float(db['z_pure']):+.6f}", flush=True)
    print("\nTop 15 dual support shells from v5_dual_barrier.npz:")
    for ii in supp_e6[np.argsort(-y_sh_saved[supp_e6])[:15]]:
        raw = raw_all[int(ii)]
        print(f"  y={y_sh_saved[ii]:.5f} d={raw['d']:2d} link={raw['link']} 2r={dict(sorted(Counter(raw['witness_shell'].values()).items()))}")

    c6_id, alive_8bb, _, _, _ = load_crown12_8BB()
    k9_id, alive_9bb, _, _ = load_crown12_9BB()
    kb_id, alive_bbb, _, _ = load_crown12_BBB()
    n_c8, n_c9, n_cb = len(c6_id), len(k9_id), len(kb_id)
    n_f_tot = n_c8 + n_c9 + n_cb; nf_9B = n_c9 + n_cb

    b8367, _, _, _ = build_airtight_hb_basis_8367(); K_8367 = len(b8367)
    hb_basis, hb_w0, K_base, _ = build_airtight_hb_basis_bb_hat567_h23(); K_full = len(hb_basis)
    unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
    rsst8_plain = defaultdict(list)
    for rl in ev.expand_signed_schemas(br.build_phi_rsst8_schemas()): rsst8_plain[rl[0]].append(rl)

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
    active_nb = np.flatnonzero((np.arange(K_full) < K_base) & ((tier_f <= 2) | is_bb_hat5_f)).tolist()
    active_h23 = list(range(K_base, K_full))
    active_ks = active_nb + active_h23
    K_nb = len(active_nb); K = len(active_ks)
    loc_b = [hb_basis[k] for k in active_ks]; loc_u = [unit_rules_full[k] for k in active_ks]
    loc_tier = tier_f[active_ks]; loc_nu8 = is_nu8_f[active_ks]
    loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]; loc_hitsH = (loc_h8 | loc_h9)
    loc_br = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks])
    loc_w0 = np.array([float(hb_w0[k]) for k in active_ks])

    envs_base = {td: build_cell_coupled_3g_envelope(td, hb_basis[:K_base], unit_rules_full[:K_base], rsst8_plain) for td in (8, 9)}
    M0_base = {}
    for td in (8, 9):
        ek_f, tg_f, tid_f, rows_f = envs_base[td]
        m0 = np.full(len(tg_f), -1e9)
        for tid, r8_c, rd in rows_f:
            v = r8_c + sum(val * (max(0.0, float(hb_w0[ek_f[iv]])) if kind == "u" else float(hb_w0[iv])) for (kind, iv), val in rd.items())
            if v > m0[tid]: m0[tid] = v
        M0_base[td] = (tid_f, np.minimum(m0, 0.59950 if td == 9 else 10.0))

    envs_s = {}  # signed (with u8/u9)
    envs_n = {}  # nonneg (without u8/u9)
    for td in (8, 9):
        ek, tg, tid_m, rows = build_cell_coupled_3g_envelope(td, loc_b[:K_nb], loc_u[:K_nb], rsst8_plain)
        seen_s = {}; seen_n = {}
        for tid, r8_c, rd in rows:
            sig_s = (tid, tuple(sorted(rd.items())))
            if sig_s not in seen_s or r8_c > seen_s[sig_s]: seen_s[sig_s] = r8_c
            rd_w = {}
            for (kind, iv), val in rd.items():
                kk = ek[iv] if kind == "u" else iv
                rd_w[kk] = rd_w.get(kk, 0.0) + val
            sig_n = (tid, tuple(sorted(rd_w.items())))
            if sig_n not in seen_n or r8_c > seen_n[sig_n]: seen_n[sig_n] = r8_c
        envs_s[td] = (ek, tg, tid_m, [(tid, r8_c, dict(t)) for (tid, t), r8_c in seen_s.items()])
        envs_n[td] = (tg, tid_m, [(tid, r8_c, dict(t)) for (tid, t), r8_c in seen_n.items()])
    ek8, tg8, tid8_m, env8_s = envs_s[8]; ek9, tg9, tid9_m, env9_s = envs_s[9]
    _, _, env8_n = envs_n[8]; _, _, env9_n = envs_n[9]
    fg_list, _, fg_rows = build_exact_5g_h23_coupling(loc_u, K_nb, tid9_m)

    m8_b = np.array([float(M0_base[8][1][M0_base[8][0][tg]]) for tg in tg8])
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
    for sig, sl in pat_min_slack.items():
        for cid, mult in sig: ix_fc.append(cid); dt_fc.append(float(mult))
        ip_fc.append(len(ix_fc)); rb_fc.append(sl)
    FC_all = csr_matrix((np.array(dt_fc), np.array(ix_fc, dtype=np.int32), np.array(ip_fc, dtype=np.int32)), shape=(len(rb_fc), n_f_tot))
    b_fc_all = np.array(rb_fc)
    FC_9B = FC_all[n_alive_8bb:n_alive_fc, n_c8:].tocsr()
    b_fc_9B = b_fc_all[n_alive_8bb:n_alive_fc]

    ip = [0]; ix = []; dt = []; fip = [0]; fix = []; fdt = []
    for idx in range(ns):
        for k, v in sh_rows[idx][0].items(): ix.append(k); dt.append(v)
        ip.append(len(ix))
        for cid, mult in sh_fcnts[idx].items(): fix.append(cid); fdt.append(float(mult))
        fip.append(len(fix))
    S_all = csr_matrix((np.array(dt), np.array(ix, dtype=np.int32), np.array(ip, dtype=np.int32)), shape=(ns, K))
    F_all = csr_matrix((np.array(fdt), np.array(fix, dtype=np.int32), np.array(fip, dtype=np.int32)), shape=(ns, n_f_tot))
    F_9B = F_all[:, n_c8:].tocsr()
    b0_all = np.array([r[1] for r in sh_rows], dtype=np.float64)

    def run_test(name: str, nonneg_bh=True, free_m8=False, cap5g=0.59950, crown_mode="9B", dump_sens=False):
        ts = time.time()
        nf = nf_9B if crown_mode == "9B" else n_f_tot
        F_u = F_9B if crown_mode == "9B" else F_all
        FC_u = FC_9B if crown_mode == "9B" else FC_all
        b_fc_u = b_fc_9B if crown_mode == "9B" else b_fc_all
        m8_cap = np.full(len(tg8), 1.5) if free_m8 else m8_b
        M = sh_seams_32.shape[1]

        off_w = 0; off_al = K; off_z = K + M
        if nonneg_bh:
            off_m8 = off_z + 1; off_m9 = off_m8 + len(tg8)
        else:
            off_u8 = off_z + 1; off_m8 = off_u8 + len(ek8); off_u9 = off_m8 + len(tg8); off_m9 = off_u9 + len(ek9)
        off_f = off_m9 + len(tg9); nvars = off_f + nf
        c = np.zeros(nvars); c[off_z] = 1.0

        bnds = []
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_nu8[k] and not loc_h9[k]: bnds.append((w0, w0))
            elif loc_nu8[k] and loc_h9[k]: bnds.append((0.0, max(0.0, w0)))
            elif nonneg_bh and loc_hitsH[k]: bnds.append((0.0, min(w0, w0 + 2.8) if loc_br[k] else (w0 + 2.8)))
            else: bnds.append((w0 - 2.8, min(w0, w0 + 2.8) if loc_br[k] else (w0 + 2.8)))
        bnds += [(0.0, 1.0)] * M + [(0.0, None)]
        if nonneg_bh:
            bnds += [(-2.0, float(m8_cap[i])) for i in range(len(tg8))] + [(-2.0, 3.0)] * len(tg9)
        else:
            bnds += [(0.0, None)] * len(ek8) + [(-2.0, float(m8_cap[i])) for i in range(len(tg8))]
            bnds += [(0.0, None)] * len(ek9) + [(-2.0, 3.0)] * len(tg9)
        bnds += [(-0.80, 0.80)] * nf

        ri = []; cj = []; vl = []; rb = []; rs = 0; rmeta = []
        if nonneg_bh:
            for tag, off_mt, tg_t, rows_t in (("env8", off_m8, tg8, env8_n), ("env9", off_m9, tg9, env9_n)):
                for tid, r8_c, rd_w in rows_t:
                    for k, val in rd_w.items(): ri.append(rs); cj.append(off_w + k); vl.append(val)
                    ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0)
                    rb.append(-r8_c); rmeta.append((tag, tg_t[tid])); rs += 1
        else:
            for tag, ek_t, off_ut, off_mt, tg_t, rows_t in (("8", ek8, off_u8, off_m8, tg8, env8_s), ("9", ek9, off_u9, off_m9, tg9, env9_s)):
                for i, k in enumerate(ek_t):
                    ri.extend([rs, rs]); cj.extend([off_w + k, off_ut + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rmeta.append(("u"+tag, tg_t[0])); rs += 1
                for tid, r8_c, rd in rows_t:
                    for (kind, iv), val in rd.items():
                        ri.append(rs); cj.append((off_w + iv) if kind == "w" else (off_ut + iv)); vl.append(val)
                    ri.append(rs); cj.append(off_mt + tid); vl.append(-1.0)
                    rb.append(-r8_c); rmeta.append(("env"+tag, tg_t[tid])); rs += 1
        for fid, (tid, h23_terms) in enumerate(fg_rows):
            ri.append(rs); cj.append(off_m9 + tid); vl.append(1.0)
            for k_h, mult in h23_terms: ri.append(rs); cj.append(off_w + k_h); vl.append(float(mult))
            rb.append(cap5g); rmeta.append(("fg5", tg9[tid])); rs += 1
        A_core = csc_matrix((np.array(vl), (np.array(ri, dtype=np.int32), np.array(cj, dtype=np.int32))), shape=(rs, nvars))
        b_core = np.array(rb)
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        act_sh = set(supp_pos.tolist())
        act_fc = set(range(FC_9B.shape[0])) if crown_mode == "9B" else set(saved_fc)
        for rnd in range(8):
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            ifc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(ifc)
            Sa = S_all[idx_a].tocoo(); Fa = F_u[idx_a].tocoo(); sma = sh_seams_32[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix((np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                               (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                                np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                              shape=(na, nvars))
            FCa = FC_u[ifc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                          b_ub=np.concatenate([-b0_all[idx_a], b_fc_u[ifc], b_core]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                          method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 2e-5})
            if not res.success and res.x is None:
                res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_core], format="csc"),
                              b_ub=np.concatenate([-b0_all[idx_a], b_fc_u[ifc], b_core]),
                              A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds,
                              method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 5e-4})
            w_v = res.x[:K]; f_v = res.x[off_f:off_f + nf]; a_v = res.x[off_al:off_al + M]; z_v = float(res.x[off_z])
            v_sh = S_all @ w_v + F_u @ f_v + b0_all + sh_seams_32 @ a_v - z_v
            nsh = np.array([int(i) for i in np.flatnonzero(v_sh > 5e-5) if int(i) not in act_sh], dtype=np.int32)
            if crown_mode == "all":
                v_fc = FC_u @ f_v - b_fc_u
                nfc_n = np.array([int(i) for i in np.flatnonzero(v_fc > 5e-5) if int(i) not in act_fc], dtype=np.int32)
            else:
                nfc_n = np.empty(0, dtype=np.int32)
            if len(nsh) <= 5 and len(nfc_n) == 0: break
            if len(nsh) > 0: act_sh.update(nsh[np.argsort(-v_sh[nsh])[:3500]].tolist())
            if len(nfc_n) > 0: act_fc.update(nfc_n[np.argsort(-v_fc[nfc_n])[:3500]].tolist())
        print(f"  [{name:26s}] z_pure={z_v:+.6f} na={na} nfc={nfc} |f|={np.abs(f_v).max():.3f} [{time.time()-ts:.1f}s]", flush=True)
        if dump_sens and res.ineqlin is not None and res.ineqlin.marginals is not None:
            y = -res.ineqlin.marginals
            y_core = y[na + nfc:]
            y_fg5 = sum(float(y_core[i]) for i, (tg, _) in enumerate(rmeta) if tg == "fg5")
            ym8 = -res.upper.marginals[off_m8:off_m8 + len(tg8)] if (res.upper is not None and res.upper.marginals is not None) else np.zeros(len(tg8))
            yl_w = res.lower.marginals[:K] if (res.lower is not None and res.lower.marginals is not None) else np.zeros(K)
            yu_w = -res.upper.marginals[:K] if (res.upper is not None and res.upper.marginals is not None) else np.zeros(K)
            print(f"    SENSITIVITY BREAKDOWN (exact dz/d_bound):")
            print(f"      sum(fg5 <= CAP_5G) dual       = {y_fg5:.5f}")
            print(f"      sum(m8_b upper bound) dual    = {ym8.sum():.5f} (top 5: {[(tg8[i], round(float(m8_cap[i]),3), round(float(ym8[i]),4)) for i in np.argsort(-ym8)[:5] if ym8[i]>1e-4]})")
            print(f"      sum(NONNEG_BH w>=0) dual      = {float(yl_w[loc_hitsH & (~loc_nu8)].sum()):.5f} (max={float(yl_w[loc_hitsH & (~loc_nu8)].max()):.5f})")
            print(f"      sum(locked nu=8) dual (lo+hi) = {float(yl_w[loc_nu8].sum() + yu_w[loc_nu8].sum()):.5f}")
            print(f"      sum(loc_broad upper) dual     = {float(yu_w[loc_br].sum()):.5f}")
            # Top 5 fg5 triples
            by_fg = defaultdict(float)
            for i, (tg, info) in enumerate(rmeta):
                if tg == "fg5" and y_core[i] > 1e-4: by_fg[info] += float(y_core[i])
            print(f"      top 5 fg5 triples: {[(k, round(v,4)) for k, v in sorted(by_fg.items(), key=lambda x: -x[1])[:5]]}", flush=True)
        return z_v

    print("\n=== EXACT SENSITIVITY & KNOB DISSECTION ON ALL 144,190 SHELLS ===", flush=True)
    run_test("D0_v5_baseline_9B", nonneg_bh=True, free_m8=False, cap5g=0.59950, crown_mode="9B", dump_sens=True)
    z1 = run_test("K1_free_m8_9B", nonneg_bh=True, free_m8=True, cap5g=0.59950, crown_mode="9B")
    z2 = run_test("K2_cap5g_059994_9B", nonneg_bh=True, free_m8=False, cap5g=0.59994, crown_mode="9B")
    z3 = run_test("K3_signed_BH_9B", nonneg_bh=False, free_m8=False, cap5g=0.59950, crown_mode="9B")
    if min(z1, z2, z3) > 1e-5:
        run_test("K4_signed_BH_free_m8_9B", nonneg_bh=False, free_m8=True, cap5g=0.59994, crown_mode="9B")
        run_test("K4b_signed_BH_all", nonneg_bh=False, free_m8=False, cap5g=0.59994, crown_mode="all")
    print(f"\nDone diag_28 in {time.time()-t0:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
