#!/usr/bin/env python3
"""
Parallel 4-Mode Exact-I / Free-al / Relaxed-m9 Joint EP Generator for Track 3 Endgame.
Modes:
  - A_pil22_d0       : Unbiased P_I(L=22) Lagrangian pricing on D0 (499-shell dual support) with widened tau/bf/be bounds -> r25_raw.npz
  - B_freeal_d0      : Full FREE-al longest-cycle cutting-plane pricing on D0 dual gradient -> tpl_free23.npz + r26_raw.npz
  - C_freeal_d2      : Full FREE-al longest-cycle cutting-plane pricing on D2 (no m9_caps) dual gradient -> tpl_free24.npz + r27_raw.npz
  - D_joint_rel_m9   : Direct P_I(L=22) joint (H U B) + I LP (4,500 shells, relaxed m9_caps, CAP_5G=0.59995, widened tau/bf/be, c[z]=1000) -> r28_raw.npz
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import sys
import time
import warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack as sp_vstack

warnings.filterwarnings("ignore", category=RuntimeWarning)
warnings.filterwarnings("ignore", message=".*Unrecognized options.*")

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import step2u_clean_hb0_sparse_close as s2u
from run_oneshot_on_step2u import OneshotPricer, snap_psi_envelope
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell
from solve_I_free_al_cycle_cuts import build_all_3879_lifted_dags, exact_max_cycle_with_path

SCALE_FIN = 720_720
CAP_5G_BASE = 0.59992
CAP_5G_REL = 0.59995
CERT_D10_14 = -0.050


def compute_dual_gradient(rm9: bool):
    gfp = s2u.gfp; lp = s2u.lp; br = s2u.br; ev = s2u.ev
    ref_npz, eks, fks, ep_all = s2u.load_tightened_eps()
    edge5_id = {k: i for i, k in enumerate(eks)}
    face12_id = {k: i for i, k in enumerate(fks)}
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    ep_data = [ep for ep in ep_all if (ep["name"] in base_keep or "fullbf" in ep["name"] or "oneshot_r" in ep["name"])]
    M = len(ep_data)
    hb_basis, hb_w0, _, _ = s2u.build_airtight_hb_basis_bb_hat567()
    K = len(hb_basis)
    unit_rules = lp.expand_basis_unit_rules(hb_basis)
    unit_by_nu_tgt = defaultdict(list)
    for k_idx, rls in enumerate(unit_rules):
        nu = rls[0][0]
        for td in range(max(5, min(rl[2][2][0][0] for rl in rls)), min(9, max(rl[2][2][0][1] for rl in rls)) + 1):
            unit_by_nu_tgt[(nu, td)].append((k_idx, rls))
    rsst8_plain = defaultdict(list)
    for rl in ev.expand_signed_schemas(br.build_phi_rsst8_schemas()):
        rsst8_plain[rl[0]].append(rl)

    is_nu8 = np.array([hb_basis[k][1] == 8 for k in range(K)], dtype=bool)
    hits_8 = np.zeros(K, dtype=bool); hits_9 = np.zeros(K, dtype=bool)
    has_sp3 = np.zeros(K, dtype=bool); has_hatfan = np.zeros(K, dtype=bool)
    for k in range(K):
        for ck, v in hb_basis[k][3]:
            if ck == ".sp" and v[0] == 2:
                if v[1] <= 8 <= v[2]: hits_8[k] = True
                if v[2] >= 9: hits_9[k] = True
            if ck == ".sp" and v[0] == 3: has_sp3[k] = True
            if ck in (".hat", ".fan"): has_hatfan[k] = True
    broad_hat8 = hits_8 & has_hatfan & (~has_sp3)
    broad_hat9 = hits_9 & has_hatfan & (~has_sp3)

    CAP = CAP_5G_BASE
    envs = {td: s2u.build_cell_coupled_3g_envelope(td, hb_basis, unit_rules, rsst8_plain) for td in (8, 9)}
    M0 = {}
    for td in (8, 9):
        ek_t, tg_t, _, rows_t = envs[td]
        m0 = np.full(len(tg_t), -1e9)
        for tid, r8_c, rd in rows_t:
            v = r8_c
            for (kind, iv), val in rd.items():
                wv = float(hb_w0[iv if kind == "w" else ek_t[iv]])
                v += val * (max(0.0, wv) if kind == "u" else wv)
            if v > m0[tid]: m0[tid] = v
        M0[td] = np.minimum(m0, CAP if td == 9 else 10.0)
    tg8 = envs[8][1]; tg9 = envs[9][1]
    _m9_t = {
        (7, 5, 7): CAP, (7, 6, 7): 0.450, (6, 5, 7): CAP, (7, 7, 7): 0.450,
        (5, 5, 7): CAP, (6, 7, 7): 0.580, (7, 5, 9): 0.500, (5, 5, 9): CAP,
        (7, 6, 9): 0.350, (6, 6, 7): 0.560, (5, 5, 6): CAP, (7, 6, 8): 0.350,
        (6, 5, 6): CAP, (5, 6, 7): CAP, (5, 7, 7): CAP, (6, 7, 6): CAP,
        (6, 5, 9): 0.500, (7, 5, 8): 0.500, (6, 5, 8): 0.500, (5, 5, 8): CAP,
    }
    m9_caps = np.array([
        min(0.560 if sum(x >= 8 for x in (a, b, c)) >= 2 else CAP, max(float(M0[9][i]), _m9_t.get((a, b, c), float(M0[9][i]) + 0.12)))
        for i, (a, b, c) in enumerate(tg9)
    ])
    m8_caps = np.array([float(M0[8][i]) + (0.35 if max(a, c) >= 8 else 0.08) for i, (a, b, c) in enumerate(tg8)])

    raw_sh = json.loads((EXP / "step2u_laser_shells.json").read_text())
    supp_idx = [int(i) for i in np.load(EXP / "step2u_dual_support.npz")["supp_idx"].tolist()]

    ep_c = [{} for _ in range(M)]
    ri, cj, vl, rb = [], [], [], []
    off_al = K; off_z = K + M
    off_u8 = off_z + 1; off_m8 = off_u8 + len(envs[8][0])
    off_u9 = off_m8 + len(envs[8][1]); off_m9 = off_u9 + len(envs[9][0])
    nvars = off_m9 + len(envs[9][1])

    grads = []
    for r, idx in enumerate(supp_idx):
        w = raw_sh[idx]; d = int(w["d"]); lk = [int(x) for x in w["link"]]
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        grads.append(exact_seam_gradient_for_shell(d, lk, sh_i, edge5_id, face12_id))
        fit = gfp._make_sym_fitter(d, lk)
        b0 = float(6 - d)
        if d <= 7:
            for i in range(d):
                for rl in rsst8_plain.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]): b0 -= f[0] / 10.0
        for i in range(d):
            if lk[i] <= 7:
                for rl in rsst8_plain.get(lk[i], ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]): b0 += f[0] / 10.0
        rd = {}
        if d <= 8:
            for i in range(d):
                for col, rls in unit_by_nu_tgt.get((d, min(9, lk[i])), ()):
                    for rl in rls:
                        rs_ = fit(True, i, rl)
                        if rs_ is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in rs_[1]): rd[col] = rd.get(col, 0.0) - 1.0
        for i in range(d):
            if lk[i] <= 8:
                for col, rls in unit_by_nu_tgt.get((lk[i], min(9, d)), ()):
                    for rl in rls:
                        rs_ = fit(False, i, rl)
                        if rs_ is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in rs_[1]): rd[col] = rd.get(col, 0.0) + 1.0
        for col, val in rd.items():
            if val != 0.0: ri.append(r); cj.append(col); vl.append(val)
        if d <= 7 and max(lk) >= 8:
            for m in range(M):
                key = (d, tuple(lk))
                if key not in ep_c[m]:
                    ep_c[m][key] = s2u.exact_seam_terms_for_word(d, lk, ep_data[m]["be_lp"], ep_data[m]["bf_lp"], ep_data[m]["tau_lp"])
                sm = sum(ws for ws, cs in ep_c[m][key] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
                if sm != 0.0: ri.append(r); cj.append(off_al + m); vl.append(sm)
        ri.append(r); cj.append(off_z); vl.append(-1.0)
        rb.append((CERT_D10_14 if d >= 10 else 0.0) - b0)

    rs = len(supp_idx)
    for td, ou, om in ((8, off_u8, off_m8), (9, off_u9, off_m9)):
        ek_t, _, _, rows_t = envs[td]
        for i, k in enumerate(ek_t):
            ri.extend([rs, rs]); cj.extend([k, ou + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid, r8_c, rd in rows_t:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append(iv if kind == "w" else (ou + iv)); vl.append(val)
            ri.extend([rs, rs]); cj.extend([om + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1

    A_ub = csc_matrix((vl, (ri, cj)), shape=(rs, nvars))
    b_ub = np.array(rb, dtype=np.float64)
    A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
    b_eq = np.array([1.0])
    c = np.zeros(nvars); c[off_z] = 1.0
    bnds = []
    for k in range(K):
        w0 = float(hb_w0[k])
        if is_nu8[k] and not hits_9[k]: bnds.append((w0, w0))
        elif is_nu8[k] and hits_9[k]: bnds.append((-0.35, max(0.0, w0)))
        elif broad_hat8[k] or broad_hat9[k]: bnds.append((w0 - 3.0, w0))
        else: bnds.append((w0 - 3.0, w0 + 3.0))
    bnds += [(0.0, 1.0)] * M + [(0.0, None)]
    bnds += [(0.0, None)] * len(envs[8][0]) + [(0.0, float(m8_caps[i])) for i in range(len(tg8))]
    bnds += [(0.0, None)] * len(envs[9][0]) + [(0.0, CAP if rm9 else float(m9_caps[i])) for i in range(len(tg9))]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ds")
    assert res.success
    y_sh = -res.ineqlin.marginals[:len(supp_idx)]
    g_be = np.zeros(len(eks)); g_bf = np.zeros(len(fks)); g_tau = np.zeros(3)
    for r, (ge, gf, gt) in enumerate(grads):
        yr = float(y_sh[r])
        if yr <= 0: continue
        for k, v in ge.items(): g_be[k] += yr * v
        for k, v in gf.items(): g_bf[k] += yr * v
        for j in range(3): g_tau[j] += yr * gt[j]
    ep_vals = [float(g_be @ ep["be"] + g_bf @ ep["bf"] + g_tau @ ep["tau"]) for ep in ep_data]
    gamma_ep = min(ep_vals)
    return ref_npz, eks, edge5_id, fks, face12_id, float(res.fun), gamma_ep, g_be, g_bf, g_tau


def run_A_pil22_d0(out_name: str):
    t0 = time.time()
    ref_npz, eks, _, fks, _, z_m30, gamma_ep, g_be, g_bf, g_tau = compute_dual_gradient(rm9=False)
    pr = OneshotPricer()
    n_I = pr.L + len(pr.free_cols_I)
    old2new = {int(col): pr.L + i for i, col in enumerate(pr.free_cols_I)}
    c_tau = old2new[pr.off_tau]; c_be = old2new[pr.off_be]; c_bf = old2new[pr.off_bf]
    c_p = old2new[pr.off_p]; c_s = old2new[pr.off_s]; c_bc = old2new[pr.off_bc]
    A_I_base = hstack([pr.A_I_lam_mat, pr.A_I_free_block], format="csc")
    ri_d, cj_d, vl_d, rb_d = [], [], [], []
    for r_d, (d_g, _ak, _adj, s_ids, bc_t, _mid) in enumerate(pr.dags_3879):
        for m_i in range(pr.L):
            ri_d.append(r_d); cj_d.append(m_i); vl_d.append(float(pr.TPL_um[r_d, m_i]))
        acc = {}
        for si in s_ids: acc[c_s + si] = acc.get(c_s + si, 0.0) + 1.0
        for bci, mult in bc_t: acc[c_bc + bci] = acc.get(c_bc + bci, 0.0) + mult
        for col_i, val in acc.items(): ri_d.append(r_d); cj_d.append(col_i); vl_d.append(val)
        rb_d.append(-0.000015 - (6.0 - d_g))
    A_I_ub = sp_vstack([A_I_base, coo_matrix((vl_d, (ri_d, cj_d)), shape=(len(pr.dags_3879), n_I)).tocsc()], format="csc")
    b_I_ub = np.concatenate([pr.b_I_base, np.array(rb_d, dtype=np.float64)])
    A_I_eq = csc_matrix((np.ones(pr.L), (np.zeros(pr.L, dtype=np.int32), np.arange(pr.L, dtype=np.int32))), shape=(1, n_I))

    bnds_I = [(0.0, 1.0)] * pr.L
    for col in pr.free_cols_I:
        lo, hi = pr.bnds_I_full[int(col)]
        if pr.off_be <= int(col) < pr.off_bf: bnds_I.append((-0.80, 0.50))
        elif pr.off_bf <= int(col) < pr.base_nvars_I: bnds_I.append((0.0, 0.35))
        elif pr.off_tau <= int(col) < pr.off_be: bnds_I.append((0.0, 0.25))
        elif pr.off_p <= int(col) < pr.off_s: bnds_I.append((-0.60, 0.60) if (lo is not None and lo < -0.01) else (0.0, 0.60))
        else: bnds_I.append((-3.5 if lo is None else lo, 3.5 if hi is None else hi))

    c_I = np.zeros(n_I)
    c_I[c_be:c_be + len(eks)] = 1000.0 * g_be
    c_I[c_bf:c_bf + len(fks)] = 1000.0 * g_bf + 1e-5
    c_I[c_tau:c_tau + 3] = 1000.0 * g_tau + 1e-5
    res = linprog(c_I, A_ub=A_I_ub, b_ub=b_I_ub, A_eq=A_I_eq, b_eq=np.array([1.0]), bounds=bnds_I, method="highs-ipm",
                  options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
    assert res.x is not None, f"Mode A failed: {res.message}"
    x = res.x
    lam_j = np.maximum(0.0, x[:pr.L]); lam_j /= lam_j.sum()
    be_j = x[c_be:c_be + len(eks)]; bf_j = x[c_bf:c_bf + len(fks)]; tau_j = x[c_tau:c_tau + 3]
    rc = float(g_be @ be_j + g_bf @ bf_j + g_tau @ tau_j) - gamma_ep
    al_full = (pr.TPL_al @ lam_j).copy() + 2e-7
    al5_j = al_full[:pr.na5]; al6_j = al_full[pr.na5:pr.na5 + pr.na6]; al7_j = al_full[pr.na5 + pr.na6:]
    psi_j = snap_psi_envelope(al5_j, al6_j, al7_j, x[c_p:c_p + pr.npsi] + 2e-7, pr.meta_I["a5_keys"], pr.meta_I["a6_keys"], pr.meta_I["a7_keys"], pr.meta_I["p_keys"])
    phi_j = x[c_s:c_s + pr.ns_I].copy() + 5e-7
    bc_j = x[c_bc:c_bc + 4].copy() + 5e-8
    np.savez_compressed(
        EXP / out_name,
        share_56=np.array(0.5), w_hb=np.zeros(pr.K, dtype=np.float64),
        beta_E=be_j.astype(np.float64), beta_F=bf_j.astype(np.float64), tau=tau_j.astype(np.float64), tau_55q8=tau_j.astype(np.float64),
        edge5_keys=ref_npz["edge5_keys"], face12_keys=ref_npz["face12_keys"],
        al5=al5_j, al6=al6_j, al7=al7_j, psi=psi_j, phi=phi_j, bc=bc_j,
        a5_keys=pr.meta_I["a5_keys"], a6_keys=pr.meta_I["a6_keys"], a7_keys=pr.meta_I["a7_keys"],
        p_keys=pr.meta_I["p_keys"], s_keys=pr.meta_I["s_keys"], S6_mids=pr.meta_I["S6_mids"], S7_mids=pr.meta_I["S7_mids"],
    )
    print(f"[A DONE {time.time()-t0:.1f}s] {out_name}: z_M30={z_m30:+.6f} RC={rc:+.6f} z_LB={z_m30+rc:+.6f} tau={[round(float(v),4) for v in tau_j]} max_bf={bf_j.max():.4f} max_be={be_j.max():+.4f}", flush=True)


def run_freeal(rm9: bool, tpl_name: str, ep_name: str):
    t0 = time.time()
    ref_npz, eks, edge5_id, fks, face12_id, z_m30, gamma_ep, g_E, g_F, g_tau = compute_dual_gradient(rm9=rm9)
    n_be, n_bf = len(eks), len(fks)
    T_TARGET = -0.000018
    A_I, b_I, bnds_I, meta = build_I_only_lp(eks, edge5_id, fks, face12_id, t0, t_target=T_TARGET)
    off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
    off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
    off_u5, off_tau, off_be, off_bf = meta["off_u5"], meta["off_tau"], meta["off_be"], meta["off_bf"]
    base_nvars = off_bf + n_bf
    na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
    npsi, ns = len(meta["p_keys"]), len(meta["s_keys"])

    bf_csr = A_I[:, base_nvars:].tocsr()
    u_any_csr = A_I[:, off_u5:off_tau].tocsr()
    keep_rows = np.flatnonzero((np.diff(bf_csr.indptr) == 0) & (np.diff(u_any_csr.indptr) == 0))
    keep_cols = np.concatenate([np.arange(0, off_u5, dtype=np.int32), np.arange(off_tau, base_nvars, dtype=np.int32)])
    A_base = A_I[keep_rows][:, keep_cols].tocsc()
    b_base = b_I[keep_rows].copy()
    del A_I, b_I, bf_csr, u_any_csr

    old_to_new = {int(c): i for i, c in enumerate(keep_cols)}
    n_kept = len(keep_cols)
    off_bpos = n_kept
    nvars = n_kept + n_be
    new_a5, new_a6, new_a7 = old_to_new[off_a5], old_to_new[off_a6], old_to_new[off_a7]
    new_p, new_s, new_bc = old_to_new[off_p], old_to_new[off_s], old_to_new[off_bc]
    new_tau, new_be, new_bf = old_to_new[off_tau], old_to_new[off_be], old_to_new[off_bf]

    A_base_ext = hstack([A_base, csc_matrix((A_base.shape[0], n_be))], format="csc")
    ri = np.repeat(np.arange(n_be, dtype=np.int32), 2)
    cj = np.empty(2 * n_be, dtype=np.int32)
    cj[0::2] = np.arange(new_be, new_be + n_be, dtype=np.int32)
    cj[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
    vl = np.tile(np.array([1.0, -1.0]), n_be)
    A_static = sp_vstack([A_base_ext, coo_matrix((vl, (ri, cj)), shape=(n_be, nvars)).tocsc()], format="csc")
    b_static = np.concatenate([b_base, np.zeros(n_be, dtype=np.float64)])

    bnds = [bnds_I[int(c)] for c in keep_cols] + [(0.0, 0.50)] * n_be
    for k in range(n_be): bnds[new_be + k] = (-0.80, 0.50)
    for k in range(n_bf): bnds[new_bf + k] = (0.0, 0.35)
    for j in range(3): bnds[new_tau + j] = (0.0, 0.25)

    # Wide upper bound from ALL 22 templates + 0.12 so free-al has maximum freedom without drifting!
    tpl_seed_paths = [
        EXP / "joint_HBI_minimax_seam.npz",
        EXP / "joint_HBI_5926_coupled.npz",
        EXP / "joint_HBI_4557_7k_active.npz",
        EXP / "dw_extreme_points/ep_01.npz",
        EXP / "clamped_I_147k_BF7_0_BO_100.npz",
        *sorted(EXP.glob("joint_HBI_tpl_*.npz")),
    ]
    al_ub_by_d = {5: np.full(na5, -1e9), 6: np.full(na6, -1e9), 7: np.full(na7, -1e9)}
    for tp in tpl_seed_paths:
        zt = np.load(tp)
        St = float(zt["scale"]) if "scale" in zt and float(zt["scale"]) > 10.0 else 1.0
        for d_k, ak_name in ((5, "al5"), (6, "al6"), (7, "al7")):
            al_ub_by_d[d_k] = np.maximum(al_ub_by_d[d_k], zt[ak_name].astype(np.float64) / St)
    for off_d, d_k, nd in ((new_a5, 5, na5), (new_a6, 6, na6), (new_a7, 7, na7)):
        for i in range(nd):
            lo, hi = bnds[off_d + i]
            nhi = float(al_ub_by_d[d_k][i]) + 0.12
            bnds[off_d + i] = (lo, nhi if hi is None else min(hi, nhi))

    c = np.zeros(nvars, dtype=np.float64)
    c[new_a5:new_a5 + na5] = 1e-6
    c[new_a6:new_a6 + na6] = 1e-6
    c[new_a7:new_a7 + na7] = 1e-6
    c[new_be:new_be + n_be] = 1000.0 * g_E
    c[new_bf:new_bf + n_bf] = 1000.0 * g_F + 1e-5
    c[new_tau:new_tau + 3] = 1000.0 * g_tau + 1e-5
    c[off_bpos:off_bpos + n_be] = 1e-5

    dags = build_all_3879_lifted_dags(meta, t0)
    cut_rows = []; seen_cuts = set()
    def add_cut(di, d, pth, s_ids, bc_t):
        key = (di, pth)
        if key in seen_cuts: return False
        seen_cuts.add(key)
        a_off = new_a5 if d == 5 else (new_a6 if d == 6 else new_a7)
        acc = {}
        for ak in pth: acc[a_off + ak] = acc.get(a_off + ak, 0.0) + 1.0
        for si in s_ids: acc[new_s + si] = acc.get(new_s + si, 0.0) + 1.0
        for bci, mult in bc_t: acc[new_bc + bci] = acc.get(new_bc + bci, 0.0) + mult
        cut_rows.append((acc, T_TARGET - (6.0 - d)))
        return True

    for tp in [
        EXP / "joint_HBI_minimax_seam.npz",
        EXP / "joint_HBI_tpl_free_57k_box55.npz",
        EXP / "joint_HBI_tpl_free_757tau2_box55.npz",
        EXP / "dw_extreme_points/ep_01.npz",
    ]:
        zt = np.load(tp)
        St = float(zt["scale"]) if "scale" in zt and float(zt["scale"]) > 10.0 else 1.0
        als = {5: zt["al5"].astype(np.float64) / St, 6: zt["al6"].astype(np.float64) / St, 7: zt["al7"].astype(np.float64) / St}
        for di, (d, ak_l, adj, s_ids, bc_t, _mid) in enumerate(dags):
            _, pth = exact_max_cycle_with_path(d, ak_l, adj, als[d])
            add_cut(di, d, pth, s_ids, bc_t)
    print(f"[FREE-al rm9={rm9}] Seeded {len(cut_rows):,} cuts [{time.time()-t0:.1f}s]", flush=True)

    x = None; max_q = 1.0
    for rnd in range(1, 20):
        ri_c, cj_c, vl_c, rb_c = [], [], [], []
        for r_i, (acc, rhs) in enumerate(cut_rows):
            for col, val in acc.items(): ri_c.append(r_i); cj_c.append(col); vl_c.append(val)
            rb_c.append(rhs)
        A_tot = sp_vstack([A_static, coo_matrix((vl_c, (ri_c, cj_c)), shape=(len(cut_rows), nvars)).tocsc()], format="csc")
        b_tot = np.concatenate([b_static, np.array(rb_c, dtype=np.float64)])
        ts = time.time()
        res = linprog(c, A_ub=A_tot, b_ub=b_tot, bounds=bnds, method="highs-ipm", options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6})
        assert res.x is not None, f"FREE-al R{rnd} failed: {res.message}"
        x = res.x
        als = {5: x[new_a5:new_a5 + na5], 6: x[new_a6:new_a6 + na6], 7: x[new_a7:new_a7 + na7]}
        phi_c = x[new_s:new_s + ns]; bc_c = x[new_bc:new_bc + 4]
        tau_c = x[new_tau:new_tau + 3]; be_c = x[new_be:new_be + n_be]; bf_c = x[new_bf:new_bf + n_bf]
        n_viol = 0; max_q = -1e9; added = 0
        for di, (d, ak_l, adj, s_ids, bc_t, _mid) in enumerate(dags):
            mc, pth = exact_max_cycle_with_path(d, ak_l, adj, als[d])
            qv = (6.0 - d) + mc + sum(float(phi_c[si]) for si in s_ids) + sum(mult * float(bc_c[bci]) for bci, mult in bc_t)
            if qv > max_q: max_q = qv
            if qv > T_TARGET + 1e-5:
                n_viol += 1
                if add_cut(di, d, pth, s_ids, bc_t): added += 1
        rc = float(g_E @ be_c + g_F @ bf_c + g_tau @ tau_c) - gamma_ep
        print(f"  [FREE-al rm9={rm9} R{rnd:2d}] cuts={len(cut_rows):5d} ({time.time()-ts:5.1f}s) RC={rc:+.6f} z_LB={z_m30+rc:+.6f} tau={[round(float(v),4) for v in tau_c]} bf_max={bf_c.max():.4f} max_q={max_q:+.6f} viol={n_viol} (+{added})", flush=True)
        if n_viol == 0 or max_q <= -0.000012 or added == 0:
            break

    assert x is not None and max_q < -0.000009
    al5_o = x[new_a5:new_a5 + na5] + 2e-7; al6_o = x[new_a6:new_a6 + na6] + 2e-7; al7_o = x[new_a7:new_a7 + na7] + 2e-7
    psi_o = snap_psi_envelope(al5_o, al6_o, al7_o, x[new_p:new_p + npsi] + 2e-7, meta["a5_keys"], meta["a6_keys"], meta["a7_keys"], meta["p_keys"])
    phi_o = x[new_s:new_s + ns] + 5e-7; bc_o = x[new_bc:new_bc + 4] + 5e-8
    tau_o = x[new_tau:new_tau + 3]; be_o = x[new_be:new_be + n_be]; bf_o = x[new_bf:new_bf + n_bf]
    payload = dict(
        share_56=np.array(0.5), w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=be_o.astype(np.float64), beta_F=bf_o.astype(np.float64), tau=tau_o.astype(np.float64), tau_55q8=tau_o.astype(np.float64),
        edge5_keys=ref_npz["edge5_keys"], face12_keys=ref_npz["face12_keys"],
        al5=al5_o.astype(np.float64), al6=al6_o.astype(np.float64), al7=al7_o.astype(np.float64),
        psi=psi_o.astype(np.float64), phi=phi_o.astype(np.float64), bc=bc_o.astype(np.float64),
        a5_keys=meta["a5_keys"], a6_keys=meta["a6_keys"], a7_keys=meta["a7_keys"],
        p_keys=meta["p_keys"], s_keys=meta["s_keys"], S6_mids=meta["S6_mids"], S7_mids=meta["S7_mids"],
    )
    np.savez_compressed(EXP / tpl_name, **payload)
    np.savez_compressed(EXP / ep_name, **payload)
    rc = float(g_E @ be_o + g_F @ bf_o + g_tau @ tau_o) - gamma_ep
    print(f"[FREE-al DONE {time.time()-t0:.1f}s] Saved {tpl_name} & {ep_name}: RC={rc:+.6f} z_LB={z_m30+rc:+.6f}!", flush=True)


def run_D_joint_relaxed_m9(out_name: str):
    t0 = time.time()
    pr = OneshotPricer()
    raw_sh = json.loads((EXP / "step2u_laser_shells.json").read_text())
    w_anc = np.load(EXP / "step2u_laser_w_ckpt.npy") if (EXP / "step2u_laser_w_ckpt.npy").exists() else pr.hb_w0.copy()
    supp_idx = [int(i) for i in np.load(EXP / "step2u_dual_support.npz")["supp_idx"].tolist()]

    _, _, _, ep_all = s2u.load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    ep_u = [ep for ep in ep_all if (ep["name"] in base_keep or "fullbf" in ep["name"] or "oneshot_r" in ep["name"])]
    be_l = np.array([ep_u[-1]["be_lp"][ek] / SCALE_FIN for ek in pr.eks])
    bf_l = np.array([ep_u[-1]["bf_lp"][fk] / SCALE_FIN for fk in pr.fks])
    tau_l = np.array([v / SCALE_FIN for v in ep_u[-1]["tau_lp"]])

    by_w = defaultdict(list)
    for idx, w in enumerate(raw_sh):
        by_w[(int(w["d"]), tuple(int(x) for x in w["link"]))].append(idx)
    vec_rd = [None] * len(raw_sh); b0_all = np.zeros(len(raw_sh)); q_est = np.zeros(len(raw_sh))
    for (d, lk_t), idxs in by_w.items():
        r8_all, b_all = pr.get_word_matches(d, lk_t)
        base_d = float(6 - d); rhs_d = CERT_D10_14 if d >= 10 else 0.0
        for idx in idxs:
            sh_i = {int(k): int(v) for k, v in raw_sh[idx]["witness_shell"].items()}
            tot = base_d + sum(val for val, cnds in r8_all if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds))
            rd = {}
            for col, sgn, cnds in b_all:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cnds): rd[col] = rd.get(col, 0.0) + sgn
            rd = {c_: v_ for c_, v_ in rd.items() if v_ != 0.0}
            vec_rd[idx] = rd; b0_all[idx] = tot
            ge, gf, gt = exact_seam_gradient_for_shell(d, list(lk_t), sh_i, pr.edge5_id, pr.face12_id)
            sm = sum(v * be_l[k] for k, v in ge.items()) + sum(v * bf_l[k] for k, v in gf.items()) + sum(gt[j] * tau_l[j] for j in range(3))
            q_est[idx] = tot + sum(v_ * float(w_anc[col]) for col, v_ in rd.items()) + sm - rhs_d

    sel = set(supp_idx)
    h_added = 0
    for idx in np.argsort(-q_est).tolist():
        if len(sel) >= 4500: break
        if int(raw_sh[idx]["d"]) >= 8:
            if h_added < 900: sel.add(int(idx)); h_added += 1
        else:
            sel.add(int(idx))
    sel_idx = sorted(sel); ns_sh = len(sel_idx)
    print(f"[D_joint_rel_m9] Selected {ns_sh:,} shells ({len(supp_idx)} dual-support) [{time.time()-t0:.1f}s]", flush=True)

    K = pr.K
    off_z = K; cur = K + 1
    off_u, off_m = {}, {}
    for td in (8, 9):
        off_u[td] = cur; cur += len(pr.envs[td][0])
        off_m[td] = cur; cur += len(pr.envs[td][1])
    off_I_lam = cur; off_I_free = off_I_lam + pr.L
    old_to_new_I = {int(col): off_I_free + i for i, col in enumerate(pr.free_cols_I)}
    col_tau = old_to_new_I[pr.off_tau]; col_be = old_to_new_I[pr.off_be]; col_bf = old_to_new_I[pr.off_bf]
    col_p = old_to_new_I[pr.off_p]; col_s = old_to_new_I[pr.off_s]; col_bc = old_to_new_I[pr.off_bc]
    nvars = off_I_free + len(pr.free_cols_I)

    c = np.zeros(nvars, dtype=np.float64)
    c[off_z] = 1000.0
    c[col_be:col_be + pr.n_be] = 1e-4
    c[col_bf:col_bf + pr.n_bf] = 5e-4
    c[col_tau:col_tau + 3] = 5e-4

    bnds = []
    for k in range(K):
        w0 = float(pr.hb_w0[k])
        if pr.is_nu8[k] and not pr.hits_9[k]: bnds.append((w0, w0))
        elif pr.is_nu8[k] and pr.hits_9[k]: bnds.append((-0.35, max(0.0, w0)))
        elif pr.broad_hat8[k] or pr.broad_hat9[k]: bnds.append((w0 - 3.0, w0))
        else: bnds.append((w0 - 3.0, w0 + 3.0))
    bnds += [(0.0, 5.0)]
    tg9 = pr.envs[9][1]
    for td in (8, 9):
        bnds += [(0.0, 20.0)] * len(pr.envs[td][0])
        if td == 9:
            # Relaxed m9_caps: CAP_5G_REL=0.59995 on <=1 hub flanks, 0.575 on >=2 hub flanks!
            bnds += [(0.0, 0.575 if sum(x >= 8 for x in tg9[i]) >= 2 else CAP_5G_REL) for i in range(len(tg9))]
        else:
            bnds += [(0.0, float(pr.m8_caps[i])) for i in range(len(pr.envs[8][1]))]
    bnds += [(0.0, 1.0)] * pr.L
    for col in pr.free_cols_I:
        lo, hi = pr.bnds_I_full[int(col)]
        if pr.off_be <= int(col) < pr.off_bf: bnds.append((-0.80, 0.50))
        elif pr.off_bf <= int(col) < pr.base_nvars_I: bnds.append((0.0, 0.35))
        elif pr.off_tau <= int(col) < pr.off_be: bnds.append((0.0, 0.25))
        elif pr.off_p <= int(col) < pr.off_s: bnds.append((-0.60, 0.60) if (lo is not None and lo < -0.01) else (0.0, 0.60))
        else: bnds.append((-3.5 if lo is None else lo, 3.5 if hi is None else hi))

    ri, cj, vl, rb = [], [], [], []
    rs = 0
    for td in (8, 9):
        ek_t, _, _, rows_t = pr.envs[td]
        for i, k in enumerate(ek_t):
            ri.extend([rs, rs]); cj.extend([k, off_u[td] + i]); vl.extend([1.0, -1.0]); rb.append(0.0); rs += 1
        for tid, r8_c, rd in rows_t:
            for (kind, iv), val in rd.items():
                ri.append(rs); cj.append(iv if kind == "w" else (off_u[td] + iv)); vl.append(val)
            ri.extend([rs, rs]); cj.extend([off_m[td] + tid, off_z]); vl.extend([-1.0, -1.0]); rb.append(-r8_c); rs += 1
    A_hb_st = csc_matrix((vl, (ri, cj)), shape=(rs, nvars))
    b_hb_st = np.array(rb, dtype=np.float64)

    s_ri, s_cj, s_vl, s_rb = [], [], [], []
    for r_i, idx in enumerate(sel_idx):
        w = raw_sh[idx]; d = int(w["d"]); lk = [int(x) for x in w["link"]]
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        for col, val in vec_rd[idx].items(): s_ri.append(r_i); s_cj.append(col); s_vl.append(val)
        ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, pr.edge5_id, pr.face12_id)
        for k, v in ge.items(): s_ri.append(r_i); s_cj.append(col_be + k); s_vl.append(v)
        for k, v in gf.items(): s_ri.append(r_i); s_cj.append(col_bf + k); s_vl.append(v)
        for j in range(3):
            if gt[j]: s_ri.append(r_i); s_cj.append(col_tau + j); s_vl.append(gt[j])
        s_ri.append(r_i); s_cj.append(off_z); s_vl.append(-1.0)
        pad = (2.0 * sum(ge.values()) + 4.0 * sum(gf.values()) + 2.0 * sum(gt)) / SCALE_FIN
        s_rb.append((CERT_D10_14 if d >= 10 else 0.0) - float(b0_all[idx]) - pad)
    A_sh = coo_matrix((s_vl, (s_ri, s_cj)), shape=(ns_sh, nvars)).tocsc()
    b_sh = np.array(s_rb, dtype=np.float64)

    A_I_comb = hstack([csc_matrix((pr.A_I_free_block.shape[0], off_I_lam)), pr.A_I_lam_mat, pr.A_I_free_block], format="csc")
    ri_d, cj_d, vl_d, rb_d = [], [], [], []
    for r_d, (d_g, _ak, _adj, s_ids, bc_t, _mid) in enumerate(pr.dags_3879):
        for m_i in range(pr.L): ri_d.append(r_d); cj_d.append(off_I_lam + m_i); vl_d.append(float(pr.TPL_um[r_d, m_i]))
        acc = {}
        for si in s_ids: acc[col_s + si] = acc.get(col_s + si, 0.0) + 1.0
        for bci, mult in bc_t: acc[col_bc + bci] = acc.get(col_bc + bci, 0.0) + mult
        for col_i, val in acc.items(): ri_d.append(r_d); cj_d.append(col_i); vl_d.append(val)
        rb_d.append(-0.000015 - (6.0 - d_g))
    A_dags = coo_matrix((vl_d, (ri_d, cj_d)), shape=(len(pr.dags_3879), nvars)).tocsc()
    b_dags = np.array(rb_d, dtype=np.float64)

    A_ub = sp_vstack([A_sh, A_hb_st, A_I_comb, A_dags], format="csc")
    b_ub = np.concatenate([b_sh, b_hb_st, pr.b_I_base, b_dags])
    A_eq = csc_matrix((np.ones(pr.L), (np.zeros(pr.L, dtype=np.int32), np.arange(off_I_lam, off_I_lam + pr.L, dtype=np.int32))), shape=(1, nvars))
    print(f"[D_joint_rel_m9] Solving HiGHS IPM: shape={A_ub.shape}, nnz={A_ub.nnz:,}...", flush=True)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm",
                  options={"run_crossover": False, "ipm_optimality_tolerance": 2e-4, "dual_feasibility_tolerance": 2e-4, "primal_feasibility_tolerance": 1e-6})
    assert res.x is not None, f"Mode D failed: {res.message}"
    x = res.x
    z_j = float(x[off_z])
    lam_j = np.maximum(0.0, x[off_I_lam:off_I_lam + pr.L]); lam_j /= lam_j.sum()
    be_j = x[col_be:col_be + pr.n_be]; bf_j = x[col_bf:col_bf + pr.n_bf]; tau_j = x[col_tau:col_tau + 3]
    al_full = (pr.TPL_al @ lam_j).copy() + 2e-7
    al5_j = al_full[:pr.na5]; al6_j = al_full[pr.na5:pr.na5 + pr.na6]; al7_j = al_full[pr.na5 + pr.na6:]
    psi_j = snap_psi_envelope(al5_j, al6_j, al7_j, x[col_p:col_p + pr.npsi] + 2e-7, pr.meta_I["a5_keys"], pr.meta_I["a6_keys"], pr.meta_I["a7_keys"], pr.meta_I["p_keys"])
    phi_j = x[col_s:col_s + pr.ns_I].copy() + 5e-7; bc_j = x[col_bc:col_bc + 4].copy() + 5e-8
    np.savez_compressed(
        EXP / out_name,
        share_56=np.array(0.5), w_hb=x[:K].astype(np.float64),
        beta_E=be_j.astype(np.float64), beta_F=bf_j.astype(np.float64), tau=tau_j.astype(np.float64), tau_55q8=tau_j.astype(np.float64),
        edge5_keys=pr.ref_npz["edge5_keys"], face12_keys=pr.ref_npz["face12_keys"],
        al5=al5_j, al6=al6_j, al7=al7_j, psi=psi_j, phi=phi_j, bc=bc_j,
        a5_keys=pr.meta_I["a5_keys"], a6_keys=pr.meta_I["a6_keys"], a7_keys=pr.meta_I["a7_keys"],
        p_keys=pr.meta_I["p_keys"], s_keys=pr.meta_I["s_keys"], S6_mids=pr.meta_I["S6_mids"], S7_mids=pr.meta_I["S7_mids"],
    )
    print(f"[D DONE {time.time()-t0:.1f}s] {out_name}: z_joint={z_j:+.6f} tau={[round(float(v),4) for v in tau_j]} max_bf={bf_j.max():.4f} max_be={be_j.max():+.4f}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True, choices=["A_pil22_d0", "B_freeal_d0", "C_freeal_d2", "D_joint_rel_m9"])
    args = ap.parse_args()
    if args.mode == "A_pil22_d0":
        run_A_pil22_d0("joint_HBI_oneshot_r25_dw.npz")
    elif args.mode == "B_freeal_d0":
        run_freeal(False, "joint_HBI_tpl_free23.npz", "joint_HBI_oneshot_r26_dw.npz")
    elif args.mode == "C_freeal_d2":
        run_freeal(True, "joint_HBI_tpl_free24.npz", "joint_HBI_oneshot_r27_dw.npz")
    elif args.mode == "D_joint_rel_m9":
        run_D_joint_relaxed_m9("joint_HBI_oneshot_r28_dw.npz")


if __name__ == "__main__":
    main()
