#!/usr/bin/env python3
"""
Fast diagnostic on `paper3_v8_state.pkl` (154k+ shells):
  1. Computes exact `z_pure` at `M = 39` with NO `m8_caps` lock on `8BB` crowns (only `alive_8bb`, `alive_9bb`, `alive_bbb`
     conservation + exact zero-gap `Fg9 <= CAP_5G = 0.5995`, NO `d_step` trust-region clipping!).
  2. If `z_pure > 2e-5`, saves `v8_dual_barrier.npz`, prints `by_d` dual support & checks `z_pure(X0_ZERO_SEAM)`!
"""
from __future__ import annotations

from collections import Counter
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

import solve_signed_b2_r14_lp as lp
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import build_airtight_hb_basis_8367, build_airtight_hb_basis_bb_hat567_h23
from test_crown12_8BB_on_T3 import load_crown12_8BB
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB
from solve_paper3_v8_zero_gap_5g_dw import VETTED_TPL_NAMES, load_ep_from_npz, FG_CACHE_PKL, STATE_PKL

CAP_5G = 0.59950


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
    loc_is_nu8 = is_nu8_f[active_ks]; loc_h8 = hits_8_f[active_ks]; loc_h9 = hits_9_f[active_ks]
    loc_is_h23 = np.arange(K) >= K_nb; loc_w0 = hb_w0_arr[active_ks].copy()
    loc_broad = (loc_h8 | loc_h9) & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (np.abs(loc_w0) <= 1e-9)

    w_lo = np.empty(K); w_hi = np.empty(K)
    for k in range(K):
        w0 = float(loc_w0[k])
        if loc_is_nu8[k] and not loc_is_h23[k]:
            if loc_h9[k]: w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
            else: w_lo[k] = w0; w_hi[k] = w0
        else:
            w_lo[k] = w0 - 3.0; w_hi[k] = min(w0, w0 + 3.0) if loc_broad[k] else (w0 + 3.0)
    free_ks = np.flatnonzero(w_hi > w_lo + 1e-12).astype(np.int32)
    Kf = len(free_ks)

    fg_data = pickle.load(open(FG_CACHE_PKL, "rb"))
    Fg9_all = fg_data["Fg9"]; c0_9 = fg_data["c0_9"]; fid_9 = fg_data["fid_9"]; arg9 = fg_data["arg9"]
    Fg9_free = Fg9_all[:, free_ks].tocsr()

    st = pickle.load(open(STATE_PKL, "rb"))
    shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]; shell_seams = st["shell_seams"]
    shell_meta = st["shell_meta"]; w_prev = np.clip(st["w_prev"], w_lo, w_hi); f_prev = np.clip(st["f_prev"], -0.8, 0.8)
    ns = len(shell_rows)
    print(f"Loaded {ns:,} shells from {STATE_PKL.name}, M={M} [{time.time()-t0:.1f}s]", flush=True)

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
    S_free = S_all[:, free_ks].tocsr()

    # PURE crown conservation ONLY (NO pat_min_slack lock on f8! All 3 crowns 100% free subject to face conservation!)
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

    def run_pure_test(label: str, use_seam: bool):
        print(f"\n--- {label} (use_seam={use_seam}, CAP_5G={CAP_5G}, ALL 3 crowns FREE) ---", flush=True)
        off_wp = 0; off_wm = Kf; off_fp = 2 * Kf; off_fm = 2 * Kf + n_f_tot; off_al = 2 * Kf + 2 * n_f_tot; off_z = off_al + M
        nvars = off_z + 1
        c = np.zeros(nvars); c[off_z] = 1.0
        c[off_wp:off_fm + n_f_tot] = 1e-7  # tiny tie-breaker around (w_prev, f_prev)
        bnds = (
            [(0.0, float(w_hi[k] - w_prev[k])) for k in free_ks]
            + [(0.0, float(w_prev[k] - w_lo[k])) for k in free_ks]
            + [(0.0, float(0.80 - f_prev[i])) for i in range(n_f_tot)]
            + [(0.0, float(f_prev[i] + 0.80)) for i in range(n_f_tot)]
            + [(0.0, 1.0)] * M + [(0.0, None)]
        )
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0])
        sm_use = sm_all if use_seam else np.zeros_like(sm_all)
        b_sh_all = -b0_all - (S_all @ w_prev) - (F_all @ f_prev)
        b_fc_eff = b_fc_pure - (FC_pure @ f_prev)
        b_g9_all = CAP_5G - c0_9 - (Fg9_all @ w_prev)

        act_sh = set(st["active_sh_set"])
        act_fc = set(range(len(alive_8bb), FC_pure.shape[0])) | set(range(0, len(alive_8bb), 3))
        act_g9 = set(st["active_fg9_set"]) | set(arg9.tolist())

        y_full = np.zeros(ns); z_out = 1.0; a_out = st["alpha_prev"].copy()
        for rnd in range(12):
            ts = time.time()
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(idx_fc)
            idx_g9 = np.array(sorted(act_g9), dtype=np.int32); ng9 = len(idx_g9)
            Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_use[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, -Sa.data, Fa.data, -Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Sa.row, Fa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_wp + Sa.col, off_wm + Sa.col, off_fp + Fa.col, off_fm + Fa.col,
                                  (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_pure[idx_fc].tocoo()
            A_fc = csc_matrix(
                (np.concatenate([FCa.data, -FCa.data]), (np.concatenate([FCa.row, FCa.row]), np.concatenate([off_fp + FCa.col, off_fm + FCa.col]))),
                shape=(nfc, nvars),
            )
            G9a = Fg9_free[idx_g9].tocoo()
            A_g9 = csc_matrix(
                (np.concatenate([G9a.data, -G9a.data]), (np.concatenate([G9a.row, G9a.row]), np.concatenate([off_wp + G9a.col, off_wm + G9a.col]))),
                shape=(ng9, nvars),
            )
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_g9], format="csc"),
                          b_ub=np.concatenate([b_sh_all[idx_a], b_fc_eff[idx_fc], b_g9_all[idx_g9]]),
                          A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm",
                          options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
            assert res.x is not None, res.message
            x = res.x
            w_out = w_prev.copy(); w_out[free_ks] += (x[off_wp:off_wp + Kf] - x[off_wm:off_wm + Kf])
            f_out = f_prev + (x[off_fp:off_fp + n_f_tot] - x[off_fm:off_fm + n_f_tot])
            a_out = np.maximum(0.0, x[off_al:off_al + M]); a_out /= max(1e-15, a_out.sum())
            z_out = float(x[off_z])
            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_use @ a_out) - z_out
            v_fc = (FC_pure @ f_out) - b_fc_pure
            v_g9 = (Fg9_all @ w_out + c0_9) - CAP_5G
            add_s = [int(i) for i in np.flatnonzero(v_sh > 3e-5) if int(i) not in act_sh]
            add_f = [int(i) for i in np.flatnonzero(v_fc > 3e-5) if int(i) not in act_fc]
            add_g = [int(i) for i in np.flatnonzero(v_g9 > 3e-5) if int(i) not in act_g9]
            add_s.sort(key=lambda i: -v_sh[i]); add_f.sort(key=lambda i: -v_fc[i]); add_g.sort(key=lambda i: -v_g9[i])
            print(f"  [{label}.{rnd}] na={na:5d} nfc={nfc:5d} ng9={ng9:5d} z_pure={z_out:+.6f} "
                  f"+({len(add_s[:5000])},{len(add_f[:3500])},{len(add_g[:2000])}) "
                  f"mv=({v_sh.max():.5f},{v_fc.max():.5f},{v_g9.max():.5f}) [{time.time()-ts:.1f}s]", flush=True)
            y_full = np.zeros(ns)
            if res.ineqlin is not None and res.ineqlin.marginals is not None:
                y_full[idx_a] = -res.ineqlin.marginals[:na]
            if not add_s and not add_f and not add_g:
                break
            act_sh.update(add_s[:5000]); act_fc.update(add_f[:3500]); act_g9.update(add_g[:2000])
        supp = np.flatnonzero(y_full > 1e-6)
        by_d = Counter()
        for ii in supp: by_d[shell_meta[int(ii)][0]] += float(y_full[ii])
        print(f"  RESULT {label}: z_pure={z_out:+.6f}, supp={len(supp)}, by_d={ {d: round(v,4) for d,v in sorted(by_d.items())} }", flush=True)
        return z_out, a_out, y_full, supp

    z_m39, a_m39, y_m39, supp_m39 = run_pure_test("M39_PURE", True)
    if z_m39 > 2e-5:
        np.savez_compressed(P3 / "v8_dual_barrier.npz", z_pure=np.array(z_m39), alpha=a_m39, y_sh=y_m39, supp_idx=supp_m39)
        print(f"  Saved {P3 / 'v8_dual_barrier.npz'}! Now checking X0_ZERO_SEAM...", flush=True)
        run_pure_test("X0_ZERO_SEAM", False)


if __name__ == "__main__":
    main()
