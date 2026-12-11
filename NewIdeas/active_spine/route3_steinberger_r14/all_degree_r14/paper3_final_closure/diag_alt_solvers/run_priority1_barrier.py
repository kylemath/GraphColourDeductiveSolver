#!/usr/bin/env python3
"""
Track B Priority 1: Read-only `v8` Dual Barrier Extraction & `X0_ZERO_SEAM` Separation.

Strictly read-only access to `paper3_v8_state.pkl` and `exact_zero_gap_5g_K9115_cache.pkl`.
Writes `diag_alt_solvers/v8_snap_dual_barrier.npz` immediately upon completing `M39_PURE`,
then runs `CAP_5G=0.59950` comparison and `X0_ZERO_SEAM` (`sh_seams = 0`) decoupling.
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

from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB
from solve_paper3_v8_zero_gap_5g_dw import VETTED_TPL_NAMES, load_ep_from_npz, FG_CACHE_PKL, STATE_PKL
from solve_joint_HBI_420_seam_lp import face_type_key
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell

SCALE_FIN = 720_720


def main() -> None:
    t0 = time.time()
    ALT.mkdir(parents=True, exist_ok=True)

    # 1. Load state read-only FIRST so we match its exact EP list & seam matrix, plus any new Track A EPs
    with open(STATE_PKL, "rb") as f:
        st = pickle.load(f)
    shell_rows = st["shell_rows"]
    shell_fcnts = st["shell_fcnts"]
    shell_seams = [list(r) for r in st["shell_seams"]]
    shell_meta = st["shell_meta"]
    raw_shell_store = st["raw_shell_store"]
    ns = len(shell_rows)
    st_ep_names = list(st["ep_names"])
    print(f"Loaded {ns:,} shells from {STATE_PKL.name} (state M={len(st_ep_names)}) [{time.time()-t0:.1f}s]", flush=True)

    # Load EP objects matching st_ep_names + any newer EPs in NEW_EPS
    _, eks, fks, ep_data_all = load_tightened_eps()
    by_name = {}
    for ep in ep_data_all:
        by_name[ep["name"]] = ep
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in by_name:
            by_name[name] = load_ep_from_npz(p, eks, fks)
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in by_name:
            by_name[p.name] = load_ep_from_npz(p, eks, fks)

    ep_data = [by_name[nm] for nm in st_ep_names]
    seen_ep = set(st_ep_names)
    extra_eps = []
    for p in sorted(NEW_EPS.glob("*.npz")):
        if p.name not in seen_ep:
            ep_data.append(by_name[p.name])
            extra_eps.append(by_name[p.name])
            seen_ep.add(p.name)
    if extra_eps:
        print(f"Appending {len(extra_eps)} newly arrived EPs from {NEW_EPS.name}: {[e['name'] for e in extra_eps]}", flush=True)
        ep_wc = {}
        for idx, raw in enumerate(raw_shell_store):
            d = int(raw["d"]); lk = list(raw["link"]); sh_i = raw["witness_shell"]
            for ep in extra_eps:
                if d <= 7 and max(lk) >= 8:
                    wk = (ep["name"], d, tuple(lk))
                    if wk not in ep_wc:
                        ep_wc[wk] = exact_seam_terms_for_word(d, lk, ep["be_lp"], ep["bf_lp"], ep["tau_lp"])
                    val = sum(ws for ws, cs in ep_wc[wk] if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
                else:
                    val = 0.0
                shell_seams[idx].append(val)
    M = len(ep_data)
    print(f"Active EP count M={M} (state={len(st_ep_names)}, extra={len(extra_eps)})", flush=True)

    # 2. Crowns & Basis (exact v8 schema)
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
    loc_is_h23 = np.arange(K) >= K_nb; loc_w0 = hb_w0_arr[active_ks].copy()
    loc_hitsH = (hits_8_f | hits_9_f)[active_ks]
    loc_is_w0nz = np.abs(loc_w0) > 1e-9
    loc_broad = loc_hitsH & has_hf_f[active_ks] & (~has_sp3_f[active_ks]) & (~loc_is_w0nz)

    with open(FG_CACHE_PKL, "rb") as f:
        fg_data = pickle.load(f)
    Fg9_all = fg_data["Fg9"]; c0_9 = fg_data["c0_9"]; arg9 = fg_data["arg9"]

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

    # Seam key maps for gradient export
    edge5_id = {k: i for i, k in enumerate(eks)}
    face12_id = {k: i for i, k in enumerate(fks)}
    n_be, n_bf = len(eks), len(fks)

    def run_pure_test(label: str, use_seam: bool, cap_5g: float, box_rad: float):
        print(f"\n--- {label} (use_seam={use_seam}, CAP_5G={cap_5g:.5f}, box_rad={box_rad:.2f}) ---", flush=True)
        w_lo = np.empty(K); w_hi = np.empty(K)
        for k in range(K):
            w0 = float(loc_w0[k])
            if loc_is_nu8[k] and not loc_is_h23[k]:
                if loc_h9[k]: w_lo[k] = 0.0; w_hi[k] = max(0.0, w0)
                else: w_lo[k] = w0; w_hi[k] = w0
            else:
                w_lo[k] = w0 - box_rad
                w_hi[k] = min(w0, w0 + box_rad) if loc_broad[k] else (w0 + box_rad)
        free_ks = np.flatnonzero(w_hi > w_lo + 1e-12).astype(np.int32)
        Kf = len(free_ks)
        S_free = S_all[:, free_ks].tocsr()
        Fg9_free = Fg9_all[:, free_ks].tocsr()

        off_w = 0; off_f = Kf; off_al = Kf + n_f_tot; off_z = off_al + M
        nvars = off_z + 1
        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = (
            [(float(w_lo[k]), float(w_hi[k])) for k in free_ks]
            + [(-0.80, 0.80)] * n_f_tot
            + [(0.0, 1.0)] * M + [(0.0, None)]
        )
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_eq = np.array([1.0])
        sm_use = sm_all if use_seam else np.zeros_like(sm_all)
        fixed_ks = np.flatnonzero(w_hi <= w_lo + 1e-12).astype(np.int32)
        w_base = np.clip(loc_w0, w_lo, w_hi)
        b0_eff = b0_all + (S_all[:, fixed_ks] @ w_base[fixed_ks])
        b_sh_all = -b0_eff
        b_fc_eff = b_fc_pure
        Fg9_fixed = Fg9_all[:, fixed_ks] @ w_base[fixed_ks]
        b_g9_all = cap_5g - c0_9 - Fg9_fixed

        act_sh = set(st["active_sh_set"])
        act_fc = set(range(len(alive_8bb), FC_pure.shape[0])) | set(range(0, len(alive_8bb), 3))
        act_g9 = set(st["active_fg9_set"]) | set(arg9.tolist())

        y_full = np.zeros(ns); z_out = 1.0; a_out = np.zeros(M)
        a_out[:len(st["alpha_prev"])] = st["alpha_prev"]
        w_out = w_base.copy(); f_out = np.zeros(n_f_tot)
        crossover_done = False
        max_sh_all = float("inf"); max_fc_all = float("inf"); max_g9_all = float("inf"); box_viol = float("inf")
        res_success = False; res_status = -1
        for rnd in range(15):
            ts = time.time()
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(idx_fc)
            idx_g9 = np.array(sorted(act_g9), dtype=np.int32); ng9 = len(idx_g9)
            Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_use[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_w + Sa.col, off_f + Fa.col,
                                  (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_pure[idx_fc].tocoo()
            A_fc = csc_matrix(
                (FCa.data, (FCa.row, off_f + FCa.col)),
                shape=(nfc, nvars),
            )
            G9a = Fg9_free[idx_g9].tocoo()
            A_g9 = csc_matrix(
                (G9a.data, (G9a.row, off_w + G9a.col)),
                shape=(ng9, nvars),
            )
            opts = (
                {"run_crossover": True, "ipm_optimality_tolerance": 1e-8,
                 "primal_feasibility_tolerance": 1e-8, "dual_feasibility_tolerance": 1e-8, "threads": 4}
                if crossover_done else
                {"run_crossover": False, "ipm_optimality_tolerance": 2e-5, "threads": 4}
            )
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_g9], format="csc"),
                          b_ub=np.concatenate([b_sh_all[idx_a], b_fc_eff[idx_fc], b_g9_all[idx_g9]]),
                          A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm", options=opts)
            assert res.x is not None, res.message
            res_success = bool(res.success); res_status = int(res.status)
            if crossover_done:
                assert res_success and res_status == 0, f"Crossover failed: status={res_status} ({res.message})"
            x = res.x
            w_out = w_base.copy(); w_out[free_ks] = x[off_w:off_w + Kf]
            f_out = x[off_f:off_f + n_f_tot]
            a_raw = np.maximum(0.0, x[off_al:off_al + M])
            a_sum_err = abs(float(a_raw.sum()) - 1.0)
            a_out = a_raw / max(1e-15, a_raw.sum())
            z_out = float(x[off_z])
            v_sh = (S_all @ w_out + F_all @ f_out + b0_all + sm_use @ a_out) - z_out
            v_fc = (FC_pure @ f_out) - b_fc_pure
            v_g9 = (Fg9_all @ w_out + c0_9) - cap_5g
            max_sh_all = float(v_sh.max()); max_fc_all = float(v_fc.max()); max_g9_all = float(v_g9.max())
            box_viol = max(
                float((w_lo - w_out).max()), float((w_out - w_hi).max()),
                float((-0.80 - f_out).max()), float((f_out - 0.80).max()),
                a_sum_err,
            )
            tol_add = 1e-7 if crossover_done else 3e-5
            add_s = [int(i) for i in np.flatnonzero(v_sh > tol_add) if int(i) not in act_sh]
            add_f = [int(i) for i in np.flatnonzero(v_fc > tol_add) if int(i) not in act_fc]
            add_g = [int(i) for i in np.flatnonzero(v_g9 > tol_add) if int(i) not in act_g9]
            add_s.sort(key=lambda i: -v_sh[i]); add_f.sort(key=lambda i: -v_fc[i]); add_g.sort(key=lambda i: -v_g9[i])
            print(f"  [{label}.{rnd}{'.XO' if crossover_done else ''}] ok={res_success} st={res_status} na={na:5d} nfc={nfc:5d} ng9={ng9:5d} z_pure={z_out:+.8f} "
                  f"+({len(add_s[:5000])},{len(add_f[:3500])},{len(add_g[:2000])}) "
                  f"mv_all=({max_sh_all:+.2e},{max_fc_all:+.2e},{max_g9_all:+.2e},box={box_viol:+.2e}) [{time.time()-ts:.1f}s]", flush=True)
            y_full = np.zeros(ns)
            if res.ineqlin is not None and res.ineqlin.marginals is not None:
                y_full[idx_a] = np.maximum(0.0, -res.ineqlin.marginals[:na])
            if not add_s and not add_f and not add_g:
                if not crossover_done:
                    crossover_done = True
                    continue
                if res_success and res_status == 0 and max(max_sh_all, max_fc_all, max_g9_all, box_viol) <= 1e-7:
                    break
                raise RuntimeError(f"{label} crossover residual check failed: mv=({max_sh_all},{max_fc_all},{max_g9_all},{box_viol})")
            act_sh.update(add_s[:5000]); act_fc.update(add_f[:3500]); act_g9.update(add_g[:2000])

        supp = np.flatnonzero(y_full > 1e-7)
        by_d = Counter()
        for ii in supp:
            by_d[shell_meta[int(ii)][0]] += float(y_full[ii])
        print(f"  RESULT {label}: z_pure={z_out:+.6f}, supp={len(supp)}, sum_y={y_full.sum():.6f}, "
              f"by_d={ {d: round(v, 4) for d, v in sorted(by_d.items())} }", flush=True)
        return {
            "label": label, "z_pure": z_out, "alpha": a_out, "y_sh": y_full, "supp": supp,
            "by_d": {int(d): float(v) for d, v in by_d.items()},
            "w_out": w_out, "f_out": f_out,
        }

    # (a) Exact v8 feasible set: M=39+, CAP_5G=0.59880, box_rad=2.60
    r_m39 = run_pure_test("M39_PURE_V8BOX", use_seam=True, cap_5g=0.59880, box_rad=2.60)

    # Extract exact normalized seam dual gradient (g_E, g_F, g_tau)
    y_sh = r_m39["y_sh"]
    supp = r_m39["supp"]
    ysum = float(y_sh[supp].sum())
    g_E = np.zeros(n_be, dtype=np.float64)
    g_F = np.zeros(n_bf, dtype=np.float64)
    g_tau = np.zeros(3, dtype=np.float64)
    if ysum > 1e-12:
        for ii in supp:
            yi = float(y_sh[int(ii)]) / ysum
            raw = raw_shell_store[int(ii)]
            ge, gf, gt = exact_seam_gradient_for_shell(int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id)
            for ei, v in ge.items(): g_E[ei] += yi * v
            for fi, v in gf.items(): g_F[fi] += yi * v
            for ti in range(3): g_tau[ti] += yi * gt[ti]
        y_dots = (y_sh @ sm_all) / ysum
        best_ep_idx = int(np.argmin(y_dots))
        print(f"  Seam dual check: g_E nnz={(g_E>0).sum()}, g_F nnz={(g_F>0).sum()}, g_tau={[round(x,4) for x in g_tau]}, "
              f"min_ep(y@sm)={y_dots[best_ep_idx]:+.6f} ({ep_data[best_ep_idx]['name']})", flush=True)
    else:
        y_dots = np.zeros(M, dtype=np.float64)

    snap_path = ALT / "v8_snap_dual_barrier.npz"
    tmp_snap = ALT / "v8_snap_dual_barrier.tmp.npz"
    np.savez_compressed(
        tmp_snap,
        z_pure=np.array(r_m39["z_pure"], dtype=np.float64),
        alpha=r_m39["alpha"].astype(np.float64),
        y_sh=y_sh.astype(np.float64),
        supp_idx=supp.astype(np.int32),
        g_E=g_E.astype(np.float64),
        g_F=g_F.astype(np.float64),
        g_tau=g_tau.astype(np.float64),
        ep_names=np.array([e["name"] for e in ep_data]),
        ep_dots=y_dots.astype(np.float64),
        n_shells=np.array(ns, dtype=np.int32),
    )
    tmp_snap.replace(snap_path)
    print(f"SAVED {snap_path} (z_pure={r_m39['z_pure']:+.6f}, supp={len(supp)}) [{time.time()-t0:.1f}s]", flush=True)

    # (b) X0_ZERO_SEAM on exact same v8 feasible set (sh_seams = 0)
    r_x0 = run_pure_test("X0_ZERO_SEAM_V8BOX", use_seam=False, cap_5g=0.59880, box_rad=2.60)

    # (c) Sensitivity checks: CAP_5G=0.59950 and box_rad=3.0 (both with seam and zero seam)
    r_m39_5995 = run_pure_test("M39_PURE_CAP5995", use_seam=True, cap_5g=0.59950, box_rad=3.00)
    r_x0_5995 = run_pure_test("X0_ZERO_SEAM_CAP5995", use_seam=False, cap_5g=0.59950, box_rad=3.00)

    summary = {
        "n_shells": ns,
        "M": M,
        "ep_names": [e["name"] for e in ep_data],
        "M39_PURE_V8BOX": {
            "z_pure": r_m39["z_pure"], "supp": len(r_m39["supp"]), "by_d": r_m39["by_d"],
            "nz_alpha": [(ep_data[i]["name"], float(r_m39["alpha"][i])) for i in range(M) if r_m39["alpha"][i] > 1e-4],
            "min_ep_dot": float(y_dots.min()) if M else 0.0,
            "max_ep_dot": float(y_dots.max()) if M else 0.0,
        },
        "X0_ZERO_SEAM_V8BOX": {
            "z_pure": r_x0["z_pure"], "supp": len(r_x0["supp"]), "by_d": r_x0["by_d"],
        },
        "M39_PURE_CAP5995": {
            "z_pure": r_m39_5995["z_pure"], "supp": len(r_m39_5995["supp"]), "by_d": r_m39_5995["by_d"],
        },
        "X0_ZERO_SEAM_CAP5995": {
            "z_pure": r_x0_5995["z_pure"], "supp": len(r_x0_5995["supp"]), "by_d": r_x0_5995["by_d"],
        },
        "wall_seconds": round(time.time() - t0, 2),
    }
    (ALT / "priority1_barrier_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nDONE Priority 1 in {time.time()-t0:.1f}s. Summary saved to {ALT / 'priority1_barrier_summary.json'}", flush=True)


if __name__ == "__main__":
    main()
