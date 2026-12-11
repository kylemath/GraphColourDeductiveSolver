#!/usr/bin/env python3
"""
Fast M=48+ Pure-Feasibility & X0_ZERO_SEAM Check (with 1e-7 anchor tie-breaker + active-set pruning).

Loads `paper3_v8_state.pkl` read-only + ALL certified EPs in `new_dw_eps/` (including all 7 Track A EPs).
Runs:
  1. `X0_ZERO_SEAM_V8BOX`: `sh_seams = 0`, `CAP_5G = 0.59880`, `box_rad = 2.60` -> exact `+(0,0,0)`.
  2. `M48_ALL_EPS_V8BOX`: all M=48+ EPs, `CAP_5G = 0.59880`, `box_rad = 2.60` -> exact `+(0,0,0)`.
Saves `m48_pure_feas_anchor.npz` if `z_pure <= 1e-5`, else `v8_M48_dual_barrier.npz`.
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
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell

SCALE_FIN = 720_720


def main() -> None:
    t0 = time.time()
    with open(STATE_PKL, "rb") as f:
        st = pickle.load(f)
    shell_rows = st["shell_rows"]; shell_fcnts = st["shell_fcnts"]
    shell_seams = [list(r) for r in st["shell_seams"]]; shell_meta = st["shell_meta"]
    raw_shell_store = st["raw_shell_store"]; st_ep_names = list(st["ep_names"])
    w_prev = st["w_prev"].astype(np.float64); f_prev = st["f_prev"].astype(np.float64)
    alpha_prev = st["alpha_prev"].astype(np.float64)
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
        print(f"Appending {len(extra_eps)} EPs from new_dw_eps: {[e['name'] for e in extra_eps]}", flush=True)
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
    print(f"Loaded {ns:,} shells, M={M} EPs [{time.time()-t0:.1f}s]", flush=True)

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
    loc_hitsH = (hits_8_f | hits_9_f)[active_ks]; loc_is_w0nz = np.abs(loc_w0) > 1e-9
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
    Kf = len(free_ks)
    S_free = S_all[:, free_ks].tocsr()
    Fg9_free = Fg9_all[:, free_ks].tocsr()
    w_anc = np.clip(w_prev, w_lo, w_hi)
    f_anc = np.clip(f_prev, -0.80, 0.80)

    snap = np.load(ALT / "v8_snap_dual_barrier.npz")
    supp_snap = set(int(x) for x in snap["supp_idx"].tolist())

    def run_anchored_pure(label: str, use_seam: bool, cap_5g: float = 0.59880):
        sm_use = sm_all if use_seam else np.zeros_like(sm_all)
        off_wp = 0; off_wm = Kf; off_fp = 2 * Kf; off_fm = 2 * Kf + n_f_tot; off_al = 2 * Kf + 2 * n_f_tot; off_z = off_al + M
        nvars = off_z + 1
        c_p1 = np.zeros(nvars); c_p1[off_z] = 1.0; c_p1[off_wp:off_fm + n_f_tot] = 1e-4  # 1e-4 >> 1e-8 dual tol: zero corner-hopping & clean crossover!
        c_p2 = np.zeros(nvars); c_p2[off_z] = 1.0  # pure z if z > 0
        bnds = (
            [(0.0, float(w_hi[k] - w_anc[k])) for k in free_ks]
            + [(0.0, float(w_anc[k] - w_lo[k])) for k in free_ks]
            + [(0.0, float(0.80 - f_anc[i])) for i in range(n_f_tot)]
            + [(0.0, float(f_anc[i] + 0.80)) for i in range(n_f_tot)]
            + [(0.0, 1.0)] * M + [(0.0, None)]
        )
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))
        b_sh_all = -b0_all - (S_all @ w_anc) - (F_all @ f_anc)
        b_fc_eff = b_fc_pure - (FC_pure @ f_anc)
        b_g9_all = cap_5g - c0_9 - (Fg9_all @ w_anc)

        a0 = np.zeros(M); a0[:len(alpha_prev)] = alpha_prev
        v0 = (S_all @ w_anc) + (F_all @ f_anc) + b0_all + (sm_use @ a0)
        act_sh = set(supp_snap) | set(np.argsort(-v0)[:8000].tolist())
        act_fc = set(range(len(alive_8bb), FC_pure.shape[0])) | set(range(0, len(alive_8bb), 4))
        act_g9 = set(arg9.tolist()) | set(np.argsort(-(Fg9_all @ w_anc + c0_9))[:1500].tolist())
        anc_npz = ALT / "m48_pure_feas_anchor.npz"
        if use_seam and anc_npz.exists():
            anc_d = np.load(anc_npz)
            a_anc_m = np.zeros(M, dtype=np.float64)
            anc_names = [str(x) for x in anc_d["ep_names"].tolist()]
            ep_idx_map = {e["name"]: i for i, e in enumerate(ep_data)}
            for j, nm in enumerate(anc_names):
                if nm in ep_idx_map:
                    a_anc_m[ep_idx_map[nm]] = float(anc_d["a_out"][j])
            if a_anc_m.sum() > 0.5:
                a_anc_m /= a_anc_m.sum()
                v_anc_sh = (S_all @ anc_d["w_out"]) + (F_all @ anc_d["f_out"]) + b0_all + (sm_use @ a_anc_m)
                act_sh.update(np.flatnonzero(v_anc_sh > -0.005).tolist()[:5000])
                v_anc_fc = (FC_pure @ anc_d["f_out"]) - b_fc_pure
                act_fc.update(np.flatnonzero(v_anc_fc > -1e-4).tolist())
                v_anc_g9 = (Fg9_all @ anc_d["w_out"] + c0_9) - cap_5g
                act_g9.update(np.flatnonzero(v_anc_g9 > -1e-4).tolist()[:2000])

        y_full = np.zeros(ns); z_out = 1.0; a_out = a0.copy()
        w_out = w_anc.copy(); f_out = f_anc.copy()
        converged = False
        phase = 1
        bnds_p2 = bnds
        max_sh_all = float("inf"); max_fc_all = float("inf"); max_g9_all = float("inf"); box_viol = float("inf")
        res_status = -1; res_success = False
        for rnd in range(25):
            ts = time.time()
            c_use = c_p1 if (phase == 1 or z_out <= 1e-6) else c_p2
            bnds_use = bnds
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
            opts = (
                {"run_crossover": False, "ipm_optimality_tolerance": 1.5e-5, "threads": 4}
                if phase == 1 else
                {"run_crossover": True, "ipm_optimality_tolerance": 1e-8,
                 "primal_feasibility_tolerance": 1e-8, "dual_feasibility_tolerance": 1e-8, "threads": 4}
            )
            res = linprog(c_use, A_ub=sp_vstack([A_sh, A_fc, A_g9], format="csc"),
                          b_ub=np.concatenate([b_sh_all[idx_a], b_fc_eff[idx_fc], b_g9_all[idx_g9]]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds_use, method="highs-ipm", options=opts)
            assert res.x is not None, res.message
            res_status = int(res.status); res_success = bool(res.success)
            if phase == 2:
                assert res_success and res_status == 0, f"Crossover solve failed: status={res_status} ({res.message})"
            x = res.x
            w_out = w_anc.copy(); w_out[free_ks] += (x[off_wp:off_wp + Kf] - x[off_wm:off_wm + Kf])
            f_out = f_anc + (x[off_fp:off_fp + n_f_tot] - x[off_fm:off_fm + n_f_tot])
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
            tol_add = 3e-5 if phase == 1 else 1e-7
            add_s = [int(i) for i in np.flatnonzero(v_sh > tol_add) if int(i) not in act_sh]
            add_f = [int(i) for i in np.flatnonzero(v_fc > tol_add) if int(i) not in act_fc]
            add_g = [int(i) for i in np.flatnonzero(v_g9 > tol_add) if int(i) not in act_g9]
            add_s.sort(key=lambda i: -v_sh[i]); add_f.sort(key=lambda i: -v_fc[i]); add_g.sort(key=lambda i: -v_g9[i])
            print(f"  [{label}.P{phase}.{rnd}] ok={res_success} st={res_status} na={na:5d} nfc={nfc:5d} ng9={ng9:5d} z_pure={z_out:+.8f} "
                  f"+({len(add_s[:4500])},{len(add_f[:3500])},{len(add_g[:1500])}) "
                  f"mv_all=({max_sh_all:+.2e},{max_fc_all:+.2e},{max_g9_all:+.2e},box={box_viol:+.2e}) [{time.time()-ts:.1f}s]", flush=True)
            y_full = np.zeros(ns)
            if res.ineqlin is not None and res.ineqlin.marginals is not None:
                y_full[idx_a] = np.maximum(0.0, -res.ineqlin.marginals[:na])
            if not add_s and not add_f and not add_g:
                if phase == 1:
                    phase = 2
                    print(f"  -> Switching {label} to Phase 2 (full_box, run_crossover=True, tol=1e-8, c_tie={'1e-4' if z_out <= 1e-6 else '0'})!", flush=True)
                    continue
                if res_success and res_status == 0 and max(max_sh_all, max_fc_all, max_g9_all, box_viol) <= 1e-7:
                    converged = True
                    break
                raise RuntimeError(f"{label} Phase 2 failed residual check: mv=({max_sh_all},{max_fc_all},{max_g9_all},{box_viol})")
            act_sh.update(add_s[:4500]); act_fc.update(add_f[:3500]); act_g9.update(add_g[:1500])
        assert converged, f"{label} did not converge to exact crossover optimum!"
        supp = np.flatnonzero(y_full > 1e-7)
        by_d = Counter()
        for ii in supp: by_d[shell_meta[int(ii)][0]] += float(y_full[ii])
        nz_al = [(ep_data[i]["name"], round(float(a_out[i]), 5)) for i in np.argsort(-a_out) if a_out[i] > 1e-4]
        print(f"  RESULT {label} (converged={converged}, crossover_ok={res_success}): z_pure={z_out:+.8f}, supp={len(supp)}, "
              f"mv_all=({max_sh_all:+.2e},{max_fc_all:+.2e},{max_g9_all:+.2e},box={box_viol:+.2e}), "
              f"by_d={ {d: round(v,4) for d,v in sorted(by_d.items())} }, nz_alpha={nz_al[:8]}", flush=True)
        return {
            "converged": converged, "res_success": res_success, "res_status": res_status,
            "z_pure": z_out, "max_sh_all": max_sh_all, "max_fc_all": max_fc_all,
            "max_g9_all": max_g9_all, "max_fg9_val": cap_5g + max_g9_all, "box_viol": box_viol,
            "supp": len(supp), "by_d": {int(d): float(v) for d, v in by_d.items()},
            "nz_alpha": nz_al, "y_sh": y_full, "a_out": a_out, "w_out": w_out, "f_out": f_out,
        }

    r_m48 = run_anchored_pure(f"M{M}_ALL_EPS_V8BOX", use_seam=True)
    r_x0 = run_anchored_pure("X0_ZERO_SEAM_V8BOX", use_seam=False)

    summary = {
        "M": M,
        "ep_names": [e["name"] for e in ep_data],
        "X0_ZERO_SEAM_V8BOX": {k: v for k, v in r_x0.items() if k not in ("y_sh", "a_out", "w_out", "f_out")},
        "M_ALL_V8BOX": {k: v for k, v in r_m48.items() if k not in ("y_sh", "a_out", "w_out", "f_out")},
        "wall_seconds": round(time.time() - t0, 2),
    }
    if r_m48["z_pure"] <= 2e-5:
        np.savez_compressed(
            ALT / "m48_pure_feas_anchor.npz",
            w_out=r_m48["w_out"], f_out=r_m48["f_out"], a_out=r_m48["a_out"],
            ep_names=np.array([e["name"] for e in ep_data]),
            z_pure=np.array(r_m48["z_pure"], dtype=np.float64),
            max_sh_all=np.array(r_m48["max_sh_all"], dtype=np.float64),
            max_fc_all=np.array(r_m48["max_fc_all"], dtype=np.float64),
            max_g9_all=np.array(r_m48["max_g9_all"], dtype=np.float64),
            box_viol=np.array(r_m48["box_viol"], dtype=np.float64),
            res_success=np.array(r_m48["res_success"], dtype=bool),
        )
        print(f"SAVED {ALT / 'm48_pure_feas_anchor.npz'} (z_pure={r_m48['z_pure']:+.8f}, max_sh={r_m48['max_sh_all']:+.2e})!", flush=True)
    else:
        y_sh = r_m48["y_sh"]
        supp = np.flatnonzero(y_sh > 1e-7)
        ysum = float(y_sh[supp].sum())
        edge5_id = {k: i for i, k in enumerate(eks)}; face12_id = {k: i for i, k in enumerate(fks)}
        g_E = np.zeros(len(eks)); g_F = np.zeros(len(fks)); g_tau = np.zeros(3)
        if ysum > 1e-12:
            for ii in supp:
                yi = float(y_sh[int(ii)]) / ysum
                raw = raw_shell_store[int(ii)]
                ge, gf, gt = exact_seam_gradient_for_shell(int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id)
                for ei, v in ge.items(): g_E[ei] += yi * v
                for fi, v in gf.items(): g_F[fi] += yi * v
                for ti in range(3): g_tau[ti] += yi * gt[ti]
            y_dots = (y_sh @ sm_all) / ysum
            summary["M_ALL_V8BOX"]["min_ep_dot"] = float(y_dots.min())
            summary["M_ALL_V8BOX"]["best_ep"] = ep_data[int(np.argmin(y_dots))]["name"]
        np.savez_compressed(
            ALT / f"v8_M{M}_dual_barrier.npz",
            z_pure=np.array(r_m48["z_pure"]), alpha=r_m48["a_out"], y_sh=y_sh,
            supp_idx=supp.astype(np.int32), g_E=g_E, g_F=g_F, g_tau=g_tau,
            ep_names=np.array([e["name"] for e in ep_data]),
        )
        print(f"SAVED {ALT / f'v8_M{M}_dual_barrier.npz'} (z_pure={r_m48['z_pure']:+.6f})!", flush=True)

    (ALT / "priority2b_ep_zpure_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"DONE in {time.time()-t0:.1f}s -> {ALT / 'priority2b_ep_zpure_summary.json'}", flush=True)


if __name__ == "__main__":
    main()
