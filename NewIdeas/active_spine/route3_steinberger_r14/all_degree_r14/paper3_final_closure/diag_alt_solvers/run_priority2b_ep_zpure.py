#!/usr/bin/env python3
"""
Track B Priority 2b: Test whether Track A's newly certified free-`al` EPs collapse
`z_pure` on all `169,509` shells of `paper3_v8_state.pkl` (from `+0.002169` down to `0`?),
and if any gap remains, test `K_ext` (restoring dropped Tier-3 schemas) and `CAP_5G = 0.59950`.
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import pickle
import sys
import time
import warnings
import numpy as np

warnings.filterwarnings("ignore")
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, hstack as sp_hstack, vstack as sp_vstack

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
import solve_signed_b2_r14_lp as lp
from step2s_dw_sparse_cg_close_HB import load_tightened_eps
from hb_airtight_basis import (
    build_airtight_hb_basis_8367,
    build_airtight_hb_basis_bb_hat567_h23,
    exact_seam_terms_for_word,
)
from test_crown12_8BB_on_T3 import load_crown12_8BB
from build_and_test_extra_crowns import load_crown12_9BB, load_crown12_BBB
from solve_paper3_v8_zero_gap_5g_dw import VETTED_TPL_NAMES, load_ep_from_npz, FG_CACHE_PKL, STATE_PKL

SCALE_FIN = 720_720


def main() -> None:
    t0 = time.time()
    with open(STATE_PKL, "rb") as f:
        st = pickle.load(f)
    shell_rows = st["shell_rows"]
    shell_fcnts = st["shell_fcnts"]
    shell_seams = [list(r) for r in st["shell_seams"]]
    shell_meta = st["shell_meta"]
    raw_shell_store = st["raw_shell_store"]
    st_ep_names = list(st["ep_names"])
    ns = len(shell_rows)

    _, eks, fks, ep_data_all = load_tightened_eps()
    by_name = {ep["name"]: ep for ep in ep_data_all}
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
        print(f"Appending {len(extra_eps)} new EPs: {[e['name'] for e in extra_eps]}", flush=True)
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

    snap = np.load(ALT / "v8_snap_dual_barrier.npz")
    supp_snap = set(int(x) for x in snap["supp_idx"].tolist())
    w_prev = st["w_prev"].astype(np.float64)
    f_prev = st["f_prev"].astype(np.float64)

    def run_fast_pure(label: str, cap_5g: float, box_rad: float, S_use, w_lo_u, w_hi_u, w_base_u, Fg9_free_cols, fg9_col_map, Fg9_fixed_val, use_seam: bool = True):
        free_u = np.flatnonzero(w_hi_u > w_lo_u + 1e-12).astype(np.int32)
        fixed_u = np.flatnonzero(w_hi_u <= w_lo_u + 1e-12).astype(np.int32)
        Kfu = len(free_u)
        w_clip = np.clip(w_base_u, w_lo_u, w_hi_u)
        b0_eff = b0_all + (S_use[:, fixed_u] @ w_clip[fixed_u])
        S_free = S_use[:, free_u].tocsr()
        sm_use = sm_all if use_seam else np.zeros_like(sm_all)

        # Smart compact initial active set: dual support + top 6,000 violated by w_prev
        a0 = np.zeros(M); a0[:len(st["alpha_prev"])] = st["alpha_prev"]
        v0 = (S_all @ w_prev) + (F_all @ f_prev) + b0_all + (sm_use @ a0)
        act_sh = set(supp_snap) | set(np.argsort(-v0)[:6000].tolist())
        act_fc = set(range(len(alive_8bb), FC_pure.shape[0])) | set(range(0, len(alive_8bb), 4))
        vg0 = (Fg9_all @ w_prev + c0_9) - cap_5g
        act_g9 = set(arg9.tolist()) | set(np.argsort(-vg0)[:1500].tolist())

        off_w = 0; off_f = Kfu; off_al = Kfu + n_f_tot; off_z = off_al + M; nvars = off_z + 1
        c = np.zeros(nvars); c[off_z] = 1.0
        bnds = [(float(w_lo_u[k]), float(w_hi_u[k])) for k in free_u] + [(-0.80, 0.80)] * n_f_tot + [(0.0, 1.0)] * M + [(0.0, None)]
        A_eq = csc_matrix((np.ones(M), (np.zeros(M, dtype=np.int32), np.arange(off_al, off_al + M, dtype=np.int32))), shape=(1, nvars))

        y_full = np.zeros(ns); z_out = 1.0; a_out = a0.copy()
        w_out = w_clip.copy(); f_out = np.zeros(n_f_tot)
        crossover_done = False
        max_sh_all = float("inf"); max_fc_all = float("inf"); max_g9_all = float("inf"); box_viol = float("inf")
        res_success = False; res_status = -1
        for rnd in range(18):
            ts = time.time()
            idx_a = np.array(sorted(act_sh), dtype=np.int32); na = len(idx_a)
            idx_fc = np.array(sorted(act_fc), dtype=np.int32); nfc = len(idx_fc)
            idx_g9 = np.array(sorted(act_g9), dtype=np.int32); ng9 = len(idx_g9)
            Sa = S_free[idx_a].tocoo(); Fa = F_all[idx_a].tocoo(); sma = sm_use[idx_a]; sr, sc = np.nonzero(sma)
            A_sh = csc_matrix(
                (np.concatenate([Sa.data, Fa.data, sma[sr, sc], np.full(na, -1.0)]),
                 (np.concatenate([Sa.row, Fa.row, sr.astype(np.int32), np.arange(na, dtype=np.int32)]),
                  np.concatenate([off_w + Sa.col, off_f + Fa.col, (off_al + sc).astype(np.int32), np.full(na, off_z, dtype=np.int32)]))),
                shape=(na, nvars),
            )
            FCa = FC_pure[idx_fc].tocoo()
            A_fc = csc_matrix((FCa.data, (FCa.row, off_f + FCa.col)), shape=(nfc, nvars))
            G9_sub = Fg9_all[idx_g9][:, Fg9_free_cols].tocoo()
            g9_cols = np.array([fg9_col_map[Fg9_free_cols[ci]] for ci in G9_sub.col], dtype=np.int32)
            A_g9 = csc_matrix((G9_sub.data, (G9_sub.row, off_w + g9_cols)), shape=(ng9, nvars))
            opts = (
                {"run_crossover": True, "ipm_optimality_tolerance": 1e-8,
                 "primal_feasibility_tolerance": 1e-8, "dual_feasibility_tolerance": 1e-8, "threads": 4}
                if crossover_done else
                {"run_crossover": False, "ipm_optimality_tolerance": 2e-5, "threads": 4}
            )
            res = linprog(c, A_ub=sp_vstack([A_sh, A_fc, A_g9], format="csc"),
                          b_ub=np.concatenate([-b0_eff[idx_a], b_fc_pure[idx_fc], (cap_5g - c0_9 - Fg9_fixed_val)[idx_g9]]),
                          A_eq=A_eq, b_eq=np.array([1.0]), bounds=bnds, method="highs-ipm", options=opts)
            assert res.x is not None, res.message
            res_success = bool(res.success); res_status = int(res.status)
            if crossover_done:
                assert res_success and res_status == 0, f"Crossover failed: status={res_status} ({res.message})"
            x = res.x
            w_out = w_clip.copy(); w_out[free_u] = x[off_w:off_w + Kfu]
            f_out = x[off_f:off_f + n_f_tot]
            a_raw = np.maximum(0.0, x[off_al:off_al + M])
            a_sum_err = abs(float(a_raw.sum()) - 1.0)
            a_out = a_raw / max(1e-15, a_raw.sum())
            z_out = float(x[off_z])
            v_sh = (S_free @ x[off_w:off_w + Kfu] + F_all @ f_out + b0_eff + sm_use @ a_out) - z_out
            v_fc = (FC_pure @ f_out) - b_fc_pure
            v_g9 = (Fg9_all @ w_out[:K] + c0_9) - cap_5g
            max_sh_all = float(v_sh.max()); max_fc_all = float(v_fc.max()); max_g9_all = float(v_g9.max())
            box_viol = max(
                float((w_lo_u - w_out).max()), float((w_out - w_hi_u).max()),
                float((-0.80 - f_out).max()), float((f_out - 0.80).max()),
                a_sum_err,
            )
            tol_add = 1e-7 if crossover_done else 3e-5
            add_s = [int(i) for i in np.flatnonzero(v_sh > tol_add) if int(i) not in act_sh]
            add_f = [int(i) for i in np.flatnonzero(v_fc > tol_add) if int(i) not in act_fc]
            add_g = [int(i) for i in np.flatnonzero(v_g9 > tol_add) if int(i) not in act_g9]
            add_s.sort(key=lambda i: -v_sh[i]); add_f.sort(key=lambda i: -v_fc[i]); add_g.sort(key=lambda i: -v_g9[i])
            print(f"  [{label}.{rnd}{'.XO' if crossover_done else ''}] ok={res_success} st={res_status} na={na:5d} nfc={nfc:5d} ng9={ng9:5d} z_pure={z_out:+.8f} "
                  f"+({len(add_s[:4500])},{len(add_f[:3500])},{len(add_g[:1500])}) "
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
            act_sh.update(add_s[:4500]); act_fc.update(add_f[:3500]); act_g9.update(add_g[:1500])
        supp = np.flatnonzero(y_full > 1e-6)
        by_d = Counter()
        for ii in supp: by_d[shell_meta[int(ii)][0]] += float(y_full[ii])
        nz_al = [(ep_data[i]["name"], round(float(a_out[i]), 5)) for i in np.argsort(-a_out) if a_out[i] > 1e-4]
        print(f"  RESULT {label} (crossover_ok={res_success}): z_pure={z_out:+.8f}, supp={len(supp)}, mv_all=({max_sh_all:+.2e},{max_fc_all:+.2e},{max_g9_all:+.2e}), by_d={ {d: round(v,4) for d,v in sorted(by_d.items())} }, nz_alpha={nz_al[:8]}", flush=True)
        return {"res_success": res_success, "res_status": res_status, "z_pure": z_out, "max_sh_all": max_sh_all, "max_fc_all": max_fc_all, "max_g9_all": max_g9_all, "box_viol": box_viol, "supp": len(supp), "by_d": {int(d): float(v) for d, v in by_d.items()}, "nz_alpha": nz_al, "y_sh": y_full, "a_out": a_out, "w_out": w_out, "f_out": f_out}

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
    fixed_ks = np.flatnonzero(w_hi <= w_lo + 1e-12).astype(np.int32)
    fg9_map = {int(k): idx for idx, k in enumerate(free_ks)}
    fg9_fix = Fg9_all[:, fixed_ks] @ np.clip(loc_w0, w_lo, w_hi)[fixed_ks]

    r_x0 = run_fast_pure("X0_ZERO_SEAM_V8BOX", 0.59880, 2.60, S_all, w_lo, w_hi, loc_w0, free_ks.tolist(), fg9_map, fg9_fix, use_seam=False)
    r_mall = run_fast_pure(f"M{M}_ALL_EPS_V8BOX", 0.59880, 2.60, S_all, w_lo, w_hi, loc_w0, free_ks.tolist(), fg9_map, fg9_fix, use_seam=True)

    out_summary = {
        "M": M,
        "ep_names": [e["name"] for e in ep_data],
        "X0_ZERO_SEAM_V8BOX": {k: v for k, v in r_x0.items() if k not in ("y_sh", "a_out", "w_out", "f_out")},
        "M_ALL_V8BOX": {k: v for k, v in r_mall.items() if k not in ("y_sh", "a_out", "w_out", "f_out")},
    }
    if r_mall["z_pure"] <= 1e-5:
        np.savez_compressed(
            ALT / "m45_pure_feas_anchor.npz",
            w_out=r_mall["w_out"], f_out=r_mall["f_out"], a_out=r_mall["a_out"],
            ep_names=np.array([e["name"] for e in ep_data]),
        )
        print(f"SAVED {ALT / 'm45_pure_feas_anchor.npz'} (z_pure={r_mall['z_pure']:+.6f})!", flush=True)
    if r_mall["z_pure"] > 1e-5:
        np.savez_compressed(ALT / f"v8_M{M}_dual_barrier.npz", z_pure=np.array(r_mall["z_pure"]), alpha=r_mall["a_out"], y_sh=r_mall["y_sh"], supp_idx=np.flatnonzero(r_mall["y_sh"] > 1e-6))
        # Also test K_ext (restoring dropped non-9 schemas)
        dropped_ks = [k for k in range(K_full) if k not in set(active_ks)]
        keep_drop = [k_f for k_f in dropped_ks if not hits_9_f[k_f]]
        unit_rules_full = lp.expand_basis_unit_rules(hb_basis)
        drop_by_nu = defaultdict(list)
        for dk, k_f in enumerate(keep_drop):
            rls = unit_rules_full[k_f]; nu = rls[0][0]
            lo = min(rl[2][2][0][0] for rl in rls); hi = max(rl[2][2][0][1] for rl in rls)
            for td in range(max(5, lo), min(9, hi) + 1): drop_by_nu[(nu, td)].append((dk, rls))
        wc_d = {}; ip_d = [0]; ix_d = []; dt_d = []
        for raw in raw_shell_store:
            d = int(raw["d"]); lk = list(raw["link"]); sh_i = raw["witness_shell"]; wk = (d, tuple(lk))
            if wk not in wc_d:
                fit = gfp._make_sym_fitter(d, lk); bo = []; bi = []
                if d <= 8:
                    for i in range(d):
                        for col, rls in drop_by_nu.get((d, min(9, lk[i])), ()):
                            for rl in rls:
                                rs = fit(True, i, rl)
                                if rs is not None: bo.append((col, -1.0, rs[1]))
                for i in range(d):
                    for col, rls in drop_by_nu.get((lk[i], min(9, d)), ()):
                        for rl in rls:
                            rs = fit(False, i, rl)
                            if rs is not None: bi.append((col, +1.0, rs[1]))
                wc_d[wk] = (bo, bi)
            bo, bi = wc_d[wk]; coeffs = {}
            for col, sgn, cs in bo:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
            for col, sgn, cs in bi:
                if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs): coeffs[col] = coeffs.get(col, 0.0) + sgn
            for col, val in coeffs.items():
                if abs(val) > 1e-12: ix_d.append(col); dt_d.append(val)
            ip_d.append(len(ix_d))
        S_drop = csr_matrix((np.array(dt_d), np.array(ix_d, dtype=np.int32), np.array(ip_d, dtype=np.int32)), shape=(ns, len(keep_drop)))
        S_ext = sp_hstack([S_all, S_drop], format="csr")
        w_lo_e = list(w_lo); w_hi_e = list(w_hi); w_b_e = list(loc_w0)
        for k_f in keep_drop:
            w0 = float(hb_w0_arr[k_f]); w_b_e.append(w0)
            if is_nu8_f[k_f]: w_lo_e.append(w0); w_hi_e.append(w0)
            else:
                is_br = hits_8_f[k_f] and has_hf_f[k_f] and (not has_sp3_f[k_f])
                w_lo_e.append(w0 - 2.60); w_hi_e.append(min(w0, w0 + 2.60) if is_br else (w0 + 2.60))
        w_lo_e = np.array(w_lo_e); w_hi_e = np.array(w_hi_e); w_b_e = np.array(w_b_e)
        free_e = np.flatnonzero(w_hi_e > w_lo_e + 1e-12).astype(np.int32)
        fg9_fe = [int(k) for k in free_e if k < K]
        fg9_me = {int(k): idx for idx, k in enumerate(free_e) if k < K}
        r_ext = run_fast_pure(f"M{M}_K_EXT({len(w_b_e)})", 0.59880, 2.60, S_ext, w_lo_e, w_hi_e, w_b_e, fg9_fe, fg9_me, fg9_fix)
        out_summary["M_ALL_K_EXT"] = {k: v for k, v in r_ext.items() if k not in ("y_sh", "a_out")}

    out_summary["wall_seconds"] = round(time.time() - t0, 2)
    (ALT / "priority2b_ep_zpure_summary.json").write_text(json.dumps(out_summary, indent=2), encoding="utf-8")
    print(f"\nDONE Priority 2b in {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
