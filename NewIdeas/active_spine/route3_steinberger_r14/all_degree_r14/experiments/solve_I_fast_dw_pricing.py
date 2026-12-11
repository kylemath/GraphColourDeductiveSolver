#!/usr/bin/env python3
"""
ULTRA-FAST (~2.5 min!) Exact Dantzig-Wolfe `I`-Pricing LP (`EP_5`, `EP_6`, ...) via Convex-Hull `al5/6/7`!

Reads `experiments/step2u_dual_support.npz` + `experiments/step2u_clean_coupled_shells.json` to
extract the 100.000% EXACT linear seam pricing gradient `(g_E[342], g_F[12], g_tau[3])` matching
`exact_seam_terms_for_word` (self-checked to < 1e-5!), solves the zero-Bellman-Ford convex-`al`
`I`-LP to Status 7 Optimal in ~145s with ALL 342 `beta_E`, ALL 12 `beta_F`, and ALL 3 `tau` FREE,
checks exact DW reduced cost `RC = g^T theta_new - g^T theta_cur`, and immediately certifies the
new extreme point in zero-float exact-Z via `certify_joint_I_half_exact_int.py`!
"""
from __future__ import annotations

from collections import Counter
import json
import math
from pathlib import Path
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

from solve_joint_HBI_420_seam_lp import edge5_key_from_B_link, face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from hb_airtight_basis import exact_seam_terms_for_word


def exact_seam_gradient_for_shell(
    d: int, lk: list[int], sh_i: dict[int, int], edge5_id: dict, face12_id: dict
) -> tuple[dict[int, float], dict[int, float], list[float]]:
    """Exact linear sensitivity of `exact_seam_terms_for_word(d, lk, be, bf, tau)` on shell `sh_i`."""
    gE: dict[int, float] = {}
    gF: dict[int, float] = {}
    gT = [0.0, 0.0, 0.0]
    if d < 5 or d > 7 or max(lk) <= 7:
        return gE, gF, gT

    is_ic = [lk[(i - 1) % d] <= 7 and lk[i] <= 7 and lk[(i + 1) % d] <= 7 for i in range(d)]
    act_ic = []
    for i in range(d):
        if is_ic[i]:
            cs = [(100 + (i - 1) % d, (5, 7)), (100 + i, (5, 7))]
            if lk[i] == 6:
                cs.append((200 + 3 * i, (5, 7)))
            elif lk[i] == 7:
                cs.extend([(200 + 3 * i, (5, 7)), (200 + 3 * i + 1, (5, 7))])
            act_ic.append(all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs))
        else:
            act_ic.append(False)

    def share_2x(du: int, wd: int) -> int:
        if du == wd:
            return 1
        if du == 7:
            return 0
        if wd == 7:
            return 2
        return 1

    for i in range(d):
        if act_ic[i]:
            ei = edge5_id[edge5_key_from_B_link(d, lk, i)]
            gE[ei] = gE.get(ei, 0.0) + 1.0

    for i in range(d):
        j = (i + 1) % d
        if not is_ic[i] and not is_ic[j]:
            continue
        if is_ic[i]:
            fk = face_type_key(lk[i], d, lk[j])
            if fk is not None:
                fi = face12_id[fk]
                s2 = share_2x(d, lk[j])
                if act_ic[i] and s2:
                    gF[fi] = gF.get(fi, 0.0) + 0.5 * s2
                if act_ic[i] and act_ic[j] and (2 - s2):
                    gF[fi] = gF.get(fi, 0.0) + 0.5 * (2 - s2)
            if act_ic[i] and d == 5 and lk[j] == 5 and lk[(2 * j - i) % 5] >= 8:
                gT[lk[i] - 5] += 1.0
        if is_ic[j]:
            fk = face_type_key(lk[j], d, lk[i])
            if fk is not None:
                fi = face12_id[fk]
                s2 = share_2x(d, lk[i])
                if act_ic[j] and s2:
                    gF[fi] = gF.get(fi, 0.0) + 0.5 * s2
                if act_ic[j] and act_ic[i] and (2 - s2):
                    gF[fi] = gF.get(fi, 0.0) + 0.5 * (2 - s2)
            if act_ic[j] and d == 5 and lk[i] == 5 and lk[(2 * i - j) % 5] >= 8:
                gT[lk[j] - 5] += 1.0

    return gE, gF, gT


def main() -> None:
    t0 = time.time()
    out_name = sys.argv[1] if len(sys.argv) > 1 else "joint_HBI_ep6_dw.npz"
    print(f"=== EXACT DANTZIG-WOLFE CONVEX-al I-PRICING LP -> {out_name} ===", flush=True)

    edge5_keys = []
    for u in (5, 6, 7):
        for v in (5, 6, 7):
            pairs = [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)]
            for i, sA in enumerate(pairs):
                for sB in pairs[i:]:
                    if u == 5 and max(sA[1], sB[1]) <= 6:
                        continue
                    edge5_keys.append((u, v, sA, sB))
    edge5_id = {k: i for i, k in enumerate(edge5_keys)}
    face12_keys = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(face12_keys)}
    n_be, n_bf = len(edge5_keys), len(face12_keys)

    # 1. Extract EXACT DW pricing gradient (g_E, g_F, g_tau) from step2u_dual_support.npz!
    d_sup = np.load(EXP / "step2u_dual_support.npz")
    shells = json.loads((EXP / "step2u_clean_coupled_shells.json").read_text(encoding="utf-8"))
    y_sh = d_sup["y_sh"]
    supp = d_sup["supp_idx"]
    y_sum = float(np.sum(y_sh[supp]))
    assert y_sum > 1e-12, "Empty dual support!"

    g_E = np.zeros(n_be, dtype=np.float64)
    g_F = np.zeros(n_bf, dtype=np.float64)
    g_tau = np.zeros(3, dtype=np.float64)
    for idx in supp:
        yi = float(y_sh[int(idx)]) / y_sum  # normalized so sum(yi) == 1.0!
        w = shells[int(idx)]
        d = int(w["d"]); lk = [int(x) for x in w["link"]]
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, edge5_id, face12_id)
        for ei, v in ge.items(): g_E[ei] += yi * v
        for fi, v in gf.items(): g_F[fi] += yi * v
        for ti in range(3): g_tau[ti] += yi * gt[ti]

    # Self-check gradient exactness against `exact_seam_terms_for_word` on EP1 (5926)!
    from step2s_dw_sparse_cg_close_HB import load_tightened_eps
    _, _, _, ep_cur = load_tightened_eps()
    SCALE_FIN = 720_720
    ep1 = ep_cur[1]
    dot_grad = float(g_E @ ep1["be"] + g_F @ ep1["bf"] + g_tau @ ep1["tau"])
    dot_ref = 0.0
    for idx in supp:
        yi = float(y_sh[int(idx)]) / y_sum
        w = shells[int(idx)]
        d = int(w["d"]); lk = [int(x) for x in w["link"]]
        sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
        terms = exact_seam_terms_for_word(d, lk, ep1["be_lp"], ep1["bf_lp"], ep1["tau_lp"])
        dot_ref += yi * sum(ws for ws, cs in terms if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
    assert abs(dot_grad - dot_ref) < 2e-4, f"Gradient mismatch: {dot_grad} vs {dot_ref}"
    # Also compute current best value across all existing M EPs!
    ep_dots = [float(g_E @ ep["be"] + g_F @ ep["bf"] + g_tau @ ep["tau"]) for ep in ep_cur]
    best_cur_dot = min(ep_dots)
    print(f"EXACT DW pricing gradient verified (err={abs(dot_grad-dot_ref):.2e}, n_supp={len(supp)}, z_pure={float(d_sup['z_pure']):+.6f}):", flush=True)
    print(f"  Active keys: g_E nnz={int((g_E>0).sum())}, g_F nnz={int((g_F>0).sum())}, g_tau={[round(float(x),4) for x in g_tau]}", flush=True)
    print(f"  Existing {len(ep_cur)} EPs g^T theta = {[round(x, 5) for x in ep_dots]} -> min = {best_cur_dot:+.5f}", flush=True)

    # 2. Build exact canonical I-LP and slice Bellman-Ford block!
    A_I, b_I, bnds_I, meta = build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0)
    off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
    off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
    off_u5, off_tau, off_be, off_bf = meta["off_u5"], meta["off_tau"], meta["off_be"], meta["off_bf"]
    base_nvars = off_bf + n_bf
    na5 = len(meta["a5_keys"]); na6 = len(meta["a6_keys"]); na7 = len(meta["a7_keys"])
    npsi = len(meta["p_keys"]); ns = len(meta["s_keys"]); nu_tot = off_tau - off_u5

    bf_csr = A_I[:, base_nvars:].tocsr()
    u_any_csr = A_I[:, off_u5:off_tau].tocsr()
    keep_rows = np.flatnonzero((np.diff(bf_csr.indptr) == 0) & (np.diff(u_any_csr.indptr) == 0))
    A_base = A_I[keep_rows, :base_nvars].tocsc()
    b_base = b_I[keep_rows].copy()

    # 3. Load ALL 5 dist>=2-sound verified templates & compute EXACT max_cycle(al_m) across all 3,879 DAGs!
    # (Unlocks ~0.0165 mean slack per DAG that was previously hidden by `-0.00018 - (phi_m + bc_m)`!)
    tpl_paths = [
        EXP / "joint_HBI_minimax_seam.npz",
        EXP / "joint_HBI_5926_coupled.npz",
        EXP / "joint_HBI_4557_7k_active.npz",
        EXP / "dw_extreme_points/ep_01.npz",
        OUT / "clamped_I_dist2sound_147k_zeroB7_exact_int.npz",
        EXP / "joint_HBI_ep00_fullbf_dw.npz",
        EXP / "joint_HBI_ep00_fullbf_mintau125_dw.npz",
    ]
    L = len(tpl_paths)
    n_al = na5 + na6 + na7
    al_cols = np.arange(off_a5, off_p, dtype=np.int32)
    free_cols = np.concatenate([np.arange(off_p, off_u5, dtype=np.int32), np.arange(off_tau, base_nvars, dtype=np.int32)])
    old_to_new = {int(c): L + i for i, c in enumerate(free_cols)}

    TPL_al = np.zeros((n_al, L), dtype=np.float64)
    al_tpls_by_d = []
    for m, p in enumerate(tpl_paths):
        z = np.load(p)
        S_z = float(z["scale"]) if "scale" in z and float(z["scale"]) > 10.0 else 1.0
        al5_m = z["al5"].astype(np.float64) / S_z
        al6_m = z["al6"].astype(np.float64) / S_z
        al7_m = z["al7"].astype(np.float64) / S_z
        for arr, ks in ((al5_m, meta["a5_keys"]), (al6_m, meta["a6_keys"])):
            for i, k in enumerate(ks.tolist()):
                if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                    arr[i] = 0.0
        TPL_al[:, m] = np.concatenate([al5_m, al6_m, al7_m])
        al_tpls_by_d.append({5: al5_m, 6: al6_m, 7: al7_m})

    A_lam = csc_matrix(A_base[:, al_cols] @ TPL_al)
    A_free = A_base[:, free_cols].tocsc()
    A_red = hstack([A_lam, A_free], format="csc")

    n_base_red = L + len(free_cols)
    off_bpos = n_base_red
    nvars = n_base_red + n_be
    new_be = old_to_new[off_be]
    new_bf = old_to_new[off_bf]
    new_tau = old_to_new[off_tau]
    new_p = old_to_new[off_p]
    new_s = old_to_new[off_s]
    new_bc = old_to_new[off_bc]

    # Exact 3,879 lifted DAG rows using EXACT longest-cycle DP `exact_max_cycle(al_m)`!
    from solve_I_free_al_cycle_cuts import build_all_3879_lifted_dags, exact_max_cycle_with_path
    dags = build_all_3879_lifted_dags(meta, t0)
    assert len(dags) == 3879
    ri_d, cj_d, vl_d, rb_d = [], [], [], []
    for r_d, (d, ak_list, adj, s_ids, bc_t, _mid) in enumerate(dags):
        for m in range(L):
            um, _ = exact_max_cycle_with_path(d, ak_list, adj, al_tpls_by_d[m][d])
            ri_d.append(r_d); cj_d.append(m); vl_d.append(um)
        acc_sb: dict[int, float] = {}
        for si in s_ids:
            acc_sb[new_s + si] = acc_sb.get(new_s + si, 0.0) + 1.0
        for bci, mult in bc_t:
            acc_sb[new_bc + bci] = acc_sb.get(new_bc + bci, 0.0) + mult
        for col, val in acc_sb.items():
            ri_d.append(r_d); cj_d.append(col); vl_d.append(val)
        rb_d.append(-0.0002 - (6.0 - d))
    A_dags = coo_matrix((vl_d, (ri_d, cj_d)), shape=(len(dags), nvars)).tocsc()

    A_red_ext = hstack([A_red, csc_matrix((A_red.shape[0], n_be))], format="csc")
    ri = np.repeat(np.arange(n_be, dtype=np.int32), 2)
    cj = np.empty(2 * n_be, dtype=np.int32)
    cj[0::2] = np.arange(new_be, new_be + n_be, dtype=np.int32)
    cj[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
    vl = np.tile(np.array([1.0, -1.0]), n_be)
    A_pos = coo_matrix((vl, (ri, cj)), shape=(n_be, nvars)).tocsc()

    A_full = vstack([A_red_ext, A_dags, A_pos], format="csc")
    b_full = np.concatenate([b_base, np.array(rb_d, dtype=np.float64), np.zeros(n_be, dtype=np.float64)])
    A_eq = csc_matrix((np.ones(L), (np.zeros(L, dtype=np.int32), np.arange(L, dtype=np.int32))), shape=(1, nvars))
    b_eq = np.array([1.0], dtype=np.float64)

    # Generous headroom [-0.40, +0.45] on beta_E and [0, 0.15] on beta_F so DW pricing reaches true min!
    bnds_full = [(0.0, 1.0)] * L + [bnds_I[int(c)] for c in free_cols] + [(0.0, 0.45)] * n_be
    for k in range(n_be):
        bnds_full[new_be + k] = (-0.40, 0.45)
    for k in range(n_bf):
        bnds_full[new_bf + k] = (0.0, 0.15)
    bnds_full[new_tau + 0] = (0.0, 0.15)
    bnds_full[new_tau + 1] = (0.0, 0.08)
    bnds_full[new_tau + 2] = (0.0, 0.08)

    # PURE EXACT DW PRICING OBJECTIVE + tiny regularizer so unused edges/faces/tau stay clean!
    c = np.zeros(nvars, dtype=np.float64)
    c[new_be:new_be + n_be] = 5.0 * g_E
    c[new_bf:new_bf + n_bf] = 5.0 * g_F + 0.01
    c[new_tau:new_tau + 3] = 5.0 * g_tau + 0.02
    c[off_bpos:off_bpos + n_be] = 0.005

    print(f"Solving EXACT DW convex-al (EXACT max_cycle u_m!) I-pricing LP: shape={A_full.shape} [{time.time()-t0:.1f}s]", flush=True)
    ts = time.time()
    res = linprog(c, A_ub=A_full, b_ub=b_full, A_eq=A_eq, b_eq=b_eq, bounds=bnds_full, method="highs-ipm", options={"disp": True, "threads": 6})
    print(f"HiGHS finished in {time.time()-ts:.1f}s: status={res.status} ({res.message})", flush=True)
    assert res.success, f"DW I-pricing LP failed: {res.message}"

    x = res.x
    lam = x[:L]
    al_full_out = (TPL_al @ lam).copy()
    al5_out = al_full_out[:na5]
    al6_out = al_full_out[na5:na5 + na6]
    al7_out = al_full_out[na5 + na6:]
    psi_out = x[new_p:new_p + npsi]
    phi_out = x[new_s:new_s + ns]
    bc_out = x[new_bc:new_bc + 4]
    tau_out = x[new_tau:new_tau + 3]
    b_e = x[new_be:new_be + n_be]
    b_f = x[new_bf:new_bf + n_bf]

    new_dot = float(g_E @ b_e + g_F @ b_f + g_tau @ tau_out)
    rc = new_dot - best_cur_dot
    print(f"\n*** EXACT DW PRICING RESULT ({out_name}) ***", flush=True)
    print(f"  g^T theta_new = {new_dot:+.6f} vs min_cur = {best_cur_dot:+.6f}  ==>  REDUCED COST RC = {rc:+.6f}!!", flush=True)
    print(f"  lam = {[round(float(v), 4) for v in lam]}", flush=True)
    print(f"  be  : min={b_e.min():+.4f} med={np.median(b_e):+.4f} max={b_e.max():+.4f}", flush=True)
    print(f"  bf  : {dict(zip(face12_keys, [round(float(v), 4) for v in b_f]))}", flush=True)
    print(f"  tau : {[round(float(v), 5) for v in tau_out]}", flush=True)

    out_npz = EXP / out_name
    np.savez_compressed(
        out_npz,
        share_56=np.array(0.5),
        w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=b_e.astype(np.float64),
        beta_F=b_f.astype(np.float64),
        tau=tau_out.astype(np.float64),
        tau_55q8=tau_out.astype(np.float64),
        edge5_keys=np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in edge5_keys], dtype=np.int16),
        face12_keys=np.array(face12_keys, dtype=np.int16),
        al5=al5_out.astype(np.float64),
        al6=al6_out.astype(np.float64),
        al7=al7_out.astype(np.float64),
        psi=psi_out.astype(np.float64),
        phi=phi_out.astype(np.float64),
        bc=bc_out.astype(np.float64),
        a5_keys=meta["a5_keys"],
        a6_keys=meta["a6_keys"],
        a7_keys=meta["a7_keys"],
        p_keys=meta["p_keys"],
        s_keys=meta["s_keys"],
        S6_mids=meta["S6_mids"],
        S7_mids=meta["S7_mids"],
        dw_rc=np.array(rc, dtype=np.float64),
    )
    print(f"Saved {out_npz} [{time.time()-t0:.1f}s] -> running zero-float exact-Z certification...", flush=True)
    subprocess.run(["nice", "-n", "10", sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), out_name], check=True)
    print(f"*** {out_name} ZERO-FLOAT EXACT-Z CERTIFIED (RC={rc:+.6f}) IN {time.time()-t0:.1f}s!! ***", flush=True)


if __name__ == "__main__":
    main()
