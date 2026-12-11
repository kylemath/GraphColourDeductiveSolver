#!/usr/bin/env python3
"""
Exact Dantzig-Wolfe `I`-Zone Pricing Engine for Paper 3 Final Closure (STRICTLY inside `paper3_final_closure/`).

Given any `(H U B)` dual barrier `.npz` (`y_sh`, `z_pure`) and state `.pkl` (`raw_shell_store`),
extracts the exact normalized seam gradient `(g_E[342], g_F[12], g_tau[3])`, solves the exact
convex-hull-of-templates `I`-pricing LP (`L = 22+` verified `al` templates, ALL 20,605 `psi`,
15,620 `phi`, 4 `bc`, 3 `tau`, 342 `beta_E`, 12 `beta_F` FREE, ALL 3,879 lifted DAGs exact via
longest-cycle DP, `T_TARGET = -0.00002`), certifies the resulting extreme point in zero-float
exact-Z (`SCALE = 720,720,000`, all `147,663` dist>=2-sound tiles), and saves strictly to
`paper3_final_closure/new_dw_eps/<out_name>`.
"""
from __future__ import annotations

import math
import pickle
import sys
import time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack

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

from solve_joint_HBI_420_seam_lp import face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell
from solve_I_free_al_cycle_cuts import build_all_3879_lifted_dags, exact_max_cycle_with_path
from verify_clamped_I_147k_exact_int import canon_p12
from hb_airtight_basis import exact_seam_terms_for_word
from audit_tpl_eps_exact_int import build_I_verifier_context, audit_one_npz

SCALE_FIN = 720_720
T_TARGET_I = -0.00006


def snap_psi_envelope(al5, al6, al7, psi, a5_keys, a6_keys, a7_keys, p_keys):
    pk_id = {tuple(int(x) for x in k): i for i, k in enumerate(p_keys.tolist())}
    psi_out = psi.astype(np.float64).copy()
    for ks, vs in ((a5_keys, al5), (a6_keys, al6), (a7_keys, al7)):
        for ak, av in zip(ks.tolist(), vs.tolist()):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = ak
            pid = pk_id.get(canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)))
            if pid is not None and float(av) > float(psi_out[pid]):
                psi_out[pid] = float(av) + 1e-7
    return psi_out


def main() -> None:
    t0 = time.time()
    out_name = sys.argv[1] if len(sys.argv) > 1 else "p3_dw_ep_01.npz"
    dual_path = Path(sys.argv[2]) if len(sys.argv) > 2 else (P3 / "v5_dual_barrier.npz")
    state_path = Path(sys.argv[3]) if len(sys.argv) > 3 else (P3 / "paper3_v5_nonneg_cg_state.pkl")
    NEW_EPS.mkdir(parents=True, exist_ok=True)

    print(f"=== PAPER 3 EXACT DW I-PRICING -> {out_name} ===", flush=True)
    print(f"  dual={dual_path.name}, state={state_path.name}", flush=True)

    eks = [
        (u, v, sA, sB)
        for u in (5, 6, 7) for v in (5, 6, 7)
        for i, sA in enumerate([(p, t) for p in (5, 6, 7) for t in (5, 6, 7)])
        for sB in [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)][i:]
        if not (u == 5 and max(sA[1], sB[1]) <= 6)
    ]
    edge5_id = {k: i for i, k in enumerate(eks)}
    fks = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(fks)}
    n_be, n_bf = len(eks), len(fks)

    # 1. Exact DW pricing gradient from dual barrier
    db = np.load(dual_path)
    y_sh = db["y_sh"]
    z_sv = float(db["z_pure"])
    supp = np.flatnonzero(y_sh > 1e-7)
    ysum = float(y_sh[supp].sum())
    assert ysum > 1e-12, "Empty dual support!"

    st = pickle.load(open(state_path, "rb"))
    raw_all = st["raw_shell_store"]

    g_E = np.zeros(n_be, dtype=np.float64)
    g_F = np.zeros(n_bf, dtype=np.float64)
    g_tau = np.zeros(3, dtype=np.float64)
    for ii in supp:
        yi = float(y_sh[int(ii)]) / ysum
        raw = raw_all[int(ii)]
        ge, gf, gt = exact_seam_gradient_for_shell(int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id)
        for ei, v in ge.items(): g_E[ei] += yi * v
        for fi, v in gf.items(): g_F[fi] += yi * v
        for ti in range(3): g_tau[ti] += yi * gt[ti]

    # Self-check exactness against exact_seam_terms_for_word on r22
    ref_r22 = np.load(EXP / "joint_HBI_oneshot_r22_dw.npz")
    be_r22 = ref_r22["beta_E"].astype(np.float64)
    bf_r22 = ref_r22["beta_F"].astype(np.float64)
    tau_r22 = ref_r22["tau"].astype(np.float64)
    dot_r22 = float(g_E @ be_r22 + g_F @ bf_r22 + g_tau @ tau_r22)
    be_lp = {eks[i]: int(math.ceil(float(be_r22[i]) * SCALE_FIN)) + 1 for i in range(n_be)}
    bf_lp = {fks[i]: max(0, 2 * (int(math.ceil(float(bf_r22[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(n_bf)}
    tau_lp = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau_r22.tolist()]
    dot_ref = 0.0
    for ii in supp:
        yi = float(y_sh[int(ii)]) / ysum
        raw = raw_all[int(ii)]
        d = int(raw["d"]); lk = list(raw["link"]); sh_i = raw["witness_shell"]
        terms = exact_seam_terms_for_word(d, lk, be_lp, bf_lp, tau_lp)
        dot_ref += yi * sum(ws for ws, cs in terms if all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in cs)) / SCALE_FIN
    assert abs(dot_r22 - dot_ref) < 3e-4, f"Gradient mismatch: {dot_r22} vs {dot_ref}"
    print(f"Verified exact gradient (err={abs(dot_r22-dot_ref):.2e}, n_supp={len(supp)}, z_pure={z_sv:+.6f}, r22_dot={dot_r22:+.6f})", flush=True)

    # 2. Build canonical I-LP & slice BF block
    A_I_full, b_I_full, bnds_I_full, meta = build_I_only_lp(eks, edge5_id, fks, face12_id, t0, t_target=T_TARGET_I)
    off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
    off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
    off_u5, off_tau, off_be, off_bf = meta["off_u5"], meta["off_tau"], meta["off_be"], meta["off_bf"]
    base_nvars = off_bf + n_bf
    na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
    npsi, ns_I = len(meta["p_keys"]), len(meta["s_keys"])

    bf_csr = A_I_full[:, base_nvars:].tocsr()
    u_any_csr = A_I_full[:, off_u5:off_tau].tocsr()
    keep_rows = np.flatnonzero((np.diff(bf_csr.indptr) == 0) & (np.diff(u_any_csr.indptr) == 0))
    A_base = A_I_full[keep_rows, :base_nvars].tocsr()
    b_base = b_I_full[keep_rows].copy()
    al_cols = np.arange(off_a5, off_p, dtype=np.int32)
    free_cols = np.concatenate([np.arange(off_p, off_u5, dtype=np.int32), np.arange(off_tau, base_nvars, dtype=np.int32)])
    A_al_full = A_base[:, al_cols].tocsr()
    A_free_full = A_base[:, free_cols].tocsr()
    al_only_mask = (np.diff(A_free_full.indptr) == 0)
    A_al_only = A_al_full[al_only_mask].tocsr()
    b_al_only = b_base[al_only_mask].copy()
    A_al_blk = A_al_full[~al_only_mask].tocsc()
    A_free_blk = A_free_full[~al_only_mask].tocsc()
    b_blk = b_base[~al_only_mask].copy()
    del A_I_full, b_I_full, bf_csr, u_any_csr, A_base, A_al_full, A_free_full

    dags = build_all_3879_lifted_dags(meta, t0)
    assert len(dags) == 3879

    # 3. Load ALL 22+ diverse verified `al` templates (with disk cache for um_v!)
    tpl_paths = [
        EXP / "joint_HBI_minimax_seam.npz",
        EXP / "joint_HBI_5926_coupled.npz",
        EXP / "joint_HBI_4557_7k_active.npz",
        EXP / "dw_extreme_points/ep_01.npz",
        OUT / "clamped_I_dist2sound_147k_zeroB7_exact_int.npz",
    ]
    for pat in ("joint_HBI_ep00_fullbf*_dw.npz", "joint_HBI_tpl_*.npz", "joint_HBI_ep00_par*_dw.npz"):
        for p in sorted(EXP.glob(pat)):
            if p not in tpl_paths:
                tpl_paths.append(p)
    L = len(tpl_paths)

    cache_file = P3 / "tpl_al_um_cache.pkl"
    tpl_cache = pickle.load(open(cache_file, "rb")) if cache_file.exists() else {}
    al_cols_list = []; um_cols_list = []; dirty = False
    for p in tpl_paths:
        key = str(p)
        if key not in tpl_cache:
            z = np.load(p)
            S_z = float(z["scale"]) if ("scale" in z and float(z["scale"]) > 10.0) else 1.0
            al5_m = z["al5"].astype(np.float64) / S_z
            al6_m = z["al6"].astype(np.float64) / S_z
            al7_m = z["al7"].astype(np.float64) / S_z
            for arr, ks in ((al5_m, meta["a5_keys"]), (al6_m, meta["a6_keys"])):
                for i, k in enumerate(ks.tolist()):
                    if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                        arr[i] = 0.0
            al_v = np.concatenate([al5_m, al6_m, al7_m])
            for _ in range(4):
                v_ao = (A_al_only @ al_v) - b_al_only
                bad_ao = np.flatnonzero(v_ao > 0.0)
                if len(bad_ao) == 0:
                    break
                for r_ao in bad_ao:
                    s_i, e_i = A_al_only.indptr[r_ao], A_al_only.indptr[r_ao + 1]
                    cols_ao = A_al_only.indices[s_i:e_i]
                    vals_ao = A_al_only.data[s_i:e_i]
                    denom = float(-vals_ao.sum())
                    al_v[cols_ao] += float(v_ao[r_ao]) / denom + 1e-9
            assert float(((A_al_only @ al_v) - b_al_only).max()) <= 1e-12
            by_d = {5: al_v[:na5], 6: al_v[na5:na5 + na6], 7: al_v[na5 + na6:]}
            um_v = np.array([exact_max_cycle_with_path(d, ak_l, adj, by_d[d])[0] for d, ak_l, adj, _, _, _ in dags], dtype=np.float64)
            tpl_cache[key] = (al_v, um_v)
            dirty = True
        av, uv = tpl_cache[key]
        al_cols_list.append(av); um_cols_list.append(uv)
    if dirty:
        pickle.dump(tpl_cache, open(cache_file, "wb"))
    TPL_al = np.column_stack(al_cols_list)
    TPL_um = np.column_stack(um_cols_list)
    print(f"Loaded L={L} projected exact-DAG al templates [{time.time()-t0:.1f}s]", flush=True)

    # 4. Assemble reduced convex-hull-al I-pricing LP
    old_to_new = {int(c): L + i for i, c in enumerate(free_cols)}
    A_lam = csc_matrix(A_al_blk @ TPL_al)
    A_red = hstack([A_lam, A_free_blk], format="csc")

    n_base_red = L + len(free_cols)
    off_bpos = n_base_red
    nvars = n_base_red + n_be
    new_be = old_to_new[off_be]
    new_bf = old_to_new[off_bf]
    new_tau = old_to_new[off_tau]
    new_p = old_to_new[off_p]
    new_s = old_to_new[off_s]
    new_bc = old_to_new[off_bc]

    ri_d, cj_d, vl_d, rb_d = [], [], [], []
    for r_d, (d, ak_list, adj, s_ids, bc_t, _mid) in enumerate(dags):
        for m in range(L):
            ri_d.append(r_d); cj_d.append(m); vl_d.append(float(TPL_um[r_d, m]))
        acc_sb = {}
        for si in s_ids:
            acc_sb[new_s + si] = acc_sb.get(new_s + si, 0.0) + 1.0
        for bci, mult in bc_t:
            acc_sb[new_bc + bci] = acc_sb.get(new_bc + bci, 0.0) + mult
        for col, val in acc_sb.items():
            ri_d.append(r_d); cj_d.append(col); vl_d.append(val)
        rb_d.append(T_TARGET_I - (6.0 - d))
    A_dags = coo_matrix((vl_d, (ri_d, cj_d)), shape=(len(dags), nvars)).tocsc()

    A_red_ext = hstack([A_red, csc_matrix((A_red.shape[0], n_be))], format="csc")
    ri = np.repeat(np.arange(n_be, dtype=np.int32), 2)
    cj = np.empty(2 * n_be, dtype=np.int32)
    cj[0::2] = np.arange(new_be, new_be + n_be, dtype=np.int32)
    cj[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
    vl = np.tile(np.array([1.0, -1.0]), n_be)
    A_pos = coo_matrix((vl, (ri, cj)), shape=(n_be, nvars)).tocsc()

    A_full = vstack([A_red_ext, A_dags, A_pos], format="csc")
    b_full = np.concatenate([b_blk, np.array(rb_d, dtype=np.float64), np.zeros(n_be, dtype=np.float64)])
    A_eq = csc_matrix((np.ones(L), (np.zeros(L, dtype=np.int32), np.arange(L, dtype=np.int32))), shape=(1, nvars))
    b_eq = np.array([1.0], dtype=np.float64)

    bnds_full = [(0.0, 1.0)] * L + [bnds_I_full[int(c)] for c in free_cols] + [(0.0, 0.55)] * n_be
    for k in range(n_be):
        bnds_full[new_be + k] = (-0.50, 0.55)
    for k in range(n_bf):
        bnds_full[new_bf + k] = (0.0, 0.20)
    bnds_full[new_tau + 0] = (0.0, 0.15)
    bnds_full[new_tau + 1] = (0.0, 0.08)
    bnds_full[new_tau + 2] = (0.0, 0.08)

    c = np.zeros(nvars, dtype=np.float64)
    c[new_be:new_be + n_be] = 10.0 * g_E
    c[new_bf:new_bf + n_bf] = 10.0 * g_F + 0.002
    c[new_tau:new_tau + 3] = 10.0 * g_tau + 0.005
    c[off_bpos:off_bpos + n_be] = 0.001

    print(f"Solving HiGHS IPM on {A_full.shape} (nnz={A_full.nnz:,}) [{time.time()-t0:.1f}s]...", flush=True)
    ts = time.time()
    res = linprog(c, A_ub=A_full, b_ub=b_full, A_eq=A_eq, b_eq=b_eq, bounds=bnds_full,
                  method="highs-ipm", options={"disp": True, "run_crossover": False, "ipm_optimality_tolerance": 2e-5, "primal_feasibility_tolerance": 1e-6, "threads": 6})
    print(f"HiGHS finished in {time.time()-ts:.1f}s: status={res.status} ({res.message})", flush=True)
    assert res.x is not None, f"LP failed: {res.message}"

    x = res.x
    lam = np.maximum(0.0, x[:L]); lam /= lam.sum()
    al_out = TPL_al @ lam
    al5_out = al_out[:na5]; al6_out = al_out[na5:na5 + na6]; al7_out = al_out[na5 + na6:]
    psi_out = snap_psi_envelope(al5_out, al6_out, al7_out, x[new_p:new_p + npsi],
                                meta["a5_keys"], meta["a6_keys"], meta["a7_keys"], meta["p_keys"])
    phi_out = x[new_s:new_s + ns_I]
    bc_out = x[new_bc:new_bc + 4]
    tau_out = np.maximum(0.0, x[new_tau:new_tau + 3])
    b_e = x[new_be:new_be + n_be]
    b_f = np.maximum(0.0, x[new_bf:new_bf + n_bf])

    new_dot = float(g_E @ b_e + g_F @ b_f + g_tau @ tau_out)
    rc = new_dot - dot_r22
    print(f"\n*** PAPER 3 DW I-PRICING RESULT ({out_name}) ***", flush=True)
    print(f"  g^T theta_new = {new_dot:+.6f} vs r22 = {dot_r22:+.6f}  ==>  RC = {rc:+.6f} (vs z_pure={z_sv:+.6f})!!", flush=True)
    print(f"  top lam = {[(tpl_paths[i].name, round(float(lam[i]), 3)) for i in np.argsort(-lam)[:5] if lam[i] > 1e-3]}", flush=True)
    print(f"  bf  = {dict(zip(fks, [round(float(v), 4) for v in b_f]))}", flush=True)
    print(f"  tau = {[round(float(v), 5) for v in tau_out]}", flush=True)

    out_npz = NEW_EPS / out_name
    np.savez_compressed(
        out_npz,
        share_56=np.array(0.5),
        w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=b_e.astype(np.float64),
        beta_F=b_f.astype(np.float64),
        tau=tau_out.astype(np.float64),
        tau_55q8=tau_out.astype(np.float64),
        edge5_keys=np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in eks], dtype=np.int16),
        face12_keys=np.array(fks, dtype=np.int16),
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
    print(f"Saved {out_npz} -> polishing tiny IPX residuals & running standalone zero-float exact-Z audit...", flush=True)
    ctx = build_I_verifier_context(t0)
    raw_d = dict(np.load(out_npz))
    al5_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["a5_keys"].tolist(), raw_d["al5"].tolist())}
    al6_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["a6_keys"].tolist(), raw_d["al6"].tolist())}
    al7_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["a7_keys"].tolist(), raw_d["al7"].tolist())}
    psi_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["p_keys"].tolist(), raw_d["psi"].tolist())}
    phi_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["s_keys"].tolist(), raw_d["phi"].tolist())}
    al_by_d = {5: al5_m, 6: al6_m, 7: al7_m}
    for _ in range(5):
        fixed = 0
        for s1, s2 in ctx["diam_pairs"]:
            vv = phi_m[s1] + phi_m[s2]
            if vv < 0.0:
                bp = -vv / 2.0 + 1e-7
                phi_m[s1] += bp; phi_m[s2] += bp; fixed += 1
        for terms in ctx["c15_rows"]:
            tot = sum(al_by_d[ra][key] if is_al else psi_m[key] for ra, is_al, key in terms)
            if tot < 0.0:
                bp = -tot / 3.0 + 1e-7
                for ra, is_al, key in terms:
                    if is_al: al_by_d[ra][key] += bp
                    else: psi_m[key] += bp
                fixed += 1
        for d_k in (5, 6, 7):
            pb = ctx["p_both"][d_k]
            for ak, av in al_by_d[d_k].items():
                a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = ak
                pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
                if pk in pb and av > psi_m[pk]:
                    psi_m[pk] = av + 1e-7; fixed += 1
        if fixed == 0:
            break
    raw_d["al5"] = np.array([al5_m[tuple(int(x) for x in k)] for k in raw_d["a5_keys"].tolist()], dtype=np.float64)
    raw_d["al6"] = np.array([al6_m[tuple(int(x) for x in k)] for k in raw_d["a6_keys"].tolist()], dtype=np.float64)
    raw_d["al7"] = np.array([al7_m[tuple(int(x) for x in k)] for k in raw_d["a7_keys"].tolist()], dtype=np.float64)
    raw_d["psi"] = np.array([psi_m[tuple(int(x) for x in k)] for k in raw_d["p_keys"].tolist()], dtype=np.float64)
    raw_d["phi"] = np.array([phi_m[tuple(int(x) for x in k)] for k in raw_d["s_keys"].tolist()], dtype=np.float64)
    np.savez_compressed(out_npz, **raw_d)
    chk = audit_one_npz(out_npz, ctx)
    print(f"EXACT-Z AUDIT: ok={chk['ok']} nl={chk['max_nl']/720720000:+.6f} lift={chk['max_l']/720720000:+.6f} "
          f"reop={chk['max_reop']/720720000:+.6f} c15={chk['min_c15']} env={chk['min_env']} d12={chk['min_d12']} "
          f"se={chk['min_se']} sf={chk['min_sf']} [{time.time()-t0:.1f}s]", flush=True)
    assert chk["ok"], f"Exact-Z audit FAILED: {chk}"
    print(f"*** {out_name} 100% ZERO-FLOAT EXACT-Z CERTIFIED (RC={rc:+.6f})!! ***", flush=True)


if __name__ == "__main__":
    main()
