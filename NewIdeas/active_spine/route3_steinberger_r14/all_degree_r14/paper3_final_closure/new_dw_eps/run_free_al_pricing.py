#!/usr/bin/env python3
"""
Exact Full-54,741-Free-`al` Dantzig-Wolfe `I`-Zone Pricing Engine for Paper 3 (Track A).

Modeled directly on `all_degree_r14/experiments/solve_I_free_pricing_42k.py` with:
  - ALL 54,741 `al` variables (`al5`, `al6`, `al7`) 100% free (no convex-hull template restriction),
  - ALL 20,605 `psi`, 15,620 `phi`, 4 `bc`, 3 `tau`, 342 `beta_E`, 12 `beta_F` free,
  - `snap_psi_envelope` + IPX residual polishing (`diam_pairs`, `c15_rows`, `p_both`, `se`, `sf`),
  - Atomic staging strictly inside `new_dw_eps/staging/*.tmp.npz`,
  - Exact zero-float `SCALE = 720,720,000` certification (`audit_tpl_eps_exact_int.audit_one_npz`)
    across all 147,663 `dist >= 2`-sound `I`-tiles BEFORE atomic `os.replace()` to
    `new_dw_eps/trackA_dw_<tag>.npz`.

Usage:
  python3 run_free_al_pricing.py --targets v5 v4 42k 56k 57k
  python3 run_free_al_pricing.py --targets v8
  python3 run_free_al_pricing.py --custom <tag> <dual_npz> [state_pkl]
"""
from __future__ import annotations

import argparse
import json
import math
import os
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
STAGING = NEW_EPS / "staging"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

from solve_joint_HBI_420_seam_lp import face_type_key, edge5_key_from_s10
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell
from verify_clamped_I_147k_exact_int import canon_p12
from hb_airtight_basis import exact_seam_terms_for_word
from audit_tpl_eps_exact_int import build_I_verifier_context, audit_one_npz, SCALE as SCALE_I, SCALE_HB as SCALE_FIN
from phase11_strict_closure_lp import E_BC, REV_E_BC
from solve_clamped_I_fixed_t_seam import phi_rsst8
from step2s_dw_sparse_cg_close_HB import load_tightened_eps

VETTED_TPL_NAMES = [
    "joint_HBI_tpl_free_trueg12_box35.npz",
    "joint_HBI_tpl_free_unifF_box35.npz",
    "joint_HBI_tpl_free_all12_tau2_box55.npz",
    "joint_HBI_tpl_free_56kF_box35.npz",
    "joint_HBI_tpl_free42k_box15.npz",
    "joint_HBI_tpl_free3sh_box35.npz",
]


def build_seam_keys():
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
    return eks, edge5_id, fks, face12_id


def load_baseline_39_eps(eks: list, fks: list) -> list[dict]:
    """Load exact M=39 baseline EPs matching `solve_paper3_v8_zero_gap_5g_dw.py`."""
    _, _, _, ep_data_all = load_tightened_eps()
    base_keep = {"joint_HBI_minimax_seam.npz", "joint_HBI_5926_coupled.npz", "joint_HBI_4557_7k_active.npz", "ep_01.npz"}
    ep_data = []
    seen = set()
    for ep in ep_data_all:
        if ep["name"] in base_keep or ("fullbf" in ep["name"]) or ("oneshot_r" in ep["name"]):
            ep_rec = dict(ep)
            ep_rec["path"] = str(ep["path"]) if "path" in ep else str(EXP / ep["name"])
            ep_data.append(ep_rec)
            seen.add(ep["name"])
    for name in VETTED_TPL_NAMES:
        p = EXP / name
        if p.exists() and name not in seen:
            z = np.load(p)
            tau = z["tau"].astype(np.float64) if "tau" in z else z["tau_55q8"].astype(np.float64)
            ep_data.append({
                "name": name, "path": str(p),
                "be": z["beta_E"].astype(np.float64),
                "bf": z["beta_F"].astype(np.float64),
                "tau": tau,
            })
            seen.add(name)
    ep01 = NEW_EPS / "p3_dw_ep_01.npz"
    if ep01.exists() and ep01.name not in seen:
        z = np.load(ep01)
        tau = z["tau"].astype(np.float64) if "tau" in z else z["tau_55q8"].astype(np.float64)
        ep_data.append({
            "name": ep01.name, "path": str(ep01),
            "be": z["beta_E"].astype(np.float64),
            "bf": z["beta_F"].astype(np.float64),
            "tau": tau,
        })
        seen.add(ep01.name)
    return ep_data


def extract_gradient(dual_path: Path, state_path: Path | None, eks: list, edge5_id: dict, fks: list, face12_id: dict):
    db = np.load(dual_path)
    keys = set(db.files)
    if "y_sh" in keys and state_path is not None:
        y_sh = db["y_sh"].astype(np.float64)
        z_pure = float(db["z_pure"]) if "z_pure" in keys else float("nan")
        supp = np.flatnonzero(y_sh > 1e-7)
        ysum = float(y_sh[supp].sum())
        assert ysum > 1e-12, f"Empty dual support in {dual_path}"
        with open(state_path, "rb") as f:
            raw_all = pickle.load(f)["raw_shell_store"]
        g_E = np.zeros(len(eks), dtype=np.float64)
        g_F = np.zeros(len(fks), dtype=np.float64)
        g_tau = np.zeros(3, dtype=np.float64)
        for ii in supp:
            yi = float(y_sh[int(ii)]) / ysum
            raw = raw_all[int(ii)]
            ge, gf, gt = exact_seam_gradient_for_shell(
                int(raw["d"]), list(raw["link"]), raw["witness_shell"], edge5_id, face12_id
            )
            for ei, v in ge.items():
                g_E[ei] += yi * v
            for fi, v in gf.items():
                g_F[fi] += yi * v
            for ti in range(3):
                g_tau[ti] += yi * gt[ti]

        # Self-check gradient exactness against exact_seam_terms_for_word
        ref_r22 = np.load(EXP / "joint_HBI_oneshot_r22_dw.npz")
        be_r22 = ref_r22["beta_E"].astype(np.float64)
        bf_r22 = ref_r22["beta_F"].astype(np.float64)
        tau_r22 = ref_r22["tau"].astype(np.float64)
        dot_r22 = float(g_E @ be_r22 + g_F @ bf_r22 + g_tau @ tau_r22)
        be_lp = {eks[i]: int(math.ceil(float(be_r22[i]) * SCALE_FIN)) + 1 for i in range(len(eks))}
        bf_lp = {fks[i]: max(0, 2 * (int(math.ceil(float(bf_r22[i]) * SCALE_FIN / 2.0)) + 1)) for i in range(len(fks))}
        tau_lp = [max(0, int(math.ceil(float(v) * SCALE_FIN)) + 1) for v in tau_r22.tolist()]
        dot_ref = 0.0
        for ii in supp:
            yi = float(y_sh[int(ii)]) / ysum
            raw = raw_all[int(ii)]
            terms = exact_seam_terms_for_word(int(raw["d"]), list(raw["link"]), be_lp, bf_lp, tau_lp)
            dot_ref += yi * sum(
                ws for ws, cs in terms if all(lo <= raw["witness_shell"].get(vc, 9) <= hi for vc, (lo, hi) in cs)
            ) / SCALE_FIN
        err = abs(dot_r22 - dot_ref)
        assert err < 3e-4, f"Gradient self-check mismatch on {dual_path.name}: {dot_r22} vs {dot_ref}"
        return g_E, g_F, g_tau, {"z_pure": z_pure, "n_supp": int(len(supp)), "grad_err": err}
    elif "g_E" in keys:
        return (
            db["g_E"].astype(np.float64),
            db["g_F"].astype(np.float64),
            db["g_tau"].astype(np.float64),
            {"z_pure": float("nan"), "n_supp": int(len(db["y_sh"])) if "y_sh" in keys else -1, "grad_err": 0.0},
        )
    elif "gE" in keys:
        return (
            db["gE"].astype(np.float64),
            db["gF"].astype(np.float64),
            db["gT"].astype(np.float64),
            {"z_pure": float(db["z_pure"]) if "z_pure" in keys else float("nan"), "n_supp": -1, "grad_err": 0.0},
        )
    else:
        raise ValueError(f"Unrecognized dual barrier schema in {dual_path}: {list(keys)}")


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


def polish_ipx_residuals(raw_d: dict, ctx: dict, eks: list, fks: list) -> dict:
    """Polish tiny IPX feasibility residuals cleanly without inflating (beta_E, beta_F, tau)."""
    al5_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["a5_keys"].tolist(), raw_d["al5"].tolist())}
    al6_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["a6_keys"].tolist(), raw_d["al6"].tolist())}
    al7_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["a7_keys"].tolist(), raw_d["al7"].tolist())}
    psi_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["p_keys"].tolist(), raw_d["psi"].tolist())}
    phi_m = {tuple(int(x) for x in k): float(v) for k, v in zip(raw_d["s_keys"].tolist(), raw_d["phi"].tolist())}
    bc_v = [float(v) for v in raw_d["bc"].tolist()]
    al_by_d = {5: al5_m, 6: al6_m, 7: al7_m}

    # Clamp B_F7 entries (k[0] in (5,6) and (k[1]==7 or k[2]==7)) >= 0
    for mp in (al5_m, al6_m, psi_m):
        for k in list(mp.keys()):
            if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and mp[k] < 0.0:
                mp[k] = 0.0
    # Clamp any face with face_type_key is None >= 0
    for mp in (al5_m, al6_m, al7_m, psi_m):
        for k in list(mp.keys()):
            if face_type_key(k[0], k[1], k[2]) is None and mp[k] < 0.0:
                mp[k] = 0.0

    # Prepare integer-consistent seam upper bounds for phi/al/psi checks
    be_vals = raw_d["beta_E"].tolist()
    bf_vals = raw_d["beta_F"].tolist()
    be_ceil = {eks[i]: (int(math.ceil(float(be_vals[i]) * SCALE_FIN)) + 1) / float(SCALE_FIN) for i in range(len(eks))}
    bf_ceil = {fks[i]: max(0, 2 * (int(math.ceil(float(bf_vals[i]) * SCALE_FIN / 2.0)) + 1)) / float(SCALE_FIN) for i in range(len(fks))}

    for _ in range(8):
        fixed = 0
        # 1. Seam edge & bc seam checks (raise phi only if needed)
        for sk in list(phi_m.keys()):
            if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
                continue
            ek = edge5_key_from_s10(sk)
            req = phi_rsst8(sk) - be_ceil[ek]
            if phi_m[sk] < req:
                phi_m[sk] = req + 1e-7
                fixed += 1
            for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
                e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                       s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
                if e10 in E_BC:
                    for bci in (0, 1):
                        if phi_m[sk] + bc_v[bci] < req:
                            phi_m[sk] = req - bc_v[bci] + 1e-7
                            fixed += 1
                    break
                if e10 in REV_E_BC:
                    for bci in (2, 3):
                        if phi_m[sk] + bc_v[bci] < req:
                            phi_m[sk] = req - bc_v[bci] + 1e-7
                            fixed += 1
                    break

        # 2. Seam face check (al/psi >= -bf_ceil)
        for mp in (al5_m, al6_m, al7_m, psi_m):
            for k, v in list(mp.items()):
                fk = face_type_key(k[0], k[1], k[2])
                if fk is not None:
                    req = -bf_ceil[fk]
                    if v < req:
                        mp[k] = req + 1e-7
                        fixed += 1

        # 3. E_BC checks
        for i1, i2 in ((0, 3), (1, 2), (1, 3)):
            vv = bc_v[i1] + bc_v[i2]
            if vv < 0.0:
                bp = -vv / 2.0 + 1e-7
                bc_v[i1] += bp
                bc_v[i2] += bp
                fixed += 1

        # 4. Diamond pairs
        for s1, s2 in ctx["diam_pairs"]:
            vv = phi_m[s1] + phi_m[s2]
            if vv < 0.0:
                bp = -vv / 2.0 + 1e-7
                phi_m[s1] += bp
                phi_m[s2] += bp
                fixed += 1

        # 5. c15 crown inequalities
        for terms in ctx["c15_rows"]:
            tot = sum(al_by_d[ra][key] if is_al else psi_m[key] for ra, is_al, key in terms)
            if tot < 0.0:
                bp = -tot / 3.0 + 1e-7
                for ra, is_al, key in terms:
                    if is_al:
                        al_by_d[ra][key] += bp
                    else:
                        psi_m[key] += bp
                fixed += 1

        # 6. psi >= al envelope
        for d_k in (5, 6, 7):
            pb = ctx["p_both"][d_k]
            for ak, av in al_by_d[d_k].items():
                a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = ak
                pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
                if pk in pb and av > psi_m[pk]:
                    psi_m[pk] = av + 1e-7
                    fixed += 1

        if fixed == 0:
            break

    raw_d["al5"] = np.array([al5_m[tuple(int(x) for x in k)] for k in raw_d["a5_keys"].tolist()], dtype=np.float64)
    raw_d["al6"] = np.array([al6_m[tuple(int(x) for x in k)] for k in raw_d["a6_keys"].tolist()], dtype=np.float64)
    raw_d["al7"] = np.array([al7_m[tuple(int(x) for x in k)] for k in raw_d["a7_keys"].tolist()], dtype=np.float64)
    raw_d["psi"] = np.array([psi_m[tuple(int(x) for x in k)] for k in raw_d["p_keys"].tolist()], dtype=np.float64)
    raw_d["phi"] = np.array([phi_m[tuple(int(x) for x in k)] for k in raw_d["s_keys"].tolist()], dtype=np.float64)
    raw_d["bc"] = np.array(bc_v, dtype=np.float64)
    return raw_d


def solve_one_target(
    tag: str,
    dual_path: Path,
    state_path: Path | None,
    lp_data: tuple,
    ctx: dict,
    eks: list,
    edge5_id: dict,
    fks: list,
    face12_id: dict,
    baseline_eps: list[dict],
    t_target: float,
    box_rad: float,
    threads: int,
    t0: float,
) -> dict:
    A_I_base, b_I_base, bnds_I_base, meta = lp_data
    n_be, n_bf = len(eks), len(fks)
    off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
    off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
    off_u5, off_tau, off_be, off_bf = meta["off_u5"], meta["off_tau"], meta["off_be"], meta["off_bf"]
    base_end = off_bf + n_bf
    nvars_base = meta["nvars"]
    na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
    npsi, ns = len(meta["p_keys"]), len(meta["s_keys"])

    print(f"\n=== FREE-al PRICING [{tag}] dual={dual_path.name} (box={box_rad}, t_target={t_target}) ===", flush=True)
    g_E, g_F, g_tau, ginfo = extract_gradient(dual_path, state_path, eks, edge5_id, fks, face12_id)
    base_dots = [float(g_E @ e["be"] + g_F @ e["bf"] + g_tau @ e["tau"]) for e in baseline_eps]
    best_idx = int(np.argmin(base_dots))
    best_cur_dot = float(base_dots[best_idx])
    best_cur_name = baseline_eps[best_idx]["name"]
    print(
        f"  Gradient ok (z_pure={ginfo['z_pure']:+.6f}, n_supp={ginfo['n_supp']}, err={ginfo['grad_err']:.2e}); "
        f"best of {len(baseline_eps)} EPs = {best_cur_dot:+.6f} ({best_cur_name})",
        flush=True,
    )

    b_I = b_I_base.copy()

    # Add be_pos >= beta_E so regularization doesn't push unused negative beta_E toward -0.50
    nvars = nvars_base + n_be
    off_bpos = nvars_base
    A_ext = hstack([A_I_base, csc_matrix((A_I_base.shape[0], n_be))], format="csc")
    ri = np.repeat(np.arange(n_be, dtype=np.int32), 2)
    cj = np.empty(2 * n_be, dtype=np.int32)
    cj[0::2] = np.arange(off_be, off_be + n_be, dtype=np.int32)
    cj[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
    vl = np.tile(np.array([1.0, -1.0]), n_be)
    A_pos = coo_matrix((vl, (ri, cj)), shape=(n_be, nvars)).tocsc()
    A_full = vstack([A_ext, A_pos], format="csc")
    b_full = np.concatenate([b_I, np.zeros(n_be, dtype=np.float64)])

    bnds = list(bnds_I_base) + [(0.0, 0.55)] * n_be
    if box_rad > 0.0:
        for j in range(off_s):
            lo, _hi = bnds[j]
            if lo is not None and lo < -0.01:
                bnds[j] = (-box_rad, box_rad)
            else:
                bnds[j] = (0.0, box_rad)
    for k in range(n_be):
        bnds[off_be + k] = (-0.50, 0.55)
    for k in range(n_bf):
        bnds[off_bf + k] = (0.0, min(0.20, box_rad) if box_rad > 0.0 else 0.15)
    bnds[off_tau + 0] = (0.0, 0.15)
    bnds[off_tau + 1] = (0.0, 0.08)
    bnds[off_tau + 2] = (0.0, 0.08)
    for j in range(off_u5, off_tau):
        bnds[j] = (-3.5, 3.5)
    for j in range(base_end, nvars_base):
        if bnds[j] == (None, None):
            bnds[j] = (-3.5, 3.5)

    scale_l = max(1.0, float(np.abs(g_E).sum() + np.abs(g_F).sum() + np.abs(g_tau).sum()))
    c = np.zeros(nvars, dtype=np.float64)
    c[off_be:off_be + n_be] = 20.0 * (g_E / scale_l)
    c[off_bf:off_bf + n_bf] = 20.0 * ((g_F / scale_l) + 1e-4)
    c[off_tau:off_tau + 3] = 20.0 * ((g_tau / scale_l) + 2e-4)
    c[off_bpos:off_bpos + n_be] = 1e-3

    opts = {
        "disp": True,
        "ipm_optimality_tolerance": 2e-5,
        "dual_feasibility_tolerance": 1e-4,
        "primal_feasibility_tolerance": 1e-6,
        "run_crossover": False,
        "threads": threads,
    }
    print(f"  Solving HiGHS IPM on {A_full.shape} (nnz={A_full.nnz:,}) [{time.time()-t0:.1f}s]...", flush=True)
    ts = time.time()
    res = linprog(c, A_ub=A_full, b_ub=b_full, bounds=bnds, method="highs-ipm", options=opts)
    dt_lp = time.time() - ts
    print(f"  HiGHS finished in {dt_lp:.1f}s: status={res.status} ({res.message})", flush=True)
    if res.x is None:
        return {"tag": tag, "ok": False, "error": f"HiGHS returned None: {res.message}"}

    x = res.x
    al5_out = x[off_a5:off_a5 + na5].astype(np.float64)
    al6_out = x[off_a6:off_a6 + na6].astype(np.float64)
    al7_out = x[off_a7:off_a7 + na7].astype(np.float64)
    psi_out = snap_psi_envelope(
        al5_out, al6_out, al7_out, x[off_p:off_p + npsi],
        meta["a5_keys"], meta["a6_keys"], meta["a7_keys"], meta["p_keys"]
    )
    phi_out = x[off_s:off_s + ns].astype(np.float64)
    bc_out = x[off_bc:off_bc + 4].astype(np.float64)
    tau_out = np.maximum(0.0, x[off_tau:off_tau + 3].astype(np.float64))
    b_e = x[off_be:off_be + n_be].astype(np.float64)
    b_f = np.maximum(0.0, x[off_bf:off_bf + n_bf].astype(np.float64))

    new_dot = float(g_E @ b_e + g_F @ b_f + g_tau @ tau_out)
    rc = new_dot - best_cur_dot
    print(
        f"  g^T theta_new = {new_dot:+.6f} vs best_39 = {best_cur_dot:+.6f} ({best_cur_name}) "
        f"==> RC = {rc:+.6f}",
        flush=True,
    )

    STAGING.mkdir(parents=True, exist_ok=True)
    tmp_npz = STAGING / f"trackA_dw_{tag}.tmp.npz"
    raw_d = {
        "share_56": np.array(0.5),
        "w_hb": np.zeros(5926, dtype=np.float64),
        "beta_E": b_e,
        "beta_F": b_f,
        "tau": tau_out,
        "tau_55q8": tau_out,
        "edge5_keys": np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in eks], dtype=np.int16),
        "face12_keys": np.array(fks, dtype=np.int16),
        "al5": al5_out,
        "al6": al6_out,
        "al7": al7_out,
        "psi": psi_out,
        "phi": phi_out,
        "bc": bc_out,
        "a5_keys": meta["a5_keys"],
        "a6_keys": meta["a6_keys"],
        "a7_keys": meta["a7_keys"],
        "p_keys": meta["p_keys"],
        "s_keys": meta["s_keys"],
        "S6_mids": meta["S6_mids"],
        "S7_mids": meta["S7_mids"],
        "dw_rc": np.array(rc, dtype=np.float64),
    }
    raw_d = polish_ipx_residuals(raw_d, ctx, eks, fks)
    np.savez_compressed(tmp_npz, **raw_d)

    chk = audit_one_npz(tmp_npz, ctx)
    print(
        f"  EXACT-Z AUDIT [{tag}]: ok={chk['ok']} nl={chk['max_nl']/SCALE_I:+.6f} "
        f"lift={chk['max_l']/SCALE_I:+.6f} reop={chk['max_reop']/SCALE_I:+.6f} "
        f"c15={chk['min_c15']} env={chk['min_env']} d12={chk['min_d12']} "
        f"se={chk['min_se']} bc_se={chk['min_bc_se']} sf={chk['min_sf']} "
        f"b7={chk['min_b7']} ebc={chk['min_ebc']} [{time.time()-t0:.1f}s]",
        flush=True,
    )

    final_name = f"trackA_dw_{tag}.npz"
    final_path = NEW_EPS / final_name
    if chk["ok"]:
        os.replace(tmp_npz, final_path)
        print(f"  *** CERTIFIED & PROMOTED -> {final_path} (RC={rc:+.6f}) ***", flush=True)
    else:
        tmp_npz.unlink(missing_ok=True)
        print(f"  *** CERTIFICATION FAILED for {tag} -> deleted staging file! ***", flush=True)

    return {
        "tag": tag,
        "out_file": str(final_path) if chk["ok"] else None,
        "dual_barrier": str(dual_path),
        "state_pkl": str(state_path) if state_path is not None else None,
        "lp_status": int(res.status),
        "lp_time_s": round(dt_lp, 2),
        "g_dot_new": new_dot,
        "g_dot_best_existing": best_cur_dot,
        "best_existing_ep": best_cur_name,
        "rc_vs_existing": rc,
        "tau": [float(v) for v in tau_out],
        "max_beta_F": float(b_f.max()),
        "max_beta_E": float(b_e.max()),
        "min_beta_E": float(b_e.min()),
        "audit": chk,
    }


def main() -> None:
    t0 = time.time()
    ap = argparse.ArgumentParser()
    ap.add_argument("--targets", nargs="*", default=["v5", "v4", "42k", "56k", "57k"])
    ap.add_argument("--custom", nargs="+", help="<tag> <dual_npz> [state_pkl]")
    ap.add_argument("--t-target", type=float, default=-0.00006)
    ap.add_argument("--box-rad", type=float, default=0.35)
    ap.add_argument("--threads", type=int, default=6)
    args = ap.parse_args()

    NEW_EPS.mkdir(parents=True, exist_ok=True)
    STAGING.mkdir(parents=True, exist_ok=True)

    eks, edge5_id, fks, face12_id = build_seam_keys()
    baseline_eps = load_baseline_39_eps(eks, fks)
    print(f"Loaded {len(baseline_eps)} baseline EPs [{time.time()-t0:.1f}s]", flush=True)

    target_specs: list[tuple[str, Path, Path | None]] = []
    if args.custom:
        if len(args.custom) not in (2, 3):
            raise SystemExit("--custom requires <tag> <dual_npz> [state_pkl]")
        ctag = args.custom[0]
        cdp = Path(args.custom[1])
        csp = Path(args.custom[2]) if len(args.custom) == 3 else None
        target_specs.append((ctag, cdp, csp))
    else:
        builtins = {
            "v5": (P3 / "v5_dual_barrier.npz", P3 / "paper3_v5_nonneg_cg_state.pkl"),
            "v4": (P3 / "v4_dual_barrier.npz", P3 / "paper3_v4_locked8_state.pkl"),
            "42k": (EXP / "barrier_42k_exact_dual.npz", None),
            "56k": (EXP / "barrier_56k_exact_dual.npz", None),
            "57k": (EXP / "barrier_57k_exact_dual.npz", None),
            "v8": (P3 / "diag_alt_solvers/v8_snap_dual_barrier.npz", P3 / "paper3_v8_state.pkl"),
            "v8_live": (P3 / "v8_dual_barrier.npz", P3 / "paper3_v8_state.pkl"),
        }
        for t in args.targets:
            if t not in builtins:
                raise SystemExit(f"Unknown target {t}; choices: {list(builtins.keys())}")
            dp, sp = builtins[t]
            if not dp.exists():
                print(f"[SKIP] Target {t}: dual barrier not found at {dp}", flush=True)
                continue
            target_specs.append((f"{t}_free_al", dp, sp))

    if not target_specs:
        print("No valid targets to run.", flush=True)
        return

    print(f"Building canonical I-only LP (t_target={args.t_target}) & exact-Z context...", flush=True)
    lp_data = build_I_only_lp(eks, edge5_id, fks, face12_id, t0, t_target=args.t_target)
    ctx = build_I_verifier_context(t0)

    results = []
    for tag, dp, sp in target_specs:
        r = solve_one_target(
            tag, dp, sp, lp_data, ctx, eks, edge5_id, fks, face12_id,
            baseline_eps, args.t_target, args.box_rad, args.threads, t0,
        )
        results.append(r)

    summary_path = STAGING / f"free_al_run_{int(time.time())}.json"
    summary_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nFinished {len(results)} free-al pricing runs in {time.time()-t0:.1f}s (log -> {summary_path})", flush=True)


if __name__ == "__main__":
    main()
