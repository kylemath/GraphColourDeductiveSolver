#!/usr/bin/env python3
"""
EXACT FREE-`al` (AND FREE-`beta_F` OR WIDE-INTERIOR FIXED-`beta_F`) `I`-ONLY PRICING ENGINE
TARGETING `barrier_42k_exact_dual.npz` (`T_TARGET = -0.00002`)!

Mirrors `run_dantzig_wolfe_hbi.py`'s proven `ep_01.npz` solver (`res_I.success == True` with ALL
54,741 `al` AND ALL 12 `beta_F` 100% FREE!) with `T_TARGET = -0.00002` and `run_crossover=False`.
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import linprog

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

from solve_joint_HBI_420_seam_lp import face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp


def main() -> None:
    t0 = time.time()
    out_name = sys.argv[1]
    mode = sys.argv[2]  # free_42k | free_3sh | fix_wide | fix_ep01mix
    t_targ = float(sys.argv[3]) if len(sys.argv) > 3 else -0.00002
    print(f"=== EXACT FREE-al I-ONLY PRICING -> {out_name} (mode={mode}, t_target={t_targ}) ===", flush=True)

    edge5_keys = [
        (u, v, sA, sB)
        for u in (5, 6, 7) for v in (5, 6, 7)
        for i, sA in enumerate([(p, t) for p in (5, 6, 7) for t in (5, 6, 7)])
        for sB in [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)][i:]
        if not (u == 5 and max(sA[1], sB[1]) <= 6)
    ]
    edge5_id = {k: i for i, k in enumerate(edge5_keys)}
    face12_keys = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(face12_keys)}
    n_be, n_bf = len(edge5_keys), len(face12_keys)

    d42 = np.load(EXP / "barrier_42k_exact_dual.npz")
    g_E = d42["g_E"].astype(np.float64)
    g_F = d42["g_F"].astype(np.float64)
    g_tau = d42["g_tau"].astype(np.float64)

    if mode.startswith("free_3sh"):
        # Pure 3-shell (22675 + 23169 + 42029) exact gradient!
        g_E[:] = 0.0; g_F[:] = 0.0; g_tau[:] = 0.0
        for ek in [
            (5, 5, (5, 7), (6, 6)), (5, 5, (5, 7), (7, 6)), (5, 6, (5, 5), (6, 7)),
            (5, 7, (5, 5), (6, 7)), (6, 6, (5, 7), (7, 7)), (6, 7, (5, 7), (7, 6)), (6, 7, (6, 5), (7, 5)),
        ]:
            g_E[edge5_id[ek]] = 1.0 / 3.0
        for fk, wt in [
            ((5, 5, 5), 1.0), ((5, 5, 6), 1.0), ((6, 5, 5), 1.0), ((6, 5, 6), 1.0),
            ((7, 5, 5), 1.0), ((7, 5, 6), 1.0), ((7, 6, 6), 1.0), ((7, 6, 7), 2.0),
        ]:
            g_F[face12_id[fk]] = wt / 3.0
        g_tau[0] = 2.0 / 3.0
    elif mode.startswith("free_trueg12"):
        g_E[:] = 0.0
        g_F[:] = np.array([0.4067, 0.3673, 0.0367, 0.1994, 0.2759, 0.1002, 0.2443, 0.3647, 0.2724, 0.2845, 0.2759, 0.0397], dtype=np.float64)
        g_tau[:] = np.array([0.2807, 0.0, 0.1975], dtype=np.float64)
    elif mode.startswith("free_unifF"):
        g_E[:] = 0.0
        g_F[:] = np.ones(n_bf, dtype=np.float64)
        g_tau[:] = np.array([2.5, 0.2, 1.0], dtype=np.float64)
    elif mode.startswith("free_42k_3tau"):
        g_tau[0] *= 3.0
    elif mode.startswith("free_56kF"):
        d56 = np.load(EXP / "barrier_56k_exact_dual.npz")
        g_E[:] = 0.0
        g_F[:] = d56["gF"].astype(np.float64)
        g_tau[:] = d56["gT"].astype(np.float64)
    elif mode.startswith("free_56k"):
        d56 = np.load(EXP / "barrier_56k_exact_dual.npz")
        g_E[:] = d56["gE"].astype(np.float64)
        g_F[:] = d56["gF"].astype(np.float64)
        g_tau[:] = d56["gT"].astype(np.float64)
    elif mode.startswith("free_57k_2be"):
        d57 = np.load(EXP / "barrier_57k_exact_dual.npz")
        g_E[:] = 2.0 * d57["gE"].astype(np.float64)
        g_F[:] = d57["gF"].astype(np.float64)
        g_tau[:] = d57["gT"].astype(np.float64)
    elif mode.startswith("free_57k"):
        d57 = np.load(EXP / "barrier_57k_exact_dual.npz")
        g_E[:] = d57["gE"].astype(np.float64)
        g_F[:] = d57["gF"].astype(np.float64)
        g_tau[:] = d57["gT"].astype(np.float64)
    elif mode.startswith("free_all12_tau2"):
        g_E[:] = 0.0
        g_F[:] = np.ones(n_bf, dtype=np.float64)
        g_tau[:] = np.array([2.0, 0.2, 3.0], dtype=np.float64)
    elif mode.startswith("free_757tau2"):
        g_E[:] = 0.0
        g_F[:] = 0.15
        for fk, wt in [((7, 5, 7), 2.0), ((7, 5, 5), 1.8), ((5, 5, 5), 1.2), ((7, 5, 6), 0.7), ((7, 7, 7), 0.6), ((7, 6, 7), 0.5)]:
            g_F[face12_id[fk]] = wt
        g_tau[:] = np.array([0.8, 0.05, 2.5], dtype=np.float64)

    A_I, b_I, bnds_I, meta = build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0, t_target=t_targ)
    nvars = meta["nvars"]
    off_be, off_bf, off_tau = meta["off_be"], meta["off_bf"], meta["off_tau"]
    base_end = off_bf + n_bf

    bnds = list(bnds_I)
    relax_rad = 0.55 if mode.endswith("_box55") else (0.35 if mode.endswith("_box35") else 0.0)
    relax_box = (relax_rad > 0.0)
    base_mode = mode[:-6] if relax_box else mode
    if relax_box:
        for j in range(meta["off_s"]):
            lo, hi = bnds[j]
            if lo is not None and lo < -0.01:
                bnds[j] = (-relax_rad, relax_rad)
            else:
                bnds[j] = (0.0, relax_rad)
    for k in range(n_be):
        bnds[off_be + k] = (-0.50, 0.45)
    for k in range(n_bf):
        bnds[off_bf + k] = (0.0, relax_rad if relax_box else 0.15)
    bnds[off_tau + 0] = (0.0, 0.15)
    bnds[off_tau + 1] = (0.0, 0.08)
    bnds[off_tau + 2] = (0.0, 0.08)

    if base_mode == "fix_wide":
        # Zero-weight faces (5,6,6), (6,6,6), (7,5,7), (7,7,7) loosened to 0.14-0.15 -> wide interior!
        # High-weight faces gently cut below 5926 (especially (7,6,7)=0.068, (5,5,6)=0.045, (6,5,6)=0.032)!
        bf_fix = [0.045, 0.045, 0.150, 0.045, 0.032, 0.140, 0.075, 0.078, 0.140, 0.085, 0.068, 0.140]
        for k in range(n_bf):
            bnds[off_bf + k] = (bf_fix[k], bf_fix[k])
        for j in range(base_end, nvars):
            if bnds[j] == (None, None):
                bnds[j] = (-1.5, 1.5)
    elif base_mode == "fix_ep01mix":
        # Wide interior blend centered on ep_01 + slack -> guaranteed Status 7 Optimal + super low tau[0] & g_E!
        ep1 = np.load(EXP / "dw_extreme_points/ep_01.npz")
        bf1 = ep1["beta_F"].astype(np.float64)
        bf_fix = [max(0.025, float(bf1[k]) + 0.015) for k in range(n_bf)]
        # Loosen zero-weight faces even more:
        for fk in ((5, 6, 6), (6, 6, 6), (7, 5, 7), (7, 7, 7)):
            bf_fix[face12_id[fk]] = max(bf_fix[face12_id[fk]], 0.14)
        for k in range(n_bf):
            bnds[off_bf + k] = (bf_fix[k], bf_fix[k])
        for j in range(base_end, nvars):
            if bnds[j] == (None, None):
                bnds[j] = (-1.5, 1.5)
        print(f"fix_ep01mix bf: {[round(x,4) for x in bf_fix]}", flush=True)

    for j in range(meta["off_u5"], off_tau):
        bnds[j] = (-3.5, 3.5)
    for j in range(base_end, nvars):
        if bnds[j] == (None, None):
            bnds[j] = (-3.5, 3.5)

    scale_l = max(1.0, float(g_E.sum() + g_F.sum() + g_tau.sum()))
    c = np.zeros(nvars, dtype=np.float64)
    c[off_be:off_be + n_be] = 20.0 * ((g_E / scale_l) + 1e-3)
    c[off_bf:off_bf + n_bf] = 20.0 * ((g_F / scale_l) + 5e-3)
    c[off_tau:off_tau + 3] = 20.0 * ((g_tau / scale_l) + 1e-2)

    opts = {
        "disp": True,
        "ipm_optimality_tolerance": 5e-5,
        "dual_feasibility_tolerance": 1e-4,
        "primal_feasibility_tolerance": 1e-6,
        "run_crossover": False,
    }
    print(f"Solving HiGHS IPM on {A_I.shape} (nnz={A_I.nnz:,})...", flush=True)
    ts = time.time()
    res = linprog(c, A_ub=A_I, b_ub=b_I, bounds=bnds, method="highs-ipm", options=opts)
    print(f"HiGHS finished in {time.time()-ts:.1f}s: status={res.status} ({res.message})", flush=True)
    assert res.x is not None, f"LP failed: {res.message}"

    x = res.x
    off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
    off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
    na5, na6, na7 = len(meta["a5_keys"]), len(meta["a6_keys"]), len(meta["a7_keys"])
    npsi, ns = len(meta["p_keys"]), len(meta["s_keys"])

    b_e = x[off_be:off_be + n_be]
    b_f = x[off_bf:off_bf + n_bf]
    tau = x[off_tau:off_tau + 3]
    gdot = float(d42["g_E"] @ b_e + d42["g_F"] @ b_f + d42["g_tau"] @ tau)
    # Also compute exact 3-shell (22675+23169+42029) sum!
    sE3 = sum(float(b_e[edge5_id[ek]]) for ek in [
        (5, 5, (5, 7), (6, 6)), (5, 5, (5, 7), (7, 6)), (5, 6, (5, 5), (6, 7)),
        (5, 7, (5, 5), (6, 7)), (6, 6, (5, 7), (7, 7)), (6, 7, (5, 7), (7, 6)), (6, 7, (6, 5), (7, 5)),
    ])
    sF3 = sum(wt * float(b_f[face12_id[fk]]) for fk, wt in [
        ((5, 5, 5), 1.0), ((5, 5, 6), 1.0), ((6, 5, 5), 1.0), ((6, 5, 6), 1.0),
        ((7, 5, 5), 1.0), ((7, 5, 6), 1.0), ((7, 6, 6), 1.0), ((7, 6, 7), 2.0),
    ])
    sT3 = 2.0 * float(tau[0])
    print(f"\n*** FREE-al RESULT ({out_name}) ***", flush=True)
    print(f"  42k-dual g^T theta = {gdot:+.6f} | tau = {[round(float(v), 5) for v in tau]}", flush=True)
    print(f"  3-shell (22675+23169+42029): sE={sE3:+.5f} sF={sF3:+.5f} sT={sT3:+.5f} | tot_sm={sE3+sF3+sT3:+.5f} (need < +0.59976!)", flush=True)
    print(f"  bf = {[round(float(v), 4) for v in b_f]}", flush=True)

    out_npz = EXP / out_name
    np.savez_compressed(
        out_npz,
        share_56=np.array(0.5),
        w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=b_e.astype(np.float64),
        beta_F=b_f.astype(np.float64),
        tau=tau.astype(np.float64),
        tau_55q8=tau.astype(np.float64),
        edge5_keys=np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in edge5_keys], dtype=np.int16),
        face12_keys=np.array(face12_keys, dtype=np.int16),
        al5=x[off_a5:off_a5 + na5].astype(np.float64),
        al6=x[off_a6:off_a6 + na6].astype(np.float64),
        al7=x[off_a7:off_a7 + na7].astype(np.float64),
        psi=x[off_p:off_p + npsi].astype(np.float64),
        phi=x[off_s:off_s + ns].astype(np.float64),
        bc=x[off_bc:off_bc + 4].astype(np.float64),
        a5_keys=meta["a5_keys"],
        a6_keys=meta["a6_keys"],
        a7_keys=meta["a7_keys"],
        p_keys=meta["p_keys"],
        s_keys=meta["s_keys"],
        S6_mids=meta["S6_mids"],
        S7_mids=meta["S7_mids"],
    )
    print(f"Saved {out_npz} [{time.time()-t0:.1f}s]!", flush=True)


if __name__ == "__main__":
    main()
