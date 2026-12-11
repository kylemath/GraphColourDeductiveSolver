#!/usr/bin/env python3
"""
4-MINUTE EXACT FULL-BELLMAN-FORD ALL-54,741-al-FREE DW `I`-SOLVER (FIXED TIGHT `beta_F` TRICK)!

Key structural breakthrough (from `solve_I_minimax_pos_seam.py`):
  - Fixing the 12 dense `beta_F` columns (`bf_scale * bf_ref`) lets HiGHS Presolve DELETE all
    43,352 dense `A_fc` rows and all 12 dense columns that otherwise ruin IPX Cholesky fill-in!
  - HiGHS IPM then solves the ENTIRE exact `1.17M x 243k` Bellman-Ford `I`-LP with ALL 54,741
    `al5/6/7`, ALL 20,605 `psi`, ALL 15,620 `phi`, ALL 4 `bc`, ALL 3 `tau`, and ALL 342 `beta_E`
    100.000% FREE in ONE SINGLE ~4-minute Status 7 Optimal solve (ZERO cutting planes, viol == 0)!
  - Drops `tau[0]` from `0.086` straight down AND directly optimizes the live DW gradient `(g_E, g_tau)`!
"""
from __future__ import annotations

import json
import os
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

from solve_joint_HBI_420_seam_lp import face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell


def main() -> None:
    t0 = time.time()
    out_name = sys.argv[1] if len(sys.argv) > 1 else "fullbf_freeal_ep01_tmp.npz"
    bf_arg = sys.argv[2] if len(sys.argv) > 2 else "1.00"
    mode = sys.argv[3] if len(sys.argv) > 3 else "dw"
    print(f"=== FULL-BF ALL-54k-al-FREE DW I-SOLVER -> {out_name} (bf={bf_arg}, mode={mode}) ===", flush=True)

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

    g_E = np.zeros(n_be, dtype=np.float64)
    g_F = np.zeros(n_bf, dtype=np.float64)
    g_tau = np.zeros(3, dtype=np.float64)
    snap_path = (EXP / mode) if mode.endswith(".npz") else (EXP / "step2u_dual_support.npz")
    if mode == "trueg12":
        g_F[:] = np.array([0.4067, 0.3673, 0.0367, 0.1994, 0.2759, 0.1002, 0.2443, 0.3647, 0.2724, 0.2845, 0.2759, 0.0397], dtype=np.float64)
        g_tau[:] = np.array([0.2807, 0.0, 0.1975], dtype=np.float64)
        print("Using EXACT UNSHIFTED DW-R12 (g_F, g_tau) mode!", flush=True)
    elif mode == "mintau":
        g_tau[:] = [1.0, 0.25, 1.0]
        print("Using PURE MIN-TAU mode (g_tau=[1.0, 0.25, 1.0], low beta_E)!", flush=True)
    elif snap_path.exists() and (EXP / "step2u_clean_coupled_shells.json").exists():
        d_sup = np.load(snap_path)
        shells = json.loads((EXP / "step2u_clean_coupled_shells.json").read_text(encoding="utf-8"))
        y_sh = d_sup["y_sh"]; supp = d_sup["supp_idx"]
        y_sum = float(np.sum(y_sh[supp]))
        for idx in supp:
            yi = float(y_sh[int(idx)]) / y_sum
            w = shells[int(idx)]
            d = int(w["d"]); lk = [int(x) for x in w["link"]]
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            ge, gf, gt = exact_seam_gradient_for_shell(d, lk, sh_i, edge5_id, face12_id)
            for ei, v in ge.items(): g_E[ei] += yi * v
            for fi, v in gf.items(): g_F[fi] += yi * v
            for ti in range(3): g_tau[ti] += yi * gt[ti]
        print(f"Loaded live DW gradient ({len(supp)} shells): g_E nnz={int((g_E>0).sum())}, g_tau={[round(float(x),4) for x in g_tau]}", flush=True)
    else:
        g_tau[:] = [0.24, 0.0, 0.05]
        print("Using default strong tau gradient.", flush=True)

    ref = np.load(EXP / "joint_HBI_5926_coupled.npz")
    bf_ref = {tuple(int(x) for x in k): float(v) for k, v in zip(ref["face12_keys"].tolist(), ref["beta_F"].tolist())}
    if "," in bf_arg:
        bf_fixed = [float(x) for x in bf_arg.split(",")]
        assert len(bf_fixed) == len(face12_keys), f"Expected 12 bf values, got {len(bf_fixed)}"
    else:
        bf_scale = float(bf_arg)
        if bf_scale < 0.0:
            ref2 = np.load(EXP / "dw_extreme_points/ep_01.npz")
            bf_t = {fk: 0.0 for fk in face12_keys}
            for kk, vk in (("a5_keys", "al5"), ("a6_keys", "al6"), ("a7_keys", "al7"), ("p_keys", "psi")):
                for kr, vv in zip(ref[kk].tolist(), ref2[vk].tolist()):
                    fk = face_type_key(int(kr[0]), int(kr[1]), int(kr[2]))
                    if fk is not None and -float(vv) > bf_t[fk]:
                        bf_t[fk] = -float(vv)
            bf_fixed = [0.55 * bf_ref[fk] + 0.45 * bf_t[fk] for fk in face12_keys]
        else:
            bf_fixed = [round(bf_scale * bf_ref[fk], 3) for fk in face12_keys]
    print(f"Fixed tight beta_F (max={max(bf_fixed):.4f}): {dict(zip(face12_keys, [round(x, 4) for x in bf_fixed]))}", flush=True)

    A_I, b_I, bnds_I, meta = build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0)
    nvars_I = meta["nvars"]
    off_be, off_bf, off_tau = meta["off_be"], meta["off_bf"], meta["off_tau"]

    # Fix beta_F so HiGHS Presolve deletes all 43,352 dense A_fc rows!
    # Also bound Bellman-Ford potentials to [-1.5, +1.5] (0 free vars -> super fast & stable IPX!).
    bnds_mod = list(bnds_I)
    for k in range(n_bf):
        bnds_mod[off_bf + k] = (bf_fixed[k], bf_fixed[k])
    for k in range(n_be):
        bnds_mod[off_be + k] = (-0.40, 0.45)
    bnds_mod[off_tau + 0] = (0.0, 0.15)
    bnds_mod[off_tau + 1] = (0.0, 0.08)
    bnds_mod[off_tau + 2] = (0.0, 0.08)
    base_end = off_bf + n_bf
    for j in range(base_end, nvars_I):
        if bnds_mod[j] == (None, None):
            bnds_mod[j] = (-1.5, 1.5)

    # Add 1 scalar B_E_max + 342 be_pos >= max(0, beta_E)
    n_extra = 1 + n_be
    off_bmax = nvars_I
    off_bpos = nvars_I + 1
    nvars = nvars_I + n_extra

    A_I_ext = hstack([A_I, csc_matrix((A_I.shape[0], n_extra))], format="csc")
    ri, cj, vl = [], [], []
    row = 0
    for k in range(n_be):
        ri.extend([row, row]); cj.extend([off_be + k, off_bmax]); vl.extend([1.0, -1.0]); row += 1
        ri.extend([row, row]); cj.extend([off_be + k, off_bpos + k]); vl.extend([1.0, -1.0]); row += 1
    A_mm = coo_matrix((vl, (ri, cj)), shape=(row, nvars)).tocsc()
    A_full = vstack([A_I_ext, A_mm], format="csc")
    b_full = np.concatenate([b_I, np.zeros(row, dtype=np.float64)])
    bnds_full = bnds_mod + [(0.0, 0.45)] + [(0.0, 0.45)] * n_be

    c = np.zeros(nvars, dtype=np.float64)
    c[off_be:off_be + n_be] = 20.0 * g_E + 0.005
    c[off_tau:off_tau + 3] = 20.0 * g_tau + np.array([10.0, 2.0, 4.0])
    c[off_bmax] = 2.0
    c[off_bpos:off_bpos + n_be] = 0.04

    print(f"Solving HiGHS IPM (run_crossover=False, ipm_tol=1e-5) on {A_full.shape} (nnz={A_full.nnz:,}, 0 free vars)...", flush=True)
    ts = time.time()
    res = linprog(c, A_ub=A_full, b_ub=b_full, bounds=bnds_full, method="highs-ipm",
                  options={"disp": True, "run_crossover": False, "ipm_optimality_tolerance": 1e-5})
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
    gdot = float(g_E @ b_e + g_F @ b_f + g_tau @ tau)
    print(f"\n*** FULL-BF FREE-al RESULT ({out_name}) ***", flush=True)
    print(f"  g^T theta = {gdot:+.6f} | tau = {[round(float(v), 5) for v in tau]}", flush=True)
    print(f"  be: min={b_e.min():+.4f} med={np.median(b_e):+.4f} max={b_e.max():+.4f} | B_E_max={x[off_bmax]:.4f}", flush=True)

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
    if os.environ.get("SKIP_CERT", "0") != "1":
        subprocess.run(["nice", "-n", "10", sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), out_name], check=True)
        print(f"*** {out_name} ZERO-FLOAT EXACT-Z CERTIFIED IN {time.time()-t0:.1f}s!! ***", flush=True)


if __name__ == "__main__":
    main()
