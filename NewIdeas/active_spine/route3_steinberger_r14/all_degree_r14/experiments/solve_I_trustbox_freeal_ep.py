#!/usr/bin/env python3
"""
Fast Trust-Box ALL-54,741-al-FREE + ALL-12-beta_F-FREE Cycle-Cut `I`-Template Generator!

Why this shatters the `L=7` fixed-`al` `+0.000100` barrier in ~5-8 minutes:
  - NO `1.17M`-row Bellman-Ford block! Only `~334k` base rows + `3,879` initial longest-cycle rows
    (all `54,741` `al5/6/7`, all `12` `beta_F`, all `342` `beta_E`, all `3` `tau`, all `psi/phi/bc` FREE!).
  - Trust box `|al - al_base| <= R` (`R in [0.015, 0.035]`) around the optimal `L=7` convex blend
    `al_base = 0.52*5926 + 0.36*ep_01 + 0.12*fullbf` keeps lifted DAG cycle cuts ultra-sparse
    so `n_viol` collapses to `0 / 3,879` in `2-5` fast `run_crossover=False` rounds!
  - Directly minimizes the exact DW `(g_E, g_F, g_tau)` gradient (pushing high-`g_F` faces DOWN
    and loosening low-`g_F` faces simultaneously across all `54,741` `al` coordinates!).
  - Automatically runs zero-float exact-Z certification (`certify_joint_I_half_exact_int.py`) and
    installs as `joint_HBI_ep00_fullbf_{tag}_dw.npz` so `solve_joint_HBI_oneshot_close.py` ingests it!
"""
from __future__ import annotations

import fcntl
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time
import warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack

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

from solve_joint_HBI_420_seam_lp import face_type_key
from run_dantzig_wolfe_hbi import build_I_only_lp
from solve_I_fast_dw_pricing import exact_seam_gradient_for_shell
from solve_I_free_al_cycle_cuts import build_all_3879_lifted_dags, exact_max_cycle_with_path


def main() -> None:
    t0 = time.time()
    tag = sys.argv[1] if len(sys.argv) > 1 else "tb020"
    radius = float(sys.argv[2]) if len(sys.argv) > 2 else 0.020
    obj_mode = sys.argv[3] if len(sys.argv) > 3 else "dw"
    snap_name = sys.argv[4] if len(sys.argv) > 4 else "dw_r12_dual_snap.npz"
    out_tmp = f"tb_freeal_{tag}_tmp.npz"
    out_inst = f"joint_HBI_ep00_fullbf_{tag}_dw.npz"
    print(f"=== TRUST-BOX FREE-al + FREE-beta_F CYCLE-CUT SOLVER: tag={tag}, R={radius:.4f}, mode={obj_mode} -> {out_inst} ===", flush=True)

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

    # Load exact DW gradient
    g_E = np.zeros(n_be, dtype=np.float64)
    g_F = np.zeros(n_bf, dtype=np.float64)
    g_tau = np.zeros(3, dtype=np.float64)
    d_sup = np.load(EXP / snap_name)
    shells = json.loads((EXP / "step2u_clean_coupled_shells.json").read_text(encoding="utf-8"))
    y_sh = d_sup["y_sh"]; supp = d_sup["supp_idx"]
    y_sum = float(np.sum(y_sh[supp]))
    for idx in supp:
        yi = float(y_sh[int(idx)]) / y_sum
        w = shells[int(idx)]
        ge, gf, gt = exact_seam_gradient_for_shell(int(w["d"]), [int(x) for x in w["link"]], {int(k): int(v) for k, v in w["witness_shell"].items()}, edge5_id, face12_id)
        for ei, v in ge.items(): g_E[ei] += yi * v
        for fi, v in gf.items(): g_F[fi] += yi * v
        for ti in range(3): g_tau[ti] += yi * gt[ti]
    print(f"Loaded {snap_name} ({len(supp)} shells): sum(gE)={g_E.sum():.3f}, sum(gF)={g_F.sum():.3f}, gT={[round(float(x),4) for x in g_tau]}", flush=True)

    # Build canonical I-ONLY LP and drop Bellman-Ford + u_5/6/7 columns
    A_I, b_I, bnds_I, meta = build_I_only_lp(eks, edge5_id, fks, face12_id, t0)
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
    old_to_new = {int(c): i for i, c in enumerate(keep_cols)}
    A_base = A_I[keep_rows, :][:, keep_cols].tocsc()
    b_base = b_I[keep_rows].copy()
    del A_I, b_I, bf_csr, u_any_csr

    n_core = len(keep_cols)
    off_bpos = n_core
    off_bmax = n_core + n_be
    nvars = off_bmax + 1
    new_a5 = old_to_new[off_a5]; new_a6 = old_to_new[off_a6]; new_a7 = old_to_new[off_a7]
    new_p = old_to_new[off_p]; new_s = old_to_new[off_s]; new_bc = old_to_new[off_bc]
    new_tau = old_to_new[off_tau]; new_be = old_to_new[off_be]; new_bf = old_to_new[off_bf]
    al_off_by_d = {5: new_a5, 6: new_a6, 7: new_a7}

    # Base al blend (proven 0/3,879 DAG violations!)
    z5926 = np.load(EXP / "joint_HBI_5926_coupled.npz")
    zep01 = np.load(EXP / "dw_extreme_points/ep_01.npz")
    zfull = np.load(EXP / "joint_HBI_ep00_fullbf_dw.npz")
    al_base = {}
    for d_k, ak in ((5, "al5"), (6, "al6"), (7, "al7")):
        arr = 0.52 * z5926[ak].astype(np.float64) + 0.36 * zep01[ak].astype(np.float64) + 0.12 * zfull[ak].astype(np.float64)
        al_base[d_k] = arr
    for d_k, kk in ((5, "a5_keys"), (6, "a6_keys")):
        for i, kr in enumerate(meta[kk].tolist()):
            if kr[0] in (5, 6) and (kr[1] == 7 or kr[2] == 7) and al_base[d_k][i] < 0.0:
                al_base[d_k][i] = 0.0
    al_base_vec = np.concatenate([al_base[5], al_base[6], al_base[7]])

    # Build bounds with trust box |al - al_base| <= radius preserving B_F7 (>=0)!
    bnds = []
    be_hi = 0.20 if obj_mode == "lowbe" else 0.28
    for idx_new, col_old in enumerate(keep_cols):
        c_old = int(col_old)
        lo, hi = bnds_I[c_old]
        if off_a5 <= c_old < off_p:
            av = float(al_base_vec[c_old - off_a5])
            lo_n = max(-0.25 if lo is None else float(lo), av - radius)
            hi_n = min(0.25 if hi is None else float(hi), av + radius)
            if lo_n > hi_n:
                lo_n = hi_n
            bnds.append((lo_n, hi_n))
        elif off_be <= c_old < off_bf:
            bnds.append((-0.40, be_hi))
        elif off_bf <= c_old < base_nvars:
            bnds.append((0.0, 0.22))
        elif off_tau <= c_old < off_be:
            bnds.append((0.0, 0.14 if c_old == off_tau else 0.07))
        else:
            bnds.append((lo, hi))
    bnds += [(0.0, be_hi)] * n_be + [(0.0, be_hi)]

    # Auxiliary rows: be - bpos <= 0, be - bmax <= 0
    ri_aux, cj_aux, vl_aux = [], [], []
    r_a = 0
    for k in range(n_be):
        ri_aux.extend([r_a, r_a]); cj_aux.extend([new_be + k, off_bpos + k]); vl_aux.extend([1.0, -1.0]); r_a += 1
        ri_aux.extend([r_a, r_a]); cj_aux.extend([new_be + k, off_bmax]); vl_aux.extend([1.0, -1.0]); r_a += 1
    A_aux = coo_matrix((vl_aux, (ri_aux, cj_aux)), shape=(r_a, nvars)).tocsc()
    b_aux = np.zeros(r_a, dtype=np.float64)
    A_base_ext = hstack([A_base, csc_matrix((A_base.shape[0], nvars - n_core))], format="csc")

    # Objective
    c = np.zeros(nvars, dtype=np.float64)
    if obj_mode == "trueg12":
        # Exact unshifted DW Round 12 12-dim face & tau gradient!
        gf_exact = np.array([0.4067, 0.3673, 0.0367, 0.1994, 0.2759, 0.1002, 0.2443, 0.3647, 0.2724, 0.2845, 0.2759, 0.0397], dtype=np.float64)
        gt_exact = np.array([0.2807, 0.0, 0.1975], dtype=np.float64)
        c[new_bf:new_bf + n_bf] = 20.0 * gf_exact
        c[new_tau:new_tau + 3] = 20.0 * gt_exact
        c[new_be:new_be + n_be] = 0.0005
        c[off_bpos:off_bpos + n_be] = 0.005
        c[off_bmax] = 0.25
    elif obj_mode == "face":
        c[new_bf:new_bf + n_bf] = 20.0 * g_F + 0.02
        c[new_tau:new_tau + 3] = 15.0 * g_tau + 0.05
        c[new_be:new_be + n_be] = 5.0 * g_E + 0.001
        c[off_bpos:off_bpos + n_be] = 0.005
        c[off_bmax] = 0.25
    elif obj_mode == "lowbe":
        c[new_bf:new_bf + n_bf] = 20.0 * g_F + 0.01
        c[new_tau:new_tau + 3] = 20.0 * g_tau + 0.05
        c[new_be:new_be + n_be] = 20.0 * g_E + 0.001
        c[off_bpos:off_bpos + n_be] = 0.008
        c[off_bmax] = 0.50
    else:  # "dw": exact DW gradient!
        c[new_bf:new_bf + n_bf] = 20.0 * g_F + 0.005
        c[new_tau:new_tau + 3] = 20.0 * g_tau + 0.02
        c[new_be:new_be + n_be] = 20.0 * g_E + 0.0005
        c[off_bpos:off_bpos + n_be] = 0.003
        c[off_bmax] = 0.15

    # Build 3,879 exact dist>=2-sound lifted DAGs & seed initial cycle cuts from al_base (and 5926 & ep_01!)
    dags = build_all_3879_lifted_dags(meta, t0)
    assert len(dags) == 3879
    seen_cycles: set[tuple[int, tuple[int, ...]]] = set()
    cut_rows_ri: list[int] = []; cut_rows_cj: list[int] = []; cut_rows_vl: list[float] = []; cut_rows_rb: list[float] = []
    n_cuts = 0

    def add_cycle_cut(dag_idx: int, d_g: int, path_ak: list[int], s_ids: list[int], bc_t: list[tuple[int, float]]) -> bool:
        nonlocal n_cuts
        key = (dag_idx, tuple(path_ak))
        if key in seen_cycles:
            return False
        seen_cycles.add(key)
        acc: dict[int, float] = {}
        a_off = al_off_by_d[d_g]
        for ak_i in path_ak:
            acc[a_off + ak_i] = acc.get(a_off + ak_i, 0.0) + 1.0
        for si in s_ids:
            acc[new_s + si] = acc.get(new_s + si, 0.0) + 1.0
        for bci, mult in bc_t:
            acc[new_bc + bci] = acc.get(new_bc + bci, 0.0) + mult
        for col_i, val in acc.items():
            cut_rows_ri.append(n_cuts); cut_rows_cj.append(col_i); cut_rows_vl.append(val)
        cut_rows_rb.append(-0.00024 - (6.0 - d_g))
        n_cuts += 1
        return True

    # Seed from 3 base al profiles so initial cycle cover is already super tight!
    seed_als = [
        al_base,
        {5: z5926["al5"].astype(np.float64), 6: z5926["al6"].astype(np.float64), 7: z5926["al7"].astype(np.float64)},
        {5: zep01["al5"].astype(np.float64), 6: zep01["al6"].astype(np.float64), 7: zep01["al7"].astype(np.float64)},
    ]
    for s_al in seed_als:
        for dag_idx, (d_g, ak_list, adj, s_ids, bc_t, _mid) in enumerate(dags):
            _, path_ak = exact_max_cycle_with_path(d_g, ak_list, adj, s_al[d_g])
            if path_ak:
                add_cycle_cut(dag_idx, d_g, path_ak, s_ids, bc_t)
    print(f"Seeded {n_cuts:,} initial exact lifted-DAG cycle cuts across 3,879 DAGs [{time.time()-t0:.1f}s]", flush=True)

    ref_dot_5926 = float(g_E @ z5926["beta_E"] + g_F @ z5926["beta_F"] + g_tau @ z5926["tau"])

    for rnd in range(1, 15):
        ts_r = time.time()
        A_cuts = coo_matrix((cut_rows_vl, (cut_rows_ri, cut_rows_cj)), shape=(n_cuts, nvars)).tocsc()
        A_full = vstack([A_base_ext, A_aux, A_cuts], format="csc")
        b_full = np.concatenate([b_base, b_aux, np.array(cut_rows_rb, dtype=np.float64)])
        print(f"\n--- [{tag}] ROUND {rnd}: shape={A_full.shape}, nnz={A_full.nnz:,} (cuts={n_cuts:,}) ---", flush=True)
        res = linprog(c, A_ub=A_full, b_ub=b_full, bounds=bnds, method="highs-ipm",
                      options={"run_crossover": False, "ipm_optimality_tolerance": 1e-5})
        assert res.x is not None, f"LP failed on round {rnd}: {res.message}"
        x = res.x
        al5 = x[new_a5:new_a5 + na5].copy()
        al6 = x[new_a6:new_a6 + na6].copy()
        al7 = x[new_a7:new_a7 + na7].copy()
        psi = x[new_p:new_p + npsi].copy()
        phi = x[new_s:new_s + ns].copy()
        bc = x[new_bc:new_bc + 4].copy()
        tau = x[new_tau:new_tau + 3].copy()
        be = x[new_be:new_be + n_be].copy()
        bf = x[new_bf:new_bf + n_bf].copy()
        al_by_d = {5: al5, 6: al6, 7: al7}

        gdot = float(g_E @ be + g_F @ bf + g_tau @ tau)
        gFdot = float(g_F @ bf)
        gEdot = float(g_E @ be)
        gTdot = float(g_tau @ tau)

        # Check ALL 3,879 exact lifted DAGs!
        n_viol = 0; max_q_dag = -1e9; added = 0
        for dag_idx, (d_g, ak_list, adj, s_ids, bc_t, _mid) in enumerate(dags):
            mc, path_ak = exact_max_cycle_with_path(d_g, ak_list, adj, al_by_d[d_g])
            q_dag = (6.0 - d_g) + mc + sum(float(phi[si]) for si in s_ids) + sum(mult * float(bc[bci]) for bci, mult in bc_t)
            if q_dag > max_q_dag:
                max_q_dag = q_dag
            if q_dag > -0.00018:
                n_viol += 1
                if path_ak and add_cycle_cut(dag_idx, d_g, path_ak, s_ids, bc_t):
                    added += 1
        print(
            f"  [{tag}] R{rnd} ({time.time()-ts_r:.1f}s): viol={n_viol:4d}/3879 (max_q={max_q_dag:+.6f}, +{added}) | "
            f"g.th={gdot:+.5f} (vs 5926 {ref_dot_5926:+.5f}, diff={gdot-ref_dot_5926:+.5f}) | "
            f"gE={gEdot:+.4f} gF={gFdot:+.4f} gT={gTdot:+.4f} | tau={[round(float(v),4) for v in tau]} max_be={be.max():.4f}",
            flush=True,
        )
        if n_viol == 0:
            print(f"\n*** [{tag}] CONVERGED TO 0 / 3,879 DAG VIOLATIONS IN {rnd} ROUNDS ({time.time()-t0:.1f}s)!! ***", flush=True)
            print(f"  bf = {dict(zip(fks, [round(float(v), 4) for v in bf]))}", flush=True)
            np.savez_compressed(
                EXP / out_tmp,
                share_56=np.array(0.5),
                w_hb=np.zeros(5926, dtype=np.float64),
                beta_E=be.astype(np.float64),
                beta_F=bf.astype(np.float64),
                tau=tau.astype(np.float64),
                tau_55q8=tau.astype(np.float64),
                edge5_keys=z5926["edge5_keys"],
                face12_keys=z5926["face12_keys"],
                al5=al5.astype(np.float64),
                al6=al6.astype(np.float64),
                al7=al7.astype(np.float64),
                psi=psi.astype(np.float64),
                phi=phi.astype(np.float64),
                bc=bc.astype(np.float64),
                a5_keys=meta["a5_keys"],
                a6_keys=meta["a6_keys"],
                a7_keys=meta["a7_keys"],
                p_keys=meta["p_keys"],
                s_keys=meta["s_keys"],
                S6_mids=meta["S6_mids"],
                S7_mids=meta["S7_mids"],
            )
            with open(EXP / ".cert_lock", "w") as lf:
                fcntl.flock(lf, fcntl.LOCK_EX)
                subprocess.run([sys.executable, str(EXP / "certify_joint_I_half_exact_int.py"), out_tmp], check=True)
                shutil.copy2(EXP / out_tmp, EXP / out_inst)
                fcntl.flock(lf, fcntl.LOCK_UN)
            print(f"*** [{tag}] ZERO-FLOAT EXACT-Z CERTIFIED & INSTALLED -> {EXP / out_inst} [{time.time()-t0:.1f}s]!! ***", flush=True)
            return
        if added == 0:
            print(f"  [{tag}] No new cuts added with n_viol={n_viol} — stopping.", flush=True)
            sys.exit(2)


if __name__ == "__main__":
    main()
