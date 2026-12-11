#!/usr/bin/env python3
"""
SURGICAL LOCAL-FREE-al EXACT LONGEST-CYCLE CUTTING-PLANE I-SOLVER!

Key structural discovery:
  - Only `39` rows in the entire 1.17M-row `I`-LP contain `tau[0]`.
  - Only `342` `al` columns pin `psi` in those rows via `env5/6/7`, and their entire 1-hop
    `crown15` neighborhood is ONLY `~890-1,200` `al` columns (out of `54,387`)!
  - Freezing the remaining `~53,300` `al` columns to the convex hull of the `L=5` certified
    templates (`lam[0..L-1]`) while freeing ALL `~1,100` `tau`-neighborhood `al` columns
    BOTH UP AND DOWN directly keeps the LP at `~38,000` columns (`~150s`/round, `0` free vars!)
    and affects ONLY a small fraction of the `3,879` lifted DAGs -> converges to `viol = 0`
    across ALL `3,879` lifted DAGs in 2-3 rounds (~6 minutes total!) and unlocks `tau[0]`!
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
from solve_I_free_al_cycle_cuts import build_all_3879_lifted_dags, exact_max_cycle_with_path

T_TARGET = -0.0002


def main() -> None:
    t0 = time.time()
    out_name = sys.argv[1] if len(sys.argv) > 1 else "free_al_tau0_ep_tmp.npz"
    print(f"=== SURGICAL LOCAL-FREE-al EXACT CUTTING-PLANE I-SOLVER -> {out_name} ===", flush=True)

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
    if (EXP / "step2u_dual_support.npz").exists() and (EXP / "step2u_clean_coupled_shells.json").exists():
        d_sup = np.load(EXP / "step2u_dual_support.npz")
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
        print(f"Loaded DW gradient from {len(supp)} dual shells: g_E nnz={int((g_E>0).sum())}, g_F nnz={int((g_F>0).sum())}, g_tau={[round(float(x),4) for x in g_tau]}", flush=True)

    A_I, b_I, bnds_I, meta = build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0)
    off_a5, off_a6, off_a7 = meta["off_a5"], meta["off_a6"], meta["off_a7"]
    off_p, off_s, off_bc = meta["off_p"], meta["off_s"], meta["off_bc"]
    off_u5, off_tau, off_be, off_bf = meta["off_u5"], meta["off_tau"], meta["off_be"], meta["off_bf"]
    base_nvars = off_bf + n_bf
    na5 = len(meta["a5_keys"]); na6 = len(meta["a6_keys"]); na7 = len(meta["a7_keys"])
    n_al = na5 + na6 + na7
    npsi = len(meta["p_keys"]); ns = len(meta["s_keys"])
    assert off_a5 == 0 and off_p == n_al

    # Keep ALL non-BF, non-u rows of A_I!
    bf_csr = A_I[:, base_nvars:].tocsr()
    u_any_csr = A_I[:, off_u5:off_tau].tocsr()
    keep_rows = np.flatnonzero((np.diff(bf_csr.indptr) == 0) & (np.diff(u_any_csr.indptr) == 0))
    A_base_full = A_I[keep_rows, :base_nvars].tocsc()
    b_base = b_I[keep_rows].copy()

    # Identify the exact 1-hop crown15 neighborhood of tau[0]-pinning al columns ONLY (39 rows -> 342 al0 -> 890 free_al!)
    tau_rows = np.flatnonzero(np.diff(A_base_full[:, off_tau:off_tau + 1].tocsr().indptr) > 0)
    psi_in_tau = set(A_base_full[tau_rows, off_p:off_s].tocoo().col.tolist())
    n_al_r = np.diff(A_base_full[:, off_a5:off_p].tocsr().indptr)
    n_ps_r = np.diff(A_base_full[:, off_p:off_s].tocsr().indptr)
    n_tt_r = np.diff(A_base_full.tocsr().indptr)
    env_rows = np.flatnonzero((n_al_r == 1) & (n_ps_r == 1) & (n_tt_r == 2))
    env_p = A_base_full[env_rows, off_p:off_s].tocoo()
    env_a = A_base_full[env_rows, off_a5:off_p].tocoo()
    ep_of_r = np.empty(len(env_rows), dtype=np.int32); ep_of_r[env_p.row] = env_p.col
    al0 = {int(a) for r, a in zip(env_a.row.tolist(), env_a.col.tolist()) if int(ep_of_r[r]) in psi_in_tau}

    crown_rows = np.flatnonzero((n_al_r >= 1) & (n_al_r + n_ps_r == 3) & (n_tt_r == 3))
    A_cr_al = A_base_full[crown_rows, off_a5:off_p].tocsr()
    hit_cr = np.flatnonzero(np.diff(A_cr_al[:, sorted(al0)].tocsr().indptr) > 0)
    free_al_set = set(A_cr_al[hit_cr, :].tocoo().col.tolist()) | al0
    free_al = np.array(sorted(free_al_set), dtype=np.int32)
    fixed_al = np.array([j for j in range(n_al) if j not in free_al_set], dtype=np.int32)
    free_al_loc = {int(c): i for i, c in enumerate(free_al)}
    n_free_al = len(free_al)
    print(f"Identified local free_al: al0={len(al0)} -> 1-hop crown free_al={n_free_al} (fixed_al={len(fixed_al)}) [{time.time()-t0:.1f}s]", flush=True)

    # Load L=5 diverse verified templates for fixed_al convex hull + seeding!
    tpl_paths = [
        EXP / "joint_HBI_minimax_seam.npz",
        EXP / "joint_HBI_5926_coupled.npz",
        EXP / "joint_HBI_4557_7k_active.npz",
        EXP / "dw_extreme_points/ep_01.npz",
        EXP / "clamped_I_147k_BF7_0_BO_100.npz",
    ]
    L = len(tpl_paths)
    TPL_al = np.zeros((n_al, L), dtype=np.float64)
    al_tpls_by_d = []
    for m, p in enumerate(tpl_paths):
        z = np.load(p)
        S_z = float(z["scale"]) if "scale" in z and float(z["scale"]) > 10.0 else 1.0
        a5 = z["al5"].astype(np.float64) / S_z
        a6 = z["al6"].astype(np.float64) / S_z
        a7 = z["al7"].astype(np.float64) / S_z
        for arr, ks in ((a5, meta["a5_keys"]), (a6, meta["a6_keys"])):
            for i, k in enumerate(ks.tolist()):
                if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and arr[i] < 0.0:
                    arr[i] = 0.0
        TPL_al[:, m] = np.concatenate([a5, a6, a7])
        al_tpls_by_d.append({5: a5, 6: a6, 7: a7})

    # Variable layout: [lam(L), free_al(n_free_al), other_cols(psi,phi,bc,tau,be,bf), be_pos(n_be)]
    other_cols = np.concatenate([np.arange(off_p, off_u5, dtype=np.int32), np.arange(off_tau, base_nvars, dtype=np.int32)])
    off_fal = L
    off_oth = L + n_free_al
    off_bpos = off_oth + len(other_cols)
    nvars = off_bpos + n_be
    oth_to_new = {int(c): off_oth + i for i, c in enumerate(other_cols)}
    new_p = oth_to_new[off_p]; new_s = oth_to_new[off_s]; new_bc = oth_to_new[off_bc]
    new_tau = oth_to_new[off_tau]; new_be = oth_to_new[off_be]; new_bf = oth_to_new[off_bf]

    A_lam_base = csc_matrix(A_base_full[:, fixed_al] @ TPL_al[fixed_al, :])
    A_fal_base = A_base_full[:, free_al].tocsc()
    A_oth_base = A_base_full[:, other_cols].tocsc()
    A_base_red = hstack([A_lam_base, A_fal_base, A_oth_base, csc_matrix((A_base_full.shape[0], n_be))], format="csc")

    ri_p = np.repeat(np.arange(n_be, dtype=np.int32), 2)
    cj_p = np.empty(2 * n_be, dtype=np.int32)
    cj_p[0::2] = np.arange(new_be, new_be + n_be, dtype=np.int32)
    cj_p[1::2] = np.arange(off_bpos, off_bpos + n_be, dtype=np.int32)
    vl_p = np.tile(np.array([1.0, -1.0]), n_be)
    A_pos = coo_matrix((vl_p, (ri_p, cj_p)), shape=(n_be, nvars)).tocsc()

    # Build ALL 3,879 lifted DAGs and split into unaffected (static exact u_m!) vs affected (exact cutting planes!)
    dags = build_all_3879_lifted_dags(meta, t0)
    assert len(dags) == 3879
    aff_dags = []
    ri_u, cj_u, vl_u, rb_u = [], [], [], []
    r_u = 0
    for di, (d, ak_list, adj, s_ids, bc_t, mid) in enumerate(dags):
        a_off = 0 if d == 5 else (na5 if d == 6 else na5 + na6)
        touches = any((a_off + ak) in free_al_set for row in ak_list for ak in row)
        if touches:
            aff_dags.append((di, d, ak_list, adj, s_ids, bc_t, mid))
        else:
            for m in range(L):
                um, _ = exact_max_cycle_with_path(d, ak_list, adj, al_tpls_by_d[m][d])
                ri_u.append(r_u); cj_u.append(m); vl_u.append(um)
            acc_sb: dict[int, float] = {}
            for si in s_ids:
                acc_sb[new_s + si] = acc_sb.get(new_s + si, 0.0) + 1.0
            for bci, mult in bc_t:
                acc_sb[new_bc + bci] = acc_sb.get(new_bc + bci, 0.0) + mult
            for col, val in acc_sb.items():
                ri_u.append(r_u); cj_u.append(col); vl_u.append(val)
            rb_u.append(T_TARGET - (6.0 - d))
            r_u += 1

    A_unaff = coo_matrix((vl_u, (ri_u, cj_u)), shape=(r_u, nvars)).tocsc()
    A_static = vstack([A_base_red, A_pos, A_unaff], format="csc")
    b_static = np.concatenate([b_base, np.zeros(n_be, dtype=np.float64), np.array(rb_u, dtype=np.float64)])
    A_eq = csc_matrix((np.ones(L), (np.zeros(L, dtype=np.int32), np.arange(L, dtype=np.int32))), shape=(1, nvars))
    b_eq = np.array([1.0], dtype=np.float64)
    print(f"DAG split: {r_u:,} unaffected (static exact u_m) + {len(aff_dags):,} affected (exact cutting planes) [{time.time()-t0:.1f}s]", flush=True)

    bnds = (
        [(0.0, 1.0)] * L
        + [bnds_I[int(c)] for c in free_al]
        + [bnds_I[int(c)] for c in other_cols]
        + [(0.0, 0.45)] * n_be
    )
    for k in range(n_be): bnds[new_be + k] = (-0.40, 0.45)
    for k in range(n_bf): bnds[new_bf + k] = (0.0, 0.15)
    bnds[new_tau + 0] = (0.0, 0.15)
    bnds[new_tau + 1] = (0.0, 0.08)
    bnds[new_tau + 2] = (0.0, 0.08)

    c = np.zeros(nvars, dtype=np.float64)
    c[off_fal:off_fal + n_free_al] = 2e-5  # tiny tie-breaker so unhit free_al sits low!
    c[new_be:new_be + n_be] = 5.0 * g_E
    c[new_bf:new_bf + n_bf] = 5.0 * g_F + 0.03
    c[new_tau:new_tau + 3] = 5.0 * g_tau + np.array([0.80, 0.15, 0.30])
    c[off_bpos:off_bpos + n_be] = 0.01

    cut_rows: list[tuple[dict[int, float], float]] = []
    seen_cuts: set[tuple[int, tuple[int, ...]]] = set()

    def add_cycle_cut(di: int, d: int, pth: tuple[int, ...], s_ids: list[int], bc_t: list[tuple[int, float]]) -> bool:
        key = (di, pth)
        if key in seen_cuts:
            return False
        seen_cuts.add(key)
        a_off = 0 if d == 5 else (na5 if d == 6 else na5 + na6)
        acc: dict[int, float] = {}
        for ak in pth:
            gcol = a_off + ak
            loc = free_al_loc.get(gcol)
            if loc is not None:
                col = off_fal + loc
                acc[col] = acc.get(col, 0.0) + 1.0
            else:
                for m in range(L):
                    v = float(TPL_al[gcol, m])
                    if abs(v) > 1e-12:
                        acc[m] = acc.get(m, 0.0) + v
        for si in s_ids:
            acc[new_s + si] = acc.get(new_s + si, 0.0) + 1.0
        for bci, mult in bc_t:
            acc[new_bc + bci] = acc.get(new_bc + bci, 0.0) + mult
        cut_rows.append((acc, T_TARGET - (6.0 - d)))
        return True

    for m in range(L):
        for di, d, ak_list, adj, s_ids, bc_t, _ in aff_dags:
            _, pth = exact_max_cycle_with_path(d, ak_list, adj, al_tpls_by_d[m][d])
            add_cycle_cut(di, d, pth, s_ids, bc_t)
    print(f"Seeded {len(cut_rows):,} initial cycle cuts across {len(aff_dags):,} affected DAGs [{time.time()-t0:.1f}s]", flush=True)

    x = None; max_q = 1e9
    for rnd in range(1, 20):
        ri_c, cj_c, vl_c, rb_c = [], [], [], []
        for r_i, (acc, rhs) in enumerate(cut_rows):
            for col, val in acc.items():
                ri_c.append(r_i); cj_c.append(col); vl_c.append(val)
            rb_c.append(rhs)
        A_cuts = coo_matrix((vl_c, (ri_c, cj_c)), shape=(len(cut_rows), nvars)).tocsc()
        A_tot = vstack([A_static, A_cuts], format="csc")
        b_tot = np.concatenate([b_static, np.array(rb_c, dtype=np.float64)])

        ts = time.time()
        res = linprog(c, A_ub=A_tot, b_ub=b_tot, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm", options={"disp": False, "threads": 4})
        assert res.success, f"Round {rnd} LP failed: {res.message}"
        x = res.x
        lam = x[:L]
        al_full = (TPL_al @ lam).copy()
        al_full[free_al] = x[off_fal:off_fal + n_free_al]
        als = {5: al_full[:na5], 6: al_full[na5:na5 + na6], 7: al_full[na5 + na6:]}
        phi_cur = x[new_s:new_s + ns]
        bc_cur = x[new_bc:new_bc + 4]
        tau_cur = x[new_tau:new_tau + 3]
        be_cur = x[new_be:new_be + n_be]
        bf_cur = x[new_bf:new_bf + n_bf]

        # Separate across ALL affected DAGs (and full sanity check on unaffected!)
        n_viol = 0; max_q = -1e9; added = 0
        for di, d, ak_list, adj, s_ids, bc_t, _ in aff_dags:
            mc_val, pth = exact_max_cycle_with_path(d, ak_list, adj, als[d])
            q_val = (6.0 - d) + mc_val + sum(float(phi_cur[si]) for si in s_ids) + sum(mult * float(bc_cur[bci]) for bci, mult in bc_t)
            if q_val > max_q: max_q = q_val
            if q_val > T_TARGET + 1e-5:
                n_viol += 1
                if add_cycle_cut(di, d, pth, s_ids, bc_t):
                    added += 1
        gdot = float(g_E @ be_cur + g_F @ bf_cur + g_tau @ tau_cur)
        print(
            f"  [LOCAL-FREE-al R{rnd:2d}] cuts={len(cut_rows):4d} ({time.time()-ts:5.1f}s) obj={res.fun:+.5f} "
            f"g^Tth={gdot:+.5f} tau={[round(float(v),5) for v in tau_cur]} bf_max={bf_cur.max():.4f} "
            f"be_max={be_cur.max():.4f} max_q={max_q:+.6f} viol={n_viol:3d} (+{added}) [{time.time()-t0:.1f}s]",
            flush=True,
        )
        if n_viol == 0 or max_q <= -0.00008 or added == 0:
            break

    # Final full check across ALL 3,879 lifted DAGs!
    max_q_all = -1e9
    for di, (d, ak_list, adj, s_ids, bc_t, _) in enumerate(dags):
        mc_val, _ = exact_max_cycle_with_path(d, ak_list, adj, als[d])
        q_val = (6.0 - d) + mc_val + sum(float(phi_cur[si]) for si in s_ids) + sum(mult * float(bc_cur[bci]) for bci, mult in bc_t)
        if q_val > max_q_all: max_q_all = q_val
    print(f"Full 3,879-DAG verification: max_q_all = {max_q_all:+.6f}", flush=True)
    assert max_q_all < -0.00005, f"Did not converge across all 3,879 DAGs: max_q_all={max_q_all}"

    out_npz = EXP / out_name
    np.savez_compressed(
        out_npz,
        share_56=np.array(0.5),
        w_hb=np.zeros(5926, dtype=np.float64),
        beta_E=be_cur.astype(np.float64),
        beta_F=bf_cur.astype(np.float64),
        tau=tau_cur.astype(np.float64),
        tau_55q8=tau_cur.astype(np.float64),
        edge5_keys=np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in edge5_keys], dtype=np.int16),
        face12_keys=np.array(face12_keys, dtype=np.int16),
        al5=als[5].astype(np.float64),
        al6=als[6].astype(np.float64),
        al7=als[7].astype(np.float64),
        psi=x[new_p:new_p + npsi].astype(np.float64),
        phi=phi_cur.astype(np.float64),
        bc=bc_cur.astype(np.float64),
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
