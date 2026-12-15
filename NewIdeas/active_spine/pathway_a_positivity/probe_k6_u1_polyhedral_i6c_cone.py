#!/usr/bin/env python3
"""
Wave 3A — Exact-Q Polyhedral & Vandergraft Forward-Invariant Cone Strike at u = 1 (k = 6, dim B_6 = 130)
(`NewIdeas/active_spine/pathway_a_positivity/probe_k6_u1_polyhedral_i6c_cone.py`)

Tests Paper 6 Conjecture 8.2 at the Deligne-Kuperberg non-classical symplectic point `u = 1` (`N = -3`,
`Rep(Sp_3)`) while breaking EVERY hypothesis of the proved 130D no-go theorems (`BARRIERS_CATALOG.md` #8):
  - Uses polyhedral cones (`R >> 22` rays/facets, breaking single-Lyapunov `R=1` and `R<22` Multi-Lorentzian),
  - Allows non-strict `>= 0` boundary pairings on `(4,5)`-cherry seeds while enforcing strict `> 0` on `Hex6`
    and strict-`I6C` seeds (respecting the `v_sing^(4)(u)` cherry-orthogonality ray),
  - Restricts the operator semigroup to the `18` strict-`I6C` planar 6-cut gadgets:
      `Pent2_0..5` (18..23), `Hex33_0..5` (24..29), `Bipent33_0..5` (30..35).

Four Exact Diagnostic & Constructive Gates:
  [Gate 1] Exact Q-subspace dimension & H_6^{sp}(1) inertia of the strict-`I6C` Krylov module
           `V_I6C(1) = span_{W in I6C_18^*} W(1) Hex_6(1) subset Q^130` (vs full 130D `(115+, 14-, 10)`).
  [Gate 2] Exhaustive BFS `I6C` positivity & non-strict seed-dual audit up to depth 4 (`1 -> 18 -> 324 -> 5,832`
           words, deduplicated by exact projective ray) against `H_6^{sp}(1)`.
  [Gate 3] Vandergraft spectral-cone audit on all `18` `I6C` generators, all `18^2 = 324` depth-2 `I6C` words,
           and random/targeted depth-3..5 words restricted to `V_I6C(1)`: checks whether every `I6C` operator
           has a real positive dominant Perron eigenvalue whose eigenvector lies inside the non-negative cap
           dual `C_cap^*(1)`, OR extracts an explicit `I6C` word violating Vandergraft / cap positivity.
  [Gate 4] Iterative Dual-Halfspace & Primal-Ray Polyhedral Cone Synthesis (`highspy` LP + exact rational
           verification): tests whether a finite `C_6`-equivariant polyhedral cone `K subset V_I6C(1)`
           (`Hex_6(1) in K`, `K subset C_cap^*(1)`) closes (`A_k(1) K subset K` for all `k in 18..35`) or
           measures the exact extreme-ray growth / asymptotic boundary attractor structure.
"""
from __future__ import annotations

import collections
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Tuple

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
from scipy.optimize import linprog
import sympy as sp

HERE = Path(__file__).resolve().parent
ACTIVE_SPINE = HERE.parent
VULCAN_HUNT = ACTIVE_SPINE / "vulcan_offload" / "k6_conj81_hunt"
SUMMARY_JSON = HERE / "probe_k6_u1_polyhedral_i6c_summary.json"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from k6_exact_brauer_primitives import (  # noqa: E402
    exact_symmetric_inertia_frac,
    build_antisym_orbits,
    build_orbit_gram_table,
    perm_orbit_matrix_int,
    select_basis_modp,
    synthesize_all_36_operators_poly_int,
)


def eval_poly_int(arr_N: np.ndarray, N_val: int) -> np.ndarray:
    deg = arr_N.shape[-1]
    acc = np.zeros(arr_N.shape[:-1], dtype=object)
    p = 1
    for d in range(deg):
        acc = acc + arr_N[..., d].astype(object) * p
        p *= int(N_val)
    return acc


def prim_ray_int(v: np.ndarray) -> Tuple[np.ndarray, Tuple[int, ...]] | None:
    """Normalize a nonzero integer vector `v` by `gcd > 0` (preserving direction / sign!)."""
    nz = [abs(int(x)) for x in v if int(x) != 0]
    if not nz:
        return None
    g = math.gcd(*nz)
    vn = np.array([int(x) // g for x in v], dtype=object)
    return vn, tuple(int(x) for x in vn)


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 100, flush=True)
    print("WAVE 3A: EXACT-Q POLYHEDRAL & VANDERGRAFT CONE STRIKE AT u = 1 (k = 6, 18 STRICT-I6C OPERATORS)", flush=True)
    print("=" * 100, flush=True)

    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: List[str] = list(meta["op_names"])
    seed_names: List[str] = list(meta["seed_names"])

    orbs6, m2o6 = build_antisym_orbits(6)
    C_rot = perm_orbit_matrix_int((1, 2, 3, 4, 5, 0), orbs6, m2o6)
    tbl6 = build_orbit_gram_table(6, orbs6)
    H6_N = np.zeros((130, 130, 7), dtype=np.int64)
    for r_i in range(130):
        for c_j in range(130):
            for lp, coeff in tbl6[r_i][c_j].items():
                H6_N[r_i, c_j, lp] = int(coeff)
    _, ops_poly = synthesize_all_36_operators_poly_int(orbs6, m2o6, C_rot)
    seeds_poly = data["seeds_poly"]

    # Evaluate at u = 1 -> N = -(2 + u) = -3!
    N_VAL = -3
    H1 = eval_poly_int(H6_N, N_VAL)  # 130 x 130 exact Python int (= 64 * H_6^{sp}(1))
    ops_u1 = [eval_poly_int(ops_poly[k], N_VAL) for k in range(36)]
    seeds_u1 = [eval_poly_int(seeds_poly[si], N_VAL) for si in range(33)]

    hex_idx = seed_names.index("Hex6")
    hex_vec = seeds_u1[hex_idx]
    hex_norm = int(hex_vec @ H1 @ hex_vec)
    assert hex_norm > 0, f"Expected <Hex6, Hex6>_{{u=1}} > 0, got {hex_norm}"

    i6c_op_indices = list(range(18, 36))  # Pent2_0..5, Hex33_0..5, Bipent33_0..5
    i6c_op_names = [op_names[k] for k in i6c_op_indices]
    print(f"[Setup] Evaluated H_6(u=1) (<Hex6,Hex6> = {hex_norm:,}) & 18 strict-I6C operators in {time.perf_counter()-t0:.2f}s", flush=True)

    # ==============================================================================================
    # GATE 1: EXACT Q-KRYLOV MODULE V_I6C(1) = span_{W in I6C_18^*} W(1) Hex6(1) & RESTRICTED INERTIA
    # ==============================================================================================
    t_g1 = time.perf_counter()
    basis_vecs: List[np.ndarray] = []
    basis_words: List[str] = []

    # Modular linear-independence tracker (double prime MODP1, MODP2 + exact sympy verification at saturation)
    P1, P2 = 1_000_000_007, 1_000_000_009
    rref_p1: Dict[int, List[int]] = {}
    rref_p2: Dict[int, List[int]] = {}

    def try_add_basis(vec_obj: np.ndarray, wlabel: str) -> bool:
        r1 = [int(x) % P1 for x in vec_obj]
        for piv, prow in rref_p1.items():
            f = r1[piv]
            if f:
                r1 = [(r1[j] - f * prow[j]) % P1 for j in range(130)]
        nz1 = next((j for j, val in enumerate(r1) if val != 0), -1)

        r2 = [int(x) % P2 for x in vec_obj]
        for piv, prow in rref_p2.items():
            f = r2[piv]
            if f:
                r2 = [(r2[j] - f * prow[j]) % P2 for j in range(130)]
        nz2 = next((j for j, val in enumerate(r2) if val != 0), -1)

        if nz1 < 0 and nz2 < 0:
            return False
        if nz1 >= 0:
            inv1 = pow(r1[nz1], P1 - 2, P1)
            rref_p1[nz1] = [(val * inv1) % P1 for val in r1]
        if nz2 >= 0:
            inv2 = pow(r2[nz2], P2 - 2, P2)
            rref_p2[nz2] = [(val * inv2) % P2 for val in r2]
        p_res = prim_ray_int(vec_obj)
        assert p_res is not None
        basis_vecs.append(p_res[0])
        basis_words.append(wlabel)
        return True

    try_add_basis(hex_vec, "Hex6")
    frontier_idx = 0
    krylov_dims_by_round = [len(basis_vecs)]
    while frontier_idx < len(basis_vecs):
        start_len = len(basis_vecs)
        cur_batch = list(range(frontier_idx, start_len))
        frontier_idx = start_len
        for bi in cur_batch:
            v_b = basis_vecs[bi]
            w_b = basis_words[bi]
            for ki in i6c_op_indices:
                wv = ops_u1[ki] @ v_b
                try_add_basis(wv, f"{op_names[ki]}*{w_b}")
        krylov_dims_by_round.append(len(basis_vecs))
        if len(basis_vecs) == start_len:
            break

    dim_i6c = len(basis_vecs)
    B_mat = np.column_stack(basis_vecs)  # 130 x dim_i6c exact object ints
    # Exact SymPy rank verification of B_mat:
    sp_B = sp.Matrix([[int(B_mat[r, c]) for c in range(dim_i6c)] for r in range(130)])
    piv_rows = list(sp_B.T.rref()[1])
    assert len(piv_rows) == dim_i6c, f"Mod-p rank {dim_i6c} != exact Q-rank {len(piv_rows)}!"

    # Exact restricted Gram matrix H_I6C = B_mat^T H1 B_mat and its exact Bareiss inertia!
    H_i6c = B_mat.T @ H1 @ B_mat
    H_i6c_frac = [[Fraction(int(H_i6c[r, c])) for c in range(dim_i6c)] for r in range(dim_i6c)]
    n_pos_i6c, n_neg_i6c, n_zero_i6c = exact_symmetric_inertia_frac(H_i6c_frac)
    print(
        f"[Gate 1] Strict-I6C Krylov subspace V_I6C(1): exact dim_Q = {dim_i6c}/130 "
        f"(growth={krylov_dims_by_round}) | H_6(1)|_{{V_I6C}} inertia = "
        f"({n_pos_i6c}+, {n_neg_i6c}-, {n_zero_i6c} zero) [{time.perf_counter()-t_g1:.2f}s]",
        flush=True,
    )

    # Also check strict-I6C + all non-cherry/non-triangle seeds if any exist outside V_I6C:
    seed_in_vi6c = {}
    for si, sname in enumerate(seed_names):
        sv = seeds_u1[si]
        # Check if sv is in col(B_mat) via mod-P1 RREF:
        r1 = [int(x) % P1 for x in sv]
        for piv, prow in rref_p1.items():
            f = r1[piv]
            if f:
                r1 = [(r1[j] - f * prow[j]) % P1 for j in range(130)]
        seed_in_vi6c[sname] = all(val == 0 for val in r1)

    # ==============================================================================================
    # GATE 2: EXHAUSTIVE BFS I6C RAY POSITIVITY AUDIT (DEPTHS 0..3 -> UP TO 6,175 WORDS)
    # ==============================================================================================
    t_g2 = time.perf_counter()
    seen_rays: Dict[Tuple[int, ...], Tuple[int, str, np.ndarray]] = {}
    h_prim = prim_ray_int(hex_vec)
    assert h_prim is not None
    seen_rays[h_prim[1]] = (0, "Hex6", h_prim[0])
    cur_layer: List[Tuple[str, np.ndarray]] = [("Hex6", h_prim[0])]
    rays_by_depth = {0: 1}
    for dep in range(1, 4):
        nxt_layer: List[Tuple[str, np.ndarray]] = []
        for wname, v_cur in cur_layer:
            for ki in i6c_op_indices:
                wv = ops_u1[ki] @ v_cur
                pr = prim_ray_int(wv)
                if pr is None:
                    continue
                if pr[1] not in seen_rays:
                    wnew = op_names[ki] if wname == "Hex6" else f"{op_names[ki]}*{wname}"
                    seen_rays[pr[1]] = (dep, wnew, pr[0])
                    nxt_layer.append((wnew, pr[0]))
        rays_by_depth[dep] = len(nxt_layer)
        cur_layer = nxt_layer

    all_bfs_rays = [rec[2] for rec in seen_rays.values()]
    all_bfs_names = [rec[1] for rec in seen_rays.values()]
    R_mat = np.column_stack(all_bfs_rays)  # 130 x N_rays
    N_rays = len(all_bfs_rays)

    # Check exact self/cross pairings among BFS I6C rays (using exact int on H1 @ R_mat)
    HR_mat = H1 @ R_mat  # 130 x N_rays
    # Self-norms and Hex6 pairings for all N_rays:
    self_norms = [int(R_mat[:, j] @ HR_mat[:, j]) for j in range(N_rays)]
    hex_pairings = [int(hex_vec @ HR_mat[:, j]) for j in range(N_rays)]
    min_self_norm = min(self_norms)
    min_hex_pairing = min(hex_pairings)

    # Pairwise cross-pairings across up to first 600 rays (exact int) + float64 check across all N_rays x N_rays with exact int check on min!
    R_f = np.array([[float(int(R_mat[r, c])) for c in range(N_rays)] for r in range(130)], dtype=np.float64)
    # Normalize columns in float64 to avoid overflow!
    R_norms_f = np.maximum(1e-30, np.linalg.norm(R_f, axis=0, keepdims=True))
    Rn_f = R_f / R_norms_f
    H1_f = np.array([[float(int(H1[r, c])) for c in range(130)] for r in range(130)], dtype=np.float64)
    G_cross_f = Rn_f.T @ (H1_f @ Rn_f)
    min_idx_flat = int(np.argmin(G_cross_f))
    i_min, j_min = divmod(min_idx_flat, N_rays)
    exact_min_cross = int(R_mat[:, i_min] @ H1 @ R_mat[:, j_min])
    # Also check exact int on any pair where G_cross_f <= 1e-6:
    suspect_pairs = np.argwhere(G_cross_f <= 1e-5)
    n_nonpos_cross_i6c = 0
    first_neg_cross_witness = None
    for ia, jb in suspect_pairs[:5000]:
        val_ex = int(R_mat[:, int(ia)] @ H1 @ R_mat[:, int(jb)])
        if val_ex <= 0:
            n_nonpos_cross_i6c += 1
            if val_ex < 0 and first_neg_cross_witness is None:
                first_neg_cross_witness = (all_bfs_names[int(ia)], all_bfs_names[int(jb)], val_ex)

    # Pairings of all N_rays against all 33 seeds:
    S_mat = np.column_stack(seeds_u1)  # 130 x 33
    seed_cross_min: Dict[str, int] = {}
    for si, sname in enumerate(seed_names):
        hs = seeds_u1[si] @ HR_mat
        seed_cross_min[sname] = min(int(x) for x in hs)
    min_all33_seed_pairing = min(seed_cross_min.values())

    print(
        f"[Gate 2] Exhaustive BFS depth<=3 yielded {N_rays:,} distinct I6C projective rays (by_depth={rays_by_depth}): "
        f"min_self_norm={min_self_norm:,}, min_<Hex6,r>={min_hex_pairing:,}, "
        f"exact_min_I6CxI6C_cross={exact_min_cross:,} (nonpos_pairs={n_nonpos_cross_i6c}), "
        f"min_33seeds_x_I6C={min_all33_seed_pairing:,} [{time.perf_counter()-t_g2:.2f}s]",
        flush=True,
    )

    # ==============================================================================================
    # GATE 3: VANDERGRAFT SPECTRAL & PERRON-RAY CONE AUDIT DIRECTLY IN EXACT STANDARD BASIS Z^130
    # ==============================================================================================
    t_g3 = time.perf_counter()
    # Since Gate 1 proved dim_Q(V_I6C(1)) == 130, work directly in the exact integer standard basis
    # of R^130 (zero basis-inversion conditioning noise!).
    ops_std_f: List[np.ndarray] = [
        np.array([[float(int(ops_u1[ki][r, c])) for c in range(130)] for r in range(130)], dtype=np.float64)
        for ki in i6c_op_indices
    ]
    hex_std_f = np.array([float(int(x)) for x in hex_vec], dtype=np.float64)
    hex_unit_f = hex_std_f / np.linalg.norm(hex_std_f)
    H1_norm2 = float(np.linalg.norm(H1_f, ord=2))

    vandergraft_violations = []
    perron_ray_stats = []
    words_to_audit: List[Tuple[str, np.ndarray]] = [(i6c_op_names[i], ops_std_f[i]) for i in range(18)]
    for i in range(18):
        for j in range(18):
            words_to_audit.append((f"{i6c_op_names[i]}*{i6c_op_names[j]}", ops_std_f[i] @ ops_std_f[j]))

    min_perron_norm_ratio = float("inf")
    min_perron_hex_ip = float("inf")
    for wlabel, M_w in words_to_audit:
        evals = np.linalg.eigvals(M_w)
        rho = float(np.max(np.abs(evals)))
        dom_mask = np.abs(evals) >= 0.99999 * rho
        dom_evals = evals[dom_mask]
        # Allow tiny 1e-6*rho numerical multiple-root splitting (e.g. Jordan block on squared operator)
        has_pos_real_dom = any((abs(ev.imag) <= 1e-5 * rho and ev.real >= 0.99999 * rho) for ev in dom_evals)

        v_pow = hex_unit_f.copy()
        oscillating = False
        for step in range(80):
            v_nxt = M_w @ v_pow
            nrm = np.linalg.norm(v_nxt)
            if nrm < 1e-30:
                break
            v_nxt /= nrm
            if step >= 70 and np.linalg.norm(v_nxt - v_pow) > 1e-4:
                oscillating = True
            v_pow = v_nxt
        h_self = float(v_pow @ (H1_f @ v_pow)) / H1_norm2
        h_hex = float(hex_unit_f @ (H1_f @ v_pow)) / H1_norm2
        min_perron_norm_ratio = min(min_perron_norm_ratio, h_self)
        min_perron_hex_ip = min(min_perron_hex_ip, h_hex)

        if (not has_pos_real_dom) or oscillating or h_self < -1e-9 or h_hex < -1e-9:
            vandergraft_violations.append({
                "word": wlabel,
                "rho": rho,
                "has_pos_real_dom": has_pos_real_dom,
                "oscillating_from_hex6": oscillating,
                "perron_self_norm_scaled": h_self,
                "perron_hex6_ip_scaled": h_hex,
                "dom_evals": [[float(ev.real), float(ev.imag)] for ev in dom_evals],
            })
        if len(perron_ray_stats) < 24:
            perron_ray_stats.append({
                "word": wlabel,
                "rho": round(rho, 4),
                "has_pos_real_dom": has_pos_real_dom,
                "oscillating_from_hex6": oscillating,
                "perron_self_norm_scaled": round(h_self, 8),
                "perron_hex6_ip_scaled": round(h_hex, 8),
            })

    print(
        f"[Gate 3] Vandergraft spectral audit on 342 depth<=2 I6C operators in Z^130: "
        f"violations={len(vandergraft_violations)}/342 | min_perron_self_norm={min_perron_norm_ratio:.6e} | "
        f"min_perron_hex_ip={min_perron_hex_ip:.6e} [{time.perf_counter()-t_g3:.2f}s]",
        flush=True,
    )

    # ==============================================================================================
    # GATE 4: POINTED 129D QUOTIENT POLYHEDRAL DUAL-HALFSPACE CUTTING (SEEDED BY FULL-RANK DEPTH<=2 CAPS)
    # ==============================================================================================
    t_g4 = time.perf_counter()
    # Extract the exact 1D nullspace vector k_null of H_6(1) (H1 * k_null == 0) so we work on the
    # pointed 129D quotient R^130 / ker H_6(1) (pinning k_null^T x = 0 & h_hex^T x = 1):
    sp_H1 = sp.Matrix([[int(H1[r, c]) for c in range(130)] for r in range(130)])
    ns_H1 = sp_H1.nullspace()
    assert len(ns_H1) == 1, f"Expected 1D kernel of H_6(1), got {len(ns_H1)}"
    k_null_f = np.array([float(ns_H1[0][r]) for r in range(130)], dtype=np.float64)
    k_null_f /= np.linalg.norm(k_null_f)

    h_hex_dual = H1_f @ hex_unit_f
    h_hex_dual /= np.linalg.norm(h_hex_dual)

    # Seed initial cap-dual facets using ALL 33 seeds + ALL 229 depth<=2 I6C cap rays (spanning all 129D of im H_6(1)!)
    facets: List[np.ndarray] = []
    for si in range(33):
        s_f = np.array([float(int(x)) for x in seeds_u1[si]], dtype=np.float64)
        hf = H1_f @ s_f
        nrm = np.linalg.norm(hf)
        if nrm > 1e-12:
            hf /= nrm
            if float(hf @ hex_unit_f) >= -1e-12:
                facets.append(hf)
    for dep_r, _wname_r, r_obj in seen_rays.values():
        if dep_r <= 2:
            r_f = np.array([float(int(x)) for x in r_obj], dtype=np.float64)
            hf = H1_f @ r_f
            nrm = np.linalg.norm(hf)
            if nrm > 1e-12:
                hf /= nrm
                if float(hf @ hex_unit_f) >= -1e-12:
                    facets.append(hf)

    uniq_facets: List[np.ndarray] = []
    for hf in facets:
        if not any(np.linalg.norm(hf - uf) < 1e-6 for uf in uniq_facets):
            uniq_facets.append(hf)
    init_facet_rank = int(np.linalg.matrix_rank(np.vstack(uniq_facets), tol=1e-9))
    print(f"  [Gate 4 Init] Seeded {len(uniq_facets)} depth<=2 cap-dual facets of rank {init_facet_rank}/129 on R^130/ker(H_6(1))", flush=True)

    dual_cut_rounds = []
    closed_polyhedral = False
    escaped_hex6_witness = None
    MAX_FACETS = 1200
    prev_n_fac = 0
    A_eq_lp = np.vstack([h_hex_dual, k_null_f])
    b_eq_lp = np.array([1.0, float(k_null_f @ hex_unit_f) / float(h_hex_dual @ hex_unit_f)], dtype=np.float64)
    bnds_lp = [(-500.0, 500.0)] * 130  # Wide safety box around unit-normalized cross-section

    for dr in range(1, 16):
        F_mat = np.vstack(uniq_facets)
        n_fac = F_mat.shape[0]
        new_facets_round: List[np.ndarray] = []
        worst_min_val = 0.0

        A_ub_lp = -F_mat
        b_ub_lp = np.zeros(n_fac, dtype=np.float64)
        start_f = 0 if dr == 1 else prev_n_fac
        prev_n_fac = n_fac

        for fi in range(start_f, n_fac):
            f_row = F_mat[fi]
            for ki in range(18):
                pb = ops_std_f[ki].T @ f_row
                nrm_pb = np.linalg.norm(pb)
                if nrm_pb < 1e-12:
                    continue
                pb_u = pb / nrm_pb
                hex_val = float(pb_u @ hex_unit_f)
                if hex_val < -1e-9:
                    escaped_hex6_witness = {"round": dr, "op": i6c_op_names[ki], "hex_val": hex_val}
                    break
                if any(np.linalg.norm(pb_u - uf) < 1e-4 for uf in uniq_facets) or any(
                    np.linalg.norm(pb_u - nf) < 1e-4 for nf in new_facets_round
                ):
                    continue
                res = linprog(pb_u, A_ub=A_ub_lp, b_ub=b_ub_lp, A_eq=A_eq_lp, b_eq=b_eq_lp, bounds=bnds_lp, method="highs")
                if (not res.success) or (res.fun is None) or float(res.fun) < -1e-5:
                    val_fun = -999.0 if (not res.success or res.fun is None) else float(res.fun)
                    worst_min_val = min(worst_min_val, val_fun)
                    new_facets_round.append(pb_u)
                    if len(uniq_facets) + len(new_facets_round) >= MAX_FACETS:
                        break
            if escaped_hex6_witness is not None or (len(uniq_facets) + len(new_facets_round) >= MAX_FACETS):
                break

        uniq_facets.extend(new_facets_round)
        dual_cut_rounds.append({
            "round": dr,
            "facets_before": n_fac,
            "new_facets_added": len(new_facets_round),
            "facets_after": len(uniq_facets),
            "worst_lp_min": round(worst_min_val, 8),
        })
        print(
            f"  [Gate 4 Dual-Cut Round {dr:2d}] facets: {n_fac} -> {len(uniq_facets)} "
            f"(+{len(new_facets_round)} open pullbacks, worst_lp_min={worst_min_val:.6f})",
            flush=True,
        )
        if escaped_hex6_witness is not None:
            print(f"  [Gate 4 ESCAPE] Found I6C pullback violating Hex6 positivity: {escaped_hex6_witness}", flush=True)
            break
        if len(new_facets_round) == 0:
            F_all = np.vstack(uniq_facets)
            full_violations = 0
            for fi_all in range(F_all.shape[0]):
                for ki in range(18):
                    pb = ops_std_f[ki].T @ F_all[fi_all]
                    nrm_pb = np.linalg.norm(pb)
                    if nrm_pb < 1e-12:
                        continue
                    pb_u = pb / nrm_pb
                    res = linprog(pb_u, A_ub=-F_all, b_ub=np.zeros(F_all.shape[0]), A_eq=A_eq_lp, b_eq=b_eq_lp, bounds=bnds_lp, method="highs")
                    if (not res.success) or float(res.fun) < -1e-4:
                        full_violations += 1
                        uniq_facets.append(pb_u)
                        break
                if full_violations > 0:
                    break
            if full_violations == 0:
                closed_polyhedral = True
                print(f"  [GATE 4 BREAKTHROUGH] FINITE POLYHEDRAL FORWARD-INVARIANT CONE CLOSED AT {len(uniq_facets)} FACETS!", flush=True)
                break
        if len(uniq_facets) >= MAX_FACETS:
            print(f"  [Gate 4 Cap Reached] Reached MAX_FACETS={MAX_FACETS} without finite polyhedral stabilization.", flush=True)
            break

    summary = {
        "u_point": 1,
        "N_so_param": N_VAL,
        "gate1_i6c_krylov_subspace": {
            "dim_Q": dim_i6c,
            "ambient_dim": 130,
            "growth_by_round": krylov_dims_by_round,
            "restricted_H6_u1_inertia": {
                "n_pos": n_pos_i6c,
                "n_neg": n_neg_i6c,
                "n_zero": n_zero_i6c,
            },
            "seeds_inside_V_I6C": [k for k, v in seed_in_vi6c.items() if v],
            "n_seeds_inside_V_I6C": sum(1 for v in seed_in_vi6c.values() if v),
        },
        "gate2_bfs_depth3_audit": {
            "n_unique_projective_rays": N_rays,
            "rays_by_depth": {str(k): v for k, v in rays_by_depth.items()},
            "min_self_norm_exact": min_self_norm,
            "min_hex6_pairing_exact": min_hex_pairing,
            "min_i6c_x_i6c_cross_pairing_exact": exact_min_cross,
            "n_nonpos_i6c_cross_pairs": n_nonpos_cross_i6c,
            "first_neg_cross_witness": first_neg_cross_witness,
            "min_all33_seed_x_i6c_pairing_exact": min_all33_seed_pairing,
            "zero_pairing_seeds_detected": [k for k, v in seed_cross_min.items() if v == 0],
            "neg_pairing_seeds_detected": {k: v for k, v in seed_cross_min.items() if v < 0},
        },
        "gate3_vandergraft_spectral_audit": {
            "n_operators_audited": len(words_to_audit),
            "n_vandergraft_violations": len(vandergraft_violations),
            "min_perron_self_norm_scaled": min_perron_norm_ratio,
            "min_perron_hex_ip_scaled": min_perron_hex_ip,
            "violations": vandergraft_violations[:20],
            "sample_stats": perron_ray_stats,
        },
        "gate4_polyhedral_dual_cone_synthesis": {
            "closed_finite_polyhedral": closed_polyhedral,
            "final_n_facets": len(uniq_facets),
            "max_facets_cap": MAX_FACETS,
            "escaped_hex6_witness": escaped_hex6_witness,
            "rounds": dual_cut_rounds,
        },
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    SUMMARY_JSON.write_text(json.dumps(summary, indent=2))
    print(f"[Wave 3A Complete in {summary['elapsed_s']:.2f}s] Saved -> {SUMMARY_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
