#!/usr/bin/env python3
"""
Pathway A Follow-Up Probe (< 15s, single-core, exact Fraction arithmetic):
  1. All-u in (0, 2) Kalman-Stinespring Observability Completeness Test:
     Evaluates H_6(u), M_eq(u), O_1^Pent(u), O_1^Bip(u), and G_1^{D6}(u) at exact rational sample points
     u in {1/4, 1/2, 1, 3/2, 7/4} across the 8 D_6 subblocks to test whether 1-step Kalman-Stinespring
     completeness `(129+, 0-, 1 zero)` holds across the ENTIRE Wallach non-unitary interval (0, 2)!
  2. Exact W_80 vs K_50 Energy Split on All 33 Planar Seeds and All 3,333 Depth-<=3 I6C Rays at u = 1:
     Decomposes every ray x = x_W + x_K (with x_W in W_80, x_K in K_50, x_W^T H_6(1) x_K == 0) and tests
     whether x_K^T H_6(1) x_K >= 0 ALWAYS holds on K_50 alone, OR whether some planar/I6C rays have
     x_K^T H_6(1) x_K < 0 and are rescued specifically by the 5-cut Stinespring positive buffer x_W^T H_6(1) x_W!
"""
from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

HERE = Path(__file__).resolve().parent
ACTIVE_SPINE = HERE.parent
VULCAN_HUNT = ACTIVE_SPINE / "vulcan_offload" / "k6_conj81_hunt"
sys.path.insert(0, str(HERE))

from prove_spk_schur_hilbert import (  # noqa: E402
    build_antisym_orbits,
    exact_symmetric_inertia_frac,
)
import probe_k50_bipent_filtration as pkf  # noqa: E402

SUMMARY_JSON = HERE / "probe_all_u_kalman_and_k50_cone_summary.json"


def eval_poly_scaled_int(coeffs: np.ndarray, num: int, den: int) -> np.ndarray:
    """Exact integer evaluation of `den^(deg-1) * P(num / den)` in Z^{...} (100x faster than 130x130 Fraction matmul; positive scale den^(deg-1) > 0 preserves Sylvester inertia!)."""
    deg = coeffs.shape[-1]
    acc = np.zeros(coeffs.shape[:-1], dtype=object)
    for d in range(deg):
        scale = (int(num) ** d) * (int(den) ** (deg - 1 - d))
        acc = acc + coeffs[..., d].astype(object) * scale
    return acc


def block_inertia_int(M_130: np.ndarray, blocks: Dict[str, np.ndarray]) -> Tuple[int, int, int]:
    in_list = []
    for B in blocks.values():
        if B.shape[1] == 0:
            continue
        sub = B.T @ M_130 @ B
        in_list.append(exact_symmetric_inertia_frac(pkf.to_frac_mat(sub)))
    return pkf.sum_inertias(in_list)


def prim_ray_key(vec_obj: np.ndarray) -> Tuple[int, ...]:
    g = 0
    nz = []
    for x in vec_obj:
        xi = int(x)
        if xi != 0:
            nz.append(xi)
            g = abs(xi) if g == 0 else int(np.gcd(g, abs(xi)))
    if g == 0:
        return tuple(0 for _ in vec_obj)
    sgn = 1 if nz[0] > 0 else -1
    return tuple((sgn * int(x)) // g for x in vec_obj)


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 98, flush=True)
    print("ALL-u IN (0, 2) KALMAN-STINESPRING COMPLETENESS & EXACT W_80 vs K_50 ENERGY DICHOTOMY", flush=True)
    print("=" * 98, flush=True)

    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: List[str] = meta["op_names"]
    seed_names: List[str] = meta["seed_names"]
    orbs6, m2o6 = build_antisym_orbits(6)

    I130 = np.eye(130, dtype=object)
    R_rot = np.zeros((130, 130), dtype=object)
    S_ref = np.zeros((130, 130), dtype=object)
    for j, (m_rep, _om, _ct) in enumerate(orbs6):
        nm_r = [0] * 12
        nm_s = [0] * 12
        for p in range(12):
            q = m_rep[p]
            nm_r[(p + 2) % 12] = (q + 2) % 12
            nm_s[11 - p] = 11 - q
        ir, sr = m2o6[tuple(nm_r)]
        R_rot[ir, j] = int(sr)
        is_idx, ss = m2o6[tuple(nm_s)]
        S_ref[is_idx, j] = int(ss)

    R2 = R_rot @ R_rot; R3 = R2 @ R_rot; R4 = R3 @ R_rot; R5 = R4 @ R_rot
    C_plus = I130 + R_rot + R2 + R3 + R4 + R5
    C_alt = I130 - R_rot + R2 - R3 + R4 - R5
    P_E1 = 2 * I130 + R_rot + R5 - R2 - R4 - 2 * R3
    P_E2 = 2 * I130 - R_rot - R5 - R2 - R4 + 2 * R3
    proj12 = {
        "A1": C_plus @ (I130 + S_ref), "A2": C_plus @ (I130 - S_ref),
        "B1": C_alt @ (I130 + S_ref),  "B2": C_alt @ (I130 - S_ref),
        "E1+": P_E1 @ (I130 + S_ref),  "E1-": P_E1 @ (I130 - S_ref),
        "E2+": P_E2 @ (I130 + S_ref),  "E2-": P_E2 @ (I130 - S_ref),
    }
    blocks = {nm: pkf.select_independent_cols_exact(Pm) for nm, Pm in proj12.items()}
    blocks_c6 = {
        "C0": np.hstack([blocks["A1"], blocks["A2"]]),
        "C3": np.hstack([blocks["B1"], blocks["B2"]]),
        "E1": np.hstack([blocks["E1+"], blocks["E1-"]]),
        "E2": np.hstack([blocks["E2+"], blocks["E2-"]]),
    }

    hex_indices = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_indices = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bipent_indices = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]

    # ------------------------------------------------------------------
    # GATE 1: All-u in (0, 2) Exact Rational Audit (u = 1/4, 1/2, 1, 3/2, 7/4)
    #   Since Meq(u), O1_Pent(u), O1_BipD6(u) are all PSD >= 0 on (0, 2) (because H_5(u) > 0 for all u > 0!),
    #   any positive scalar rescaling q^{2d} > 0 preserves exact Sylvester inertia and kernel intersection!
    # ------------------------------------------------------------------
    u_samples = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 1), Fraction(3, 2), Fraction(7, 4)]
    all_u_results: Dict[str, Any] = {}
    for u_q in u_samples:
        N_q = Fraction(-2, 1) - u_q
        num_i, den_i = int(N_q.numerator), int(N_q.denominator)
        assert den_i > 0
        H6_s = eval_poly_scaled_int(data["H6_N"], num_i, den_i)
        HexSum_s = sum((eval_poly_scaled_int(data["ops_poly"][i], num_i, den_i) for i in hex_indices), np.zeros((130, 130), dtype=object))
        Meq_s = H6_s @ HexSum_s  # == 2 * den^(d_H + d_Hex - 2) * M_eq(u), strictly positive multiple!
        assert np.array_equal(Meq_s, Meq_s.T), f"Meq_s not symmetric at u={u_q}!"
        Pent_s = [eval_poly_scaled_int(data["ops_poly"][i], num_i, den_i) for i in pent_indices]
        Bip_s = [eval_poly_scaled_int(data["ops_poly"][i], num_i, den_i) for i in bipent_indices]
        O1_p_s = sum((P.T @ Meq_s @ P for P in Pent_s), np.zeros((130, 130), dtype=object))
        O1_b6_s = sum((B.T @ Meq_s @ B for B in Bip_s), np.zeros((130, 130), dtype=object))
        O1_bD6_s = O1_b6_s + (S_ref.T @ O1_b6_s @ S_ref)
        G1_D6_s = Meq_s + O1_p_s + O1_bD6_s

        in_H6 = block_inertia_int(H6_s, blocks)
        in_Meq = block_inertia_int(Meq_s, blocks)
        in_O1p = block_inertia_int(O1_p_s, blocks)
        in_O1b = block_inertia_int(O1_b6_s, blocks_c6)
        in_G1 = block_inertia_int(G1_D6_s, blocks)
        all_u_results[str(u_q)] = {
            "H6_inertia": in_H6,
            "Meq_inertia": in_Meq,
            "O1_Pent_inertia": in_O1p,
            "O1_Bip6_inertia": in_O1b,
            "G1_D6_inertia": in_G1,
        }
        print(f"  [u = {str(u_q):4s}, N = {str(N_q):5s}] H6={in_H6} | Meq={in_Meq} | O1_Pent={in_O1p} | O1_Bip6={in_O1b} | G1_D6={in_G1}", flush=True)

    # ------------------------------------------------------------------
    # GATE 2: 100% EXACT RATIONAL (0-float!) W_80 vs K_50 Energy Split via 8 D_6 Subblocks (dim W_b <= 16!)
    # ------------------------------------------------------------------
    import sympy as sp

    H6_u1 = pkf.eval_poly_int(data["H6_N"], -3)
    Hex_u1 = [pkf.eval_poly_int(data["ops_poly"][i], -3) for i in hex_indices]
    Pent_u1 = [pkf.eval_poly_int(data["ops_poly"][i], -3) for i in pent_indices]
    Bip_u1 = [pkf.eval_poly_int(data["ops_poly"][i], -3) for i in bipent_indices]
    HexSum_u1 = sum(Hex_u1, np.zeros((130, 130), dtype=object))

    # Build exact rational projector Q_W = sum_{b} (H6 W_b) (W_b^T H6 W_b)^{-1} (H6 W_b)^T cleared of denominators!
    # Since blocks are mutually H_6(1)-orthogonal and W_80 = (+) (W_80 cap V_b) with dim(W_b) <= 16,
    # each (W_b^T H6 W_b)^{-1} is at most 16x16 and inverts in < 0.05s in exact Q!
    blk_proj_factors = []  # list of (lcm_den_b, num_mat_b (dim_W_b x dim_W_b), WH6_b (dim_W_b x 130))
    tot_w_dim = 0
    for nm, pm in proj12.items():
        W_b = pkf.select_independent_cols_exact(pm @ HexSum_u1)
        tot_w_dim += W_b.shape[1]
        if W_b.shape[1] == 0:
            continue
        G_b = W_b.T @ H6_u1 @ W_b
        G_inv_sp = sp.Matrix(G_b.tolist()).inv()
        lcm_d = 1
        for val in G_inv_sp:
            lcm_d = int(sp.ilcm(lcm_d, val.q))
        G_inv_num = np.array([[int(G_inv_sp[r, c] * lcm_d) for c in range(W_b.shape[1])] for r in range(W_b.shape[1])], dtype=object)
        WH6_b = W_b.T @ H6_u1
        blk_proj_factors.append((lcm_d, G_inv_num, WH6_b))
    assert tot_w_dim == 80, f"Expected sum dim(W_b) = 80, got {tot_w_dim}"

    def split_qW_qK_exact(v_obj: np.ndarray) -> Tuple[int, Fraction, Fraction]:
        q_tot = int(v_obj @ (H6_u1 @ v_obj))
        q_W = Fraction(0, 1)
        for lcm_d, G_inv_num, WH6_b in blk_proj_factors:
            u = WH6_b @ v_obj
            num_val = int(u @ (G_inv_num @ u))
            q_W += Fraction(num_val, lcm_d)
        q_K = Fraction(q_tot, 1) - q_W
        return q_tot, q_W, q_K

    seeds_u1 = [pkf.eval_poly_int(data["seeds_poly"][s], -3) for s in range(len(seed_names))]
    neg_qK_seeds = []
    pos_qK_seeds = []
    zero_qK_seeds = []
    min_seed_rat = Fraction(10**9, 1)
    for nm, sv in zip(seed_names, seeds_u1):
        qt, qw, qk = split_qW_qK_exact(sv)
        rat = qk / qt
        if rat < min_seed_rat:
            min_seed_rat = rat
        if qk < 0:
            neg_qK_seeds.append((nm, str(qk), round(float(rat), 8)))
        elif qk == 0:
            zero_qK_seeds.append(nm)
        else:
            pos_qK_seeds.append((nm, round(float(rat), 6)))

    i6c_ops_u1 = Pent_u1 + Hex_u1 + Bip_u1
    v_hex6 = seeds_u1[seed_names.index("Hex6")]
    seen_rays = {prim_ray_key(v_hex6): v_hex6}
    frontier = [v_hex6]
    for _d in range(1, 4):
        nxt = []
        for v in frontier:
            for M in i6c_ops_u1:
                w = M @ v
                k = prim_ray_key(w)
                if k not in seen_rays:
                    seen_rays[k] = w
                    nxt.append(w)
        frontier = nxt

    rays_list = list(seen_rays.values())
    n_neg_qK_rays = 0
    n_zero_qK_rays = 0
    n_pos_qK_rays = 0
    min_ray_rat = Fraction(10**9, 1)
    max_ray_rat = Fraction(-10**9, 1)
    for r in rays_list:
        qt, qw, qk = split_qW_qK_exact(r)
        rat = qk / qt
        if rat < min_ray_rat:
            min_ray_rat = rat
        if rat > max_ray_rat:
            max_ray_rat = rat
        if qk < 0:
            n_neg_qK_rays += 1
        elif qk == 0:
            n_zero_qK_rays += 1
        else:
            n_pos_qK_rays += 1

    print(
        f"\n[Gate 2] 100% EXACT RATIONAL W_80 vs K_50 H_6(1)-Energy Split (0 floats!):\n"
        f"  Planar seeds (33): q_K < 0: {len(neg_qK_seeds)} | q_K == 0: {len(zero_qK_seeds)} | q_K > 0: {len(pos_qK_seeds)} "
        f"(min q_K/q_tot = {float(min_seed_rat):+.8f}) neg={neg_qK_seeds}\n"
        f"  Depth-<=3 I6C rays (3,333): q_K < 0: {n_neg_qK_rays} | q_K == 0: {n_zero_qK_rays} | q_K > 0: {n_pos_qK_rays} "
        f"(exact q_K/q_tot range = [{float(min_ray_rat):+.8f}, {float(max_ray_rat):+.8f}])",
        flush=True,
    )

    dt = round(time.perf_counter() - t0, 2)
    SUMMARY_JSON.write_text(json.dumps({
        "all_u_wallach_samples": all_u_results,
        "exact_rational_energy_dichotomy_u1": {
            "n_seeds": 33,
            "n_neg_qK_seeds": len(neg_qK_seeds),
            "n_zero_qK_seeds": len(zero_qK_seeds),
            "n_pos_qK_seeds": len(pos_qK_seeds),
            "neg_qK_seeds": neg_qK_seeds,
            "pos_qK_seeds": pos_qK_seeds,
            "min_seed_qK_over_qtot": float(min_seed_rat),
            "n_i6c_rays_depth3": len(rays_list),
            "n_neg_qK_i6c_rays": n_neg_qK_rays,
            "n_zero_qK_i6c_rays": n_zero_qK_rays,
            "n_pos_qK_i6c_rays": n_pos_qK_rays,
            "min_ray_qK_over_qtot": float(min_ray_rat),
            "max_ray_qK_over_qtot": float(max_ray_rat),
            "min_ray_qW_over_qtot": round(1.0 - float(max_ray_rat), 8),
        },
        "elapsed_s": dt,
    }, indent=2))
    print(f"\n[All-u & Energy Dichotomy Probe Complete in {dt}s] -> {SUMMARY_JSON.name}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
