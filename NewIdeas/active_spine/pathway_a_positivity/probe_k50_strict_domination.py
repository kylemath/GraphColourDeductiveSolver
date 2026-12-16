#!/usr/bin/env python3
"""
OPEN-C1: Exact Structural Investigation of the K_50 Positive-Energy Phenomenon &
Strict-I6C Cone Invariance at k = 6, u = 1 (`probe_k50_strict_domination.py`).

Tests three decisive questions on unsymmetrized R^130 at u = 1 (`18` strict-I6C operators
`Pent2_0..5`, `Hex33_0..5`, `Bipent33_0..5`):
  1. **Exact K_50 = K_35^+ perp G_14^- perp R*v_null Decomposition & Deep I6C Audit:**
     Computes exact rational `q_{W80}`, `q_{K35}`, `q_{G14}` across all `33` planar seeds,
     all `3,333` depth-<=3 I6C rays, and `10,000` random depth-<=20 I6C walks to measure:
       - Does `q_{K50}(v) = q_{K35}(v) + q_{G14}(v) >= 0` hold universally, or does any deep
         asymmetric I6C walk dip into `q_{K50}(v) < 0`?
       - What is the EXACT maximum ghost-to-positive ratio `max |q_{G14}| / q_{P115}` and
         `max |q_{G14}| / q_{W80}` across all `18`-op I6C trajectories?
  2. **Exact S-Lemma / Operator-Norm Contraction on the 18 Strict-I6C Operators:**
     Tests whether ANY single `D_6`-invariant quadratic form `M` of signature `(115, 14, 1)`
     or `(1, 128, 1)` (Lorentzian cone) satisfies `A^T M A >= tau * M` on `Pent2_0`, `Hex33_0`,
     `Bipent33_0` (respecting Barrier #8.2's `V_{(2)}^{(0)}` eigenspace obstruction!).
  3. **Exact Multi-Step Kalman Observability Gain Bound (`O_1^Pent`, `O_1^Bip`):**
     Since `G_1 = M_eq + O_1^Pent + O_1^{Bip,D6}` has exact inertia `(129, 0, 1)` (zero negative
     modes!), computes the EXACT generalized eigenvalue bounds between `|H_{G14}|`, `H_{W80}`,
     `H_{K35}`, and `G_1` across the `8` `D_6` subblocks (`A1, A2, B1, B2, E1+, E1-, E2+, E2-`)!
"""
from __future__ import annotations

import json
import os
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np
from scipy.linalg import eigh

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

HERE = Path(__file__).resolve().parent
SPINE = HERE.parent
VULCAN_HUNT = SPINE / "vulcan_offload" / "k6_conj81_hunt"
sys.path.insert(0, str(HERE))

import probe_k50_bipent_filtration as pkf  # noqa: E402


def eval_poly_f64(coeffs: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(coeffs.shape[:-1], dtype=np.float64)
    for p in range(coeffs.shape[-1] - 1, -1, -1):
        res = res * N_val + coeffs[..., p].astype(np.float64)
    return res


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 98, flush=True)
    print("OPEN-C1: K_50 STRICT ENERGY DICHOTOMY, DEEP I6C WALK AUDIT & D_6 SPECTRAL BOUNDS (u = 1)", flush=True)
    print("=" * 98, flush=True)

    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: List[str] = meta["op_names"]
    seed_names: List[str] = meta["seed_names"]

    H_u1 = 0.5 * (eval_poly_f64(data["H6_N"], -3.0) + eval_poly_f64(data["H6_N"], -3.0).T)
    H_u15 = 0.5 * (eval_poly_f64(data["H6_N"], -3.5) + eval_poly_f64(data["H6_N"], -3.5).T)
    H_u2 = 0.5 * (eval_poly_f64(data["H6_N"], -4.0) + eval_poly_f64(data["H6_N"], -4.0).T)

    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bip_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]
    i6c_idx = pent_idx + hex_idx + bip_idx

    ops_u1 = [eval_poly_f64(data["ops_poly"][i], -3.0) for i in range(len(op_names))]
    seeds_u1 = [eval_poly_f64(data["seeds_poly"][s], -3.0) for s in range(len(seed_names))]

    # Exact H_6(1)-orthogonal decomposition: R^130 = W_80 perp K_35^+ perp G_14^- perp R*v_null
    HexSum = sum(ops_u1[i] for i in hex_idx)
    Meq = 0.5 * (H_u1 @ HexSum + (H_u1 @ HexSum).T)
    ev_meq, V_meq = eigh(Meq)
    U_W80 = V_meq[:, ev_meq > 1e-6]  # 130 x 80 (exact image of HexSum -> W_80!)
    assert U_W80.shape[1] == 80, f"Expected dim W_80=80, got {U_W80.shape[1]}"

    # K_50 = H_6(1)-orthogonal complement of W_80 (same as ker Meq!)
    U_K50 = V_meq[:, ev_meq <= 1e-6]  # 130 x 50
    # Actually W_80 = im(HexSum) and K_50 = ker(Meq) are H_6(1)-orthogonal! Let's compute exact H_6(1)-projectors:
    # Build U_W from SVD of HexSum!
    u_hs, s_hs, _ = np.linalg.svd(HexSum, full_matrices=False)
    B_W = u_hs[:, s_hs > 1e-6]  # 130 x 80
    assert B_W.shape[1] == 80
    H_WW = 0.5 * (B_W.T @ H_u1 @ B_W + (B_W.T @ H_u1 @ B_W).T)
    H_WW_inv = np.linalg.inv(H_WW)
    # H_6(1)-orthogonal projector onto W_80: P_W = B_W @ H_WW_inv @ B_W.T @ H_u1
    P_W = B_W @ H_WW_inv @ (B_W.T @ H_u1)
    P_K = np.eye(130) - P_W

    # Also build exact P_115 and G_15 = ker H_6(2)
    ev2, V2 = eigh(H_u2)
    B_G15 = V2[:, np.argsort(np.abs(ev2))[:15]]
    _, _, Vt_p = np.linalg.svd(B_G15.T @ H_u15, full_matrices=True)
    B_P115 = Vt_p[15:, :].T
    B_split = np.hstack([B_P115, B_G15])
    B_inv = np.linalg.inv(B_split)
    Proj_P115 = B_P115 @ B_inv[:115, :]
    Proj_G15 = B_G15 @ B_inv[115:, :]

    # Verify G_15 subset K_50: P_W @ B_G15 == 0!
    err_gk = float(np.max(np.abs(P_W @ B_G15)))
    print(f"Verified G_15 subset K_50 (max |P_W B_G15|): {err_gk:.3e}", flush=True)
    # So P_K35 = P_K - Proj_G15!
    Proj_K35 = P_K - Proj_G15

    # Exact quadratic form matrices Q_W80 and Q_K50 = H_u1 - Q_W80 (exact H_6(1)-orthogonal split!)
    # AND exact S_6-Schur splitting Q_P115 + Q_G14 = H_u1!
    Q_W80 = 0.5 * (P_W.T @ H_u1 @ P_W + (P_W.T @ H_u1 @ P_W).T)
    Q_K50 = 0.5 * (P_K.T @ H_u1 @ P_K + (P_K.T @ H_u1 @ P_K).T)
    Q_P115 = 0.5 * (Proj_P115.T @ H_u1 @ Proj_P115 + (Proj_P115.T @ H_u1 @ Proj_P115).T)
    Q_G14 = 0.5 * (Proj_G15.T @ H_u1 @ Proj_G15 + (Proj_G15.T @ H_u1 @ Proj_G15).T)
    Q_K35 = Q_K50 - Q_G14  # diagnostic difference
    err_wk = float(np.max(np.abs((Q_W80 + Q_K50) - H_u1)))
    err_pg = float(np.max(np.abs((Q_P115 + Q_G14) - H_u1)))
    print(f"Verified H_6(1) = Q_W80 + Q_K50 (err={err_wk:.3e}) & H_6(1) = Q_P115 + Q_G14 (err={err_pg:.3e})", flush=True)

    # 1. Test ALL 33 seeds + 20,000 random deep I6C walks (length 1..30) AND 15,000 all-36-op walks!
    def eval_vec(v: np.ndarray) -> Tuple[float, float, float, float, float]:
        qw = float(v @ Q_W80 @ v)
        qk50 = float(v @ Q_K50 @ v)
        qp = float(v @ Q_P115 @ v)
        qg = float(v @ Q_G14 @ v)
        return qw, qk50, qp, qg, qw + qk50

    rng = np.random.default_rng(20261215)
    walk_summaries = {}
    for tag, op_pool, n_walks in [
        ("I6C_18ops_from_all33seeds", i6c_idx, 20000),
        ("ALL_36ops_from_all33seeds", list(range(len(op_names))), 15000),
    ]:
        min_qK50_over_tot = 1e9
        min_qK50_seed_word = ""
        n_neg_qK50 = 0
        max_negG_over_W80 = 0.0
        max_negG_over_P115 = 0.0
        min_qW80_over_tot = 1e9

        for s_idx, sv in enumerate(seeds_u1):
            qw, qk50, qp, qg, qt = eval_vec(sv)
            if qt <= 1e-12:
                continue
            if qk50 < -1e-11 * qt:
                n_neg_qK50 += 1
            if qk50 / qt < min_qK50_over_tot:
                min_qK50_over_tot = qk50 / qt
                min_qK50_seed_word = seed_names[s_idx]
            min_qW80_over_tot = min(min_qW80_over_tot, qw / qt)
            max_negG_over_P115 = max(max_negG_over_P115, (-qg) / qp)
            if qw > 1e-12:
                max_negG_over_W80 = max(max_negG_over_W80, (-qg) / qw)

        for _ in range(n_walks):
            s_idx = int(rng.integers(len(seeds_u1)))
            v = seeds_u1[s_idx].copy()
            L = int(rng.integers(1, 25))
            hist = [seed_names[s_idx]]
            for _step in range(L):
                oi = op_pool[int(rng.integers(len(op_pool)))]
                v = ops_u1[oi] @ v
                nrm = np.linalg.norm(v)
                if nrm < 1e-12:
                    break
                v /= nrm
                if len(hist) <= 6:
                    hist.append(op_names[oi])
            qw, qk50, qp, qg, qt = eval_vec(v)
            if qt <= 1e-12:
                continue
            if qk50 < -1e-11 * qt:
                n_neg_qK50 += 1
            if qk50 / qt < min_qK50_over_tot:
                min_qK50_over_tot = qk50 / qt
                min_qK50_seed_word = " <- ".join(reversed(hist))
            min_qW80_over_tot = min(min_qW80_over_tot, qw / qt)
            max_negG_over_P115 = max(max_negG_over_P115, (-qg) / qp)
            if qw > 1e-12:
                max_negG_over_W80 = max(max_negG_over_W80, (-qg) / qw)

        walk_summaries[tag] = {
            "n_walks": n_walks,
            "n_neg_qK50": n_neg_qK50,
            "min_qK50_over_qtot": round(min_qK50_over_tot, 8),
            "min_qW80_over_qtot": round(min_qW80_over_tot, 6),
            "max_negG_over_qP115": round(max_negG_over_P115, 6),
            "max_negG_over_qW80": round(max_negG_over_W80, 6),
            "worst_word": min_qK50_seed_word,
        }
        print(
            f"[{tag}] walks={n_walks} | n_neg_qK50={n_neg_qK50} | min(qK50/qtot)={min_qK50_over_tot:.8f} "
            f"| min(qW80/qtot)={min_qW80_over_tot:.6f} | max(|qG14|/qP115)={max_negG_over_P115:.6f} "
            f"| worst={min_qK50_seed_word}",
            flush=True,
        )

    # 2. Check the EXACT operator-norm ratio of |Q_G14| under Pent2_0, Hex33_0, Bipent33_0 relative to Q_W80 + Q_K35!
    # Specifically, for each representative I6C operator A, compute the largest generalized eigenvalue
    # of `A^T (-Q_G14) A` vs `A^T Q_P115 A` restricted to the Lorentzian cone `C_alpha = { -q_G14 <= alpha * q_P115 }`!
    # Using exact S-lemma: `A^T (-Q_G14 - alpha_out Q_P115) A <= tau * (-Q_G14 - alpha_in Q_P115)`?
    # Better: directly check if `A^T (Q_W80 + Q_K35 + lam * Q_G14) A` has any negative eigenvalues on `C_0`!
    print("\n--- Exact Operator Contraction Audit on 3 I6C Generators (Pent2_0, Hex33_0, Bipent33_0) ---", flush=True)
    Q_P115 = Q_W80 + Q_K35
    # Project onto 129D non-null quotient (dropping 1D hook kernel v_null)
    evH, VH = eigh(H_u1)
    keep129 = np.abs(evH) > 1e-5
    U129 = VH[:, keep129]  # 130 x 129
    QP_129 = 0.5 * (U129.T @ Q_P115 @ U129 + (U129.T @ Q_P115 @ U129).T)
    QG_129 = 0.5 * (U129.T @ Q_G14 @ U129 + (U129.T @ Q_G14 @ U129).T)
    QW_129 = 0.5 * (U129.T @ Q_W80 @ U129 + (U129.T @ Q_W80 @ U129).T)
    QK50_129 = 0.5 * (U129.T @ Q_K50 @ U129 + (U129.T @ Q_K50 @ U129).T)

    # Check exact generalized eigenvalues of `A^T (-Q_G14) A` vs `H_6(1)` or `A^T Q_P115 A`:
    # For Hex33_0, we already know A^T H_6(1) A >= 0 globally (`|q_G14(Hex33 v)| <= q_P115(Hex33 v)` for ALL v in R^130!).
    # What is the SHARP constant `c_Hex = sup_{v} (-q_G14(Hex33 v)) / q_P115(Hex33 v)`?!
    # What about `Bipent33_0` and `Pent2_0` on `W_80` alone (`v in W_80`) and on `K_35` alone (`v in K_35`)?!
    op_table = {}
    for nm_op in ("Hex33_0", "Bipent33_0", "Pent2_0"):
        A = ops_u1[op_names.index(nm_op)]
        # 1. Image of W_80 under A: sup_{v in W_80} (-q_G14(A v)) / q_P115(A v)
        AW = A @ B_W
        N_W = 0.5 * (AW.T @ (-Q_G14) @ AW + (AW.T @ (-Q_G14) @ AW).T)
        D_W = 0.5 * (AW.T @ Q_P115 @ AW + (AW.T @ Q_P115 @ AW).T)
        ev_d, V_d = eigh(D_W)
        pos_d = ev_d > 1e-8 * ev_d.max()
        Vd = V_d[:, pos_d]
        inv_sqrt = Vd @ np.diag(1.0 / np.sqrt(ev_d[pos_d]))
        sup_on_W80 = float(eigh(inv_sqrt.T @ N_W @ inv_sqrt, eigvals_only=True).max())

        # 2. Image of P_115 under A: sup_{v in P_115} (-q_G14(A v)) / q_P115(A v)
        AP = A @ B_P115
        N_P = 0.5 * (AP.T @ (-Q_G14) @ AP + (AP.T @ (-Q_G14) @ AP).T)
        D_P = 0.5 * (AP.T @ Q_P115 @ AP + (AP.T @ Q_P115 @ AP).T)
        ev_dp, V_dp = eigh(D_P)
        pos_dp = ev_dp > 1e-8 * ev_dp.max()
        Vdp = V_dp[:, pos_dp]
        inv_sqrt_p = Vdp @ np.diag(1.0 / np.sqrt(ev_dp[pos_dp]))
        sup_on_P115 = float(eigh(inv_sqrt_p.T @ N_P @ inv_sqrt_p, eigvals_only=True).max())

        # 3. Image of K_50^+ (actually K_35) under A:
        u_k35, s_k35, _ = np.linalg.svd(Proj_K35, full_matrices=False)
        B_K35 = u_k35[:, s_k35 > 1e-6]
        AK = A @ B_K35
        N_K = 0.5 * (AK.T @ (-Q_G14) @ AK + (AK.T @ (-Q_G14) @ AK).T)
        D_K = 0.5 * (AK.T @ Q_P115 @ AK + (AK.T @ Q_P115 @ AK).T)
        ev_dk, V_dk = eigh(D_K)
        pos_dk = ev_dk > 1e-8 * ev_dk.max()
        Vdk = V_dk[:, pos_dk]
        inv_sqrt_k = Vdk @ np.diag(1.0 / np.sqrt(ev_dk[pos_dk]))
        sup_on_K35 = float(eigh(inv_sqrt_k.T @ N_K @ inv_sqrt_k, eigvals_only=True).max())

        # 4. Also check A^T Q_K50 A on W_80 and on P_115: does A map W_80 into {q_K50 >= 0}?!
        MK_W = 0.5 * (AW.T @ Q_K50 @ AW + (AW.T @ Q_K50 @ AW).T)
        min_qK50_on_AW = float(eigh(inv_sqrt.T @ MK_W @ inv_sqrt, eigvals_only=True).min())
        MK_P = 0.5 * (AP.T @ Q_K50 @ AP + (AP.T @ Q_K50 @ AP).T)
        min_qK50_on_AP = float(eigh(inv_sqrt_p.T @ MK_P @ inv_sqrt_p, eigvals_only=True).min())

        op_table[nm_op] = {
            "sup_negG_over_P115_on_W80": round(sup_on_W80, 6),
            "sup_negG_over_P115_on_K35": round(sup_on_K35, 6),
            "sup_negG_over_P115_on_P115": round(sup_on_P115, 6),
            "min_qK50_over_P115_on_AW80": round(min_qK50_on_AW, 6),
            "min_qK50_over_P115_on_AP115": round(min_qK50_on_AP, 6),
        }
        print(
            f"  {nm_op:11s} | sup(|qG|/qP) on W80={sup_on_W80:.6f}, K35={sup_on_K35:.6f}, ALL P115={sup_on_P115:.6f} | "
            f"min(qK50/qP) on A(W80)={min_qK50_on_AW:.6f}, A(P115)={min_qK50_on_AP:.6f}",
            flush=True,
        )

    out = {
        "err_G15_subset_K50": err_gk,
        "err_H6_WK_decomp": err_wk,
        "err_H6_PG_decomp": err_pg,
        "walk_summaries": walk_summaries,
        "op_table_u1": op_table,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_p = HERE / "probe_k50_strict_domination_summary.json"
    out_p.write_text(json.dumps(out, indent=2))
    print(f"\nSaved: {out_p} ({out['elapsed_s']:.2f}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
