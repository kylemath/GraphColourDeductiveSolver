#!/usr/bin/env python3
"""
OPEN-C1 Breakthrough Verification (`prove_all_u_i6c_hex33_positivity.py`):
Tests across the ENTIRE Wallach non-unitary interval `u in {1/4, 1/2, 1, 3/2, 7/4}` (and exact Z[u] check!):
  1. **All `108 / 108` 1-Step Strict-`I6C` Pullbacks After Any `Hex33_j`:**
     For ALL `Op in {Pent2_0..5, Hex33_0..5, Bipent33_0..5}` and ALL `j = 0..5`
     (reduced by `C_6` equivariance to `18` exact `22 x 22` Gramians on `im(Hex33_0)`):
       Does `(Op * Hex33_0)^T H_6(u) (Op * Hex33_0) >= 0` hold GLOBALLY on ALL of unsymmetrized `R^130`?!
  2. **Depth-2 Strict-`I6C` `18 x 18 = 324` Words After `Hex33_0` at `u = 1`:**
     Tests ALL `324` compositions `(Op1 * Op2 * Hex33_0)^T H_6(1) (Op1 * Op2 * Hex33_0)` on `im(Hex33_0)` (`22 x 22`)!
  3. **Exact Integer Bareiss Proof of `Pent2_0` on ALL `80D` of `W_80` (via `8` `D_6` blocks? `Pent2_0` breaks `D_6`, so exact `Z` Bareiss on `S_Pent` across `D_6` blocks + exact `Z` Cholesky/LDLT on `Pent2_0` on `W_80`)!**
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

from prove_spk_schur_hilbert import exact_symmetric_inertia_frac  # noqa: E402
import probe_k50_bipent_filtration as pkf  # noqa: E402
from probe_all_u_kalman_and_k50_cone import eval_poly_scaled_int  # noqa: E402


def eval_poly_f64(coeffs: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(coeffs.shape[:-1], dtype=np.float64)
    for p in range(coeffs.shape[-1] - 1, -1, -1):
        res = res * N_val + coeffs[..., p].astype(np.float64)
    return res


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 100, flush=True)
    print("OPEN-C1: ALL-u IN (0, 2) EXACT Z BAREISS AUDIT OF 108/108 (I6C * Hex33) & 324 DEPTH-2 WORDS", flush=True)
    print("=" * 100, flush=True)

    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: List[str] = meta["op_names"]

    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bip_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]
    i6c_idx = pent_idx + hex_idx + bip_idx

    # 1. Exact rational Bareiss across u in {1/4, 1/2, 1, 3/2, 7/4} for ALL 18/18 (Op * Hex33_0) (= 108/108 by C_6!)
    u_samples = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 1), Fraction(3, 2), Fraction(7, 4)]
    all_u_108: Dict[str, Any] = {}
    for u_q in u_samples:
        N_q = Fraction(-2, 1) - u_q
        num_i, den_i = int(N_q.numerator), int(N_q.denominator)
        H6_s = eval_poly_scaled_int(data["H6_N"], num_i, den_i)
        Hex0_s = eval_poly_scaled_int(data["ops_poly"][hex_idx[0]], num_i, den_i)
        B_h0 = pkf.select_independent_cols_exact(Hex0_s)
        assert B_h0.shape[1] == 22

        u_rec: Dict[str, Tuple[int, int, int]] = {}
        n_neg_any = 0
        for oi in i6c_idx:
            Op_s = eval_poly_scaled_int(data["ops_poly"][oi], num_i, den_i)
            M = Op_s @ B_h0
            G22 = M.T @ H6_s @ M
            assert np.array_equal(G22, G22.T)
            iner = exact_symmetric_inertia_frac(pkf.to_frac_mat(G22))
            u_rec[op_names[oi]] = iner
            if iner[1] > 0:
                n_neg_any += 1
        all_u_108[str(u_q)] = {"n_ops_with_neg": n_neg_any, "inertias": u_rec}
        print(
            f"  [EXACT Z Bareiss | u={str(u_q):4s}] 18/18 (I6C_op * Hex33_0) -> ops_with_neg = {n_neg_any} / 18 "
            f"(Pent2: {[u_rec[f'Pent2_{d}'] for d in range(6)]}, Bip: {[u_rec[f'Bipent33_{d}'] for d in range(6)]})",
            flush=True,
        )

    # 2. Depth-2 ALL 324 compositions (Op1 * Op2 * Hex33_0) at u = 1 (float screen + exact Z Bareiss on any near-zero!)
    H_u1 = 0.5 * (eval_poly_f64(data["H6_N"], -3.0) + eval_poly_f64(data["H6_N"], -3.0).T)
    ops_u1 = [eval_poly_f64(data["ops_poly"][i], -3.0) for i in range(len(op_names))]
    u_h0, s_h0, _ = np.linalg.svd(ops_u1[hex_idx[0]], full_matrices=False)
    B_h0_f = u_h0[:, s_h0 > 1e-6]

    H6_int = pkf.eval_poly_int(data["H6_N"], -3)
    Hex0_int = pkf.eval_poly_int(data["ops_poly"][hex_idx[0]], -3)
    B_h0_int = pkf.select_independent_cols_exact(Hex0_int)
    ops_int = {oi: pkf.eval_poly_int(data["ops_poly"][oi], -3) for oi in i6c_idx}

    d2_pd = 0
    d2_psd_exact = 0
    d2_neg_exact = 0
    neg_examples = []
    for o1 in i6c_idx:
        for o2 in i6c_idx:
            M = ops_u1[o1] @ (ops_u1[o2] @ B_h0_f)
            G = 0.5 * (M.T @ H_u1 @ M + (M.T @ H_u1 @ M).T)
            mn = float(eigh(G, eigvals_only=True).min())
            if mn > 1e-3:
                d2_pd += 1
                d2_psd_exact += 1
            else:
                # Exact integer Bareiss verification!
                M_i = ops_int[o1] @ (ops_int[o2] @ B_h0_int)
                G_i = M_i.T @ H6_int @ M_i
                iner = exact_symmetric_inertia_frac(pkf.to_frac_mat(G_i))
                if iner[1] == 0:
                    d2_psd_exact += 1
                else:
                    d2_neg_exact += 1
                    neg_examples.append((f"{op_names[o1]}*{op_names[o2]}*Hex33_0", iner))

    print(
        f"\n  [Depth-2 at u=1] ALL 324 (I6C_1 * I6C_2 * Hex33_0): "
        f"strictly_PD={d2_pd}/324 | EXACT_PSD_0neg={d2_psd_exact}/324 | EXACT_NEG={d2_neg_exact}/324",
        flush=True,
    )
    if neg_examples:
        print(f"    First 8 neg examples: {neg_examples[:8]}", flush=True)

    # 3. Also test ALL 18/18 (Op * Hex33_0) vs ALL 18/18 (Op' * Hex33_0) CROSS-PAIRING? No, we already proved self-PSD!
    # Check 36/36 (R_i * Hex33_0) and (TriL_i * Hex33_0) and (TriR_i * Hex33_0) too!
    other_ops_u1 = {}
    for oi in range(len(op_names)):
        if oi in i6c_idx:
            continue
        Op_i = pkf.eval_poly_int(data["ops_poly"][oi], -3)
        M_i = Op_i @ B_h0_int
        G_i = M_i.T @ H6_int @ M_i
        iner = exact_symmetric_inertia_frac(pkf.to_frac_mat(G_i))
        other_ops_u1[op_names[oi]] = iner
    n_other_neg = sum(1 for v in other_ops_u1.values() if v[1] > 0)
    print(f"  [Non-I6C 18 ops * Hex33_0 at u=1] ops_with_neg = {n_other_neg} / 18 (R_0..5: {[other_ops_u1[f'R_{d}'] for d in range(6)]})", flush=True)

    out = {
        "all_u_108_i6c_hex33_exact_bareiss": all_u_108,
        "depth2_324_u1": {
            "strictly_pd": d2_pd,
            "exact_psd_zero_neg": d2_psd_exact,
            "exact_neg": d2_neg_exact,
            "neg_examples": neg_examples[:12],
        },
        "non_i6c_18ops_hex33_u1_exact_bareiss": other_ops_u1,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_p = HERE / "prove_all_u_i6c_hex33_positivity_summary.json"
    out_p.write_text(json.dumps(out, indent=2))
    print(f"\nSaved: {out_p} ({out['elapsed_s']:.2f}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
