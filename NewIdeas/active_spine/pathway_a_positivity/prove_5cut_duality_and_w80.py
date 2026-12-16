#!/usr/bin/env python3
"""
OPEN-C1 BREAKTHROUGH PROBE:
Tests the exact mechanism behind the astonishing 0 / 2,000 negative-eigenvalue discovery
on `im(Hex33_0)` (`22D` = B_5) across ALL depths and ALL 36 planar 6-to-6 operators,
and checks whether the same holds on `W_80` (`80D`), signed differences, and outside `u in (0, 2)`!
"""
from __future__ import annotations

import json
import os
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List

import numpy as np
from scipy.linalg import eigh

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

HERE = Path(__file__).resolve().parent
SPINE = HERE.parent
VULCAN_HUNT = SPINE / "vulcan_offload" / "k6_conj81_hunt"
sys.path.insert(0, str(HERE))

import probe_k50_bipent_filtration as pkf  # noqa: E402
from prove_spk_schur_hilbert import exact_symmetric_inertia_frac  # noqa: E402
from probe_all_u_kalman_and_k50_cone import eval_poly_scaled_int  # noqa: E402


def eval_poly_f64(coeffs: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(coeffs.shape[:-1], dtype=np.float64)
    for p in range(coeffs.shape[-1] - 1, -1, -1):
        res = res * N_val + coeffs[..., p].astype(np.float64)
    return res


def main() -> int:
    t0 = time.perf_counter()
    print("=" * 100, flush=True)
    print("OPEN-C1 DEEP MECHANISM PROBE: 5-CUT REFLECTION DUALITY vs W_80 vs SIGNED COMBINATIONS", flush=True)
    print("=" * 100, flush=True)

    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: List[str] = meta["op_names"]
    ops_coeffs = data["ops_poly"]  # (36, 130, 130, deg+1)
    gram_coeffs = data["H6_N"]  # (130, 130, deg+1)

    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bip_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]
    i6c_idx = pent_idx + hex_idx + bip_idx
    non_i6c_idx = [i for i in range(len(op_names)) if i not in i6c_idx]
    hex0_i = op_names.index("Hex33_0")

    def get_ops_and_H(u_val: float):
        N_val = -2.0 - u_val
        H = eval_poly_f64(gram_coeffs, N_val)
        H = 0.5 * (H + H.T)
        ops = [eval_poly_f64(ops_coeffs[i], N_val) for i in range(len(op_names))]
        return ops, H

    def get_Q22_Q80(ops):
        U22, s22, _ = np.linalg.svd(ops[hex0_i], full_matrices=False)
        Q22 = U22[:, s22 > 1e-8]
        H_all = np.hstack([ops[i] for i in hex_idx])
        U80, s80, _ = np.linalg.svd(H_all, full_matrices=False)
        Q80 = U80[:, s80 > 1e-8]
        return Q22, Q80

    # TEST 1: Inertia of H_6(u) on R^130, W_80, im(Hex33_0) across u in (0, 2) AND outside!
    print("\n--- TEST 1: H_6(u) inertia on R^130, W_80 (80D), and im(Hex33_0) (22D) ---")
    for u_str, u_val in [("-0.5", -0.5), ("0.01", 0.01), ("0.25", 0.25), ("0.5", 0.5), ("1.0", 1.0), ("1.5", 1.5), ("1.75", 1.75), ("1.99", 1.99), ("2.5", 2.5)]:
        ops, H = get_ops_and_H(u_val)
        Q22, Q80 = get_Q22_Q80(ops)
        ev130 = eigh(H, eigvals_only=True)
        ev80 = eigh(0.5 * (Q80.T @ H @ Q80 + (Q80.T @ H @ Q80).T), eigvals_only=True)
        ev22 = eigh(0.5 * (Q22.T @ H @ Q22 + (Q22.T @ H @ Q22).T), eigvals_only=True)
        print(
            f"  u={u_str:5s} (d22={Q22.shape[1]}, d80={Q80.shape[1]}): "
            f"R^130 neg={int(np.sum(ev130 < -1e-7)):2d} | "
            f"W_80 neg={int(np.sum(ev80 < -1e-7)):2d} (min={ev80[0]:+.3e}) | "
            f"im(Hex33_0) neg={int(np.sum(ev22 < -1e-7)):2d} (min={ev22[0]:+.3e})"
        )

    # TEST 2: ALL 36 depth-1 ops on W_80 (80D) across u in {0.25, 1.0, 1.75}
    print("\n--- TEST 2: ALL 36 depth-1 ops on W_80 (80D) across u in {0.25, 1.0, 1.75} ---")
    for u_str, u_val in [("0.25", 0.25), ("1.0", 1.0), ("1.75", 1.75)]:
        ops, H = get_ops_and_H(u_val)
        Q22, Q80 = get_Q22_Q80(ops)
        i6c_neg, non_neg = 0, 0
        w_i6c, w_non, w_i6c_nm, w_non_nm = 1e9, 1e9, "", ""
        for idx, nm in enumerate(op_names):
            M = ops[idx] @ Q80
            G = 0.5 * (M.T @ H @ M + (M.T @ H @ M).T)
            ev = eigh(G, eigvals_only=True)
            rel = float(ev[0] / max(1e-12, ev[-1]))
            if idx in i6c_idx:
                if rel < -1e-9:
                    i6c_neg += 1
                if rel < w_i6c:
                    w_i6c, w_i6c_nm = rel, nm
            else:
                if rel < -1e-9:
                    non_neg += 1
                if rel < w_non:
                    w_non, w_non_nm = rel, nm
        print(f"  u={u_str:4s}: I6C on W_80 neg={i6c_neg:2d}/18 (worst={w_i6c:+.3e} {w_i6c_nm}) | non-I6C on W_80 neg={non_neg:2d}/18 (worst={w_non:+.3e} {w_non_nm})")

    # TEST 3: ALL 324 depth-2 I6C words on W_80 (80D) at u = 1.0!
    ops1, H1 = get_ops_and_H(1.0)
    Q22_1, Q80_1 = get_Q22_Q80(ops1)
    print("\n--- TEST 3: ALL 324 depth-2 I6C words on W_80 (80D) at u = 1.0 ---")
    d2_neg = 0
    d2_worst = 1e9
    d2_w = ""
    for i1 in i6c_idx:
        for i2 in i6c_idx:
            M = ops1[i1] @ (ops1[i2] @ Q80_1)
            G = 0.5 * (M.T @ H1 @ M + (M.T @ H1 @ M).T)
            ev = eigh(G, eigvals_only=True)
            if ev[-1] <= 1e-12:
                continue
            rel = float(ev[0] / ev[-1])
            if rel < -1e-9:
                d2_neg += 1
            if rel < d2_worst:
                d2_worst, d2_w = rel, f"{op_names[i1]}*{op_names[i2]}"
    print(f"  Depth-2 I6C on W_80 (324 words): neg={d2_neg}/324 | worst={d2_worst:+.3e} ({d2_w})")

    # TEST 4: ALL 36x36 = 1,296 depth-2 (ALL 36 ops) on im(Hex33_0) (22D) at u = 0.25, 1.0, 1.75!
    print("\n--- TEST 4: ALL 1,296 depth-2 (ALL 36 ops) on im(Hex33_0) (22D) ---")
    for u_str, u_val in [("0.25", 0.25), ("1.0", 1.0), ("1.75", 1.75)]:
        ops, H = get_ops_and_H(u_val)
        Q22, _ = get_Q22_Q80(ops)
        neg_cnt = 0
        worst = 1e9
        worst_w = ""
        for i1 in range(len(op_names)):
            for i2 in range(len(op_names)):
                M = ops[i1] @ (ops[i2] @ Q22)
                G = 0.5 * (M.T @ H @ M + (M.T @ H @ M).T)
                ev = eigh(G, eigvals_only=True)
                if ev[-1] <= 1e-12:
                    continue
                rel = float(ev[0] / ev[-1])
                if rel < -1e-9:
                    neg_cnt += 1
                if rel < worst:
                    worst, worst_w = rel, f"{op_names[i1]}*{op_names[i2]}"
        print(f"  u={u_str:4s}: ALL 1,296 depth-2 on im(Hex33_0): neg={neg_cnt:4d}/1296 | worst={worst:+.3e} ({worst_w})")

    # TEST 5: Signed differences (Op1 - Op2) on im(Hex33_0) at u = 1.0!
    print("\n--- TEST 5: Signed differences (Op1 - Op2) on im(Hex33_0) (22D) at u = 1.0 ---")
    neg_i6c_d, neg_all_d = 0, 0
    w_i6c_d, w_all_d = 1e9, 1e9
    w_i6c_p, w_all_p = "", ""
    for a in range(len(op_names)):
        for b in range(a + 1, len(op_names)):
            M = (ops1[a] - ops1[b]) @ Q22_1
            G = 0.5 * (M.T @ H1 @ M + (M.T @ H1 @ M).T)
            ev = eigh(G, eigvals_only=True)
            if ev[-1] <= 1e-12:
                continue
            rel = float(ev[0] / ev[-1])
            if rel < -1e-9:
                neg_all_d += 1
            if rel < w_all_d:
                w_all_d, w_all_p = rel, f"{op_names[a]} - {op_names[b]}"
            if a in i6c_idx and b in i6c_idx:
                if rel < -1e-9:
                    neg_i6c_d += 1
                if rel < w_i6c_d:
                    w_i6c_d, w_i6c_p = rel, f"{op_names[a]} - {op_names[b]}"
    print(f"  I6C diffs (153 pairs): neg={neg_i6c_d}/153 | worst={w_i6c_d:+.3e} ({w_i6c_p})")
    print(f"  All36 diffs (630 pairs): neg={neg_all_d}/630 | worst={w_all_d:+.3e} ({w_all_p})")

    # TEST 6: Negative-sector (G_15) projection of Op * Q22 and Op * Q80 at u = 1.0!
    print("\n--- TEST 6: Negative-sector (15D) projection of Op * im(Hex33_0) and Op * W_80 at u = 1.0 ---")
    evals, evecs = eigh(H1)
    V_neg = evecs[:, evals < -1e-7]
    print(f"  dim(V_neg)={V_neg.shape[1]} | ||V_neg^T Q22||_F={np.linalg.norm(V_neg.T @ Q22_1):.3e} | ||V_neg^T Q80||_F={np.linalg.norm(V_neg.T @ Q80_1):.3e}")
    for fam in ("Hex33", "Pent2", "Bipent33", "R", "TriL", "TriR"):
        nm = f"{fam}_0"
        if nm not in op_names:
            continue
        op = ops1[op_names.index(nm)]
        s22 = np.linalg.svd(V_neg.T @ op @ Q22_1, compute_uv=False)
        s80 = np.linalg.svd(V_neg.T @ op @ Q80_1, compute_uv=False)
        print(f"  {nm:10s}: rank(P_neg Op Q22)={int(np.sum(s22>1e-7)):2d} (sv0={s22[0]:.4f}) | rank(P_neg Op Q80)={int(np.sum(s80>1e-7)):2d} (sv0={s80[0]:.4f})")

    # TEST 7: 1,000 random depth 1..10 I6C words on W_80 (80D) at u = 1.0!
    print("\n--- TEST 7: 1,000 random depth-1..10 I6C words on W_80 (80D) at u = 1.0 ---")
    rng = np.random.default_rng(42)
    neg_rand = 0
    worst_rand = 1e9
    for _ in range(1000):
        L = int(rng.integers(1, 11))
        M = Q80_1.copy()
        for _ in range(L):
            M = ops1[i6c_idx[int(rng.integers(0, len(i6c_idx)))]] @ M
            nrm = np.linalg.norm(M)
            if nrm > 0:
                M /= nrm
        G = 0.5 * (M.T @ H1 @ M + (M.T @ H1 @ M).T)
        ev = eigh(G, eigvals_only=True)
        if ev[-1] <= 1e-12:
            continue
        rel = float(ev[0] / ev[-1])
        if rel < -1e-9:
            neg_rand += 1
        if rel < worst_rand:
            worst_rand = rel
    print(f"  1,000 random I6C words on W_80: neg={neg_rand}/1000 | worst={worst_rand:+.3e}")

    # TEST 8: CHECK IF `B_22^T W^T H_6(u) W B_22` IS PSD EVEN FOR `u = 0.01` AND `u = 1.99` ON `Pent2_0`, `Bipent33_0`, `R_0`!
    print("\n--- TEST 8: Wallach boundary u in {0.01, 1.99, 2.05, -0.1} on depth-1 (Op * Q22) ---")
    for u_str, u_val in [("-0.1", -0.1), ("0.01", 0.01), ("1.99", 1.99), ("2.05", 2.05)]:
        ops, H = get_ops_and_H(u_val)
        Q22, _ = get_Q22_Q80(ops)
        neg_i6c_b = 0
        neg_all_b = 0
        for idx in range(len(op_names)):
            M = ops[idx] @ Q22
            G = 0.5 * (M.T @ H @ M + (M.T @ H @ M).T)
            ev = eigh(G, eigvals_only=True)
            if ev[-1] > 1e-12 and ev[0] / ev[-1] < -1e-9:
                neg_all_b += 1
                if idx in i6c_idx:
                    neg_i6c_b += 1
        print(f"  u={u_str:5s}: I6C*Q22 neg={neg_i6c_b:2d}/18 | ALL36*Q22 neg={neg_all_b:2d}/36")

    print(f"\nDone in {time.perf_counter()-t0:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
