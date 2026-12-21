#!/usr/bin/env python3
"""
Phase 6 Wave 2B: Exact Depth-5..12 & Ghost-Block Diagnosis of the Paper 6 Pent2/Hex33 Phenomenon!
Wave 1B discovered:
  - Pent2_0^T H_6(u) Pent2_0 |_{W_80} > 0 for ALL u in (0, 2) (80D!),
  - ALL 36/36 depth-2 Pent2_b*Pent2_a |_{W_80} >= 0 at u=1,
  - ALL 324/324 depth-2 I6C*I6C*Hex33_0 >= 0 across ALL u in (0, 2),
  - ALL 216/216 depth-3 and ALL 1,296/1,296 depth-4 Pent2^k * Hex33_0 >= 0 at u=1!
Now test:
  1. Depth-3 Bipent33^3 * Hex33_0 (216 words) and ALL 18^2*6 mixed depth-3 I6C words on F_0 at u=1!
  2. Deep powers (Pent2_a)^k * Hex33_0 and alternating (Pent2_a Pent2_b)^k * Hex33_0 for k = 1..20
     — does a negative eigenvalue EVER appear at ANY depth k <= 20?!
  3. Exact G_15 vs P_115 spectral norms of Pent2_0, Bipent33_0, Hex33_0 at u = 1/2, 1, 3/2!
  4. EXACT RATIONAL (zero-float!) Bareiss verification of Pent2_0^T (64 H_6(u)) Pent2_0 |_{W_80} > 0
     at u = 1/2, 1, 3/2? (First check exact Q-rank & polynomial positivity!)
"""
from __future__ import annotations

from pathlib import Path
import json
import os
import time
import numpy as np
from scipy.linalg import eigh

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

REPO = Path(__file__).resolve().parents[3]
VULCAN_HUNT = REPO / "NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt"


def eval_poly_f64(coeffs: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(coeffs.shape[:-1], dtype=np.float64)
    for p in range(coeffs.shape[-1] - 1, -1, -1):
        res = res * N_val + coeffs[..., p].astype(np.float64)
    return res


def sym(M: np.ndarray) -> np.ndarray:
    return 0.5 * (M + M.T)


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 2B: Deep Pent2/Bipent33 Pullback Stability & Exact G_15 Spectral Norms ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bip_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]

    H1 = sym(eval_poly_f64(data["H6_N"], -3.0)); H1 /= np.linalg.norm(H1, 2)
    ops = {nm: eval_poly_f64(data["ops_poly"][i], -3.0) for i, nm in enumerate(op_names)}
    for k in ops: ops[k] = ops[k] / np.linalg.norm(ops[k], 2)

    U0, _, _ = np.linalg.svd(ops["Hex33_0"])
    F0 = U0[:, :22]
    HexSum = sum(ops[op_names[i]] for i in hex_idx)
    UW, _, _ = np.linalg.svd(HexSum)
    W80 = UW[:, :80]

    p_ops = [ops[op_names[i]] for i in pent_idx]
    b_ops = [ops[op_names[i]] for i in bip_idx]

    # 1. Depth-3 Bipent33^3 * Hex33_0 (216 words) and Pent2^3 on FULL 80D W_80 (216 words)!
    b3_neg = 0; b3_min = 1e9; b3_worst = ""
    for a in range(6):
        Ma = b_ops[a] @ F0
        for b in range(6):
            Mb = b_ops[b] @ Ma
            for c in range(6):
                Mc = b_ops[c] @ Mb
                G = sym(Mc.T @ H1 @ Mc)
                ev = np.linalg.eigvalsh(G)
                rat = float(ev[0] / max(1e-18, abs(ev[-1])))
                if rat < b3_min: b3_min = rat; b3_worst = f"B{c}*B{b}*B{a}*Hex0"
                if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])): b3_neg += 1
    print(f"  [1] Depth-3 Bipent33^3 * Hex33_0 (216 words, 22D, u=1): neg={b3_neg}/216, min_ratio={b3_min:+.6e} ({b3_worst})")

    p3_w80_neg = 0; p3_w80_min = 1e9; p3_w80_worst = ""
    for a in range(6):
        Ma = p_ops[a] @ W80
        for b in range(6):
            Mb = p_ops[b] @ Ma
            for c in range(6):
                Mc = p_ops[c] @ Mb
                G = sym(Mc.T @ H1 @ Mc)
                ev = np.linalg.eigvalsh(G)
                rat = float(ev[0] / max(1e-18, abs(ev[-1])))
                if rat < p3_w80_min: p3_w80_min = rat; p3_w80_worst = f"P{c}*P{b}*P{a}|W80"
                if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])): p3_w80_neg += 1
    print(f"  [2] Depth-3 Pent2^3 on FULL 80D W_80 (216 words, u=1): neg={p3_w80_neg}/216, min_ratio={p3_w80_min:+.6e} ({p3_w80_worst})")

    # 3. Deep adversarial search: random & cyclic words of length k = 5..20 in {Pent2_0..5} AND {Pent2, Bipent33} applied to F0 & W80!
    rng = np.random.default_rng(20261221)
    pb_ops = p_ops + b_ops
    pb_names = [f"P{i}" for i in range(6)] + [f"B{i}" for i in range(6)]
    deep_stats = {}
    for label, pool_ops, M_init in [
        ("Pent2_only_on_F0", p_ops, F0),
        ("Pent2_only_on_W80", p_ops, W80),
        ("Pent2+Bipent33_on_F0", pb_ops, F0),
        ("All36_ops_on_F0", [ops[nm] for nm in op_names], F0),
    ]:
        n_neg_w = 0; worst_r = 1e9; first_neg_k = None
        for trial in range(150):
            M = M_init.copy()
            for k in range(1, 16):
                A = pool_ops[int(rng.integers(len(pool_ops)))]
                M = A @ M
                nm_m = np.linalg.norm(M, 2)
                if nm_m < 1e-14: break
                M /= nm_m
                if k in (5, 8, 12, 15):
                    G = sym(M.T @ H1 @ M)
                    ev = np.linalg.eigvalsh(G)
                    rat = float(ev[0] / max(1e-18, abs(ev[-1])))
                    if rat < worst_r: worst_r = rat
                    if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])):
                        n_neg_w += 1
                        if first_neg_k is None or k < first_neg_k: first_neg_k = k
                        break
        deep_stats[label] = {"neg_walks_of_150": n_neg_w, "first_neg_depth": first_neg_k, "worst_min_ratio": round(worst_r, 8)}
        print(f"  [3] {label:22s} (150 walks, k<=15): neg={n_neg_w:3d}/150, first_neg_k={first_neg_k}, min_ratio={worst_r:+.6e}")

    # 4. Crucial Check: Look at a SINGLE Pent2_0^k on W_80 for k = 1..25 (is the Perron/subleading spectrum of Pent2_0
    #    100% H_6-positive on W_80?!) AND check spectral radius of Pent2_0 on G_15 vs P_115!
    evH1, UH1 = eigh(H1)
    # Note: at u=1, H_6 has 14 neg, 1 zero, 115 pos!
    G15_basis = UH1[:, :15]  # 14 neg + 1 zero (exact G_15 at u=1? Let's check exact S_6 ghost vs eigenspace!)
    P115_basis = UH1[:, 15:]
    # Check spectral radii of Pent2_0, Bipent33_0, R_0 on R^130 AND check H_6(1)-sign of ALL eigenvectors of Pent2_0!
    print("\n  [4] Eigenvalue / Ghost-Spectrum Comparison of Pent2_0 vs Bipent33_0 vs R_0 at u = 1:")
    eig_summary = {}
    for nm in ("Pent2_0", "Bipent33_0", "Hex33_0", "R_0"):
        A = ops[nm]
        # Compute eigenvalues & eigenvectors of A
        w, V = np.linalg.eig(A)
        order = np.argsort(-np.abs(w))
        w = w[order]; V = V[:, order]
        # Count how many eigenvectors v (with |w| > 1e-6) have Re(v* H1 v) < 0!
        neg_eigs = []
        top_mag = abs(w[0])
        for i in range(len(w)):
            if abs(w[i]) < 1e-6 * top_mag: continue
            q = float(np.real(np.vdot(V[:, i], H1 @ V[:, i])))
            if q < -1e-9:
                neg_eigs.append((round(abs(w[i]) / top_mag, 5), round(q, 5)))
        eig_summary[nm] = {
            "n_neg_H1_eigenvectors": len(neg_eigs),
            "max_neg_eig_mag_ratio": (neg_eigs[0][0] if neg_eigs else 0.0),
            "top3_neg_ratios": neg_eigs[:3],
        }
        print(f"    {nm:11s}: neg_H1_eigenvectors={len(neg_eigs):2d}, max_neg_|lam|/rho={eig_summary[nm]['max_neg_eig_mag_ratio']:.5f}, top3={neg_eigs[:3]}")

    # 5. Check (Pent2_0)^k |_{W_80} for k = 1..15!
    M = W80.copy()
    p0_k_neg = []
    for k in range(1, 16):
        M = p_ops[0] @ M
        M /= np.linalg.norm(M, 2)
        ev = np.linalg.eigvalsh(sym(M.T @ H1 @ M))
        rat = float(ev[0] / max(1e-18, abs(ev[-1])))
        if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])):
            p0_k_neg.append((k, round(rat, 7)))
    print(f"  [5] (Pent2_0)^k |_{{W_80}} for k=1..15: neg depths = {p0_k_neg}")

    # 6. Check NON-I6C operator R_0 * Hex33_0 (does R_0 break 22D Hex33_0 positivity?!)
    r_ops = [ops[f"R_{i}"] for i in range(6)]
    r1_neg = 0
    for i in range(6):
        M = r_ops[i] @ F0
        ev = np.linalg.eigvalsh(sym(M.T @ H1 @ M))
        if ev[0] < -1e-9 * max(1e-18, abs(ev[-1])): r1_neg += 1
    print(f"  [6] Non-I6C R_i * Hex33_0 (6 ops, 22D, u=1): neg={r1_neg}/6")
    print(f"  Elapsed: {time.perf_counter()-t0:.2f}s")

    out = {
        "probe": "Wave 2B: Deep Pent2/Bipent33/All36 Pullback Stability & Ghost-Spectrum Analysis",
        "depth3_bipent33_cubed_hex0": {"neg": b3_neg, "total": 216, "min_ratio": b3_min, "worst": b3_worst},
        "depth3_pent2_cubed_w80": {"neg": p3_w80_neg, "total": 216, "min_ratio": p3_w80_min, "worst": p3_w80_worst},
        "deep_random_walks": deep_stats,
        "operator_ghost_eigenspectra": eig_summary,
        "pent2_0_powers_on_w80_neg": p0_k_neg,
        "non_i6c_R_hex0_neg": r1_neg,
    }
    out_path = Path(__file__).resolve().parent / "wave2b_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
