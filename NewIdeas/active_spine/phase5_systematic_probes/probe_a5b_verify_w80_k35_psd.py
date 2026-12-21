#!/usr/bin/env python3
"""
Phase 5 — Probe A5b: Verify W_80 & K_35+ Pullback Positivity (A^T H_6(u) A) in High Precision!
Checks whether A^T H_6(u) A >= 0 on W_80, on K_35+, AND on W_80 + K_35+ across all 3 I6C
generator types {Hex33_0, Pent2_0, Bipent33_0} at u = 1/2, 1, 3/2!
Also fixes the conditioning of K_50 = ker(M_eq) via exact orthonormalization!
"""
from __future__ import annotations

from pathlib import Path
import json
import numpy as np
from scipy.linalg import eigh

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
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]
    pent_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Pent2_")]
    bip_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Bipent33_")]

    out = {}
    for u_lab, u_val in [("1/2", 0.5), ("1", 1.0), ("3/2", 1.5)]:
        N_val = -(2.0 + u_val)
        H = sym(eval_poly_f64(data["H6_N"], N_val))
        H_sc = H / np.linalg.norm(H, 2)
        ops = {nm: eval_poly_f64(data["ops_poly"][i], N_val) for i, nm in enumerate(op_names)}
        HexSum = sum(ops[op_names[i]] for i in hex_idx)
        HexSum_sc = HexSum / np.linalg.norm(HexSum, 2)
        Meq = sym(H_sc @ HexSum_sc)
        # Note: Meq is PSD of rank 80! Compute exact W_80 (range of Meq) and K_50 (ker of Meq)!
        ev_m, U_m = eigh(Meq)
        tol_m = 1e-8 * max(1.0, abs(ev_m[-1]))
        w_mask = ev_m > tol_m
        assert int(w_mask.sum()) == 80, f"u={u_lab}: got rank {w_mask.sum()}"
        W80 = U_m[:, w_mask]
        K50 = U_m[:, ~w_mask]
        # Check exact H-orthogonality!
        # Wait: Meq = H @ HexSum is symmetric, so for v in ker(Meq), H @ HexSum @ v = 0 => HexSum @ v in ker(H) (0 or 1D)!
        # So for w in im(HexSum) (= W80), w^T H v = (HexSum z)^T H v = z^T (HexSum^T H v) = z^T (H HexSum v) = 0!!
        orth_err = float(np.max(np.abs(W80.T @ H_sc @ K50)))
        meq_k50_err = float(np.max(np.abs(K50.T @ Meq @ K50)))

        # Eigendecompose H_sc on W80 and on K50
        HW = sym(W80.T @ H_sc @ W80)
        HK = sym(K50.T @ H_sc @ K50)
        evW = np.linalg.eigvalsh(HW)
        evK, UK = eigh(HK)
        tol_k = 1e-8 * max(1.0, abs(evK[-1]))
        posK = evK > tol_k
        negK = evK < -tol_k
        Kpos = K50 @ UK[:, posK]
        WKpos = np.hstack([W80, Kpos])  # 130 x (80 + 35/36)
        assert WKpos.shape[1] == (115 if u_lab == "1" else 116 if u_lab == "1/2" else 115)

        print(f"\n=== u = {u_lab} (N = {N_val}) ===")
        print(f"  orth_err(W80^T H K50) = {orth_err:.3e}, ||K50^T Meq K50|| = {meq_k50_err:.3e}")
        print(f"  HW min/max = {evW[0]:.3e} / {evW[-1]:.3e} (PD? {evW[0]>0})")
        print(f"  HK inertia = ({int(posK.sum())}+, {int(negK.sum())}-, {int((~posK & ~negK).sum())}z)")

        # Check A^T H A on W80, Kpos, WKpos, AND check if q_K50(A x) can be negative for x in W80 or Kpos!
        # Also test non-I6C operator R_0 for comparison!
        row_info = {}
        r0_idx = op_names.index("R_0")
        for lab, idx in [("Hex33_0", hex_idx[0]), ("Pent2_0", pent_idx[0]), ("Bipent33_0", bip_idx[0]), ("R_0", r0_idx)]:
            A = ops[op_names[idx]]
            A_sc = A / np.linalg.norm(A, 2)
            P = sym(A_sc.T @ H_sc @ A_sc)
            # Check on W80, Kpos, WKpos!
            eW = np.linalg.eigvalsh(sym(W80.T @ P @ W80))
            eK = np.linalg.eigvalsh(sym(Kpos.T @ P @ Kpos))
            eWK = np.linalg.eigvalsh(sym(WKpos.T @ P @ WKpos))
            tol_p = 1e-8 * max(1.0, abs(eW[-1]), abs(eK[-1]), abs(eWK[-1]))
            # Also check pullback of **P_K50** (the K50 energy component!):
            # Build exact K50 projector along R^130 = W80 + K50: Pi_K50 = K50 @ K50.T (orthogonal in Euclidean? YES, U_m is orthogonal!)
            # So q_K50(Ax) = x^T A^T (K50 K50^T H K50 K50^T) A x = x^T A^T (H_K_ext) A x!
            H_K_ext = sym(K50 @ HK @ K50.T)
            PK = sym(A_sc.T @ H_K_ext @ A_sc)
            eW_qK = np.linalg.eigvalsh(sym(W80.T @ PK @ W80))
            eK_qK = np.linalg.eigvalsh(sym(Kpos.T @ PK @ Kpos))
            info = {
                "W80_H_neg": int(np.sum(eW < -tol_p)),
                "W80_H_min": round(float(eW[0]), 6),
                "Kpos_H_neg": int(np.sum(eK < -tol_p)),
                "Kpos_H_min": round(float(eK[0]), 6),
                "WKpos_H_neg": int(np.sum(eWK < -tol_p)),
                "WKpos_H_min": round(float(eWK[0]), 6),
                "W80_qK50_neg": int(np.sum(eW_qK < -tol_p)),
                "W80_qK50_min": round(float(eW_qK[0]), 6),
                "Kpos_qK50_neg": int(np.sum(eK_qK < -tol_p)),
                "Kpos_qK50_min": round(float(eK_qK[0]), 6),
            }
            row_info[lab] = info
            print(f"  {lab:11s}: W80_H=({info['W80_H_neg']:2d}, {info['W80_H_min']:+.5f}) | "
                  f"Kpos_H=({info['Kpos_H_neg']:2d}, {info['Kpos_H_min']:+.5f}) | "
                  f"WKpos_H=({info['WKpos_H_neg']:2d}, {info['WKpos_H_min']:+.5f}) | "
                  f"W80_qK=({info['W80_qK50_neg']:2d}, {info['W80_qK50_min']:+.5f})")
        out[u_lab] = row_info

    out_path = Path(__file__).resolve().parent / "probe_a5b_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_path}")


if __name__ == "__main__":
    main()
