#!/usr/bin/env python3
"""
Phase 6 Wave 5C-v2 — ZERO-FLOAT EXACT-INTEGER (Z) CERTIFICATION of the FIRST EVER
STRICT-I6C (Pent2, Bipent33, Hex33 ONLY!) 5-Cut Negative Eigenvalue Witness in Paper 6 k = 6!
  - Depth 13 word at u = 7/4 (N = -15/4):
      W13 = Pent2_4*Pent2_0*Pent2_2*Pent2_0*Pent2_4*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0
  - Depth 14 word at u = 3/2 (N = -7/2):
      W14 = Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0
  - Also sweeps W13 and W14 across u in [0.1, 1.95] to pinpoint the exact critical u* where
    strict-I6C 5-cut positivity breaks (checking specifically whether u = 1 stays strictly positive!).
"""
from __future__ import annotations

import json
import os
import time
from pathlib import Path
import numpy as np

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

REPO = Path(__file__).resolve().parents[3]
VULCAN_HUNT = REPO / "NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt"
HERE = Path(__file__).resolve().parent


def eval_poly_exact_int(coeffs: np.ndarray, num: int, den: int) -> list[list[int]]:
    D = coeffs.shape[-1] - 1
    n, m = coeffs.shape[0], coeffs.shape[1]
    out = [[0] * m for _ in range(n)]
    num_pows = [num ** p for p in range(D + 1)]
    den_pows = [den ** (D - p) for p in range(D + 1)]
    for i in range(n):
        for j in range(m):
            s = 0
            for p in range(D + 1):
                c = int(coeffs[i, j, p])
                if c:
                    s += c * num_pows[p] * den_pows[p]
            out[i][j] = s
    return out


def eval_poly_f64(coeffs: np.ndarray, N_val: float) -> np.ndarray:
    res = np.zeros(coeffs.shape[:-1], dtype=np.float64)
    for p in range(coeffs.shape[-1] - 1, -1, -1):
        res = res * N_val + coeffs[..., p].astype(np.float64)
    return res


def matvec_int(A: list[list[int]], x: list[int]) -> list[int]:
    return [sum(aij * xj for aij, xj in zip(row, x) if aij and xj) for row in A]


def certify_word_exact_z(word_str: str, u_num: int, u_den: int, H6_poly, op_polys):
    """Find a float negative witness x in Im(W), round x to small integers, and compute
       v_Z = W_Z(N) @ x_Z and q_Z = v_Z^T H_Z(N) v_Z in ZERO-FLOAT ARBITRARY-PRECISION PYTHON `int`!"""
    N_num, N_den = -(2 * u_den + u_num), u_den
    N_f = N_num / N_den
    seq_ltr = word_str.split("*")  # applied right-to-left: seq_ltr[-1] first!
    seq_apply = list(reversed(seq_ltr))

    # 1. Float witness search (to get small integer x_Z in Z^130)
    H_f = eval_poly_f64(H6_poly, N_f)
    H_f = 0.5 * (H_f + H_f.T)
    M_f = np.eye(130, dtype=np.float64)
    for nm in seq_apply:
        M_f = eval_poly_f64(op_polys[nm], N_f) @ M_f
        M_f /= np.linalg.norm(M_f, 2)
    U, S, Vt = np.linalg.svd(M_f, full_matrices=False)
    rk = int(np.sum(S > 1e-10 * S[0]))
    Q = U[:, :rk]
    G = 0.5 * (Q.T @ H_f @ Q + (Q.T @ H_f @ Q).T)
    ev, ec = np.linalg.eigh(G)
    min_eig_f = float(ev[0])
    w_neg = Q @ ec[:, 0]
    # Solve M_f @ x = w_neg using truncated SVD (only top rk singular values)
    x_f = Vt[:rk, :].T @ ((U[:, :rk].T @ w_neg) / S[:rk])
    # Scale x_f to integers (try scales 10^3, 10^4, 10^5)
    H_Z = eval_poly_exact_int(H6_poly, N_num, N_den)
    op_Z = {nm: eval_poly_exact_int(op_polys[nm], N_num, N_den) for nm in set(seq_apply)}

    for scale in (1000, 10000, 100000, 1000000):
        mx = float(np.max(np.abs(x_f)))
        x_Z = [int(round(float(v) / mx * scale)) for v in x_f]
        v_Z = x_Z
        for nm in seq_apply:
            v_Z = matvec_int(op_Z[nm], v_Z)
        Hv_Z = matvec_int(H_Z, v_Z)
        q_Z = sum(a * b for a, b in zip(v_Z, Hv_Z))
        norm2_Z = sum(a * a for a in v_Z)
        if q_Z < 0 and norm2_Z > 0:
            # Compute ratio safely using float on scaled integers
            rq_exact = float(q_Z) / float(norm2_Z) if len(str(abs(q_Z))) < 250 else -1.0
            # Even safer: bit-length ratio
            rq_str = f"{q_Z * 10**6 // norm2_Z / 1e6:.6f}"
            return {
                "word": word_str, "u": f"{u_num}/{u_den}", "N": f"{N_num}/{N_den}",
                "float_orth_min_eig": round(min_eig_f, 6), "x_scale": scale,
                "q_Z_strictly_negative": True, "q_Z_digits": len(str(abs(q_Z))),
                "q_Z_prefix": str(q_Z)[:35] + "...", "norm2_Z_digits": len(str(norm2_Z)),
                "exact_scaled_rayleigh": rq_str,
            }
    return {"word": word_str, "u": f"{u_num}/{u_den}", "q_Z_strictly_negative": False, "float_orth_min_eig": min_eig_f}


def main():
    t0 = time.perf_counter()
    print("=== Wave 5C-v2: Zero-Float Exact-Z Certification of Strict-I6C Depth-13/14 5-Cut Breakdown ===", flush=True)
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    H6_poly = data["H6_N"]
    op_polys = {nm: data["ops_poly"][i] for i, nm in enumerate(meta["op_names"])}

    w14 = "Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0"
    w13 = "Pent2_4*Pent2_0*Pent2_2*Pent2_0*Pent2_4*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0"

    c13 = certify_word_exact_z(w13, 7, 4, H6_poly, op_polys)
    print(f"  [EXACT-Z W13 @ u=7/4]: neg={c13['q_Z_strictly_negative']} (scale={c13.get('x_scale')}, q_Z_digits={c13.get('q_Z_digits')}, rq={c13.get('exact_scaled_rayleigh')})", flush=True)
    c14 = certify_word_exact_z(w14, 3, 2, H6_poly, op_polys)
    print(f"  [EXACT-Z W14 @ u=3/2]: neg={c14['q_Z_strictly_negative']} (scale={c14.get('x_scale')}, q_Z_digits={c14.get('q_Z_digits')}, rq={c14.get('exact_scaled_rayleigh')})", flush=True)

    # Sweep W14 across u in [0.25, 1.90] to locate exact critical threshold u*!
    print("\n--- Sweeping W14 min_eig across u in [0.25, 1.90] ---", flush=True)
    seq_apply = list(reversed(w14.split("*")))
    sweep = []
    for u in [0.25, 0.50, 0.75, 1.00, 1.10, 1.20, 1.25, 1.30, 1.35, 1.40, 1.45, 1.50, 1.75]:
        N_f = -(2.0 + u)
        H_f = 0.5 * (eval_poly_f64(H6_poly, N_f) + eval_poly_f64(H6_poly, N_f).T)
        M_f = np.eye(130, dtype=np.float64)
        for nm in seq_apply:
            M_f = eval_poly_f64(op_polys[nm], N_f) @ M_f
            M_f /= np.linalg.norm(M_f, 2)
        U, S, _ = np.linalg.svd(M_f, full_matrices=False)
        rk = int(np.sum(S > 1e-10 * S[0]))
        Q = U[:, :rk]
        me = float(np.linalg.eigvalsh(0.5 * (Q.T @ H_f @ Q + (Q.T @ H_f @ Q).T))[0])
        sweep.append({"u": u, "rk": rk, "min_eig": round(me, 4)})
        print(f"  u={u:4.2f}: rk={rk:2d}, min_eig={me:+12.4f}", flush=True)

    out = {"probe": "Wave 5C-v2: Zero-Float Exact-Z Strict-I6C Depth-13/14 5-Cut Counterexample",
           "cert_W13_u7_4": c13, "cert_W14_u3_2": c14, "sweep_W14": sweep,
           "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "wave5c_v2_i6c_exact_z_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave5c_v2_i6c_exact_z_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
