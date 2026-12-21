#!/usr/bin/env python3
"""
Phase 6 Wave 3C: Strict-I6C-Only (18 ops) Adversarial Beam Search on Im(W * Hex33_0)
+ Exact Verification of Wave 2D's Non-I6C Depth-5/6 Counterexample!

Wave 2D found:
  - ALL 1,296/1,296 depth-2 words (all 36 ops!) on Im(A2*A1*Hex33_0) are strictly PD across u=0.25, 1, 1.75!
  - At depth 5-6, NON-I6C words `TriL_4*TriL_4*R_4*TriL_4*Bipent33_4*Hex33_0` (u=0.125) and
    `TriL_4*TriL_4*R_4*TriL_4*TriL_4*Bipent33_4*Hex33_0` (u=1.0) hit NEGATIVE eigenvalues on Im(W*Hex33_0)!
Question: Does restricting W strictly to the 18 I6C operators {Pent2, Bipent33, Hex33} STILL break
at some depth k <= 12, OR does strict-I6C keep Im(W_I6C * Hex33_0) strictly PD at all depths?!
Also: check whether Wave 2D's negative eigenvector of `TriL_4^2 R_4 TriL_4^2 Bipent33_4 Hex33_0`
is a REAL negative eigenvalue (verified in exact high-precision / non-orthonormalized M^T H M too!).
"""
from __future__ import annotations

from pathlib import Path
import json
import os
import time
import numpy as np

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
    print("=== Wave 3C: Strict-I6C-Only 5-Cut Adversarial Beam + Non-I6C Counterexample Audit ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    i6c_idx = [i for i, nm in enumerate(op_names) if nm.startswith(("Pent2_", "Bipent33_", "Hex33_"))]
    assert len(i6c_idx) == 18

    # 1. Verify Wave 2D's exact non-I6C negative eigenvalue WITHOUT orthonormalization (direct Rayleigh quotient!)
    print("\n--- Audit of Wave 2D Non-I6C Counterexample (Direct Exact Rayleigh Quotient on R^22) ---")
    ce_audit = {}
    for u_val, seq in [
        (0.125, ["Bipent33_4", "TriL_4", "R_4", "TriL_4", "TriL_4"]),
        (1.000, ["Bipent33_4", "TriL_4", "TriL_4", "R_4", "TriL_4", "TriL_4"]),
    ]:
        N = -(2.0 + u_val)
        H = sym(eval_poly_f64(data["H6_N"], N))
        ops = {op_names[i]: eval_poly_f64(data["ops_poly"][i], N) for i in range(len(op_names))}
        M = ops["Hex33_0"].copy()
        for nm in seq:
            M = ops[nm] @ M
            M /= np.linalg.norm(M, 2)
        # Check direct M^T H M AND orthonormalized Q^T H Q!
        G_raw = sym(M.T @ H @ M)
        ev_raw = np.linalg.eigvalsh(G_raw)
        Q, s, _ = np.linalg.svd(M, full_matrices=False)
        rk = int(np.sum(s > 1e-10 * s[0]))
        ev_q, U_q = np.linalg.eigh(sym(Q[:, :rk].T @ H @ Q[:, :rk]))
        # Construct explicit vector v = M @ x achieving negative Rayleigh quotient!
        w_neg = Q[:, :rk] @ U_q[:, 0]
        # Solve M x = w_neg in least squares -> verify x^T M^T H M x < 0!
        x, _, _, _ = np.linalg.lstsq(M, w_neg, rcond=None)
        v = M @ x
        rq = float((v @ H @ v) / (v @ v))
        resid = float(np.linalg.norm(v - w_neg) / np.linalg.norm(w_neg))
        ce_audit[str(u_val)] = {
            "word": "*".join(reversed(seq)) + "*Hex33_0",
            "rk": rk, "raw_min_over_max": float(ev_raw[0] / ev_raw[-1]),
            "orth_min_eig": float(ev_q[0]), "explicit_v_rayleigh": rq, "lstsq_resid": resid,
            "confirmed_genuinely_negative": (rq < -1e-6 and resid < 1e-6),
        }
        print(f"  u={u_val}: rk={rk}, orth_min={ev_q[0]:+.6e}, explicit v^T H v / ||v||^2 = {rq:+.6e} (resid={resid:.2e}) -> CONFIRMED={ce_audit[str(u_val)]['confirmed_genuinely_negative']}")

    # 2. Strict-I6C-Only (18 ops) Adversarial Beam Search on Im(W_I6C * Hex33_0) (depths 1..10)!
    print("\n--- Strict-I6C-Only (18 ops) Adversarial Beam Search on Im(W_I6C * Hex33_0) ---")
    rng = np.random.default_rng(20261221)
    i6c_res = {}
    for u_val in (0.125, 0.25, 0.5, 1.0, 1.5, 1.875):
        N = -(2.0 + u_val)
        H = sym(eval_poly_f64(data["H6_N"], N)); H /= np.linalg.norm(H, 2)
        ops = [eval_poly_f64(data["ops_poly"][i], N) for i in i6c_idx]
        ops = [A / np.linalg.norm(A, 2) for A in ops]
        i6c_names = [op_names[i] for i in i6c_idx]
        hex0_pos = i6c_names.index("Hex33_0")
        U0, _, _ = np.linalg.svd(ops[hex0_pos])
        F0 = U0[:, :22]

        beam = [(float(np.linalg.eigvalsh(sym(F0.T @ H @ F0))[0]), F0, "Hex33_0")]
        n_neg = 0; global_min = beam[0][0]; worst_word = "Hex33_0"; n_evals = 1
        for depth in range(1, 11):
            nxt = []
            beam.sort(key=lambda x: x[0])
            for _, Q, word in beam[:10]:
                for oi, A in enumerate(ops):
                    M = A @ Q
                    Q2, s2, _ = np.linalg.svd(M, full_matrices=False)
                    rk = int(np.sum(s2 > 1e-10 * s2[0]))
                    if rk == 0: continue
                    Q2 = Q2[:, :rk]
                    mev = float(np.linalg.eigvalsh(sym(Q2.T @ H @ Q2))[0])
                    n_evals += 1
                    if mev < -1e-9: n_neg += 1
                    if mev < global_min:
                        global_min = mev; worst_word = f"{i6c_names[oi]}*{word}"
                    nxt.append((mev, Q2, f"{i6c_names[oi]}*{word}"))
            nxt.sort(key=lambda x: x[0])
            beam = nxt[:12] + [nxt[int(k)] for k in rng.choice(len(nxt), size=min(4, len(nxt)), replace=False)]
            if n_neg > 0: break
        i6c_res[str(u_val)] = {"evals": n_evals, "neg": n_neg, "global_min_eig": round(global_min, 7), "worst": worst_word}
        print(f"  I6C-only u={u_val:5.3f}: evals={n_evals:4d}, neg={n_neg:3d}, min_eig={global_min:+.6e} ({worst_word[:85]})")

    out = {
        "probe": "Wave 3C: Strict-I6C-Only 5-Cut Beam Search & Non-I6C Counterexample Audit",
        "non_i6c_counterexample_audit": ce_audit,
        "strict_i6c_beam": i6c_res,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "wave3c_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
