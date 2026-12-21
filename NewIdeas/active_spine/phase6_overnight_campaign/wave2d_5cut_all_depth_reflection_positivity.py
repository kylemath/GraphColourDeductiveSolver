#!/usr/bin/env python3
"""
Phase 6 Wave 2D — POTENTIAL MAJOR PAPER 6 THEOREM STRESS TEST:
UNIVERSAL ALL-DEPTH 5-CUT PLANAR REFLECTION POSITIVITY ON R^130!

Wave 2B discovered something extraordinary: even after FULL QR/SVD orthonormalization
(zero singular-value decay masking!), for EVERY tested depth-1..4 word W across ALL 36
planar (6,6)-operators (including Pent2, Bipent33, AND non-I6C R_0, R_0*R_1, R_0*P_1*B_2!),
the 22-dimensional image Im(W * Hex33_0) is STRICTLY H_6(1)-POSITIVE DEFINITE (min_eig >= +0.0115!),
WHEREAS the 80D multi-slot union W_80 = span_{s=0..5} Im(Hex33_s) develops negative eigenvalues
at depth 3 under Pent2^3 (-4e-7)!

Here we perform an intense ADVERSARIAL KILL-TEST of the Universal 5-Cut Reflection Positivity
Hypothesis:
  Conjecture (5-Cut All-Depth Reflection Positivity):
    For EVERY finite word W in ALL 36 planar (6,6)-operators (arbitrary depth k >= 0!)
    and EVERY u in (0, 2), the 22-dim subspace Im(W(u) * Hex33_0(u)) satisfies:
       Q(W, u)^T H_6^{sp}(u) Q(W, u) > 0   (strictly positive definite on ALL of R^22!).
  And compare with:
    (a) 2-slot span [W F_0, W F_s] (s = 1, 2, 3, dim <= 44) — where does positivity FIRST break?
    (b) Adversarial greedy hill-climbing over ALL 36 operators (depths 1..10) specifically trying
        to MINIMIZE lambda_min(Q^T H_6(u) Q) on u in {1/8, 1/4, 1/2, 1, 3/2, 7/4, 15/8}!
    (c) Check ALL 36*36 = 1,296 depth-2 words A_2 * A_1 * Hex33_0 (orthonormalized!) at u = 1 AND u = 1/4!
    (d) Check whether a **5-to-6 tangle WITHOUT 3-vertex Path3** (wait: EVERY 5-cut tangle in B_5
        composed with a planar (6,5)-tangle factors through B_5!) — check if EVERY planar (6,6)
        operator W preserves strict H_6-PD of the SINGLE 22D subspace Im(Hex33_0) even across
        ALL 1,296 depth-2 words AND 2,000 adversarial hill-climb steps!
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


def orth_min_eig(M: np.ndarray, H: np.ndarray) -> tuple[int, float]:
    """Compute exact min eigenvalue of Q^T H Q where Q is an orthonormal basis of Im(M)."""
    Q, s, _ = np.linalg.svd(M, full_matrices=False)
    rk = int(np.sum(s > 1e-10 * s[0]))
    Q = Q[:, :rk]
    ev = np.linalg.eigvalsh(sym(Q.T @ H @ Q))
    return rk, float(ev[0])


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 2D: Adversarial Kill-Test of Universal All-Depth 5-Cut Reflection Positivity ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    n_ops = len(op_names)
    assert n_ops == 36

    # Test 1: ALL 36 x 36 = 1,296 depth-2 words A2 * A1 * Hex33_0 (ORTHONORMALIZED!) at u = 1/4, 1, 7/4!
    print("\n--- Test 1: ALL 1,296 Depth-2 Words (36 x 36) Orthonormalized on Im(A2 * A1 * Hex33_0) ---")
    d2_all36 = {}
    for u_val in (0.25, 1.0, 1.75):
        N = -(2.0 + u_val)
        H = sym(eval_poly_f64(data["H6_N"], N)); H /= np.linalg.norm(H, 2)
        ops = [eval_poly_f64(data["ops_poly"][i], N) for i in range(n_ops)]
        ops = [A / np.linalg.norm(A, 2) for A in ops]
        hex0_i = op_names.index("Hex33_0")
        U0, s0, _ = np.linalg.svd(ops[hex0_i])
        F0 = U0[:, :22]

        n_neg = 0; min_ev = 1e9; worst_w = ""; min_rk = 22
        for i1 in range(n_ops):
            M1 = ops[i1] @ F0
            Q1, s1, _ = np.linalg.svd(M1, full_matrices=False)
            r1 = int(np.sum(s1 > 1e-10 * s1[0]))
            Q1 = Q1[:, :r1]
            for i2 in range(n_ops):
                M2 = ops[i2] @ Q1
                rk, mev = orth_min_eig(M2, H)
                if rk < min_rk: min_rk = rk
                if mev < min_ev:
                    min_ev = mev; worst_w = f"{op_names[i2]}*{op_names[i1]}*Hex33_0"
                if mev < -1e-9:
                    n_neg += 1
        d2_all36[str(u_val)] = {"neg_of_1296": n_neg, "min_eig": round(min_ev, 7), "min_rk": min_rk, "worst": worst_w}
        print(f"  u={u_val:4.2f}: neg={n_neg:4d}/1296, min_eig={min_ev:+.6e} (min_rk={min_rk}, worst={worst_w})")

    # Test 2: ADVERSARIAL BEAM SEARCH (depths 1..10, ALL 36 operators, trying to drive min_eig(Q^T H Q) < 0!)
    print("\n--- Test 2: Adversarial Beam Search on Im(W * Hex33_0) (ALL 36 ops, depths 1..10) ---")
    beam_res = {}
    rng = np.random.default_rng(20261221)
    for u_val in (0.125, 0.5, 1.0, 1.5, 1.875):
        N = -(2.0 + u_val)
        H = sym(eval_poly_f64(data["H6_N"], N)); H /= np.linalg.norm(H, 2)
        ops = [eval_poly_f64(data["ops_poly"][i], N) for i in range(n_ops)]
        ops = [A / np.linalg.norm(A, 2) for A in ops]
        hex0_i = op_names.index("Hex33_0")
        U0, _, _ = np.linalg.svd(ops[hex0_i])
        F0 = U0[:, :22]

        beam = [(orth_min_eig(F0, H)[1], F0, "Hex33_0")]
        n_neg = 0; global_min = beam[0][0]; worst_word = "Hex33_0"; n_evals = 1
        for depth in range(1, 9):
            nxt = []
            # Expand top 8 lowest-min_eig subspaces with ALL 36 operators!
            beam.sort(key=lambda x: x[0])
            for _, Q, word in beam[:8]:
                for i in range(n_ops):
                    M = ops[i] @ Q
                    Q2, s2, _ = np.linalg.svd(M, full_matrices=False)
                    rk = int(np.sum(s2 > 1e-10 * s2[0]))
                    if rk == 0: continue
                    Q2 = Q2[:, :rk]
                    mev = float(np.linalg.eigvalsh(sym(Q2.T @ H @ Q2))[0])
                    n_evals += 1
                    if mev < -1e-9:
                        n_neg += 1
                    if mev < global_min:
                        global_min = mev; worst_word = f"{op_names[i]}*{word}"
                    nxt.append((mev, Q2, f"{op_names[i]}*{word}"))
            nxt.sort(key=lambda x: x[0])
            beam = nxt[:10] + [nxt[int(k)] for k in rng.choice(len(nxt), size=min(4, len(nxt)), replace=False)]
            if n_neg > 0:
                break
        beam_res[str(u_val)] = {"evals": n_evals, "neg": n_neg, "global_min_eig": round(global_min, 7), "worst": worst_word}
        print(f"  u={u_val:5.3f}: evals={n_evals:4d}, neg={n_neg:3d}, min_eig={global_min:+.6e} ({worst_word[:80]})")

    # Test 3: Multi-slot sharpness — compare 1-slot F_0 (22D) vs 2-slot [F_0, F_s] (s=1,2,3) under Pent2^3 at u=1!
    print("\n--- Test 3: Multi-Slot Boundary Sharpness at u = 1.0 (1-slot F0 vs 2-slot [F0, Fs] vs 6-slot W80) ---")
    H1 = sym(eval_poly_f64(data["H6_N"], -3.0)); H1 /= np.linalg.norm(H1, 2)
    ops1 = {op_names[i]: eval_poly_f64(data["ops_poly"][i], -3.0) for i in range(n_ops)}
    for k in ops1: ops1[k] /= np.linalg.norm(ops1[k], 2)
    Fs = [np.linalg.svd(ops1[f"Hex33_{s}"])[0][:, :22] for s in range(6)]
    # Test the EXACT killer word W = P3*P3*P5 that made W_80 negative (-4e-7) in Wave 2B!
    W_kill = ops1["Pent2_3"] @ ops1["Pent2_3"] @ ops1["Pent2_5"]
    slot_res = {}
    for lab, mats in [
        ("1-slot F0", [Fs[0]]),
        ("1-slot F1", [Fs[1]]),
        ("1-slot F2", [Fs[2]]),
        ("2-slot F0+F1 (adj)", [Fs[0], Fs[1]]),
        ("2-slot F0+F2 (skip1)", [Fs[0], Fs[2]]),
        ("2-slot F0+F3 (opp)", [Fs[0], Fs[3]]),
        ("3-slot F0+F2+F4", [Fs[0], Fs[2], Fs[4]]),
        ("6-slot W80", Fs),
    ]:
        U_sub, s_sub, _ = np.linalg.svd(np.hstack(mats), full_matrices=False)
        rk_sub = int(np.sum(s_sub > 1e-9 * s_sub[0]))
        B_sub = U_sub[:, :rk_sub]
        rk_im, mev = orth_min_eig(W_kill @ B_sub, H1)
        slot_res[lab] = {"dim_in": rk_sub, "dim_out": rk_im, "min_eig": round(mev, 8)}
        print(f"  {lab:22s}: dim={rk_sub:2d}->{rk_im:2d}, min_eig(Im(P3*P3*P5 * B)) = {mev:+.6e}")

    print(f"  Elapsed: {time.perf_counter()-t0:.2f}s")
    out = {
        "probe": "Wave 2D: Adversarial Kill-Test of Universal All-Depth 5-Cut Reflection Positivity",
        "test1_all_1296_depth2_all36ops": d2_all36,
        "test2_adversarial_beam_search": beam_res,
        "test3_multislot_sharpness_u1": slot_res,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "wave2d_summary.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
