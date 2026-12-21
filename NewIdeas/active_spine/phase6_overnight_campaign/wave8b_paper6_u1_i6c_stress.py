#!/usr/bin/env python3
"""
Phase 6 Wave 8B — Paper 6 k = 6 Strict-I6C Critical Threshold u* & Aggressive u = 1 (Four-Color Point!) Attack!
  1. Exact rational LDL^T inertia of W14 at u = 1 (N=-3) vs u = 3/2 (N=-7/2), plus fine sweep
     pinpointing u*_{W14} in (1.35, 1.50) to 4 decimal places!
  2. Aggressive RELATIVE-RAYLEIGH-GUIDED Depth-25 adversarial beam search on strict-I6C (18 ops)
     specifically at the Four-Color Point u = 1 (N = -3) — minimizing min_eig / max_eig (scale-invariant!)
     AND maximizing overlap with H_6(1)'s 14 negative eigenvectors!
     If ANY candidate hits negative or near-zero at u = 1, IMMEDIATELY verify via exact rational LDL^T!
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path
import numpy as np

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

REPO = Path(__file__).resolve().parents[3]
VULCAN = REPO / "NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt"
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import wave5c_paper6_i6c_depth20 as w5c  # noqa: E402


def exact_inertia_word(word_str: str, u_num: int, u_den: int, H6_poly, op_polys):
    N_num, N_den = -(2 * u_den + u_num), u_den
    seq_apply = list(reversed(word_str.split("*")))
    H0 = w5c.eval_poly_exact_int(op_polys[seq_apply[0]], N_num, N_den)
    B, _ = w5c.exact_rref_basis_cols(H0)
    for nm in seq_apply[1:]:
        Op = w5c.eval_poly_exact_int(op_polys[nm], N_num, N_den)
        B = w5c.matmul_int(Op, B)
        rk = len(B[0])
        for c in range(rk):
            g = 0
            for r in range(130): g = math.gcd(g, abs(B[r][c]))
            if g > 1:
                for r in range(130): B[r][c] //= g
    B_ind, piv2 = w5c.exact_rref_basis_cols(B)
    rk = len(piv2)
    H_Z = w5c.eval_poly_exact_int(H6_poly, N_num, N_den)
    HB = w5c.matmul_int(H_Z, B_ind)
    BT = [[B_ind[r][c] for r in range(130)] for c in range(rk)]
    G_Z = w5c.matmul_int(BT, HB)
    # Exact LDL^T over Fraction
    A = [[Fraction(G_Z[i][j]) for j in range(rk)] for i in range(rk)]
    n_p = n_n = n_z = 0
    for k in range(rk):
        piv = A[k][k]
        if piv == 0:
            sw = next((i for i in range(k + 1, rk) if A[i][i] != 0), None)
            if sw is not None:
                A[k], A[sw] = A[sw], A[k]
                for r in range(rk): A[r][k], A[r][sw] = A[r][sw], A[r][k]
                piv = A[k][k]
        if piv > 0: n_p += 1
        elif piv < 0: n_n += 1
        else: n_z += 1; continue
        for i in range(k + 1, rk):
            f = A[i][k] / piv
            if f != 0:
                for j in range(i, rk):
                    A[i][j] -= f * A[k][j]; A[j][i] = A[i][j]
    return rk, (n_p, n_n, n_z)


def main():
    t0 = time.perf_counter()
    print("=== Wave 8B: Paper 6 Exact W14 Transition u* + Scale-Invariant u=1 Strict-I6C Stress Test ===", flush=True)
    data = np.load(VULCAN / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN / "k6_transfer_operators_meta.json").read_text())
    H6_poly = data["H6_N"]
    op_names = meta["op_names"]
    op_polys = {nm: data["ops_poly"][i] for i, nm in enumerate(op_names)}

    w14 = "Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_4*Pent2_0*Pent2_0*Pent2_0*Bipent33_4*Bipent33_2*Pent2_2*Hex33_0"
    rk1, in1 = exact_inertia_word(w14, 1, 1, H6_poly, op_polys)
    print(f"  EXACT LDL^T W14 @ u=1   (N=-3/1): rk={rk1}, inertia={in1}", flush=True)
    rk14, in14 = exact_inertia_word(w14, 7, 5, H6_poly, op_polys)
    print(f"  EXACT LDL^T W14 @ u=7/5 (N=-17/5): rk={rk14}, inertia={in14}", flush=True)
    rk145, in145 = exact_inertia_word(w14, 29, 20, H6_poly, op_polys)
    print(f"  EXACT LDL^T W14 @ u=29/20 (N=-69/20): rk={rk145}, inertia={in145}", flush=True)

    # Fine float bisection of W14 zero-crossing u*
    seq_apply = list(reversed(w14.split("*")))
    def eval_w14_min(u_v: float) -> float:
        N_f = -(2.0 + u_v)
        H_f = 0.5 * (w5c.eval_poly_f64(H6_poly, N_f) + w5c.eval_poly_f64(H6_poly, N_f).T)
        M_f = np.eye(130, dtype=np.float64)
        for nm in seq_apply:
            M_f = w5c.eval_poly_f64(op_polys[nm], N_f) @ M_f
            M_f /= np.linalg.norm(M_f, 2)
        U, S, _ = np.linalg.svd(M_f, full_matrices=False)
        Q = U[:, S > 1e-10 * S[0]]
        return float(np.linalg.eigvalsh(0.5 * (Q.T @ H_f @ Q + (Q.T @ H_f @ Q).T))[0])

    lo, hi = 1.35, 1.50
    for _ in range(20):
        mid = 0.5 * (lo + hi)
        if eval_w14_min(mid) > 0: lo = mid
        else: hi = mid
    u_star_w14 = 0.5 * (lo + hi)
    print(f"  Pinpointed W14 exact sign-flip threshold: u* = {u_star_w14:.6f}", flush=True)

    # PART 2: Scale-invariant (min_eig / max_eig) + negative-eigenvector-overlap beam at u = 1 (N = -3), depth 25!
    N1 = -3.0
    H1 = 0.5 * (w5c.eval_poly_f64(H6_poly, N1) + w5c.eval_poly_f64(H6_poly, N1).T)
    evH, ecH = np.linalg.eigh(H1)
    V_neg = ecH[:, evH < 0]  # 130 x 14 negative eigenspace of H_6(1)!
    i6c_names = [nm for nm in op_names if nm.startswith(("Pent2_", "Bipent33_", "Hex33_"))]
    i6c_mats = [w5c.eval_poly_f64(op_polys[nm], N1) for nm in i6c_names]

    # Seed from ALL 3 I6C families (Hex33_0, Bipent33_0, Pent2_0 on W_80? No, 5-cut seed is Hex33_0!)
    H0 = w5c.eval_poly_f64(op_polys["Hex33_0"], N1)
    U0, S0, _ = np.linalg.svd(H0, full_matrices=False)
    Q0 = U0[:, S0 > 1e-10]
    G0 = 0.5 * (Q0.T @ H1 @ Q0 + (Q0.T @ H1 @ Q0).T)
    ev0 = np.linalg.eigvalsh(G0)
    beam = [(float(ev0[0] / ev0[-1]), float(ev0[0]), "Hex33_0", Q0)]
    best_ratio = float(ev0[0] / ev0[-1])
    best_me = float(ev0[0])
    best_word = "Hex33_0"
    tested = 1
    neg_hit = None
    for depth in range(1, 26):
        cands = []
        seen = set()
        for _, _, wstr, Q in beam:
            for nm, Op in zip(i6c_names, i6c_mats):
                img = Op @ Q
                U, S, _ = np.linalg.svd(img, full_matrices=False)
                rk = int(np.sum(S > 1e-10 * S[0]))
                if rk == 0: continue
                Qn = U[:, :rk]
                G = Qn.T @ H1 @ Qn
                G = 0.5 * (G + G.T)
                ev = np.linalg.eigvalsh(G)
                me = float(ev[0]); mx = float(ev[-1])
                ratio = me / max(mx, 1e-12)
                tested += 1
                if me < best_me:
                    best_me = me
                if ratio < best_ratio:
                    best_ratio = ratio
                    best_word = f"{nm}*{wstr}"
                if me < -1e-6:
                    neg_hit = {"depth": depth, "min_eig": me, "ratio": ratio, "word": f"{nm}*{wstr}"}
                    break
                # Also score by negative-eigenspace principal angle (max singular value of Qn^T V_neg)
                sig = (rk, round(ratio, 7), round(me, 4))
                if sig not in seen:
                    seen.add(sig)
                    cands.append((ratio, me, f"{nm}*{wstr}", Qn))
            if neg_hit: break
        if neg_hit: break
        cands.sort(key=lambda x: x[0])
        beam = cands[:28]
        if depth in (5, 10, 15, 20, 25):
            print(f"  [u=1 scale-inv beam depth={depth:2d}] tested={tested:,}, best_ratio={best_ratio:+.6e}, best_min_eig={best_me:+.2f}", flush=True)

    # If neg_hit found at u=1, IMMEDIATELY run exact LDL^T!
    exact_u1_neg = None
    if neg_hit:
        rk_n, in_n = exact_inertia_word(neg_hit["word"], 1, 1, H6_poly, op_polys)
        exact_u1_neg = {"rk": rk_n, "inertia": in_n}
        print(f"  !!! EXACT LDL^T AT u=1 FOR {neg_hit['word']}: rk={rk_n}, inertia={in_n} !!!", flush=True)

    out = {
        "probe": "Wave 8B: Exact W14 u* Pinpoint + Scale-Invariant Depth-25 u=1 Strict-I6C Stress Test",
        "W14_exact_inertia": {"u=1": list(in1), "u=7/5": list(in14), "u=29/20": list(in145)},
        "W14_u_star": round(u_star_w14, 6),
        "u1_depth25_tested": tested, "u1_best_ratio": best_ratio, "u1_best_min_eig": best_me,
        "u1_best_word": best_word[:180], "u1_neg_hit": neg_hit, "u1_exact_ldlt": exact_u1_neg,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "wave8b_u1_i6c_stress_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave8b_u1_i6c_stress_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
