#!/usr/bin/env python3
"""
Phase 6 Wave 5C — Paper 6 k = 6 Symplectic Reflection Positivity Deep Probe & Exact-Z Bareiss Proof:
  1. ZERO-FLOAT EXACT-INTEGER (Z) BAREISS CERTIFICATION that the 80 x 80 pullback
     `Pent2_0^T H_6(u) Pent2_0 |_{W_80}` is STRICTLY POSITIVE DEFINITE (all 80 leading
     principal minors strictly > 0 in exact Python `int`!) at u = 1 (N = -3), u = 1/2, and u = 3/2!
  2. DEEP DEPTH-20 ADVERSARIAL BEAM SEARCH on Strict-I6C (18 ops: Pent2, Bipent33, Hex33)
     trying to break 5-cut positivity on `Im(W_I6C * Hex33_0)` across u in {0.25, 0.5, 1.0, 1.5, 1.75}.
"""
from __future__ import annotations

import json
import os
import time
from fractions import Fraction
from pathlib import Path
import numpy as np

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

REPO = Path(__file__).resolve().parents[3]
VULCAN_HUNT = REPO / "NewIdeas/active_spine/vulcan_offload/k6_conj81_hunt"
HERE = Path(__file__).resolve().parent


def eval_poly_exact_int(coeffs: np.ndarray, num: int, den: int) -> list[list[int]]:
    """Evaluate matrix polynomial sum_{p=0}^D C[..., p] * (num/den)^p scaled by den^D in pure Python `int`!"""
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


def exact_rref_basis_cols(M_int: list[list[int]]) -> tuple[list[list[int]], list[int]]:
    """Exact Fraction RREF pivot columns of M_int (rows x cols) -> integer basis columns of im(M_int)."""
    rows, cols = len(M_int), len(M_int[0])
    A = [[Fraction(M_int[r][c]) for c in range(cols)] for r in range(rows)]
    piv_cols = []
    r = 0
    for c in range(cols):
        if r >= rows: break
        piv = None
        for rr in range(r, rows):
            if A[rr][c] != 0:
                piv = rr; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        row_r = [x / pv for x in A[r]]
        A[r] = row_r
        for rr in range(r + 1, rows):
            f = A[rr][c]
            if f != 0:
                row_rr = A[rr]
                for cc in range(c, cols):
                    row_rr[cc] -= f * row_r[cc]
        piv_cols.append(c)
        r += 1
    B_Z = [[M_int[rr][cc] for cc in piv_cols] for rr in range(rows)]
    return B_Z, piv_cols


def exact_bareiss_all_pos(G_int: list[list[int]]) -> tuple[bool, int, int]:
    """Zero-float exact integer Bareiss test: returns (all_pos, num_pos_minors, det_digits)."""
    n = len(G_int)
    A = [row[:] for row in G_int]
    prev_piv = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False, k, len(str(abs(piv)))
        for i in range(k + 1, n):
            ai = A[i]; ak = A[k]; aik = ai[k]
            for j in range(k + 1, n):
                num = piv * ai[j] - aik * ak[j]
                assert num % prev_piv == 0, f"Bareiss exact division failed at ({k},{i},{j})"
                ai[j] = num // prev_piv
        prev_piv = piv
    return True, n, len(str(abs(prev_piv)))


def matmul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n, k_len, m = len(A), len(B), len(B[0])
    # Sparse optimization over A
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        ai = A[i]
        nz = [(k, ai[k]) for k in range(k_len) if ai[k] != 0]
        oi = out[i]
        for k, aik in nz:
            bk = B[k]
            for j in range(m):
                v = bk[j]
                if v:
                    oi[j] += aik * v
    return out


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 5C: Exact-Z Bareiss Certification of Pent2_0|W_80 & Depth-20 Strict-I6C Beam ===", flush=True)
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    H6_poly = data["H6_N"]  # exact integer polynomial coefficients in N = -(2 + u)!
    names = meta["op_names"]
    op_polys = {nm: data["ops_poly"][i] for i, nm in enumerate(names)}
    print(f"  Loaded k=6 dataset: H6_N shape={H6_poly.shape}, n_ops={len(names)}", flush=True)

    # PART 1: Zero-Float Exact-Integer (Z) Bareiss Proof for Pent2_0^T H_6(u) Pent2_0 |_{W_80} at u = 1, 1/2, 3/2!
    # Notice: N = -(2 + u), so u = 1 -> N = -3; u = 1/2 -> N = -5/2; u = 3/2 -> N = -7/2!
    bareiss_results = {}
    for label, u_num, u_den in [("u=1", 1, 1), ("u=1/2", 1, 2), ("u=3/2", 3, 2)]:
        t_b = time.perf_counter()
        N_num, N_den = -(2 * u_den + u_num), u_den
        H_int = eval_poly_exact_int(H6_poly, N_num, N_den)
        # Verify H_int is symmetric!
        for i in range(130):
            for j in range(i + 1, 130):
                assert H_int[i][j] == H_int[j][i], f"H not sym at {i},{j}"
        # Build HexSum_int at this exact N
        HexSum_int = [[0] * 130 for _ in range(130)]
        for r in range(6):
            Hr = eval_poly_exact_int(op_polys[f"Hex33_{r}"], N_num, N_den)
            for i in range(130):
                for j in range(130):
                    HexSum_int[i][j] += Hr[i][j]
        B_Z, piv_cols = exact_rref_basis_cols(HexSum_int)
        rk = len(piv_cols)
        P0_int = eval_poly_exact_int(op_polys["Pent2_0"], N_num, N_den)
        PB = matmul_int(P0_int, B_Z)  # 130 x rk
        HPB = matmul_int(H_int, PB)   # 130 x rk
        PB_T = [[PB[r][c] for r in range(130)] for c in range(rk)]
        G_Z = matmul_int(PB_T, HPB)   # rk x rk exact symmetric integer matrix!
        for i in range(rk):
            for j in range(i + 1, rk):
                assert G_Z[i][j] == G_Z[j][i]
        all_pos, n_pos, det_digits = exact_bareiss_all_pos(G_Z)
        bareiss_results[label] = {
            "N_frac": f"{N_num}/{N_den}", "rank_W": rk, "all_pos_exact_Z": all_pos,
            "num_pos_leading_minors": n_pos, "det_digits": det_digits,
            "elapsed_s": round(time.perf_counter() - t_b, 2),
        }
        print(f"  [EXACT-Z BAREISS {label} (N={N_num}/{N_den})] rank_W={rk}, all_pos={all_pos} "
              f"({n_pos}/{rk} leading minors > 0, det_digits={det_digits}, {bareiss_results[label]['elapsed_s']}s)", flush=True)

    # PART 2: Depth-20 Adversarial Beam Search on Strict-I6C (18 ops: Pent2, Bipent33, Hex33)
    i6c_names = [nm for nm in names if nm.startswith(("Pent2_", "Bipent33_", "Hex33_"))]
    assert len(i6c_names) == 18
    beam_results = {}
    for u_val in [0.25, 0.5, 1.0, 1.5, 1.75]:
        N_val = -(2.0 + u_val)
        Hu = eval_poly_f64(H6_poly, N_val)
        Hu = 0.5 * (Hu + Hu.T)
        i6c_mats = [eval_poly_f64(op_polys[nm], N_val) for nm in i6c_names]
        H0 = eval_poly_f64(op_polys["Hex33_0"], N_val)
        U0, S0, _ = np.linalg.svd(H0, full_matrices=False)
        Q0 = U0[:, S0 > 1e-10]
        M0 = 0.5 * (Q0.T @ Hu @ Q0 + (Q0.T @ Hu @ Q0).T)
        me0 = float(np.linalg.eigvalsh(M0)[0])
        beam = [(me0, "Hex33_0", Q0)]
        global_min_eig = me0
        global_min_word = "Hex33_0"
        total_tested = 1
        neg_found = None
        BEAM_W = 24
        MAX_DEPTH = 20
        for depth in range(1, MAX_DEPTH + 1):
            cands = []
            seen_sigs = set()
            for _, w_str, Q in beam:
                for nm, Op in zip(i6c_names, i6c_mats):
                    img = Op @ Q
                    U, S, _ = np.linalg.svd(img, full_matrices=False)
                    rk = int(np.sum(S > 1e-10))
                    if rk == 0: continue
                    Qn = U[:, :rk]
                    M = Qn.T @ Hu @ Qn
                    M = 0.5 * (M + M.T)
                    me = float(np.linalg.eigvalsh(M)[0])
                    total_tested += 1
                    if me < global_min_eig:
                        global_min_eig = me
                        global_min_word = f"{nm}*{w_str}"
                    if me < -1e-9:
                        neg_found = {"depth": depth, "min_eig": me, "word": f"{nm}*{w_str}", "rank": rk}
                        break
                    sig = (rk, round(me, 7), round(float(np.trace(M)), 5))
                    if sig not in seen_sigs:
                        seen_sigs.add(sig)
                        cands.append((me, f"{nm}*{w_str}", Qn))
                if neg_found: break
            if neg_found: break
            cands.sort(key=lambda x: x[0])
            beam = cands[:BEAM_W]
            if not beam: break
        beam_results[f"u={u_val}"] = {
            "max_depth": MAX_DEPTH, "total_subspaces_tested": total_tested,
            "global_min_eig": round(global_min_eig, 8), "min_word": global_min_word[:160],
            "neg_found": neg_found,
        }
        print(f"  [I6C depth-20 beam u={u_val}] tested={total_tested:,}, min_eig={global_min_eig:+.8f}, neg={neg_found}", flush=True)

    out = {
        "probe": "Wave 5C: Exact-Z Bareiss Certification of Pent2_0|W_80 + Depth-20 Strict-I6C Beam",
        "exact_z_bareiss": bareiss_results,
        "depth20_beam": beam_results,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "wave5c_i6c_depth20_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave5c_i6c_depth20_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
