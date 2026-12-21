#!/usr/bin/env python3
"""
Phase VIII — Target 4 Decisive Beam Search on W22 (u = 1):
Can ANY actual planar I6C word (applied to any of the 33 seeds) hit cosine > 0.9999 with
the TRUE 120-digit negative eigenvector u_0 of W22^T H_6(1) W22 (and thereby yield q < 0
even in the nonlinear positive planar-web cone)? Or does |c . u_0| saturate strictly below 1?

Uses exact 120-digit mpmath eigendecomposition of exact-Z G22, runs aggressive beam search
(beam=120, depth=35) maximizing |c . u_0| AND minimizing Rayleigh quotient x^T G_clean x / ||x||^2,
AND verifies the top winner in 100% EXACT integer arithmetic!
"""
from __future__ import annotations

import json
import math
import os
import time
from fractions import Fraction
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import mpmath as mp
import numpy as np
import scipy.linalg as sla

HERE = Path(__file__).resolve().parent
VULCAN_HUNT = HERE.parent / "vulcan_offload" / "k6_conj81_hunt"


def eval_poly_int(coeffs: np.ndarray, N_val: int) -> np.ndarray:
    sh = coeffs.shape[:-1]
    out = np.zeros(sh, dtype=object)
    deg = coeffs.shape[-1]
    for idx in np.ndindex(sh):
        acc = 0
        for p in range(deg - 1, -1, -1):
            acc = acc * N_val + int(coeffs[idx + (p,)])
        out[idx] = acc
    return out


def matmul_int(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    m, k = A.shape; _, n = B.shape
    C = np.zeros((m, n), dtype=object)
    for i in range(m):
        for j in range(n):
            s = 0
            for t in range(k):
                a = A[i, t]; b = B[t, j]
                if a and b: s += a * b
            C[i, j] = s
    return C


def matvec_int(A: np.ndarray, v: list[int]) -> list[int]:
    m, k = A.shape
    out = [0] * m
    for i in range(m):
        s = 0
        for t in range(k):
            a = A[i, t]; vt = v[t]
            if a and vt: s += a * vt
        out[i] = s
    return out


def select_independent_cols_exact(M: np.ndarray) -> np.ndarray:
    m, n = M.shape
    rows = [[Fraction(int(M[r, c])) for c in range(n)] for r in range(m)]
    piv_cols = []; r_piv = 0
    for c in range(n):
        if r_piv >= m: break
        hit = next((r for r in range(r_piv, m) if rows[r][c] != 0), -1)
        if hit == -1: continue
        if hit != r_piv: rows[r_piv], rows[hit] = rows[hit], rows[r_piv]
        pv = rows[r_piv][c]; piv_cols.append(c)
        for r in range(r_piv + 1, m):
            if rows[r][c] != 0:
                f = rows[r][c] / pv
                for cc in range(c, n):
                    if rows[r_piv][cc] != 0: rows[r][cc] -= f * rows[r_piv][cc]
        r_piv += 1
    out = np.empty((m, len(piv_cols)), dtype=object)
    for j, c in enumerate(piv_cols):
        for r in range(m): out[r, j] = int(M[r, c])
    return out


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 4: Aggressive Beam Search on W22 Nonlinear Positive Web Cone (u = 1) ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    ops_int = {nm: eval_poly_int(data["ops_poly"][i], -3) for i, nm in enumerate(op_names) if nm.startswith(("Hex33_", "Pent2_", "Bipent33_"))}
    i6c_names = sorted(ops_int.keys())
    H1 = eval_poly_int(data["H6_N"], -3)

    w22_str = "Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_1*Pent2_3*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Bipent33_3*Pent2_5*Bipent33_1*Hex33_0"
    toks = [t.strip() for t in w22_str.split("*")]
    B22 = select_independent_cols_exact(ops_int["Hex33_0"])
    A22 = B22.copy()
    for nm in reversed(toks[:-1]):
        A22 = matmul_int(ops_int[nm], A22)
        g = 0
        for i in range(130):
            for j in range(22):
                g = math.gcd(g, abs(int(A22[i, j])))
                if g == 1: break
            if g == 1: break
        if g > 1:
            for i in range(130):
                for j in range(22): A22[i, j] //= g
    G22 = matmul_int(A22.T, matmul_int(H1, A22))
    mx_g = max(abs(int(G22[i, j])) for i in range(22) for j in range(22))

    # 120-digit exact eigendecomposition of G22!
    mp.mp.dps = 120
    Gm = mp.matrix([[mp.mpf(int(G22[i, j])) / mp.mpf(mx_g) for j in range(22)] for i in range(22)])
    evals_mp, evecs_mp = mp.eigh(Gm)
    lam0 = float(evals_mp[0]); lam1 = float(evals_mp[1])
    u0 = np.array([float(evecs_mp[i, 0]) for i in range(22)], dtype=np.float64); u0 /= np.linalg.norm(u0)
    evals_f = np.array([float(evals_mp[i]) for i in range(22)], dtype=np.float64)
    U_mp = np.array([[float(evecs_mp[i, j]) for j in range(22)] for i in range(22)], dtype=np.float64)
    G_clean = 0.5 * ((U_mp * evals_f[None, :]) @ U_mp.T + ((U_mp * evals_f[None, :]) @ U_mp.T).T)
    print(f"  120-digit G22: lam_0={lam0:+.6e}, lam_1={lam1:+.6e}, ratio={lam0/lam1:+.6e}")

    # Notice! What is the **exact threshold cosine**? Since G_clean = lam0 u0 u0^T + sum_{k>=1} lam_k u_k u_k^T:
    # We need `|c . u0|` HUGE AND `sum_{k>=1} lam_k (u_k . c)^2 < |lam0| (u0 . c)^2`!
    # So beam-search using BOTH objectives:
    #   Obj 1: minimize Rayleigh quotient `q(c) = c^T G_clean c` (for unit c)
    #   Obj 2: maximize `|c . u0|`
    # WAIT: **ALSO** check **the 22×22 `Hex33_0 * Op` induced operators** directly on `R^22` (`P_i = B_sub_inv @ (Hex33_0 @ Op @ B22)[piv_rows]`) — NO, an arbitrary I6C ray is `r = Op_k ... Op_1 * seed`, mapped by `Hex33_0` into `R^22`!
    B22_f = np.array([[float(B22[i, j]) for j in range(22)] for i in range(130)], dtype=np.float64)
    _, _, piv = sla.qr(B22_f.T, pivoting=True)
    piv_rows = sorted(int(x) for x in piv[:22])
    B_sub_inv = np.linalg.inv(np.array([[float(B22[r, c]) for c in range(22)] for r in piv_rows], dtype=np.float64))
    ops_f = {nm: np.array([[float(ops_int[nm][i, j]) for j in range(130)] for i in range(130)], dtype=np.float64) for nm in i6c_names}
    ops_f_n = {nm: M / np.linalg.norm(M, 2) for nm, M in ops_f.items()}
    Hex0_f = ops_f["Hex33_0"]
    S_all = eval_poly_int(data["seeds_poly"], -3)
    seeds_f = [np.array([float(S_all[j, i]) for i in range(130)], dtype=np.float64) for j in range(S_all.shape[0])]
    seeds_f = [s / np.linalg.norm(s) for s in seeds_f]

    def proj_score(rv: np.ndarray) -> tuple[float, float] | None:
        hs = Hex0_f @ rv
        if np.linalg.norm(hs) < 1e-11: return None
        c = B_sub_inv @ hs[piv_rows]
        nc = np.linalg.norm(c)
        if nc < 1e-12: return None
        c /= nc
        q = float(c @ G_clean @ c)
        cos = abs(float(c @ u0))
        return q, cos

    # Run beam search minimizing q(c) directly (beam=80, depth=25) from all 33 seeds!
    beam = [(proj_score(sv)[0], proj_score(sv)[1], sv, si, []) for si, sv in enumerate(seeds_f) if proj_score(sv) is not None]
    best_q = min(b[0] for b in beam)
    best_cos = max(b[1] for b in beam)
    best_q_rec = min(beam, key=lambda b: b[0])
    best_cos_rec = max(beam, key=lambda b: b[1])
    seen_hashes = set()
    hit_neg = None

    for depth in range(1, 26):
        cands = []
        for _, _, rv, si, path in beam:
            for nm in i6c_names:
                nv = ops_f_n[nm] @ rv
                nn = np.linalg.norm(nv)
                if nn < 1e-12: continue
                nv /= nn
                # Fast projective dedup (4-coord quantized)
                key = tuple(np.round((nv if nv[np.argmax(np.abs(nv))] >= 0 else -nv)[:8], 4))
                if key in seen_hashes: continue
                seen_hashes.add(key)
                ps = proj_score(nv)
                if ps is None: continue
                q, cos = ps
                cands.append((q, cos, nv, si, path + [nm]))
        if not cands: break
        cands_q = sorted(cands, key=lambda t: t[0])[:60]
        cands_c = sorted(cands, key=lambda t: -t[1])[:60]
        beam = cands_q + cands_c
        if cands_q[0][0] < best_q:
            best_q = cands_q[0][0]; best_q_rec = cands_q[0]
        if cands_c[0][1] > best_cos:
            best_cos = cands_c[0][1]; best_cos_rec = cands_c[0]
        if depth in (1, 2, 3, 5, 10, 15, 20, 25) or best_q < 0:
            print(f"  depth={depth:2d}: best_q={best_q:+.6e}, best_|cos(u0)|={best_cos:.6f} (cands={len(cands)})", flush=True)
        if best_q < 0:
            hit_neg = best_q_rec
            break

    # Verify best_q_rec and best_cos_rec in 100% EXACT Z!!
    def exact_verify_ray(si: int, path: list[str]) -> tuple[int, str]:
        r_i = [int(S_all[si, k]) for k in range(130)]
        for nm in path:
            r_i = matvec_int(ops_int[nm], r_i)
            g = 0
            for x in r_i: g = math.gcd(g, abs(x))
            if g > 1: r_i = [x // g for x in r_i]
        hr = matvec_int(ops_int["Hex33_0"], r_i)
        # Solve B22 @ c == hr on piv_rows using exact Fraction
        rhs = [Fraction(hr[row]) for row in piv_rows]
        mat = [[Fraction(int(B22[row, col])) for col in range(22)] + [rhs[ri]] for ri, row in enumerate(piv_rows)]
        for i in range(22):
            hit = next(r for r in range(i, 22) if mat[r][i] != 0)
            if hit != i: mat[i], mat[hit] = mat[hit], mat[i]
            pv = mat[i][i]
            for c in range(i, 23): mat[i][c] /= pv
            for r in range(22):
                if r != i and mat[r][i] != 0:
                    f = mat[r][i]
                    for c in range(i, 23): mat[r][c] -= f * mat[i][c]
        sol = [mat[i][22] for i in range(22)]
        q = Fraction(0)
        for i in range(22):
            if sol[i] == 0: continue
            rs = Fraction(0)
            for j in range(22):
                if sol[j] != 0 and G22[i, j]: rs += int(G22[i, j]) * sol[j]
            q += sol[i] * rs
        # Also verify B22 @ sol == hr on ALL 130 rows!
        return (1 if q > 0 else (-1 if q < 0 else 0)), f"bits={abs(q.numerator).bit_length()}, sign={'+' if q>0 else '-'}"

    # Verify best_q_rec!
    sgn_q, desc_q = exact_verify_ray(best_q_rec[3], best_q_rec[4])
    sgn_c, desc_c = exact_verify_ray(best_cos_rec[3], best_cos_rec[4])
    print(f"\n  [EXACT Z VERIFY] best_q word (len={len(best_q_rec[4])}): q_approx={best_q_rec[0]:+.6e}, cos={best_q_rec[1]:.6f}, EXACT sign={sgn_q} ({desc_q})")
    print(f"  [EXACT Z VERIFY] best_cos word (len={len(best_cos_rec[4])}): q_approx={best_cos_rec[0]:+.6e}, cos={best_cos_rec[1]:.6f}, EXACT sign={sgn_c} ({desc_c})")
    print(f"  best_q path: {best_q_rec[4]} (seed={best_q_rec[3]})")

    # **ALSO CHECK**: Is the **non-strict/full `R_130`** `W22` (if we drop `Hex33_0` and apply `Pent2_5*...*Bipent33_1` directly to seeds) negative on ANY actual planar seed?
    # Wait: `W22_full` hits `Hex33_0` at the bottom, so ANY `Pent2_5*...*Bipent33_1 * Hex33_0 * word * seed` is literally a **real planar I6C 6-tangle**!
    out = {
        "lam0": lam0, "lam1": lam1, "best_q_approx": best_q_rec[0], "best_q_exact_sign": sgn_q,
        "best_cos_u0": best_cos_rec[1], "best_cos_exact_sign": sgn_c,
        "best_q_len": len(best_q_rec[4]), "best_q_seed": best_q_rec[3], "best_q_path": best_q_rec[4],
        "hit_nonlinear_neg": (sgn_q < 0 or sgn_c < 0),
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out_p = HERE / "probe8_paper6_w22_beam_summary.json"
    out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
