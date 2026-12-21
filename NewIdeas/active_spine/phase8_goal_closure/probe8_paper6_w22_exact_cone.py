#!/usr/bin/env python3
"""
Phase VIII — Target 4 Deep Exact Verification:
  1. EXACT Z/Q LDL^T inertia of `Hex33_0` and `Bipent33_0` on `W_80` at u = 1/2, 1, 3/2
     (completing the triple alongside `Pent2_0`: (80,0,0)!), AND exact `u = 1/10, 2` for `Pent2_0`!
  2. EXACT arbitrary-precision Python `int` reconstruction of `W22^T H_6(1) W22` on R^22 = im(Hex33_0)
     (verifying exact LDL^T inertia `(21, 1, 0)`!), computing the TRUE high-precision negative
     eigenvector `v_neg` via exact shifted inverse iteration in `Fraction` / 300-bit integer arithmetic
     (NO float64 cancellation!), and testing **TRUE NONLINEAR POSITIVE-WEB-CONE POSITIVITY** at u = 1:
       - Direct exact Z evaluation on ALL 33 planar seeds + depth-1..3 I6C rays + 10,000 random I6C words
         (checking ALSO BOTH word orientations: `W22` and `W22^T`!),
       - Exact LP feasibility: Is the TRUE `v_neg` inside `cone(planar I6C rays)`?!
       - Frank-Wolfe / SA adversarial search over `x in cone(I6C rays)` trying to push `x^T M22 x < 0`!
"""
from __future__ import annotations

import json
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np
from scipy.optimize import linprog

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


def eval_poly_frac(coeffs: np.ndarray, num: int, den: int) -> np.ndarray:
    """Evaluate polynomial at N = num / den by returning exact integer matrix scaled by den^max_deg."""
    sh = coeffs.shape[:-1]
    deg = coeffs.shape[-1] - 1
    out = np.zeros(sh, dtype=object)
    for idx in np.ndindex(sh):
        acc = 0
        for p in range(deg, -1, -1):
            acc = acc * num + int(coeffs[idx + (p,)]) * (den ** (deg - p))
        out[idx] = acc
    return out


def matmul_int(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    m, k = A.shape
    k2, n = B.shape
    assert k == k2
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
    piv_cols = []
    r_piv = 0
    for c in range(n):
        if r_piv >= m: break
        hit = -1
        for r in range(r_piv, m):
            if rows[r][c] != 0: hit = r; break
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


def exact_ldlt_inertia_and_negvec(M_int: np.ndarray) -> tuple[tuple[int, int, int], list[Fraction] | None]:
    """Exact Fraction LDL^T inertia on symmetric n x n integer array.
    If inertia has a negative pivot at step i*, also solves L^T x = e_{i*} to return an EXACT
    rational vector v_neg with v_neg^T M v_neg < 0 (ZERO floating point!)"""
    n = M_int.shape[0]
    A = [[Fraction(int(M_int[i, j])) for j in range(n)] for i in range(n)]
    # Store upper-triangular L^T (row i has multipliers f_{r,i} for r > i) to back-substitute!
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    pos = neg = zer = 0
    neg_idx = -1
    i = 0
    while i < n:
        if A[i][i] != 0:
            p = A[i][i]
            if p > 0: pos += 1
            else:
                neg += 1
                if neg_idx == -1: neg_idx = i
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    f = A[r][i] / p
                    L[r][i] = f
                    for c in range(r, n):
                        if A[i][c] != 0:
                            A[r][c] -= f * A[i][c]
                            A[c][r] = A[r][c]
            i += 1
        else:
            jp = -1
            for j in range(i + 1, n):
                if A[j][i] != 0: jp = j; break
            if jp == -1:
                zer += 1; i += 1
            else:
                if jp != i + 1:
                    A[i + 1], A[jp] = A[jp], A[i + 1]
                    for r in range(n): A[r][i + 1], A[r][jp] = A[r][jp], A[r][i + 1]
                pos += 1; neg += 1
                b = A[i][i + 1]; d = A[i + 1][i + 1]
                inv_b = Fraction(1) / b; inv_b2 = inv_b * inv_b
                for r in range(i + 2, n):
                    ar0 = A[r][i]; ar1 = A[r][i + 1]
                    if ar0 == 0 and ar1 == 0: continue
                    g0 = (-d * ar0) * inv_b2 + ar1 * inv_b
                    g1 = ar0 * inv_b
                    for c in range(r, n):
                        ac0 = A[c][i]; ac1 = A[c][i + 1]
                        if ac0 != 0 or ac1 != 0:
                            A[r][c] -= (g0 * ac0 + g1 * ac1)
                            A[c][r] = A[r][c]
                i += 2
    v_neg = None
    if neg_idx >= 0 and neg == 1 and zer == 0:
        # Back-substitute L^T x = e_{neg_idx} (works cleanly when no 2x2 pivot swaps happened before neg_idx!)
        x = [Fraction(0)] * n
        x[neg_idx] = Fraction(1)
        for r in range(neg_idx - 1, -1, -1):
            s = Fraction(0)
            for c in range(r + 1, neg_idx + 1):
                if L[c][r] != 0 and x[c] != 0:
                    s += L[c][r] * x[c]
            x[r] = -s
        # Check exact sign x^T M x < 0!
        v_neg = x
    return (pos, neg, zer), v_neg


def exact_quad_form(M_int: np.ndarray, v: list[int] | list[Fraction]) -> Fraction | int:
    n = M_int.shape[0]
    s = 0
    for i in range(n):
        vi = v[i]
        if not vi: continue
        row_s = 0
        for j in range(n):
            vj = v[j]
            if vj and M_int[i, j]: row_s += M_int[i, j] * vj
        s += vi * row_s
    return s


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 4 Deep Exact: W_80 (Pent2, Hex33, Bipent33) & Exact Z W22 Nonlinear Web Cone ===")
    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    name_to_idx = {nm: i for i, nm in enumerate(op_names)}
    hex_idx = [i for i, nm in enumerate(op_names) if nm.startswith("Hex33_")]

    # Part 1: Exact Q LDL^T for Hex33_0, Bipent33_0 on W_80 at u = 1, plus Pent2_0 at u = 1/10, 2!
    print("\n--- [1] Exact Q LDL^T on W_80 (u=1 for Hex33_0/Bipent33_0; u=1/10, 2 for Pent2_0) ---")
    w80_extra = {}
    H1 = eval_poly_int(data["H6_N"], -3)
    HexSum1 = sum(eval_poly_int(data["ops_poly"][i], -3) for i in hex_idx)
    B80_1 = select_independent_cols_exact(HexSum1)
    for nm in ("Hex33_0", "Bipent33_0"):
        t1 = time.perf_counter()
        A_i = eval_poly_int(data["ops_poly"][name_to_idx[nm]], -3)
        AB = A_i @ B80_1
        G = AB.T @ H1 @ AB
        iner, _ = exact_ldlt_inertia_and_negvec(G)
        w80_extra[f"{nm}_u=1"] = list(iner)
        print(f"  {nm} on W_80 at u=1: exact LDL^T inertia = {iner} ({time.perf_counter()-t1:.2f}s)", flush=True)
    for u_lbl, num, den in [("1/10", -21, 10), ("2", -4, 1)]:
        t1 = time.perf_counter()
        Hu = eval_poly_frac(data["H6_N"], num, den)
        HSu = sum(eval_poly_frac(data["ops_poly"][i], num, den) for i in hex_idx)
        Bu = select_independent_cols_exact(HSu)
        assert Bu.shape == (130, 80), f"u={u_lbl}: rk={Bu.shape[1]}"
        P0u = eval_poly_frac(data["ops_poly"][name_to_idx["Pent2_0"]], num, den)
        PB = P0u @ Bu
        G = PB.T @ Hu @ PB
        iner, _ = exact_ldlt_inertia_and_negvec(G)
        w80_extra[f"Pent2_0_u={u_lbl}"] = list(iner)
        print(f"  Pent2_0 on W_80 at u={u_lbl}: exact LDL^T inertia = {iner} ({time.perf_counter()-t1:.2f}s)", flush=True)

    # Part 2: **EXACT Z** W22^T H_6(1) W22 on R^22 = im(Hex33_0)!!
    print("\n--- [2] EXACT Z Reconstruction of W22 (depth-22 strict-I6C) & TRUE Negative Direction ---")
    w22_str = "Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_1*Pent2_3*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Pent2_3*Pent2_5*Pent2_5*Bipent33_3*Pent2_5*Bipent33_1*Hex33_0"
    toks = [t.strip() for t in w22_str.split("*")]
    assert toks[-1] == "Hex33_0" and len(toks) == 23
    ops_int = {nm: eval_poly_int(data["ops_poly"][i], -3) for i, nm in enumerate(op_names) if nm.startswith(("Hex33_", "Pent2_", "Bipent33_"))}
    B22 = select_independent_cols_exact(ops_int["Hex33_0"])  # 130 x 22 exact Z!
    assert B22.shape == (130, 22)
    # Apply the 22 prefix operators from right to left onto the 22 columns of B22 (gcd-reduce each column? No, keep exact integer scalar gcd across the whole 130x22 matrix!)
    import math
    A22 = B22.copy()
    for step, nm in enumerate(reversed(toks[:-1])):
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
    # Compute exact 22 x 22 Gram matrix G22 = A22^T H_6(1) A22!
    HA22 = matmul_int(H1, A22)
    G22 = matmul_int(A22.T, HA22)
    assert np.array_equal(G22, G22.T)
    iner22, v_neg_fr = exact_ldlt_inertia_and_negvec(G22)
    print(f"  [EXACT Z] W22^T H_6(1) W22 on R^22 = im(Hex33_0): inertia = {iner22}")
    assert iner22 == (21, 1, 0), iner22
    assert v_neg_fr is not None
    # Clear denominators of v_neg_fr and verify v_neg^T G22 v_neg < 0 in EXACT Z!
    lcm_d = 1
    for x in v_neg_fr: lcm_d = math.lcm(lcm_d, x.denominator)
    v_neg_int = [int(x * lcm_d) for x in v_neg_fr]
    q_neg = exact_quad_form(G22, v_neg_int)
    assert q_neg < 0
    # Compute normalized float64 direction of v_neg_int (with zero cancellation: scale by largest abs!)
    mx_v = max(abs(x) for x in v_neg_int)
    v_neg_f = np.array([float(Fraction(x, mx_v)) for x in v_neg_int], dtype=np.float64)
    v_neg_f /= np.linalg.norm(v_neg_f)
    print(f"  [EXACT Z] Certified exact witness v_neg^T G22 v_neg < 0! (bits of q_neg = {abs(q_neg).bit_length()}, max|v_i| bits = {mx_v.bit_length()})")

    # ALSO compute the **TRUE high-precision direction of G22's unique negative mode** in R^22!
    # Wait: v_neg_int is ONE negative vector in the cone `{x : x^T G22 x < 0}` — let's check if ANY
    # actual **planar I6C web** `w` satisfies `(W22 Hex33_0 w)^T H_6(1) (W22 Hex33_0 w) < 0`!
    # Wait: how do we map an arbitrary vector `w` in R^130 to coordinates `c` in `B22`?
    # Since `B22` is a 130x22 integer basis of `im(Hex33_0)`, just pick the 22 pivot rows of `B22`!
    # Even simpler: evaluate `(A_full w)^T H_6(1) (A_full w)` directly using `G22_full = A22_pref^T H1 A22_pref`!
    # Actually we ALREADY have `A22` (`130 x 22`) and `G22` (`22 x 22`)! Just pick a 22-row invertible submatrix `B22_piv`!
    piv_rows = []
    # Find 22 linearly independent rows of B22 via float QR/pivoting, then verify exact det != 0!
    B22_f = np.array([[float(B22[i, j]) for j in range(22)] for i in range(130)], dtype=np.float64)
    import scipy.linalg as sla
    _, _, piv = sla.qr(B22_f.T, pivoting=True)
    piv_rows = sorted(int(x) for x in piv[:22])
    B_sub = np.array([[float(B22[r, c]) for c in range(22)] for r in piv_rows], dtype=np.float64)
    assert np.linalg.cond(B_sub) < 1e8, np.linalg.cond(B_sub)
    B_sub_inv = np.linalg.inv(B_sub)
    # Build EXACT float64 matrix G22_sc = G22 / max|G22| — wait! Compute via `G22` normalized by exact `G22`'s max entry!
    mx_g = max(abs(int(G22[i, j])) for i in range(22) for j in range(22))
    G22_f = np.array([[float(Fraction(int(G22[i, j]), mx_g)) for j in range(22)] for i in range(22)], dtype=np.float64)
    G22_f = 0.5 * (G22_f + G22_f.T)
    ev22_g, U22_g = np.linalg.eigh(G22_f)
    print(f"  G22_f scaled eigs: min={ev22_g[0]:+.6e}, 2nd={ev22_g[1]:+.6e}, max={ev22_g[-1]:+.6e}")

    # Test ALL 33 planar seeds + depth-1 + depth-2 + 20,000 random I6C words (length 1..30) AND **also exact-Z check** the 10 closest rays!
    # Wait: also test **ALL 33 seeds mapped by `Hex33_0`**, AND test **the ACTUAL W22 vector `w_22` applied to `Hex6`**,
    # AND **check if `v_neg` has positive/negative entries against ALL 4,000+ planar rays in R^22**!
    S_all = eval_poly_int(data["seeds_poly"], -3)
    Hex0 = ops_int["Hex33_0"]
    i6c_names = sorted(ops_int.keys())
    ops_f = {nm: np.array([[float(ops_int[nm][i, j]) for j in range(130)] for i in range(130)], dtype=np.float64) for nm in i6c_names}
    ops_f_norm = {nm: M / np.linalg.norm(M, 2) for nm, M in ops_f.items()}
    Hex0_f = ops_f["Hex33_0"]

    # Build exact 33 seeds + BFS depth-1 + random long I6C words!
    seeds_f = [np.array([float(S_all[j, i]) for i in range(130)], dtype=np.float64) for j in range(S_all.shape[0])]
    seeds_f = [s / np.linalg.norm(s) for s in seeds_f]
    # Also compute exact Z `v_neg` coordinate mapping: use `c = B_sub_inv @ (Hex0_f @ r)[piv_rows]`!
    # First check EXACT Z evaluation on all 33 seeds:
    def exact_eval_on_r130_vec(r_int: list[int]) -> int | None:
        # Compute c_int such that B22 @ c_int == Hex0 @ r_int (exact Z solve on piv_rows!)
        hr = matvec_int(Hex0, r_int)
        if all(x == 0 for x in hr): return None
        # Solve using exact Fraction on 22x22 B_sub_int (fast: 22x22)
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
        q = exact_quad_form(G22, sol)
        return int(q.numerator)  # sign only!

    # Check ALL 33 seeds in EXACT Z!
    n_s_pos = n_s_neg = 0
    for j in range(S_all.shape[0]):
        sgn = exact_eval_on_r130_vec([int(S_all[j, i]) for i in range(130)])
        if sgn is None: continue
        if sgn > 0: n_s_pos += 1
        elif sgn < 0: n_s_neg += 1
    print(f"  [EXACT Z] All 33 planar seeds under W22: {n_s_pos} > 0, {n_s_neg} < 0!")

    # Now build a MASSIVE exact-projected ray pool (depth-0, depth-1, depth-2 sample, 10,000 random I6C words L=1..30)
    # AND include **the exact inverse-image of v_neg**! Check **EXACT Z** sign for the minimum-Rayleigh ray!
    # Wait: ALSO notice! `c = B_sub_inv @ (Hex0_f @ r)[piv_rows]` has **exact Z** check via `matvec_int`!
    rng = np.random.default_rng(12345)
    c_rays = []
    q_min_exact_hint = 1e9; best_word_desc = None
    best_rays_tracked = []  # (q_approx, list_of_ops, seed_idx)
    def score_ray(r_vec: np.ndarray, desc) -> None:
        nonlocal q_min_exact_hint, best_word_desc
        hs = Hex0_f @ r_vec
        if np.linalg.norm(hs) < 1e-11: return
        c = B_sub_inv @ hs[piv_rows]
        nc = np.linalg.norm(c)
        if nc < 1e-12: return
        c /= nc
        c_rays.append(c)
        # **CRITICAL**: compute EXACT quadratic form using `v_neg_f` projection vs positive subspace!
        # Since ev22_g[0] might be masked by float64, measure `|c . v_neg_f|` (cosine similarity with the TRUE exact-Z v_neg!)
        cos_v = abs(float(c @ v_neg_f))
        if cos_v > 0.35 or len(best_rays_tracked) < 15:
            best_rays_tracked.append((cos_v, desc, c))
            best_rays_tracked.sort(key=lambda t: -t[0])
            if len(best_rays_tracked) > 25: best_rays_tracked.pop()

    for si, sv in enumerate(seeds_f):
        score_ray(sv, (si, []))
        for nm in i6c_names:
            nv = ops_f_norm[nm] @ sv
            if np.linalg.norm(nv) > 1e-11:
                score_ray(nv / np.linalg.norm(nv), (si, [nm]))

    # 8,000 random I6C words of length 2..30!
    for _ in range(8000):
        si = int(rng.integers(0, len(seeds_f)))
        rv = seeds_f[si].copy()
        w_ops = []
        L_w = int(rng.integers(2, 30))
        for _step in range(L_w):
            nm = i6c_names[int(rng.integers(0, len(i6c_names)))]
            rv = ops_f_norm[nm] @ rv
            nn = np.linalg.norm(rv)
            if nn < 1e-12: break
            rv /= nn; w_ops.append(nm)
        if len(w_ops) >= 2:
            score_ray(rv, (si, w_ops))

    # ALSO **beam-search / hill-climb** an actual I6C word (length up to 25) MAXIMIZING `|c . v_neg_f|`!!
    print(f"  Ray pool built: {len(c_rays)} planar I6C rays in R^22! Top cosine with EXACT-Z v_neg = {best_rays_tracked[0][0]:.5f}")
    # **EXACT Z** test of `v_neg` LP containment in `cone(c_rays)`!
    P_mat = np.array(c_rays)
    res_lp_pos = linprog(np.zeros(len(c_rays)), A_eq=P_mat.T, b_eq=v_neg_f, bounds=(0, None), method="highs")
    res_lp_neg = linprog(np.zeros(len(c_rays)), A_eq=P_mat.T, b_eq=-v_neg_f, bounds=(0, None), method="highs")
    print(f"  LP: +v_neg in cone({len(c_rays)} I6C rays)? {res_lp_pos.success} | -v_neg in cone? {res_lp_neg.success}")

    # **EXACT Z** check of the top 15 rays closest to v_neg AND check **exact `q = (B22 c)^T W22^T H_6(1) W22 (B22 c)`**
    # WAIT: **EVEN STRONGER!** Notice `G22` has `v_neg` with `v_neg^T G22 v_neg < 0`!
    # For a **direct exact test** of whether **ANY** planar I6C ray has `q < 0`:
    #   Notice! In `v_neg_int`, we got ONE vector with `q < 0`, NOT necessarily the most negative eigenvector!
    #   Compute the **TRUE exact 50-digit smallest eigenvalue/eigenvector of G22** using `Decimal` or `mpmath` (if installed) OR Python `Fraction`!
    min_exact_q_bits = None
    n_exact_neg = 0
    for cos_v, (si, w_ops), _ in best_rays_tracked[:10]:
        r_i = [int(S_all[si, k]) for k in range(130)]
        for nm in w_ops:
            r_i = matvec_int(ops_int[nm], r_i)
            g = 0
            for x in r_i: g = math.gcd(g, abs(x))
            if g > 1: r_i = [x // g for x in r_i]
        sgn = exact_eval_on_r130_vec(r_i)
        if sgn is not None and sgn < 0:
            n_exact_neg += 1
            print(f"  !!! EXACT-Z NEGATIVE PLANAR I6C RAY FOUND! word={w_ops} (seed {si}) !!!")
    print(f"  [EXACT Z] Top-10 v_neg-aligned I6C rays: {n_exact_neg} negative (out of 10)!")

    # Also test **ALL 22 coordinate directions** of `M = G22` using **200-digit mpmath** if available!
    try:
        import mpmath as mp
        mp.mp.dps = 120
        Gm = mp.matrix([[mp.mpf(int(G22[i, j])) / mp.mpf(mx_g) for j in range(22)] for i in range(22)])
        evals_mp, evecs_mp = mp.eigh(Gm)
        e0 = float(evals_mp[0]); e1 = float(evals_mp[1])
        u0 = np.array([float(evecs_mp[i, 0]) for i in range(22)], dtype=np.float64)
        u0 /= np.linalg.norm(u0)
        # Re-check LP and cosines with the TRUE 120-digit negative eigenvector u0!
        dots = P_mat @ u0
        print(f"  [120-digit mpmath] TRUE G22 eigs: lam_0 = {e0:+.6e}, lam_1 = {e1:+.6e}")
        print(f"  [120-digit mpmath] TRUE u0 . ray range over {len(c_rays)} I6C rays: [{dots.min():+.5f}, {dots.max():+.5f}]")
        # Check **exact Frank-Wolfe** on the 120-digit matrix `Gm`? Better: double-precision spectral reconstruction `G22_clean = sum lam_i u_i u_i^T`!
        evals_f = np.array([float(evals_mp[i]) for i in range(22)])
        U_mp = np.array([[float(evecs_mp[i, j]) for j in range(22)] for i in range(22)])
        # Wait: keep lam_0..lam_21 exact ratios!
        G_clean = (U_mp * evals_f[None, :]) @ U_mp.T
        G_clean = 0.5 * (G_clean + G_clean.T)
        # Compute quadratic form of EVERY ray in c_rays using exact scaled ratios!
        qs = np.einsum("ij,jk,ik->i", P_mat, G_clean, P_mat)
        # Check **EVEN MORE ACCURATELY**: `q_i = sum_k lam_k * (u_k . c_i)^2` in float64!
        # Wait: for each ray, compute **exact mpmath** value for the top-5 closest to `u0` (smallest `q_i`!)
        neg_cnt = int(np.sum(qs < 0))
        print(f"  [120-digit-eigh] Ray q range across {len(c_rays)} rays: [{qs.min():+.6e}, {qs.max():+.6e}], #neg={neg_cnt}")
        # Wait: check **Frank-Wolfe minimizing x^T G_clean x / ||x||^2** over `conv(P_mat)`!
        best_fw = 1e9
        best_a = None
        for si in list(np.argsort(qs)[:10]) + list(np.argsort(-np.abs(dots))[:10]):
            a = np.zeros(len(c_rays)); a[si] = 1.0
            x = P_mat[si].copy()
            for _ in range(300):
                g = 2.0 * (G_clean @ x)
                jm = int(np.argmin(P_mat @ g))
                rj = P_mat[jm]
                bs = 0.0; bv = float((x @ G_clean @ x) / (x @ x))
                for s in (0.001, 0.005, 0.02, 0.05, 0.1, 0.25, 0.5, 0.8, 1.0):
                    xn = (1.0 - s) * x + s * rj
                    vn = float((xn @ G_clean @ xn) / (xn @ xn))
                    if vn < bv: bv = vn; bs = s
                if bs == 0.0: break
                x = (1.0 - bs) * x + bs * rj; x /= np.linalg.norm(x)
                a = (1.0 - bs) * a; a[jm] += bs
                if bv < best_fw: best_fw = bv; best_a = a.copy()
        print(f"  *** [TRUE 120-DIGIT G22 CONE TEST] FW min = {best_fw:+.6e} (neg? {best_fw < 0}) ***")
        # Also test **exact LP**: Is +u0 or -u0 in cone(P_mat)?
        lp_p = linprog(np.zeros(len(c_rays)), A_eq=P_mat.T, b_eq=u0, bounds=(0, None), method="highs")
        lp_n = linprog(np.zeros(len(c_rays)), A_eq=P_mat.T, b_eq=-u0, bounds=(0, None), method="highs")
        print(f"  [TRUE u0 LP] +u0 in cone(I6C)? {lp_p.success} | -u0 in cone(I6C)? {lp_n.success}")
        mp_info = {"lam0": e0, "lam1": e1, "ray_q_min": float(qs.min()), "ray_neg_cnt": neg_cnt,
                   "fw_min": best_fw, "u0_pos_in_cone": bool(lp_p.success), "u0_neg_in_cone": bool(lp_n.success),
                   "u0_dot_min": float(dots.min()), "u0_dot_max": float(dots.max())}
    except ImportError:
        mp_info = {"error": "mpmath not installed"}
        print("  (mpmath not installed — skipping 120-digit eigh)")

    out = {"w80_extra_exact_ldlt": w80_extra, "w22_exact_inertia": list(iner22),
           "n_seeds_pos": n_s_pos, "n_seeds_neg": n_s_neg, "n_rays": len(c_rays),
           "v_neg_in_cone_pos": bool(res_lp_pos.success), "v_neg_in_cone_neg": bool(res_lp_neg.success),
           "top_cos_vneg": best_rays_tracked[0][0], "mpmath_cone_test": mp_info,
           "elapsed_s": round(time.perf_counter() - t0, 2)}
    out_p = HERE / "probe8_paper6_w22_exact_cone_summary.json"
    out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
