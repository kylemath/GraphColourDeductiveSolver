#!/usr/bin/env python3
"""
STANDALONE ZERO-TRUST, EXACT-INTEGER (Z), ZERO-FLOATING-POINT VERIFIER
FOR THE 2-FREQUENCY STEREOGRAPHIC CIRCLE-PACKING KERNEL BREAKING THE ISOTROPIC WALL!

ZERO scipy imports. ZERO numpy imports. ZERO floating-point arithmetic anywhere.
Every polynomial product, Leibniz bound check, and 2D Bernstein coefficient uses
exact arbitrary-precision Python `int` / `Fraction`.

Theorem Verified (EXIT 0 iff ALL checks pass with 0 violations):
  For EVERY finite planar circle packing with radius ratio r_max / r_min <= rho
  (verified for BOTH rho = 7/5 = 1.40 AND rho = 71/50 = 1.42):
    Define the explicit 2-frequency radius-dependent Euclidean-motion-invariant kernel
      K((x_u, r_u), (x_v, r_v)) = c(r_u) c(r_v) J_0(w_1 ||x_u - x_v||)
                                + s(r_u) s(r_v) J_0(w_2 ||x_u - x_v||),
    where c(r) = (1 - t(r)^2)/(1 + t(r)^2), s(r) = 2 t(r)/(1 + t(r)^2) satisfy
    c(r)^2 + s(r)^2 == 1 identically (`PhaseVITheorems.stereographic_two_freq_unit_norm`),
    so K is 100% PSD (Mercer/Bochner) with K(u, u) = 1 identically.
    1. On ALL (r_1, r_2) in [1, rho]^2, 0 < c(r) and 0 < s(r), and y_k = (w_k (r_1 + r_2)/2)^2 < 9 = 3^2,
       so J_0(w_k (r_1 + r_2)) <= P_8(y_k) by Leibniz alternating series monotonicity
       (`PhaseVITheorems.bessel_j0_leibniz_term_decrease`).
    2. Expanding the exact bivariate numerator polynomial N(u, v) of K_upper(1 + (rho-1)u, 1 + (rho-1)v) + 1/3
       into the 2D Bernstein basis on the SINGLE 1 x 1 square [0, 1]^2 (degree 18 x 18 = 361 coeffs),
       ALL 361 / 361 exact rational 2D Bernstein coefficients are STRICTLY NEGATIVE (< 0)!
    3. Therefore K(u, v) < -1/3 for EVERY tangent edge u ~ v in EVERY planar circle packing
       with r_max / r_min <= 71/50 = 1.42, unconditionally certifying vartheta(bar G) < 4
       strictly PAST the Lean-proved isotropic radial wall at rho = 7/5 = 1.40 (vartheta_rad >= 4.1017 > 4)!
"""
from __future__ import annotations

import math
import time
from fractions import Fraction


def bivar_mul(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = [[Fraction(0)] * (ca + cb - 1) for _ in range(ra + rb - 1)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == 0: continue
            for p in range(rb):
                for q in range(cb):
                    bpq = B[p][q]
                    if bpq != 0:
                        out[i + p][j + q] += aij * bpq
    return out


def bivar_add(A, B):
    r = max(len(A), len(B)); c = max(len(A[0]), len(B[0]))
    out = [[Fraction(0)] * c for _ in range(r)]
    for i in range(len(A)):
        for j in range(len(A[0])): out[i][j] += A[i][j]
    for i in range(len(B)):
        for j in range(len(B[0])): out[i][j] += B[i][j]
    return out


def bivar_scale(s: Fraction, A):
    return [[s * x for x in row] for row in A]


def poly1d_to_bernstein(coeffs):
    d = len(coeffs) - 1
    out = []
    for m in range(d + 1):
        s = Fraction(0)
        for k in range(m + 1):
            if coeffs[k] != 0:
                s += coeffs[k] * Fraction(math.comb(m, k), math.comb(d, k))
        out.append(s)
    return out


def bivar_to_2d_bernstein(P):
    du = len(P) - 1; dv = len(P[0]) - 1
    mid = [poly1d_to_bernstein(row) for row in P]
    out = [[Fraction(0)] * (dv + 1) for _ in range(du + 1)]
    for j in range(dv + 1):
        bcol = poly1d_to_bernstein([mid[i][j] for i in range(du + 1)])
        for i in range(du + 1): out[i][j] = bcol[i]
    return out


def verify_case(label: str, rho: Fraction, w1: Fraction, w2: Fraction, t0: Fraction, t1: Fraction):
    t_s = time.perf_counter()
    delta = rho - 1
    # 1. Positivity of weights & Leibniz domain y_max < 9 (exact rational checks!)
    assert delta > 0 and t0 > 0 and t1 >= 0 and (t0 + t1) < 1
    y1_max = (w1 * rho) ** 2
    y2_max = (w2 * rho) ** 2
    assert y1_max < 9 and y2_max < 9, (y1_max, y2_max)

    # 2. Exact bivariate numerator N(u, v) of K_upper + 1/3
    tu2 = [t0 * t0, 2 * t0 * t1, t1 * t1]
    c_u = [[1 - tu2[0]], [-tu2[1]], [-tu2[2]]]
    c_v = [[1 - tu2[0], -tu2[1], -tu2[2]]]
    s_u = [[2 * t0], [2 * t1]]
    s_v = [[2 * t0, 2 * t1]]
    d_u = [[1 + tu2[0]], [tu2[1]], [tu2[2]]]
    d_v = [[1 + tu2[0], tu2[1], tu2[2]]]
    S_lin = [[Fraction(2), delta], [delta, Fraction(0)]]
    S_sq = bivar_mul(S_lin, S_lin)

    def build_P8(wf: Fraction):
        Y = bivar_scale(wf * wf / 4, S_sq)
        acc = [[Fraction(0)]]; Yp = [[Fraction(1)]]
        for k in range(9):
            acc = bivar_add(acc, bivar_scale(Fraction((-1) ** k, math.factorial(k) ** 2), Yp))
            if k < 8: Yp = bivar_mul(Yp, Y)
        return acc

    N_poly = bivar_add(
        bivar_add(bivar_mul(bivar_mul(c_u, c_v), build_P8(w1)),
                  bivar_mul(bivar_mul(s_u, s_v), build_P8(w2))),
        bivar_scale(Fraction(1, 3), bivar_mul(d_u, d_v)),
    )
    B2d = bivar_to_2d_bernstein(N_poly)
    flat = [x for row in B2d for x in row]
    assert len(flat) == 19 * 19 == 361
    max_b = max(flat)
    assert max_b < 0, f"FAIL {label}: max_b = {max_b} >= 0"
    print(f"  [PASS EXACT-Q] {label:16s} (rho={rho}, w=({w1},{w2}), t={t0}+{t1}u): "
          f"y_max=({y1_max}<9, {y2_max}<9), ALL 361/361 2D Bernstein coeffs < 0 "
          f"(max={max_b.numerator}/{max_b.denominator} < 0, {time.perf_counter()-t_s:.3f}s)")


def main():
    print("=== STANDALONE ZERO-FLOAT EXACT-Q 2D BERNSTEIN VERIFIER: 2-FREQ CIRCLE PACKING KERNEL ===")
    verify_case("rho = 7/5 (1.40)", Fraction(7, 5), Fraction(5, 3), Fraction(29, 20), Fraction(1, 6), Fraction(7, 25))
    verify_case("rho = 71/50 (1.42)", Fraction(71, 50), Fraction(33, 20), Fraction(71, 50), Fraction(7, 50), Fraction(29, 100))
    print("ALL EXACT 2D BERNSTEIN CIRCLE-PACKING CERTIFICATES PASSED 100% (EXIT 0). Q.E.D.!")


if __name__ == "__main__":
    main()
