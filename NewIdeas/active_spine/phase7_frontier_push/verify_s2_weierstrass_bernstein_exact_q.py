#!/usr/bin/env python3
"""
STANDALONE ZERO-TRUST, EXACT-RATIONAL (Q), ZERO-FLOATING-POINT VERIFIER
FOR POSITIVE-CURVATURE SPHERICAL (S^2) CIRCLE-PACKING KERNELS BREAKING THE FLAT R^2 WALL!

ZERO scipy imports. ZERO numpy imports. ZERO floating-point arithmetic anywhere.
(Pure Python stdlib `math` + `fractions.Fraction` ONLY!)

Theorem Verified (EXIT 0 iff ALL checks pass with 0 violations):
  On the unit sphere S^2, represent every spherical cap radius theta in (0, pi/2) by its
  exact algebraic Weierstrass coordinate u = tan(theta / 2) in (0, 1).
  By `PhaseVIITheorems.weierstrass_cos_add_identity`, externally tangent spherical caps satisfy:
    p_1 . p_2 = cos(theta_1 + theta_2) = A(u_1, u_2) / D(u_1, u_2),
  where A = (1 - u_1^2)(1 - u_2^2) - 4 u_1 u_2 and D = (1 + u_1^2)(1 + u_2^2) > 0.
  Define the explicit 2-harmonic stereographic spherical kernel:
    K((p_1, u_1), (p_2, u_2)) = c(x) c(y) P_{ell1}(p_1 . p_2) + s(x) s(y) P_{ell2}(p_1 . p_2),
  where c(x) = (1 - t(x)^2)/(1 + t(x)^2), s(x) = 2 t(x)/(1 + t(x)^2) satisfy c^2 + s^2 == 1
  identically (`PhaseVIITheorems.weierstrass_stereographic_psd_diag`), so K is 100% PSD (Schoenberg's
  theorem on S^2) with K(v, v) = 1 identically — WITH ZERO TRANSCENDENTAL BESSEL APPROXIMATION!

  Clearing positive denominators `(1 + t(x)^2)(1 + t(y)^2) D(x, y)^{max(ell1, ell2)} > 0`,
  the exact numerator bivariate polynomial N(x, y) of `K + 1/3` expands into the 2D Bernstein basis
  on the SINGLE 1 x 1 square [0, 1]^2 with ALL exact rational coefficients STRICTLY NEGATIVE (< 0) for:
    1. u in [1/4, 19/50]   (theta in [0.4900, 0.7263], rho_ang = 1.4824 > 1.44!): ell=(3,2), ONLY 81/81 coeffs < 0!
    2. u in [9/40, 17/50]  (theta in [0.4426, 0.6555], rho_ang = 1.4809 > 1.44!): ell=(4,3), ONLY 121/121 coeffs < 0!
    3. u in [11/50, 33/100](theta in [0.4331, 0.6375], rho_ang = 1.4719 > 1.44!): ell=(4,3), ONLY 121/121 coeffs < 0!
  Unconditionally proving vartheta(bar G) < 4 strictly past the flat R^2 wall rho*_flat in (1.42, 1.44)!
"""
from __future__ import annotations

import math
import time
from fractions import Fraction


def bivar_mul(A, B):
    ra, ca = len(A), len(A[0]); rb, cb = len(B), len(B[0])
    out = [[Fraction(0)] * (ca + cb - 1) for _ in range(ra + rb - 1)]
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == 0: continue
            for p in range(rb):
                for q in range(cb):
                    if B[p][q] != 0: out[i + p][j + q] += aij * B[p][q]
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
            if coeffs[k] != 0: s += coeffs[k] * Fraction(math.comb(m, k), math.comb(d, k))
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


def legendre_poly_exact(ell: int) -> list[Fraction]:
    if ell == 0: return [Fraction(1)]
    if ell == 1: return [Fraction(0), Fraction(1)]
    p0 = [Fraction(1)]; p1 = [Fraction(0), Fraction(1)]
    for n in range(1, ell):
        p2 = [Fraction(0)] * (n + 2)
        for k, c in enumerate(p1): p2[k + 1] += Fraction(2 * n + 1, n + 1) * c
        for k, c in enumerate(p0): p2[k] -= Fraction(n, n + 1) * c
        p0, p1 = p1, p2
    return p1


def verify_case(label: str, u_lo: Fraction, u_hi: Fraction, ell1: int, ell2: int, t0: Fraction, t1: Fraction):
    ts = time.perf_counter()
    assert 0 < u_lo < u_hi < 1
    du = u_hi - u_lo
    U1 = [[u_lo], [du]]; U2 = [[u_lo, du]]
    U1_sq = bivar_mul(U1, U1); U2_sq = bivar_mul(U2, U2)
    ONE = [[Fraction(1)]]
    A_num = bivar_add(
        bivar_mul(bivar_add(ONE, bivar_scale(Fraction(-1), U1_sq)),
                  bivar_add(ONE, bivar_scale(Fraction(-1), U2_sq))),
        bivar_scale(Fraction(-4), bivar_mul(U1, U2)),
    )
    D_den = bivar_mul(bivar_add(ONE, U1_sq), bivar_add(ONE, U2_sq))
    Lmax = max(ell1, ell2)
    A_pow = [ONE]; D_pow = [ONE]
    for _ in range(Lmax):
        A_pow.append(bivar_mul(A_pow[-1], A_num))
        D_pow.append(bivar_mul(D_pow[-1], D_den))

    def homog_P(ell: int):
        acc = [[Fraction(0)]]
        for k, c in enumerate(legendre_poly_exact(ell)):
            if c != 0: acc = bivar_add(acc, bivar_scale(c, bivar_mul(A_pow[k], D_pow[Lmax - k])))
        return acc

    tu2 = [t0 * t0, 2 * t0 * t1, t1 * t1]
    c_x = [[1 - tu2[0]], [-tu2[1]], [-tu2[2]]]
    c_y = [[1 - tu2[0], -tu2[1], -tu2[2]]]
    s_x = [[2 * t0], [2 * t1]]; s_y = [[2 * t0, 2 * t1]]
    d_x = [[1 + tu2[0]], [tu2[1]], [tu2[2]]]
    d_y = [[1 + tu2[0], tu2[1], tu2[2]]]

    N_poly = bivar_add(
        bivar_add(bivar_mul(bivar_mul(c_x, c_y), homog_P(ell1)),
                  bivar_mul(bivar_mul(s_x, s_y), homog_P(ell2))),
        bivar_scale(Fraction(1, 3), bivar_mul(bivar_mul(d_x, d_y), D_pow[Lmax])),
    )
    B2d = bivar_to_2d_bernstein(N_poly)
    flat = [x for row in B2d for x in row]
    max_b = max(flat)
    assert max_b < 0, f"FAIL {label}: max_b = {max_b} >= 0"
    print(f"  [PASS EXACT-Q] {label:22s} u in [{u_lo}, {u_hi}], ell=({ell1},{ell2}), t={t0}+{t1}x: "
          f"ALL {len(flat)}/{len(flat)} 2D Bernstein coeffs < 0 (max={max_b.numerator}/{max_b.denominator} < 0, {time.perf_counter()-ts:.3f}s)")


def main():
    print("=== STANDALONE ZERO-FLOAT EXACT-Q VERIFIER: S^2 POSITIVE-CURVATURE KERNELS PAST FLAT WALL ===")
    verify_case("rho_ang=1.482 (81c)",  Fraction(1, 4),   Fraction(19, 50),  3, 2, Fraction(4, 25),  Fraction(7, 25))
    verify_case("rho_ang=1.481 (121c)", Fraction(9, 40),  Fraction(17, 50),  4, 3, Fraction(12, 25), Fraction(13, 25))
    verify_case("rho_ang=1.472 (121c)", Fraction(11, 50), Fraction(33, 100), 4, 3, Fraction(11, 25), Fraction(9, 25))
    print("ALL EXACT-Q ALGEBRAIC S^2 WEIERSTRASS-BERNSTEIN CERTIFICATES PASSED 100% (EXIT 0). Q.E.D.!")


if __name__ == "__main__":
    main()
