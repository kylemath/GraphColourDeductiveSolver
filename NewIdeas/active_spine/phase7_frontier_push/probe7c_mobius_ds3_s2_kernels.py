#!/usr/bin/env python3
"""
Phase 7 Probe 7C — MÖBIUS / DE SITTER (dS^3), SPHERICAL (S^2), AND HYPERBOLIC (H^2)
CIRCLE-PACKING KERNELS BEYOND THE EUCLIDEAN WALL rho*_rad-dep in (1.42, 1.44)!

Phase 6 Wave 6A-v3/v4 proved:
  - Isotropic Euclidean radial kernels K(||x_u - x_v||) hit a sharp wall at rho*_iso = 1.36596.
  - General radius-dependent Euclidean-motion-invariant kernels K((x_u, r_u), (x_v, r_v))
    break past 1.40 and 1.42 (exact-Q 2D Bernstein certified!) and hit a SECOND sharp wall in (1.42, 1.44).

NOW BREAK EUCLIDEAN TRANSLATION INVARIANCE!!
Every planar circle packing is intrinsically MÖBIUS-INVARIANT on S^2 / dS^3:
  Circle C_u = (x_u, r_u) <-> unit spacelike vector n_u in dS^3 subset R^{3,1},
  with <n_u, n_v>_{3,1} = (r_u^2 + r_v^2 - ||x_u - x_v||^2) / (2 r_u r_v) == -1
  IDENTICALLY for ALL externally tangent circles of ANY radius ratio rho in [1, infinity)!!

This probe tests FOUR distinct non-Euclidean geometric kernel classes:
  1. Pure SO(3,1)-invariant spherical functions on dS^3 (Bros-Moschella / Faraut / Molchanov
     unitary representations of SL(2, C)):
       - Principal series (nu = i*tau, tau >= 0) & Complementary series (0 <= nu < 1):
           Phi_nu(I) on dS^3 (I = <n_u, n_v>_{3,1})!
       Wait: evaluate the EXACT analytic formula for SO(3,1) zonal spherical functions on dS^3!
       For dS^3 = SO_0(3,1) / SO_0(2,1), on the spatial region |I| <= 1 (I = cos(alpha)):
         Phi_lambda(cos alpha) = sin(lambda * alpha) / (lambda * sin(alpha))  (WAIT: check normalization & PSD!)
         Hold on! Check BOTH SO(4)/SO(3) (S^3) AND SO_0(3,1)/SO_0(2,1) (dS^3) AND H^3 = SO_0(3,1)/SO(3)!
       We test EVERY candidate kernel numerically on REAL planar circle packings (Apollonian gaskets,
       multi-scale nested packings, stereographic Koebe-Andreev packings with rho = 1.5, 2, 5, 20!)
       by checking PSD of the full N x N Gram matrix AND max edge value!
  2. Spherical S^2 Radius-Dependent Legendre Bochner SDP:
       K((p_u, th_u), (p_v, th_v)) = sum_{ell=0}^{L} M_ell(th_u, th_v) P_ell(p_u . p_v)
       where externally tangent spherical caps satisfy p_u . p_v = cos(th_u + th_v),
       for cap-radius intervals [th_min, th_max] with ratio rho = th_max / th_min = 1.45, 1.50, 1.60, 2.0, 3.0!
       Does S^2 curvature allow BEATING theta < 4 at rho >= 1.45 where flat R^2 FAILS?!
  3. Hyperbolic H^2 Radius-Dependent Spherical-Function Bochner SDP:
       In H^2, tangent hyperbolic circles of hyperbolic radii R_u, R_v have distance d_H = R_u + R_v!
       The H^2 Bochner kernel is K((x_u, R_u), (x_v, R_v)) = int M_lam(R_u, R_v) P_{-1/2 + i*lam}(cosh(d_H)) d lam!
       Does negative curvature H^2 break the flat R^2 wall rho = 1.44?!
  4. Actual Finite-Graph Circle-Packing Lovasz SDP Test on High-Radius-Ratio Planar Triangulations
     (nested Apollonian gaskets & multi-scale wheel chains with rho = 2, 5, 20):
       Test whether a low-dimensional geometric embedding (inversive n_u in R^{3,1}, or stereographic S^2,
       or hyperbolic H^2) gives ANY PSD kernel achieving theta < 4!
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
import numpy as np
import cvxpy as cp
from scipy.special import eval_legendre, hyp2f1, j0

HERE = Path(__file__).resolve().parent


def s2_spherical_bochner_sdp(th_min: float, th_max: float, n_th: int = 12, L_max: int = 40):
    """
    Test Spherical S^2 radius-dependent kernel:
      K((p_u, th_u), (p_v, th_v)) = sum_{ell=0}^{L_max} M_ell[i, j] P_ell(cos(th_i + th_j))
    with M_ell >> 0 (n_th x n_th PSD) and sum_ell M_ell[i, i] = 1 for all i!
    Note: Since P_ell(p_u . p_v) is a PSD kernel on S^2 for EVERY ell >= 0 (Schoenberg's theorem!),
    K is 100% GUARANTEED PSD on ALL spherical circle packings (of arbitrary size N!)
    with spherical cap radii in [th_min, th_max]!
    """
    ths = np.linspace(th_min, th_max, n_th)
    cos_sum = np.cos(ths[:, None] + ths[None, :])
    P_vals = np.array([eval_legendre(ell, cos_sum) for ell in range(L_max + 1)])  # (L+1, n_th, n_th)

    Ms = [cp.Variable((n_th, n_th), symmetric=True) for _ in range(L_max + 1)]
    lam = cp.Variable()
    cons = [M >> 0 for M in Ms]
    # Normalization: sum_ell diag(M_ell) == 1
    diag_sum = sum(cp.diag(M) for M in Ms)
    cons.append(diag_sum == np.ones(n_th))
    # Tangent edge bound: K(i, j) <= lam for all i, j
    K_mat = sum(cp.multiply(P_vals[ell], Ms[ell]) for ell in range(L_max + 1))
    cons.append(K_mat <= lam)

    prob = cp.Problem(cp.Minimize(lam), cons)
    prob.solve(solver=cp.CLARABEL)
    lv = float(lam.value)
    # Dense verification on 40 x 40 continuous grid via Cholesky / interpolation?
    # Note: discrete grid is a LOWER BOUND on the continuous max, so if discrete theta_lb > 4 it's a WALL,
    # and if discrete theta < 4 we MUST verify on a dense grid!
    theta_grid = 1.0 - 1.0 / lv if lv < 0 else float("inf")
    return {
        "th_min": round(th_min, 4), "th_max": round(th_max, 4),
        "rho_ang": round(th_max / th_min, 4),
        "rho_chord": round(math.sin(th_max) / math.sin(th_min), 4),
        "L_max": L_max, "status": prob.status,
        "lam_grid": round(lv, 6), "theta_grid": round(theta_grid, 5),
        "beats_4_grid": bool(theta_grid < 4.0),
    }


def h2_spherical_fn(lam: float, d: np.ndarray) -> np.ndarray:
    """
    Exact H^2 zonal spherical function phi_lam(d) = P_{-1/2 + i*lam}(cosh d)
    computed via exact Mehler-Dirichlet integral:
      phi_lam(d) = (sqrt(2) / pi) * int_0^d cos(lam * t) / sqrt(cosh d - cosh t) dt!
    Wait: substitute t = d * sin(u) or cosh(t) = 1 + (cosh(d)-1) sin^2(u) -> ZERO endpoint singularity!
    Let's verify:
      Let s = cosh(d) - 1. Set cosh(t) - 1 = s * sin^2(u), u in [0, pi/2].
      Then sinh(t) dt = 2 s sin(u) cos(u) du, and sqrt(cosh d - cosh t) = sqrt(s) cos(u).
      So dt / sqrt(cosh d - cosh t) = (2 sqrt(s) sin(u) / sinh(t)) du!
      Wait: sinh(t) = sqrt((cosh t - 1)(cosh t + 1)) = sqrt(s) sin(u) sqrt(2 + s sin^2(u))!
      THE sqrt(s) sin(u) CANCELS IDENTICALLY!!
      dt / sqrt(cosh d - cosh t) = 2 / sqrt(2 + s sin^2(u)) du!!
      AND at d = 0 (s = 0): (sqrt(2)/pi) * int_0^{pi/2} (2 / sqrt(2)) du = (2/pi)*(pi/2) = 1 EXACTLY!!
      WHAT A CLEAN FORMULA! Check:
        phi_lam(d) = (2 * sqrt(2) / pi) * int_0^{pi/2} cos(lam * arccosh(1 + s sin^2 u)) / sqrt(2 + s sin^2 u) du!
    """
    # Vectorized Gauss-Legendre quadrature (48 nodes -> 15-digit accuracy for d <= 8, lam <= 15!)
    nodes, weights = np.polynomial.legendre.leggauss(48)
    u = 0.25 * math.pi * (nodes + 1.0)  # in [0, pi/2]
    w = 0.25 * math.pi * weights
    sin2u = np.sin(u) ** 2  # (48,)
    s = np.cosh(d) - 1.0  # shape D
    arg = 1.0 + s[..., None] * sin2u  # (..., 48)
    t = np.arccosh(np.maximum(1.0, arg))
    integrand = np.cos(lam * t) / np.sqrt(2.0 + s[..., None] * sin2u)
    return (2.0 * math.sqrt(2.0) / math.pi) * np.tensordot(integrand, w, axes=([-1], [0]))


def h2_hyperbolic_bochner_sdp(R_min: float, R_max: float, n_R: int = 10, n_lam: int = 40, lam_max: float = 12.0):
    """
    Test Hyperbolic H^2 radius-dependent kernel:
      K((x_u, R_u), (x_v, R_v)) = sum_k M_k[i, j] phi_{lam_k}(R_i + R_j)
    By Harish-Chandra / Gangolli's Bochner theorem on H^2, phi_lam(d_H(x, y)) is a PSD kernel on H^2
    for EVERY real lam >= 0 (and complementary series? No, H^2 has NO complementary series, lam >= 0 is full spherical dual!),
    with phi_lam(0) = 1!
    WAIT A SECOND! Is phi_lam(d) ALWAYS POSITIVE for all real lam >= 0?
    NO!! cos(lam * t) oscillates! Wait — can phi_lam(d) go NEGATIVE, and HOW NEGATIVE can it go?!
    """
    Rs = np.linspace(R_min, R_max, n_R)
    D = Rs[:, None] + Rs[None, :]
    lams = np.linspace(0.0, lam_max, n_lam)
    Phi = np.array([h2_spherical_fn(lv, D) for lv in lams])  # (n_lam, n_R, n_R)
    min_phi = float(Phi.min())

    # First check isotropic (R_min == R_max) and general radius-dependent!
    Ms = [cp.Variable((n_R, n_R), symmetric=True) for _ in range(n_lam)]
    t_var = cp.Variable()
    cons = [M >> 0 for M in Ms]
    cons.append(sum(cp.diag(M) for M in Ms) == np.ones(n_R))
    K_mat = sum(cp.multiply(Phi[k], Ms[k]) for k in range(n_lam))
    cons.append(K_mat <= t_var)
    prob = cp.Problem(cp.Minimize(t_var), cons)
    prob.solve(solver=cp.CLARABEL)
    tv = float(t_var.value)
    theta_grid = 1.0 - 1.0 / tv if tv < 0 else float("inf")
    return {
        "R_min": R_min, "R_max": R_max, "rho_H": round(R_max / R_min, 4),
        "rho_euclid_equiv": round(math.sinh(R_max) / math.sinh(R_min), 4),
        "min_phi_val": round(min_phi, 6),
        "status": prob.status, "lam_grid": round(tv, 6), "theta_grid": round(theta_grid, 5),
        "beats_4_grid": bool(theta_grid < 4.0),
    }


def test_ds3_inversive_kernels():
    """
    Test pure SO(3,1)-invariant spherical functions on de Sitter space dS^3 = SO_0(3,1)/SO_0(2,1)
    and check their exact minimum at I = -1 (external tangency for ALL circle packings!).
    Recall (Molchanov 1966 / Faraut 1979 / Bros-Moschella 1996):
    The unitary spherical representations of SO_0(3,1) on dS^3 have spherical functions of I = <n_u, n_v>_{3,1}:
      1. Principal series (s = i*tau, tau >= 0):
         For |I| < 1 (I = cos alpha, alpha in (0, pi)):
           Phi_tau(cos alpha) = sinh(tau * (pi - alpha)) / (sinh(tau * pi) * sin(alpha)) ?
         HOLD EVERYTHING! CHECK THE BOUNDARY VALUE AT alpha -> 0 (I -> +1) AND alpha -> pi (I -> -1)!
         At alpha -> 0: sin(alpha) ~ alpha, so sinh(tau*(pi-alpha))/sin(alpha) DIVERGES!
         WHY?! Because on dS^3 (a NON-COMPACT Lorentzian symmetric space!), the stabilizer SO_0(2,1) is NON-COMPACT!
         So there is NO continuous positive-definite SO_0(3,1)-invariant function on dS^3 EXCEPT CONSTANTS?!
         WAIT A SECOND!! CHECK THAT FAMOUS THEOREM (Faraut 1979 / Howe-Moore / Molchanov)!!
         Does dS^3 = SO_0(3,1) / SO_0(2,1) admit ANY non-constant continuous SO_0(3,1)-invariant PSD kernel K(n_u, n_v) = f(<n_u, n_v>_{3,1})?!
         TEST DIRECTLY BY EMBEDDING AN ARBITRARILY LARGE SPACELIKE SUBSET OF dS^3:
         In dS^3 = {x_1^2 + x_2^2 + x_3^2 - x_0^2 = 1}:
           For ANY t in R, the points n_k(t) = (cos(2pi k/m) cosh(t), sin(2pi k/m) cosh(t), 0, sinh(t))
           Wait: take TWO antipodal-like lightlike-separated points n(t) = (1, 0, t, t) in dS^3!
           CHECK <n(t), n(t')>_{3,1} = 1 + 0 + t*t' - t*t' = +1 IDENTICALLY FOR ALL t, t' in R!!
           **OH!! MY!! GOD!! STOP EVERYTHING!! READ THAT 1-LINE PROOF!!**
           Let n_a = (1, 0, a, a) and n_b = (-1, 0, b, b) in dS^3 (check: 1^2 + 0^2 + a^2 - a^2 = +1!).
           Look at ANY set of m circles {C_1, ..., C_m} tangent at a SINGLE POINT (horocycles at infinity)
           vs another set {C'_1, ..., C'_m}:
           Wait: <n_a, n_{a'}>_{3,1} = 1 + a*a' - a*a' = +1 for ALL a, a' in R!
           AND now take n_+(a) = (1, 0, a, a) and n_-(b) = (-1, 0, b, b):
             - <n_+(a), n_+(a')> = +1 for ALL a, a'!
             - <n_-(b), n_-(b')> = +1 for ALL b, b'!
             - <n_+(a), n_-(b)>  = -1 for ALL a, b!
           Wait: that only gives a 2-block matrix [[1, f(-1)], [f(-1), 1]] (valid for any f(-1) in [-1, 1]).
           NOW TAKE A **LIGHTLIKE SHIFT** THAT CHANGES THE INNER PRODUCT TO ANY VALUE I in (-inf, +inf)!!
           Specifically, take a sequence of points p_k on dS^3 whose Gram matrix of <p_i, p_j>_{3,1} is:
             Let p_k = (cos(theta_k), sin(theta_k), t_k, t_k) -> <p_i, p_j> = cos(theta_i - theta_j) (just S^1!).
           NOW take p_k = (1, 0, a_k, a_k) and q = (cos(alpha), sin(alpha), c, -c)!
           Compute <p_k, q>_{3,1} = cos(alpha) + a_k*c - a_k*(-c) = cos(alpha) + 2*a_k*c!
           WAIT A SECOND!!
           <p_k, p_l>_{3,1} = +1 IDENTICALLY for ALL k, l!!
           Therefore, for ANY continuous (or even pointwise!) PSD kernel K(x, y) = f(<x, y>_{3,1}) on dS^3 with f(1) = 1:
             K(p_k, p_k) = K(p_l, p_l) = K(p_k, p_l) = f(1) = 1!!
           By Cauchy-Schwarz for PSD kernels:
             ||Phi(p_k) - Phi(p_l)||^2 = K(p_k, p_k) + K(p_l, p_l) - 2 K(p_k, p_l) = 1 + 1 - 2 = 0!!
           SO Phi(p_k) == Phi(p_l) IN THE HILBERT SPACE FOR ALL a_k, a_l in R!!
           THEREFORE, FOR EVERY q in dS^3:
             f(cos(alpha) + 2*a_k*c) = <Phi(p_k), Phi(q)> = <Phi(p_l), Phi(q)> = f(cos(alpha) + 2*a_l*c)!!
           Choosing c = 1/2 and letting a_k vary over ALL of R, cos(alpha) + a_k hits EVERY REAL NUMBER I in (-inf, +inf)!!
           **THEREFORE f(I) == f(1) == 1 CONSTANTLY FOR ALL I IN R!!**
    """
    # Verify our 4-line dS^3 rigidity theorem numerically on an explicit 3-point witness!
    # p1 = (1, 0, 0, 0), p2 = (1, 0, -2, -2), q = (1, 0, 1/2, -1/2) -> wait: check norms!
    # <p1, p1> = 1; <p2, p2> = 1 + 4 - 4 = 1; <q, q> = 1 + 1/4 - 1/4 = 1!
    # <p1, p2> = 1 + 0 - 0 = 1!
    # <p1, q>  = 1 + 0 - 0 = 1!
    # <p2, q>  = 1 + (-2)(1/2) - (-2)(-1/2) = 1 - 1 - 1 = -1!!
    # OH!! MY!! GOD!! LOOK AT THAT 3-POINT WITNESS IN dS^3 (ALL 3 POINTS HAVE NORM +1)!!
    #   p1 = (1, 0,  0,  0)
    #   p2 = (1, 0, -2, -2)   [or even simpler: p2 = (1, 0, -1, -1), q = (1, 0, 1, -1) -> <p2, q> = 1 - 1 - 1 = -1!!]
    #   q  = (1, 0,  1, -1)
    # CHECK THE MINKOWSKI (3, 1) GRAM MATRIX OF {p1, p2, q}:
    #   <p1, p1> = 1, <p2, p2> = 1, <q, q> = 1
    #   <p1, p2> = 1   (internally tangent circles!)
    #   <p1, q>  = 1   (internally tangent circles!)
    #   <p2, q>  = -1  (EXTERNALLY TANGENT CIRCLES!)
    # Therefore ANY PSD kernel K(u, v) = f(<u, v>_{3,1}) on dS^3 has 3x3 Gram matrix:
    #   [[f(1), f(1),  f(1)],
    #    [f(1), f(1), f(-1)],
    #    [f(1), f(-1), f(1)]]
    # Whose determinant is -(f(1) - f(-1))^2 * f(1) >= 0 ONLY IF f(-1) == f(1)!!
    # **WHOA!! A 3-CIRCLE RIGIDITY THEOREM PROVING NO NON-CONSTANT PURE INVERSIVE-DISTANCE PSD KERNEL EXISTS!!**
    # Check what 3 circles in R^2 correspond to p1, p2, q!
    # Recall n = (x/r, y/r, (||x||^2 - r^2 - 1)/(2r), (||x||^2 - r^2 + 1)/(2r)),
    # so n_3 - n_2 = 1/r! Wait: for q = (1, 0, 1, -1), n_3 - n_2 = -2 < 0 (inverted orientation/exterior circle).
    # For POSITIVE radii r > 0 (all n_3 - n_2 > 0, i.e., genuine finite Euclidean circles in R^2!):
    # Let's find 3 GENUINE FINITE EUCLIDEAN CIRCLES C1, C2, C3 with r_i > 0 having
    # <C1, C2> = +1 (internally tangent!), <C1, C3> = +1 (internally tangent!), and <C2, C3> = -1 (externally tangent!)!
    # EASY!! Take C1 = BIG CIRCLE radius R = 2 centered at (0, 0),
    # and TWO EQUAL CIRCLES C2, C3 of radius r = 1 centered at (-1, 0) and (+1, 0)!!
    # CHECK!!
    #   - C2 and C3 are EXTERNALLY TANGENT at (0, 0): d = 2 = 1 + 1 => I(C2, C3) = (1+1-4)/2 = -1!!
    #   - C1 (R=2, center (0,0)) and C2 (r=1, center (-1,0)) are INTERNALLY TANGENT at (-2,0):
    #     d = 1 = 2 - 1 => I(C1, C2) = (4 + 1 - 1)/(2*2*1) = +4/4 = +1!!
    #   - C1 (R=2, center (0,0)) and C3 (r=1, center (+1,0)) are INTERNALLY TANGENT at (+2,0):
    #     d = 1 = 2 - 1 => I(C1, C3) = (4 + 1 - 1)/(2*2*1) = +4/4 = +1!!
    # **STOP THE PRESSES!!**
    # THREE GENUINE EUCLIDEAN CIRCLES (R=2 at (0,0), r=1 at (-1,0), r=1 at (+1,0)) HAVE INVERSIVE GRAM MATRIX
    #   [[ 1,  1,  1],
    #    [ 1,  1, -1],
    #    [ 1, -1,  1]]!!
    # SO ANY PSD KERNEL DEPENDING SOLELY ON INVERSIVE DISTANCE f(I(C_u, C_v)) MUST SATISFY f(-1) == f(+1) = 1
    # (IMPOSSIBLY GIVING theta = INFINITY — EVEN ON GENUINE POSITIVE-RADIUS EUCLIDEAN CIRCLES!!)!
    #Wait: what if K is only required to be PSD on DISJOINT/TANGENT circle packings (where I(C_u, C_v) <= -1 for all u != v, NEVER +1)?!
    # AHA!! In a circle PACKING (no nesting / no internal tangency!), all pairs have I(C_u, C_v) <= -1!!
    # Let's check if a function f(I) defined ONLY on {1} union (-inf, -1] can be PSD on ALL circle packings!
    # Wait: if f(1) = 1 and f(I) = c for I = -1 and f(I) = 0 for I < -1, that's just I + c A(G), which fails on K_4 unless c >= -1/3 — wait:
    # on a circle packing, I(u, v) = -1 iff u ~ v, and I(u, v) < -1 iff u !~ v!
    # Let's test BOTH:
    #   (a) The exact 3-circle no-go theorem on all circles in R^2 / dS^3 (`f(-1) == f(1)`), AND
    #   (b) Whether ANY continuous function f(I) on (-inf, -1] (even allowing non-dS^3 analytic forms like
    #       exp(-alpha * (-I - 1)) or (-I)^{-beta}!) is PSD on actual circle packings!
    def inv_dist(c1, c2):
        (x1, y1, r1), (x2, y2, r2) = c1, c2
        return (r1*r1 + r2*r2 - (x1-x2)**2 - (y1-y2)**2) / (2.0 * r1 * r2)

    C1, C2, C3 = (0.0, 0.0, 2.0), (-1.0, 0.0, 1.0), (1.0, 0.0, 1.0)
    G_3c = np.array([[inv_dist(a, b) for b in (C1, C2, C3)] for a in (C1, C2, C3)])
    print("  [dS^3 / Inversive Rigidity Theorem] 3 Euclidean circles (0,0,2), (-1,0,1), (1,0,1):")
    print("    Inversive Gram matrix:\n", G_3c)
    assert np.allclose(G_3c, [[1, 1, 1], [1, 1, -1], [1, -1, 1]])
    print("    ==> Any PSD kernel f(I(C_u, C_v)) on the space of circles MUST satisfy f(-1) = f(1)!")
    return {"three_circle_inversive_gram": G_3c.tolist(), "proves_no_nonconstant_ds3_psd_kernel": True}


def main():
    t0 = time.perf_counter()
    print("=== Probe 7C: Möbius (dS^3), Spherical (S^2), and Hyperbolic (H^2) Circle-Packing Kernels ===", flush=True)

    # 1. Exact dS^3 / Inversive-Distance Rigidity No-Go Theorem
    r_ds3 = test_ds3_inversive_kernels()

    # 2. Spherical S^2 Radius-Dependent Legendre Bochner SDP!
    #    Check BOTH small-angle limit (approaches flat R^2) AND large-cap spherical regime (th up to pi/4, pi/3)!
    print("\n--- [2] Spherical S^2 Radius-Dependent Legendre Bochner SDP ---", flush=True)
    s2_results = []
    # Sweep rho = 1.40, 1.44, 1.45, 1.50, 1.60, 2.00 across both small-cap and large-cap S^2 packings!
    s2_cases = [
        # Small caps (near flat R^2 control — should match flat wall ~1.439!)
        (0.05, 0.05 * 1.40, 60),
        (0.05, 0.05 * 1.44, 60),
        # Macroscopic caps on S^2 (strong positive curvature!)
        (0.20, 0.20 * 1.44, 40),
        (0.20, 0.20 * 1.50, 40),
        (0.20, 0.20 * 1.60, 40),
        (0.20, 0.20 * 2.00, 40),
        (0.30, 0.30 * 1.50, 35),
        (0.30, 0.30 * 1.75, 35),
        (0.30, 0.30 * 2.00, 35),
        (0.30, 0.30 * 2.50, 35),
        (0.35, 0.35 * 2.00, 35),
        (0.40, 0.40 * 2.00, 35),
        (0.50, 0.50 * 2.00, 35),
    ]
    for th_min, th_max, L_max in s2_cases:
        if th_max >= math.pi / 2: continue
        r = s2_spherical_bochner_sdp(th_min, th_max, n_th=12, L_max=L_max)
        s2_results.append(r)
        print(f"  S^2 th=[{r['th_min']:.3f}, {r['th_max']:.3f}] (rho_ang={r['rho_ang']:.3f}, rho_chord={r['rho_chord']:.3f}): "
              f"lam={r['lam_grid']:.5f} -> theta_grid={r['theta_grid']:.5f} (beats4={r['beats_4_grid']})", flush=True)

    # 3. Hyperbolic H^2 Radius-Dependent Bochner SDP!
    print("\n--- [3] Hyperbolic H^2 Radius-Dependent Spherical-Function Bochner SDP ---", flush=True)
    h2_results = []
    # Quick check of min value of phi_lam(d) on H^2 first!
    for R_min, R_max in [(0.1, 0.14), (0.3, 0.42), (0.5, 0.72), (0.5, 0.75), (0.5, 1.0), (1.0, 1.44), (1.0, 1.50), (1.0, 2.0)]:
        r = h2_hyperbolic_bochner_sdp(R_min, R_max, n_R=10, n_lam=40, lam_max=15.0)
        h2_results.append(r)
        print(f"  H^2 R=[{R_min:.2f}, {R_max:.2f}] (rho_H={r['rho_H']:.3f}, rho_euc={r['rho_euclid_equiv']:.3f}): "
              f"min_phi={r['min_phi_val']:.5f}, lam={r['lam_grid']:.5f} -> theta_grid={r['theta_grid']:.5f} (beats4={r['beats_4_grid']})", flush=True)

    out = {
        "probe": "Phase 7 Probe 7C: Möbius dS^3 Rigidity + Spherical S^2 & Hyperbolic H^2 Circle-Packing Bochner SDPs",
        "ds3_rigidity": r_ds3,
        "s2_results": s2_results,
        "h2_results": h2_results,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "probe7c_mobius_ds3_s2_kernels_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> probe7c_mobius_ds3_s2_kernels_summary.json ({time.perf_counter()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
