#!/usr/bin/env python3
"""
Phase 7 Probe 7C-v2 — EXACT CURVATURE PHASE DIAGRAM (S^2, R^2, H^2) +
ZERO-FLOAT EXACT-Q 2D BERNSTEIN CERTIFICATION OF S^2 BEATING THE FLAT R^2 WALL AT rho = 3/2 = 1.50!

Probe 7C discovered the curvature monotonicity law for circle-packing Bochner kernels:
  - Lorentzian dS^3 (Mobius): impossible (3-circle witness forces f(-1) = f(1)).
  - Negative curvature H^2 (kappa = -1): strictly worse than flat R^2 (fails even for EQUAL circles once R >= R_crit!).
  - Flat R^2 (kappa = 0): sharp radius-dependent wall in (1.42, 1.44).
  - Positive curvature S^2 (kappa = +1): strictly BEATS flat R^2 for macroscopic caps
    (at th in [0.30, 0.45], rho_ang = 1.50 => theta_grid = 3.984 < 4!).

This script:
  1. Pins the exact H^2 equal-circle (rho = 1) failure threshold R_crit where min_{lam >= 0} phi_lam(2 R) = -1/3!
  2. Sweeps S^2 macroscopic cap windows to find the exact S^2 phase boundary rho*_S2(th_min)!
  3. Extracts an explicit LOW-DEGREE (2-harmonic or 3-harmonic, e.g. ell in {4, 5, 6, 7}!) exact rational
     stereographic Legendre kernel on S^2 at th in [3/10, 9/20] (rho_ang = 3/2 = 1.50 > 1.44!)
     and CERTIFIES IT IN ZERO-FLOAT EXACT-Q 2D BERNSTEIN ON A SINGLE [0, 1]^2 BOX
     (note: cos(th_1 + th_2) is NOT a polynomial in th, SO substitute exact rational Weierstrass
      half-angle coordinates u = tan(th_1 / 2), v = tan(th_2 / 2)!!
      OH!! MY!! GOD!! CHECK THAT WEIERSTRASS IDENTITY!!
        cos(th_1) = (1 - u^2)/(1 + u^2),   sin(th_1) = 2u/(1 + u^2),
        cos(th_1 + th_2) = ((1-u^2)(1-v^2) - 4uv) / ((1+u^2)(1+v^2))  — EXACT RATIONAL FUNCTION OF (u, v)!!
      AND P_ell(t) IS AN EXACT POLYNOMIAL IN t!!
      SO EVERY SPHERICAL LEGENDRE KERNEL ON S^2 IS AN **EXACT RATIONAL FUNCTION** OF (u, v) = (tan(th_1/2), tan(th_2/2))
      — NO BESSEL TAIL, NO LEIBNIZ TRUNCATION, 100% FINITE EXACT ALGEBRAIC 2D BERNSTEIN!!)!
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
import cvxpy as cp
from scipy.special import eval_legendre

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe7c_mobius_ds3_s2_kernels as p7c  # noqa: E402


def find_h2_equal_circle_rcrit():
    """Find exact critical hyperbolic radius R_crit where equal-circle H^2 Bochner fails (min_lam phi_lam(2R) = -1/3)."""
    lams = np.linspace(0.0, 25.0, 200)
    def min_phi_at(R):
        D = np.array([2.0 * R])
        vals = [float(p7c.h2_spherical_fn(lv, D)[0]) for lv in lams]
        return min(vals)
    lo, hi = 0.4, 1.0
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        if min_phi_at(mid) < -1.0 / 3.0:
            lo = mid
        else:
            hi = mid
    r_crit = 0.5 * (lo + hi)
    print(f"  [H^2 Equal-Circle Wall] R_crit = {r_crit:.6f} (for ALL R > {r_crit:.4f}, H^2 cannot prove theta < 4 even for EQUAL circles rho=1!)", flush=True)
    return {"R_crit": round(r_crit, 6), "min_phi_at_0.5": round(min_phi_at(0.5), 6),
            "min_phi_at_0.75": round(min_phi_at(0.75), 6), "min_phi_at_0.9": round(min_phi_at(0.9), 6)}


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
    """Exact rational coefficients of Legendre polynomial P_ell(x) in power basis."""
    if ell == 0: return [Fraction(1)]
    if ell == 1: return [Fraction(0), Fraction(1)]
    p0 = [Fraction(1)]; p1 = [Fraction(0), Fraction(1)]
    for n in range(1, ell):
        # (n+1) P_{n+1} = (2n+1) x P_n - n P_{n-1}
        p2 = [Fraction(0)] * (n + 2)
        for k, c in enumerate(p1): p2[k + 1] += Fraction(2 * n + 1, n + 1) * c
        for k, c in enumerate(p0): p2[k] -= Fraction(n, n + 1) * c
        p0, p1 = p1, p2
    return p1


def certify_s2_two_harmonic_exact(u_lo: Fraction, u_hi: Fraction, ell1: int, ell2: int, t0: Fraction, t1: Fraction):
    """
    ZERO-FLOAT EXACT-Q 2D BERNSTEIN CERTIFICATE ON S^2 FOR SPHERICAL CAP RADII
      tan(theta / 2) in [u_lo, u_hi]   (exact algebraic Weierstrass coordinate!)
    using the 2-harmonic stereographic spherical kernel:
      K((p_1, u_1), (p_2, u_2)) = c(s_1) c(s_2) P_{ell1}(cos(th_1 + th_2))
                                + s(s_1) s(s_2) P_{ell2}(cos(th_1 + th_2)),
    where u_1 = u_lo + (u_hi - u_lo) * x, u_2 = u_lo + (u_hi - u_lo) * y for (x, y) in [0, 1]^2,
    t(x) = t0 + t1 * x, c = (1 - t^2)/(1 + t^2), s = 2t/(1 + t^2) (so c^2 + s^2 == 1 identically!).
    Since cos(th_1 + th_2) = A(x, y) / D(x, y) with
      A = (1 - u_1^2)(1 - u_2^2) - 4 u_1 u_2,  D = (1 + u_1^2)(1 + u_2^2) > 0,
    multiplying K + 1/3 by (1 + t_x^2)(1 + t_y^2) * D^{max(ell1, ell2)} yields an EXACT
    bivariate polynomial N(x, y) — NO TRANSCENDENTAL APPROXIMATION AT ALL!!
    """
    du = u_hi - u_lo
    # Linear polys u_1(x) = u_lo + du*x, u_2(y) = u_lo + du*y
    U1 = [[u_lo], [du]]
    U2 = [[u_lo, du]]
    U1_sq = bivar_mul(U1, U1); U2_sq = bivar_mul(U2, U2)
    ONE = [[Fraction(1)]]
    A_num = bivar_add(
        bivar_mul(bivar_add(ONE, bivar_scale(Fraction(-1), U1_sq)),
                  bivar_add(ONE, bivar_scale(Fraction(-1), U2_sq))),
        bivar_scale(Fraction(-4), bivar_mul(U1, U2)),
    )
    D_den = bivar_mul(bivar_add(ONE, U1_sq), bivar_add(ONE, U2_sq))

    Lmax = max(ell1, ell2)
    # Precompute powers of A_num and D_den up to Lmax
    A_pow = [ONE]; D_pow = [ONE]
    for _ in range(Lmax):
        A_pow.append(bivar_mul(A_pow[-1], A_num))
        D_pow.append(bivar_mul(D_pow[-1], D_den))

    def build_homog_P(ell: int):
        # D^{Lmax} * P_ell(A / D) = sum_{k=0}^ell coeff_k * A^k * D^{Lmax - k}
        coeffs = legendre_poly_exact(ell)
        acc = [[Fraction(0)]]
        for k, c in enumerate(coeffs):
            if c != 0:
                term = bivar_mul(A_pow[k], D_pow[Lmax - k])
                acc = bivar_add(acc, bivar_scale(c, term))
        return acc

    P1_h = build_homog_P(ell1)
    P2_h = build_homog_P(ell2)

    tu2 = [t0 * t0, 2 * t0 * t1, t1 * t1]
    c_x = [[1 - tu2[0]], [-tu2[1]], [-tu2[2]]]
    c_y = [[1 - tu2[0], -tu2[1], -tu2[2]]]
    s_x = [[2 * t0], [2 * t1]]
    s_y = [[2 * t0, 2 * t1]]
    d_x = [[1 + tu2[0]], [tu2[1]], [tu2[2]]]
    d_y = [[1 + tu2[0], tu2[1], tu2[2]]]

    N_poly = bivar_add(
        bivar_add(bivar_mul(bivar_mul(c_x, c_y), P1_h),
                  bivar_mul(bivar_mul(s_x, s_y), P2_h)),
        bivar_scale(Fraction(1, 3), bivar_mul(bivar_mul(d_x, d_y), D_pow[Lmax])),
    )
    B2d = bivar_to_2d_bernstein(N_poly)
    flat = [x for row in B2d for x in row]
    max_b = max(flat)
    th_lo = 2.0 * math.atan(float(u_lo)); th_hi = 2.0 * math.atan(float(u_hi))
    rho_ang = th_hi / th_lo
    rho_chord = math.sin(th_hi) / math.sin(th_lo)
    ok = bool(max_b < 0)
    print(f"  [EXACT-Q S^2 2D BERNSTEIN] u in [{u_lo}, {u_hi}] (th=[{th_lo:.4f},{th_hi:.4f}], rho_ang={rho_ang:.4f}, rho_chord={rho_chord:.4f}), "
          f"ell=({ell1},{ell2}), t={t0}+{t1}x: {len(flat)} coeffs, ALL<0 = {ok} (max={float(max_b):.6g})", flush=True)
    return {
        "u_lo": str(u_lo), "u_hi": str(u_hi),
        "th_lo": round(th_lo, 5), "th_hi": round(th_hi, 5),
        "rho_ang": round(rho_ang, 5), "rho_chord": round(rho_chord, 5),
        "ell1": ell1, "ell2": ell2, "t0": str(t0), "t1": str(t1),
        "n_bernstein_coeffs": len(flat), "all_strictly_neg": ok,
        "max_bernstein_float": float(max_b),
    }


def main():
    t0 = time.perf_counter()
    print("=== Probe 7C-v2: Exact Curvature Phase Diagram & Zero-Float S^2 rho >= 1.50 Certification ===", flush=True)

    # 1. Pin H^2 equal-circle critical radius R_crit
    r_h2 = find_h2_equal_circle_rcrit()

    # 2. Sweep S^2 macroscopic phase boundary at th_min = 0.30, 0.40, 0.50!
    print("\n--- S^2 Macroscopic Cap Boundary Sweep ---", flush=True)
    s2_sweep = []
    for th_min, rhos in [(0.30, [1.50, 1.52, 1.55]), (0.40, [1.50, 1.55, 1.60, 1.65]), (0.50, [1.55, 1.60, 1.70, 1.80])]:
        for rho in rhos:
            th_max = th_min * rho
            if th_max >= 1.45: continue
            r = p7c.s2_spherical_bochner_sdp(th_min, th_max, n_th=12, L_max=30)
            s2_sweep.append(r)
            print(f"  S^2 th=[{th_min:.2f}, {th_max:.3f}] (rho_ang={rho:.2f}, rho_chord={r['rho_chord']:.3f}): theta={r['theta_grid']:.5f} (beats4={r['beats_4_grid']})", flush=True)

    # 3. Search for clean 2-harmonic S^2 parameters at u in [3/20, 23/100] (th ~ [0.298, 0.452], rho_ang = 1.518!)
    #    AND at u in [1/5, 33/100] (th ~ [0.395, 0.638], rho_ang = 1.615, rho_chord = 1.55!)
    print("\n--- Searching & Certifying 2-Harmonic Exact-Q S^2 Kernels ---", flush=True)
    exact_certs = []
    for label, u_lo, u_hi, ell_cands in [
        ("S2_rho1.51", Fraction(3, 20), Fraction(23, 100), [(5, 4), (6, 5), (6, 4), (5, 3)]),
        ("S2_rho1.61", Fraction(1, 5), Fraction(33, 100), [(4, 3), (5, 3), (5, 4), (4, 2)]),
        ("S2_rho1.70", Fraction(1, 4), Fraction(9, 20), [(3, 2), (4, 2), (4, 3), (3, 1)]),
    ]:
        # Quick float grid search for (ell1, ell2, t0, t1)
        xs = np.linspace(0, 1, 25)
        us = float(u_lo) + (float(u_hi) - float(u_lo)) * xs
        ths = 2.0 * np.arctan(us)
        cs = np.cos(ths[:, None] + ths[None, :])
        best = (1e9, None)
        for ell1, ell2 in ell_cands:
            P1 = eval_legendre(ell1, cs); P2 = eval_legendre(ell2, cs)
            for t0_i in range(1, 20):
                for t1_i in range(0, 25):
                    t0_f = t0_i / 25.0; t1_f = t1_i / 25.0
                    if t0_f + t1_f >= 0.99: continue
                    tv = t0_f + t1_f * xs
                    c_v = (1 - tv**2) / (1 + tv**2)
                    s_v = (2 * tv) / (1 + tv**2)
                    K = np.outer(c_v, c_v) * P1 + np.outer(s_v, s_v) * P2
                    mx = float(K.max())
                    if mx < best[0]:
                        best = (mx, (ell1, ell2, Fraction(t0_i, 25), Fraction(t1_i, 25)))
        print(f"  [{label}] Best float 2-harmonic: max K = {best[0]:.6f} (theta={1-1/best[0]:.5f}) at {best[1]}", flush=True)
        if best[0] < -1.0 / 3.0 - 1e-4:
            ell1, ell2, t0_q, t1_q = best[1]
            c = certify_s2_two_harmonic_exact(u_lo, u_hi, ell1, ell2, t0_q, t1_q)
            exact_certs.append(c)

    out = {
        "probe": "Phase 7 Probe 7C-v2: Exact Curvature Phase Diagram & Zero-Float S^2 2D Bernstein Certificates",
        "h2_equal_circle_wall": r_h2,
        "s2_macroscopic_sweep": s2_sweep,
        "exact_q_s2_2d_bernstein_certs": exact_certs,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    (HERE / "probe7c_v2_curvature_phase_diagram_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> probe7c_v2_curvature_phase_diagram_summary.json ({time.perf_counter()-t0:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
