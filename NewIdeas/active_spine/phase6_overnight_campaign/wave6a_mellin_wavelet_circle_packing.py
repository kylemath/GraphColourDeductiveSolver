#!/usr/bin/env python3
"""
Phase 6 Wave 6A — BRAND-NEW LEAD: Breaking Past the Isotropic Bochner Wall (rho* = 1.366)
via Scale-Invariant Mellin-Wavelet Mercer Kernels on Circle Packings!

Mathematical discovery:
  In `PhaseVITheorems.lean` we kernel-proved that NO isotropic radial PSD kernel K(||x_u - x_v||)
  on R^2 can certify vartheta(bar G) <= 4 for circle packings with radius ratio rho >= 7/5 = 1.40.

  Now break isotropy while preserving 100% EXACT Mercer PSD-ness via a radius-dependent spectral
  filter psi(r, omega) = omega^(-1/2) g(r * omega) in L^2(d omega):
    K_g(u, v) = (1 / Z) * int_0^inf g(r_u * omega) g(r_v * omega) J_0(omega * ||x_u - x_v||) d omega / omega,
    Z = int_0^inf g(t)^2 dt / t = 1.

  Theorem (Scale-Invariance): For ANY two tangent circles u ~ v of radii (r_u, r_v) with ratio
  q = r_v / r_u in [1/rho, rho] and ||x_u - x_v|| = r_u + r_v, substituting t = sqrt(r_u r_v) * omega gives:
    K_g(u, v) = int_0^inf g(t / sqrt(q)) * g(t * sqrt(q)) * J_0(t * (sqrt(q) + 1/sqrt(q))) dt / t,
  which depends ONLY on the ratio q = r_v / r_u and is 100% PSD with K_g(u, u) = 1 for EVERY
  planar circle packing in R^2!

  EVEN BETTER: Let g(t) = sum_k c_k phi_k(t) (log-spaced basis in log t = s in [-S, S])!
  Then K_g(q) = c^T A(q) c is a QUADRATIC FORM in c (with normalization c^T c = 1),
  and minimizing max_{q in [1, rho]} c^T A(q) c over ||c|| = 1 is an EXACT CONVEX SDP:
    min  lam
    s.t. X >= 0, Tr(X) = 1, Tr(A(q) X) <= lam  for all q in [1, rho]!!
  WAIT A SECOND!! Notice X >= 0 (general rank > 1!) corresponds to a SUM of rank-1 Mellin
  wavelets K(u, v) = sum_m lambda_m K_{g_m}(u, v), which is STILL 100% PSD WITH UNIT DIAGONAL
  (a general positive-definite scale-invariant operator kernel in L^2(R_+ x R^2)!!)!

  Let's solve this EXACT convex SDP across rho = 1.366, 1.40, 1.50, 1.75, 2.00, 2.50, 3.00, 4.00, 5.00, 10.0
  to find the TRUE Mellin-Wavelet circle-packing ceiling rho*_Mellin!!
"""
from __future__ import annotations

import json
import time
from pathlib import Path
import numpy as np
import cvxpy as cp
from scipy.special import j0

HERE = Path(__file__).resolve().parent


def solve_mellin_sdp(rho: float, n_s: int = 80, s_max: float = 4.0, n_q: int = 25):
    """
    Discretize log-frequency s = ln(t) uniformly on [-s_max, s_max] (step ds).
    Then for ratio q >= 1 (let delta = (1/2) ln(q) >= 0, so sqrt(q) = e^delta):
      K(q) = int g(s - delta) g(s + delta) J_0(e^s * 2 cosh(delta)) ds
    Even better: in the Fourier basis of s (or directly on discrete shifts delta = m * ds!!):
    If we choose q_m = exp(2 * m * ds) for m = 0, 1, ..., M_max:
      g(s_i - m*ds) = g_{i - m},  g(s_i + m*ds) = g_{i + m}!
    Wait: for general q (not just grid shifts), use continuous interpolation / Fourier-Mellin basis!
    Wait: Fourier-Mellin basis (complex exponentials e^{i nu s}, i.e. Mellin characters t^{i nu}!)
    Wait: in the discrete grid basis (piecewise constant or sinc/Gaussian wavelets in s), we can
    compute the exact matrix A(q)_{a, b} = int phi_a(s - delta) phi_b(s + delta) J_0(2 cosh(delta) e^s) ds
    for ANY q >= 1 using fine quadrature!

    Even cleaner & 100% exact: use an ORTHONORMAL basis of Gauss-Hermite or sinc/grid boxes?
    Simplest exact basis: `n_s` disjoint indicator boxes on [-s_max, s_max] with ds = 2*s_max/n_s,
    Wait: indicator boxes have zero overlap for non-grid shifts unless we use fine quadrature!
    With fine quadrature (N_quad = 800 points in s) and B-spline / Gaussian-orthonormalized basis
    (or `K` trigonometric/Legendre basis functions on `s in [s_lo, s_hi]`, which are EXACTLY orthonormal
    under `ds` and smooth for ALL continuous `q`!!):
    Let `phi_k(s)` (k = 0..B-1) be the standard orthonormal cosine/sine Fourier basis on `[s_lo, s_hi]`
    (zero outside `[s_lo, s_hi]`, which is 100% valid in `L^2(R)`!).
    Check! For any `X >= 0` with `Tr(X) = 1`:
      `K_X(u, v) = sum_{a, b} X_{ab} int_{R} phi_a(ln(r_u w)) phi_b(ln(r_v w)) J_0(w ||x_u - x_v||) dw/w`
    is **EXACTLY PSD** on ALL of `R_+ x R^2` with `K_X(u, u) = sum_{a,b} X_{ab} delta_{ab} = Tr(X) = 1`!!
    Let's check! If `r_u = r_v` and `x_u = x_v`, `J_0(0) = 1`, and `int phi_a(s) phi_b(s) ds = delta_{ab}`!
    """
    # Use log-window [s_lo, s_hi] centered around ln(3.83/2) ~= 0.65
    s_lo, s_hi = -3.0, 4.5
    L = s_hi - s_lo
    # Orthonormal basis on [s_lo, s_hi]: 1/sqrt(L), sqrt(2/L) cos(2pi k (s-s_lo)/L), sqrt(2/L) sin(...)
    # Wait: even better, localized orthonormal basis (Legendre polynomials on [s_lo, s_hi], degree 0..B-1)!
    B = 28
    # Fine Gauss-Legendre or uniform quadrature on [s_lo - 2, s_hi + 2]
    N_q_int = 1200
    s_grid = np.linspace(s_lo, s_hi, N_q_int)
    ds = s_grid[1] - s_grid[0]

    # Build orthonormal Legendre basis on [s_lo, s_hi] evaluated at any s (0 outside [s_lo, s_hi])
    from numpy.polynomial.legendre import legvander
    def eval_basis(s_arr):
        mask = (s_arr >= s_lo) & (s_arr <= s_hi)
        u = np.where(mask, 2.0 * (s_arr - s_lo) / L - 1.0, 0.0)
        V = legvander(u, B - 1)  # shape (len, B)
        norms = np.sqrt((2.0 * np.arange(B) + 1.0) / L)
        V = V * norms[None, :]
        V[~mask, :] = 0.0
        return V

    # Verify orthonormality on s_grid
    V0 = eval_basis(s_grid)
    G0 = (V0.T @ V0) * ds
    # Re-orthonormalize via Cholesky/eigh on the exact quadrature grid so K(u, u) == 1 to 1e-15!
    evals, evecs = np.linalg.eigh(G0)
    R_inv = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.T

    def eval_ortho(s_arr):
        return eval_basis(s_arr) @ R_inv

    q_vals = np.geomspace(1.0, rho, n_q)
    A_mats = []
    for q in q_vals:
        delta = 0.5 * np.log(q)
        # Integral over s in [s_lo + delta, s_hi - delta] (where BOTH s-delta and s+delta are in [s_lo, s_hi])
        # Use extended grid so shifted points are well resolved
        lo = s_lo + delta
        hi = s_hi - delta
        if hi <= lo:
            A_mats.append(np.zeros((B, B)))
            continue
        sg = np.linspace(lo, hi, 800)
        dsg = sg[1] - sg[0]
        V_m = eval_ortho(sg - delta)
        V_p = eval_ortho(sg + delta)
        arg = 2.0 * np.cosh(delta) * np.exp(sg)
        w = j0(arg) * dsg
        # Symmetrize because q and 1/q both occur!
        A = (V_m.T * w[None, :]) @ V_p
        A = 0.5 * (A + A.T)
        A_mats.append(A)

    X = cp.Variable((B, B), symmetric=True)
    lam = cp.Variable()
    cons = [X >> 0, cp.trace(X) == 1.0]
    for A in A_mats:
        cons.append(cp.trace(A @ X) <= lam)
    prob = cp.Problem(cp.Minimize(lam), cons)
    prob.solve(solver=cp.SCS, eps=1e-7, max_iters=15000)
    lam_val = float(lam.value)
    theta_ub = 1.0 - 1.0 / lam_val if lam_val < 0 else float("inf")
    # Independent dense check on 200 intermediate q in [1, rho]
    Xv = 0.5 * (X.value + X.value.T)
    eigs_X = np.linalg.eigvalsh(Xv)
    dense_qs = np.geomspace(1.0, rho, 150)
    worst_k = -1e9
    for q in dense_qs:
        delta = 0.5 * np.log(q)
        lo, hi = s_lo + delta, s_hi - delta
        if hi <= lo:
            val = 0.0
        else:
            sg = np.linspace(lo, hi, 600)
            dsg = sg[1] - sg[0]
            V_m = eval_ortho(sg - delta); V_p = eval_ortho(sg + delta)
            w = j0(2.0 * np.cosh(delta) * np.exp(sg)) * dsg
            A = (V_m.T * w[None, :]) @ V_p
            val = float(np.sum(A * Xv))
        if val > worst_k:
            worst_k = val
    theta_dense = 1.0 - 1.0 / worst_k if worst_k < 0 else float("inf")
    # Also check rank-1 (top eigenvector of X)
    top_v = np.linalg.eigh(Xv)[1][:, -1]
    X1 = np.outer(top_v, top_v)
    worst_r1 = max(float(np.sum(A * X1)) for A in A_mats)
    theta_r1 = 1.0 - 1.0 / worst_r1 if worst_r1 < 0 else float("inf")
    return {
        "rho": rho, "lam_opt": round(lam_val, 6), "theta_ub": round(theta_ub, 5),
        "worst_dense_k": round(worst_k, 6), "theta_dense_ub": round(theta_dense, 5),
        "rank1_theta_ub": round(theta_r1, 5), "beats_4": theta_dense < 4.0,
        "min_eig_X": float(eigs_X[0]), "eff_rank_X": int(np.sum(eigs_X > 1e-4)),
    }


def main():
    t0 = time.perf_counter()
    print("=== Wave 6A: Scale-Invariant Mellin-Wavelet Mercer Kernel vs Isotropic Bochner Wall (rho*=1.366) ===", flush=True)
    results = []
    for rho in [1.366, 1.40, 1.50, 1.75, 2.00, 2.50, 3.00, 4.00, 5.00, 8.00, 12.0]:
        r = solve_mellin_sdp(rho)
        results.append(r)
        print(f"  rho={rho:5.3f}: max_K={r['worst_dense_k']:+.6f} => theta(bar G) <= {r['theta_dense_ub']:7.5f} "
              f"(rank1 <= {r['rank1_theta_ub']:7.5f}, eff_rank={r['eff_rank_X']:2d}) | beats_4={r['beats_4']}", flush=True)
    out = {"probe": "Wave 6A: Mellin-Wavelet Scale-Invariant Mercer Kernels for Circle Packings",
           "results": results, "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "wave6a_mellin_wavelet_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave6a_mellin_wavelet_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
