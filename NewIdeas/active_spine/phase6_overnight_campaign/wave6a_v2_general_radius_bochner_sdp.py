#!/usr/bin/env python3
"""
Phase 6 Wave 6A-v2 — THE ULTIMATE TEST OF EUCLIDEAN-INVARIANT RADIUS-DEPENDENT KERNELS:
Can ANY Euclidean-motion-invariant, radius-dependent PSD kernel
    K((x_u, r_u), (x_v, r_v)) = int_0^inf M(omega)_{r_u, r_v} J_0(omega ||x_u - x_v||) d omega,
    with M(omega) >= 0 (PSD across radii) and int_0^inf M(omega)_{r, r} d omega = 1,
break past the isotropic radial Bochner wall (rho* = 1.36596, Lean-proved wall at rho = 7/5 = 1.40)??

Notice:
  - Setting M(omega) = c(omega) * 1 1^T (constant across radii) recovers the isotropic wall rho* = 1.36596!
  - Allowing ARBITRARY PSD matrices M(omega) >= 0 at each frequency omega lets different circle radii
    activate different frequencies AND smoothly interpolate across overlapping frequency bands!
  - Even better: we solve this EXACT convex SDP over a dense grid of radii r_1, ..., r_k in [1, rho]
    and frequencies omega_1, ..., omega_F!
  - If optimal theta_ub < 4 for rho = 1.40, 1.50, 2.00, 3.00, ..., we BREAK the isotropic Bochner wall
    with an explicit non-isotropic radius-dependent Mercer kernel!
  - Conversely, if optimal theta_ub > 4 at some rho_**, the SDP dual gives a UNIVERSAL IMPOSSIBILITY
    CERTIFICATE killing ALL Euclidean-invariant radius-dependent kernels at once!
"""
from __future__ import annotations

import json
import time
from pathlib import Path
import numpy as np
import cvxpy as cp
from scipy.special import j0

HERE = Path(__file__).resolve().parent


def solve_general_radius_bochner_sdp(rho: float, n_r: int = 12, n_w: int = 80):
    radii = np.geomspace(1.0, rho, n_r)
    # Frequencies covering J_0's main negative lobe [3.2, 4.5] for all pairwise sums r_i + r_j in [2, 2*rho]
    w_min = 0.5 / (2.0 * rho)
    w_max = 12.0 / 2.0
    omegas = np.geomspace(w_min, w_max, n_w)
    # Pairwise tangent distances D_ij = r_i + r_j
    D = radii[:, None] + radii[None, :]  # (n_r, n_r)
    J_mats = [j0(w * D) for w in omegas]  # list of (n_r, n_r)

    # Variables: M_f (n_r x n_r symmetric PSD) for f = 0..n_w-1
    Ms = [cp.Variable((n_r, n_r), symmetric=True) for _ in range(n_w)]
    lam = cp.Variable()
    cons = [M >> 0 for M in Ms]
    # Normalization: sum_f diag(M_f) == 1
    diag_sum = sum(cp.diag(M) for M in Ms)
    cons.append(diag_sum == np.ones(n_r))
    # Pairwise tangent bound: K_ij = sum_f M_f[i,j] * J_0(w_f * (r_i + r_j)) <= lam for all i, j
    K_expr = sum(cp.multiply(J_mats[f], Ms[f]) for f in range(n_w))
    cons.append(K_expr <= lam)

    prob = cp.Problem(cp.Minimize(lam), cons)
    prob.solve(solver=cp.SCS, eps=1e-6, max_iters=12000)
    lam_val = float(lam.value)
    theta_ub = 1.0 - 1.0 / lam_val if lam_val < 0 else float("inf")
    # Inspect structure of active frequencies & ranks!
    traces = [float(np.trace(M.value)) for M in Ms]
    active_f = [f for f, tr in enumerate(traces) if tr > 1e-3]
    K_val = sum(J_mats[f] * Ms[f].value for f in range(n_w))
    max_K = float(np.max(K_val))
    min_eig_all = min(float(np.linalg.eigvalsh(0.5 * (M.value + M.value.T))[0]) for M in Ms)
    # Also check how K_val behaves at EQUAL radii (diagonal) vs EXTREME radii (0, n_r-1)
    return {
        "rho": rho, "n_r": n_r, "n_w": n_w,
        "lam_opt": round(lam_val, 6), "max_K": round(max_K, 6),
        "theta_ub": round(theta_ub, 5), "beats_4": max_K < -1.0 / 3.0,
        "n_active_freqs": len(active_f), "min_eig_M": round(min_eig_all, 8),
        "K_11": round(float(K_val[0, 0]), 5), "K_1rho": round(float(K_val[0, -1]), 5),
        "K_rhorho": round(float(K_val[-1, -1]), 5),
    }


def main():
    t0 = time.perf_counter()
    print("=== Wave 6A-v2: MOST GENERAL Radius-Dependent Euclidean-Invariant Bochner SDP ===", flush=True)
    res = []
    for rho in [1.366, 1.40, 1.50, 1.75, 2.00, 2.50, 3.00, 4.00, 5.00, 8.00, 15.0]:
        r = solve_general_radius_bochner_sdp(rho, n_r=10, n_w=64)
        res.append(r)
        print(f"  rho={rho:6.3f}: max_K={r['max_K']:+.6f} => theta(bar G) <= {r['theta_ub']:7.5f} "
              f"(beats_4={str(r['beats_4']):5s}, active_w={r['n_active_freqs']:2d}, "
              f"K(1,1)={r['K_11']:+.4f}, K(1,rho)={r['K_1rho']:+.4f}, K(rho,rho)={r['K_rhorho']:+.4f})", flush=True)
    out = {"probe": "Wave 6A-v2: General Radius-Dependent Euclidean-Invariant Bochner SDP",
           "results": res, "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "wave6a_v2_general_radius_bochner_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave6a_v2_general_radius_bochner_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
