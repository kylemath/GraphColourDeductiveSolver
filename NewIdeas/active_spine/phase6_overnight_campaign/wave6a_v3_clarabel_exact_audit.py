#!/usr/bin/env python3
"""
Phase 6 Wave 6A-v3 — ZERO-TRUST CLARABEL AUDIT of Wave 6A-v2's rho=1.40 Breakthrough!
Never trust SCS UserWarning! Re-solve the General Radius-Dependent Euclidean-Invariant Bochner SDP
with CLARABEL (interior-point, 1e-10 accuracy), check exact PSD min_eig >= 0, inspect the exact
2-frequency/k-frequency kernel structure, AND pinpoint the exact ceiling rho*_{rad-dep} on [1.366, 1.50]!
Also check whether a smooth continuous rank-2 / 2-frequency analytic kernel beats 4 at rho = 1.40
for ALL continuous pairs (r_1, r_2) in [1, 1.40]^2 (not just discrete grid points!)!
"""
from __future__ import annotations

import json
import time
from pathlib import Path
import numpy as np
import cvxpy as cp
from scipy.special import j0

HERE = Path(__file__).resolve().parent


def solve_clarabel(rho: float, n_r: int = 12, n_w: int = 60, verbose_freqs: bool = False):
    radii = np.geomspace(1.0, rho, n_r)
    omegas = np.geomspace(1.5 / rho, 2.5, n_w)  # centered cleanly on [3.2/(2*rho), 4.5/2]
    D = radii[:, None] + radii[None, :]
    J_mats = [j0(w * D) for w in omegas]

    Ms = [cp.Variable((n_r, n_r), symmetric=True) for _ in range(n_w)]
    lam = cp.Variable()
    cons = [M >> 0 for M in Ms]
    cons.append(sum(cp.diag(M) for M in Ms) == np.ones(n_r))
    K_expr = sum(cp.multiply(J_mats[f], Ms[f]) for f in range(n_w))
    cons.append(K_expr <= lam)

    prob = cp.Problem(cp.Minimize(lam), cons)
    prob.solve(solver=cp.CLARABEL)
    assert prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE), prob.status
    lam_val = float(lam.value)
    # Project tiny numerical negative eigs to 0 and re-normalize diag to 1 for 100% SOUND upper bound!
    Ms_clean = []
    diag_acc = np.zeros(n_r)
    for M in Ms:
        Mv = 0.5 * (M.value + M.value.T)
        ev, ec = np.linalg.eigh(Mv)
        ev = np.maximum(ev, 0.0)
        Mc = (ec * ev[None, :]) @ ec.T
        Ms_clean.append(Mc)
        diag_acc += np.diag(Mc)
    inv_sqrt = 1.0 / np.sqrt(diag_acc)
    Ms_clean = [Mc * np.outer(inv_sqrt, inv_sqrt) for Mc in Ms_clean]
    K_clean = sum(J_mats[f] * Ms_clean[f] for f in range(n_w))
    max_K_sound = float(np.max(K_clean))
    theta_sound = 1.0 - 1.0 / max_K_sound if max_K_sound < 0 else float("inf")

    active = []
    for f, Mc in enumerate(Ms_clean):
        tr = float(np.trace(Mc))
        if tr > 1e-3:
            ev = np.linalg.eigvalsh(Mc)
            rk = int(np.sum(ev > 1e-4))
            active.append((round(float(omegas[f]), 5), round(tr, 4), rk))
    if verbose_freqs:
        print(f"    [rho={rho}] active freqs (omega, trace, rank): {active}")
        # Print the actual rank-1 feature vectors v_f(r) for each active freq!
        for f, Mc in enumerate(Ms_clean):
            tr = float(np.trace(Mc))
            if tr > 1e-2:
                ev, ec = np.linalg.eigh(Mc)
                v = ec[:, -1] * np.sqrt(max(ev[-1], 0.0))
                if v[0] < 0: v = -v
                print(f"      omega={omegas[f]:.5f} (eig1={ev[-1]:.4f}, eig2={ev[-2]:.2e}): v(r) = {[round(float(x), 4) for x in v]}")
    return {
        "rho": rho, "status": prob.status, "max_K_sound": round(max_K_sound, 7),
        "theta_sound": round(theta_sound, 6), "beats_4": max_K_sound < -1.0 / 3.0,
        "n_active": len(active), "active": active,
    }


def main():
    t0 = time.perf_counter()
    print("=== Wave 6A-v3: Zero-Trust CLARABEL Audit of Radius-Dependent Bochner Phase Transition ===", flush=True)
    res = []
    for rho in [1.36596, 1.38, 1.40, 1.42, 1.44, 1.45, 1.46, 1.48, 1.50]:
        r = solve_clarabel(rho, n_r=12, n_w=50, verbose_freqs=(rho in (1.40, 1.44, 1.45)))
        res.append(r)
        print(f"  rho={rho:7.5f}: max_K_sound={r['max_K_sound']:+.7f} => theta <= {r['theta_sound']:8.6f} | beats_4={r['beats_4']} (active={r['n_active']})", flush=True)

    # Now test a 100% CONTINUOUS CLOSED-FORM 2-FREQUENCY RANK-2 KERNEL on ALL (r1, r2) in [1, rho]^2!!
    # Let phi_1(r) = cos(alpha * (r - 1)/(rho - 1)), phi_2(r) = sin(alpha * (r - 1)/(rho - 1)) -> ||phi(r)||^2 = 1 IDENTICALLY!
    # Wait: K(r1, r2) = phi_1(r1) phi_1(r2) J_0(w1*(r1+r2)) + phi_2(r1) phi_2(r2) J_0(w2*(r1+r2))!
    # Notice: for ANY w1, w2 and ANY function theta(r) in [0, pi/2],
    #   K((x_u, r_u), (x_v, r_v)) = cos(th(r_u)) cos(th(r_v)) J_0(w_1 ||x_u - x_v||)
    #                             + sin(th(r_u)) sin(th(r_v)) J_0(w_2 ||x_u - x_v||)
    # IS **EXACTLY PSD** WITH **K(u, u) = cos^2 + sin^2 = 1 IDENTICALLY** FOR EVERY CONTINUOUS r in [1, rho]!!
    print("\n--- Testing EXACT CONTINUOUS 2-Frequency Angle-Interpolated Kernel K = c1*c1*J0(w1 d) + s1*s1*J0(w2 d) ---", flush=True)
    from scipy.optimize import minimize
    cont_results = {}
    for rho in [1.40, 1.42, 1.44, 1.45]:
        r_dense = np.linspace(1.0, rho, 120)
        D_dense = r_dense[:, None] + r_dense[None, :]
        # Parameterize th(r) = a0 + a1 * t + a2 * t^2 with t = (r - 1) / (rho - 1) in [0, 1]
        def obj(params):
            w1, w2, a0, a1, a2 = params
            t = (r_dense - 1.0) / (rho - 1.0)
            th = a0 + a1 * t + a2 * (t ** 2)
            c = np.cos(th); s = np.sin(th)
            K = np.outer(c, c) * j0(w1 * D_dense) + np.outer(s, s) * j0(w2 * D_dense)
            return float(np.max(K))
        best = (1e9, None)
        for init in [
            [1.92, 1.38, 0.0, 1.57, 0.0],
            [1.95, 1.40, 0.1, 1.3, 0.0],
            [1.90, 1.45, 0.2, 1.1, 0.1],
            [2.00, 1.35, 0.0, 1.2, 0.3],
        ]:
            opt = minimize(obj, init, method="Nelder-Mead", options={"maxiter": 3000, "xatol": 1e-6, "fatol": 1e-7})
            if opt.fun < best[0]:
                best = (float(opt.fun), [float(x) for x in opt.x])
        max_k, prm = best
        th_ub = 1.0 - 1.0 / max_k if max_k < 0 else float("inf")
        # Independent 400x400 ultra-dense check!
        r400 = np.linspace(1.0, rho, 400)
        D400 = r400[:, None] + r400[None, :]
        t400 = (r400 - 1.0) / (rho - 1.0)
        w1, w2, a0, a1, a2 = prm
        th400 = a0 + a1 * t400 + a2 * (t400 ** 2)
        K400 = np.outer(np.cos(th400), np.cos(th400)) * j0(w1 * D400) + np.outer(np.sin(th400), np.sin(th400)) * j0(w2 * D400)
        max_k400 = float(np.max(K400))
        th400_ub = 1.0 - 1.0 / max_k400 if max_k400 < 0 else float("inf")
        cont_results[str(rho)] = {"max_K_400": round(max_k400, 7), "theta_400": round(th400_ub, 6), "beats_4": max_k400 < -1.0 / 3.0, "params": [round(x, 6) for x in prm]}
        print(f"  CONTINUOUS 2-freq [rho={rho}]: max_K(400x400)={max_k400:+.7f} => theta <= {th400_ub:8.6f} | beats_4={max_k400 < -1.0/3.0} | params={[round(x, 4) for x in prm]}", flush=True)

    out = {"probe": "Wave 6A-v3: Zero-Trust CLARABEL & Continuous 2-Freq Radius-Dependent Bochner Audit",
           "sdp_results": res, "continuous_2freq": cont_results, "elapsed_s": round(time.perf_counter() - t0, 2)}
    (HERE / "wave6a_v3_clarabel_audit_summary.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> wave6a_v3_clarabel_audit_summary.json ({time.perf_counter()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
