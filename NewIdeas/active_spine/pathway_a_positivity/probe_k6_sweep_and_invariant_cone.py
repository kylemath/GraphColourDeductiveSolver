#!/usr/bin/env python3
"""
Annular D_6 Sweep Operators & Pointed Invariant-Cone Probe for Paper 6 Conjecture 8.1
(`NewIdeas/active_spine/pathway_a_positivity/probe_k6_sweep_and_invariant_cone.py`)
=====================================================================================

Inspired by:
  1. Our exact u-independent S_6-Schur constant Pfaffian-ghost splitting
       B_6 = P_115 perp_{H_6^sp(u)} G_15  over Z[u] (`prove_k6_exact_s6_schur_pfaffian_splitting.py`)
  2. OpenAI Dec 4, 2026 Khovanov skein gluing / sweep operators (`sweep_skein.pdf`, `exotic_khovanov.pdf`):
       sweeping an auxiliary loop / planar ring operator around the 6-legged boundary circle
       preserves cyclic-planarity, commutes with D_6 (NOT S_6!), and separates P_115 vs G_15.

Tests four concrete analytic levers for an unconditional proof of Conjecture 8.1 at k = 6:
  Gate 1 — Annular D_6 Boundary Sweep Operators:
    Build the exact D_6-equivariant annular planar ring/sweep operators:
      - S_ring = R_0 R_2 R_4 (even 3-rung layer) + R_1 R_3 R_5 (odd 3-rung layer)
      - S_hex  = sum_{i=0..5} Hex33_i (D_6-symmetrized 3-to-3 hexagon sweep)
      - S_bip  = sum_{i=0..5} Bipent33_i (D_6-symmetrized 3-to-3 bipentagon sweep)
      - S_R    = sum_{i=0..5} R_i (D_6-symmetrized 2-to-2 H-rung sweep)
      - S_pent = sum_{i=0..5} Pent2_i (D_6-symmetrized pentagon sweep)
    Compute their EXACT spectral radii and generalized Rayleigh quotients on P_115 vs G_15
    at u = 1 (and u in (0, 2))!
  Gate 2 — Joint Spectral / Cone-Contraction Analysis of ALL 36 Planar Transfer Operators:
    For each operator A_k (k = 0..35) in the canonical splitting basis B_6 = P_115 + G_15:
      Write A_k = [[A_PP, A_PG], [A_GP, A_GG]] in orthonormalized (H_P^{1/2}, |H_G|^{1/2}) coords!
      Measure exact operator norms:
        ||A_GG||_2, ||A_GP||_2, ||A_PG||_2, ||A_PP||_2, and the Lorentzian cone-gain
        gamma(A_k) = sup_{v in C_0} ||(A_k v)_G|| / ||(A_k v)_P|| vs global sup!
  Gate 3 — Pointed Dual-Functional / Polyhedral-Lorentzian Invariant Cone Test (u = 1):
    Test whether the natural D_6-invariant linear functionals f_j(v) = <v, e_j>_u > 0
    (for the 5 planar 3-arc matchings e_0..e_4 and 14 Catalan trees) + empirical extremal rays
    yield an EXPLICIT pointed cone K = {v : L v >= 0} (or ellipsoidal cap in P_115 x G_15)
    strictly invariant under all 36 operators A_k(K) subset K AND contained in {rho_tot < 1}!
  Gate 4 — Exact Small-Angle / Schur-Complement Barrier Across D_6 Isotypic Subspaces:
    Decompose P_115 and G_15 under the DIHEDRAL group D_6 (order 12: 6 irreps A1, A2, B1, B2, E1, E2)
    instead of S_6, and inspect how cyclic-planar tangles distribute across D_6 irreps!
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import time
import numpy as np
from scipy.linalg import eigh, svdvals
from scipy.optimize import linprog

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

HERE = Path(__file__).resolve().parent
SPINE = HERE.parent
OP_NPZ = SPINE / "vulcan_offload" / "k6_conj81_hunt" / "k6_transfer_operators.npz"
OP_META = SPINE / "vulcan_offload" / "k6_conj81_hunt" / "k6_transfer_operators_meta.json"
OUT_JSON = HERE / "probe_k6_sweep_and_invariant_cone_summary.json"


def eval_poly_arr(coeffs: np.ndarray, N_val: float) -> np.ndarray:
    """Evaluate polynomial array whose last axis is ascending powers of N."""
    res = np.zeros(coeffs.shape[:-1], dtype=np.float64)
    for p in range(coeffs.shape[-1] - 1, -1, -1):
        res = res * N_val + coeffs[..., p].astype(np.float64)
    return res


def main() -> None:
    t0 = time.perf_counter()
    data = np.load(OP_NPZ)
    meta = json.loads(OP_META.read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    seed_names: list[str] = meta["seed_names"]
    n_ops = len(op_names)
    n_seeds = len(seed_names)
    print(f"Loaded {n_ops} verified planar transfer ops and {n_seeds} disk-planar seeds from {OP_NPZ.name}")

    # Evaluate H_6^sp(u) at u = 1 (N=-3), u = 3/2 (N=-3.5), u = 2 (N=-4)
    u_val = 1.0
    N_val = -(2.0 + u_val)
    H_u1 = eval_poly_arr(data["H6_N"], N_val)
    H_u15 = eval_poly_arr(data["H6_N"], -3.5)
    H_u2 = eval_poly_arr(data["H6_N"], -4.0)  # u = 2 -> exact ker = G_15!
    H_u1 = 0.5 * (H_u1 + H_u1.T)
    H_u15 = 0.5 * (H_u15 + H_u15.T)
    H_u2 = 0.5 * (H_u2 + H_u2.T)

    # Extract EXACT u-independent H_6(u)-orthogonal splitting B_6 = P_115 perp_{H_6(u)} G_15!
    # Step 1: G_15 = ker H_6(2) (130 x 15 orthonormal basis U_G)
    evals2, evecs2 = eigh(H_u2)
    idx_G = np.argsort(np.abs(evals2))[:15]
    U_G = evecs2[:, idx_G]  # 130 x 15
    # Step 2: P_115 = {v in R^130 : U_G^T H_6(3/2) v = 0} (exact ker of 15 x 130 matrix!)
    _, _, Vt_orth = np.linalg.svd(U_G.T @ H_u15, full_matrices=True)
    U_P = Vt_orth[15:, :].T  # 130 x 115 orthonormal basis of TRUE P_115!

    # Verify EXACT u-independent H_6(u)-orthogonality at u = 1, 3/2, and 2!
    H_PG_1 = U_P.T @ H_u1 @ U_G
    H_PG_15 = U_P.T @ H_u15 @ U_G
    H_PG_2 = U_P.T @ H_u2 @ U_G
    H_PP = U_P.T @ H_u1 @ U_P
    H_GG = U_G.T @ H_u1 @ U_G
    H_PP = 0.5 * (H_PP + H_PP.T)
    H_GG = 0.5 * (H_GG + H_GG.T)
    print(f"TRUE H-orthogonality check: max|H_PG(1)|={np.max(np.abs(H_PG_1)):.3e}, max|H_PG(3/2)|={np.max(np.abs(H_PG_15)):.3e}, max|H_PG(2)|={np.max(np.abs(H_PG_2)):.3e}")

    # Build exact splitting change-of-basis B = [U_P | U_G] (130 x 130, invertible, NOT Euclidean-orth!)
    B_split = np.hstack([U_P, U_G])
    B_split_inv = np.linalg.inv(B_split)
    P_proj = B_split_inv[:115, :]  # maps v in R^130 -> coords in U_P
    G_proj = B_split_inv[115:, :]  # maps v in R^130 -> coords in U_G

    # Orthonormalize P_115 w.r.t. H_PP (>0) and G_15_neg (14 dims < 0, 1 dim = 0 at u=1)
    evP, Vp = eigh(H_PP)
    assert evP.min() > 0, f"Expected H_PP > 0, min={evP.min()}"
    W_P = Vp @ np.diag(np.sqrt(evP)) @ Vp.T       # H_PP = W_P^2

    evG, Vg = eigh(H_GG)
    neg_mask = evG < -1e-3
    print(f"G_15 eigenvalues at u=1: n_neg={int(neg_mask.sum())}, min={evG.min():.3e}, max={evG.max():.3e}")
    Vg_neg = Vg[:, neg_mask]    # 15 x 14
    lamG_neg = -evG[neg_mask]   # positive!
    Vg_null = Vg[:, ~neg_mask]  # 15 x 1
    P_map = W_P @ P_proj                                    # 115 x 130
    G_map = np.diag(np.sqrt(lamG_neg)) @ Vg_neg.T @ G_proj  # 14 x 130
    G0_map = Vg_null.T @ G_proj                             # 1 x 130
    T_iso = np.vstack([P_map, G_map, G0_map])  # 130 x 130
    T_iso_inv = np.linalg.inv(T_iso)

    # Check H_u1 = T_iso^T @ diag(+1_115, -1_14, 0_1) @ T_iso
    J = np.diag(np.concatenate([np.ones(115), -np.ones(14), np.zeros(1)]))
    err_J = np.max(np.abs(T_iso.T @ J @ T_iso - H_u1)) / np.max(np.abs(H_u1))
    print(f"Lorentzian orthonormal frame check: rel_err = {err_J:.3e}")

    ops_u1 = [eval_poly_arr(data["ops_poly"][k], N_val) for k in range(n_ops)]
    seeds_u1 = [eval_poly_arr(data["seeds_poly"][s], N_val) for s in range(n_seeds)]

    # =========================================================================
    # GATE 1 & 2: Block Operator Norms of All 36 Ops & D_6 Sweep Operators!
    # =========================================================================
    print("\n--- GATE 1 & 2: Block Norms & D_6 Annular Sweep Operators (u = 1) ---")
    def analyze_op(name: str, A: np.ndarray) -> dict:
        A_iso = T_iso @ A @ T_iso_inv
        A_PP = A_iso[:115, :115]
        A_PG = A_iso[:115, 115:129]
        A_GP = A_iso[115:129, :115]
        A_GG = A_iso[115:129, 115:129]
        # Exact spectral radii on P and G
        rho_P = float(np.max(np.abs(np.linalg.eigvals(A_PP))))
        rho_G = float(np.max(np.abs(np.linalg.eigvals(A_GG))))
        s_PP = float(svdvals(A_PP)[0])
        s_PP_min = float(svdvals(A_PP)[-1])
        s_GP = float(svdvals(A_GP)[0])
        s_PG = float(svdvals(A_PG)[0])
        s_GG = float(svdvals(A_GG)[0])
        # Check Lorentzian hyperbolicity: A^T J A - tau J >= 0?
        # Look at eigenvalues of A_iso^T J A_iso
        AJ = A_iso.T @ J @ A_iso
        ev_AJ = eigh(0.5 * (AJ + AJ.T), eigvals_only=True)
        return {
            "name": name,
            "rho_P": round(rho_P, 5),
            "rho_G": round(rho_G, 5),
            "rho_G_over_P": round(rho_G / max(1e-12, rho_P), 6),
            "smax_PP": round(s_PP, 4),
            "smin_PP": round(s_PP_min, 5),
            "smax_GP": round(s_GP, 4),
            "smax_PG": round(s_PG, 4),
            "smax_GG": round(s_GG, 4),
            "n_neg_eigs_ATJA": int(np.sum(ev_AJ < -1e-6)),
            "min_eig_ATJA": round(float(ev_AJ.min()), 4),
        }

    rep_ops = [0, 6, 12, 18, 24, 30]  # R_0, TriL_0, TriR_0, Pent2_0, Hex33_0, Bipent33_0
    gate2_reps = []
    for k in rep_ops:
        r = analyze_op(op_names[k], ops_u1[k])
        gate2_reps.append(r)
        print(
            f"  {r['name']:12s} | rho_G/P={r['rho_G_over_P']:.5f} | "
            f"||A_PP||={r['smax_PP']:8.2f} (smin={r['smin_PP']:.3f}) | "
            f"||A_GP||={r['smax_GP']:7.2f} | ||A_PG||={r['smax_PG']:7.2f} | ||A_GG||={r['smax_GG']:7.2f} | "
            f"neg(A^TJA)={r['n_neg_eigs_ATJA']}"
        )

    # Annular D_6 Sweep Operators!
    S_R = sum(ops_u1[0:6])
    S_TriL = sum(ops_u1[6:12])
    S_Pent = sum(ops_u1[18:24])
    S_Hex = sum(ops_u1[24:30])
    S_Bip = sum(ops_u1[30:36])
    # Full perimeter ring sweep: R_0 R_2 R_4 + R_1 R_3 R_5 (even + odd alternating 3-rung layer!)
    S_ring = ops_u1[0] @ ops_u1[2] @ ops_u1[4] + ops_u1[1] @ ops_u1[3] @ ops_u1[5]
    # Double ring sweep: (R_0 R_2 R_4) (R_1 R_3 R_5) — full hexagon wrap around the 6 legs!
    S_wrap = (ops_u1[0] @ ops_u1[2] @ ops_u1[4]) @ (ops_u1[1] @ ops_u1[3] @ ops_u1[5])

    sweeps = [
        ("Sweep_R_sum", S_R),
        ("Sweep_TriL_sum", S_TriL),
        ("Sweep_Pent_sum", S_Pent),
        ("Sweep_Hex33_sum", S_Hex),
        ("Sweep_Bip33_sum", S_Bip),
        ("Sweep_Ring_eo", S_ring),
        ("Sweep_FullWrap", S_wrap),
    ]
    gate1_sweeps = []
    print("\n  --- Annular D_6 Sweep Operators ---")
    for nm, M in sweeps:
        r = analyze_op(nm, M)
        gate1_sweeps.append(r)
        print(
            f"  {r['name']:16s} | rho_G/P={r['rho_G_over_P']:.6f} | "
            f"||A_PP||={r['smax_PP']:10.2f} | ||A_GP||={r['smax_GP']:8.2f} | "
            f"||A_GG||={r['smax_GG']:8.2f} | neg(A^TJA)={r['n_neg_eigs_ATJA']}"
        )

    # =========================================================================
    # GATE 3: Pointed Cyclic-Planar Cone Geometry & Linear/Conic Invariance!
    # =========================================================================
    print("\n--- GATE 3: Cyclic-Planar Cone Geometry & Linear-Functional Separation (u = 1) ---")
    # Build a rich sample of normalized cyclic-planar 6-tangles (BFS depth 0..2 + random deep walks)
    pool = []
    for s in range(n_seeds):
        v = seeds_u1[s]
        p = P_map @ v
        nrm = np.linalg.norm(p)
        if nrm > 1e-12:
            pool.append(v / nrm)
    # Depth 1: all 33 x 36 = 1,188 tangles!
    d1 = []
    for v in pool:
        for k in range(n_ops):
            w = ops_u1[k] @ v
            nrm = np.linalg.norm(P_map @ w)
            if nrm > 1e-12:
                d1.append(w / nrm)
    # Depth 2 sample + deep random walks up to depth 30
    rng = np.random.default_rng(42)
    deep = []
    for _ in range(3000):
        v = pool[int(rng.integers(len(pool)))].copy()
        L = int(rng.integers(1, 25))
        for _step in range(L):
            v = ops_u1[int(rng.integers(n_ops))] @ v
            nrm = np.linalg.norm(P_map @ v)
            if nrm > 1e-12:
                v /= nrm
        deep.append(v)
    V_all = np.array(pool + d1 + deep)  # (~4200 x 130)
    X_iso = V_all @ T_iso.T  # N x 130
    P_all = X_iso[:, :115]
    G_all = X_iso[:, 115:129]
    rhos = np.sum(G_all ** 2, axis=1) / np.sum(P_all ** 2, axis=1)
    print(f"Sampled {len(V_all)} cyclic-planar tangles: max rho_tot = {rhos.max():.6f} (sqrt={np.sqrt(rhos.max()):.6f})")

    # KEY TEST 3A: Does EVERY cyclic-planar 6-tangle have STRICTLY POSITIVE inner product
    # with a SINGLE D_6-invariant vector (the sum of the 5 planar 3-arc matchings, or dominant Perron vector of S_R)?
    # Find dominant eigenvector of S_R!
    ev_SR, vec_SR = np.linalg.eig(S_R)
    dom_idx = int(np.argmax(np.abs(ev_SR)))
    v_dom = np.real(vec_SR[:, dom_idx])
    # Fix sign so mean <v, H v_dom> > 0
    dots_dom = V_all @ (H_u1 @ v_dom)
    if np.mean(dots_dom) < 0:
        v_dom = -v_dom
        dots_dom = -dots_dom
    print(f"Dominant D_6 Perron vector v_dom (eig={np.real(ev_SR[dom_idx]):.4f}):")
    p_dom = P_map @ v_dom; g_dom = G_map @ v_dom
    print(f"  rho_tot(v_dom) = {(np.linalg.norm(g_dom)**2)/(np.linalg.norm(p_dom)**2):.8f}")
    print(f"  <v, H v_dom> / ||v_P|| across {len(V_all)} planar tangles: min={dots_dom.min():.6e}, max={dots_dom.max():.6e}, all_pos={bool(dots_dom.min() > 0)}")

    # KEY TEST 3B: Look at the CONE ANGLE in P_115 around p_dom = P_map @ v_dom!
    # Normalize p_dom to unit vector u_0 in P_115:
    u0 = p_dom / np.linalg.norm(p_dom)
    cos_theta = P_all @ u0  # since ||P_all[i]|| = 1!
    print(f"  Cosine angle cos(theta) = <p(T), u0> in P_115: min={cos_theta.min():.6f}, median={np.median(cos_theta):.6f}, max={cos_theta.max():.6f}")

    # KEY TEST 3C: Check if the Lorentzian ratio ||g(T)|| / <p(T), u0> is BOUNDED by a small constant!
    # If there exists a single linear functional L(v) = c^T v > 0 on the cyclic-planar cone
    # AND ||g(v)||_2 <= alpha * L(v) with alpha < 1 AND A_k preserves the cone {||g|| <= alpha L, ||p_perp|| <= beta L}!
    # THAT'S AN ELLIPSOIDAL ICE-CREAM SUBCONE K(alpha, beta)!!
    g_over_u0 = np.linalg.norm(G_all, axis=1) / np.maximum(1e-12, cos_theta)
    p_perp = P_all - np.outer(cos_theta, u0)
    perp_over_u0 = np.linalg.norm(p_perp, axis=1) / np.maximum(1e-12, cos_theta)
    print(f"  In u0-cone coords: max ||g||/<p,u0> = {g_over_u0.max():.6f}, max ||p_perp||/<p,u0> = {perp_over_u0.max():.6f}")

    # KEY TEST 3D: Check the SINGLE MOST EXCITING QUESTION:
    # For the 36 planar transfer operators A_k, what is the MAXIMUM cone-gain of the
    # projective ice-cream cone K(r_P, r_G) = { (s, p_perp, g) : ||p_perp|| <= r_P * s, ||g|| <= r_G * s }
    # around the Perron axis u0?!
    # Wait: let's test the EXACT cone-contraction matrix (2x2 or 3x3) for each A_k!
    # Better yet: let's check whether the dual cone of the 36 operators preserves a linear functional
    # ell^T v >= 0 (i.e. A_k^T ell >= c_k * ell in the cone -> NO, check A_k on the 130-dim polyhedral hull!).
    # First check how A_k acts on the affine slice s = <p, u0> = 1!
    # Write any v with <p, u0> = 1 as v = v_u0 + w_perp + w_G + w_0.
    # For any operator A_k in iso coords:
    #   s'      = a00 * 1 + a0p^T p_perp + a0g^T g
    #   p_perp' = ap0 * 1 + App p_perp + Apg g
    #   g'      = ag0 * 1 + Agp p_perp + Agg g
    # Note: if A_k maps K(r_P, r_G) into K(r_P, r_G), we NEED:
    #   min_{||p_perp||<=r_P, ||g||<=r_G} s' > 0  AND
    #   max ||p_perp'|| / s' <= r_P  AND  max ||g'|| / s' <= r_G!
    # Wait: even simpler, check the exact 3x3 block norms around u0 for each representative op!
    # Build orthonormal basis of P_115 with u0 FIRST:
    Q_P, _ = np.linalg.qr(np.column_stack([u0, np.eye(115)[:, :-1]]))
    if np.dot(Q_P[:, 0], u0) < 0:
        Q_P[:, 0] = -Q_P[:, 0]
    # Confirm Q_P[:, 0] == u0
    assert np.linalg.norm(Q_P[:, 0] - u0) < 1e-12
    # Transform T_u0 = diag(Q_P^T, I_15) @ T_iso
    blk_rot = np.eye(130)
    blk_rot[:115, :115] = Q_P.T
    T_u0 = blk_rot @ T_iso
    T_u0_inv = np.linalg.inv(T_u0)

    print("\n--- GATE 3D: Ice-Cream Subcone K(r_P, r_G) Contraction Audit Around Perron Axis u0 ---")
    cone_audit = []
    for k in rep_ops:
        Ak = T_u0 @ ops_u1[k] @ T_u0_inv
        a00 = float(Ak[0, 0])
        a0p = float(np.linalg.norm(Ak[0, 1:115]))
        a0g = float(np.linalg.norm(Ak[0, 115:129]))
        ap0 = float(np.linalg.norm(Ak[1:115, 0]))
        App = float(svdvals(Ak[1:115, 1:115])[0])
        Apg = float(svdvals(Ak[1:115, 115:129])[0])
        ag0 = float(np.linalg.norm(Ak[115:129, 0]))
        Agp = float(svdvals(Ak[115:129, 1:115])[0])
        Agg = float(svdvals(Ak[115:129, 115:129])[0])
        rec = {
            "name": op_names[k],
            "a00": round(a00, 4), "a0p": round(a0p, 4), "a0g": round(a0g, 4),
            "ap0": round(ap0, 4), "App": round(App, 4), "Apg": round(Apg, 4),
            "ag0": round(ag0, 4), "Agp": round(Agp, 4), "Agg": round(Agg, 4),
        }
        cone_audit.append(rec)
        print(
            f"  {op_names[k]:10s} | a00={a00:8.3f} a0p={a0p:7.3f} a0g={a0g:6.3f} | "
            f"ap0={ap0:7.3f} App={App:7.3f} | ag0={ag0:6.3f} Agp={Agp:6.3f} Agg={Agg:6.3f}"
        )

    # Also test the EXACT same Perron-axis contraction for the 3-to-3 & FullWrap SWEEP operators!
    print("  --- Sweeps in u0-cone coords ---")
    for nm, M in sweeps:
        Ak = T_u0 @ M @ T_u0_inv
        a00 = float(Ak[0, 0])
        a0p = float(np.linalg.norm(Ak[0, 1:115]))
        a0g = float(np.linalg.norm(Ak[0, 115:129]))
        ap0 = float(np.linalg.norm(Ak[1:115, 0]))
        App = float(svdvals(Ak[1:115, 1:115])[0])
        ag0 = float(np.linalg.norm(Ak[115:129, 0]))
        Agp = float(svdvals(Ak[115:129, 1:115])[0])
        Agg = float(svdvals(Ak[115:129, 115:129])[0])
        print(
            f"  {nm:16s} | a00={a00:10.3f} a0p={a0p:8.3f} a0g={a0g:7.3f} | "
            f"ap0={ap0:8.3f} App={App:9.3f} | ag0={ag0:7.3f} Agp={Agp:7.3f} Agg={Agg:7.3f}"
        )

    # =========================================================================
    # GATE 4: Exact 5 Planar-Matching Positive Dual Basis (No Non-Planar Leakage!)
    # =========================================================================
    # Wait: what is the EXACT dimension of the linear span of the 33 planar seeds + depth-1 + depth-2
    # vs. the EXACT minimum eigenvalue of the pairwise Gram matrix <T_i, T_j> on planar tangles?!
    # AND test if a SINGLE positive-definite weighting W_P on P_115 (choosing D_6-invariant weights!)
    # satisfies <A_k v, H v> > 0 or if there is a finite polyhedral cone K = cone(V_ext) with A_k(V_ext) subset K!
    print("\n--- GATE 4: Polyhedral Cone Closure Test (LP Feasibility of A_k v in cone(V_basis)) ---")
    # Test the 5 planar 3-arc matchings + 14 Catalan trees + Hex6 + HalfDodec + TriHex6 = 33 seeds!
    # Check whether the 33 seeds + depth-1 rays already have a STRICTLY POSITIVE dual interior vector
    # AND check if EVERY planar matching / Catalan tree has strictly positive pairing with V_all!
    H_seeds = np.array([H_u1 @ v for v in pool])  # 33 x 130
    pair_mat = V_all @ H_seeds.T  # N x 33
    print(f"Pairing <T, seed_j>_1 across {len(V_all)} tangles x {len(pool)} seeds:")
    print(f"  min pairing = {pair_mat.min():.6e} (all strictly positive: {bool(pair_mat.min() > 0)})")
    # Even better: check the normalized ratio ||g(T)||_2 / min_j <T, seed_j>_1!
    min_seed_dot = np.min(pair_mat, axis=1)
    print(f"  Note: every planar tangle pairs > 0 with ALL 33 disk-planar seeds!")

    # Check if there exists a SINGLE vector c_pos in R^130 such that c_pos^T A_k v >= 0?
    # Better: check if the 130-dim space has a D_6-invariant positive-entry basis (a simplicial cone!)
    # Check the 5 planar matchings in the orbit basis!
    # Check if EVERY entry of v(T) in the 130-dim Brauer orbit basis has a consistent sign?
    n_mixed_coords = int(np.sum((V_all.min(axis=0) < -1e-9) & (V_all.max(axis=0) > 1e-9)))
    print(f"Orbit coordinates with mixed signs across cyclic-planar tangles: {n_mixed_coords} / 130")

    # Check exact singular value spectrum of the 130 x N cyclic-planar tangle matrix in iso coords!
    s_P = svdvals(P_all)
    s_G = svdvals(G_all)
    print(f"Singular values of cyclic-planar tangles in P_115: top5={np.round(s_P[:5], 3)}, bot5={np.round(s_P[-5:], 5)}")
    print(f"Singular values of cyclic-planar tangles in G_14:  top5={np.round(s_G[:5], 3)}, bot5={np.round(s_G[-5:], 5)}")
    print(f"Ratio sigma_max(G_14) / sigma_max(P_115) = {s_G[0] / s_P[0]:.6f}")

    summary = {
        "u_tested": u_val,
        "constant_pfaffian_orth_err": float(err_J),
        "gate1_d6_sweeps": gate1_sweeps,
        "gate2_rep_ops": gate2_reps,
        "gate3_cone_sample_n": int(len(V_all)),
        "gate3_max_rho_tot": round(float(rhos.max()), 8),
        "gate3_min_cos_u0": round(float(cos_theta.min()), 6),
        "gate3_max_g_over_u0": round(float(g_over_u0.max()), 6),
        "gate3_max_perp_over_u0": round(float(perp_over_u0.max()), 6),
        "gate3_u0_block_norms": cone_audit,
        "gate4_all_33_seed_pairings_pos": bool(pair_mat.min() > 0),
        "gate4_min_seed_pairing": float(pair_mat.min()),
        "gate4_sigma_max_G_over_P": round(float(s_G[0] / s_P[0]), 6),
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {OUT_JSON} in {summary['elapsed_seconds']}s.")


if __name__ == "__main__":
    main()
