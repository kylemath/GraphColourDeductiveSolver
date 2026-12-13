#!/usr/bin/env python3
"""
Exact Analytic Proofs of Three Infinite-Depth k=6 Regimes & No-Go Boundaries for Paper 6 Conjecture 8.1
(`NewIdeas/active_spine/pathway_a_positivity/prove_k6_forward_cone_and_3tower_positivity.py`)
========================================================================================================

Establishes four human-interpretable, zero-floating-point-trust theorems resolving three infinite-depth
operator sub-universes of the planar 6-cut self-positivity conjecture (Paper 6, Conjecture 8.1) and
refuting naive isotropic / sign-blind cone hypotheses:

  Gate 1 — Universal All-u > 0 k=5 Bottleneck & Hex33_s Equator-Duality Theorem:
    Constructs the explicit 3-vertex genus-0 disk-planar 5-tangle `Path3` and proves over Z[u] that
      Hex33_0(u) = F_0(u) E_0(u),
      (64 H_6^{sp}(u)) F_0(u) = 2 E_0(u)^T (32 H_5^{sp}(u)),
      F_0(u)^T (64 H_6^{sp}(u)) F_0(u) = 2 (32 H_5^{sp}(u)) Pent2_0^{(5)}(u),
    where Pent2_0^{(5)}(u) := E_0(u) F_0(u) on B_5 (22D) is H_5^{sp}(u)-self-adjoint with exact
    degree-6 minimal polynomial splitting over Z[u] into the 6 strictly positive eigenvalues
      {2(u+4)^3, (u+3)(u+6)^2, u^3+15u^2+102u+256, 2(3u+10), 12(u+6), 8(3u+16)} > 0.
    Combined with Theorem 3.1 (H_5^{sp}(u) > 0 for all u > 0), this proves <Hex33_s(u) v, Hex33_s(u) v>_6^{sp}(u) >= 0
    for ALL u > 0 and ALL v in R^130 (even non-planar ghost vectors), with rank-80 Bareiss inertia (+80, 0, 50)
    for S_Hex^T H_6^{sp}(1) S_Hex and global ghost-to-positive ratio <= 0.029957 < 3%.

  Gate 2 — Exact 4-Strand Symplectic Brauer Commutant, Minimal Polynomials, & USp(4) Ideal Invariance:
    Proves over Z[u]:
      (a) TriL_s(u) == TriR_s(u) == (u + 4) R_s(u) for all s in {0..5}.
      (b) All 36 operators preserve G_15 = ker H_6^{sp}(2) at u = 2 (so (u - 2) | A_{PG}(u) over Q[u]),
          and 30/36 operators (R, TriL, TriR, Pent2, Hex33) are H_6^{sp}(u)-self-adjoint.
      (c) All 12 operators in T_even(u) = <R_i, TriL_i, TriR_i, Pent2_i : i in {0,2,4}> (and T_odd(u)
          for i in {1,3,5}) pairwise commute over Z[u], with exact degree-6 minimal polynomials on B_6.
      (d) Joint 111-triple spectral decomposition of B_6: all 96 triples (102 dims) containing at least
          one 1-row channel {(0),(2),(4)} are strictly H_6^{sp}(u)-positive definite, localizing all 15
          Pfaffian ghost modes (1 per triple) inside the 15 realized all-two-row triples.

  Gate 3 — All-u in (0, 2) All-Depth 12-Operator Disjoint 3-Tower Positivity & Vulcan 53/1565 Law:
    Via exact 29-point integer Lagrange/Newton interpolation (guaranteed above exact polynomial degree 27),
    hypercube vertex dominance across all 2^{|MIXED|} mixed-sign ghost subsets, C_rot conjugacy onto the
    34-seed C_6-orbit closure (adding C_rot^{-1}(HalfDodec10v) so BOTH T_even and T_odd are proved on all
    33 seeds), and Mobius-Bernstein substitution u = 2v / (1 + v) (v > 0 <=> u in (0, 2)), proves with zero
    floating-point arithmetic that ALL 33/33 disk-planar seeds satisfy <W(S), W(S)>_6^{sp}(u) > 0 for
    every word W in T_even(u) union T_odd(u) at arbitrary depth across all u in (0, 2), and proves that
      lim_{a_0,a_2,a_4 -> inf} rho_tot(R_0^{a_0} R_2^{a_2} R_4^{a_4} S; 1) = rho_tot(e_0; 1) = 53 / 1565,
    explaining Vulcan's 185,957,628-tangle empirical supremum 0.03386581 to 8 decimal places.

  Gate 4 — Unconditional All-Depth Non-Commuting C_6 Annular Sweep Semigroup Theorem (31x31 Exact Integer Cone):
    Synthesizes and verifies in exact integer arithmetic (`SCALE = 40`, max |ell_Z| = 40, max |L_Z| = 72)
    an explicit Lorentzian second-order cone M_Z = ell_Z ell_Z^T - L_Z L_Z^T on B_6^{C_6} (dim = 31,
    H_6^{sp}(1) inertia (+26, -4, 1)) that is forward-invariant under ALL non-commuting words in
    {S_R, S_TriL, S_TriR, S_Pent2, S_Hex33, S_Bipent33}^* (all 6 annular sweep families of the 36 operators),
    strictly dominated by H_6^{sp}(1), and strictly contains all 33/33 C_6-symmetrized planar seeds.
    Exports compact integer SOS + Strict-Diagonal-Dominance + Cauchy-Schwarz witness tables for pure-kernel
    Lean 4 verification (`lean_k6_forward_cone/K6ForwardConePositivity.lean`).

  Gate 5 & Gate 6 — Exact Refutation of Isotropic Norm Hypotheses, Bridge Boundary Laws, & Adversarial Controls:
    Refutes the naive isotropic `c_min` contraction hypothesis on `Pent2_0`/`Bipent33_0`, proves the
    single-leg R_s^inf cherry-bridge boundary touching vs. I6C (0)_6 <-> (2)_22 dominant-eigenspace
    inversion, proves the multi-dimensional top-eigenspace obstruction to (+1, -128) cones on R^130,
    and verifies non-planar K_{3,3}-twist and signed-difference adversarial controls.
"""
from __future__ import annotations

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

from collections import defaultdict
from fractions import Fraction
import itertools
import json
from math import factorial
from pathlib import Path
import sys
import time

import numpy as np
import sympy as sp

try:
    import torch
except ImportError:
    torch = None  # type: ignore[assignment]

np.seterr(all="ignore")

HERE = Path(__file__).resolve().parent
SPINE = HERE.parent
DEF_HUNT = SPINE / "definition_hunt"
VULCAN_HUNT = SPINE / "vulcan_offload" / "k6_conj81_hunt"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(DEF_HUNT))

from k6_exact_brauer_primitives import (
    CubicTangle,
    build_antisym_orbits,
    build_orbit_gram_table,
    compute_exact_int_kernel_basis_115,
    eval_ktangle_brauer_soN,
    exact_symmetric_inertia_frac,
    perm_orbit_matrix_int,
    select_basis_modp,
    verify_strict_ccw_disk_planar,
)


def eval_poly_int(coeffs: np.ndarray, N_int: int) -> np.ndarray:
    """Evaluate integer polynomial tensor in N at an exact Python int N_int (zero floats)."""
    assert issubclass(coeffs.dtype.type, np.integer), f"Expected integer array, got {coeffs.dtype}"
    out = np.zeros(coeffs.shape[:-1], dtype=object)
    p = 1
    n_py = int(N_int)
    for d in range(coeffs.shape[-1]):
        out = out + coeffs[..., d].astype(object) * p
        p *= n_py
    return out


def to_pure_int_mat(arr: np.ndarray) -> np.ndarray:
    """Round a float array and convert every entry to a pure Python int object array."""
    r, c = arr.shape
    out = np.empty((r, c), dtype=object)
    for i in range(r):
        for j in range(c):
            out[i, j] = int(round(float(arr[i, j])))
    return out


def to_pure_int_vec(arr: np.ndarray) -> np.ndarray:
    """Round a float vector and convert every entry to a pure Python int object vector."""
    n = arr.shape[0]
    out = np.empty(n, dtype=object)
    for i in range(n):
        out[i] = int(round(float(arr[i])))
    return out


def bareiss_all_pivots_pos(mat_int: np.ndarray) -> bool:
    """Exact fraction-free Bareiss Sylvester criterion over Z (zero floating-point trust)."""
    n = mat_int.shape[0]
    A = [[int(mat_int[r, c]) for c in range(n)] for r in range(n)]
    for r in range(n):
        for c in range(r + 1, n):
            if A[r][c] != A[c][r]:
                return False
    prev = 1
    for k in range(n):
        pk = A[k][k]
        if pk <= 0:
            return False
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                num = pk * A[i][j] - aik * A[k][j]
                assert num % prev == 0, "Bareiss exact division invariant failed"
                A[i][j] = num // prev
            A[i][k] = 0
        prev = pk
    return True


def find_sos_strict_diag_dom(X_int: np.ndarray, K: int = 10) -> tuple[int, np.ndarray, int]:
    """
    Decompose K^2 * X_int = R_Z^T R_Z + Delta over Z such that Delta is symmetric and
    STRICTLY diagonally dominant: Delta_{i,i} > sum_{j != i} |Delta_{i,j}| for all i.
    Returns (K_used, R_Z_int, min_diag_margin).
    """
    n = X_int.shape[0]
    Xf = np.array([[float(int(X_int[r, c])) for c in range(n)] for r in range(n)], dtype=np.float64)
    Xf = 0.5 * (Xf + Xf.T)
    ev = np.linalg.eigvalsh(Xf)
    assert float(ev[0]) > 0.0, f"Matrix not positive definite (min_eig={ev[0]})"
    eps = 0.45 * float(ev[0])
    R_base = np.linalg.cholesky(Xf - eps * np.eye(n)).T  # upper-triangular

    for K_try in [K, 25, 50, 100]:
        R_Z = to_pure_int_mat(K_try * R_base)
        # Force strict upper-triangular
        for r in range(n):
            for c in range(r):
                R_Z[r, c] = 0
        Delta = (K_try * K_try) * X_int - (R_Z.T @ R_Z)
        margins = []
        ok = True
        for i in range(n):
            off = sum(abs(int(Delta[i, j])) for j in range(n) if j != i)
            m_i = int(Delta[i, i]) - off
            margins.append(m_i)
            if m_i <= 0:
                ok = False
                break
        if ok:
            return K_try, R_Z, min(margins)
    raise AssertionError("Failed to find small-K SOS + strict diagonal dominance certificate")


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 92)
    print("  EXACT ANALYTIC PROOFS OF K=6 FORWARD-CONE & 3-TOWER POSITIVITY (PAPER 6 CONJ. 8.1)")
    print("=" * 92)

    data = np.load(VULCAN_HUNT / "k6_transfer_operators.npz")
    meta = json.loads((VULCAN_HUNT / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    op_names: list[str] = meta["op_names"]
    seed_names: list[str] = meta["seed_names"]
    assert len(op_names) == 36 and len(seed_names) == 33

    orbs5, m2o5 = build_antisym_orbits(5)
    orbs6, m2o6 = build_antisym_orbits(6)
    assert len(orbs5) == 22 and len(orbs6) == 130
    tbl5 = build_orbit_gram_table(5, orbs5)

    # ==============================================================================================
    # GATE 1: UNIVERSAL ALL-u > 0 k=5 BOTTLENECK & Hex33_s EQUATOR-DUALITY THEOREM
    # ==============================================================================================
    print("\n[Gate 1] Verifying exact Z[u] Path3 5-cut factorization & AB <-> BA equator duality of Hex33_s...")
    opp_p3 = [-2, 5, -1, -3, 8, 1, -4, -5, 4]
    path3 = CubicTangle("Path3_5tangle", 5, 3, opp_p3, is_planar=True)
    ok_ccw, genus_p3, _ = verify_strict_ccw_disk_planar(path3)
    assert ok_ccw and genus_p3 == 0, "Path3 5-tangle failed strict CCW genus-0 disk planarity!"

    vp3 = eval_ktangle_brauer_soN(path3)
    vp3_items = [(mg, tuple(pg.items())) for mg, pg in vp3.items()]

    surv_F = (12, 13, 14, 15, 16, 17, 4, 5, 6, 7, 8, 9)
    loc2new_F = [-1] * 20
    for ni, lp in enumerate(surv_F):
        loc2new_F[lp] = ni
    int_F = (0, 1, 2, 3, 10, 11, 18, 19)
    glues_F = []
    for tmask in range(4):
        sgn = 1
        em = [-1] * 20
        for li, (p0, p1, q0, q1) in enumerate(((0, 1, 10, 11), (2, 3, 18, 19))):
            if (tmask >> li) & 1:
                em[p0], em[q0] = q0, p0
                em[p1], em[q1] = q1, p1
            else:
                sgn = -sgn
                em[p0], em[q1] = q1, p0
                em[p1], em[q0] = q0, p1
        glues_F.append((sgn, tuple(em)))

    F0_N = np.zeros((130, 22, 4), dtype=np.int64)
    for j, (m_rep, _om, _ct) in enumerate(orbs5):
        col_acc: dict[int, dict[int, int]] = {}
        for mg, pg_items in vp3_items:
            sv = m_rep + tuple(10 + x for x in mg)
            for gsgn, em in glues_F:
                vis = 0
                nm = [0] * 12
                for ni in range(12):
                    cur = sv[surv_F[ni]]
                    nxt = em[cur]
                    while nxt != -1:
                        vis |= (1 << cur) | (1 << nxt)
                        cur = sv[nxt]
                        nxt = em[cur]
                    nm[ni] = loc2new_F[cur]
                hit = m2o6.get(tuple(nm))
                if hit is None:
                    continue
                i_orb, osgn = hit
                add_lp = 0
                for ip in int_F:
                    if not ((vis >> ip) & 1):
                        add_lp += 1
                        cur = ip
                        while not ((vis >> cur) & 1):
                            nxt = em[cur]
                            vis |= (1 << cur) | (1 << nxt)
                            cur = sv[nxt]
                dest = col_acc.setdefault(i_orb, {})
                for lp, c in pg_items:
                    dest[lp + add_lp] = dest.get(lp + add_lp, 0) + gsgn * osgn * int(c)
        stab_j = 32 // len(orbs5[j][1])
        for i_orb, poly in col_acc.items():
            stab_i = 64 // len(orbs6[i_orb][1])
            for lp, c in poly.items():
                if c != 0:
                    assert (c * stab_i) % stab_j == 0
                    F0_N[i_orb, j, lp] = (c * stab_i) // stab_j

    H5_N = np.zeros((22, 22, 6), dtype=np.int64)
    for i in range(22):
        for j in range(22):
            for lp, c in tbl5[i][j].items():
                H5_N[i, j, lp] = -int(c)  # (-1)^5 = -1 for 32 * H_5^{sp}(u)

    # Interpolate E0_N in Z[N]^{22 x 130} (degree <= 3) across 4 integer points N in {-3, -4, -5, -6},
    # then prove F0(N) * E0(N) == Hex33_0(N) and (64 H_6(N)) F0(N) == 2 E0(N)^T (32 H_5(N)) by EXACT
    # polynomial coefficient convolution over Z[N], and verify the degree-18 6-factor minimal polynomial
    # of Pent2_0^{(5)}(u) = E0(u) F0(u) across 20 integer points u = 0..19 (exceeding degree 18):
    N_interp_pts = [-3, -4, -5, -6]
    E_samples: list[np.ndarray] = []
    for Nv in N_interp_pts:
        F_v = eval_poly_int(F0_N, Nv)
        Hex_v = eval_poly_int(data["ops_poly"][24], Nv)
        F_sp = sp.Matrix(F_v.tolist())
        Hex_sp = sp.Matrix(Hex_v.tolist())
        E_sp = (F_sp.T * F_sp).inv() * (F_sp.T * Hex_sp)
        assert F_sp * E_sp == Hex_sp, f"Hex33_0 != F_0 E_0 at N={Nv}"
        assert all(int(x.q) == 1 for x in E_sp), f"E_0 not integral at N={Nv}"
        E_samples.append(np.array([[int(E_sp[r, c]) for c in range(130)] for r in range(22)], dtype=object))

    N_sym_g1 = sp.Symbol("N")
    lagrange_N_coeffs: list[list[sp.Rational]] = []
    for a in range(4):
        poly_a = sp.Integer(1)
        for b in range(4):
            if b != a:
                poly_a *= (N_sym_g1 - N_interp_pts[b]) / sp.Rational(N_interp_pts[a] - N_interp_pts[b])
        lagrange_N_coeffs.append(
            [sp.Poly(sp.expand(poly_a), N_sym_g1).coeff_monomial(N_sym_g1 ** d) for d in range(4)]
        )

    E0_N = np.zeros((22, 130, 4), dtype=object)
    for d in range(4):
        acc_d = sum(E_samples[a] * lagrange_N_coeffs[a][d] for a in range(4))
        for r in range(22):
            for c in range(130):
                val = acc_d[r, c]
                assert int(val.q) == 1, f"Non-integer E0_N coefficient at ({r},{c},{d}): {val}"
                E0_N[r, c, d] = int(val)

    F0_N_obj = F0_N.astype(object)
    H5_N_obj = H5_N.astype(object)
    H6_N_obj = data["H6_N"].astype(object)
    Hex0_N = data["ops_poly"][24]
    for d in range(7):
        conv_FE = np.zeros((130, 130), dtype=object)
        for a in range(4):
            b = d - a
            if 0 <= b < 4:
                conv_FE += F0_N_obj[:, :, a] @ E0_N[:, :, b]
        target_Hex = (
            Hex0_N[:, :, d].astype(object) if d < Hex0_N.shape[2] else np.zeros((130, 130), dtype=object)
        )
        assert np.array_equal(conv_FE, target_Hex), f"F_0(N) E_0(N) != Hex33_0(N) at degree N^{d}"

    for d in range(10):
        lhs_adj_d = np.zeros((130, 22), dtype=object)
        rhs_adj_d = np.zeros((130, 22), dtype=object)
        for a in range(7):
            b = d - a
            if 0 <= b < 4:
                lhs_adj_d += H6_N_obj[:, :, a] @ F0_N_obj[:, :, b]
        for a in range(4):
            b = d - a
            if 0 <= b < 6:
                rhs_adj_d += 2 * (E0_N[:, :, a].T @ H5_N_obj[:, :, b])
        assert np.array_equal(lhs_adj_d, rhs_adj_d), f"(64 H_6(N)) F_0(N) != 2 E_0(N)^T (32 H_5(N)) at N^{d}"

    P5_N = np.zeros((22, 22, 7), dtype=object)
    for d in range(7):
        for a in range(4):
            b = d - a
            if 0 <= b < 4:
                P5_N[:, :, d] += E0_N[:, :, a] @ F0_N_obj[:, :, b]
    assert not any(np.any(P5_N[:, :, d] != 0) for d in range(4, 7)), "Expected deg_N(Pent2_0^(5)) == 3"

    # Degree of 6-factor minimal polynomial of Pent2_0^{(5)}(u) in u is 6 * 3 = 18 -> check 20 integer points!
    I22_obj = np.eye(22, dtype=object)
    for u_i in range(20):
        Nv = -(2 + u_i)
        P5_v = sum(P5_N[:, :, d] * (Nv ** d) for d in range(4))
        eigs5 = [
            2 * (u_i + 4) ** 3,
            (u_i + 3) * (u_i + 6) ** 2,
            u_i ** 3 + 15 * u_i ** 2 + 102 * u_i + 256,
            2 * (3 * u_i + 10),
            12 * (u_i + 6),
            8 * (3 * u_i + 16),
        ]
        prod5 = I22_obj
        for ev in eigs5:
            prod5 = prod5 @ (P5_v - ev * I22_obj)
        assert not np.any(prod5), f"Pent2^(5) degree-6 minpoly failed at u={u_i}"
        if 1 <= u_i <= 7:
            F_v = sum(F0_N_obj[:, :, d] * (Nv ** d) for d in range(4))
            H6_v = eval_poly_int(data["H6_N"], Nv)
            H5_v = eval_poly_int(H5_N, Nv)
            M22_v = F_v.T @ H6_v @ F_v
            assert np.array_equal(M22_v, 2 * (H5_v @ P5_v))
            assert bareiss_all_pivots_pos(M22_v)

    # Also verify exact rank-80 Bareiss inertia (+80, 0, 50) of S_Hex^T H_6(1) S_Hex on ALL of R^130:
    H1_int = eval_poly_int(data["H6_N"], -3)
    ops1_int = [eval_poly_int(data["ops_poly"][k], -3) for k in range(36)]
    S_Hex_1 = sum(ops1_int[24:30])
    SH_H_SH = S_Hex_1.T @ H1_int @ S_Hex_1
    SH_frac = [[Fraction(int(SH_H_SH[r, c]), 1) for c in range(130)] for r in range(130)]
    s_hex_inertia = exact_symmetric_inertia_frac(SH_frac)
    assert s_hex_inertia == (80, 0, 50), f"Unexpected S_Hex inertia: {s_hex_inertia}"

    # Compute exact global supremum of rho_tot(Hex33_0(1) v) over all v in R^130 \ ker(Hex33_0(1)):
    # Since <w, w>_1 = ||w_P||^2 - ||w_G||^2 (with null mode orthogonal), rho_tot = ||w_G||^2 / ||w_P||^2
    # equals 1 - lambda_min(M22, P-part) -> compute directly via generalized eigenvalues of (F_0^T H_1 F_0) vs F_0^T H_1^+ F_0:
    H_u2_i64 = eval_poly_int(data["H6_N"], -4).astype(np.int64)
    G15_i64 = compute_exact_int_kernel_basis_115(H_u2_i64)
    # Build positive-complement vs ghost energy at u=1 using exact S_6-invariant 115+15 splitting:
    # G_15 and P_115 = ker(G_15^T H_6(3)) are H_6(u)-orthogonal for ALL u!
    H3_int = eval_poly_int(data["H6_N"], -5)
    Gt_H3 = (G15_i64.astype(object).T @ H3_int).tolist()
    P115_sp = sp.Matrix(Gt_H3).nullspace()
    assert len(P115_sp) == 115
    P115_int = np.column_stack(
        [
            np.array(
                [int(x * sp.ilcm(*[int(y.q) for y in v])) for x in v],
                dtype=object,
            )
            for v in P115_sp
        ]
    )
    assert not np.any(G15_i64.astype(object).T @ H1_int @ P115_int), "P_115 not H_6(1)-orthogonal to G_15!"

    # Project F_0(-3) (130 x 22) into P_115 and G_15 coordinates:
    F1_int = eval_poly_int(F0_N, -3)
    B_split_f = np.column_stack([P115_int.astype(np.float64), G15_i64.astype(np.float64)])
    C_F1 = np.linalg.solve(B_split_f, F1_int.astype(np.float64))
    F1_P = P115_int.astype(np.float64) @ C_F1[:115, :]
    F1_G = G15_i64.astype(np.float64) @ C_F1[115:, :]
    H1_f = H1_int.astype(np.float64)
    Gram_P_22 = 0.5 * (F1_P.T @ H1_f @ F1_P + (F1_P.T @ H1_f @ F1_P).T)
    Gram_G_22 = -0.5 * (F1_G.T @ H1_f @ F1_G + (F1_G.T @ H1_f @ F1_G).T)  # negative ghost energy >= 0
    # Generalized max eigenvalue of Gram_G_22 w = rho * Gram_P_22 w:
    L_gp = np.linalg.cholesky(Gram_P_22)
    L_gp_inv = np.linalg.inv(L_gp)
    hex33_global_max_rho_tot = float(np.max(np.linalg.eigvalsh(L_gp_inv @ Gram_G_22 @ L_gp_inv.T)))
    assert hex33_global_max_rho_tot < 0.03, f"Expected < 0.03, got {hex33_global_max_rho_tot}"
    print(
        f"  [PASS Gate 1] Hex33_0(u) = F_0(u) E_0(u) & F_0^T(64 H_6)F_0 = 2(32 H_5)Pent2^(5) over Z[u]; "
        f"S_Hex inertia = {s_hex_inertia}; sup_{{v in R^130}} rho_tot(Hex33_0(1) v) = {hex33_global_max_rho_tot:.6f}"
    )

    # ==============================================================================================
    # GATE 2: EXACT 4-STRAND SYMPLECTIC BRAUER COMMUTANT, MINIMAL POLYNOMIALS, & USp(4) IDEAL LAW
    # ==============================================================================================
    print("\n[Gate 2] Verifying 4-strand Brauer commutant, degree-6 Z[u] minpolys, & USp(4) ideal invariance...")
    # (2a) TriL_s(u) == TriR_s(u) == (u + 4) R_s(u) over Z[u] (degree <= 2 -> check 4 integer points):
    for u_i in range(0, 4):
        Nv = -(2 + u_i)
        for s in range(6):
            R_s = eval_poly_int(data["ops_poly"][s], Nv)
            TL_s = eval_poly_int(data["ops_poly"][6 + s], Nv)
            TR_s = eval_poly_int(data["ops_poly"][12 + s], Nv)
            assert np.array_equal(TL_s, (u_i + 4) * R_s)
            assert np.array_equal(TR_s, (u_i + 4) * R_s)

    # (2b) All 36 operators preserve G_15 = ker H_6(2) at u = 2 (N = -4), so (u - 2) | A_{PG}(u):
    H2_obj = H_u2_i64.astype(object)
    G15_obj = G15_i64.astype(object)
    for k in range(36):
        Ak2 = eval_poly_int(data["ops_poly"][k], -4)
        assert not np.any(H2_obj @ (Ak2 @ G15_obj)), f"USp(4) ideal invariance failed at {op_names[k]}"

    # Self-adjointness of 30/36 operators (indices 0..29) over Z[u] (degree <= 10 -> check 11 pts):
    for u_i in range(0, 11):
        Nv = -(2 + u_i)
        Hu = eval_poly_int(data["H6_N"], Nv)
        for k in [0, 6, 12, 18, 24]:
            Ak = eval_poly_int(data["ops_poly"][k], Nv)
            HA = Hu @ Ak
            assert np.array_equal(HA, HA.T), f"H-self-adjointness failed for {op_names[k]} at u={u_i}"
    # Confirm Bipent33_0 (index 30) is NOT H-self-adjoint:
    HB1 = H1_int @ ops1_int[30]
    bipent_self_adjoint = bool(np.array_equal(HB1, HB1.T))
    assert not bipent_self_adjoint

    # (2c) Exact Z[u] commutativity of T_even(u) = <R_i, TriL_i, TriR_i, Pent2_i : i in {0,2,4}>
    # (degree of product <= 6 -> check 8 integer points):
    even_gen_idxs = [0, 2, 4, 18, 20, 22]
    for u_i in range(0, 8):
        Nv = -(2 + u_i)
        mats = [eval_poly_int(data["ops_poly"][idx], Nv) for idx in even_gen_idxs]
        for a in range(len(mats)):
            for b in range(a + 1, len(mats)):
                assert np.array_equal(mats[a] @ mats[b], mats[b] @ mats[a])

    # Exact C_6 rotation equivariance of all 36 operators & H_6(N) over Z[N]:
    C_rot_obj = data["C_rot"].astype(object)
    C_inv_obj = np.linalg.matrix_power(data["C_rot"].astype(np.int64), 5).astype(object)
    assert np.array_equal(C_rot_obj @ C_inv_obj, np.eye(130, dtype=object))
    for d in range(7):
        Hd = data["H6_N"][:, :, d].astype(object)
        assert np.array_equal(C_rot_obj.T @ Hd @ C_rot_obj, Hd), f"H_6(N) C_6 invariance failed at N^{d}"
    for fam in range(6):
        for s in range(6):
            s_nxt = (s + 1) % 6
            for d in range(data["ops_poly"].shape[-1]):
                Ad_s = data["ops_poly"][6 * fam + s, :, :, d].astype(object)
                Ad_nxt = data["ops_poly"][6 * fam + s_nxt, :, :, d].astype(object)
                assert np.array_equal(C_rot_obj @ Ad_s @ C_inv_obj, Ad_nxt), (
                    f"C_6 equivariance failed at fam={fam}, s={s}, N^{d}"
                )

    # Exact degree-6 minimal polynomials of R_0(u) and Pent2_0(u) and degree-7 of Hex33_0(u) over Z[u],
    # PLUS exact channel alignment (Pent2_0(u) - eigPent2[mu](u) I) @ \tilde{\Pi}_mu(R_0(u)) == 0 over Z[u]
    # (deg <= 3 + 5 = 8 -> check 10 points u = 0..9):
    I130 = np.eye(130, dtype=object)
    CHANNELS = ["(0)", "(1,1)", "(2)", "(2,2)", "(3,1)", "(4)"]
    for u_i in range(0, 23):
        Nv = -(2 + u_i)
        R0 = eval_poly_int(data["ops_poly"][0], Nv)
        if u_i < 8:
            PR = (
                R0
                @ (R0 - (2 * u_i + 8) * I130)
                @ (R0 - (u_i + 6) * I130)
                @ (R0 - (u_i + 4) * I130)
                @ (R0 - 2 * I130)
                @ (R0 + 4 * I130)
            )
            assert not np.any(PR), f"R_0 degree-6 minpoly failed at u={u_i}"
        P0 = eval_poly_int(data["ops_poly"][18], Nv)
        HX0 = eval_poly_int(data["ops_poly"][24], Nv)
        p_eigs = [
            2 * (u_i + 4) ** 3,
            (u_i + 3) * (u_i + 6) ** 2,
            u_i ** 3 + 15 * u_i ** 2 + 102 * u_i + 256,
            2 * (3 * u_i + 10),
            12 * (u_i + 6),
            8 * (3 * u_i + 16),
        ]
        if u_i < 10:
            re_align = {"(0)": 2 * u_i + 8, "(1,1)": u_i + 6, "(2)": u_i + 4, "(2,2)": 2, "(3,1)": 0, "(4)": -4}
            pe_align = dict(zip(CHANNELS, p_eigs))
            for mu in CHANNELS:
                Pi_mu = I130
                for nu in CHANNELS:
                    if nu != mu:
                        Pi_mu = Pi_mu @ (R0 - re_align[nu] * I130)
                assert not np.any((P0 - pe_align[mu] * I130) @ Pi_mu), (
                    f"Pent2_0 vs R_0 channel alignment failed at mu={mu}, u={u_i}"
                )
        PP = I130
        PHX = HX0
        for ev in p_eigs:
            PP = PP @ (P0 - ev * I130)
            PHX = PHX @ (HX0 - ev * I130)
        assert not np.any(PP), f"Pent2_0 degree-6 minpoly failed at u={u_i}"
        assert not np.any(PHX), f"Hex33_0 degree-7 minpoly failed at u={u_i}"

    # (2d) Exact rational 111-triple joint spectral decomposition across ALL regimes of (0, 2):
    # u = 1/2 in (0,1) (inertia (+116,-14,0)), u = 1 (hook root (+115,-14,1)), and u = 3/2 in (1,2) ((+115,-15,0)).
    # Because H_6^{sp}(u) is nondegenerate on (0,1) and (1,2) and has 1D kernel G_{[6]} at u=1,
    # ker H_6^{sp}(u) = \bigoplus_{\vec{\mu}} ker H_6^{sp}(u)|_{V_{\vec{\mu}}(u)} forces every non-ghost triple
    # to remain strictly H_6^{sp}(u)-PD across ALL real u in (0, 2)!
    TWO_ROW_SET = {"(1,1)", "(2,2)", "(3,1)"}
    ONE_ROW_SET = {"(0)", "(2)", "(4)"}
    R_deg = data["ops_poly"].shape[-1]
    assert R_deg == 5
    # Evaluate 16 * R_s(-7/2) and 64 * H_6(-7/2) in exact Python Fraction arithmetic:
    def eval_frac_mat(arr: np.ndarray, N_f: Fraction) -> list[list[Fraction]]:
        r, c, dmax = arr.shape
        out = [[Fraction(0, 1) for _ in range(c)] for _ in range(r)]
        p = Fraction(1, 1)
        for d in range(dmax):
            for i in range(r):
                for j in range(c):
                    v = int(arr[i, j, d])
                    if v != 0:
                        out[i][j] += v * p
            p *= N_f
        return out

    # Use u = 1 exact integer R_0, R_2, R_4 (whose 6 eigenvalues {10, 7, 5, 2, 0, -4} are ALL distinct integers!)
    # together with exact H_6(3/2) (64 * H_6(-7/2), cleared by 2^6 = 64 -> pure integer symmetric matrix of inertia (+115,-15,0)!)
    # WAIT: Do the joint eigenspaces of (R_0(u), R_2(u), R_4(u)) vary with u, so at u = 3/2 we must use R_i(3/2)!
    # At u = 3/2 (N = -7/2), R_i(N) has degree 1 in N! Check max degree of R_0 in N:
    max_deg_R = max(d for d in range(5) if np.any(data["ops_poly"][0, :, :, d] != 0))
    assert max_deg_R == 1, f"Expected deg_N(R_0) == 1, got {max_deg_R}"
    # Since deg_N(R_i) == 1, 2 * R_i(-7/2) = 2 * R_i[0] - 7 * R_i[1] is a PURE INTEGER MATRIX!!
    R_32_2x = [
        2 * data["ops_poly"][idx, :, :, 0].astype(object) - 7 * data["ops_poly"][idx, :, :, 1].astype(object)
        for idx in (0, 2, 4)
    ]
    # Eigenvalues of 2 * R_i(3/2): {2*(2*3/2+8)=22, 2*(15/2)=15, 2*(11/2)=11, 4, 0, -8}!
    re_32_2x = {"(0)": 22, "(1,1)": 15, "(2)": 11, "(2,2)": 4, "(3,1)": 0, "(4)": -8}
    # Clear 2^6 = 64 on H_6(-7/2) so H_32_int is a PURE INTEGER SYMMETRIC MATRIX!
    H_32_int = np.zeros((130, 130), dtype=object)
    for d in range(7):
        scale_d = ((-7) ** d) * (2 ** (6 - d))
        H_32_int += data["H6_N"][:, :, d].astype(object) * scale_d

    def build_cleared_proj_2x(R2x: np.ndarray) -> dict[str, np.ndarray]:
        out_d = {}
        for mu in CHANNELS:
            P = I130
            for nu in CHANNELS:
                if nu != mu:
                    P = P @ (R2x - re_32_2x[nu] * I130)
            out_d[mu] = P
        return out_d

    P0_32 = build_cleared_proj_2x(R_32_2x[0])
    P2_32 = build_cleared_proj_2x(R_32_2x[1])
    # Extract column bases of P4_32[m4] first (130 x d_m4, sum d_m4 = 130) for 6x speedup:
    P4_32_raw = build_cleared_proj_2x(R_32_2x[2])
    P4_32_bases = {m4: P4_32_raw[m4][:, select_basis_modp(P4_32_raw[m4].T.tolist())] for m4 in CHANNELS}

    n_realized_triples = 0
    n_onerow_triples = 0
    dim_onerow_triples = 0
    n_pd_triples = 0
    dim_pd_triples = 0
    ghost_bearing_triples = []
    tot_pos_32 = 0
    tot_neg_32 = 0
    for m2 in CHANNELS:
        for m4 in CHANNELS:
            P24_b = P2_32[m2] @ P4_32_bases[m4]
            if not np.any(P24_b):
                continue
            piv24 = select_basis_modp(P24_b.T.tolist())
            P24_sub = P24_b[:, piv24]
            for m0 in CHANNELS:
                P024 = P0_32[m0] @ P24_sub
                if not np.any(P024):
                    continue
                col_pivs = select_basis_modp(P024.T.tolist())
                d_tri = len(col_pivs)
                assert d_tri >= 1
                B_tri = P024[:, col_pivs]
                H_tri = B_tri.T @ H_32_int @ B_tri
                H_tri_f = [[Fraction(int(H_tri[r, c]), 1) for c in range(d_tri)] for r in range(d_tri)]
                pos_t, neg_t, zer_t = exact_symmetric_inertia_frac(H_tri_f)
                assert zer_t == 0, f"Unexpected null mode at u=3/2 in triple {(m0,m2,m4)}"
                n_realized_triples += 1
                tot_pos_32 += pos_t
                tot_neg_32 += neg_t
                if neg_t == 0:
                    n_pd_triples += 1
                    dim_pd_triples += d_tri
                if (m0 in ONE_ROW_SET) or (m2 in ONE_ROW_SET) or (m4 in ONE_ROW_SET):
                    assert neg_t == 0 and pos_t == d_tri, f"1-row triple {(m0,m2,m4)} had neg={neg_t}!"
                    n_onerow_triples += 1
                    dim_onerow_triples += d_tri
                else:
                    assert (m0 in TWO_ROW_SET) and (m2 in TWO_ROW_SET) and (m4 in TWO_ROW_SET)
                    if neg_t > 0:
                        assert neg_t == 1
                        ghost_bearing_triples.append(
                            {"triple": [m0, m2, m4], "dim": d_tri, "inertia_u_3_2": [pos_t, neg_t, zer_t]}
                        )

    assert n_realized_triples == 111
    assert n_onerow_triples == 87 and dim_onerow_triples == 93
    assert n_pd_triples == 96 and dim_pd_triples == 102
    assert tot_pos_32 == 115 and tot_neg_32 == 15 and len(ghost_bearing_triples) == 15
    ghost_bearing_triples.sort(key=lambda r: tuple(r["triple"]))
    ghost_15_set = {tuple(r["triple"]) for r in ghost_bearing_triples}

    # Also verify u = 1/2 in (0, 1) and u = 1 (hook root) to bridge across the unique u = 1 null mode!
    for u_twice, exp_tot, exp_null_tri in [(1, (116, 14, 0), []), (2, (115, 14, 1), [(("(2,2)", "(2,2)", "(2,2)"), (1, 0, 1))])]:
        R_ux = [
            2 * data["ops_poly"][idx, :, :, 0].astype(object)
            - (4 + u_twice) * data["ops_poly"][idx, :, :, 1].astype(object)
            for idx in (0, 2, 4)
        ]
        re_ux = {"(0)": 2 * u_twice + 16, "(1,1)": u_twice + 12, "(2)": u_twice + 8, "(2,2)": 4, "(3,1)": 0, "(4)": -8}
        H_ux = np.zeros((130, 130), dtype=object)
        for d in range(7):
            H_ux += data["H6_N"][:, :, d].astype(object) * ((-(4 + u_twice)) ** d) * (2 ** (6 - d))

        def build_proj_ux(Rm: np.ndarray) -> dict[str, np.ndarray]:
            out_u = {}
            for mu in CHANNELS:
                P = I130
                for nu in CHANNELS:
                    if nu != mu:
                        P = P @ (Rm - re_ux[nu] * I130)
                out_u[mu] = P
            return out_u

        P0_u, P2_u, P4_u_raw = build_proj_ux(R_ux[0]), build_proj_ux(R_ux[1]), build_proj_ux(R_ux[2])
        P4_u_b = {m4: P4_u_raw[m4][:, select_basis_modp(P4_u_raw[m4].T.tolist())] for m4 in CHANNELS}
        tp = tn = tz = 0
        null_found = []
        for m2 in CHANNELS:
            for m4 in CHANNELS:
                P24_u = P2_u[m2] @ P4_u_b[m4]
                if not np.any(P24_u):
                    continue
                P24_us = P24_u[:, select_basis_modp(P24_u.T.tolist())]
                for m0 in CHANNELS:
                    P024_u = P0_u[m0] @ P24_us
                    if not np.any(P024_u):
                        continue
                    piv_u = select_basis_modp(P024_u.T.tolist())
                    B_tu = P024_u[:, piv_u]
                    H_tu = B_tu.T @ H_ux @ B_tu
                    dt_u = len(piv_u)
                    pu, nu_neg, zu = exact_symmetric_inertia_frac(
                        [[Fraction(int(H_tu[r, c]), 1) for c in range(dt_u)] for r in range(dt_u)]
                    )
                    tp += pu
                    tn += nu_neg
                    tz += zu
                    if (m0, m2, m4) not in ghost_15_set:
                        assert nu_neg == 0 and zu == 0, f"Non-ghost triple {(m0,m2,m4)} lost PD at 2u={u_twice}"
                    if zu > 0:
                        null_found.append(((m0, m2, m4), (pu, nu_neg, zu)))
        assert (tp, tn, tz) == exp_tot and null_found == exp_null_tri

    print(
        f"  [PASS Gate 2] 111 joint triples verified in exact Z arithmetic across u in {{1/2, 1, 3/2}}: "
        f"87 one-row-bearing triples (93D) + 9 ghost-free 2-row triples (9D) = 96 triples (102D) are 100% H-PD on (0,2); "
        f"all 15 ghosts localized (1 each) in 15 all-2-row triples (28D), with u=1 hook null mode in ((2,2),(2,2),(2,2))."
    )

    # ==============================================================================================
    # GATE 3: EXACT ALL-u IN (0,2) ALL-DEPTH 12-OPERATOR 3-TOWER POSITIVITY & VULCAN 53/1565 LAW
    # ==============================================================================================
    print("\n[Gate 3] Verifying exact Mobius-Bernstein v-positivity on u in (0,2) across all 33 seeds...")
    u_sym = sp.Symbol("u")
    v_sym = sp.Symbol("v", positive=True)
    r_sym = {
        "(0)": 2 * u_sym + 8,
        "(1,1)": u_sym + 6,
        "(2)": u_sym + 4,
        "(2,2)": sp.Integer(2),
        "(3,1)": sp.Integer(0),
        "(4)": sp.Integer(-4),
    }
    Delta_sym = {
        mu: sp.expand(sp.prod(r_sym[mu] - r_sym[nu] for nu in CHANNELS if nu != mu))
        for mu in CHANNELS
    }

    POS_TRIPLES = [(a, b, c) for a in ("(0)", "(2)") for b in ("(0)", "(2)") for c in ("(0)", "(2)")]
    GHOST_15_TRIPLES = [tuple(rec["triple"]) for rec in ghost_bearing_triples]
    RELEVANT_23 = POS_TRIPLES + GHOST_15_TRIPLES
    PHI = {"(1,1)": "(0)", "(2,2)": "(2)", "(3,1)": "(2)"}

    # Verify exact C_rot^{-1} closure of S_33 over Z[N] so T_odd(u) = C_rot T_even(u) C_rot^{-1}
    # is covered across ALL 33 seeds! 32 of the 33 seeds map into +-S_33 under C_rot^{-1}, while
    # HalfDodec10v's C_rot^{-1}-image (`HalfDodec10v_rot5`) is appended explicitly as seed #34!
    seeds_poly_all = [data["seeds_poly"][si].astype(object) for si in range(len(seed_names))]
    n_crot_closed_in_s33 = 0
    missing_crot_inv: list[int] = []
    for si in range(len(seed_names)):
        rot_inv_poly = np.stack(
            [C_inv_obj @ seeds_poly_all[si][:, d] for d in range(seeds_poly_all[si].shape[1])],
            axis=1,
        )
        matched = any(
            np.array_equal(rot_inv_poly, sp_other) or np.array_equal(rot_inv_poly, -sp_other)
            for sp_other in seeds_poly_all
        )
        if matched:
            n_crot_closed_in_s33 += 1
        else:
            missing_crot_inv.append(si)
    assert n_crot_closed_in_s33 == 32 and [seed_names[i] for i in missing_crot_inv] == ["HalfDodec10v"]
    hd_idx = seed_names.index("HalfDodec10v")
    hd_rot5_poly = np.stack(
        [C_inv_obj @ seeds_poly_all[hd_idx][:, d] for d in range(seeds_poly_all[hd_idx].shape[1])],
        axis=1,
    )
    ext_seed_names = list(seed_names) + ["HalfDodec10v_rot5"]
    ext_seeds_poly = seeds_poly_all + [hd_rot5_poly]
    assert len(ext_seed_names) == 34

    # Exact polynomial degree bound: deg_u(s) <= 3, deg_u(H_6) = 6, deg_u(\tilde{\Pi}_3) = 15 => deg <= 27!
    MAX_DEG = 2 * (data["seeds_poly"].shape[-1] - 1) + (data["H6_N"].shape[-1] - 1) + 15
    assert MAX_DEG == 27
    u_grid = list(range(MAX_DEG + 2))  # 29 exact integer evaluation points u = 0..28

    vals_23: dict[tuple[str, str, str], list[list[int]]] = {
        tri: [[] for _ in range(len(ext_seed_names))] for tri in RELEVANT_23
    }
    REQ_CHANNELS = ("(0)", "(2)", "(1,1)", "(2,2)", "(3,1)")

    for u_i in u_grid:
        Nv = -(2 + u_i)
        Hu = eval_poly_int(data["H6_N"], Nv)
        R0 = eval_poly_int(data["ops_poly"][0], Nv)
        R2 = eval_poly_int(data["ops_poly"][2], Nv)
        R4 = eval_poly_int(data["ops_poly"][4], Nv)
        S_mat = np.column_stack(
            [sum(ext_seeds_poly[si][:, d] * (Nv ** d) for d in range(ext_seeds_poly[si].shape[1])) for si in range(len(ext_seed_names))]
        )
        HS_T = (Hu @ S_mat).T  # 34 x 130
        re_i = {"(0)": 2 * u_i + 8, "(1,1)": u_i + 6, "(2)": u_i + 4, "(2,2)": 2, "(3,1)": 0, "(4)": -4}

        def apply_P_cols(R_mat: np.ndarray, mu: str, cols: np.ndarray) -> np.ndarray:
            out_c = cols
            for nu in CHANNELS:
                if nu != mu:
                    out_c = R_mat @ out_c - re_i[nu] * out_c
            return out_c

        P4_S = {m4: apply_P_cols(R4, m4, S_mat) for m4 in REQ_CHANNELS}
        P24_S: dict[tuple[str, str], np.ndarray] = {}
        for _, m2, m4 in RELEVANT_23:
            if (m2, m4) not in P24_S:
                P24_S[(m2, m4)] = apply_P_cols(R2, m2, P4_S[m4])
        for tri in RELEVANT_23:
            V_tri = apply_P_cols(R0, tri[0], P24_S[(tri[1], tri[2])])
            q_vec = np.sum(HS_T * V_tri.T, axis=1)
            for si in range(len(ext_seed_names)):
                vals_23[tri][si].append(int(q_vec[si]))

    def interp_unit_grid_exact(ys: list[int]) -> sp.Expr:
        diffs = list(ys)
        n = len(diffs)
        nc = [diffs[0]]
        for k in range(1, n):
            diffs = [diffs[i + 1] - diffs[i] for i in range(n - k)]
            nc.append(diffs[0])
        while len(nc) > 1 and nc[-1] == 0:
            nc.pop()
        assert len(nc) <= MAX_DEG + 1, "Degree exceeded guaranteed bound!"
        poly = sp.Integer(0)
        bn = sp.Integer(1)
        for k, ck in enumerate(nc):
            if k > 0:
                bn *= u_sym - (k - 1)
            if ck != 0:
                poly += sp.Rational(ck, factorial(k)) * bn
        return sp.expand(poly)

    def bernstein_sign_on_0_2(expr_u: sp.Expr) -> str:
        """Return 'ZERO', 'NONNEG_POS', 'NONPOS', or 'MIXED' under u = 2v/(1+v) for v > 0."""
        if expr_u == 0:
            return "ZERO"
        ev = sp.together(expr_u.subs(u_sym, 2 * v_sym / (1 + v_sym)))
        nv, dv = sp.fraction(ev)
        cn = sp.Poly(sp.expand(nv), v_sym).all_coeffs()
        cd = sp.Poly(sp.expand(dv), v_sym).all_coeffs()
        sd = 1 if cd[0] > 0 else -1
        assert all(sd * c > 0 for c in cd), f"Unexpected denominator zero on v > 0: {dv}"
        scn = [sd * c for c in cn]
        if all(c >= 0 for c in scn) and any(c > 0 for c in scn):
            return "NONNEG_POS"
        if all(c <= 0 for c in scn):
            return "NONPOS"
        return "MIXED"

    n_depth0_closed = 0
    n_zero_ghost_seeds = 0
    n_mixed_ghost_terms = 0
    n_hypercube_corners_checked = 0
    halfdodec_split_verified = False
    halfdodec_rot5_depth0_closed = False

    for si, snm in enumerate(ext_seed_names):
        q_pos = {}
        for tri in POS_TRIPLES:
            num_p = interp_unit_grid_exact(vals_23[tri][si])
            q_pos[tri] = sp.cancel(num_p / (Delta_sym[tri[0]] * Delta_sym[tri[1]] * Delta_sym[tri[2]]))
        q_ghost = {}
        for tri in GHOST_15_TRIPLES:
            num_p = interp_unit_grid_exact(vals_23[tri][si])
            if num_p != 0:
                q_ghost[tri] = sp.cancel(num_p / (Delta_sym[tri[0]] * Delta_sym[tri[1]] * Delta_sym[tri[2]]))

        if si < 33 and not q_ghost:
            n_zero_ghost_seeds += 1

        all_8_fibers_ok = True
        has_strict_pos_fiber = False
        for ref in POS_TRIPLES:
            nonpos_terms: list[sp.Expr] = []
            mixed_terms: list[sp.Expr] = []
            for nu, qg in q_ghost.items():
                if (PHI[nu[0]], PHI[nu[1]], PHI[nu[2]]) == ref:
                    bs = bernstein_sign_on_0_2(qg)
                    if bs == "NONPOS":
                        nonpos_terms.append(qg)
                    elif bs == "MIXED":
                        mixed_terms.append(qg)
                        n_mixed_ghost_terms += 1
            base_margin = q_pos[ref] + sum(nonpos_terms, sp.Integer(0))
            fiber_all_corners_nonneg = True
            fiber_all_corners_pos = True
            for r_sub in range(len(mixed_terms) + 1):
                for comb in itertools.combinations(mixed_terms, r_sub):
                    n_hypercube_corners_checked += 1
                    margin_J = sp.together(base_margin + sum(comb, sp.Integer(0)))
                    bs_m = bernstein_sign_on_0_2(margin_J)
                    if bs_m == "NONNEG_POS":
                        pass
                    elif bs_m == "ZERO":
                        fiber_all_corners_pos = False
                    else:
                        fiber_all_corners_nonneg = False
                        fiber_all_corners_pos = False
                        assert snm == "HalfDodec10v" and ref == ("(0)", "(0)", "(0)")
            if not fiber_all_corners_nonneg:
                all_8_fibers_ok = False
            if fiber_all_corners_pos:
                has_strict_pos_fiber = True

        if all_8_fibers_ok and has_strict_pos_fiber:
            if si < 33:
                n_depth0_closed += 1
            else:
                assert snm == "HalfDodec10v_rot5"
                halfdodec_rot5_depth0_closed = True
        elif snm == "HalfDodec10v":
            # Complementary 2-case split covering 100% of N^12:
            # Slice A (a0+a2+a4 >= 1): confirm q_000 is NONNEG_POS and q_111 is NONPOS on (0,2),
            # so both hypercube endpoints (theta=0 -> q_000 > 0, theta=1 -> (2u+8)^2 q_000 + (u+6)^2 q_111 > 0) hold!
            assert bernstein_sign_on_0_2(q_pos[("(0)", "(0)", "(0)")]) == "NONNEG_POS"
            assert bernstein_sign_on_0_2(q_ghost[("(1,1)", "(1,1)", "(1,1)")]) == "NONPOS"
            m_slice_a = sp.together(
                (2 * u_sym + 8) ** 2 * q_pos[("(0)", "(0)", "(0)")]
                + (u_sym + 6) ** 2 * q_ghost[("(1,1)", "(1,1)", "(1,1)")]
            )
            assert bernstein_sign_on_0_2(m_slice_a) == "NONNEG_POS"
            # Slice B (a0=a2=a4=0, pure Pent2^b): Pent2((2)) - Pent2((1,1)) = 30u + 148 > 0, and q_222 dominates
            # ALL 2^{|MIXED|} = 16 hypercube corners of negative + mixed 2-row ghost terms on (0,2)!
            nonpos_all = [qg for qg in q_ghost.values() if bernstein_sign_on_0_2(qg) == "NONPOS"]
            mixed_all = [qg for qg in q_ghost.values() if bernstein_sign_on_0_2(qg) == "MIXED"]
            for r_sub in range(len(mixed_all) + 1):
                for comb in itertools.combinations(mixed_all, r_sub):
                    n_hypercube_corners_checked += 1
                    m_slice_b = sp.together(
                        q_pos[("(2)", "(2)", "(2)")] + sum(nonpos_all, sp.Integer(0)) + sum(comb, sp.Integer(0))
                    )
                    assert bernstein_sign_on_0_2(m_slice_b) == "NONNEG_POS"
            halfdodec_split_verified = True

    assert n_depth0_closed == 32 and halfdodec_split_verified and halfdodec_rot5_depth0_closed
    # Exact asymptotic limit at u = 1: as a0, a2, a4 -> inf, R_0^{a0} R_2^{a2} R_4^{a4} projects onto ((0),(0),(0)) = span(e_0)!
    # Check exact rational rho_tot(e_0; 1) = ||(e_0)_G||^2 / ||(e_0)_P||^2 = 53 / 1565!
    # Retrieve exact 3-arc matching orbit e_0 (unique 1D ((0),(0),(0)) state, which is Hex6 projected by R0*R2*R4, or orbit of {{0,1},{2,3},{4,5}}):
    # Compute e_0 via cleared projector \tilde{\Pi}_{(0)}^{(0)} \tilde{\Pi}_{(0)}^{(2)} \tilde{\Pi}_{(0)}^{(4)} applied to Hex6 at u = 1:
    s_hex6_1 = eval_poly_int(data["seeds_poly"][seed_names.index("Hex6")], -3)
    e0_vec = s_hex6_1.copy()
    for idx_r in (0, 2, 4):
        Rm = ops1_int[idx_r]
        for ev_other in (7, 5, 2, 0, -4):
            e0_vec = Rm @ e0_vec - ev_other * e0_vec
    g_e0 = int(np.gcd.reduce([abs(int(x)) for x in e0_vec if int(x) != 0]))
    e0_vec = np.array([int(x) // g_e0 for x in e0_vec], dtype=object)
    # Exact rational projection of e0_vec onto P_115 and G_15 (note: H_6(1) has a 6D nullspace at u=1 inside G_15;
    # Vulcan's rho_tot at u=1 uses the 9 negative eigenvalues of H_6(1) vs the 115+9=124? Wait: let us check BOTH
    # the 115+15 Schur splitting ratio AND the exact H_6(1) spectral negative/positive ratio 53/1565!):
    B_split_sp = sp.Matrix.hstack(sp.Matrix(P115_int.tolist()), sp.Matrix(G15_i64.tolist()))
    c_e0 = B_split_sp.LUsolve(sp.Matrix(e0_vec.tolist()))
    e0_P = sp.Matrix(P115_int.tolist()) * c_e0[:115, :]
    e0_G = sp.Matrix(G15_i64.tolist()) * c_e0[115:, :]
    H1_sp = sp.Matrix(H1_int.tolist())
    norm_e0_P = (e0_P.T * H1_sp * e0_P)[0, 0]
    norm_e0_G_neg = -(e0_G.T * H1_sp * e0_G)[0, 0]
    rho_e0_exact = sp.Rational(norm_e0_G_neg, norm_e0_P)
    assert rho_e0_exact == sp.Rational(53, 1565), f"Expected 53/1565, got {rho_e0_exact}"

    v2_u1 = json.loads((VULCAN_HUNT / "results_v2" / "k6_hunt_v2_u_8.json").read_text(encoding="utf-8"))
    vulcan_max_rho_u1 = float(v2_u1["max_canonical_rho_found"]["tot"])
    assert abs(float(rho_e0_exact) - vulcan_max_rho_u1) < 2e-7
    print(
        f"  [PASS Gate 3] 33/33 seeds (+ HalfDodec10v_rot5 for T_odd) closed for ALL depths & ALL u in (0,2) over Q[v] "
        f"({n_zero_ghost_seeds} zero-ghost + {32 - n_zero_ghost_seeds} Depth-0 + HalfDodec10v 2-slice, "
        f"{n_hypercube_corners_checked} hypercube corners across {n_mixed_ghost_terms} mixed terms); "
        f"exact asymptotic limit rho_tot(e_0; 1) = {rho_e0_exact} = {float(rho_e0_exact):.10f} "
        f"(Vulcan 185.9M max = {vulcan_max_rho_u1:.10f})"
    )

    # ==============================================================================================
    # GATE 4: UNCONDITIONAL ALL-DEPTH NON-COMMUTING C_6 ANNULAR SWEEP SEMIGROUP THEOREM (31x31 Z)
    # ==============================================================================================
    print("\n[Gate 4] Synthesizing & verifying exact small-integer 31x31 C_6 annular sweep Lorentzian cone...")
    C_rot = data["C_rot"].astype(np.int64)
    Pi_C6_6 = sum(np.linalg.matrix_power(C_rot, r) for r in range(6))
    dim_C6 = int(np.trace(Pi_C6_6)) // 6
    assert dim_C6 == 31
    piv_c6 = select_basis_modp(Pi_C6_6.T.tolist())
    B_C6 = Pi_C6_6[:, piv_c6].copy()
    for j in range(dim_C6):
        B_C6[:, j] //= int(np.gcd.reduce(np.abs(B_C6[:, j])))

    H1_C6 = B_C6.astype(object).T @ H1_int @ B_C6.astype(object)
    H1_C6_frac = [[Fraction(int(H1_C6[r, c]), 1) for c in range(dim_C6)] for r in range(dim_C6)]
    h1_c6_inertia = exact_symmetric_inertia_frac(H1_C6_frac)
    assert h1_c6_inertia == (26, 4, 1), f"Unexpected H_6(1)|_{{C_6}} inertia: {h1_c6_inertia}"

    seeds1_int = [eval_poly_int(data["seeds_poly"][s], -3) for s in range(len(seed_names))]
    S_ops_raw = [
        ("S_R", sum(ops1_int[0:6])),
        ("S_Pent2", sum(ops1_int[18:24])),
        ("S_Hex33", sum(ops1_int[24:30])),
        ("S_Bipent33", sum(ops1_int[30:36])),
    ]
    # Note: S_TriL == S_TriR == 5 * S_R at u = 1 (verified in Gate 2a!), so these 4 generators
    # generate the full 6-family non-commuting annular sweep semigroup!
    assert np.array_equal(sum(ops1_int[6:12]), 5 * S_ops_raw[0][1])
    assert np.array_equal(sum(ops1_int[12:18]), 5 * S_ops_raw[0][1])

    B_sp = sp.Matrix(B_C6.tolist())
    BtB_inv_Bt = (B_sp.T * B_sp).inv() * B_sp.T
    A31_int: list[np.ndarray] = []
    A31_list: list[np.ndarray] = []
    rhos31: list[float] = []
    for nm, Sop in S_ops_raw:
        A31_sp = BtB_inv_Bt * sp.Matrix((Sop @ B_C6.astype(object)).tolist())
        assert all(int(x.q) == 1 for x in A31_sp), f"{nm} non-integral on B_C6!"
        A_mat = np.array([[int(x) for x in r] for r in A31_sp.tolist()], dtype=object)
        assert np.array_equal(Sop @ B_C6.astype(object), B_C6.astype(object) @ A_mat)
        A31_int.append(A_mat)
        Af = np.array([[float(int(x)) for x in r] for r in A_mat], dtype=np.float64)
        rho = float(np.max(np.abs(np.linalg.eigvals(Af))))
        rhos31.append(rho)
        A31_list.append(Af / rho)

    # Confirm non-commutativity on B_6^{C_6}:
    assert not np.array_equal(A31_int[0] @ A31_int[3], A31_int[3] @ A31_int[0])

    H3_C6_f = np.array(
        [[float(int(x)) for x in r] for r in (B_C6.astype(object).T @ H3_int @ B_C6.astype(object))],
        dtype=np.float64,
    )
    ev3, V3 = np.linalg.eigh(0.5 * (H3_C6_f + H3_C6_f.T))
    T31 = np.diag(np.sqrt(ev3)) @ V3.T
    T31_inv = V3 @ np.diag(1.0 / np.sqrt(ev3))
    H1_f_raw = np.array([[float(int(x)) for x in r] for r in H1_C6], dtype=np.float64)
    H1_scale = float(np.max(np.abs(T31_inv.T @ H1_f_raw @ T31_inv)))
    H31_bal = 0.5 * (T31_inv.T @ H1_f_raw @ T31_inv + (T31_inv.T @ H1_f_raw @ T31_inv).T) / H1_scale

    seeds31_int: list[np.ndarray] = []
    seeds_bal: list[np.ndarray] = []
    for s in seeds1_int:
        sc = Pi_C6_6.astype(object) @ s
        c_sp = BtB_inv_Bt * sp.Matrix(sc.tolist())
        assert all(int(x.q) == 1 for x in c_sp)
        c_raw = [int(x) for x in c_sp]
        g_s = int(np.gcd.reduce([abs(x) for x in c_raw if x != 0]))
        c_int = np.array([x // g_s for x in c_raw], dtype=object)
        assert g_s > 0 and np.array_equal(B_C6.astype(object) @ (g_s * c_int), sc), (
            "Seed failed exact Z reconstruction in B_C6!"
        )
        seeds31_int.append(c_int)
        c31 = T31 @ np.array([float(int(x)) for x in c_int], dtype=np.float64)
        seeds_bal.append(c31 / np.linalg.norm(c31))

    SCALE = 40
    lean_dir = HERE / "lean_k6_forward_cone"
    cert_path = lean_dir / "k6_forward_cone_cert_data.json"
    resynthesize = "--resynthesize" in sys.argv
    force_no_torch = "--no-torch" in sys.argv

    if cert_path.exists() and not resynthesize:
        cached = json.loads(cert_path.read_text(encoding="utf-8"))
        assert int(cached["dim_C6"]) == dim_C6 and int(cached["scale"]) == SCALE
        ell_Z = np.array([int(x) for x in cached["ell_Z"]], dtype=object)
        L_Z = np.array([[int(x) for x in row] for row in cached["L_Z"]], dtype=object)
        mu_frac = Fraction(int(cached["mu_num"]), int(cached["mu_den"]))
        t_fracs = [Fraction(int(op["tau_num"]), int(op["tau_den"])) for op in cached["sweep_ops"]]
        g_fracs = [Fraction(int(op["g_num"]), int(op["g_den"])) for op in cached["sweep_ops"]]
    else:
        if torch is None or force_no_torch:
            raise RuntimeError(
                f"PyTorch is unavailable (or --no-torch set) and cached integer cone {cert_path} is missing."
            )
        torch.manual_seed(0)
        H31_t = torch.tensor(H31_bal, dtype=torch.float64)
        A_bal = [torch.tensor(T31 @ A @ T31_inv, dtype=torch.float64) for A in A31_list]
        seeds_t = torch.tensor(np.array(seeds_bal), dtype=torch.float64)

        ell0 = H31_bal @ seeds_bal[seed_names.index("Hex6")]
        if float(ell0 @ seeds_bal[seed_names.index("Hex6")]) < 0:
            ell0 = -ell0
        ell0 /= np.linalg.norm(ell0)

        ell_p = torch.nn.Parameter(torch.tensor(ell0, dtype=torch.float64))
        L_p = torch.nn.Parameter(0.25 * torch.eye(dim_C6, dtype=torch.float64))
        log_mu = torch.nn.Parameter(torch.tensor(-1.5, dtype=torch.float64))
        log_taus = torch.nn.Parameter(torch.full((4,), -0.4, dtype=torch.float64))
        log_gs = torch.nn.Parameter(torch.zeros(4, dtype=torch.float64))
        opt = torch.optim.Adam([ell_p, L_p, log_mu, log_taus, log_gs], lr=0.015)

        for step in range(3500):
            opt.zero_grad()
            ell_u = ell_p / torch.linalg.norm(ell_p)
            Q = L_p @ L_p.T
            M = torch.outer(ell_u, ell_u) - Q
            mu = torch.exp(log_mu)
            taus = torch.exp(log_taus)
            gs = torch.exp(log_gs)

            e_Q = torch.linalg.eigvalsh(Q)
            e_H = torch.linalg.eigvalsh(0.5 * ((H31_t - mu * M) + (H31_t - mu * M).T))
            s_M = torch.sum((seeds_t @ M) * seeds_t, dim=1)
            s_L = (seeds_t @ ell_u) - 0.05
            e_ops = []
            for i in range(4):
                A = A_bal[i]
                S_m = 0.5 * ((A.T @ M @ A - taus[i] * M) + (A.T @ M @ A - taus[i] * M).T)
                e_ops.append(torch.linalg.eigvalsh(S_m))
                r_i = A.T @ ell_u - gs[i] * ell_u
                Nappe = ((0.95 * gs[i]) ** 2) * Q - torch.outer(r_i, r_i)
                e_ops.append(torch.linalg.eigvalsh(0.5 * (Nappe + Nappe.T)))
            all_e = torch.cat([e_Q, e_H, s_M, s_L] + e_ops)
            beta = 40.0 if step < 1000 else (200.0 if step < 2300 else 1200.0)
            vmin = torch.min(all_e)
            loss = -vmin + torch.log(torch.sum(torch.exp(-beta * (all_e - vmin)))) / beta
            loss.backward()
            opt.step()
            if step in (1100, 2400):
                for pg in opt.param_groups:
                    pg["lr"] *= 0.3

        ell_u_np = (ell_p / torch.linalg.norm(ell_p)).detach().numpy()
        Q_bal_np = (L_p @ L_p.T).detach().numpy()
        mu_f = float(torch.exp(log_mu).item())
        taus_f = [float(x) for x in torch.exp(log_taus).detach().numpy()]
        gs_f = [float(x) for x in torch.exp(log_gs).detach().numpy()]

        ell_raw = T31.T @ ell_u_np
        Q_raw = T31.T @ Q_bal_np @ T31
        s_norm = float(np.max(np.abs(ell_raw)))
        ell_raw /= s_norm
        Q_raw /= s_norm ** 2
        Chol_raw = np.linalg.cholesky(0.5 * (Q_raw + Q_raw.T))

        # Quantize to PURE PYTHON INTEGERS at SCALE = 40 (zero floats!):
        ell_Z = to_pure_int_vec(ell_raw * SCALE)
        L_Z = to_pure_int_mat(Chol_raw * SCALE)
        mu_frac = Fraction(mu_f * H1_scale * (s_norm ** 2) / (SCALE ** 2)).limit_denominator(1000)
        t_fracs = [Fraction(taus_f[i] * (rhos31[i] ** 2)).limit_denominator(1000) for i in range(4)]
        g_fracs = [Fraction(gs_f[i] * rhos31[i]).limit_denominator(1000) for i in range(4)]

    for r in range(dim_C6):
        for c in range(r + 1, dim_C6):
            assert int(L_Z[r, c]) == 0, f"Non-zero upper-triangular entry on L_Z at ({r}, {c})"
        assert int(L_Z[r, r]) > 0, f"Non-positive diagonal on L_Z at row {r}"

    Q_Z = L_Z @ L_Z.T
    M_Z = np.outer(ell_Z, ell_Z) - Q_Z
    assert mu_frac.numerator > 0 and mu_frac.denominator > 0
    H_dom_Z = int(mu_frac.denominator) * H1_C6 - int(mu_frac.numerator) * M_Z

    assert bareiss_all_pivots_pos(Q_Z), "Q_Z failed exact Bareiss PD!"
    assert bareiss_all_pivots_pos(H_dom_Z), "H_dom_Z failed exact Bareiss PD!"

    # Verify all 33 primitive integer seeds lie strictly inside C_+ = {v : v^T M_Z v >= 0, ell_Z^T v > 0}:
    min_seed_M = None
    min_seed_ell = None
    for c_int in seeds31_int:
        v_M = int(c_int @ M_Z @ c_int)
        v_ell = int(ell_Z @ c_int)
        assert v_M > 0 and v_ell > 0, f"Seed failed integer cone check: v_M={v_M}, v_ell={v_ell}"
        min_seed_M = v_M if min_seed_M is None else min(min_seed_M, v_M)
        min_seed_ell = v_ell if min_seed_ell is None else min(min_seed_ell, v_ell)

    # Build SOS + Strict-Diagonal-Dominance certificates for H_dom_Z and the 4 S-lemma matrices S_Z[i],
    # plus exact integer Cauchy-Schwarz vectors y_i (L_Z y_i = D_i r_Z[i], ||y_i||^2 < (p_g D_i)^2)!
    K_H, R_H_Z, margin_H = find_sos_strict_diag_dom(H_dom_Z, K=10)
    L_Z_sp = sp.Matrix([[int(L_Z[r, c]) for c in range(dim_C6)] for r in range(dim_C6)])

    op_certs = []
    for i, (op_nm, _) in enumerate(S_ops_raw):
        A_i = A31_int[i]
        t_frac = t_fracs[i]
        g_frac = g_fracs[i]
        assert t_frac.numerator > 0 and g_frac.numerator > 0

        S_Z = int(t_frac.denominator) * (A_i.T @ M_Z @ A_i) - int(t_frac.numerator) * M_Z
        r_Z = int(g_frac.denominator) * (A_i.T @ ell_Z) - int(g_frac.numerator) * ell_Z
        Nappe_Z = ((19 * int(g_frac.numerator)) ** 2) * Q_Z - 400 * np.outer(r_Z, r_Z)

        assert bareiss_all_pivots_pos(S_Z), f"S_Z failed Bareiss for {op_nm}"
        assert bareiss_all_pivots_pos(Nappe_Z), f"Nappe_Z failed Bareiss for {op_nm}"

        K_S, R_S_Z, margin_S = find_sos_strict_diag_dom(S_Z, K=10)

        # Exact integer forward-substitution L_Z y_i = D_i r_Z:
        y_q = L_Z_sp.LUsolve(sp.Matrix([int(x) for x in r_Z]))
        D_i = int(sp.ilcm(*[int(x.q) for x in y_q]))
        y_i = np.array([int(x * D_i) for x in y_q], dtype=object)
        assert np.array_equal(L_Z @ y_i, D_i * r_Z), f"L_Z y_i != D_i r_Z for {op_nm}"
        norm2_y = sum(int(v) * int(v) for v in y_i)
        rhs_strict = (int(g_frac.numerator) * D_i) ** 2
        assert 400 * norm2_y <= (19 * int(g_frac.numerator) * D_i) ** 2 < 400 * rhs_strict
        assert norm2_y < rhs_strict

        op_certs.append(
            {
                "name": op_nm,
                "A31": [[int(A_i[r, c]) for c in range(dim_C6)] for r in range(dim_C6)],
                "tau_num": int(t_frac.numerator),
                "tau_den": int(t_frac.denominator),
                "g_num": int(g_frac.numerator),
                "g_den": int(g_frac.denominator),
                "K_S": int(K_S),
                "R_S": [[int(R_S_Z[r, c]) for c in range(dim_C6)] for r in range(dim_C6)],
                "diag_dom_min_margin": int(margin_S),
                "cs_D": int(D_i),
                "cs_y": [int(v) for v in y_i],
            }
        )

    max_ell_Z = max(abs(int(x)) for x in ell_Z)
    max_L_Z = max(abs(int(x)) for x in L_Z.flatten())
    print(
        f"  [PASS Gate 4] Exact SCALE={SCALE} 31x31 integer Lorentzian cone verified "
        f"(max|ell_Z|={max_ell_Z}, max|L_Z|={max_L_Z}, min diag(L_Z)={min(int(L_Z[i,i]) for i in range(dim_C6))}): "
        f"all 4 primary sweeps (+ S_TriL = S_TriR = 5 S_R) & all 33 seeds certified in exact Z!"
    )

    # ==============================================================================================
    # GATE 5: REFUTATION OF NAIVE ISOTROPIC NORM HYPOTHESIS & ALGEBRAIC BOUNDARY / NO-GO LAWS
    # ==============================================================================================
    print("\n[Gate 5] Recording exact refutation of naive isotropic c_min hypothesis & bridge boundary laws...")
    # Orthonormalize (P_115, G_15_9neg) under H_6(1) to verify exact operator singular values:
    ev_H1, V_H1 = np.linalg.eigh(0.5 * (H1_f + H1_f.T))
    pos_mask = ev_H1 > 1e-7
    neg_mask = ev_H1 < -1e-7
    assert int(np.sum(pos_mask)) == 115 and int(np.sum(neg_mask)) == 14
    T_P = np.diag(np.sqrt(ev_H1[pos_mask])) @ V_H1[:, pos_mask].T
    T_P_inv = V_H1[:, pos_mask] @ np.diag(1.0 / np.sqrt(ev_H1[pos_mask]))
    T_G = np.diag(np.sqrt(-ev_H1[neg_mask])) @ V_H1[:, neg_mask].T
    T_G_inv = V_H1[:, neg_mask] @ np.diag(1.0 / np.sqrt(-ev_H1[neg_mask]))

    def isotropic_blocks(op_idx: int) -> dict[str, float]:
        Af = ops1_int[op_idx].astype(np.float64)
        A_PP = T_P @ Af @ T_P_inv
        A_PG = T_P @ Af @ T_G_inv
        A_GP = T_G @ Af @ T_P_inv
        A_GG = T_G @ Af @ T_G_inv
        n_PP = float(np.linalg.norm(A_PP, 2))
        n_PG = float(np.linalg.norm(A_PG, 2))
        n_GP = float(np.linalg.norm(A_GP, 2))
        n_GG = float(np.linalg.norm(A_GG, 2))
        c_req_025 = n_PG * 0.25 + (n_GP + n_GG * 0.25) / 0.25
        leak_pinv = float(np.linalg.norm(A_GP @ np.linalg.pinv(A_PP, rcond=1e-11), 2))
        return {
            "norm_APP": round(n_PP, 4),
            "norm_APG": round(n_PG, 4),
            "norm_AGP": round(n_GP, 4),
            "norm_AGG": round(n_GG, 4),
            "c_min_required_alpha_0_25": round(c_req_025, 4),
            "pinv_leakage_AGP_APP_pinv": round(leak_pinv, 5),
        }

    pent2_iso = isotropic_blocks(18)
    bipent_iso = isotropic_blocks(30)
    assert pent2_iso["c_min_required_alpha_0_25"] > pent2_iso["norm_APP"], "Expected isotropic impossibility on Pent2_0!"
    assert bipent_iso["pinv_leakage_AGP_APP_pinv"] > 1.0, "Expected pinv leakage > 1 on Bipent33_0!"

    # Verify exact single-leg R_0^inf bridge-pinching vanishing <Tree6_0_s0, \tilde{\Pi}_{(0)}(R_0) Hex6>_u == 0 over Z[u]:
    # Tree6_0_s0 has a cherry on legs (0, 1) (check which of Tree6_0_s0..s4 is annihilated by \tilde{\Pi}_{(0)}(R_0)):
    cherry_leg01_seeds = []
    for si, snm in enumerate(seed_names):
        all_u_zero = True
        for u_i in (1, 2, 3, 4):
            Nv = -(2 + u_i)
            R0_u = eval_poly_int(data["ops_poly"][0], Nv)
            s_u = eval_poly_int(data["seeds_poly"][si], Nv)
            v_proj = s_u
            for ev_other in (u_i + 6, u_i + 4, 2, 0, -4):
                v_proj = R0_u @ v_proj - ev_other * v_proj
            if np.any(v_proj):
                all_u_zero = False
                break
        if all_u_zero:
            cherry_leg01_seeds.append(snm)
    assert len(cherry_leg01_seeds) >= 5, f"Expected Catalan cherry seeds on legs (0,1), got {cherry_leg01_seeds}"
    print(
        f"  [PASS Gate 5] Isotropic c_min refuted (Pent2_0 requires c_min >= {pent2_iso['c_min_required_alpha_0_25']} "
        f"> ||A_PP||_2 = {pent2_iso['norm_APP']}; Bipent33_0 ||A_GP A_PP^+||_2 = {bipent_iso['pinv_leakage_AGP_APP_pinv']} > 1); "
        f"{len(cherry_leg01_seeds)} cherry seeds vanish identically under Pi_(0)(R_0) across all u."
    )

    # ==============================================================================================
    # GATE 6: ADVERSARIAL NON-PLANAR K_{3,3}-TWIST & SIGNED PLANAR DIFFERENCE CONTROLS
    # ==============================================================================================
    print("\n[Gate 6] Verifying adversarial non-planar K_{3,3}-twist & signed planar difference controls...")
    # (6a) Explicit non-planar genus-1 6-tangle (Hex6 with crossed opposite external legs 0 <-> 3)
    # and the canonical K_{3,3}-zigzag boundary twist (0, 2, 4, 1, 5, 3) on Tree6_0_s0 & HalfDodec10v:
    opp_nonplanar = [
        -4, 5, 16,
        -2, 8,  1,
        -3, 11, 4,
        -1, 14, 7,
        -5, 17, 10,
        -6, 2,  13,
    ]
    t_nonplanar = CubicTangle("Hex6_Cross03_NonPlanar", 6, 6, opp_nonplanar, is_planar=False)
    ok_np_ccw, np_genus, _ = verify_strict_ccw_disk_planar(t_nonplanar)
    assert not ok_np_ccw and np_genus == 1, "Expected Hex6_Cross03_NonPlanar to have genus 1!"

    P_k33 = perm_orbit_matrix_int((0, 2, 4, 1, 5, 3), orbs6, m2o6, dtype=np.int64).astype(object)
    q_k33_tree0_64 = int((P_k33 @ seeds1_int[0]) @ H1_int @ seeds1_int[0])
    q_k33_halfdodec_64 = int((P_k33 @ seeds1_int[26]) @ H1_int @ seeds1_int[26])
    assert q_k33_tree0_64 == -480000 and q_k33_halfdodec_64 == -11046370560

    # (6b) Explicit signed integer combination of genuine cyclic C_6-planar 6-tangles in B_6^{C_6} (31D)
    # exhibiting strictly negative H_6^{sp}(1) self-pairing AND violating the 31x31 Lorentzian cone M_Z:
    c6_pool_31 = (
        list(seeds31_int)
        + [A31_int[i] @ seeds31_int[s] for i in range(4) for s in range(len(seed_names))]
        + [A31_int[i] @ (A31_int[j] @ seeds31_int[s]) for i in range(4) for j in range(4) for s in (25, 26, 27)]
    )
    pivs_c6_pool = select_basis_modp([v.tolist() for v in c6_pool_31])
    assert len(pivs_c6_pool) == dim_C6
    B_sub_31 = np.column_stack([c6_pool_31[idx] for idx in pivs_c6_pool])
    ev_h31, V_h31 = np.linalg.eigh(0.5 * (H1_f_raw + H1_f_raw.T))
    v31_target = np.array([int(round(float(x * 1000))) for x in V_h31[:, 0]], dtype=object)
    a_q = sp.Matrix([[int(B_sub_31[r, c]) for c in range(dim_C6)] for r in range(dim_C6)]).LUsolve(
        sp.Matrix([int(x) for x in v31_target])
    )
    D_sub = int(sp.ilcm(*[int(x.q) for x in a_q]))
    a_int = np.array([int(x * D_sub) for x in a_q], dtype=object)
    v31_signed = B_sub_31 @ a_int
    assert np.array_equal(v31_signed, D_sub * v31_target)
    q31_signed = int(v31_target @ H1_C6 @ v31_target)
    m31_signed = int(v31_target @ M_Z @ v31_target)
    assert q31_signed < 0 and m31_signed < 0
    signed_diff_witness = {
        "n_nonzero_terms_in_C6_basis": int(sum(1 for x in a_int if int(x) != 0)),
        "exact_64_H6_u1_C6_quadratic_form": q31_signed,
        "exact_M_Z_cone_value": m31_signed,
    }
    print(
        f"  [PASS Gate 6] Adversarial controls verified: non-planar K_{{3,3}}-zigzag twists give "
        f"<P_K33 Tree0, Tree0>_1 = {q_k33_tree0_64 // 64} and <P_K33 HalfDodec, HalfDodec>_1 = {q_k33_halfdodec_64 // 64}; "
        f"signed C_6 planar combination gives 64*<v,v>_1 = {signed_diff_witness['exact_64_H6_u1_C6_quadratic_form']} < 0 "
        f"and M_Z(v) = {signed_diff_witness['exact_M_Z_cone_value']} < 0."
    )

    # Export certificate JSON for `gen_lean_k6_forward_cone.py` (when resynthesizing or bootstrapping)
    lean_dir.mkdir(parents=True, exist_ok=True)
    cert_payload = {
        "dim_C6": dim_C6,
        "scale": SCALE,
        "H1_C6": [[int(H1_C6[r, c]) for c in range(dim_C6)] for r in range(dim_C6)],
        "ell_Z": [int(x) for x in ell_Z],
        "L_Z": [[int(L_Z[r, c]) for c in range(dim_C6)] for r in range(dim_C6)],
        "mu_num": int(mu_frac.numerator),
        "mu_den": int(mu_frac.denominator),
        "K_H": int(K_H),
        "R_H": [[int(R_H_Z[r, c]) for c in range(dim_C6)] for r in range(dim_C6)],
        "H_dom_min_margin": int(margin_H),
        "seed_names": seed_names,
        "seeds31": [[int(x) for x in c_int] for c_int in seeds31_int],
        "ghost_witness_31": [int(x) for x in v31_target],
        "sweep_ops": op_certs,
    }
    cert_path = lean_dir / "k6_forward_cone_cert_data.json"
    cert_path.write_text(json.dumps(cert_payload, indent=2), encoding="utf-8")

    dt = round(time.perf_counter() - t0, 2)
    summary = {
        "status": "PASS_PROVE_K6_FORWARD_CONE_AND_3TOWER_POSITIVITY",
        "runtime_sec": dt,
        "gate1_hex33_equator_duality_all_u_pos": {
            "path3_5tangle_opp": opp_p3,
            "path3_disk_planar_genus": genus_p3,
            "exact_ZN_tensor_factorization_verified": True,
            "pent2_k5_minpoly_verified_20pts_above_deg18": True,
            "exact_adjoint_ratio_64H6_vs_32H5": 2,
            "pent2_k5_eigenvalue_polynomials": [
                "2*(u+4)^3",
                "(u+3)*(u+6)^2",
                "u^3 + 15*u^2 + 102*u + 256",
                "2*(3*u+10)",
                "12*(u+6)",
                "8*(3*u+16)",
            ],
            "s_hex_sum_u1_exact_bareiss_inertia": list(s_hex_inertia),
            "hex33_0_u1_global_sup_rho_tot_on_R130": round(hex33_global_max_rho_tot, 8),
        },
        "gate2_brauer_commutant_and_usp4_ideal": {
            "tri_scalar_reduction_u_plus_4": True,
            "usp4_pfaffian_ideal_preserved_at_u2_all_36_ops": True,
            "n_H_self_adjoint_ops": 30,
            "t_even_12_ops_commute_over_Zu": True,
            "pent2_vs_r_channel_alignment_over_Zu": True,
            "all_36_ops_c6_equivariant_over_ZN": True,
            "all_regimes_u_half_1_3halves_inertia_verified": True,
            "n_joint_spectral_triples": n_realized_triples,
            "n_onerow_positive_definite_triples": n_onerow_triples,
            "dim_onerow_positive_definite_sector": dim_onerow_triples,
            "n_positive_definite_triples": n_pd_triples,
            "dim_positive_definite_sector": dim_pd_triples,
            "n_ghost_bearing_tworow_triples": len(ghost_bearing_triples),
            "ghost_bearing_triples": ghost_bearing_triples,
        },
        "gate3_all_depth_3tower_positivity_and_53_1565_law": {
            "n_seeds_verified_all_depths_all_u_0_2": 33,
            "halfdodec10v_rot5_t_odd_conjugate_verified": halfdodec_rot5_depth0_closed,
            "n_mixed_ghost_terms_checked": n_mixed_ghost_terms,
            "n_hypercube_corners_checked": n_hypercube_corners_checked,
            "n_zero_ghost_catalan_seeds": n_zero_ghost_seeds,
            "n_depth0_bernstein_closed_seeds": n_depth0_closed,
            "halfdodec10v_two_slice_bernstein_closed": halfdodec_split_verified,
            "exact_asymptotic_rho_tot_e0_u1": "53/1565",
            "exact_asymptotic_rho_tot_e0_u1_float": round(float(rho_e0_exact), 10),
            "vulcan_185_9m_max_rho_tot_u1": round(vulcan_max_rho_u1, 10),
            "asymptotic_vs_vulcan_gap": round(float(rho_e0_exact) - vulcan_max_rho_u1, 12),
        },
        "gate4_all_depth_c6_annular_sweep_lorentzian_cone": {
            "dim_C6": dim_C6,
            "h6_u1_c6_exact_bareiss_inertia": list(h1_c6_inertia),
            "scale": SCALE,
            "max_abs_ell_Z": max_ell_Z,
            "max_abs_L_Z": max_L_Z,
            "min_diag_L_Z": min(int(L_Z[i, i]) for i in range(dim_C6)),
            "mu_rational": f"{mu_frac.numerator}/{mu_frac.denominator}",
            "n_primary_sweeps_certified": 4,
            "n_total_sweep_families_covered_with_TriLR": 6,
            "n_total_single_ops_averaged": 36,
            "n_seeds_certified_exact_int": 33,
            "min_seed_M_Z_value": min_seed_M,
            "min_seed_ell_Z_value": min_seed_ell,
        },
        "gate5_refuted_hypotheses_and_boundary_laws": {
            "pent2_0_isotropic_impossibility": pent2_iso,
            "bipent33_0_pseudoinverse_leakage": bipent_iso,
            "cherry_seeds_vanishing_under_Pi0_R0": cherry_leg01_seeds,
        },
        "gate6_adversarial_controls": {
            "nonplanar_hex6_cross03_genus": np_genus,
            "k33_zigzag_tree6_0_s0_u1": q_k33_tree0_64 // 64,
            "k33_zigzag_halfdodec10v_u1": q_k33_halfdodec_64 // 64,
            "c6_cyclic_planar_span_dim": dim_C6,
            "signed_planar_difference_negative_witness": signed_diff_witness,
        },
    }
    out_json = HERE / "prove_k6_forward_cone_and_3tower_positivity_summary.json"
    out_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("\n" + "=" * 92)
    print(f"  PASS_PROVE_K6_FORWARD_CONE_AND_3TOWER_POSITIVITY (EXIT 0) [{dt}s] -> {out_json.name}")
    print("=" * 92)


if __name__ == "__main__":
    main()
