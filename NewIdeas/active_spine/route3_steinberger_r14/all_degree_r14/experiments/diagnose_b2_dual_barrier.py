#!/usr/bin/env python3
"""
Exact Unregularized B2 Minimax LP Diagnostic & Rational Farkas Certifier.

Distinguishes with 100% exact rational/integer verification between:
  (1) A provable positive pure-B2 dual barrier t*_{B2} = P / N > 0
      (extracting a Caratheodory-minimal integer Farkas witness n >= 0 with
      A^T n == 0 and c^T n == P > 0, i.e., a spherical fractional
      B2-pseudo-triangulation), vs.
  (2) t*_{B2} == 0 (or < 0), extracting an exact integer pure-B2 spherical
      discharging potential X* in Z^m with S * c(s) + (A X*)_s <= 0 for all s,
      proving any > 0 proximal stall was purely algorithmic/regularization slowness.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Dict, List, Mapping, Optional, Sequence, Tuple, Union

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, issparse


SparseRow = Mapping[int, int]
MatrixInput = Union[np.ndarray, csc_matrix, Sequence[SparseRow]]


@dataclass(frozen=True)
class DualBarrierCertificate:
    """Exact rational/integer certificate for the pure-B2 minimax LP."""

    status: str  # "POSITIVE_DUAL_BARRIER" or "NONPOSITIVE_SPHERICAL_PROOF"
    lp_float_opt: float
    exact_bound: Fraction
    num_shells: int
    num_dart_orbits: int
    num_tight_shells: int
    num_tight_words: Optional[int]
    # Populated when status == "POSITIVE_DUAL_BARRIER" (t* >= P / N > 0):
    dual_int_weights: Optional[Dict[int, int]] = None
    dual_denominator_N: Optional[int] = None
    dual_numerator_P: Optional[int] = None
    toroidal_decomposition: Optional[Dict[str, Fraction]] = None
    # Populated when status == "NONPOSITIVE_SPHERICAL_PROOF" (t* <= 0):
    primal_scale_S: Optional[int] = None
    primal_int_x: Optional[List[int]] = None
    primal_linf_float: Optional[float] = None
    primal_l2_float: Optional[float] = None


def _normalize_sparse_rows(
    A: MatrixInput, num_shells: int
) -> Tuple[List[Dict[int, int]], int]:
    """Convert dense/scipy.sparse/dict-rows integer matrix into sparse int rows."""
    if isinstance(A, np.ndarray):
        if A.shape[0] != num_shells:
            raise ValueError(f"Row mismatch: {A.shape[0]} vs {num_shells}")
        num_cols = int(A.shape[1])
        rows: List[Dict[int, int]] = []
        for s in range(num_shells):
            nz = np.nonzero(A[s])[0]
            rows.append({int(k): int(round(float(A[s, k]))) for k in nz if A[s, k] != 0})
        return rows, num_cols

    if issparse(A):
        csr = A.tocsr()
        if csr.shape[0] != num_shells:
            raise ValueError(f"Row mismatch: {csr.shape[0]} vs {num_shells}")
        num_cols = int(csr.shape[1])
        rows = []
        for s in range(num_shells):
            start, end = csr.indptr[s], csr.indptr[s + 1]
            row_dict = {
                int(csr.indices[idx]): int(round(float(csr.data[idx])))
                for idx in range(start, end)
                if csr.data[idx] != 0
            }
            rows.append(row_dict)
        return rows, num_cols

    row_seq = list(A)
    if len(row_seq) != num_shells:
        raise ValueError(f"Row mismatch: {len(row_seq)} vs {num_shells}")
    max_col = -1
    rows = []
    for row in row_seq:
        clean = {int(k): int(v) for k, v in row.items() if int(v) != 0}
        if clean:
            max_col = max(max_col, max(clean.keys()))
        rows.append(clean)
    return rows, max_col + 1


def _rref_fraction(
    mat: List[List[Fraction]],
) -> Tuple[List[List[Fraction]], List[int]]:
    """Exact Gauss-Jordan RREF over Q; returns (rref_matrix, pivot_columns)."""
    if not mat or not mat[0]:
        return mat, []
    m_rows = len(mat)
    n_cols = len(mat[0])
    A = [row[:] for row in mat]
    pivots: List[int] = []
    r = 0
    for c in range(n_cols):
        if r >= m_rows:
            break
        piv = None
        for i in range(r, m_rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        A[r] = [val * inv for val in A[r]]
        for i in range(m_rows):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                A[i] = [A[i][j] - factor * A[r][j] for j in range(n_cols)]
        pivots.append(c)
        r += 1
    return A, pivots


def _nullspace_vector_fraction(mat: List[List[Fraction]]) -> Optional[List[Fraction]]:
    """Return one exact nonzero vector v in ker(mat) over Q, or None if trivial."""
    if not mat or not mat[0]:
        return None
    n_cols = len(mat[0])
    rref, pivots = _rref_fraction(mat)
    pivot_set = set(pivots)
    free_cols = [c for c in range(n_cols) if c not in pivot_set]
    if not free_cols:
        return None
    fc = free_cols[0]
    v = [Fraction(0) for _ in range(n_cols)]
    v[fc] = Fraction(1)
    for row_idx, pc in enumerate(pivots):
        v[pc] = -rref[row_idx][fc]
    return v


def _caratheodory_reduce_dual(
    support: List[int],
    weights: List[Fraction],
    rows_sparse: Sequence[Mapping[int, int]],
    c_int: Sequence[int],
) -> Tuple[List[int], List[Fraction]]:
    """
    Reduce a valid rational dual witness (mu >= 0, 1^T mu = 1, A^T mu = 0)
    to a minimal-support extreme point preserving c^T mu exactly.
    """
    supp = list(support)
    w = list(weights)

    # Drop any zeros immediately
    nz_pairs = [(s, val) for s, val in zip(supp, w) if val > 0]
    supp = [p[0] for p in nz_pairs]
    w = [p[1] for p in nz_pairs]

    while len(supp) > 1:
        k = len(supp)
        active_orbits = sorted({orb for s in supp for orb in rows_sparse[s].keys()})
        # Homogeneous system preserving A^T mu = 0, 1^T mu = 1, and c^T mu = const:
        mat: List[List[Fraction]] = []
        for orb in active_orbits:
            mat.append([Fraction(rows_sparse[s].get(orb, 0)) for s in supp])
        mat.append([Fraction(1) for _ in supp])
        mat.append([Fraction(c_int[s]) for s in supp])

        v = _nullspace_vector_fraction(mat)
        if v is None:
            break  # Columns are linearly independent over Q -> minimal support!

        # Ensure at least one entry of v is strictly positive so w - theta * v hits 0
        if not any(vi > 0 for vi in v):
            v = [-vi for vi in v]
        theta = min(wi / vi for wi, vi in zip(w, v) if vi > 0)
        new_supp: List[int] = []
        new_w: List[Fraction] = []
        for s, wi, vi in zip(supp, w, v):
            updated = wi - theta * vi
            if updated < 0:
                raise AssertionError("Exact Fraction Caratheodory step went negative.")
            if updated > 0:
                new_supp.append(s)
                new_w.append(updated)
        supp, w = new_supp, new_w

    return supp, w


def _extract_exact_dual_witness(
    mu_float: np.ndarray,
    rows_sparse: Sequence[Mapping[int, int]],
    c_int: Sequence[int],
    tol: float,
) -> Tuple[Dict[int, int], int, int, Fraction]:
    """
    Reconstruct an exact integer Farkas witness n >= 0 with A^T n == 0 and c^T n == P > 0
    from Dual Simplex marginals, then Caratheodory-reduce its support.
    """
    # Order active shells by descending float weight so basic columns pivot first
    cand = [s for s, val in enumerate(mu_float) if val > tol]
    cand.sort(key=lambda s: float(mu_float[s]), reverse=True)
    if not cand:
        raise RuntimeError("No positive dual marginals above tolerance.")

    k = len(cand)
    active_orbits = sorted({orb for s in cand for orb in rows_sparse[s].keys()})

    # Augmented system [M | b] for A_B^T mu_B = 0 and 1^T mu_B = 1
    aug: List[List[Fraction]] = []
    for orb in active_orbits:
        row = [Fraction(rows_sparse[s].get(orb, 0)) for s in cand] + [Fraction(0)]
        aug.append(row)
    aug.append([Fraction(1) for _ in cand] + [Fraction(1)])

    rref, pivots = _rref_fraction(aug)
    if pivots and pivots[-1] == k:
        raise RuntimeError("Inconsistent exact dual basis system (0 == 1).")

    pivot_set = set(pivots)
    free_cols = [col for col in range(k) if col not in pivot_set]

    # Try setting free columns to 0 first (exact when highs-ds returned a vertex)
    mu_cand = [Fraction(0) for _ in range(k)]
    for row_idx, pc in enumerate(pivots):
        mu_cand[pc] = rref[row_idx][k]

    # If degeneracy caused a free variable to be needed for non-negativity,
    # seed free columns with high-precision rationalizations of mu_float:
    if any(val < 0 for val in mu_cand) and free_cols:
        for fc in free_cols:
            mu_cand[fc] = Fraction(float(mu_float[cand[fc]])).limit_denominator(10**12)
        for row_idx, pc in enumerate(pivots):
            rhs = rref[row_idx][k]
            for fc in free_cols:
                rhs -= rref[row_idx][fc] * mu_cand[fc]
            mu_cand[pc] = rhs

    if any(val < 0 for val in mu_cand):
        raise RuntimeError("Dual basis reconstruction yielded a negative weight.")

    supp, w_red = _caratheodory_reduce_dual(cand, mu_cand, rows_sparse, c_int)

    # Clear denominators to coprime positive integers n_s
    lcm_den = 1
    for val in w_red:
        lcm_den = math.lcm(lcm_den, val.denominator)
    int_vals = [int(val * lcm_den) for val in w_red]
    common_gcd = 0
    for iv in int_vals:
        common_gcd = math.gcd(common_gcd, iv)
    if common_gcd > 1:
        int_vals = [iv // common_gcd for iv in int_vals]

    n_dict = {s: iv for s, iv in zip(supp, int_vals) if iv > 0}
    N = sum(n_dict.values())
    P = sum(iv * c_int[s] for s, iv in n_dict.items())
    return n_dict, N, P, Fraction(P, N)


def _extract_exact_primal_potential(
    x_float: np.ndarray,
    t_float: float,
    rows_sparse: Sequence[Mapping[int, int]],
    c_int: Sequence[int],
    num_cols: int,
    tight_tol: float = 1e-6,
) -> Tuple[int, List[int], Fraction]:
    """
    Reconstruct an exact integer potential X* in Z^m at scale S >= 1 satisfying
    S * c(s) + (A X*)_s <= 0 for ALL shells s in S.
    """
    if num_cols == 0:
        max_q = Fraction(max(c_int)) if c_int else Fraction(0)
        return 1, [], max_q

    # Identify tight shells (including all flat toroidal shells where q_x(s) == t*)
    tight_shells: List[int] = []
    for s, row in enumerate(rows_sparse):
        q_s = float(c_int[s]) + sum(v * float(x_float[k]) for k, v in row.items())
        if abs(q_s - t_float) <= tight_tol or q_s >= -tight_tol:
            tight_shells.append(s)

    # Target RHS on tight shells: (A x)_s = -c(s) if t* == 0 (or <= floor_t)
    target_t = Fraction(0) if abs(t_float) <= tight_tol else Fraction(t_float).limit_denominator(10**9)
    if target_t > 0:
        raise ValueError("Cannot extract <= 0 primal certificate when target_t > 0.")

    aug: List[List[Fraction]] = []
    for s in tight_shells:
        row_vec = [Fraction(rows_sparse[s].get(k, 0)) for k in range(num_cols)]
        row_vec.append(target_t - Fraction(c_int[s]))
        aug.append(row_vec)

    x_frac = [Fraction(float(x_float[k])).limit_denominator(10**12) for k in range(num_cols)]
    if aug:
        rref, pivots = _rref_fraction(aug)
        if not (pivots and pivots[-1] == num_cols):
            pivot_set = set(pivots)
            free_cols = [c for c in range(num_cols) if c not in pivot_set]
            for row_idx, pc in enumerate(pivots):
                rhs = rref[row_idx][num_cols]
                for fc in free_cols:
                    rhs -= rref[row_idx][fc] * x_frac[fc]
                x_frac[pc] = rhs

    # Compute exact max_s (c(s) + (A x_frac)_s)
    exact_max = max(
        Fraction(c_int[s]) + sum(Fraction(v) * x_frac[k] for k, v in rows_sparse[s].items())
        for s in range(len(c_int))
    )

    S = 1
    for val in x_frac:
        S = math.lcm(S, val.denominator)
    X_int = [int(val * S) for val in x_frac]
    return S, X_int, exact_max


def diagnose_b2_dual_barrier(
    euler_charges: Sequence[int],
    A: MatrixInput,
    word_ids: Optional[Sequence[int]] = None,
    torus_measures: Optional[Mapping[str, Mapping[int, Fraction]]] = None,
    tol: float = 1e-8,
) -> DualBarrierCertificate:
    """
    Solve the exact unregularized pure-B2 minimax LP:
        t*_{B2} = min_{x in R^m, t in R} t   s.t.   c(s) + (A x)_s <= t  forall s in S
    with ZERO proximal regularization and ZERO dust shift, and machine-check the
    exact rational/integer dual (t* > 0) or primal (t* <= 0) certificate.
    """
    c_int = [int(v) for v in euler_charges]
    num_shells = len(c_int)
    if num_shells == 0:
        raise ValueError("euler_charges must be non-empty.")

    rows_sparse, num_cols = _normalize_sparse_rows(A, num_shells)

    # Build sparse constraint matrix [A | -1] of shape (num_shells, num_cols + 1)
    row_idx: List[int] = []
    col_idx: List[int] = []
    vals: List[float] = []
    for s, row in enumerate(rows_sparse):
        for k, v in row.items():
            row_idx.append(s)
            col_idx.append(k)
            vals.append(float(v))
        row_idx.append(s)
        col_idx.append(num_cols)
        vals.append(-1.0)

    A_ub = csc_matrix((vals, (row_idx, col_idx)), shape=(num_shells, num_cols + 1))
    b_ub = np.array([-float(c) for c in c_int], dtype=np.float64)
    c_obj = np.zeros(num_cols + 1, dtype=np.float64)
    c_obj[num_cols] = 1.0
    bounds = [(None, None)] * (num_cols + 1)

    res = linprog(
        c_obj,
        A_ub=A_ub,
        b_ub=b_ub,
        bounds=bounds,
        method="highs-ds",
        options={"presolve": False, "dual_feasibility_tolerance": 1e-12, "primal_feasibility_tolerance": 1e-12},
    )
    if not res.success:
        raise RuntimeError(f"Unregularized LP failed to converge: {res.message}")

    x_float = res.x[:num_cols]
    t_float = float(res.x[num_cols])
    residuals = np.array(
        [
            float(c_int[s]) + sum(v * float(x_float[k]) for k, v in rows_sparse[s].items())
            for s in range(num_shells)
        ]
    )
    tight_mask = np.abs(residuals - t_float) <= 1e-6
    num_tight_shells = int(np.sum(tight_mask))
    num_tight_words: Optional[int] = None
    if word_ids is not None:
        num_tight_words = len({int(word_ids[s]) for s in np.nonzero(tight_mask)[0]})

    # Branch 1: Provable positive B2 dual barrier (t* > 0)
    if t_float > tol:
        mu_float = -np.asarray(res.ineqlin.marginals, dtype=np.float64)
        n_dict, N, P, exact_bound = _extract_exact_dual_witness(
            mu_float=mu_float,
            rows_sparse=rows_sparse,
            c_int=c_int,
            tol=tol,
        )

        # UNCONDITIONAL EXACT-Z FARKAS ASSERTIONS:
        assert N > 0 and all(v > 0 for v in n_dict.values()), "Invalid non-positive weights."
        assert sum(n_dict.values()) == N, "Denominator sum mismatch."
        for k in range(num_cols):
            col_balance = sum(iv * rows_sparse[s].get(k, 0) for s, iv in n_dict.items())
            assert col_balance == 0, f"Dart orbit {k} failed exact zero-balance: {col_balance}"
        assert P == sum(iv * c_int[s] for s, iv in n_dict.items()) and P > 0, (
            f"Expected strictly positive net Euler charge P > 0, got {P}"
        )

        # Optional decomposition against known flat toroidal crystal measures
        torus_decomp: Optional[Dict[str, Fraction]] = None
        if torus_measures:
            mu_exact = {s: Fraction(iv, N) for s, iv in n_dict.items()}
            rem = dict(mu_exact)
            torus_decomp = {}
            for name, t_meas in torus_measures.items():
                alpha = min(
                    (rem.get(s, Fraction(0)) / val for s, val in t_meas.items() if val > 0),
                    default=Fraction(0),
                )
                torus_decomp[name] = alpha
                if alpha > 0:
                    for s, val in t_meas.items():
                        rem[s] = rem.get(s, Fraction(0)) - alpha * val
            torus_decomp["defect_core_mass"] = Fraction(1, 1) - sum(torus_decomp.values())

        return DualBarrierCertificate(
            status="POSITIVE_DUAL_BARRIER",
            lp_float_opt=t_float,
            exact_bound=exact_bound,
            num_shells=num_shells,
            num_dart_orbits=num_cols,
            num_tight_shells=num_tight_shells,
            num_tight_words=num_tight_words,
            dual_int_weights=n_dict,
            dual_denominator_N=N,
            dual_numerator_P=P,
            toroidal_decomposition=torus_decomp,
        )

    # Branch 2: t* <= 0 -> Extract exact integer spherical B2 certificate!
    S, X_int, exact_max = _extract_exact_primal_potential(
        x_float=x_float,
        t_float=t_float,
        rows_sparse=rows_sparse,
        c_int=c_int,
        num_cols=num_cols,
    )

    # UNCONDITIONAL EXACT-Z SPHERICAL DISCHARGING ASSERTIONS:
    assert S >= 1
    for s in range(num_shells):
        q_int = S * c_int[s] + sum(rows_sparse[s][k] * X_int[k] for k in rows_sparse[s])
        assert q_int <= 0, f"Shell {s} violated exact <= 0 spherical bound: {q_int} / {S}"
    assert exact_max <= 0

    return DualBarrierCertificate(
        status="NONPOSITIVE_SPHERICAL_PROOF",
        lp_float_opt=t_float,
        exact_bound=exact_max,
        num_shells=num_shells,
        num_dart_orbits=num_cols,
        num_tight_shells=num_tight_shells,
        num_tight_words=num_tight_words,
        primal_scale_S=S,
        primal_int_x=X_int,
        primal_linf_float=float(np.max(np.abs(x_float))) if num_cols > 0 else 0.0,
        primal_l2_float=float(np.linalg.norm(x_float)) if num_cols > 0 else 0.0,
    )


def _self_test_diagnose_b2() -> None:
    """Self-test covering BOTH Mechanism 1 (t* = 1/400 > 0) and Mechanism 2 (t* = 0)."""
    # --- Test 1: Mechanism 1 (Spherical fractional B2-pseudo-triangulation, t* = 1/400 = +0.0025) ---
    # Shells 0 (d=5, c=+1) and 1 (d=7, c=-1): flat {5,7}-torus T_inf coupled by dart 0.
    # Shell 2 (d=5, c=+1), Shell 3 (d=6, c=0), Shell 4 (d=7, c=-1):
    #   A defect loop using an E_BC-like degree-7 shell 4 whose dart balance forces
    #   n = (199, 198, 1, 1, 1) -> sum(n) = 400, net Euler P = 199 - 198 + 1 + 0 - 1 = +1!
    # Shell 5 (d=6, c=0): non-tight distractor shell.
    euler_1 = [+1, -1, +1, 0, -1, 0]
    rows_1 = [
        {0: -1, 1: -1},           # s=0 (d=5): 199*s0 gives orb0=-199, orb1=-199
        {0: +1, 1: +1, 2: -2},    # s=1 (d=7): 198*s1 gives orb0=+198, orb1=+198, orb2=-396
        {0: +1, 2: +198, 3: -1},  # s=2 (d=5): 1*s2   gives orb0=+1,   orb2=+198, orb3=-1
        {1: +1, 3: +1, 4: -1},    # s=3 (d=6): 1*s3   gives orb1=+1,   orb3=+1,   orb4=-1
        {2: +198, 4: +1},         # s=4 (d=7): 1*s4   gives orb2=+198, orb4=+1  (E_BC-blind!)
        {0: -5, 4: -3},           # s=5 (d=6): slack distractor
    ]
    torus_T = {"T_inf": {0: Fraction(1, 2), 1: Fraction(1, 2)}}
    cert1 = diagnose_b2_dual_barrier(
        euler_charges=euler_1,
        A=rows_1,
        word_ids=[0, 1, 2, 3, 4, 5],
        torus_measures=torus_T,
    )
    assert cert1.status == "POSITIVE_DUAL_BARRIER"
    assert cert1.exact_bound == Fraction(1, 400)  # +0.002500000 exact!
    assert cert1.dual_int_weights == {0: 199, 1: 198, 2: 1, 3: 1, 4: 1}
    assert cert1.toroidal_decomposition is not None
    assert cert1.toroidal_decomposition["T_inf"] == Fraction(396, 400)

    # --- Test 2: Mechanism 2 (Flat {5,7}-torus + long harmonic corridor, t* = 0 exact!) ---
    # Shells 0, 1 form T_inf (pinned to q == 0).
    # Shells 2..21 form a 20-step degree-6 corridor carrying +1 charge from a degree-5 defect
    # (shell 2) to a degree-7 sink (shell 22) with extra degree-7 slack (-2 total).
    L = 20
    euler_2 = [+1, -1] + [+1] + [0] * (L - 1) + [-1, -1]
    rows_2: List[Dict[int, int]] = [
        {0: -1},  # T_inf 5
        {0: +1},  # T_inf 7
    ]
    rows_2.append({1: -1})  # Defect d=5 source enters corridor at dart 1
    for step in range(1, L):
        rows_2.append({step: +1, step + 1: -1})  # Flat d=6 harmonic relay!
    rows_2.append({L: +1, L + 1: -1})  # Sink 1 (d=7)
    rows_2.append({L + 1: +1})         # Sink 2 (d=7): absorbs +0.5 each -> negative slack!

    cert2 = diagnose_b2_dual_barrier(euler_charges=euler_2, A=rows_2)
    assert cert2.status == "NONPOSITIVE_SPHERICAL_PROOF"
    assert cert2.exact_bound == Fraction(0, 1)
    assert cert2.primal_linf_float is not None and cert2.primal_linf_float >= 0.5

    print(
        f"[OK] diagnose_b2_dual_barrier self-test passed:\n"
        f"  Test 1 -> {cert1.status}, t* = {cert1.exact_bound} ({float(cert1.exact_bound):.6f}), "
        f"T_inf share = {cert1.toroidal_decomposition['T_inf']}\n"
        f"  Test 2 -> {cert2.status}, t* = {cert2.exact_bound}, "
        f"scale S = {cert2.primal_scale_S}, ||x*||_inf = {cert2.primal_linf_float:.3f}"
    )


if __name__ == "__main__":
    _self_test_diagnose_b2()
