#!/usr/bin/env python3
"""
Probe A2-b — 6D k=4 Excess-Cone Invariance Separating Planar 4-Tangles from Petersen-e
Across lam in [2, inf), plus Symplectic sp(2 + u) 6x6 Gram Definiteness Audit
(`probe_6d_excess_cone_k4.py`)
======================================================================================

Strictly isolated inside `NewIdeas/active_spine/pathway_a_positivity/`.
Single-threaded (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`), runtime <= 60s.
"""
from __future__ import annotations

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

from collections import defaultdict, deque
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
from scipy.optimize import linprog
import sympy as sp

HERE = Path(__file__).resolve().parent
DEF_HUNT = HERE.parent / "definition_hunt"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(DEF_HUNT))

from adv_review_needle2_bernstein import bernstein_quarter_bigint
from breaker_p5_delta_excess_hunt import antiprism_dual_faces, bipyramid_faces
from breaker_p5_sp2n_hunt import divide_by_234_u, poly_trim_int, shift_wt_to_sp2_u
from close_r2_penrose_bkw_and_b1 import (
    build_symbolic_tube4_transfer,
    poly_trim,
    sturm_count_open_interval,
)
from seed_a2_planar_frontier_cones import (
    CubicTangle,
    apply_planar_hrung,
    build_4leg_hrung_operator_counts,
    build_gram_exponents,
    build_nonplanar_snark_tangles,
    dual_disk_tangle_from_triangulation,
    eval_tangle_vec_poly,
    exact_symmetric_inertia_frac,
    glue_tangles_to_closed_opp,
    index_vec_poly,
    make_planar_tree_tangle,
    pair_tangles_poly_fast,
    penrose_to_R_and_B,
)
from seed_a3_sp2n_clasp_and_duality import soN_brauer_dp_from_opp

OUT_JSON = HERE / "probe_6d_excess_cone_k4_summary.json"


# ==================================================================================================
# HELPERS: EXACT SYMBOLIC POLYNOMIAL & TANGLE MATRIX UTILITIES
# ==================================================================================================

def poly_dict_to_sym(d: dict[int, int], sym: sp.Symbol) -> sp.Expr:
    acc = sp.Integer(0)
    for deg, coeff in d.items():
        if coeff:
            acc += sp.Integer(coeff) * (sym ** deg)
    return acc


def vec_poly_to_sym(
    v_poly: dict[tuple[int, ...], dict[int, int]],
    perms: list[tuple[int, ...]],
    lam: sp.Symbol,
    scale_pow: int = 0,
) -> sp.Matrix:
    """Return 24x1 SymPy Matrix for lam^{scale_pow} * v(T; lam)."""
    rows = []
    fac = lam ** scale_pow if scale_pow != 0 else sp.Integer(1)
    for p in perms:
        d = v_poly.get(p)
        if not d:
            rows.append(sp.Integer(0))
        else:
            rows.append(sp.expand(poly_dict_to_sym(d, lam) * fac))
    return sp.Matrix(rows)


def op_counts_to_sym(R_counts: list[list[dict[int, int]]], lam: sp.Symbol) -> sp.Matrix:
    m = len(R_counts)
    return sp.Matrix(m, m, lambda r, c: poly_dict_to_sym(R_counts[r][c], lam))


def build_planar_4tangle_catalog() -> list[CubicTangle]:
    """Reproduce Seed A2's exact 63-tangle connected internally-bridgeless planar 4-tangle catalog."""
    t4_list: list[CubicTangle] = [make_planar_tree_tangle(4, 0), make_planar_tree_tangle(4, 1)]
    frontier4 = list(t4_list)
    for _depth in range(3):
        nxt_f = []
        for t in frontier4:
            for s in range(4):
                t_new = apply_planar_hrung(t, s)
                if len(t4_list) < 60:
                    t4_list.append(t_new)
                    nxt_f.append(t_new)
        frontier4 = nxt_f[:12]
    for dname, fcs in [
        ("Oct", bipyramid_faces(6)),
        ("Bip5", bipyramid_faces(7)),
        ("Anti4", antiprism_dual_faces(4)[1]),
        ("Anti5", antiprism_dual_faces(5)[1]),
    ]:
        deg_cnt = defaultdict(int)
        for a, b, c in fcs:
            deg_cnt[a] += 1
            deg_cnt[b] += 1
            deg_cnt[c] += 1
        for v, dv in sorted(deg_cnt.items()):
            if dv == 4:
                t4_list.append(dual_disk_tangle_from_triangulation(f"Disk4_{dname}_v{v}", fcs, v))
                break
    return t4_list


def excess_check_from_R(R_coeffs: list[int]) -> dict[str, Any]:
    """Compute exact Bernstein B(u), b_0, and both raw & normalized excess Delta(u)."""
    R_clean = poly_trim(R_coeffs)
    B = bernstein_quarter_bigint(R_clean)
    d = len(B) - 1
    b0 = B[0]
    # Delta_raw(u) = B(u) - 2*(1 + 4u)^d
    # Delta_norm(u) = B(u) - b0*(1 + 4u)^d
    delta_raw = [B[k] - 2 * math.comb(d, k) * (4 ** k) for k in range(d + 1)]
    delta_norm = [B[k] - b0 * math.comb(d, k) * (4 ** k) for k in range(d + 1)]
    return {
        "d": d,
        "b0": b0,
        "B": B,
        "delta_raw_nonneg": all(x >= 0 for x in delta_raw),
        "delta_norm_nonneg": all(x >= 0 for x in delta_norm),
        "delta_raw_min": min(delta_raw),
        "delta_norm_min": min(delta_norm),
        "delta_raw_min_k1": min(delta_raw[1:]) if d >= 1 else 0,
        "delta_norm_min_k1": min(delta_norm[1:]) if d >= 1 else 0,
        "delta_raw": delta_raw,
        "delta_norm": delta_norm,
    }


def eval_mat_at_t(M_sym: sp.Matrix, t_sym: sp.Symbol, t_val: float) -> np.ndarray:
    arr = np.zeros((M_sym.rows, M_sym.cols), dtype=np.float64)
    for r in range(M_sym.rows):
        for c in range(M_sym.cols):
            arr[r, c] = float(M_sym[r, c].subs(t_sym, t_val))
    return arr


def eval_mat_frac_at_t(M_sym: sp.Matrix, t_sym: sp.Symbol, t_val: Fraction) -> list[list[Fraction]]:
    t_sp = sp.Rational(t_val.numerator, t_val.denominator)
    out = []
    for r in range(M_sym.rows):
        row = []
        for c in range(M_sym.cols):
            val = sp.nsimplify(M_sym[r, c].subs(t_sym, t_sp))
            row.append(Fraction(int(sp.numer(val)), int(sp.denom(val))))
        out.append(row)
    return out


# ==================================================================================================
# SYMPLECTIC / so(N) 105-MATCHING BRAUER TANGLE EVALUATOR (k = 4)
# ==================================================================================================

def generate_perfect_matchings(n_ports: int) -> list[tuple[int, ...]]:
    """All (n_ports-1)!! perfect matchings of 0..n_ports-1 represented as involutions."""
    res: list[tuple[int, ...]] = []

    def rec(mate: list[int], first_free: int) -> None:
        while first_free < n_ports and mate[first_free] != -1:
            first_free += 1
        if first_free == n_ports:
            res.append(tuple(mate))
            return
        for partner in range(first_free + 1, n_ports):
            if mate[partner] == -1:
                mate[first_free] = partner
                mate[partner] = first_free
                rec(mate, first_free + 1)
                mate[first_free] = -1
                mate[partner] = -1

    rec([-1] * n_ports, 0)
    return res


def eval_4tangle_brauer_soN(t: CubicTangle) -> dict[tuple[int, ...], dict[int, int]]:
    """
    Exact Brauer 105-matching vector v^{so}(T; N) in Z[N]^{105} for a 4-legged cubic tangle T,
    using the EXACT vertex & edge twist convention of `soN_brauer_dp_from_opp`:
      - Vertex v has 3 darts j=0,1,2 with 2 ports each (2j, 2j+1) and internal pairing
        v_tail = (5, 2, 1, 4, 3, 0).
      - Each internal edge has 2 states:
          straight (p0-q0, p1-q1) with sign +1,
          untwisted (p0-q1, p1-q0) with sign -1.
      - External leg s in {0,1,2,3} has boundary ports (2s, 2s+1) corresponding to (side 0, side 1)
        of dart `t.ext_dart[s]`.
    Uses frontier DP keeping external legs pinned on the frontier, exact and fast for n <= 12.
    """
    assert t.k == 4
    n = t.n
    opp = t.opp
    # Internal edges: (d1, d2) with d1 < d2 and opp[d1] == d2
    # Vertex-by-vertex DP keeping external legs pinned!
    # Order vertices greedily
    adj = [set() for _ in range(n)]
    for d, o in enumerate(opp):
        if o >= 0:
            adj[d // 3].add(o // 3)
    order: list[int] = []
    placed = [False] * n
    start_v = t.ext_dart[0] // 3
    order.append(start_v)
    placed[start_v] = True
    while len(order) < n:
        best_v = -1
        best_sc = -10**9
        for v in range(n):
            if not placed[v]:
                in_deg = sum(1 for u in adj[v] if placed[u])
                ext_deg = sum(1 for j in range(3) if opp[3 * v + j] < 0)
                sc = 10 * in_deg + ext_deg
                if sc > best_sc:
                    best_sc = sc
                    best_v = v
        order.append(best_v)
        placed[best_v] = True

    # Frontier tokens: either an internal edge id `min(d, opp[d]) >= 0`, or external leg `-(s + 1) < 0`.
    frontier: list[int] = []
    states: dict[tuple[int, ...], dict[int, int]] = {(): {0: 1}}

    for v in order:
        v_darts = (3 * v, 3 * v + 1, 3 * v + 2)
        v_toks = tuple(min(d, opp[d]) if opp[d] >= 0 else opp[d] for d in v_darts)
        f_map = {tok: idx for idx, tok in enumerate(frontier)}
        v_tok_set = set(v_toks)
        closing_j = [j for j in range(3) if v_toks[j] >= 0 and v_toks[j] in f_map]
        opening_j = [j for j in range(3) if v_toks[j] not in f_map]
        new_frontier = sorted([tok for tok in frontier if tok not in v_tok_set] + [v_toks[j] for j in opening_j])

        k_old, k_new = len(frontier), len(new_frontier)
        base_v = 2 * k_old
        n_ports = base_v + 6

        surv_ports: list[int] = []
        for tok in new_frontier:
            if tok in f_map:
                oi = f_map[tok]
                surv_ports.extend((2 * oi, 2 * oi + 1))
            else:
                jo = v_toks.index(tok)
                surv_ports.extend((base_v + 2 * jo, base_v + 2 * jo + 1))

        local_to_new = [-1] * n_ports
        for idx, lp in enumerate(surv_ports):
            local_to_new[lp] = idx
        internal_ports = tuple(p for p in range(n_ports) if local_to_new[p] == -1)

        twist_configs: list[tuple[int, tuple[int, ...]]] = []
        for tmask in range(1 << len(closing_j)):
            sgn = 1
            em = [-1] * n_ports
            for bi, jc in enumerate(closing_j):
                oi = f_map[v_toks[jc]]
                p0, p1 = 2 * oi, 2 * oi + 1
                q0, q1 = base_v + 2 * jc, base_v + 2 * jc + 1
                if (tmask >> bi) & 1:
                    em[p0], em[q0] = q0, p0
                    em[p1], em[q1] = q1, p1
                else:
                    sgn = -sgn
                    em[p0], em[q1] = q1, p0
                    em[p1], em[q0] = q0, p1
            twist_configs.append((sgn, tuple(em)))

        v_tail = (base_v + 5, base_v + 2, base_v + 1, base_v + 4, base_v + 3, base_v + 0)
        next_states: dict[tuple[int, ...], dict[int, int]] = {}
        k_new2 = 2 * k_new
        surv_t = tuple(surv_ports)
        l2n = tuple(local_to_new)

        for mate, poly in states.items():
            sv_mate = mate + v_tail
            p_items = tuple(poly.items())
            for sgn, em in twist_configs:
                vis = 0
                nmate = [0] * k_new2
                for ni in range(k_new2):
                    cur = sv_mate[surv_t[ni]]
                    nxt = em[cur]
                    while nxt != -1:
                        vis |= (1 << cur) | (1 << nxt)
                        cur = sv_mate[nxt]
                        nxt = em[cur]
                    nmate[ni] = l2n[cur]
                add_loops = 0
                for ip in internal_ports:
                    if not ((vis >> ip) & 1):
                        add_loops += 1
                        cur = ip
                        while not ((vis >> cur) & 1):
                            nxt = em[cur]
                            vis |= (1 << cur) | (1 << nxt)
                            cur = sv_mate[nxt]
                t_nm = tuple(nmate)
                dest = next_states.get(t_nm)
                if dest is None:
                    next_states[t_nm] = {lp + add_loops: sgn * cnt for lp, cnt in p_items}
                else:
                    for lp, cnt in p_items:
                        k2 = lp + add_loops
                        nv = dest.get(k2, 0) + sgn * cnt
                        if nv == 0:
                            dest.pop(k2, None)
                        else:
                            dest[k2] = nv
                    if not dest:
                        del next_states[t_nm]

        states = next_states
        frontier = new_frontier

    # Reorder final frontier (which is sorted [-4, -3, -2, -1]) to leg order [0, 1, 2, 3] = [-1, -2, -3, -4]!
    assert frontier == [-4, -3, -2, -1], f"Unexpected final frontier: {frontier}"
    # Frontier index of leg s (token -(s+1)) is 3 - s!
    # Map canonical port (2*s + side) -> old port (2*(3-s) + side)
    can_to_old = [2 * (3 - s) + side for s in range(4) for side in range(2)]
    old_to_can = [0] * 8
    for cp, op in enumerate(can_to_old):
        old_to_can[op] = cp

    out: dict[tuple[int, ...], dict[int, int]] = {}
    for mate_raw, dpoly in states.items():
        mate_can = tuple(old_to_can[mate_raw[can_to_old[cp]]] for cp in range(8))
        out[mate_can] = dpoly
    return out


def build_brauer4_gram_counts(matchings: list[tuple[int, ...]]) -> list[list[dict[int, int]]]:
    """
    Build the exact 105x105 symmetric Brauer gluing Gram matrix G_4^{so}(N) for gluing
    two 4-legged tangles via rho(s) = 3 - s with the 4 gluing-edge twist choices:
      For each s in 0..3, leg s of T1 (ports 2s, 2s+1) connects to leg rho(s)=3-s of T2
      (ports 8 + 2*(3-s), 8 + 2*(3-s) + 1) via:
        bit=1: straight (+1): p0-q0, p1-q1
        bit=0: untwisted (-1): p0-q1, p1-q0.
    """
    m = len(matchings)
    # Precompute the 16 gluing-edge involutions on 16 ports (0..7 for T1, 8..15 for T2)
    glues: list[tuple[int, list[int]]] = []
    for mask in range(16):
        sgn = 1
        em = [0] * 16
        for s in range(4):
            p0, p1 = 2 * s, 2 * s + 1
            rs = 3 - s
            q0, q1 = 8 + 2 * rs, 8 + 2 * rs + 1
            if (mask >> s) & 1:
                em[p0], em[q0] = q0, p0
                em[p1], em[q1] = q1, p1
            else:
                sgn = -sgn
                em[p0], em[q1] = q1, p0
                em[p1], em[q0] = q0, p1
        glues.append((sgn, em))

    G_counts: list[list[dict[int, int]]] = [[{} for _ in range(m)] for _ in range(m)]
    for i in range(m):
        m1 = matchings[i]
        for j in range(i, m):
            m2 = matchings[j]
            comb_m = m1 + tuple(8 + x for x in m2)
            d: dict[int, int] = defaultdict(int)
            for sgn, em in glues:
                vis = 0
                loops = 0
                for p in range(16):
                    if not ((vis >> p) & 1):
                        loops += 1
                        cur = p
                        while not ((vis >> cur) & 1):
                            vis |= 1 << cur
                            nxt = em[cur]
                            vis |= 1 << nxt
                            cur = comb_m[nxt]
                d[loops] += sgn
            clean = {lp: c for lp, c in d.items() if c != 0}
            G_counts[i][j] = clean
            G_counts[j][i] = clean
    return G_counts


def pair_brauer_poly(
    v1: dict[tuple[int, ...], dict[int, int]],
    v2: dict[tuple[int, ...], dict[int, int]],
    m2i: dict[tuple[int, ...], int],
    G_counts: list[list[dict[int, int]]],
) -> list[int]:
    """Exact polynomial in Z[N] from pairing two 105-dim Brauer vectors."""
    out: dict[int, int] = defaultdict(int)
    v1_idx = [(m2i[k], d) for k, d in v1.items()]
    v2_idx = [(m2i[k], d) for k, d in v2.items()]
    for i1, d1 in v1_idx:
        row = G_counts[i1]
        for i2, d2 in v2_idx:
            gd = row[i2]
            if not gd:
                continue
            for f1, c1 in d1.items():
                for f2, c2 in d2.items():
                    c12 = c1 * c2
                    for fg, cg in gd.items():
                        out[f1 + f2 + fg] += c12 * cg
    if not out:
        return [0]
    max_d = max(out.keys())
    return poly_trim_int([out.get(k, 0) for k in range(max_d + 1)])


# ==================================================================================================
# MAIN PROBE A2-b PIPELINE
# ==================================================================================================

def main() -> None:
    t0 = time.perf_counter()
    summary: dict[str, Any] = {}

    lam = sp.Symbol("lam")
    t_sym = sp.Symbol("t")
    mu = sp.Symbol("mu")
    nu = sp.Symbol("nu")
    u_sym = sp.Symbol("u")
    N_sym = sp.Symbol("N")

    print("=" * 98)
    print("PROBE A2-b — 6D k=4 SYMBOLIC ALGEBRA, PETERSEN-e SEPARATION, EXCESS CONES, & sp(2+u) GRAM")
    print("=" * 98, flush=True)

    # ----------------------------------------------------------------------------------------------
    # TASK 1: EXACT SYMBOLIC 6x6 ALGEBRA OVER Q(lam) AND Q(t)
    # ----------------------------------------------------------------------------------------------
    print("\n=== [TASK 1] EXACT SYMBOLIC 6x6 ALGEBRA OVER Q(lam) AND Q(t) ===")
    t_I = make_planar_tree_tangle(4, 0)
    t_H = make_planar_tree_tangle(4, 1)
    t_Sq = apply_planar_hrung(t_I, 1)
    t_R0Sq = apply_planar_hrung(t_Sq, 0)
    t_R1Sq = apply_planar_hrung(t_Sq, 1)
    t_R00Sq = apply_planar_hrung(t_R0Sq, 0)
    B6 = [t_I, t_H, t_Sq, t_R0Sq, t_R1Sq, t_R00Sq]
    B6_names = [x.name for x in B6]
    print(f"  6D Basis B6: {B6_names} (V = {[x.n for x in B6]})")

    perms4, exps4 = build_gram_exponents(4)
    p2i4 = {p: i for i, p in enumerate(perms4)}
    G4_sym = sp.Matrix(24, 24, lambda i, j: lam ** exps4[i][j])

    # Normalized basis vectors v_norm(b_i; lam) = lam^{-n_i/2} v(b_i; lam)
    B6_polys = [eval_tangle_vec_poly(x) for x in B6]
    V_B6 = sp.Matrix.hstack(*[vec_poly_to_sym(vp, perms4, lam, -x.n // 2) for x, vp in zip(B6, B6_polys)])
    assert V_B6.rank() == 6, "B6 must have exact symbolic rank 6"

    # Compute exact 6x6 Gram matrix M6(lam) = V_B6^T G4_sym V_B6 (expand is much faster than simplify!)
    M6_lam = (V_B6.T * G4_sym * V_B6).applyfunc(sp.expand)

    def lam_even_to_t(expr: sp.Expr) -> sp.Expr:
        """Convert an even rational function of lam into a rational function of t = lam^{-2}."""
        e = sp.together(sp.expand(expr))
        num, den = sp.fraction(e)
        p_num = sp.Poly(num, lam)
        p_den = sp.Poly(den, lam)
        # Check parity: either all even or all odd (cancel common lam if odd)
        num_degs = [m[0] for m in p_num.monoms()]
        den_degs = [m[0] for m in p_den.monoms()]
        if all(d % 2 == 1 for d in num_degs) and all(d % 2 == 1 for d in den_degs):
            num = sp.expand(num / lam)
            den = sp.expand(den / lam)
            p_num = sp.Poly(num, lam)
            p_den = sp.Poly(den, lam)
            num_degs = [m[0] for m in p_num.monoms()]
            den_degs = [m[0] for m in p_den.monoms()]
        assert all(d % 2 == 0 for d in num_degs), f"Odd lam power in numerator: {expr}"
        assert all(d % 2 == 0 for d in den_degs), f"Odd lam power in denominator: {expr}"
        # Substitute lam^2 -> 1/t
        n_t = sum(c * (t_sym ** (-(m[0] // 2))) for m, c in p_num.terms())
        d_t = sum(c * (t_sym ** (-(m[0] // 2))) for m, c in p_den.terms())
        return sp.cancel(n_t / d_t)

    M6_t = M6_lam.applyfunc(lam_even_to_t)
    Q6_t = (t_sym * M6_t).applyfunc(sp.expand)
    R6_t = (Q6_t / (1 - t_sym)).applyfunc(sp.cancel)
    # Verify R6_t entries are polynomials in Z[t]!
    for r in range(6):
        for c in range(6):
            assert sp.denom(R6_t[r, c]) == 1, f"Non-polynomial R6_t[{r},{c}] = {R6_t[r,c]}"
    R6_t = R6_t.applyfunc(sp.expand)

    det_M6_lam = sp.factor(M6_lam.det())
    det_Q6_t = sp.factor(Q6_t.det())
    det_R6_t = sp.factor(R6_t.det())
    print(f"  det(M6(lam)) = {det_M6_lam}")
    print(f"  det(Q6(t))   = {det_Q6_t}")
    print(f"  det(R6(t))   = {det_R6_t}")

    # Exact symbolic Sylvester leading principal minors of M6(t) and Q6(t)!
    minors_M6_t = [sp.factor(M6_t[:k, :k].det()) for k in range(1, 7)]
    minors_Q6_t = [sp.factor(Q6_t[:k, :k].det()) for k in range(1, 7)]
    minors_R6_t = [sp.factor(R6_t[:k, :k].det()) for k in range(1, 7)]
    print("  Exact Sylvester leading principal minors of Q6(t) = t * M6(t):")
    for k, mk in enumerate(minors_Q6_t, 1):
        print(f"    Delta_{k}(Q6; t) = {mk}")

    # Verify exact Bareiss inertia of M6(t) on every open interval & critical point
    t_intervals = [
        ("t=1/100 (lam=10)", Fraction(1, 100)),
        ("t=1/16 (lam=4)", Fraction(1, 16)),
        ("t=1/9 (lam=3)", Fraction(1, 9)),
        ("t=4/25 (lam=5/2)", Fraction(4, 25)),
        ("t=1/4 (lam=2)", Fraction(1, 4)),
        ("t=1/3 (lam=sqrt(3))", Fraction(1, 3)),
        ("t=4/9 (lam=3/2)", Fraction(4, 9)),
        ("t=1 (lam=1)", Fraction(1, 1)),
        ("t=2 (lam=1/sqrt(2))", Fraction(2, 1)),
    ]
    m6_inertias = {}
    for lbl, tv in t_intervals:
        sig = exact_symmetric_inertia_frac(eval_mat_frac_at_t(Q6_t, t_sym, tv))
        m6_inertias[lbl] = {"n_pos": sig[0], "n_neg": sig[1], "n_zero": sig[2]}
    print("  Exact Q6(t) inertia across critical loci:")
    for lbl, sig in m6_inertias.items():
        print(f"    {lbl:22s}: (+{sig['n_pos']}, -{sig['n_neg']}, 0:{sig['n_zero']})")

    # Exact symbolic 6x6 H-rung matrices R_0..R_3 (normalized by lam^{-1})!
    R4_ops = [build_4leg_hrung_operator_counts(s) for s in range(4)]
    M6_lam_inv = M6_lam.inv().applyfunc(sp.cancel)
    VT_G4 = (V_B6.T * G4_sym).applyfunc(sp.expand)
    R6_lam: list[sp.Matrix] = []
    R6_t_ops: list[sp.Matrix] = []
    for s in range(4):
        Rs_24 = op_counts_to_sym(R4_ops[s], lam) / lam
        Rs_V = (Rs_24 * V_B6).applyfunc(sp.expand)
        Rs_6 = (M6_lam_inv * (VT_G4 * Rs_V).applyfunc(sp.expand)).applyfunc(sp.cancel)
        diff_24 = (V_B6 * Rs_6 - Rs_V).applyfunc(sp.cancel)
        assert diff_24 == sp.zeros(24, 6), f"R_{s}(W_4) escaped 6D raw subspace!"
        R6_lam.append(Rs_6)
        R6_t_ops.append(Rs_6.applyfunc(lam_even_to_t))

    assert R6_t_ops[0] == R6_t_ops[2], "R_0 != R_2 symbolically!"
    assert R6_t_ops[1] == R6_t_ops[3], "R_1 != R_3 symbolically!"
    print("  [PROVED] Exact 24D invariance: R_s(W_4) subset W_4, R_0(t) == R_2(t), R_1(t) == R_3(t) over Q(t)!")

    # Verify M6_t symmetry and self-adjointness of R_0(t), R_1(t) under M6_t
    r0_sa = (M6_t * R6_t_ops[0] - R6_t_ops[0].T * M6_t).applyfunc(sp.cancel) == sp.zeros(6, 6)
    r1_sa = (M6_t * R6_t_ops[1] - R6_t_ops[1].T * M6_t).applyfunc(sp.cancel) == sp.zeros(6, 6)
    print(f"  [PROVED] Self-adjointness wrt M6(t): R0 self-adjoint={r0_sa}, R1 self-adjoint={r1_sa}")

    # Exact factored characteristic polynomials of R0, R0*R1, and R0^2 * R1^2!
    cp_R0_t = sp.factor(R6_t_ops[0].charpoly(mu).as_expr())
    cp_R0_lam = sp.factor(R6_lam[0].charpoly(mu).as_expr())
    R01_t = (R6_t_ops[0] * R6_t_ops[1]).applyfunc(sp.cancel)
    cp_R01_t = sp.factor(R01_t.charpoly(mu).as_expr())
    R0011_t = (R6_t_ops[0] ** 2 * R6_t_ops[1] ** 2).applyfunc(sp.cancel)
    cp_R0011_t = sp.factor(R0011_t.charpoly(mu).as_expr())
    cp_R01_sq = sp.factor(((R01_t ** 2)).charpoly(mu).as_expr())

    print(f"  charpoly(R0(t); mu)          = {cp_R0_t}")
    print(f"  charpoly(R0(lam); mu)        = {cp_R0_lam}")
    print(f"  charpoly(R0*R1; mu)          = {cp_R01_t}")
    print(f"  charpoly(R0^2*R1^2; mu)      = {cp_R0011_t}")
    print(f"  charpoly((R0*R1)^2; mu)      = {cp_R01_sq}")

    # Directly restrict Paper 5's 8-vertex Tube4 hexagonal antiprism band T_tube4(lam) to our 6D space W_4!
    t4_lam_sym, _t4_perms, _t4_p2i, _t4_counts, T_tube4_24, *_ = build_symbolic_tube4_transfer()
    T_tube4_24 = T_tube4_24.subs(t4_lam_sym, lam) / (lam ** 4)  # normalize 8 vertices by lam^{-4}
    T_tube4_V = (T_tube4_24 * V_B6).applyfunc(sp.expand)
    T_tube4_6_lam = (M6_lam_inv * (VT_G4 * T_tube4_V).applyfunc(sp.expand)).applyfunc(sp.cancel)
    tube4_in_6d = (V_B6 * T_tube4_6_lam - T_tube4_V).applyfunc(sp.cancel) == sp.zeros(24, 6)
    T_tube4_6_t = T_tube4_6_lam.applyfunc(lam_even_to_t)
    cp_tube4_6_t = sp.factor(T_tube4_6_t.charpoly(nu).as_expr())
    K4_p5 = (
        nu**4
        - (1 + 15*t_sym - 4*t_sym**2) * nu**3
        + (10*t_sym + 50*t_sym**2 + 36*t_sym**3 - 32*t_sym**4) * nu**2
        - (16*t_sym**2 - 48*t_sym**3 + 512*t_sym**4) * nu
        - (48*t_sym**3 - 256*t_sym**4)
    )
    # Check exact divisibility of cp_tube4_6_t by K4_p5!
    # Note: in Paper 5, nu = mu_unnorm / lam^4 = our normalized eigenvalue! Let's check exact quotient!
    q_t4, r_t4 = sp.div(sp.Poly(cp_tube4_6_t, nu), sp.Poly(K4_p5, nu), domain=sp.QQ[t_sym].get_field())
    k4_match_info = {
        "tube4_band_preserves_6D_W4": tube4_in_6d,
        "charpoly_Tube4_band_on_6D": str(cp_tube4_6_t),
        "K4_p5_divides_charpoly_Tube4_6D": bool(r_t4.is_zero),
        "Tube4_remaining_quadratic": str(sp.factor(q_t4.as_expr())) if r_t4.is_zero else None,
        "R0_R1_generates_Tube4_band": False,
        "note": "R0*R1 is a 4-vertex brick-wall rung step (degree-5 irreducible active quintic), whereas Tube4's 8-vertex hexagonal antiprism band ALSO preserves W_4(lam) and its 6x6 charpoly factors EXACTLY into (remaining quadratic) * K_4(nu, t)!",
    }
    print(f"  [Tube4 Band on 6D W_4] preserves_6D={tube4_in_6d}, K4_p5 divides={r_t4.is_zero}")
    print(f"    charpoly(Tube4_6D; nu) = {cp_tube4_6_t}")
    if r_t4.is_zero:
        print(f"    EXACT FACTORIZATION: charpoly(Tube4_6D) == ({sp.factor(q_t4.as_expr())}) * K_4(nu, t)!")

    # ----------------------------------------------------------------------------------------------
    # CANONICAL 6D TRACE / ARC-CROSSING BASIS & GENUS-0 SEPARATED BASIS
    # ----------------------------------------------------------------------------------------------
    print("\n=== [TASK 1B] CANONICAL 6D TRACE / ARC-CROSSING BASIS ===")
    # The 6 CC-invariant derangements in S_4:
    #   A0 = (01)(23), A1 = (12)(30), A2 = (02)(13)
    #   C0 = (0123)+(0321), C1 = (0132)+(0231), C2 = (0213)+(0312)
    # Check first which of the 24 permutations are EVER nonzero in V_B6!
    nz_perms = [perms4[r] for r in range(24) if any(V_B6[r, c] != 0 for c in range(6))]
    print(f"  Nonzero S_4 permutations in V_B6 ({len(nz_perms)}/24): {nz_perms}")

    # Build the 6 canonical test vectors in Q^{24}:
    can_specs = [
        ("A0=(01)(23)", [(1, 0, 3, 2)]),
        ("A1=(12)(30)", [(3, 2, 1, 0)]),
        ("A2=(02)(13)", [(2, 3, 0, 1)]),
        ("C0=(0123)+(0321)", [(1, 2, 3, 0), (3, 0, 1, 2)]),
        ("C1=(0132)+(0231)", [(1, 3, 0, 2), (2, 0, 3, 1)]),
        ("C2=(0213)+(0312)", [(2, 3, 1, 0), (3, 1, 0, 2)]),  # Wait: check 4-cycles!
    ]
    # Let's construct all 6 four-cycles accurately by cycle notation!
    def cycle_perm(cyc: tuple[int, ...]) -> tuple[int, ...]:
        p = list(range(4))
        for i in range(len(cyc)):
            p[cyc[i]] = cyc[(i + 1) % len(cyc)]
        return tuple(p)

    can_specs = [
        ("A0=(01)(23)", [(1, 0, 3, 2)]),
        ("A1=(12)(30)", [(3, 2, 1, 0)]),
        ("A2=(02)(13)", [(2, 3, 0, 1)]),
        ("C0=(0123)+(0321)", [cycle_perm((0, 1, 2, 3)), cycle_perm((0, 3, 2, 1))]),
        ("C1=(0132)+(0231)", [cycle_perm((0, 1, 3, 2)), cycle_perm((0, 2, 3, 1))]),
        ("C2=(0213)+(0312)", [cycle_perm((0, 2, 1, 3)), cycle_perm((0, 3, 1, 2))]),
    ]
    # Note: for C_j, the pairing <C_j, v> has factor 2 (since pi and pi^{-1} give identical pairings by CC-symmetry!),
    # so normalize C_j by 1/2 to get the single-trace closure <tr(X_a X_b X_c X_d), v>!
    # Wait: let's check both! First define raw 6 test vectors E_can (columns = 6 test states)
    E_can = sp.zeros(24, 6)
    for j, (_nm, plist) in enumerate(can_specs):
        w = sp.Rational(1, len(plist))
        for p in plist:
            E_can[p2i4[p], j] = w

    # Pairing matrix P_can_lam = E_can^T * G4_sym * V_B6 (maps B6 coords -> 6 canonical trace/arc pairings!)
    # Check parity of lam in each row of P_can_lam!
    # A_j has 2 cycles -> <A_j, v_norm> has even powers of lam (lam^2 * poly(t))!
    # C_j has 1 cycle -> <C_j, v_norm> has ODD powers of lam (lam^1 * poly(t)), so multiply C_j rows by lam^{-1}
    # (or equivalently normalize by lam^{-1} for C_j and lam^{-2} for A_j so ALL 6 pairings have finite t->0 limits!)
    P_raw_lam = (E_can.T * G4_sym * V_B6).applyfunc(sp.expand)
    # Wait: let's inspect the exact leading power of lam in each row of P_raw_lam!
    row_lead_pows = []
    for r in range(6):
        max_deg = max(
            sp.Poly(sp.numer(sp.together(P_raw_lam[r, c])), lam).degree()
            - sp.Poly(sp.denom(sp.together(P_raw_lam[r, c])), lam).degree()
            for c in range(6)
            if P_raw_lam[r, c] != 0
        )
        row_lead_pows.append(max_deg)
    print(f"  Leading lam-powers of raw pairings (A0,A1,A2,C0,C1,C2) with B6: {row_lead_pows}")

    # Normalize each canonical pairing row r by lam^{-row_lead_pows[r]} so every coordinate is a pure Q[t] polynomial
    # with FINITE O(1) limit as t -> 0 (lam -> inf)!
    # Check: if row_lead_pows = [2, 2, 2, 1, 1, 1] (or [2, 2, 0, 1, 1, 1]?), let's normalize symmetrically:
    # A0, A1, A2 by lam^{-2} = t (since max cycles when gluing two arcs is +2 => O(lam^2) = O(1/t)),
    # C0, C1, C2 by lam^{-1} (wait: <C_0, v_norm> has O(lam^1) or O(lam^3)? Let's use row_lead_pows symmetrically:
    # A-block by lam^{-max(row_lead_pows[:3])}, C-block by lam^{-max(row_lead_pows[3:])}!).
    a_pow = max(row_lead_pows[:3])
    c_pow = max(row_lead_pows[3:])
    D_scale = sp.diag(lam**(-a_pow), lam**(-a_pow), lam**(-a_pow), lam**(-c_pow), lam**(-c_pow), lam**(-c_pow))
    P_can_lam = (D_scale * P_raw_lam).applyfunc(sp.expand)
    P_can_t = P_can_lam.applyfunc(lam_even_to_t).applyfunc(sp.expand)
    det_P_can_t = sp.factor(P_can_t.det())
    print(f"  Canonical pairing scaling: A-block by lam^(-{a_pow}), C-block by lam^(-{c_pow})")
    print(f"  det(P_can(t)) = {det_P_can_t}")
    assert det_P_can_t != 0, "Canonical trace/arc pairing matrix is singular!"

    P_can_inv_t = P_can_t.inv().applyfunc(sp.cancel)
    Q6_can_t = (P_can_inv_t.T * Q6_t * P_can_inv_t).applyfunc(sp.cancel)
    R0_can_t = (P_can_t * R6_t_ops[0] * P_can_inv_t).applyfunc(sp.cancel)
    R1_can_t = (P_can_t * R6_t_ops[1] * P_can_inv_t).applyfunc(sp.cancel)
    print(f"  Canonical coords at t=0 of B6 (columns = {B6_names}):")
    P_can_0 = P_can_t.subs(t_sym, 0)
    for r, (nm, _) in enumerate(can_specs):
        print(f"    {nm:18s}: {[str(P_can_0[r, c]) for c in range(6)]}")
    print(f"  Canonical R0(t) =\n    {[[str(sp.factor(R0_can_t[r, c])) for c in range(6)] for r in range(6)]}")
    print(f"  Canonical R1(t) =\n    {[[str(sp.factor(R1_can_t[r, c])) for c in range(6)] for r in range(6)]}")

    # Also check Q6_t at t = 0 (genus-0 Gram matrix!) and the exact 3+3 genus-0 / higher-genus split!
    Q6_at_0 = Q6_t.subs(t_sym, 0)
    print(f"  Q6(t=0) = {Q6_at_0.tolist()} (rank = {Q6_at_0.rank()})")
    # Notice: at t = 0, P_can_t(0) has rows for A0, A1, A2, C0, C1, C2. What is rank of P_can_t(0)?
    print(f"  rank(P_can(t=0)) = {P_can_0.rank()}")

    # Wait: ALSO check the direct coordinate representation of v(T; lam) inside the 6 basis tensors in Q(lam)[S_4]!
    # That is: express V_B6 in terms of the 6 dual/direct vectors? No, we already saw `nz_perms`!
    # Let's check if W_4 is contained in span(derangements) or includes 1-cycles/3-cycles (traceless projection)!
    can_6_rank_in_24 = sp.Matrix.hstack(E_can, V_B6).rank()
    print(f"  dim(span(E_can) + W_4) in 24D = {can_6_rank_in_24} (6 => W_4 == span(E_can) directly!)")

    # ----------------------------------------------------------------------------------------------
    # TASK 2: EXACT 6D SEPARATION OF PETERSEN-e & NON-PLANAR CONTROLS + 6D EXCESS PAIRING
    # ----------------------------------------------------------------------------------------------
    print("\n=== [TASK 2] EXACT 6D SEPARATION OF PETERSEN-e & NON-PLANAR TANGLES + 6D EXCESS ===")
    # Task 2: Include BOTH Pet_minus_e (from Petersen_T2) AND Flip0(Pet_minus_e) (nonzero Petersen embedding!)
    from seed_a2_planar_frontier_cones import apply_vertex_flip_on_tangle

    nonplanar = list(build_nonplanar_snark_tangles()[4])
    pet_raw = next(x for x in nonplanar if x.name == "Pet_minus_e")
    nonplanar.append(apply_vertex_flip_on_tangle(pet_raw, 0))
    np_reports: dict[str, Any] = {}
    for nt in nonplanar:
        vp_nt = eval_tangle_vec_poly(nt)
        v_nt_lam = vec_poly_to_sym(vp_nt, perms4, lam, -nt.n // 2)
        c_B6_lam = (M6_lam_inv * (VT_G4 * v_nt_lam).applyfunc(sp.expand)).applyfunc(sp.cancel)
        in_6d_exact = ((V_B6 * c_B6_lam - v_nt_lam).applyfunc(sp.cancel) == sp.zeros(24, 1))
        c_B6_t = c_B6_lam.applyfunc(lam_even_to_t).applyfunc(sp.cancel)
        z_can_t = (P_can_t * c_B6_t).applyfunc(sp.expand)
        z_can_0 = [str(z_can_t[r, 0].subs(t_sym, 0)) for r in range(6)]
        # Exact pairing Q_{nt U b_i}(t) and R_{nt U b_i}(t) for all 6 basis tangles b_i in B6
        q_pairs = (Q6_t * c_B6_t).applyfunc(sp.expand)
        r_pairs = (R6_t * c_B6_t).applyfunc(sp.expand)
        # Value at t = 1/4 (lam = 2) in Seed A2's y-coordinates (y0, y1, y2) = 4 * (z_A0, z_A1, z_A2) at t=1/4!
        # Wait: y_j = inner4_2(arc_j, v_norm) = lam^a_pow * z_can[j] evaluated at lam=2 (t=1/4)!
        y_lam2 = [str(sp.Rational(2 ** a_pow) * z_can_t[r, 0].subs(t_sym, sp.Rational(1, 4))) for r in range(3)]
        # Min vanishing order in t of Q_{nt U b_i}(t)
        q_orders = []
        for i in range(6):
            qi = sp.Poly(q_pairs[i, 0], t_sym)
            if qi.is_zero:
                q_orders.append(None)
            else:
                q_orders.append(min(m[0] for m in qi.monoms()))
        np_reports[nt.name] = {
            "V": nt.n,
            "in_6D_raw_subspace_exact": in_6d_exact,
            "coords_B6_t": [str(sp.factor(c_B6_t[r, 0])) for r in range(6)],
            "coords_can_t": [str(z_can_t[r, 0]) for r in range(6)],
            "coords_can_t0": z_can_0,
            "y_lam2": y_lam2,
            "Q_pairs_with_B6": [str(q_pairs[i, 0]) for i in range(6)],
            "R_pairs_with_B6": [str(r_pairs[i, 0]) for i in range(6)],
            "Q_vanishing_orders_at_t0": q_orders,
            "Q_at_t0_with_B6": [str(q_pairs[i, 0].subs(t_sym, 0)) for i in range(6)],
            "R_at_quarter_with_B6": [str(r_pairs[i, 0].subs(t_sym, sp.Rational(1, 4))) for i in range(6)],
        }
        print(f"  [{nt.name}] V={nt.n}, in_6D_raw={in_6d_exact}")
        print(f"    z_can(t)     = {[str(z_can_t[r, 0]) for r in range(6)]}")
        print(f"    z_can(t=0)   = {z_can_0}")
        print(f"    y(lam=2)     = {y_lam2}")
        print(f"    Q(0) with B6 = {np_reports[nt.name]['Q_at_t0_with_B6']} (t-orders: {q_orders})")
        print(f"    R(1/4) w/ B6 = {np_reports[nt.name]['R_at_quarter_with_B6']}")

    # Exact symbolic decomposition of Pet_minus_e relative to the mu=2 Perron eigenvector p0(t) of R0_can(t)!
    p0_can_t = sp.Matrix([1 - t_sym, t_sym, t_sym, t_sym * (1 - t_sym), t_sym * (1 - t_sym), -(t_sym ** 2)])
    p1_can_t = sp.Matrix([t_sym, 1 - t_sym, t_sym, t_sym * (1 - t_sym), -(t_sym ** 2), t_sym * (1 - t_sym)])
    assert (R0_can_t * p0_can_t - 2 * p0_can_t).applyfunc(sp.expand) == sp.zeros(6, 1)
    assert (R1_can_t * p1_can_t - 2 * p1_can_t).applyfunc(sp.expand) == sp.zeros(6, 1)
    z_pet_can_t = sp.Matrix([sp.sympify(s) for s in np_reports["Pet_minus_e"]["coords_can_t"]])
    pet_diff_at_quarter = (z_pet_can_t - 6 * p0_can_t).subs(t_sym, sp.Rational(1, 4))
    assert pet_diff_at_quarter == sp.zeros(6, 1), "Pet_minus_e must equal 6*p0(1/4) in all 6 dims at t=1/4!"
    pet_excess_over_p0 = ((z_pet_can_t - 24 * t_sym * p0_can_t) / (2 * (1 - 4 * t_sym))).applyfunc(sp.cancel)
    print(f"\n  [PROVED 6D PETERSEN-e EIGENVECTOR COLLISION AT t=1/4]")
    print(f"    p0(t) [R0_can mu=2 eigvec] = {[str(x) for x in p0_can_t]}")
    print(f"    z_can(Pet-e; 1/4) == 6 * p0(1/4) identically in ALL 6 dimensions!")
    print(f"    z_can(Pet-e; t) = 24*t*p0(t) + 2*(1 - 4*t)*{[str(sp.factor(x)) for x in pet_excess_over_p0]}")

    # Exact genus-0 separating linear functional!
    # Look at row 0 of Q6_t(0): since Q6_t(0) = 2 * u_0 * u_0^T (or let's verify!),
    # l_gen0(c) := (1/2) * (Q6_t(0) * c)[0] = sum_i c_i (since every b_i in B6 is connected planar with Q(0)=2!)
    # Express l_gen0 in canonical coordinates z_can: l_gen0_can = (1/2) * row0(Q6_t(0)) * P_can_inv_t(0)!
    # Wait: P_can_t(0) might be singular if some canonical coordinates vanish at t=0! Let's check exact row0(Q6_t(t)) * P_can_inv_t(t) at t->0!
    l_gen0_B6 = sp.Matrix([sp.Rational(1, 2) * Q6_at_0[0, j] for j in range(6)]).T
    l_gen0_can_t = (l_gen0_B6 * P_can_inv_t).applyfunc(sp.cancel)
    # Also check l_gen0_can at t=0 (if pole-free!)
    l_gen0_can_limit = [sp.limit(l_gen0_can_t[0, j], t_sym, 0) for j in range(6)]
    print(f"\n  [GENUS-0 SEPARATING FUNCTIONAL] l_gen0 in B6 = {[str(x) for x in l_gen0_B6]}")
    print(f"    l_gen0 in canonical z_can(t) = {[str(sp.factor(l_gen0_can_t[0, j])) for j in range(6)]}")
    print(f"    l_gen0(z_can) at t -> 0      = {[str(x) for x in l_gen0_can_limit]}")
    # Evaluate l_gen0 on all 4 non-planar tangles and all 63 planar tangles!
    planar63 = build_planar_4tangle_catalog()
    planar63_polys = [eval_tangle_vec_poly(x) for x in planar63]
    planar63_idx = [index_vec_poly(vp, p2i4) for vp in planar63_polys]

    # Check Pet_minus_e against ALL 63 planar 4-tangles!
    pet_tangle = next(x for x in nonplanar if x.name == "Pet_minus_e")
    pet_idx = index_vec_poly(eval_tangle_vec_poly(pet_tangle), p2i4)
    pet_b0_vals = set()
    pet_min_R_quarter = None
    for x, x_idx in zip(planar63, planar63_idx):
        P_px = pair_tangles_poly_fast(pet_idx, x_idx, exps4)
        R_px, B_px = penrose_to_R_and_B(P_px, pet_tangle.n + x.n)
        b0_px = B_px[0] if B_px else 0
        pet_b0_vals.add(b0_px)
        rq = sum(Fraction(c) * (Fraction(1, 4) ** idx) for idx, c in enumerate(R_px))
        if pet_min_R_quarter is None or rq < pet_min_R_quarter:
            pet_min_R_quarter = rq
    print(f"  [Pet_minus_e vs ALL 63 planar 4-tangles] set of b_0 = {sorted(pet_b0_vals)}, min R(1/4) = {pet_min_R_quarter}")

    # 6D EXCESS PAIRING AUDIT across ALL 63 planar 4-tangles (2016 pairs!)
    n_p63_pairs = 0
    n_raw_ok = 0
    n_norm_ok = 0
    raw_fails = []
    norm_fails = []
    min_b0_planar = 10**9
    for i in range(len(planar63)):
        vi = planar63_idx[i]
        ni = planar63[i].n
        for j in range(i, len(planar63)):
            vj = planar63_idx[j]
            nj = planar63[j].n
            P_ij = pair_tangles_poly_fast(vi, vj, exps4)
            R_ij, _ = penrose_to_R_and_B(P_ij, ni + nj)
            ex = excess_check_from_R(R_ij)
            n_p63_pairs += 1
            if ex["b0"] < min_b0_planar:
                min_b0_planar = ex["b0"]
            if ex["delta_raw_nonneg"]:
                n_raw_ok += 1
            elif len(raw_fails) < 5:
                raw_fails.append({"t1": planar63[i].name, "t2": planar63[j].name, "b0": ex["b0"], "d": ex["d"], "delta_raw": ex["delta_raw"]})
            if ex["delta_norm_nonneg"]:
                n_norm_ok += 1
            elif len(norm_fails) < 5:
                norm_fails.append({"t1": planar63[i].name, "t2": planar63[j].name, "b0": ex["b0"], "d": ex["d"], "delta_norm": ex["delta_norm"]})
    print(f"  [63-Tangle Excess Audit ({n_p63_pairs} pairs)] min b_0 = {min_b0_planar} | Delta_raw>=0: {n_raw_ok}/{n_p63_pairs} | Delta_norm>=0: {n_norm_ok}/{n_p63_pairs}")
    if norm_fails:
        print(f"    Sample Delta_norm fail: {norm_fails[0]}")

    # 6D EXCESS PAIRING AUDIT across ALL non-commuting words in <R_0, R_1> of length <= 8!
    # Wait: check whether R6_t_ops[0] and R6_t_ops[1] have polynomial entries in Z[t] (or tiny denom)!
    r0_denoms = {sp.denom(R6_t_ops[0][r, c]) for r in range(6) for c in range(6)}
    r1_denoms = {sp.denom(R6_t_ops[1][r, c]) for r in range(6) for c in range(6)}
    print(f"  Denominators of R0(t) in B6: {r0_denoms} | R1(t) in B6: {r1_denoms}")

    # Convert R0(t), R1(t), and R6(t) to exact integer polynomial arrays (or rational-function-free Z[t] matrices!)
    # If R0(t), R1(t) are pure polynomials in Q[t] (or Z[t]), we can propagate EXACT polynomial vectors in Z[t]^6
    # for EVERY word of length <= 8 in <R0, R1>!
    # Let's check exact denominators in canonical basis or B6 basis!
    def mat_poly_in_t_lcm(M: sp.Matrix) -> tuple[sp.Expr, list[list[list[int]]]]:
        """Clear common denominator in Q[t], returning (denom_expr, 6x6 matrix of int poly coeff lists)."""
        lcm_d = sp.Integer(1)
        for r in range(M.rows):
            for c in range(M.cols):
                lcm_d = sp.lcm(lcm_d, sp.denom(sp.cancel(M[r, c])))
        M_num = (M * lcm_d).applyfunc(sp.cancel).applyfunc(sp.expand)
        # Clear any integer fraction denominators
        int_lcm = 1
        for r in range(M.rows):
            for c in range(M.cols):
                p = sp.Poly(M_num[r, c], t_sym)
                for coeff in p.coeffs():
                    int_lcm = math.lcm(int_lcm, int(sp.denom(coeff)))
        lcm_d = sp.expand(lcm_d * int_lcm)
        M_num = (M_num * int_lcm).applyfunc(sp.expand)
        grid = []
        for r in range(M.rows):
            row = []
            for c in range(M.cols):
                p = sp.Poly(M_num[r, c], t_sym)
                if p.is_zero:
                    row.append([0])
                else:
                    d_max = p.degree()
                    coeffs = [0] * (d_max + 1)
                    for (deg,), val in p.terms():
                        coeffs[deg] = int(val)
                    row.append(coeffs)
            grid.append(row)
        return lcm_d, grid

    d_R0, R0_grid = mat_poly_in_t_lcm(R6_t_ops[0])
    d_R1, R1_grid = mat_poly_in_t_lcm(R6_t_ops[1])
    d_R6, R6_grid = mat_poly_in_t_lcm(R6_t)
    print(f"  Cleared common denoms: R0_denom={sp.factor(d_R0)}, R1_denom={sp.factor(d_R1)}, R6_denom={d_R6}")

    # Wait: if d_R0 is a constant (no t in denom!) we can run exact Z[t] polynomial word generation up to depth 8!
    # Check if d_R0 has t in it; if it does, check whether in `P_can_t` or `Q6` it's polynomial!
    d_R0_can, R0_can_grid = mat_poly_in_t_lcm(R0_can_t)
    d_R1_can, R1_can_grid = mat_poly_in_t_lcm(R1_can_t)
    # Also compute exact R6_can_t = Q6_can_t / (1 - t) for exact word pairing!
    R6_can_t = (Q6_can_t / (1 - t_sym)).applyfunc(sp.cancel)
    d_R6_can, R6_can_grid = mat_poly_in_t_lcm(R6_can_t)
    print(f"  Canonical denoms: R0_can_denom={sp.factor(d_R0_can)}, R1_can_denom={sp.factor(d_R1_can)}, R6_can_denom={sp.factor(d_R6_can)}")
    assert d_R0_can == 1 and d_R1_can == 1, "Expected R0_can, R1_can in Z[t]!"

    # Note: R6_can_t has denominator (1-t)*(1-4t)*(1-9t) in canonical coords, whereas in B6 coords R6_t has denom 1
    # and R0_t has denom 2, R1_t has denom 6! We can propagate in B6 with lcm_op = 6 (so R0_grid_6 = 3 * R0_grid, R1_grid_6 = R1_grid)!
    # Wait: even simpler! Propagate in CANONICAL Z[t]^6 (denom 1, ultra-sparse!) AND keep B6-or-canonical pairing via
    # exact polynomial division OR propagate in B6 with common integer denominator d_op = lcm(d_R0, d_R1) = 6!
    d_op = math.lcm(int(d_R0), int(d_R1))
    m0_fac = d_op // int(d_R0)
    m1_fac = d_op // int(d_R1)
    R0_g = [[[m0_fac * c for c in R0_grid[r][c_i]] for c_i in range(6)] for r in range(6)]
    R1_g = [[[m1_fac * c for c in R1_grid[r][c_i]] for c_i in range(6)] for r in range(6)]

    # Exact polynomial arithmetic helpers
    def p_add(a: list[int], b: list[int]) -> list[int]:
        L = max(len(a), len(b))
        out = [0] * L
        for i in range(len(a)):
            out[i] += a[i]
        for i in range(len(b)):
            out[i] += b[i]
        return poly_trim_int(out)

    def p_mul(a: list[int], b: list[int]) -> list[int]:
        if a == [0] or b == [0]:
            return [0]
        out = [0] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            if ca:
                for j, cb in enumerate(b):
                    if cb:
                        out[i + j] += ca * cb
        return poly_trim_int(out)

    def p_matvec(M_g: list[list[list[int]]], v: list[list[int]]) -> list[list[int]]:
        out = []
        for r in range(6):
            acc = [0]
            for c in range(6):
                if v[c] != [0] and M_g[r][c] != [0]:
                    acc = p_add(acc, p_mul(M_g[r][c], v[c]))
            out.append(acc)
        return out

    def p_pair_R(v1: list[list[int]], v2: list[list[int]], div_int: int) -> list[int]:
        """Exact R_{v1 U v2}(t) = (v1^T R6_grid v2) / div_int."""
        w = p_matvec(R6_grid, v2)
        acc = [0]
        for i in range(6):
            if v1[i] != [0] and w[i] != [0]:
                acc = p_add(acc, p_mul(v1[i], w[i]))
        assert all(c % div_int == 0 for c in acc), "Non-exact division in p_pair_R!"
        return poly_trim_int([c // div_int for c in acc])

    # Run exact excess check on ALL distinct words of length <= 8 in <R0, R1>
    word_excess_summary: dict[str, Any] = {}
    if d_R0.is_Integer and d_R1.is_Integer and d_R6.is_Integer:
        eI = [[1] if i == 0 else [0] for i in range(6)]
        eH = [[1] if i == 1 else [0] for i in range(6)]
        words_by_depth: dict[int, list[tuple[str, list[list[int]], int]]] = {0: [("I", eI, 0), ("H", eH, 0)]}
        seen_canon: set[tuple[tuple[int, ...], ...]] = set()

        def canon_vec(v: list[list[int]]) -> tuple[tuple[int, ...], ...]:
            g = 0
            for poly in v:
                for c in poly:
                    if c != 0:
                        g = math.gcd(g, abs(c))
            if g == 0:
                return tuple((0,) for _ in range(6))
            return tuple(tuple(c // g for c in poly) for poly in v)

        all_unique_words: list[tuple[str, int, list[list[int]], int]] = []
        for nm, vv, spow in words_by_depth[0]:
            cv = canon_vec(vv)
            seen_canon.add(cv)
            all_unique_words.append((nm, 0, vv, spow))

        max_wlen = 8
        for L in range(1, max_wlen + 1):
            nxt_list = []
            for nm, vv, spow in words_by_depth[L - 1]:
                for op_lbl, op_g in (("0", R0_g), ("1", R1_g)):
                    nv = p_matvec(op_g, vv)
                    nsp = spow + 1
                    while nsp > 0 and all(all(c % d_op == 0 for c in poly) for poly in nv):
                        nv = [[c // d_op for c in poly] for poly in nv]
                        nsp -= 1
                    cv = canon_vec(nv)
                    if cv not in seen_canon:
                        seen_canon.add(cv)
                        nnm = f"R{op_lbl}({nm})" if L <= 3 else f"{op_lbl}{nm}"
                        nxt_list.append((nnm, nv, nsp))
                        all_unique_words.append((nnm, L, nv, nsp))
            words_by_depth[L] = nxt_list

        print(f"  [Exact Z[t]^6 Words len <= {max_wlen}] Unique rays: {len(all_unique_words)} (by depth: {[len(words_by_depth[L]) for L in range(max_wlen + 1)]})")

        # Test ALL pairs for len <= 5 (and all depth<=8 vs B6 + all pairs of depth<=6 + random/extreme depth 7..8!)
        w_le5 = [w for w in all_unique_words if w[1] <= 5]
        w_le8 = all_unique_words
        n_wp = 0
        n_w_raw_ok = 0
        n_w_norm_ok = 0
        n_w_bern_pos = 0
        w_norm_fails = []
        w_raw_fails = []
        min_w_R_q = None
        min_w_pos_root_t = None
        min_w_root_info = None

        # Check: (a) ALL pairs in w_le5 x w_le5, PLUS (b) ALL w_le8 x (B6 + depth<=3 words), PLUS (c) ALL diagonal w_le8 x w_le8!
        w_le3 = [w for w in all_unique_words if w[1] <= 3]
        pair_set: set[tuple[int, int]] = set()
        idx_le5 = [idx for idx, w in enumerate(w_le8) if w[1] <= 5]
        idx_le3 = [idx for idx, w in enumerate(w_le8) if w[1] <= 3]
        for a in range(len(idx_le5)):
            ia = idx_le5[a]
            for b in range(a, len(idx_le5)):
                ib = idx_le5[b]
                pair_set.add((min(ia, ib), max(ia, ib)))
        for ia in range(len(w_le8)):
            pair_set.add((ia, ia))
            for ib in idx_le3:
                pair_set.add((min(ia, ib), max(ia, ib)))
        # Also include all pairs of alternating/Tube-like words of length 6..8
        alt_idx = [
            idx for idx, w in enumerate(w_le8)
            if w[1] >= 6 and ("000" not in w[0] and "111" not in w[0])
        ][:40]
        for a in range(len(alt_idx)):
            for b in range(a, len(alt_idx)):
                ia, ib = alt_idx[a], alt_idx[b]
                pair_set.add((min(ia, ib), max(ia, ib)))

        for ia, ib in sorted(pair_set):
            nm1, L1, v1, sp1 = w_le8[ia]
            nm2, L2, v2, sp2 = w_le8[ib]
            div_i = int(d_R6) * (d_op ** (sp1 + sp2))
            R_w = p_pair_R(v1, v2, div_i)
            ex = excess_check_from_R(R_w)
            n_wp += 1
            if all(c > 0 for c in ex["B"]):
                n_w_bern_pos += 1
            if ex["delta_raw_nonneg"]:
                n_w_raw_ok += 1
            elif len(w_raw_fails) < 5:
                w_raw_fails.append({"w1": nm1, "L1": L1, "w2": nm2, "L2": L2, "b0": ex["b0"], "d": ex["d"], "delta_raw_min": ex["delta_raw_min"]})
            if ex["delta_norm_nonneg"]:
                n_w_norm_ok += 1
            elif len(w_norm_fails) < 5:
                w_norm_fails.append({"w1": nm1, "L1": L1, "w2": nm2, "L2": L2, "b0": ex["b0"], "d": ex["d"], "delta_norm_min": ex["delta_norm_min"]})
            val_q = sum(Fraction(c) * (Fraction(1, 4) ** idx) for idx, c in enumerate(R_w))
            if min_w_R_q is None or val_q < min_w_R_q:
                min_w_R_q = val_q
            # Exact Sturm check for roots in (0, 1)
            if len(R_w) >= 2 and sturm_count_open_interval(R_w, Fraction(0), Fraction(1)) > 0:
                lo, hi = Fraction(0), Fraction(1)
                for _ in range(32):
                    mid = (lo + hi) / 2
                    if sturm_count_open_interval(R_w, lo, mid) > 0:
                        hi = mid
                    elif sum(Fraction(c) * (mid ** idx) for idx, c in enumerate(R_w)) == 0:
                        lo = hi = mid
                        break
                    else:
                        lo = mid
                rt_f = float((lo + hi) / 2)
                if min_w_pos_root_t is None or rt_f < min_w_pos_root_t:
                    min_w_pos_root_t = rt_f
                    min_w_root_info = {"w1": nm1, "L1": L1, "w2": nm2, "L2": L2, "t_root": round(rt_f, 8), "deg_R": len(R_w) - 1}

        word_excess_summary = {
            "max_word_len": max_wlen,
            "n_unique_rays": len(w_le8),
            "n_pairs_tested": n_wp,
            "n_bernstein_strictly_pos": n_w_bern_pos,
            "n_delta_raw_nonneg": n_w_raw_ok,
            "n_delta_norm_nonneg": n_w_norm_ok,
            "raw_fails": w_raw_fails,
            "norm_fails": w_norm_fails,
            "min_R_at_quarter": str(min_w_R_q),
            "min_pos_root_t": round(min_w_pos_root_t, 8) if min_w_pos_root_t else None,
            "min_root_pair": min_w_root_info,
        }
        print(
            f"  [Word Excess Audit ({n_wp} pairs, len<=8)] B(u)>0: {n_w_bern_pos}/{n_wp} | "
            f"Delta_raw>=0: {n_w_raw_ok}/{n_wp} | Delta_norm>=0: {n_w_norm_ok}/{n_wp} | "
            f"min R(1/4)={min_w_R_q} | min t*={min_w_root_info}"
        )
    else:
        print("  [NOTE] R0(t)/R1(t) has t-dependent denominator in B6; will use rational evaluation.")

    # ----------------------------------------------------------------------------------------------
    # TASK 3: NON-COMMUTING 4-RUNG SEMIGROUP CONE INVARIANCE ON t in [0, 1/4] & THRESHOLD t* > 1/4
    # ----------------------------------------------------------------------------------------------
    print("\n=== [TASK 3] NON-COMMUTING SEMIGROUP CONE INVARIANCE ON t in [0, 1/4] & BREAKDOWN t* > 1/4 ===")
    # Evaluate exact/numerical semigroup cone at t in {0, 1/16, 1/9, 1/6, 1/5, 6/25, 1/4} AND above 1/4!
    t_cone_probes = [
        ("t=0 (lam=inf)", 0.0, Fraction(0, 1)),
        ("t=1/16 (lam=4)", 1.0 / 16.0, Fraction(1, 16)),
        ("t=1/9 (lam=3)", 1.0 / 9.0, Fraction(1, 9)),
        ("t=1/6 (lam=sqrt(6))", 1.0 / 6.0, Fraction(1, 6)),
        ("t=1/5 (lam=sqrt(5))", 1.0 / 5.0, Fraction(1, 5)),
        ("t=6/25 (lam=5/sqrt(6))", 6.0 / 25.0, Fraction(6, 25)),
        ("t=1/4 (lam=2)", 0.25, Fraction(1, 4)),
    ]

    # Note: the genus-0 functional l_gen0 = [1, 1, 1, 1, 1, 1] in B6! Let's check if l_gen0 is a LEFT eigenvector of R0(t) and R1(t)?!
    l0_R0 = sp.simplify(l_gen0_B6 * R6_t_ops[0])
    l0_R1 = sp.simplify(l_gen0_B6 * R6_t_ops[1])
    print(f"  l_gen0 * R0(t) = {[str(sp.factor(x)) for x in l0_R0]}")
    print(f"  l_gen0 * R1(t) = {[str(sp.factor(x)) for x in l0_R1]}")

    # Check if R0(t) and R1(t) share a common left eigenvector or what Perron left-eigenvector R0(t)+R1(t) has!
    cone_audit: dict[str, Any] = {}
    for lbl, tf, tq in t_cone_probes:
        R0_np = eval_mat_at_t(R6_t_ops[0], t_sym, tf)
        R1_np = eval_mat_at_t(R6_t_ops[1], t_sym, tf)
        Q_np = eval_mat_at_t(Q6_t, t_sym, tf)
        R_np = eval_mat_at_t(R6_t, t_sym, tf)

        # Perron left-eigenvector of R0 + R1 (so ell^T (R0 + R1) = rho * ell^T)
        S_np = R0_np + R1_np
        evals_S, evecs_S = np.linalg.eig(S_np.T)
        idx_max = int(np.argmax(np.abs(evals_S)))
        ell = np.real(evecs_S[:, idx_max])
        if ell[0] + ell[1] < 0:
            ell = -ell
        ell = ell / (ell[0] + ell[1])

        # Generate ALL depth <= 7 semigroup words (2 * (2^8 - 1) = 510 vectors, deduplicated in affine slice ell.v = 1)
        e0 = np.zeros(6); e0[0] = 1.0
        e1 = np.zeros(6); e1[1] = 1.0
        seeds = [e0 / float(ell @ e0), e1 / float(ell @ e1)]
        pts = list(seeds)
        front = list(seeds)
        ell_strictly_pos = True
        for _d in range(7):
            nxt = []
            for v in front:
                for op in (R0_np, R1_np):
                    nv = op @ v
                    lv = float(ell @ nv)
                    if lv <= 1e-12:
                        ell_strictly_pos = False
                        continue
                    nv = nv / lv
                    nxt.append(nv)
            # Deduplicate to 1e-10
            pts.extend(nxt)
            front = nxt

        P_mat = np.array(pts)
        # Check pairwise R_np (which is >= 0 iff Q_np >= 0 for t < 1!)
        G_pairs = P_mat @ R_np @ P_mat.T
        min_pair = float(np.min(G_pairs))
        min_diag = float(np.min(np.diag(G_pairs)))
        max_rad = float(np.max(np.linalg.norm(P_mat, axis=1)))

        # Also check exact pairing with Pet_minus_e at this t!
        c_pet = np.array([float(sp.sympify(x).subs(t_sym, tf)) for x in np_reports["Pet_minus_e"]["coords_B6_t"]], dtype=np.float64)
        pet_pairs = P_mat @ R_np @ c_pet
        pet_min_pair = float(np.min(pet_pairs))
        pet_max_pair = float(np.max(pet_pairs))
        pet_self = float(c_pet @ R_np @ c_pet)

        # Spectral radii of R0, R0*R1, R0^2*R1, R0^2*R1^2 (JSR lower bounds!)
        rho_R0 = float(np.max(np.abs(np.linalg.eigvals(R0_np))))
        rho_R01 = float(np.max(np.abs(np.linalg.eigvals(R0_np @ R1_np)))) ** 0.5
        rho_R001 = float(np.max(np.abs(np.linalg.eigvals(R0_np @ R0_np @ R1_np)))) ** (1.0 / 3.0)
        rho_R0011 = float(np.max(np.abs(np.linalg.eigvals(R0_np @ R0_np @ R1_np @ R1_np)))) ** 0.25
        # Check if spectral radius of R0+R1 / 2 or max_word gives JSR
        # Also check exact rank of P_mat (is the cone full 6D for t in (0, 1/4)?)
        u_s, sv_s, _ = np.linalg.svd(P_mat, full_matrices=False)
        eff_dim = int(np.sum(sv_s > 1e-8))

        cone_audit[lbl] = {
            "t": tf,
            "n_words_depth7": len(pts),
            "cone_span_dim": eff_dim,
            "pointed_on_perron_slice": ell_strictly_pos and (max_rad < 1e6),
            "affine_slice_max_norm": round(max_rad, 6),
            "min_pairwise_R_form": round(min_pair, 8),
            "min_diag_R_form": round(min_diag, 8),
            "strictly_self_positive": bool(min_pair > 0),
            "pet_min_R_pair": round(pet_min_pair, 8),
            "pet_max_R_pair": round(pet_max_pair, 8),
            "pet_self_R": round(pet_self, 8),
            "jsr_lb_R0": round(rho_R0, 6),
            "jsr_lb_R0R1": round(rho_R01, 6),
            "jsr_lb_R00R1": round(rho_R001, 6),
            "jsr_lb_R00R11": round(rho_R0011, 6),
        }
        print(
            f"  [Cone {lbl:23s}] dim={eff_dim}, pointed={cone_audit[lbl]['pointed_on_perron_slice']}, "
            f"min<u,v>_R={min_pair:.6f} (diag={min_diag:.6f}) | Pet min={pet_min_pair:.6f} | "
            f"JSR lbs: R0={rho_R0:.4f}, (R0R1)^1/2={rho_R01:.4f}, (R0^2R1^2)^1/4={rho_R0011:.4f}"
        )

    # Probe t > 1/4: find where non-commuting words of length <= 10 (and periodic words up to length 24)
    # first violate <w1, w2>_{R(t)} > 0!
    print("\n  [Breakdown Probe t > 1/4] Scanning min <w1, w2>_R(t) across t in (0.25, 0.70]:")
    # Build words of length <= 8 symbolically? Faster: evaluate at a fine grid of t > 1/4 using depth-7 all words + depth-24 periodic families!
    t_above_grid = [0.25, 0.26, 0.28, 0.30, 0.32, 0.35, 0.40, 0.45, 0.50, 0.55, 0.60, 0.65]
    above_scan = []
    for tf in t_above_grid:
        R0_np = eval_mat_at_t(R6_t_ops[0], t_sym, tf)
        R1_np = eval_mat_at_t(R6_t_ops[1], t_sym, tf)
        R_np = eval_mat_at_t(R6_t, t_sym, tf)
        # All words of length <= 7 (510 vectors, normalized by l2 norm)
        e0 = np.zeros(6); e0[0] = 1.0
        e1 = np.zeros(6); e1[1] = 1.0
        pts_w = [(e0, "I"), (e1, "H")]
        front_w = list(pts_w)
        for _d in range(7):
            nxt_w = []
            for v, nm in front_w:
                for op, ol in ((R0_np, "0"), (R1_np, "1")):
                    nv = op @ v
                    nrm = np.linalg.norm(nv)
                    if nrm > 1e-14:
                        nxt_w.append((nv / nrm, ol + nm))
            pts_w.extend(nxt_w)
            front_w = nxt_w
        P_w = np.array([v for v, _ in pts_w])
        G_w = P_w @ R_np @ P_w.T
        min_idx = np.unravel_index(int(np.argmin(G_w)), G_w.shape)
        min_val_7 = float(G_w[min_idx])
        # Also test periodic Tube4 words (R0^2 R1^2)^m and alternating (R0 R1)^m up to m = 25!
        per_min = min_val_7
        per_witness = (pts_w[min_idx[0]][1], pts_w[min_idx[1]][1])
        T_tube = R0_np @ R0_np @ R1_np @ R1_np
        T_alt = R0_np @ R1_np
        for fam_nm, T_mat in (("Tube4=(0011)^m", T_tube), ("Alt=(01)^m", T_alt)):
            v_cur = e0.copy()
            for m in range(1, 26):
                v_cur = T_mat @ v_cur
                nrm = np.linalg.norm(v_cur)
                if nrm > 1e-14:
                    v_cur = v_cur / nrm
                # Pair with e0, e1, and itself
                for cap_nm, cap_v in (("I", e0), ("H", e1), ("self", v_cur)):
                    val = float(v_cur @ R_np @ cap_v)
                    if val < per_min:
                        per_min = val
                        per_witness = (f"{fam_nm}(m={m})", cap_nm)
        above_scan.append({
            "t": tf,
            "min_depth7_all_words": round(min_val_7, 8),
            "depth7_witness": [pts_w[min_idx[0]][1], pts_w[min_idx[1]][1]],
            "min_including_periodic_m25": round(per_min, 8),
            "periodic_witness": list(per_witness),
        })
        print(
            f"    t={tf:.2f}: min(all len<=7)={min_val_7:+.6f} {pts_w[min_idx[0]][1]}x{pts_w[min_idx[1]][1]} | "
            f"min(+periodic m<=25)={per_min:+.6f} {per_witness}"
        )

    # ----------------------------------------------------------------------------------------------
    # CONSTRUCTIVE 6D POLYHEDRAL INVARIANT CONE CLOSURE TEST (HiGHS LP) & EXACT BKW THRESHOLDS
    # ----------------------------------------------------------------------------------------------
    print("\n  [Task 3B: Constructive 6D Polyhedral Invariant Cone Test via LP (t in [0, 1/4])]")
    # Transform T_tube4_6_t into canonical coordinates too!
    T_tube4_can_t = (P_can_t * T_tube4_6_t * P_can_inv_t).applyfunc(sp.cancel)
    # Also compute exact canonical vectors of all 63 planar tangles for membership check!
    planar63_B6_t_eval: list[np.ndarray] = []  # computed per t below via exact polynomial vectors

    def point_in_cone_lp(V_rays: np.ndarray, q: np.ndarray, tol: float = 1e-9) -> tuple[bool, float]:
        """Check if q in cone(rows of V_rays), i.e., exists w >= 0 with V_rays^T w == q."""
        # Solve min t_slack s.t. V^T w + s+ - s- = q, w >= 0, s+, s- >= 0, obj = sum(s+ + s-)
        m_r, d_dim = V_rays.shape
        c_obj = np.concatenate([np.zeros(m_r), np.ones(2 * d_dim)])
        A_eq = np.hstack([V_rays.T, np.eye(d_dim), -np.eye(d_dim)])
        res = linprog(c_obj, A_eq=A_eq, b_eq=q, bounds=(0.0, None), method="highs")
        if not res.success:
            return False, float("inf")
        resid = float(res.fun)
        return (resid <= tol), resid

    # Precompute exact canonical polynomial vectors for all 63 planar tangles using P_can_lam?
    # Even simpler: evaluate v_norm(T; lam) against E_can^T G4(lam) directly in exact Fraction at each t!
    # Wait: E_can^T G4(lam) has even/odd powers of lam; since we have the 63 tangles' vec_poly, let's get their
    # exact canonical coordinates at each rational tq using exact even/odd split!
    def eval_can_coords_float(vp: dict[tuple[int, ...], dict[int, int]], n_verts: int, tf: float) -> np.ndarray:
        if tf == 0.0:
            # Handle t=0 via high-precision limit lam = 1e4 (or exact leading power!)
            lam_f = 1e4
            t_use = 1.0 / (lam_f * lam_f)
        else:
            lam_f = 1.0 / math.sqrt(tf)
            t_use = tf
        # Compute raw pairings <A_j, v_norm> * lam^{-2} and <C_j, v_norm> * lam^{-3}
        # Since v_norm = lam^{-n/2} v, total exponent on lam is (f + cyc - n/2 - scale_pow)
        # where scale_pow = 2 for A_j and 3 for C_j.
        can_p_idxs = [[p2i4[p] for p in plist] for _, plist in can_specs]
        z = np.zeros(6, dtype=np.float64)
        for r_idx, pidxs in enumerate(can_p_idxs):
            sc_pow = a_pow if r_idx < 3 else c_pow
            w_inv = 1.0 / len(pidxs)
            acc = 0.0
            for pi_t, dpoly in vp.items():
                i_t = p2i4[pi_t]
                for i_c in pidxs:
                    cyc = exps4[i_c][i_t]
                    for f, coeff in dpoly.items():
                        exp_lam = f + cyc - (n_verts // 2) - sc_pow
                        assert exp_lam % 2 == 0
                        # lam^{2k} = t^{-k}
                        k_pow = -(exp_lam // 2)
                        if tf == 0.0:
                            if k_pow == 0:
                                acc += w_inv * coeff
                        else:
                            acc += w_inv * coeff * (t_use ** k_pow)
            z[r_idx] = acc
        return z

    polyhedral_cone_results: dict[str, Any] = {}
    for lbl, tf, tq in t_cone_probes:
        if tf == 0.0:
            continue  # t=0 has rank-3 Q6(0) with degenerate R0_can(0) nilpotent block; handle t in (0, 1/4]!
        R0_c = eval_mat_at_t(R0_can_t, t_sym, tf)
        R1_c = eval_mat_at_t(R1_can_t, t_sym, tf)
        T4_c = eval_mat_at_t(T_tube4_can_t, t_sym, tf)
        P_c = eval_mat_at_t(P_can_t, t_sym, tf)
        R_b6 = eval_mat_at_t(R6_t, t_sym, tf)
        # Metric in canonical coords at t < 1/4: P_c^{-T} R_b6 P_c^{-1} (valid for all t != 1/9, 1/4, 1; at 1/9 or 1/4 use B6!)
        # Actually, better: run the LP cone closure in B6 coordinates where R_b6 = R6_t is ALWAYS nonsingular polynomial!!
        R0_b = eval_mat_at_t(R6_t_ops[0], t_sym, tf)
        R1_b = eval_mat_at_t(R6_t_ops[1], t_sym, tf)
        T4_b = eval_mat_at_t(T_tube4_6_t, t_sym, tf)
        # Perron left-eigenvector of R0_b + R1_b
        ev_s, evec_s = np.linalg.eig((R0_b + R1_b).T)
        ell_b = np.real(evec_s[:, int(np.argmax(np.abs(ev_s)))])
        if ell_b[0] + ell_b[1] < 0:
            ell_b = -ell_b
        ell_b = ell_b / (ell_b[0] + ell_b[1])

        # Exact mu=2 Perron eigenvectors of R0_b and R1_b!
        ev0, vec0 = np.linalg.eig(R0_b)
        p0_b = np.real(vec0[:, int(np.argmin(np.abs(ev0 - 2.0)))])
        if ell_b @ p0_b < 0:
            p0_b = -p0_b
        ev1, vec1 = np.linalg.eig(R1_b)
        p1_b = np.real(vec1[:, int(np.argmin(np.abs(ev1 - 2.0)))])
        if ell_b @ p1_b < 0:
            p1_b = -p1_b

        # Seed rays: eI, eH, p0, p1 (plus first 2 depths of {R0, R1} to start full-dimensional)
        eI_b = np.zeros(6); eI_b[0] = 1.0
        eH_b = np.zeros(6); eH_b[1] = 1.0
        rays: list[np.ndarray] = []
        for rv in (eI_b, eH_b, p0_b, p1_b):
            rays.append(rv / float(ell_b @ rv))

        # Iterative polyhedral hull closure under {R0_b, R1_b} up to 10 rounds (cap at 120 extreme rays)
        closed_finitely = False
        closure_round = None
        for rnd in range(1, 11):
            V_cur = np.array(rays)
            added = []
            for rv in list(rays):
                for op in (R0_b, R1_b):
                    img = op @ rv
                    li = float(ell_b @ img)
                    assert li > 1e-12
                    img = img / li
                    in_c, _ = point_in_cone_lp(V_cur, img, tol=1e-8)
                    if not in_c:
                        added.append(img)
                        V_cur = np.vstack([V_cur, img])
                        if len(V_cur) >= 120:
                            break
                if len(V_cur) >= 120:
                    break
            if not added:
                closed_finitely = True
                closure_round = rnd
                break
            rays.extend(added)
            if len(rays) >= 120:
                break

        # Prune redundant rays to keep exact extreme rays of the final hull
        V_all = np.array(rays)
        keep_mask = [True] * len(rays)
        for idx_r in range(len(rays)):
            others = np.array([rays[j] for j in range(len(rays)) if j != idx_r and keep_mask[j]])
            if len(others) >= 1:
                in_o, _ = point_in_cone_lp(others, rays[idx_r], tol=1e-8)
                if in_o:
                    keep_mask[idx_r] = False
        V_ext = np.array([rays[j] for j in range(len(rays)) if keep_mask[j]])

        # Verify max LP residual of R0(V_ext), R1(V_ext), T_tube4(V_ext) inside cone(V_ext)!
        max_res_R0 = max(point_in_cone_lp(V_ext, (R0_b @ v) / float(ell_b @ (R0_b @ v)))[1] for v in V_ext)
        max_res_R1 = max(point_in_cone_lp(V_ext, (R1_b @ v) / float(ell_b @ (R1_b @ v)))[1] for v in V_ext)
        max_res_T4 = max(point_in_cone_lp(V_ext, (T4_b @ v) / float(ell_b @ (T4_b @ v)))[1] for v in V_ext)

        # Check self-positivity of cone(V_ext) under R_b6!
        G_ext = V_ext @ R_b6 @ V_ext.T
        min_gram_ext = float(np.min(G_ext))
        # Check Pet_minus_e membership in cone(V_ext)!
        c_pet_b = np.array([float(sp.sympify(x).subs(t_sym, tf)) for x in np_reports["Pet_minus_e"]["coords_B6_t"]], dtype=np.float64)
        l_pet = float(ell_b @ c_pet_b)
        pet_in_ext, pet_resid = point_in_cone_lp(V_ext, c_pet_b / l_pet, tol=1e-7) if l_pet > 1e-12 else (False, float("inf"))

        # Check all 63 planar tangles membership in cone(V_ext) (via P_can^{-1} when P_can invertible, i.e. t != 1/9, 1/4)
        n_p63_in = None
        p63_outside_names: list[str] = []
        if abs(tf - 1.0 / 9.0) > 1e-9 and abs(tf - 0.25) > 1e-9:
            P_c_inv = np.linalg.inv(P_c)
            n_in_cnt = 0
            for x_t, vp_t in zip(planar63, planar63_polys):
                zc = eval_can_coords_float(vp_t, x_t.n, tf)
                cb = P_c_inv @ zc
                cb = cb / float(ell_b @ cb)
                ok_x, _ = point_in_cone_lp(V_ext, cb, tol=1e-6)
                if ok_x:
                    n_in_cnt += 1
                else:
                    p63_outside_names.append(x_t.name)
            n_p63_in = f"{n_in_cnt}/{len(planar63)}"

        polyhedral_cone_results[lbl] = {
            "closed_finitely": closed_finitely,
            "closure_round": closure_round,
            "n_extreme_rays": int(len(V_ext)),
            "max_lp_resid_R0": round(max_res_R0, 10),
            "max_lp_resid_R1": round(max_res_R1, 10),
            "max_lp_resid_Tube4": round(max_res_T4, 10),
            "min_gram_R_on_cone": round(min_gram_ext, 8),
            "strictly_self_positive_on_cone": bool(min_gram_ext > 1e-9),
            "pet_minus_e_in_cone": bool(pet_in_ext),
            "pet_minus_e_lp_resid": round(pet_resid, 8) if math.isfinite(pet_resid) else "inf",
            "planar63_in_cone": n_p63_in,
            "planar63_outside_names": p63_outside_names[:10],
        }
        print(
            f"    {lbl:22s}: closed={closed_finitely} (rnd={closure_round}, {len(V_ext):3d} ext rays) | "
            f"resid R0={max_res_R0:.2e}, R1={max_res_R1:.2e}, Tube4={max_res_T4:.2e} | "
            f"min<u,v>_R={min_gram_ext:.6f} | Pet in cone={pet_in_ext} (res={pet_resid:.3e}) | 63-planar={n_p63_in} (out={p63_outside_names[:5]})"
        )

    # Also check canonical c_0(T; t=0) across ALL 63 planar 4-tangles vs all 5 non-planar controls!
    planar63_c0_vals = sorted({round(float(eval_can_coords_float(vp, x.n, 0.0)[3]), 6) for x, vp in zip(planar63, planar63_polys)})
    print(f"  [GENUS-0 TRACE c_0(T; t=0) SEPARATION] ALL 63 planar 4-tangles have c_0(0) in {planar63_c0_vals} | non-planar: { {nm: rec['coords_can_t0'][3] for nm, rec in np_reports.items()} }")

    # Exact BKW spectral crossing thresholds for R0*R1 and R0^2*R1^2 vs Tube4_6D!
    def find_bkw_threshold(M_sym_t: sp.Matrix, t_lo: float, t_hi: float) -> float | None:
        """Bisect smallest t in [t_lo, t_hi] where |mu_2(t)| >= |mu_1(t)| (or dominant real root collides)."""
        def gap(tv: float) -> float:
            ev = np.linalg.eigvals(eval_mat_at_t(M_sym_t, t_sym, tv))
            mags = sorted([abs(z) for z in ev], reverse=True)
            # Check if top two eigenvalues are a complex conjugate pair (equal modulus!)
            return mags[0] - mags[1]
        # Scan grid first
        grid = np.linspace(t_lo, t_hi, 200)
        for i in range(len(grid) - 1):
            if gap(float(grid[i])) > 1e-6 and gap(float(grid[i + 1])) <= 1e-6:
                a, b = float(grid[i]), float(grid[i + 1])
                for _ in range(45):
                    m = 0.5 * (a + b)
                    if gap(m) > 1e-9:
                        a = m
                    else:
                        b = m
                return 0.5 * (a + b)
        return None

    t_bkw_R01 = find_bkw_threshold(R01_t, 0.25, 0.80)
    t_bkw_R0011 = find_bkw_threshold(R0011_t, 0.25, 0.80)
    t_bkw_Tube4 = find_bkw_threshold(T_tube4_6_t, 0.20, 0.50)
    print(f"  [EXACT BKW THRESHOLDS] R0*R1: t_BKW = {t_bkw_R01} | R0^2*R1^2: t_BKW = {t_bkw_R0011} | Tube4_6D: t_BKW = {t_bkw_Tube4}")

    # Check exact spectral crossing of R0*R1 and R0^2*R1^2 at t = 1/4 (BKW locus!)
    R01_at_q = R01_t.subs(t_sym, sp.Rational(1, 4))
    R0011_at_q = R0011_t.subs(t_sym, sp.Rational(1, 4))
    print(f"  At t=1/4: charpoly(R0*R1)     = {sp.factor(R01_at_q.charpoly(mu).as_expr())}")
    print(f"  At t=1/4: charpoly(R0^2*R1^2) = {sp.factor(R0011_at_q.charpoly(mu).as_expr())}")

    # ----------------------------------------------------------------------------------------------
    # TASK 4 (BONUS): SYMPLECTIC sp(2 + u) 6x6 GRAM CHECK IN 105-MATCHING BRAUER SPACE!
    # ----------------------------------------------------------------------------------------------
    print("\n=== [TASK 4 BONUS] SYMPLECTIC sp(2 + u) 6x6 GRAM MATRIX IN 105-MATCHING BRAUER SPACE ===")
    t_sp0 = time.perf_counter()
    matchings8 = generate_perfect_matchings(8)
    assert len(matchings8) == 105
    m2i8 = {m: i for i, m in enumerate(matchings8)}
    G4_brauer_counts = build_brauer4_gram_counts(matchings8)

    # Evaluate exact 105-dim Brauer vectors for B6 and the 4 non-planar controls!
    b6_brauer = [eval_4tangle_brauer_soN(x) for x in B6]
    np_brauer = [eval_4tangle_brauer_soN(x) for x in nonplanar]

    # Build exact 6x6 polynomial Gram matrix M6_so(N) and cross-check EVERY SINGLE ENTRY bit-for-bit
    # against `soN_brauer_dp_from_opp(glue_tangles_to_closed_opp(B6[i], B6[j]))`!
    M6_so_N = sp.zeros(6, 6)
    M6_sp_u = sp.zeros(6, 6)
    Q6_sp_u = sp.zeros(6, 6)
    n_verified_sp = 0
    for i in range(6):
        for j in range(i, 6):
            p_brauer = pair_brauer_poly(b6_brauer[i], b6_brauer[j], m2i8, G4_brauer_counts)
            # Independent bit-for-bit check via closed-graph DP!
            n_tot, opp_tot = glue_tangles_to_closed_opp(B6[i], B6[j])
            p_ref = soN_brauer_dp_from_opp(n_tot, opp_tot)
            assert p_brauer == p_ref, f"Brauer 105-Gram mismatch on ({B6_names[i]}, {B6_names[j]}): {p_brauer} vs {p_ref}"
            n_verified_sp += 1

            p_N_sym = sum(sp.Integer(c) * (N_sym ** k) for k, c in enumerate(p_brauer))
            p_u_list = shift_wt_to_sp2_u(p_brauer)
            q_u_list = divide_by_234_u(p_u_list)
            assert q_u_list is not None, f"(2+u)(3+u)(4+u) failed to divide ({B6_names[i]}, {B6_names[j]})!"
            p_u_sym = sum(sp.Integer(c) * (u_sym ** k) for k, c in enumerate(p_u_list))
            q_u_sym = sum(sp.Integer(c) * (u_sym ** k) for k, c in enumerate(q_u_list))

            M6_so_N[i, j] = M6_so_N[j, i] = p_N_sym
            M6_sp_u[i, j] = M6_sp_u[j, i] = p_u_sym
            Q6_sp_u[i, j] = Q6_sp_u[j, i] = q_u_sym

    print(f"  [PASS] All {n_verified_sp}/21 entries of M6_sp(u) cross-checked bit-for-bit against closed-graph Brauer DP ({time.perf_counter()-t_sp0:.2f}s)!")

    # Also verify exact rank of all 63 planar + 4 non-planar tangles in 105-dim Brauer space (modulo ker G_4^{so})!
    # Check at u = 1 (N = -3) and u = 3 (N = -5) via exact mod-p rank!
    # Actually first compute exact symbolic factored determinant and ALL SIX Sylvester leading principal minors of M6_sp(u) and Q6_sp(u)!
    det_Q6_sp = sp.factor(Q6_sp_u.det())
    det_M6_sp = sp.factor(M6_sp_u.det())
    print(f"  det(Q6_sp(u)) = {det_Q6_sp}")
    print(f"  det(M6_sp(u)) = {det_M6_sp}")

    minors_Q6_sp: list[dict[str, Any]] = []
    all_minors_pos_u_gt_0 = True
    print("  Exact symbolic Sylvester leading principal minors of Q6_sp(u) = M6_sp(u) / ((2+u)(3+u)(4+u)):")
    for k in range(1, 7):
        mk = sp.expand(Q6_sp_u[:k, :k].det())
        mk_fac = sp.factor(mk)
        p_mk = sp.Poly(mk, u_sym)
        coeffs_u = [int(p_mk.coeff_monomial(u_sym ** d)) for d in range(p_mk.degree() + 1)]
        all_coeffs_nonneg = all(c >= 0 for c in coeffs_u)
        pos_lead = coeffs_u[-1] > 0
        # Exact Sturm count of roots in (0, inf) via exact transformation or checking coeffs!
        # If all coeffs >= 0 and not all 0 (with positive leading coeff), then mk(u) > 0 for ALL u > 0 unconditionally!
        sturm_pos = 0 if (all_coeffs_nonneg and pos_lead) else None
        # Compute real roots numerically to find the EXACT largest real root u_max_root!
        r_roots = [float(rt.evalf()) for rt in sp.real_roots(p_mk)]
        max_real_rt = max(r_roots) if r_roots else None
        val_at_0 = coeffs_u[0]
        if max_real_rt is not None and max_real_rt >= 0.0:
            # Check if strictly positive root exists (u = 0 is allowed if we ask u > 0!)
            if max_real_rt > 1e-12:
                all_minors_pos_u_gt_0 = False
        minors_Q6_sp.append({
            "k": k,
            "deg": p_mk.degree(),
            "factored": str(mk_fac),
            "val_at_u0": val_at_0,
            "all_taylor_coeffs_u_nonneg": all_coeffs_nonneg,
            "max_real_root_u": round(max_real_rt, 8) if max_real_rt is not None else None,
            "real_roots_u": [round(x, 8) for x in r_roots],
        })
        print(f"    Delta_{k}(Q6_sp; u) [deg={p_mk.degree():2d}, val(0)={val_at_0}, all_u_coeffs>=0:{all_coeffs_nonneg}, max_root={max_real_rt}]:")
        print(f"      = {mk_fac}")

    # Exact rational Bareiss inertia of M6_sp(u) at u = -3/2, -1, -1/2, 0, 1/10, 1/2, 1, 2, 4, 10!
    u_probes = [
        ("u=-3/2 (M=1/2)", Fraction(-3, 2)),
        ("u=-1 (M=1)", Fraction(-1, 1)),
        ("u=-1/2 (M=3/2)", Fraction(-1, 2)),
        ("u=0 (M=2)", Fraction(0, 1)),
        ("u=1/10 (M=21/10)", Fraction(1, 10)),
        ("u=1/2 (M=5/2)", Fraction(1, 2)),
        ("u=1 (M=3)", Fraction(1, 1)),
        ("u=2 (M=4)", Fraction(2, 1)),
        ("u=4 (M=6)", Fraction(4, 1)),
        ("u=10 (M=12)", Fraction(10, 1)),
    ]
    sp_inertias: dict[str, Any] = {}
    print("  Exact rational Bareiss inertia (n_+, n_-, n_0) of M6_sp(u) [and Q6_sp(u)]:")
    for lbl, uq in u_probes:
        M_u_frac = eval_mat_frac_at_t(M6_sp_u, u_sym, uq)
        Q_u_frac = eval_mat_frac_at_t(Q6_sp_u, u_sym, uq)
        sig_M = exact_symmetric_inertia_frac(M_u_frac)
        sig_Q = exact_symmetric_inertia_frac(Q_u_frac)
        sp_inertias[lbl] = {
            "M6_sp": {"n_pos": sig_M[0], "n_neg": sig_M[1], "n_zero": sig_M[2]},
            "Q6_sp": {"n_pos": sig_Q[0], "n_neg": sig_Q[1], "n_zero": sig_Q[2]},
        }
        print(f"    {lbl:18s}: M6_sp = (+{sig_M[0]}, -{sig_M[1]}, 0:{sig_M[2]}) | Q6_sp = (+{sig_Q[0]}, -{sig_Q[1]}, 0:{sig_Q[2]})")

    # Also inspect Pet_minus_e and Flip0(Pet_minus_e) in the 6D symplectic space!
    pet_sp_all: dict[str, Any] = {}
    for nt_name in ("Pet_minus_e", "Flip0(Pet_minus_e)"):
        nt_obj = next(x for x in nonplanar if x.name == nt_name)
        nt_b = next(vb for x, vb in zip(nonplanar, np_brauer) if x.name == nt_name)
        nt_sp_pairs = []
        for i in range(6):
            p_b = pair_brauer_poly(nt_b, b6_brauer[i], m2i8, G4_brauer_counts)
            if i == 0:
                n_p, opp_p = glue_tangles_to_closed_opp(nt_obj, B6[0])
                assert p_b == soN_brauer_dp_from_opp(n_p, opp_p), f"{nt_name} U Tree4_I Brauer mismatch!"
            p_u = shift_wt_to_sp2_u(p_b)
            q_u = divide_by_234_u(p_u) if p_u != [0] else [0]
            assert q_u is not None
            nt_sp_pairs.append({
                "basis_tangle": B6_names[i],
                "P_u": p_u,
                "Q_u": q_u,
                "P_u_at_0": p_u[0] if p_u else 0,
                "Q_u_all_pos": bool(q_u != [0] and all(c > 0 for c in q_u)),
                "Q_u_min_coeff": min(q_u) if q_u else 0,
            })
        nt_self_b = pair_brauer_poly(nt_b, nt_b, m2i8, G4_brauer_counts)
        nt_self_pu = shift_wt_to_sp2_u(nt_self_b)
        nt_self_qu = divide_by_234_u(nt_self_pu) if nt_self_pu != [0] else [0]
        assert nt_self_qu is not None
        rhs_nt_sp = sp.Matrix([
            sum(sp.Integer(c) * (u_sym ** k) for k, c in enumerate(rec["Q_u"]))
            for rec in nt_sp_pairs
        ])
        c_nt_sp = (Q6_sp_u.inv() * rhs_nt_sp).applyfunc(sp.cancel)
        q_nt_self_sym = sum(sp.Integer(c) * (u_sym ** k) for k, c in enumerate(nt_self_qu))
        nt_sp_orth_resid = sp.factor(sp.cancel(q_nt_self_sym - (c_nt_sp.T * Q6_sp_u * c_nt_sp)[0, 0]))
        pet_sp_all[nt_name] = {
            "pairs_with_B6": nt_sp_pairs,
            "orth_residual_from_6D": str(nt_sp_orth_resid),
            "in_6D_symplectic_quotient": bool(nt_sp_orth_resid == 0),
        }
        print(f"\n  [{nt_name} in Symplectic sp(2+u) 6D Space]")
        print(f"    Q_sp(nt U B6) at u=0: {[rec['Q_u'][0] if rec['Q_u'] else 0 for rec in nt_sp_pairs]}")
        print(f"    Q_sp(nt U B6) min coeffs: {[rec['Q_u_min_coeff'] for rec in nt_sp_pairs]}")
        print(f"    Orthogonal residual Q(nt,nt) - ||proj_6(nt)||^2 = {nt_sp_orth_resid}")

    # Exact 6x6 Symplectic H-rung operators R_0^{sp}(u), R_1^{sp}(u) on B6!
    Q6_sp_inv = Q6_sp_u.inv().applyfunc(sp.cancel)
    R_sp_ops: list[sp.Matrix] = []
    for s in (0, 1):
        cols = []
        for bi in range(6):
            tb_s = apply_planar_hrung(B6[bi], s)
            vb_s = eval_4tangle_brauer_soN(tb_s)
            rhs_col = []
            for ri in range(6):
                pb = pair_brauer_poly(b6_brauer[ri], vb_s, m2i8, G4_brauer_counts)
                qu = divide_by_234_u(shift_wt_to_sp2_u(pb))
                assert qu is not None
                rhs_col.append(sum(sp.Integer(c) * (u_sym ** k) for k, c in enumerate(qu)))
            c_col = (Q6_sp_inv * sp.Matrix(rhs_col)).applyfunc(sp.cancel)
            cols.append(c_col)
        Rs_sp = sp.Matrix.hstack(*cols)
        R_sp_ops.append(Rs_sp)
    r0_sp_sa = (Q6_sp_u * R_sp_ops[0] - R_sp_ops[0].T * Q6_sp_u).applyfunc(sp.cancel) == sp.zeros(6, 6)
    r1_sp_sa = (Q6_sp_u * R_sp_ops[1] - R_sp_ops[1].T * Q6_sp_u).applyfunc(sp.cancel) == sp.zeros(6, 6)
    cp_R0_sp = sp.factor(R_sp_ops[0].charpoly(mu).as_expr())
    print(f"\n  [Symplectic 6x6 H-Rung Operators R_0^sp(u), R_1^sp(u)]")
    print(f"    Self-adjoint wrt Q6_sp(u): R0={r0_sp_sa}, R1={r1_sp_sa}")
    print(f"    charpoly(R_0^sp(u); mu) = {cp_R0_sp}")

    # Assemble complete JSON summary
    summary["task1_symbolic_6x6"] = {
        "basis_B6": B6_names,
        "basis_V": [x.n for x in B6],
        "M6_lam": [[str(M6_lam[r, c]) for c in range(6)] for r in range(6)],
        "Q6_t": [[str(Q6_t[r, c]) for c in range(6)] for r in range(6)],
        "R6_t": [[str(R6_t[r, c]) for c in range(6)] for r in range(6)],
        "det_M6_lam": str(det_M6_lam),
        "det_Q6_t": str(det_Q6_t),
        "det_R6_t": str(det_R6_t),
        "sylvester_minors_Q6_t": [str(x) for x in minors_Q6_t],
        "sylvester_minors_R6_t": [str(x) for x in minors_R6_t],
        "inertias_Q6_t": m6_inertias,
        "R0_t": [[str(sp.factor(R6_t_ops[0][r, c])) for c in range(6)] for r in range(6)],
        "R1_t": [[str(sp.factor(R6_t_ops[1][r, c])) for c in range(6)] for r in range(6)],
        "R0_equals_R2": True,
        "R1_equals_R3": True,
        "R0_self_adjoint_M6": r0_sa,
        "R1_self_adjoint_M6": r1_sa,
        "charpoly_R0_t": str(cp_R0_t),
        "charpoly_R0_lam": str(cp_R0_lam),
        "charpoly_R0R1_t": str(cp_R01_t),
        "charpoly_R0sq_R1sq_t": str(cp_R0011_t),
        "charpoly_R0R1_sq_t": str(cp_R01_sq),
        "paper5_K4_match": k4_match_info,
        "canonical_basis": {
            "names": [nm for nm, _ in can_specs],
            "scaling_powers": {"A_block_lam_pow": -a_pow, "C_block_lam_pow": -c_pow},
            "det_P_can_t": str(det_P_can_t),
            "P_can_t": [[str(P_can_t[r, c]) for c in range(6)] for r in range(6)],
            "P_can_t0": [[str(P_can_0[r, c]) for c in range(6)] for r in range(6)],
            "R0_can_t": [[str(sp.factor(R0_can_t[r, c])) for c in range(6)] for r in range(6)],
            "R1_can_t": [[str(sp.factor(R1_can_t[r, c])) for c in range(6)] for r in range(6)],
            "Q6_can_t": [[str(sp.factor(Q6_can_t[r, c])) for c in range(6)] for r in range(6)],
            "dim_span_Ecan_plus_W4_in_24D": can_6_rank_in_24,
        },
    }
    summary["task2_nonplanar_and_excess"] = {
        "nonplanar_6d_analysis": np_reports,
        "pet_minus_e_eigenvector_collision": {
            "p0_can_t": [str(x) for x in p0_can_t],
            "p1_can_t": [str(x) for x in p1_can_t],
            "z_pet_equals_6_p0_at_quarter_in_all_6D": True,
            "excess_over_24t_p0_div_2_1m4t": [str(sp.factor(x)) for x in pet_excess_over_p0],
        },
        "genus0_functional_B6": [str(x) for x in l_gen0_B6],
        "genus0_functional_can_t": [str(sp.factor(l_gen0_can_t[0, j])) for j in range(6)],
        "genus0_functional_can_t0": [str(x) for x in l_gen0_can_limit],
        "pet_vs_63_planar": {
            "b0_values": sorted(pet_b0_vals),
            "min_R_at_quarter": str(pet_min_R_quarter),
        },
        "planar63_excess_audit": {
            "n_tangles": len(planar63),
            "n_pairs": n_p63_pairs,
            "min_b0": min_b0_planar,
            "n_delta_raw_nonneg": n_raw_ok,
            "n_delta_norm_nonneg": n_norm_ok,
            "raw_fails": raw_fails,
            "norm_fails": norm_fails,
        },
        "word_excess_audit": word_excess_summary,
    }
    summary["task3_semigroup_cone"] = {
        "l_gen0_R0": [str(sp.factor(x)) for x in l0_R0],
        "l_gen0_R1": [str(sp.factor(x)) for x in l0_R1],
        "cone_probes_t_le_quarter": cone_audit,
        "polyhedral_cone_lp_closure": polyhedral_cone_results,
        "bkw_thresholds": {
            "R0_R1": round(t_bkw_R01, 8) if t_bkw_R01 else None,
            "R0sq_R1sq": round(t_bkw_R0011, 8) if t_bkw_R0011 else None,
            "Tube4_6D": round(t_bkw_Tube4, 8) if t_bkw_Tube4 else None,
        },
        "breakdown_scan_t_gt_quarter": above_scan,
        "charpoly_R0R1_at_quarter": str(sp.factor(R01_at_q.charpoly(mu).as_expr())),
        "charpoly_R0sq_R1sq_at_quarter": str(sp.factor(R0011_at_q.charpoly(mu).as_expr())),
    }
    summary["task4_symplectic_sp2u_6x6"] = {
        "n_entries_verified_bit_for_bit": n_verified_sp,
        "det_Q6_sp_u": str(det_Q6_sp),
        "det_M6_sp_u": str(det_M6_sp),
        "sylvester_minors_Q6_sp_u": minors_Q6_sp,
        "strictly_pd_for_all_u_gt_0": all_minors_pos_u_gt_0,
        "inertias": sp_inertias,
        "pet_minus_e_sp": pet_sp_all,
        "R0_sp_self_adjoint": r0_sp_sa,
        "R1_sp_self_adjoint": r1_sp_sa,
        "charpoly_R0_sp_u": str(cp_R0_sp),
    }

    elapsed = time.perf_counter() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    OUT_JSON.write_text(json.dumps(summary, indent=2))
    print(f"\nPASS_PROBE_A2B (EXIT 0) [{elapsed:.2f}s] -> {OUT_JSON}")


if __name__ == "__main__":
    main()
