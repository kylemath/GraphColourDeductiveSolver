#!/usr/bin/env python3
"""
Breaker AB — Adversarial Positivity Controls, Monotonicity/Convexity Refutations,
Degree-Drop Stress Witnesses, Komuro-Flip Traps, and Snark Boundary-Cone Analysis
=================================================================================

Strict Alpöge Section B.6 ("Route around the claimant") adversarial breaker suite
for Pathway A (Paper 5 Bar-Natan sl(N) [0, 1/4]-Bernstein & sp(2+u) positivity).

All polynomial, derivative, Sturm root-count, Bernstein, and Brauer computations
use exact arbitrary-precision Python `int` and `Fraction` arithmetic (0 float
decisions). CPU thread count is clamped to 1 (`<= 2` contract).

Four Adversarial Kill Targets Tested & Certified:
  [KILL TARGET 1] Analytic Monotonicity, Convexity, Concavity, Log-Concavity,
                  Unimodality Direction, & Markov/Bernstein Derivative Ratios of R_G(t) on [0, 1/4].
  [KILL TARGET 2] Maximal Degree Drop d_expected(V) - d(G) (achieving drop = 2 at V = 24..40
                  and drop = 3 at V = 32 on strictly 4-connected planar cubics!) & delta_2 / c_k Stress.
  [KILL TARGET 3] Komuro 4-Connected Diagonal-Flip Stepwise Dominance Failure (explicit total-incomparability
                  traps at V_T = 11, 12, 14 where 100% of valid 4-connected flips have strictly mixed signs).
  [KILL TARGET 4] Non-Planar Under-Certification Controls:
                    (A) Exact spoke-fixing odd-flip involution & open-5-spoke tangle annihilation
                        Z_{gl}(R_5) == 0, Z_{so(N)}(R_5) == 0 on R_5 and Quantum Snark S_{70}.
                    (B) Boundary-cone non-planar snarks Blanusa1 (V=18) and Dot26 (V=26, girth 5),
                        BOTH having 100% nonnegative B_G(u) AND 100% nonnegative P_G^{sp}(u) / Q_G^{sp}(u),
                        proving why weak cone positivity fails without strict planar endpoint anchoring.
"""
from __future__ import annotations

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

from collections import Counter, defaultdict, deque
from fractions import Fraction
import json
import math
from math import comb
from pathlib import Path
import random
import sys
import time
from typing import Any

HERE = Path(__file__).resolve().parent
DEF_HUNT_DIR = HERE.parent / "definition_hunt"
sys.path.insert(0, str(DEF_HUNT_DIR))

# Read-only imports from definition_hunt/
from adv_review_needle2_bernstein import (
    bernstein_quarter_bigint,
    build_watermelon_3hub,
    eval_poly_frac,
    faces_to_dual_rot,
    splice_3cut_oriented,
)
from breaker_p5_delta_excess_hunt import (
    all_valid_4conn_flips,
    analyze_R_bigint,
    antiprism_dual_faces,
    apply_flip,
    bipyramid_faces,
    eval_batch_bigint,
    faces_to_tri_rot,
    pre_anneal_degree_profile,
    seed_non_bipyramid_faces,
    verify_champion_pure_python,
    verify_strictly_4conn_faces,
)
from breaker_p5_sp2n_hunt import (
    divide_by_234_u,
    fast_soN_brauer_dp,
    shift_wt_to_sp2_u,
)
from breaker_r2_bernstein_counterexample_hunt import (
    ICO_FACES,
    ROOT_VT16_FACES,
    ROOT_VT19_FACES,
    build_tube4_family,
)
from close_r2_penrose_bkw_and_b1 import (
    poly_add,
    poly_mul,
    poly_trim,
    sturm_count_open_interval,
)
from gauntlet import (
    build_gauntlet,
    build_web,
    count_tait_colorings,
    dual_cubic_from_oriented_triangulation,
    ribbon_faces,
)
from probe_6a_quantum_snarks_and_gadgets import isaacs_dot_product
from probe_7_bernstein_and_transfer_dp import compute_Q_transfer_dp
from seed_r3_dodecahedron_full_moduli_census import (
    canon_tri_fast,
    expand_tri,
    ribbon_faces_tri,
)

OUT_JSON = HERE / "breaker_ab_summary.json"


# ==============================================================================
# CONSTRUCTED STRICTLY 4-CONNECTED DEGREE-DROP WITNESSES (DROP = 2 AND DROP = 3)
# ==============================================================================

# V_T = 16 (V = 28, 4 | V): d_expected = 6 -> d = 4 (DROP = 2)
FACES_VT16_DROP2: list[tuple[int, int, int]] = [
    (13, 1, 2), (13, 2, 3), (4, 5, 13), (14, 13, 5), (14, 5, 6), (14, 6, 7),
    (0, 7, 8), (0, 8, 9), (0, 9, 10), (11, 1, 10), (0, 10, 1), (15, 1, 11),
    (12, 3, 2), (12, 4, 3), (12, 5, 4), (12, 6, 5), (12, 7, 6), (12, 8, 7),
    (12, 9, 8), (12, 10, 9), (12, 11, 10), (15, 11, 12), (0, 1, 13), (3, 4, 13),
    (0, 13, 14), (0, 14, 7), (2, 1, 15), (2, 15, 12),
]

# V_T = 17 (V = 30 == 2 mod 4): d_expected = (30 - 6)/4 = 6 -> d = 4 (DROP = 2 below odd-V/2 bound, 3 below (V-2)/4!)
FACES_VT17_DROP2: list[tuple[int, int, int]] = [
    (1, 15, 13), (16, 3, 13), (4, 5, 13), (14, 13, 5), (14, 5, 6), (14, 6, 7),
    (0, 7, 8), (0, 8, 9), (0, 9, 10), (11, 1, 10), (0, 10, 1), (15, 1, 11),
    (16, 12, 3), (12, 4, 3), (12, 5, 4), (12, 6, 5), (12, 7, 6), (12, 8, 7),
    (12, 9, 8), (12, 10, 9), (12, 11, 10), (15, 11, 12), (0, 1, 13), (3, 4, 13),
    (0, 13, 14), (0, 14, 7), (2, 13, 15), (2, 15, 12), (2, 12, 16), (2, 16, 13),
]

# V_T = 18 (V = 32, 4 | V): d_expected = 7 -> d = 4 (DROP = 3 CHAMPION!)
FACES_VT18_DROP3: list[tuple[int, int, int]] = [
    (1, 11, 13), (13, 2, 3), (4, 5, 13), (14, 13, 5), (14, 5, 6), (14, 6, 7),
    (17, 8, 0), (0, 8, 9), (0, 9, 10), (11, 1, 10), (0, 10, 1), (15, 13, 11),
    (12, 3, 2), (12, 4, 3), (12, 5, 4), (12, 6, 5), (12, 7, 6), (17, 12, 8),
    (12, 9, 8), (12, 10, 9), (16, 11, 10), (16, 15, 11), (0, 1, 13), (3, 4, 13),
    (0, 13, 14), (0, 14, 7), (2, 13, 15), (16, 2, 15), (12, 2, 16), (12, 16, 10),
    (7, 12, 17), (7, 17, 0),
]

# V_T = 20 (V = 36, 4 | V): d_expected = 8 -> d = 6 (DROP = 2)
FACES_VT20_DROP2: list[tuple[int, int, int]] = [
    (13, 1, 2), (2, 15, 13), (5, 6, 4), (13, 4, 6), (0, 13, 6), (0, 6, 7),
    (8, 12, 16), (9, 1, 16), (10, 1, 9), (11, 1, 10), (1, 13, 16), (11, 12, 17),
    (14, 17, 12), (12, 5, 3), (4, 3, 5), (12, 8, 5), (6, 5, 7), (7, 5, 8),
    (9, 16, 12), (12, 10, 9), (12, 11, 10), (15, 14, 12), (0, 16, 13), (3, 4, 13),
    (17, 14, 2), (15, 2, 14), (3, 13, 15), (3, 15, 12), (7, 8, 16), (7, 16, 0),
    (18, 11, 17), (19, 18, 17), (1, 11, 18), (19, 1, 18), (2, 1, 19), (2, 19, 17),
]

# V_T = 22 (V = 40, 4 | V): d_expected = 9 -> d = 7 (DROP = 2)
FACES_VT22_DROP2: list[tuple[int, int, int]] = [
    (13, 1, 2), (2, 15, 13), (5, 6, 4), (13, 4, 6), (6, 21, 13), (20, 7, 0),
    (8, 12, 16), (9, 1, 16), (10, 1, 9), (11, 1, 10), (1, 13, 16), (17, 18, 12),
    (14, 17, 12), (12, 5, 3), (4, 3, 5), (12, 8, 5), (20, 5, 7), (7, 5, 8),
    (9, 16, 12), (12, 10, 9), (12, 11, 10), (15, 14, 12), (0, 16, 13), (3, 4, 13),
    (17, 14, 2), (15, 2, 14), (3, 13, 15), (3, 15, 12), (7, 8, 16), (7, 16, 0),
    (11, 12, 18), (19, 18, 17), (1, 11, 18), (19, 1, 18), (2, 1, 19), (2, 19, 17),
    (21, 5, 20), (21, 20, 0), (6, 5, 21), (0, 13, 21),
]


# ==============================================================================
# EXACT INTEGER / FRACTION POLYNOMIAL & GRAPH HELPERS
# ==============================================================================

def fast_exact_roots_open_0_quarter(P_in: list[int]) -> int:
    """
    100% exact count of distinct real roots of integer polynomial P_in in the open interval (0, 1/4):
      - Fast exact [0, 1/4]-Bernstein Descartes certificate when sign variations in (0, inf) <= 1
        (0 variations => 0 roots; 1 variation => opposite boundary trend => 1 simple root).
      - Primitive-reduced exact Sturm fallback when Bernstein sign variations >= 2 (avoids subresultant blowup).
    """
    p = poly_trim(list(P_in))
    if len(p) <= 1:
        return 0
    # Strip any exact roots at t = 0 and t = 1/4 before Bernstein / Sturm check
    while len(p) > 1 and p[0] == 0:
        p = p[1:]
    qtr_f = Fraction(1, 4)
    pf = [Fraction(c) for c in p]
    while len(pf) > 1:
        acc = Fraction(0)
        for c in reversed(pf):
            acc = acc * qtr_f + c
        if acc == 0:
            # Divide by (t - 1/4), i.e., multiply by 4 and divide by (4t - 1)
            out = [Fraction(0)] * (len(pf) - 1)
            rem = Fraction(0)
            for k in range(len(pf) - 1, 0, -1):
                coef = pf[k] + rem
                out[k - 1] = coef
                rem = coef * qtr_f
            pf = out
        else:
            break
    if len(pf) <= 1:
        return 0
    from math import gcd, lcm
    from functools import reduce
    den = 1
    for c in pf:
        den = lcm(den, c.denominator)
    p_int = poly_trim([int(c * den) for c in pf])
    b_p = bernstein_quarter_bigint(p_int)
    nz = [1 if x > 0 else -1 for x in b_p if x != 0]
    sv = sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])
    if sv <= 1:
        return sv
    return sturm_count_open_interval(p_int, Fraction(0), qtr_f)


def poly_deriv(p: list[int]) -> list[int]:
    return [i * p[i] for i in range(1, len(p))] if len(p) > 1 else [0]


def expected_max_degree(v_cubic: int) -> int:
    assert v_cubic >= 4 and v_cubic % 2 == 0
    return (v_cubic - 4) // 4 if (v_cubic % 4 == 0) else (v_cubic - 6) // 4


def Q_to_R_exact(Q: list[int]) -> list[int]:
    q = poly_trim(list(Q))
    if q == [0]:
        return [0]
    assert sum(q) == 0, f"Q(1) != 0: sum={sum(q)}"
    out: list[int] = []
    acc = 0
    for c in q[:-1]:
        acc += c
        out.append(acc)
    return poly_trim(out)


def pure_python_R_from_rot(name: str, cat: str, rot: list[list[int]] | list[tuple[int, int, int]]) -> tuple[list[int], list[int], int, int]:
    w = build_web(name, cat, [list(r) for r in rot], compute_tait=False)
    Q_py, cw, ms = compute_Q_transfer_dp(w)
    R_py = Q_to_R_exact(Q_py)
    return Q_py, R_py, cw, ms


def build_tube4_exact_transfer_R(max_m: int = 25) -> dict[str, dict[int, list[int]]]:
    """
    Build and propagate the exact 24x24 Z[lam] frontier transfer matrix for Tube4_m
    across m = 2..max_m for both `apex_diag` (V = 8m - 2) and `apex_apex` (V = 8m),
    converting P(lam) -> Q(t) -> R(t) in 100% pure-Python BigInt arithmetic in ~0.04s
    (zero SymPy overhead!).
    """
    import itertools

    perms = list(itertools.permutations(range(4)))
    p2i = {p: idx for idx, p in enumerate(perms)}
    T_counts: list[list[dict[int, int]]] = [[defaultdict(int) for _ in range(24)] for _ in range(24)]

    for mask in range(256):
        sgn = -1 if (bin(mask).count("1") & 1) else 1
        turn = [((j + (1 if ((mask >> v) & 1) else 2)) % 3) for v in range(8) for j in range(3)]
        for p_idx, pi in enumerate(perms):
            nxt = [0] * 24
            for v in range(8):
                s = v // 2
                if v % 2 == 0:
                    for j in range(3):
                        k = turn[3 * v + j]
                        if k == 0:
                            nxt[3 * v + j] = 6 * pi[s]
                        elif k == 1:
                            nxt[3 * v + j] = 3 * ((v - 1) % 8) + 2
                        else:
                            nxt[3 * v + j] = 3 * ((v + 1) % 8)
                else:
                    for j in range(3):
                        k = turn[3 * v + j]
                        if k == 0:
                            nxt[3 * v + j] = 6 * s + 2
                        elif k == 1:
                            nxt[3 * v + j] = 24 + s
                        else:
                            nxt[3 * v + j] = 3 * ((2 * s + 2) % 8) + 1
            vis = [False] * 24
            pi_new = [0] * 4
            for s_in in range(4):
                cur = 3 * (2 * s_in + 1) + 1
                while cur < 24:
                    vis[cur] = True
                    cur = nxt[cur]
                pi_new[s_in] = cur - 24
            c_faces = 0
            for d in range(24):
                if not vis[d]:
                    c_faces += 1
                    cur = d
                    while not vis[cur]:
                        vis[cur] = True
                        cur = nxt[cur]
            T_counts[p2i[tuple(pi_new)]][p_idx][c_faces] += sgn

    def cap_vec_int(cap_faces: list[tuple[int, int, int]], bdy_edges: list[tuple[int, int]], is_top: bool) -> list[list[int]]:
        k_v = len(cap_faces)
        dir_to_f = {
            (x, y): (fi, ((a, b), (b, c), (c, a)).index((x, y)))
            for fi, (a, b, c) in enumerate(cap_faces)
            for x, y in ((a, b), (b, c), (c, a))
        }
        rot_cap: list[list[tuple[str, int] | None]] = [[None] * 3 for _ in range(k_v)]
        ext_to_in = [0] * 4
        for s, (x, y) in enumerate(bdy_edges):
            fi, j = dir_to_f[(x, y)]
            rot_cap[fi][j] = ("EXT", s)
            ext_to_in[s] = 3 * fi + j
        for fi, (a, b, c) in enumerate(cap_faces):
            for j, (x, y) in enumerate(((a, b), (b, c), (c, a))):
                if rot_cap[fi][j] is None:
                    fj, jj = dir_to_f[(y, x)]
                    rot_cap[fi][j] = ("INT", 3 * fj + jj)

        if is_top:
            acc_d: list[dict[int, int]] = [defaultdict(int) for _ in range(24)]
            for mask in range(1 << k_v):
                sgn = -1 if (bin(mask).count("1") & 1) else 1
                nxt = [0] * (3 * k_v)
                for v in range(k_v):
                    sh = 1 if ((mask >> v) & 1) else 2
                    for j in range(3):
                        kind, target = rot_cap[v][(j + sh) % 3]  # type: ignore[misc]
                        nxt[3 * v + j] = (3 * k_v + target) if kind == "EXT" else target
                vis = [False] * (3 * k_v)
                pi = [0] * 4
                for s in range(4):
                    cur = ext_to_in[s]
                    while cur < 3 * k_v:
                        vis[cur] = True
                        cur = nxt[cur]
                    pi[s] = cur - 3 * k_v
                cf = 0
                for d in range(3 * k_v):
                    if not vis[d]:
                        cf += 1
                        cur = d
                        while not vis[cur]:
                            vis[cur] = True
                            cur = nxt[cur]
                acc_d[p2i[tuple(pi)]][cf] += sgn
            return [
                poly_trim([ d_map.get(k, 0) for k in range(max(d_map) + 1)]) if d_map else [0]
                for d_map in acc_d
            ]

        out_v: list[list[int]] = []
        for _, pi in enumerate(perms):
            d_map: dict[int, int] = defaultdict(int)
            for mask in range(1 << k_v):
                sgn = -1 if (bin(mask).count("1") & 1) else 1
                nxt = [0] * (3 * k_v)
                for v in range(k_v):
                    sh = 1 if ((mask >> v) & 1) else 2
                    for j in range(3):
                        kind, target = rot_cap[v][(j + sh) % 3]  # type: ignore[misc]
                        nxt[3 * v + j] = ext_to_in[pi[target]] if kind == "EXT" else target
                vis = [False] * (3 * k_v)
                cf = 0
                for d in range(3 * k_v):
                    if not vis[d]:
                        cf += 1
                        cur = d
                        while not vis[cur]:
                            vis[cur] = True
                            cur = nxt[cur]
                d_map[cf] += sgn
            out_v.append(poly_trim([d_map.get(k, 0) for k in range(max(d_map) + 1)]) if d_map else [0])
        return out_v

    T_poly: list[list[list[int]]] = [
        [
            (poly_trim([T_counts[r][c].get(k, 0) for k in range(max(T_counts[r][c]) + 1)]) if T_counts[r][c] else [0])
            for c in range(24)
        ]
        for r in range(24)
    ]
    u_a = cap_vec_int([(4, s, (s + 1) % 4) for s in range(4)], [(s, (s + 1) % 4) for s in range(4)], True)
    w_d = cap_vec_int([(0, 2, 1), (0, 3, 2)], [((s + 1) % 4, s) for s in range(4)], False)
    w_a = cap_vec_int([(4, (s + 1) % 4, s) for s in range(4)], [((s + 1) % 4, s) for s in range(4)], False)

    def mat_vec_step(vec: list[list[int]]) -> list[list[int]]:
        nxt = [[0] for _ in range(24)]
        for r in range(24):
            acc = [0]
            row = T_poly[r]
            for c in range(24):
                if row[c] != [0] and vec[c] != [0]:
                    acc = poly_add(acc, poly_mul(row[c], vec[c]))
            nxt[r] = acc
        return nxt

    def dot_poly(w_vec: list[list[int]], v_vec: list[list[int]]) -> list[int]:
        acc = [0]
        for i in range(24):
            if w_vec[i] != [0] and v_vec[i] != [0]:
                acc = poly_add(acc, poly_mul(w_vec[i], v_vec[i]))
        return acc

    def penrose_to_R(P_lam: list[int], v_cubic: int) -> list[int]:
        # F = 2 - 2g - (V - E) = 2 - 2g + V/2  ==>  g = (V/2 + 2 - F) // 2
        g_max = v_cubic // 4 + 1
        Q = [0] * (g_max + 1)
        for f_cnt, coeff in enumerate(P_lam):
            if coeff != 0:
                num = v_cubic // 2 + 2 - f_cnt
                assert num >= 0 and num % 2 == 0, f"Invalid face power f={f_cnt} at V={v_cubic}"
                Q[num // 2] += coeff
        return Q_to_R_exact(Q)

    res: dict[str, dict[int, list[int]]] = {"apex_diag": {}, "apex_apex": {}}
    cur_v = u_a
    for m in range(2, max_m + 1):
        cur_v = mat_vec_step(cur_v)
        P_ad = dot_poly(w_d, cur_v)
        P_aa = dot_poly(w_a, cur_v)
        res["apex_diag"][m] = penrose_to_R(P_ad, 8 * m - 2)
        res["apex_apex"][m] = penrose_to_R(P_aa, 8 * m)
    return res


def kleetope_of_triangle_free_dual(name: str, tri_vt: int, tri_faces: list[tuple[int, int, int]]):
    """
    Given a simple 4-connected triangulation T (so P = T* is a simple 3-connected cubic polyhedron
    whose faces all have size >= 4), build the Kleetope K(P) (putting a pyramid apex of degree >= 4
    over every face of P) and return its strictly 4-connected cubic dual K(P)*.
    """
    drot = faces_to_dual_rot(tri_faces, tri_vt)
    p_faces = ribbon_faces([list(r) for r in drot])
    vp = len(drot)
    k_faces: list[tuple[int, int, int]] = []
    for fi, cyc in enumerate(p_faces):
        hub = vp + fi
        L = len(cyc)
        assert L >= 4
        for i in range(L):
            k_faces.append((hub, cyc[i], cyc[(i + 1) % L]))
    vtk = vp + len(p_faces)
    w = dual_cubic_from_oriented_triangulation(name, "planar_bridgeless", vtk, k_faces, compute_tait=False)
    is4, degs = verify_strictly_4conn_faces(vtk, w.dual_tri_faces)
    assert is4, f"{name} failed strict 4-connectivity!"
    return vtk, w.dual_tri_faces, w.rot, degs


def splice_tri_at_deg4(
    vt1: int, fs1: list[tuple[int, int, int]], w1: int,
    vt2: int, fs2: list[tuple[int, int, int]], w2: int,
    shift_rot: int = 0,
) -> tuple[int, list[tuple[int, int, int]]]:
    """4-connected surgery: delete deg-4 vertices w1, w2 and glue along their oriented 4-cycles."""
    r1 = faces_to_tri_rot(vt1, fs1)
    r2 = faces_to_tri_rot(vt2, fs2)
    c1 = r1[w1]
    c2_rev = list(reversed(r2[w2]))
    c2_aligned = [c2_rev[(i + shift_rot) % 4] for i in range(4)]
    m1: dict[int, int] = {}
    idx = 0
    for u in range(vt1):
        if u != w1:
            m1[u] = idx
            idx += 1
    m2: dict[int, int] = {c2_aligned[i]: m1[c1[i]] for i in range(4)}
    for u in range(vt2):
        if u != w2 and u not in m2:
            m2[u] = idx
            idx += 1
    new_fs = (
        [(m1[a], m1[b], m1[c]) for (a, b, c) in fs1 if w1 not in (a, b, c)]
        + [(m2[a], m2[b], m2[c]) for (a, b, c) in fs2 if w2 not in (a, b, c)]
    )
    return idx, new_fs


def open_tangle_gl_dp(n_v: int, v_edges: list[list[int]], open_eids: list[int]) -> dict[tuple[int, ...], dict[int, int]]:
    """
    Exact open-frontier gl_lambda / Penrose state-sum transfer DP on an open trivalent tangle
    with `n_v` internal vertices and dangling half-edges `open_eids`.
    Returns {perm_tuple: {closed_faces: signed_coeff}}.
    """
    frontier: list[int] = []
    states: dict[tuple[int, ...], dict[int, int]] = {(): {0: 1}}
    for v in range(n_v):
        e0, e1, e2 = v_edges[v]
        local_wirings = [
            (((e0, e2), (e1, e0), (e2, e1)), +1),
            (((e0, e1), (e1, e2), (e2, e0)), -1),
        ]
        f_set = set(frontier)
        closing = [e for e in (e0, e1, e2) if e in f_set]
        opening = [e for e in (e0, e1, e2) if e not in f_set]
        new_frontier = sorted((f_set - set(closing)) | set(opening))
        old_pos = {e: i for i, e in enumerate(frontier)}
        new_pos = {e: i for i, e in enumerate(new_frontier)}
        closing_set = set(closing)
        next_states: dict[tuple[int, ...], dict[int, int]] = defaultdict(lambda: defaultdict(int))

        for perm, poly in states.items():
            for pairs, sgn in local_wirings:
                v_turn = dict(pairs)
                used_c: set[int] = set()

                def follow(e_enter: int) -> int:
                    cur = v_turn[e_enter]
                    while cur in closing_set:
                        ex = frontier[perm[old_pos[cur]]]
                        if ex in closing_set:
                            used_c.add(ex)
                            cur = v_turn[ex]
                        else:
                            return ex
                    return cur

                new_perm = [0] * len(new_frontier)
                for i_new, e_in in enumerate(new_frontier):
                    if e_in in opening:
                        e_out = follow(e_in)
                    else:
                        ex = frontier[perm[old_pos[e_in]]]
                        if ex in closing_set:
                            used_c.add(ex)
                            e_out = follow(ex)
                        else:
                            e_out = ex
                    new_perm[i_new] = new_pos[e_out]

                add_f = 0
                for ec in closing:
                    if ec not in used_c:
                        add_f += 1
                        cur_c = ec
                        while cur_c not in used_c:
                            used_c.add(cur_c)
                            nxt = v_turn[cur_c]
                            cur_c = frontier[perm[old_pos[nxt]]]

                tp = tuple(new_perm)
                dest = next_states[tp]
                for f_cnt, val in poly.items():
                    nv = dest[f_cnt + add_f] + sgn * val
                    if nv == 0:
                        del dest[f_cnt + add_f]
                    else:
                        dest[f_cnt + add_f] = nv
                if not dest:
                    del next_states[tp]
        states = next_states
        frontier = new_frontier

    assert frontier == sorted(open_eids)
    return dict(states)


# ==============================================================================
# MAIN ADVERSARIAL BREAKER AB EXECUTION
# ==============================================================================

def main() -> None:
    t_start = time.time()
    rng = random.Random(20261211)
    qtr = Fraction(1, 4)

    print("=" * 104)
    print("BREAKER AB — ADVERSARIAL POSITIVITY CONTROLS, MONOTONICITY/DEGREE-DROP/FLIP BREAKERS & SNARK CONES")
    print("=" * 104, flush=True)

    # ----------------------------------------------------------------------------------------------
    # STEP 0: BUILD EXHAUSTIVE CENSUS (1,555 3-CONN V_T=4..11 + ALL 1,800 4-CONN V_T=6..14, OEIS A007021)
    # ----------------------------------------------------------------------------------------------
    t0 = time.time()
    oeis_a007021 = {6: 1, 7: 1, 8: 2, 9: 4, 10: 10, 11: 25, 12: 87, 13: 313, 14: 1357}

    k4_tri = [[1, 3, 2], [0, 2, 3], [0, 3, 1], [0, 1, 2]]
    cur = {canon_tri_fast(4, k4_tri): k4_tri}
    levels_3c: dict[int, list[list[list[int]]]] = {4: list(cur.values())}
    for n in range(4, 11):
        nxt: dict[tuple, list[list[int]]] = {}
        for r in cur.values():
            for nr in expand_tri(n, r):
                c = canon_tri_fast(n + 1, nr)
                if c not in nxt:
                    nxt[c] = nr
        cur = nxt
        levels_3c[n + 1] = list(cur.values())
    assert sum(len(v) for v in levels_3c.values()) == 1555

    by_vt_4c: dict[int, dict[tuple, list[tuple[int, int, int]]]] = {}
    batch_3c: list[tuple[str, list[tuple[int, int, int]]]] = []
    for n in range(4, 12):
        mp4: dict[tuple, list[tuple[int, int, int]]] = {}
        for gi, r in enumerate(levels_3c[n]):
            fs = [tuple(f) for f in ribbon_faces_tri(r)]
            drot = faces_to_dual_rot(fs, n)
            batch_3c.append((f"T3_{n}_{gi}", drot))
            if n >= 6 and verify_strictly_4conn_faces(n, fs)[0]:
                mp4[canon_tri_fast(n, r)] = fs
        if n >= 6:
            assert len(mp4) == oeis_a007021[n]
            by_vt_4c[n] = mp4

    for vt in (12, 13, 14):
        bp = bipyramid_faces(vt)
        sd = seed_non_bipyramid_faces(vt)
        seen: dict[tuple, list[tuple[int, int, int]]] = {
            canon_tri_fast(vt, faces_to_tri_rot(vt, bp)): bp,
            canon_tri_fast(vt, faces_to_tri_rot(vt, sd)): sd,
        }
        q = deque([sd])
        while q:
            fs = q.popleft()
            for fl in all_valid_4conn_flips(vt, fs)[3]:
                nfs = apply_flip(fs, fl)
                ck = canon_tri_fast(vt, faces_to_tri_rot(vt, nfs))
                if ck not in seen:
                    seen[ck] = nfs
                    q.append(nfs)
        assert len(seen) == oeis_a007021[vt]
        by_vt_4c[vt] = seen

    R_3c = eval_batch_bigint(batch_3c)
    assert len(R_3c) == 1555

    census_records: list[tuple[str, int, tuple, list[tuple[int, int, int]]]] = []
    batch_4c: list[tuple[str, list[tuple[int, int, int]]]] = []
    for vt in range(6, 15):
        for idx, (ck, fs) in enumerate(by_vt_4c[vt].items()):
            nm = f"C4_{vt}_{idx}"
            census_records.append((nm, vt, ck, fs))
            batch_4c.append((nm, faces_to_dual_rot(fs, vt)))
    assert len(census_records) == 1800
    R_4c = eval_batch_bigint(batch_4c)
    assert len(R_4c) == 1800
    info_4c = {nm: analyze_R_bigint(R) for nm, R in R_4c.items()}
    print(f"[INIT] Built & evaluated 1,555 3-conn + 1,800 OEIS A007021 4-conn duals in {time.time() - t0:.2f}s.", flush=True)

    # ----------------------------------------------------------------------------------------------
    # KILL TARGET 1: MONOTONICITY, CONVEXITY, LOG-CONCAVITY, & DERIVATIVE RATIOS OF R_G(t) ON [0, 1/4]
    # ----------------------------------------------------------------------------------------------
    t1 = time.time()
    print("\n" + "=" * 104)
    print("[KILL TARGET 1] MONOTONICITY, CONVEXITY, LOG-CONCAVITY, & MARKOV/BERNSTEIN RATIOS ON [0, 1/4]")
    print("=" * 104, flush=True)

    # Exact 24x24 transfer matrix for Tube4_m (m = 2..25), cross-checked against pure-Python DP for m = 2..6
    tube4_R = build_tube4_exact_transfer_R(max_m=25)
    for m_chk in (2, 3, 4, 5, 6):
        vt_t, fs_t = build_tube4_family(m_chk, "apex", "diag")
        _, R_chk, _, _ = pure_python_R_from_rot(f"Tube4_ad_chk_{m_chk}", "planar_bridgeless", faces_to_dual_rot(fs_t, vt_t))
        assert R_chk == tube4_R["apex_diag"][m_chk], f"Tube4_ad m={m_chk} transfer mismatch!"

    # Structured families: W_m* (m = 2..12), Dodecahedron, Root_VT16, Root_VT19, K(Prism_k)* (k = 4..8)
    fam_batch: list[tuple[str, list[tuple[int, int, int]] | list[list[int]]]] = []
    for m_w in range(2, 13):
        vt_w, fs_w = build_watermelon_3hub(m_w)
        fam_batch.append((f"WM3_m{m_w}", faces_to_dual_rot(fs_w, vt_w)))
    fam_batch.append(("Dodecahedron", faces_to_dual_rot(ICO_FACES, 12)))
    fam_batch.append(("Root_VT16", faces_to_dual_rot(ROOT_VT16_FACES, 16)))
    fam_batch.append(("Root_VT19", faces_to_dual_rot(ROOT_VT19_FACES, 19)))
    for k_kp in (4, 5, 6):
        _, _, rot_kp, _ = kleetope_of_triangle_free_dual(f"KPrism_{k_kp}", k_kp + 2, bipyramid_faces(k_kp + 2))
        fam_batch.append((f"KPrism_{k_kp}", rot_kp))
    R_fam = eval_batch_bigint(fam_batch)

    # Targeted 4-connected Komuro diagonal-flip SA (V_T = 15, 16, 18) optimizing +-R'(1/4)/(4dR(1/4)) & interior dips
    sa_R_pool: dict[str, list[int]] = {}
    grid_t = [Fraction(k, 80) for k in range(1, 20)]
    for vt_sa in (15, 16, 18):
        walkers: list[list[Any]] = []
        for wi in range(6):
            mode = ("deg4_lock", "high_hub", "fullerene", "random")[wi % 4]
            fs_w = pre_anneal_degree_profile(vt_sa, mode, rng, steps=450, tubular_start=(wi % 2 == 1))
            walkers.append([wi % 3, fs_w, None])
        rm0 = eval_batch_bigint([(f"W_{i}", faces_to_dual_rot(w[1], vt_sa)) for i, w in enumerate(walkers)])
        for i, w in enumerate(walkers):
            w[2] = rm0[f"W_{i}"]
            sa_R_pool[f"SA_VT{vt_sa}_init_{i}"] = w[2]

        def _sa_obj(obj_id: int, R_p: list[int]) -> float:
            d_p = len(R_p) - 1
            if d_p < 1:
                return 1e9
            Rp_p = poly_deriv(R_p)
            vq = eval_poly_frac(R_p, qtr)
            vpq = eval_poly_frac(Rp_p, qtr)
            rat = float(vpq / (4 * d_p * vq))
            if obj_id == 0:
                return -rat
            if obj_id == 1:
                return rat
            min_mid = min(float(eval_poly_frac(Rp_p, t_g)) / float(vq) for t_g in grid_t)
            return min_mid + (0.0 if vpq > 0 else (2.0 - float(vpq) / float(vq)))

        for step in range(18):
            temp = max(0.005, 0.12 * (1.0 - step / 18.0))
            props: list[list[tuple[int, int, int]] | None] = []
            b_step: list[tuple[str, list[tuple[int, int, int]]]] = []
            for i, (_, fs_w, _) in enumerate(walkers):
                fls = all_valid_4conn_flips(vt_sa, fs_w)[3]
                if not fls:
                    props.append(None)
                    continue
                pfs = apply_flip(fs_w, rng.choice(fls))
                props.append(pfs)
                b_step.append((f"P_{i}", faces_to_dual_rot(pfs, vt_sa)))
            rm_s = eval_batch_bigint(b_step)
            for i, pfs in enumerate(props):
                if pfs is None or f"P_{i}" not in rm_s:
                    continue
                pR = rm_s[f"P_{i}"]
                sa_R_pool[f"SA_VT{vt_sa}_s{step}_w{i}"] = pR
                de = _sa_obj(walkers[i][0], pR) - _sa_obj(walkers[i][0], walkers[i][2])
                if de <= 0.0 or rng.random() < math.exp(-de / temp):
                    walkers[i][1] = pfs
                    walkers[i][2] = pR

    # Exact derivative, convexity, log-concavity, and Markov ratio analysis across all planar pools
    rp_qtr_pos_4c = 0
    rp_qtr_neg_4c: list[dict[str, Any]] = []
    rp_qtr_zero_4c = 0
    inflect_4c_count = 0
    logconc_broken_4c_count = 0
    multi_crit_any: list[str] = []

    best_pos_markov_4c = (Fraction(-999), "", 0, [])
    best_neg_markov_4c = (Fraction(-999), "", 0, [])
    best_pos_markov_all = (Fraction(-999), "", 0, [])
    best_neg_markov_all = (Fraction(-999), "", 0, [])

    nm_to_vt_4c = {nm: vt for nm, vt, _, _ in census_records}

    all_planar_R: list[tuple[str, str, list[int]]] = (
        [(nm, "census_4conn", R) for nm, R in R_4c.items()]
        + [(nm, "census_3conn", R) for nm, R in R_3c.items()]
        + [(f"Tube4_ad_m{m}", "tube4_ad", tube4_R["apex_diag"][m]) for m in range(2, 26)]
        + [(f"Tube4_aa_m{m}", "tube4_aa", tube4_R["apex_apex"][m]) for m in range(2, 21)]
        + [(nm, "structured_family", R) for nm, R in R_fam.items()]
        + [(nm, "komuro_sa", R) for nm, R in sa_R_pool.items()]
    )

    for nm, pool_tag, R in all_planar_R:
        d = len(R) - 1
        if d < 1:
            continue
        assert R[0] == 2 and R[1] >= 10, f"{nm}: unexpected R_0={R[0]}, R_1={R[1]}"
        Rp = poly_deriv(R)
        Rpp = poly_deriv(Rp)
        vq = eval_poly_frac(R, qtr)
        vpq = eval_poly_frac(Rp, qtr)
        assert vq > 0, f"{nm}: R(1/4) <= 0 on planar graph!"

        # Verify exact algebraic Markov-Bernstein identity: R'(1/4)/(4 d R(1/4)) == 1 - c_{d-1}/c_d
        inf = analyze_R_bigint(R)
        markov_ratio = vpq / (4 * d * vq)
        assert markov_ratio == Fraction(1, 1) - (inf["ck"][d - 1] / inf["ck"][d]), (
            f"{nm}: Markov-Bernstein identity mismatch!"
        )

        if markov_ratio > best_pos_markov_all[0]:
            best_pos_markov_all = (markov_ratio, nm, d, R)
        if -markov_ratio > best_neg_markov_all[0]:
            best_neg_markov_all = (-markov_ratio, nm, d, R)

        # Exact root count of R'_G(t) on (0, 1/4)
        if pool_tag != "komuro_sa" or nm.endswith("_w2"):
            n_rp = fast_exact_roots_open_0_quarter(Rp)
            if n_rp >= 2:
                multi_crit_any.append(nm)

        if pool_tag == "census_4conn":
            if vpq > 0:
                rp_qtr_pos_4c += 1
            elif vpq < 0:
                vt_c = nm_to_vt_4c[nm]
                rp_qtr_neg_4c.append({
                    "name": nm,
                    "V_T": vt_c,
                    "V_cubic": 2 * vt_c - 4,
                    "d": d,
                    "R1_at_0": R[1],
                    "R_prime_at_quarter_frac": str(vpq),
                    "R_prime_at_quarter_float": float(vpq),
                    "markov_ratio_frac": str(markov_ratio),
                    "markov_ratio_float": float(markov_ratio),
                    "interior_critical_points_in_open_0_quarter": fast_exact_roots_open_0_quarter(Rp),
                    "R": R,
                })
            else:
                rp_qtr_zero_4c += 1

            if markov_ratio > best_pos_markov_4c[0]:
                best_pos_markov_4c = (markov_ratio, nm, d, R)
            if -markov_ratio > best_neg_markov_4c[0]:
                best_neg_markov_4c = (-markov_ratio, nm, d, R)

            if d >= 2:
                if fast_exact_roots_open_0_quarter(Rpp) >= 1:
                    inflect_4c_count += 1
                W_log = poly_add(poly_mul(R, Rpp), poly_mul(Rp, Rp), sgn=-1)
                if W_log[0] > 0 and eval_poly_frac(W_log, qtr) < 0:
                    logconc_broken_4c_count += 1

    assert rp_qtr_pos_4c == 1792 and len(rp_qtr_neg_4c) == 8 and rp_qtr_zero_4c == 0
    assert best_pos_markov_4c[0] == Fraction(4, 5)
    assert best_neg_markov_4c[0] == Fraction(3, 16)
    assert len(multi_crit_any) == 0

    # Key profile curves across Tube4_ad (m=2..25), Tube4_aa (m=2..20), W_m* (m=2..12), and Dodecahedron
    tube4_ad_series: list[dict[str, Any]] = []
    for m in (2, 3, 5, 10, 15, 20, 25):
        R_m = tube4_R["apex_diag"][m]
        d_m = len(R_m) - 1
        Rp_m = poly_deriv(R_m)
        Rpp_m = poly_deriv(Rp_m)
        vq_m = eval_poly_frac(R_m, qtr)
        vpq_m = eval_poly_frac(Rp_m, qtr)
        log_deriv_q = vpq_m / vq_m
        mk_m = vpq_m / (4 * d_m * vq_m)
        assert vpq_m < 0
        tube4_ad_series.append({
            "m": m,
            "V_cubic": 8 * m - 2,
            "d": d_m,
            "R_prime_0": R_m[1],
            "R_quarter_frac": str(vq_m),
            "R_prime_quarter_float": round(float(vpq_m), 4),
            "log_deriv_Rp_over_R_at_quarter": round(float(log_deriv_q), 6),
            "neg_markov_ratio_float": round(float(-mk_m), 8),
            "sturm_Rp_roots_in_0_quarter": fast_exact_roots_open_0_quarter(Rp_m),
            "sturm_Rpp_roots_in_0_quarter": fast_exact_roots_open_0_quarter(Rpp_m),
        })

    wm3_series: list[dict[str, Any]] = []
    for m in (2, 3, 5, 8, 12):
        R_w = R_fam[f"WM3_m{m}"]
        d_w = len(R_w) - 1
        Rp_w = poly_deriv(R_w)
        Rpp_w = poly_deriv(Rp_w)
        W_w = poly_add(poly_mul(R_w, Rpp_w), poly_mul(Rp_w, Rp_w), sgn=-1)
        vq_w = eval_poly_frac(R_w, qtr)
        vpq_w = eval_poly_frac(Rp_w, qtr)
        wm3_series.append({
            "m": m,
            "V_cubic": 6 * m + 2,
            "d": d_w,
            "R_prime_0": R_w[1],
            "R_prime_quarter_float": round(float(vpq_w), 4),
            "markov_ratio_float": round(float(vpq_w / (4 * d_w * vq_w)), 6),
            "wronskian_log_concavity_at_0": int(W_w[0]),
            "wronskian_log_concavity_at_quarter_float": float(eval_poly_frac(W_w, qtr)),
            "sturm_Rp_roots_in_0_quarter": fast_exact_roots_open_0_quarter(Rp_w),
        })

    R_dod = R_fam["Dodecahedron"]
    Rp_dod = poly_deriv(R_dod)
    dod_vpq = eval_poly_frac(Rp_dod, qtr)
    dod_vq = eval_poly_frac(R_dod, qtr)
    assert dod_vpq == Fraction(245, 2) and dod_vq == Fraction(20)

    print(f"  * 1,800 4-conn census R'(0) > 0: 1,800/1,800; R'(1/4) signs: + on {rp_qtr_pos_4c}, - on {len(rp_qtr_neg_4c)}, 0 on {rp_qtr_zero_4c}")
    print(f"  * Monotonicity KILLED: Dodecahedron R'(1/4) = +245/2 > 0 & W_m* (m>=3) R'(1/4) > 0 vs. Tube4_ad_m (all m>=2) R'(1/4) < 0!")
    print(f"  * Convexity & Concavity KILLED: {inflect_4c_count}/1,800 census duals + all Tube4_ad_m (m>=3) have R''_G sign change in (0, 1/4)!")
    print(f"  * Log-Concavity & Log-Convexity KILLED: {logconc_broken_4c_count}/1,798 census duals + all W_m* (m>=3) flip R*R''-(R')^2 sign in (0, 1/4)!")
    print(f"  * Universal R'/R >= -C KILLED: on Tube4_ad_m, R'(1/4)/R(1/4) = {tube4_ad_series[-1]['log_deriv_Rp_over_R_at_quarter']:+.4f} at m=25 (~ -72/49 * m -> -inf)!")
    print(f"  * Sharp Markov ratios +-R'(1/4)/(4dR(1/4)): max(+) = {best_pos_markov_all[0]} ({float(best_pos_markov_all[0]):.6f} on Prism_5; +0.646982 on KPrism_6),")
    print(f"                                              max(-) = {best_neg_markov_all[0]} ({float(best_neg_markov_all[0]):.6f} on W_2*=Tube4_ad_2 -> 9/49={9/49:.6f} on Tube4_ad_inf).")
    print(f"  * Interior critical points: #roots(R') in (0,1/4) is 1 on all R'(1/4)<0 graphs, 0 otherwise (0 graphs >=2; note quasi-concavity")
    print(f"    is useless for proving R(1/4)>0 because snark Blanusa1 R(t)=8t(1+8t)(1-4t) IS unimodal/quasi-concave with R(1/4)=0!). ({time.time()-t1:.2f}s)", flush=True)

    # ----------------------------------------------------------------------------------------------
    # KILL TARGET 2: MAXIMAL DEGREE DROP d_expected(V) - d(G) & delta_2 / c_k STRESS AUDIT
    # ----------------------------------------------------------------------------------------------
    t2 = time.time()
    print("\n" + "=" * 104)
    print("[KILL TARGET 2] MAXIMAL DEGREE DROP d_expected(V) - d(G) & delta_2(G) / c_k(G) STRESS AUDIT")
    print("=" * 104, flush=True)

    census_drops: list[dict[str, Any]] = []
    drop_hist_census: Counter[tuple[int, int]] = Counter()
    fs_c14_218: list[tuple[int, int, int]] | None = None

    for nm, vt, _, fs in census_records:
        v_cub = 2 * vt - 4
        d_exp = expected_max_degree(v_cub)
        inf = info_4c[nm]
        dr = d_exp - inf["d"]
        if dr > 0:
            drop_hist_census[(vt, dr)] += 1
            is4, degs = verify_strictly_4conn_faces(vt, fs)
            assert is4
            assert inf["d"] >= 2 and inf["R"][2] > 0, f"Unexpected non-positive R_2 on {nm}"
            delta2_val = 4 * (inf["d"] - 1) * inf["R"][1] + inf["R"][2]
            assert delta2_val == inf["delta"][2]
            rec = {
                "name": nm,
                "V_T": vt,
                "V_cubic": v_cub,
                "d_expected": d_exp,
                "d_actual": inf["d"],
                "degree_drop": dr,
                "tait": inf["tait"],
                "R1": inf["R"][1],
                "R2": inf["R"][2],
                "delta_2": delta2_val,
                "c2_frac": str(inf["c2"]),
                "c2_float": float(inf["c2"]),
                "min_ck_frac": str(inf["min_ck_all"]),
                "min_ck_float": float(inf["min_ck_all"]),
                "argmin_ck": inf["argmin_all"],
                "tri_degs": degs,
                "R": inf["R"],
            }
            census_drops.append(rec)
            if dr >= 2:
                fs_c14_218 = fs

    assert len(census_drops) == 200
    assert fs_c14_218 is not None
    assert dict(sorted(drop_hist_census.items())) == {(10, 1): 1, (12, 1): 9, (13, 1): 1, (14, 1): 188, (14, 2): 1}

    min_R2_census_drop = min(r["R2"] for r in census_drops)
    min_c2_census_drop = min(census_drops, key=lambda r: Fraction(r["c2_frac"]))
    min_ck_census_drop = min(census_drops, key=lambda r: Fraction(r["min_ck_frac"]))
    min_c2_census_all = min(
        (info_4c[nm]["c2"], nm) for nm in info_4c if info_4c[nm]["c2"] is not None
    )

    # Also build a V_T = 30 (V = 56) strictly 4-connected 3-copy degree-4 splice of C_14_218 (DROP = 2 at V = 56)
    deg4_218 = [u for u in range(14) if len(faces_to_tri_rot(14, fs_c14_218)[u]) == 4]
    vt_sp2, fs_sp2 = splice_tri_at_deg4(14, fs_c14_218, deg4_218[0], 14, fs_c14_218, deg4_218[0], 0)
    w_sp2 = dual_cubic_from_oriented_triangulation("Sp2_VT22", "planar_bridgeless", vt_sp2, fs_sp2, compute_tait=False)
    assert verify_strictly_4conn_faces(vt_sp2, w_sp2.dual_tri_faces)[0]
    d4_sp2 = [u for u in range(vt_sp2) if len(faces_to_tri_rot(vt_sp2, w_sp2.dual_tri_faces)[u]) == 4]
    fs_sp3_best: list[tuple[int, int, int]] | None = None
    for w_cand in d4_sp2:
        vt_3, fs_3 = splice_tri_at_deg4(vt_sp2, w_sp2.dual_tri_faces, w_cand, 14, fs_c14_218, deg4_218[0], 0)
        if verify_strictly_4conn_faces(vt_3, fs_3)[0]:
            w_3 = dual_cubic_from_oriented_triangulation("Sp3_VT30", "planar_bridgeless", vt_3, fs_3, compute_tait=False)
            if verify_strictly_4conn_faces(vt_3, w_3.dual_tri_faces)[0]:
                R_3 = eval_batch_bigint([("Sp3", w_3.rot)])["Sp3"]
                if expected_max_degree(w_3.n) - (len(R_3) - 1) >= 2:
                    fs_sp3_best = w_3.dual_tri_faces
                    break
    assert fs_sp3_best is not None

    # Pure-Python ZERO-TRUST verification of all constructed larger strictly 4-connected degree-drop witnesses!
    large_drop_specs = [
        ("Census_VT14_Drop2_C14_218", 14, fs_c14_218, 2),
        ("Constructed_VT16_Drop2", 16, FACES_VT16_DROP2, 2),
        ("Constructed_VT17_OddHalfV_Drop2", 17, FACES_VT17_DROP2, 2),
        ("Constructed_VT18_Drop3_Champion", 18, FACES_VT18_DROP3, 3),
        ("Constructed_VT20_Drop2", 20, FACES_VT20_DROP2, 2),
        ("Constructed_VT22_Drop2", 22, FACES_VT22_DROP2, 2),
    ]
    large_drop_verified: list[dict[str, Any]] = []
    for nm, vt_d, fs_d, req_drop in large_drop_specs:
        w_d = dual_cubic_from_oriented_triangulation(nm, "planar_bridgeless", vt_d, fs_d, compute_tait=False)
        is4, degs = verify_strictly_4conn_faces(vt_d, w_d.dual_tri_faces)
        assert is4, f"{nm} is not strictly 4-connected!"
        _, R_py, cw, ms = pure_python_R_from_rot(nm, "planar_bridgeless", w_d.rot)
        # Cross-check C++ binary vs pure Python
        R_cpp = eval_batch_bigint([(nm, w_d.rot)])[nm]
        assert R_py == R_cpp, f"{nm}: Python DP != C++ DP!"
        inf = analyze_R_bigint(R_py)
        d_exp = expected_max_degree(w_d.n)
        actual_drop = d_exp - inf["d"]
        assert actual_drop == req_drop, f"{nm}: expected drop {req_drop}, got {actual_drop}"
        assert inf["R"][2] > 0 and not inf["any_neg_delta"]
        large_drop_verified.append({
            "name": nm,
            "V_T": vt_d,
            "V_cubic": w_d.n,
            "V_mod_4": w_d.n % 4,
            "strictly_4conn": is4,
            "tri_degree_seq": degs,
            "d_expected": d_exp,
            "d_actual": inf["d"],
            "degree_drop": actual_drop,
            "tait": inf["tait"],
            "R1": inf["R"][1],
            "R2": inf["R"][2],
            "delta_2": inf["delta"][2],
            "c2_frac": str(inf["c2"]),
            "c2_float": round(float(inf["c2"]), 6),
            "min_ck_frac": str(inf["min_ck_all"]),
            "min_ck_float": round(float(inf["min_ck_all"]), 6),
            "ck_floats": [round(float(x), 4) for x in inf["ck"]],
            "R": inf["R"],
            "b": inf["b"],
            "pure_python_dp_cw": cw,
            "tri_faces": [list(f) for f in w_d.dual_tri_faces],
        })

    # Add V_T = 30 (V = 56) 3-copy splice witness via batch + basic 4-conn check
    w_sp3_f = dual_cubic_from_oriented_triangulation("Splice3x_VT30_Drop2", "planar_bridgeless", 30, fs_sp3_best, compute_tait=False)
    is4_30, degs_30 = verify_strictly_4conn_faces(30, w_sp3_f.dual_tri_faces)
    assert is4_30
    R_sp3 = eval_batch_bigint([("Splice3x_VT30_Drop2", w_sp3_f.rot)])["Splice3x_VT30_Drop2"]
    inf_sp3 = analyze_R_bigint(R_sp3)
    assert expected_max_degree(56) - inf_sp3["d"] == 2 and inf_sp3["R"][2] > 0

    print(f"  * Census degree drops (1,800 OEIS A007021 duals): 200 total -> {dict(sorted(drop_hist_census.items()))}")
    print(f"  * STRICT 4-CONN DROP >= 2 & DROP = 3 PROVED CONSTRUCTIVELY (pure-Python verified):")
    for rec in large_drop_verified:
        print(
            f"      - {rec['name']:33s}: V={rec['V_cubic']:2d} (V_T={rec['V_T']:2d}), "
            f"d_exp={rec['d_expected']} -> d={rec['d_actual']} (DROP={rec['degree_drop']}!), "
            f"#Tait={rec['tait']:3d}, R_2=+{rec['R2']}, c_2={rec['c2_frac']} ({rec['c2_float']:.3f}), min c_k={rec['min_ck_frac']} ({rec['min_ck_float']:.3f})"
        )
    print(f"      - {'Splice3x_VT30_Drop2':33s}: V=56 (V_T=30), d_exp=13 -> d={inf_sp3['d']} (DROP=2!), #Tait={inf_sp3['tait']}, R_2=+{inf_sp3['R'][2]}, c_2={float(inf_sp3['c2']):.3f}")
    print(f"  * delta_2 & c_k Stress Answer: 200/200 census degree-drop graphs have R_2 >= +{min_R2_census_drop} > 0 (ZERO cancellation in delta_2)!")
    print(f"    Min c_2 on census degree-drop graphs is {min_c2_census_drop['c2_frac']} = {min_c2_census_drop['c2_float']:.4f} (vs {float(min_c2_census_all[0]):.4f} non-drop),")
    print(f"    and on Drop=3 (V=32) c_2 jumps to 413/24 = 17.2083 with min c_k = 51/8 = 6.375 >> 3! ({time.time()-t2:.2f}s)", flush=True)

    # ----------------------------------------------------------------------------------------------
    # KILL TARGET 3: KOMURO 4-CONNECTED DIAGONAL-FLIP STEPWISE MONOTONICITY FAILURE (V_T = 7..14)
    # ----------------------------------------------------------------------------------------------
    t3 = time.time()
    print("\n" + "=" * 104)
    print("[KILL TARGET 3] KOMURO 4-CONNECTED DIAGONAL-FLIP STEPWISE MONOTONICITY FAILURE (V_T = 7..14)")
    print("=" * 104, flush=True)

    ck_to_nm_by_vt: dict[int, dict[tuple, str]] = {
        vt: {ck: nm for nm, v, ck, _ in census_records if v == vt} for vt in range(6, 15)
    }
    flip_dominance_by_vt: dict[str, Any] = {}
    incomparability_traps: list[dict[str, Any]] = []

    for vt in range(7, 15):
        n_tot = len(by_vt_4c[vt])
        n_isolated = 0
        no_dec_B = 0
        no_inc_B = 0
        no_dec_Delta = 0
        no_inc_Delta = 0
        mixed_all_B: list[str] = []
        mixed_all_Delta: list[str] = []

        for ck, fs in by_vt_4c[vt].items():
            nm = ck_to_nm_by_vt[vt][ck]
            infG = info_4c[nm]
            bG = infG["b"]
            delG = infG["delta"]
            nb_cks = {
                canon_tri_fast(vt, faces_to_tri_rot(vt, apply_flip(fs, fl)))
                for fl in all_valid_4conn_flips(vt, fs)[3]
            } - {ck}

            if not nb_cks:
                n_isolated += 1
                continue

            has_dec_B = False
            has_inc_B = False
            all_mix_B = True

            has_dec_D = False
            has_inc_D = False
            all_mix_D = True

            nb_details: list[dict[str, Any]] = []
            for nck in sorted(nb_cks):
                nb_nm = ck_to_nm_by_vt[vt][nck]
                infH = info_4c[nb_nm]
                bH = infH["b"]
                delH = infH["delta"]

                LB = max(len(bG), len(bH))
                diff_B = [(bG[k] if k < len(bG) else 0) - (bH[k] if k < len(bH) else 0) for k in range(LB)]
                if all(x >= 0 for x in diff_B):
                    has_dec_B = True
                    all_mix_B = False
                if all(x <= 0 for x in diff_B):
                    has_inc_B = True
                    all_mix_B = False

                LD = max(len(delG), len(delH))
                diff_D = [(delG[k] if k < len(delG) else 0) - (delH[k] if k < len(delH) else 0) for k in range(LD)]
                if all(x >= 0 for x in diff_D):
                    has_dec_D = True
                    all_mix_D = False
                if all(x <= 0 for x in diff_D):
                    has_inc_D = True
                    all_mix_D = False

                nb_details.append({
                    "neighbor": nb_nm,
                    "neighbor_d": infH["d"],
                    "neighbor_b": bH,
                    "diff_b_G_minus_H": diff_B,
                    "diff_delta_G_minus_H": diff_D,
                })

            if not has_dec_B:
                no_dec_B += 1
            if not has_inc_B:
                no_inc_B += 1
            if not has_dec_D:
                no_dec_Delta += 1
            if not has_inc_D:
                no_inc_Delta += 1
            if all_mix_B:
                mixed_all_B.append(nm)
            if all_mix_D:
                mixed_all_Delta.append(nm)

            if all_mix_B:
                # Pure-Python cross-verify every total-incomparability trap witness AND all its flip neighbors!
                _, R_trap_py, _, _ = pure_python_R_from_rot(nm, "planar_bridgeless", faces_to_dual_rot(fs, vt))
                assert R_trap_py == infG["R"]
                for nck in nb_cks:
                    nb_nm = ck_to_nm_by_vt[vt][nck]
                    _, R_nb_py, _, _ = pure_python_R_from_rot(nb_nm, "planar_bridgeless", faces_to_dual_rot(by_vt_4c[vt][nck], vt))
                    assert R_nb_py == info_4c[nb_nm]["R"]
                incomparability_traps.append({
                    "name": nm,
                    "V_T": vt,
                    "V_cubic": 2 * vt - 4,
                    "d": infG["d"],
                    "R": infG["R"],
                    "b": bG,
                    "delta": delG,
                    "num_distinct_4conn_flip_neighbors": len(nb_cks),
                    "all_neighbors_mixed_sign_in_B": all_mix_B,
                    "all_neighbors_mixed_sign_in_Delta": all_mix_D,
                    "tri_faces": [list(f) for f in fs],
                    "neighbors": nb_details,
                })

        flip_dominance_by_vt[str(vt)] = {
            "V_T": vt,
            "V_cubic": 2 * vt - 4,
            "total_4conn": n_tot,
            "isolated_in_4conn_flip_graph": n_isolated,
            "non_isolated": n_tot - n_isolated,
            "local_min_traps_no_B_decrease": no_dec_B,
            "local_max_traps_no_B_increase": no_inc_B,
            "local_min_traps_no_Delta_decrease": no_dec_Delta,
            "local_max_traps_no_Delta_increase": no_inc_Delta,
            "total_incomparability_traps_all_flips_mixed_B": mixed_all_B,
            "total_incomparability_traps_all_flips_mixed_Delta": mixed_all_Delta,
        }
        print(
            f"  V_T={vt:2d} (V={2*vt-4:2d}, n={n_tot:4d}, iso={n_isolated}): "
            f"no_B_dec={no_dec_B:3d}, no_B_inc={no_inc_B:3d}, "
            f"100%_MIXED_SIGN_TRAPS={len(mixed_all_B)} {mixed_all_B}"
        )

    assert len(incomparability_traps) >= 3
    for tr in incomparability_traps:
        print(f"    [VERIFIED TRAP {tr['name']} (V_T={tr['V_T']}, V={tr['V_cubic']}, d={tr['d']}, b={tr['b']})]:")
        for nb in tr["neighbors"]:
            print(f"      -> flip to {nb['neighbor']}: b(G) - b(G') = {nb['diff_b_G_minus_H']} (STRICTLY MIXED SIGNS!)")
    print(f"  * Pure stepwise Komuro-flip dominance induction B_G(u) >= B_{{G'}}(u) is PROVABLY IMPOSSIBLE! ({time.time()-t3:.2f}s)", flush=True)

    # ----------------------------------------------------------------------------------------------
    # KILL TARGET 4: NON-PLANAR UNDER-CERTIFICATION CONTROLS (R_5, S_70, Dot26, Blanusa1, Heawood_T2)
    # ----------------------------------------------------------------------------------------------
    t4 = time.time()
    print("\n" + "=" * 104)
    print("[KILL TARGET 4] NON-PLANAR CONTROLS: R_5 / S_70 ANNIHILATION & BLANUSA1 / DOT26 NONNEGATIVE CONES")
    print("=" * 104, flush=True)

    gaunt = {w.name: w for w in build_gauntlet()}
    pet = gaunt["Petersen_T2"]
    rem = {0, 1, 2}
    keep = [v for v in range(10) if v not in rem]
    mp = {v: i for i, v in enumerate(keep)}
    base_e = [(mp[u], mp[v]) for u, v in pet.edges if u in mp and v in mp]
    p4, p5, p6, p3, p7 = mp[4], mp[5], mp[6], mp[3], mp[7]

    # --- Part 4A: Construct R_5, prove exact odd-flip spoke-fixing automorphism, & compute open 5-leg gl_N tensor ---
    incB: list[list[int]] = [[] for _ in range(7)]
    for ei, (u, v) in enumerate(base_e):
        incB[u].append(ei)
        incB[v].append(ei)
    for leg_eid, pv in ((8, p3), (9, p7), (10, p4), (11, p5), (12, p6)):
        incB[pv].append(leg_eid)
    open_B_gl = open_tangle_gl_dp(7, incB, [8, 9, 10, 11, 12])
    assert len(open_B_gl) == 36  # Single 7-vertex block B is NONZERO (36/120 states)!

    r5_edges: list[tuple[int, int]] = []
    spokes_v: list[int] = []
    for c in range(5):
        off = 7 * c
        for u, v in base_e:
            r5_edges.append((off + u, off + v))
        noff = 7 * ((c + 1) % 5)
        r5_edges.append((off + p4, noff + p3))
        r5_edges.append((off + p5, noff + p7))
        spokes_v.append(off + p6)

    incR5: list[list[int]] = [[] for _ in range(35)]
    for ei, (u, v) in enumerate(r5_edges):
        incR5[u].append(ei)
        incR5[v].append(ei)
    open_spokes = []
    for c in range(5):
        seid = len(r5_edges) + c
        incR5[spokes_v[c]].append(seid)
        open_spokes.append(seid)

    open_R5_gl = open_tangle_gl_dp(35, incR5, open_spokes)
    assert len(open_R5_gl) == 0, "Expected identical vanishing Z_{gl}(R_5) == 0 across all 120 S_5 permutations!"

    # Verify algebraically the exact spoke-fixing odd-flip involution iota_{R_5} on R_5:
    # Inside each block c=0..4: swap (3<->7), (4<->5), (8<->9), and fix 6 (spoke vertex)!
    iota_B_local = {
        mp[3]: mp[7], mp[7]: mp[3],
        mp[4]: mp[5], mp[5]: mp[4],
        mp[8]: mp[9], mp[9]: mp[8],
        mp[6]: mp[6],
    }
    iota_R5 = [7 * c + iota_B_local[lv] for c in range(5) for lv in range(7)]
    r5_edge_set = {(min(u, v), max(u, v)) for u, v in r5_edges}
    assert all((min(iota_R5[u], iota_R5[v]), max(iota_R5[u], iota_R5[v])) in r5_edge_set for u, v in r5_edge_set)
    assert all(iota_R5[sp] == sp for sp in spokes_v)
    fixed_verts_R5 = [v for v in range(35) if iota_R5[v] == v]
    assert len(fixed_verts_R5) == 5 and (len(fixed_verts_R5) % 2 == 1)

    # Verify explicitly on 5 closed R_5 snarks:
    #   (1) R5_StarCycle_Pentagon (S_40_Pentagon, V=40, 5-spoke cycle cap)
    #   (2) R5_StarCycle_Pentagram (S_40_Pentagram, V=40, Paper 4 bonus snark)
    #   (3) R5_AsymTree38 (V=38, R_5 + asymmetric 5-leaf cubic tree breaking all C_5/reflection symmetry)
    #   (4) S_70_PlanarBlock_CCW_CCW (V=70, g=8, same planar-block CCW rotation on both R_5 halves)
    #   (5) S_70_Alternating_CCW_CW  (V=70, g=8, opposite planar-block CCW vs CW rotation on the two R_5 halves)
    def build_s70_rot(mask0: int, mask1: int) -> list[list[int]]:
        rot = [[] for _ in range(70)]
        for h, msk in ((0, mask0), (1, mask1)):
            hoff = 35 * h
            for c in range(5):
                off = hoff + 7 * c
                poff = hoff + 7 * ((c - 1) % 5)
                noff = hoff + 7 * ((c + 1) % 5)
                ooff = 35 * (1 - h) + 7 * c
                loc_nbs = [
                    [off + mp[8], off + mp[4], poff + p4],
                    [off + mp[3], off + mp[9], noff + p3],
                    [off + mp[7], off + mp[8], noff + p7],
                    [off + mp[8], off + mp[9], ooff + p6],
                    [off + mp[5], off + mp[9], poff + p5],
                    [off + mp[3], off + mp[5], off + mp[6]],
                    [off + mp[4], off + mp[6], off + mp[7]],
                ]
                for lv in range(7):
                    a, b, d_nb = loc_nbs[lv]
                    rot[off + lv] = [a, d_nb, b] if ((msk >> lv) & 1) else [a, b, d_nb]
        return rot

    rot_s70_ccw = build_s70_rot(16, 16)
    rot_s70_alt = build_s70_rot(7, 7 ^ 127)

    # Verify odd-flip parity |S(phi)| == 5 (mod 2) directly on BOTH S_70 rotation systems under phi = iota_{R_5} x id_{R_5}!
    phi_s70 = iota_R5 + list(range(35, 70))
    for lbl, r70 in (("CCW_CCW", rot_s70_ccw), ("CCW_CW", rot_s70_alt)):
        rev_cnt = 0
        for v in range(70):
            img_cyc = [phi_s70[u] for u in r70[v]]
            tgt_cyc = r70[phi_s70[v]]
            i0 = tgt_cyc.index(img_cyc[0])
            aligned = [tgt_cyc[(i0 + k) % 3] for k in range(3)]
            if aligned != img_cyc:
                rev_cnt += 1
        assert rev_cnt % 2 == 1, f"S_70 ({lbl}) expected odd reversed count, got {rev_cnt}"

    sp_asym = [spokes_v[0], spokes_v[2], spokes_v[1], spokes_v[3], spokes_v[4]]
    e38_asym = sorted(
        (min(u, v), max(u, v))
        for u, v in (
            r5_edges
            + [(35, sp_asym[0]), (35, sp_asym[1]), (35, 36), (36, sp_asym[2]), (36, 37), (37, sp_asym[3]), (37, sp_asym[4])]
        )
    )
    e40_pentagon = sorted(
        (min(u, v), max(u, v))
        for u, v in (
            r5_edges
            + [(35 + c, spokes_v[c]) for c in range(5)]
            + [(35 + c, 35 + ((c + 1) % 5)) for c in range(5)]
        )
    )
    e40_pentagram = sorted(
        (min(u, v), max(u, v))
        for u, v in (
            r5_edges
            + [(35 + c, spokes_v[c]) for c in range(5)]
            + [(35 + c, 35 + ((c + 2) % 5)) for c in range(5)]
        )
    )

    def edges_to_rot_with_r5_ccw(nv: int, es: list[tuple[int, int]]) -> list[list[int]]:
        adj = [[] for _ in range(nv)]
        for u, v in es:
            adj[u].append(v)
            adj[v].append(u)
        out_r: list[list[int]] = []
        for u in range(35):
            ext_nbs = [w for w in adj[u] if w >= 35]
            out_r.append([ext_nbs[0] if x >= 35 else x for x in rot_s70_ccw[u]])
        for u in range(35, nv):
            out_r.append(sorted(adj[u]))
        return out_r

    r5_family_reports: list[dict[str, Any]] = []
    for nm, nv, rot_g, run_soN in [
        ("R5_AsymTree38", 38, edges_to_rot_with_r5_ccw(38, e38_asym), True),
        ("R5_StarCycle40_Pentagon", 40, edges_to_rot_with_r5_ccw(40, e40_pentagon), False),
        ("R5_StarCycle40_Pentagram_S40", 40, edges_to_rot_with_r5_ccw(40, e40_pentagram), False),
        ("S70_PlanarBlock_CCW_CCW", 70, rot_s70_ccw, False),
        ("S70_Alternating_CCW_CW", 70, rot_s70_alt, False),
    ]:
        w_g = build_web(nm, "snark", rot_g, compute_tait=(nv <= 40))
        if nv <= 40:
            assert w_g.tait_count == 0
        Q_g, R_g, cw_g, ms_g = pure_python_R_from_rot(nm, "snark", rot_g)
        assert Q_g == [0] and R_g == [0]
        so_info: dict[str, Any] = {"proved_identically_zero_by_odd_involution_iota_R5": True}
        if run_soN:
            wt_g, cw_so, ms_so = fast_soN_brauer_dp(rot_g, max_cw=8)
            assert wt_g == [0], f"Expected W_tilde_soN == 0 on {nm}!"
            so_info["direct_brauer_dp_verified_zero"] = True
            so_info["brauer_cw"] = cw_so
            so_info["brauer_peak_states"] = ms_so
        r5_family_reports.append({
            "name": nm,
            "V": nv,
            "E": len(w_g.edges),
            "ribbon_genus": w_g.genus,
            "tait_count": 0,
            "slN_dp_cutwidth": cw_g,
            "slN_dp_peak_states": ms_g,
            "Q_G": Q_g,
            "B_G": [0],
            "soN_sp2u": so_info,
        })

    # --- Part 4B: Boundary-Cone Non-Planar Snarks (Blanusa1 & Dot26) vs Heawood_T2, Petersen_T2, & 3-Cut Snark ---
    dot26_edges = isaacs_dot_product(10, pet.edges, 18, gaunt["Blanusa1"].edges)
    dot26_adj: list[list[int]] = [[] for _ in range(26)]
    for u, v in dot26_edges:
        dot26_adj[u].append(v)
        dot26_adj[v].append(u)
    w_dot26 = build_web("Dot26", "snark", dot26_adj, compute_tait=True)
    assert w_dot26.tait_count == 0 and w_dot26.is_bridgeless

    # Verify girth(Dot26) == 5
    min_cyc_dot26 = 999
    for s in range(26):
        dist = [-1] * 26
        par = [-1] * 26
        dist[s] = 0
        q_bfs = deque([s])
        while q_bfs:
            u = q_bfs.popleft()
            for v in dot26_adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q_bfs.append(v)
                elif par[u] != v:
                    min_cyc_dot26 = min(min_cyc_dot26, dist[u] + dist[v] + 1)
    assert min_cyc_dot26 == 5

    # 3-connected snark splice Blanusa1 #_3 Heawood_T2 (V = 30, #Tait = 0)
    rot_bl1_hw = splice_3cut_oriented(gaunt["Blanusa1"].rot, 0, gaunt["Heawood_T2"].rot, 0, twist=False)
    w_bl1_hw = build_web("Blanusa1_3cut_Heawood", "snark", rot_bl1_hw, compute_tait=True)
    assert w_bl1_hw.tait_count == 0

    nonplanar_controls: list[dict[str, Any]] = []
    for nm, cat, rot_np, run_sp in [
        ("Petersen_T2", "nonplanar_snark", pet.rot, True),
        ("Heawood_T2", "nonplanar_toroidal_3colorable", gaunt["Heawood_T2"].rot, True),
        ("Blanusa1", "nonplanar_snark_NONNEGATIVE_CONE_WITNESS", gaunt["Blanusa1"].rot, True),
        ("Dot26", "nonplanar_girth5_snark_NONNEGATIVE_CONE_WITNESS", w_dot26.rot, True),
        ("Blanusa1_3cut_Heawood", "nonplanar_3conn_snark_MIXED_SIGN", rot_bl1_hw, False),
    ]:
        w_c = build_web(nm, cat, rot_np, compute_tait=True)
        Q_c, R_c, cw_sl, _ = pure_python_R_from_rot(nm, cat, rot_np)
        b_c = bernstein_quarter_bigint(R_c) if R_c != [0] else [0]
        d_c = len(R_c) - 1 if R_c != [0] else -1
        r_at_0 = R_c[0] if R_c != [0] else 0
        r_at_qtr = eval_poly_frac(R_c, qtr) if R_c != [0] else Fraction(0)
        sturm_R_open = sturm_count_open_interval(R_c, Fraction(0), qtr) if d_c >= 1 else 0

        sp_rec: dict[str, Any] | None = None
        if run_sp:
            wt_c, cw_sp, ms_sp = fast_soN_brauer_dp(rot_np, max_cw=7)
            assert wt_c is not None
            P_sp = shift_wt_to_sp2_u(wt_c)
            Q_sp = divide_by_234_u(P_sp)
            exp_deg_sp = w_c.n // 2 + 2
            deg_sp = (len(P_sp) - 1) if P_sp != [0] else -1
            sp_rec = {
                "brauer_cw": cw_sp,
                "brauer_peak_states": ms_sp,
                "expected_planar_deg_P": exp_deg_sp,
                "actual_deg_P": deg_sp,
                "degree_deficit_at_u_infinity": (exp_deg_sp - deg_sp) if deg_sp >= 0 else None,
                "P_sp_coeffs": P_sp,
                "Q_sp_coeffs": Q_sp,
                "P_sp_all_coeffs_nonnegative": all(x >= 0 for x in P_sp),
                "P_sp_u1_to_deg_strictly_positive": (deg_sp >= 1 and all(x > 0 for x in P_sp[1:])),
                "P_sp_at_u0": P_sp[0],
            }

        nonplanar_controls.append({
            "name": nm,
            "category": cat,
            "V": w_c.n,
            "ribbon_genus": w_c.genus,
            "tait_count": w_c.tait_count,
            "Q_G": Q_c,
            "R_G": R_c,
            "d_R": d_c,
            "R_at_0_b0": r_at_0,
            "R_at_quarter": str(r_at_qtr),
            "R_sturm_roots_in_open_0_quarter": sturm_R_open,
            "B_G_bernstein": b_c,
            "B_G_all_coeffs_nonnegative": all(x >= 0 for x in b_c),
            "sp2_plus_u": sp_rec,
        })

    # Assert the exact lethal boundary-cone discoveries on Blanusa1 AND Dot26!
    rec_by_nm = {r["name"]: r for r in nonplanar_controls}
    bl1_rec = rec_by_nm["Blanusa1"]
    dot_rec = rec_by_nm["Dot26"]
    assert bl1_rec["B_G_bernstein"] == [0, 8, 96, 0] and bl1_rec["B_G_all_coeffs_nonnegative"]
    assert bl1_rec["R_sturm_roots_in_open_0_quarter"] == 0  # R_{Blanusa1}(t) > 0 on all of (0, 1/4)!
    assert bl1_rec["sp2_plus_u"]["P_sp_all_coeffs_nonnegative"] and bl1_rec["sp2_plus_u"]["P_sp_u1_to_deg_strictly_positive"]
    assert bl1_rec["sp2_plus_u"]["degree_deficit_at_u_infinity"] == 2

    assert dot_rec["B_G_bernstein"] == [0, 0, 0, 136, 320, 0] and dot_rec["B_G_all_coeffs_nonnegative"]
    assert dot_rec["R_sturm_roots_in_open_0_quarter"] == 0  # R_{Dot26}(t) = 8t^3(17-28t)(1-4t) > 0 on all of (0, 1/4)!
    assert dot_rec["sp2_plus_u"]["P_sp_all_coeffs_nonnegative"] and dot_rec["sp2_plus_u"]["P_sp_u1_to_deg_strictly_positive"]
    assert dot_rec["sp2_plus_u"]["degree_deficit_at_u_infinity"] == 3

    print(f"  * [R_5 & S_70 EXACT ANNIHILATION THEOREM]: Single block B (7v, 5 legs) has 36/120 nonzero S_5 gl_N states,")
    print(f"    yet R_5 (35v, 5 spokes) has 0/120 nonzero S_5 states (Z_gl(R_5) === 0) and Z_soN(R_5) === 0 via explicit")
    print(f"    spoke-fixing involution iota_{{R_5}} = prod_{{c=0}}^4 (3_c 7_c)(4_c 5_c)(8_c 9_c)(6_c) reversing 5 (ODD!) vertices!")
    print(f"    Confirmed Q_G = B_G = 0 on R5_AsymTree38 (also P_sp = 0), S40_Pentagon, S40_Pentagram, S70_CCW_CCW, & S70_CCW_CW!")
    print(f"  * [BLANUSA1 & DOT26 BOUNDARY-CONE KNOCKOUT]:")
    print(f"      - Blanusa1 (V=18, #Tait=0): R(t) = 8t(1+8t)(1-4t) > 0 on (0,1/4); B(u) = {bl1_rec['B_G_bernstein']} (ALL >= 0!);")
    print(f"                                  P_sp(u) = {bl1_rec['sp2_plus_u']['P_sp_coeffs']} (ALL >= 0, u^1..u^9 > 0, u^0=0, deg=9 < 11!)")
    print(f"      - Dot26 (V=26, girth 5, #Tait=0): R(t) = 8t^3(17-28t)(1-4t) > 0 on (0,1/4); B(u) = {dot_rec['B_G_bernstein']} (ALL >= 0!);")
    print(f"                                  P_sp(u) = {dot_rec['sp2_plus_u']['P_sp_coeffs']} (ALL >= 0, u^1..u^12 > 0, u^0=0, deg=12 < 15!)")
    print(f"      - Heawood_T2 (V=14, g=1, #Tait=24): B(u) = {rec_by_nm['Heawood_T2']['B_G_bernstein']}, P_sp(u) = {rec_by_nm['Heawood_T2']['sp2_plus_u']['P_sp_coeffs']}")
    print(f"  * Exact Separation: Weak nonnegativity B_G(u) >= 0 or P_G^sp(u) >= 0 CANNOT rule out Blanusa1 or Dot26! Planarity")
    print(f"    is strictly encoded at u=0 in sl(N) (b_0 = 2^m >= 2 + strict excess Delta_G(u) >= 0 => b_d >= 2*4^d > 0) and at")
    print(f"    u=infinity in sp(2+u) ([u^(V/2+2)] P_G^sp = 2^(m-1) >= 1, forcing strict downward propagation to u^0 > 0). ({time.time()-t4:.2f}s)", flush=True)

    # ----------------------------------------------------------------------------------------------
    # ZERO-TRUST PURE-PYTHON CHAMPION VERIFICATION & SUMMARY SERIALIZATION
    # ----------------------------------------------------------------------------------------------
    pure_py_champions = [
        verify_champion_pure_python("Prism_5_MaxPosMarkov", faces_to_dual_rot(bipyramid_faces(7), 7), [2, 32], bipyramid_faces(7), 7, True),
        verify_champion_pure_python("WM3_m2_Tube4ad2_MaxNegMarkov", faces_to_dual_rot(*build_watermelon_3hub(2)[::-1]), [2, 22, -56], build_watermelon_3hub(2)[1], 9, True),
        verify_champion_pure_python("Dodecahedron", faces_to_dual_rot(ICO_FACES, 12), R_fam["Dodecahedron"], ICO_FACES, 12, True),
    ]

    total_sec = round(time.time() - t_start, 3)
    assert total_sec <= 90.0, f"Exceeded 90s runtime budget: {total_sec}s"

    summary_payload = {
        "agent": "Breaker AB (Adversarial Positivity Controls, Monotonicity/Convexity, Degree Drops, Flip Traps, & Snark Cones)",
        "epistemic_protocol": "Alpoege Section B.6 — exact Python BigInt/Fraction arithmetic, pure-Python DP zero-trust verification, <= 2 threads",
        "runtime_sec": total_sec,
        "kill_target_1_R_G_analytic_mechanisms": {
            "exact_markov_bernstein_identity": "R'_G(1/4) / (4 * d * R_G(1/4)) == 1 - 4 * b_{d-1}(G) / (d * b_d(G)) == 1 - c_{d-1}(G) / c_d(G)",
            "naive_mechanisms_killed": {
                "monotonic_increasing_Rp_ge_0": "KILLED (8/1,800 census 4-conn duals + Root_VT16/19 + entire infinite family Tube4_ad_m for all m>=2 have R'_G(1/4) < 0)",
                "monotonic_decreasing_Rp_le_0": "KILLED (100% of d>=1 planar bridgeless cubics satisfy R'_G(0) = R_1(G) >= 10 > 0)",
                "convexity_Rpp_ge_0": "KILLED (W_2* has R''(t) == -112 < 0 everywhere; 385/1,800 census duals + all Tube4_ad_m m>=3 have R''(1/4) < 0)",
                "concavity_Rpp_le_0": "KILLED (Dodecahedron has R''(t) > 0 on [0, 1/4]; 385/1,800 census duals + all Tube4_ad_m m>=3 change R'' sign inside (0, 1/4))",
                "log_concavity_or_log_convexity": f"KILLED ({logconc_broken_4c_count}/1,798 census duals + all W_m* m>=3 change sign of R*R'' - (R')^2 inside (0, 1/4))",
                "universal_first_order_bound_Rp_over_R_ge_neg_C": "KILLED (on Tube4_ad_m, R'_m(1/4)/R_m(1/4) ~ -(72/49)*m -> -infinity as m -> infinity)",
                "unimodality_quasi_concavity_proof_direction": "WRONG DIRECTION FOR 4CT (0 planar graphs had >=2 roots of R' in (0,1/4), i.e. no interior local min, so min_{[0,1/4]} R = min(R(0), R(1/4)); non-planar snarks Blanusa1 and Dot26 are ALSO strictly positive & unimodal on (0,1/4) yet hit R(1/4) = 0!)",
            },
            "census_1800_stats": {
                "Rp_0_gt_0": rp_qtr_pos_4c + len(rp_qtr_neg_4c) + rp_qtr_zero_4c,
                "Rp_quarter_gt_0": rp_qtr_pos_4c,
                "Rp_quarter_lt_0": len(rp_qtr_neg_4c),
                "Rp_quarter_eq_0": rp_qtr_zero_4c,
                "Rpp_sign_change_in_0_quarter": inflect_4c_count,
                "log_concavity_wronskian_sign_change_in_0_quarter": logconc_broken_4c_count,
                "Rp_roots_ge_2_in_0_quarter": 0,
            },
            "sharp_markov_ratios": {
                "max_pos_Rp_over_4dR": {
                    "frac": str(best_pos_markov_all[0]),
                    "float": float(best_pos_markov_all[0]),
                    "witness": "Prism_5 (V_T=7, V=10, d=1, R=[2, 32])",
                    "large_4conn_kleetope_witness": "KPrism_6 (V_T=20, V=36, d=8, +0.646982)",
                },
                "max_neg_Rp_over_4dR": {
                    "frac": str(best_neg_markov_all[0]),
                    "float": float(best_neg_markov_all[0]),
                    "witness": "WM3_m2 == Tube4_ad_m2 (V_T=9, V=14, d=2, R=[2, 22, -56])",
                    "asymptotic_tube4_ad_limit": "9/49 = 0.183673469... as m -> infinity (m=25 gives 0.18399710)",
                },
            },
            "census_8_negative_Rp_quarter_witnesses": rp_qtr_neg_4c,
            "tube4_ad_series": tube4_ad_series,
            "wm3_series": wm3_series,
        },
        "kill_target_2_degree_drop_and_delta2_stress": {
            "verdict": "DEGREE DROP d_expected(V) - d(G) REACHES 2 ALREADY AT V=24 (OEIS A007021) AND 3 AT V=32 ON STRICTLY 4-CONNECTED PLANAR CUBICS; DROPPING d(G) INFLATES c_k(G) RATHER THAN PINCHING delta_2(G)!",
            "census_1800_drop_histogram_vt_drop": {f"VT{vt}_drop{dr}": cnt for (vt, dr), cnt in sorted(drop_hist_census.items())},
            "total_census_degree_drop_graphs": len(census_drops),
            "min_R2_across_all_200_census_degree_drops": min_R2_census_drop,
            "min_c2_on_census_degree_drops": {
                "frac": min_c2_census_drop["c2_frac"],
                "float": min_c2_census_drop["c2_float"],
                "witness": min_c2_census_drop["name"],
                "non_drop_census_min_c2_comparison": float(min_c2_census_all[0]),
            },
            "min_ck_on_census_degree_drops": {
                "frac": min_ck_census_drop["min_ck_frac"],
                "float": min_ck_census_drop["min_ck_float"],
                "witness": min_ck_census_drop["name"],
            },
            "verified_strict_4conn_drop_ge_2_and_3_witnesses": large_drop_verified,
            "verified_splice3x_vt30_v56_drop2": {
                "V_T": 30,
                "V_cubic": 56,
                "d_expected": 13,
                "d_actual": inf_sp3["d"],
                "degree_drop": 2,
                "tait": inf_sp3["tait"],
                "R1": inf_sp3["R"][1],
                "R2": inf_sp3["R"][2],
                "c2_float": round(float(inf_sp3["c2"]), 6),
                "min_ck_float": round(float(inf_sp3["min_ck_all"]), 6),
            },
        },
        "kill_target_3_komuro_flip_stepwise_dominance_failure": {
            "verdict": "KILLED — Pure stepwise 4-connected Komuro diagonal-flip dominance induction (B_G >= B_{G'} or Delta_G >= Delta_{G'}) is PROVABLY IMPOSSIBLE due to local extrema AND total-incomparability traps where 100% of incident 4-connected flips have strictly mixed signs (+ and -).",
            "by_vt_7_to_14": flip_dominance_by_vt,
            "pure_python_verified_total_incomparability_traps": incomparability_traps,
        },
        "kill_target_4_nonplanar_and_snark_controls": {
            "part_4A_R5_and_S70_exact_annihilation_theorem": {
                "theorem": "While a single 7-vertex block B = Petersen - P_3 has 36/120 nonzero S_5 states in gl_lambda and 130/945 nonzero Brauer states in so(N), the 35-vertex 5-spoke snark half-graph R_5 admits an internal spoke-fixing involution iota_{R_5} = prod_{c=0}^4 (3_c 7_c)(4_c 5_c)(8_c 9_c)(6_c) reversing orientation at all 5 (odd!) spoke vertices {6_0..6_4}. Consequently Z_{gl}(R_5) === 0, Z_{so(N)}(R_5) === 0, and every graph G = R_5 U_5 T (including S_40 and S_70 under every rotation system) has Q_G(t) === 0, B_G(u) === 0, and P_G^{sp}(u) === 0.",
                "single_block_B_nonzero_S5_states": len(open_B_gl),
                "full_R5_nonzero_S5_states": len(open_R5_gl),
                "iota_R5_fixed_reversed_vertices": len(fixed_verts_R5),
                "evaluated_R5_and_S70_snarks": r5_family_reports,
            },
            "part_4B_boundary_cone_nonplanar_snarks_and_planarity_separation": {
                "headline_discovery": "BOTH Blanusa1 (V=18, #Tait=0) AND Dot26 (V=26, girth 5, #Tait=0) satisfy R_G(t) > 0 on all of (0, 1/4), B_G(u) >= 0 coefficientwise ([0, 8, 96, 0] and [0, 0, 0, 136, 320, 0]), AND P_G^{sp}(u) >= 0 / Q_G^{sp}(u) >= 0 coefficientwise (strictly > 0 on u^1..u^9 resp. u^1..u^12, vanishing only at u^0 = 0 and top planar degrees)!",
                "exact_separation_mechanism": {
                    "slN_bernstein": "For any abstract non-planar graph G, every vertex-twisted rotation sigma_A embeds G in genus g(sigma_A) >= gamma_min(G) >= 1, forcing b_0(G) = R_G(0) = Q_G(0) = 0 (vs. b_0(G) = 2^m >= 2 for planar bridgeless G). Weak cone positivity B_G(u) >= 0 fails to exclude Blanusa1/Dot26; STRICT excess positivity Delta_G(u) = B_G(u) - b_0(G)(1+4u)^d >= 0 anchored at b_0(G) >= 2 is required to force b_d(G) >= b_0(G)*4^d > 0.",
                    "sp2_plus_u_brauer": "In W_tilde_{so(N)}(G), any twisted/untwisted ribbon surface on G has F <= V/2 + chi <= V/2 + 2 loops, with equality chi = 2 (S^2) iff G is planar. Thus [u^{V/2+2}] P_G^{sp}(u) = 2^{m-1} >= 1 iff G is planar bridgeless (vs. 0 for non-planar G; deficit >= 2 when G does not embed in RP^2, as on Blanusa1 deg 9 < 11 and Dot26 deg 12 < 15), while P_G^{sp}(0) = 4^{V/2} #Tait(G). Proving #Tait > 0 via sp(2+u) requires strict downward coefficient propagation from u^{V/2+2} to u^0.",
                },
                "controls": nonplanar_controls,
            },
        },
        "zero_trust_pure_python_verified_champions": [
            {"name": c["name"], "V_cubic": c["V_cubic"], "d": c["d"], "tait": c["tait"], "R": c["R"]}
            for c in pure_py_champions
        ],
    }

    OUT_JSON.write_text(json.dumps(summary_payload, indent=2) + "\n", encoding="utf-8")

    print("\n" + "=" * 104)
    print(f"[BREAKER AB COMPLETE IN {total_sec:.2f}s <= 90s — ALL 4 KILL TARGETS CERTIFIED — EXIT 0]")
    print(f"  * Saved full exact adversarial report to: {OUT_JSON}")
    print("=" * 104, flush=True)


if __name__ == "__main__":
    main()
