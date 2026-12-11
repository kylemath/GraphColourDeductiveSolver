#!/usr/bin/env python3
"""
Analytic Seed S5 for Paper 5 (`seed_p5_sln_son_and_c2_bounds.py`)
=================================================================

Investigates and proves THREE crisp mathematical results under strict Alpöge Section B.6
epistemic discipline (separating PROVED THEOREMS, CONSTRUCTIVELY REFUTED CLAIMS, and
EMPIRICALLY VERIFIED DISCOVERIES with exact scope):

  [GATE 1] Bar-Natan Remark 1.4 Test — `sl(N)` vs. `so(N)` vs. `sp(2n)` Weight Systems,
           Exact `w_1` Orientable/Non-Orientable Split, & Cvitanović Negative-Dimension Duality:
    - Computes the exact `so(N)` weight system `W_tilde_{so(N)}(G, sigma) in Z[N]` (with Bar-Natan's
      orthonormal inner product `<X, Y> = -(1/2) tr(X Y)` on `{L_{ab} = E_{ab} - E_{ba}}_{1<=a<b<=N}`)
      by THREE independent methods that agree 100% bit-for-bit:
        (i)   Direct matrix structure-constant tensor contraction `f_{ijk} = -(1/2) tr(L_i [L_j, L_k])`
              via `np.tensordot` at `N = 2, 3, 4, 5, 6`;
        (ii)  Exact `2^E` unoriented ribbon edge-twist state sum (`V <= 12`);
        (iii) Exact `O((2k - 1)!!)` Brauer strand-matching Frontier Transfer DP (`V <= 30`, including
              `Dodecahedron` `V = 20` and `165` 4-connected planar duals).
    - PROVED (Topological `w_1` Orientable + Non-Orientable Decomposition):
      For `W_hat_{so(N)}(G, sigma) := (-1)^E W_tilde_{so(N)}(G, sigma) = sum_{tau in F_2^E} (-1)^|tau| N^{b(tau)}`:
        * `T_tau` is orientable (`w_1(T_tau) = 0`) iff `tau in C^*(G) = im(delta : F_2^V -> F_2^E)`
          (the `2^{V-1}` edge-cuts), where `|delta(A)| == |A| (mod 2)` on cubic graphs;
        * Hence `W_hat_{so(N)}(G, sigma) = (1/2) P_{(G,sigma)}(N) + W^{non-or}_{so(N)}(G, sigma)`,
          where `P_{(G,sigma)}(N) = W_{sl(N)}(G, sigma)` is the orientable Bar-Natan `sl(N)` polynomial
          and `deg_N W^{non-or}_{so(N)} <= V/2 + 1` (leading non-orientable term `-E * N^{V/2 + 1}`
          from single-twist `RP^2` states on 3-connected planar `G`).
        * Exact specialization triad on every planar `(G, sigma)` (and sign fix to Bar-Natan eq. (4),
          `W_{sl(2)}(G) = (-2)^{V/2} W_tilde_{so(3)}(G)`):
              W_hat_{so(3)}(G)   = #Tait(G),
              W_hat_{so(4)}(G)   = 2^{1 + V/2} #Tait(G)   [via so(4) = su(2)_+ (+) su(2)_-],
              W_tilde_{so(-2)}(G) = 2^{V/2} W_{sl(2)}(G) = 4^{V/2} #Tait(G).
    - PROVED / CONSTRUCTIVELY REFUTED (`so(N)` Fails `[3, inf)` Positivity via Non-Orientable States):
      Unlike `W_{sl(N)}(G)`, `W_hat_{so(N)}(G)` DOES NOT preserve `[N_crit, inf)` zero-freeness or
      `(N - 3)`-Bernstein/Taylor positivity on planar bridgeless cubics!
        * Minimal 4-connected planar counterexample: `J84_Dual` (`T8_1`, `V = 12`, dual of the 8-vertex
          Snub Disphenoid `J_84`), and its triangle inflation `RandT9_34 = J84_Dual #_3 K_4` (`V = 14`):
              W_hat_{so(N)}(J84_Dual) = N(N - 1)(N - 2)(N^5 - 15 N^4 + 115 N^3 - 378 N^2 + 328 N + 288).
          At rational `N = 16/5 = 3.2 in (3, 4)`, `W_hat_{so(16/5)}(J84_Dual) = -6994944/390625 < 0`
          and `W_hat_{so(16/5)}(RandT9_34) = -41969664/1953125 < 0` (two real roots `3.07248...` and
          `3.32588...` strictly inside `(3, 4)`!), because the non-orientable `w_1 != 0` sector
          (`-67909.27 < 0`) overwhelms the strictly positive `sl(N)` half (`+67887.78 > 0`).
        * On `Dodecahedron` (`V = 20`), `(N - 3)`-Taylor has cubic coefficient `-41,274 < 0`.
        * Across `165` 4-connected planar duals (`V = 8..30`), `75 / 165` fail `(N - 3)`-Taylor
          positivity and `49 / 165` have exact Sturm-certified real roots `> 3`.
    - PROVED + EMPIRICAL SURPRISE (Cvitanović–Mkrtchyan `so(-2n) <-> sp(2n)` Duality):
      Direct `sp(2n)` matrix-trace structure-constant contraction confirms
          W_{sp(2n), tr}(G, sigma) = (-1)^{V/2} W_{so(-2n), tr}(G, sigma) = 2^{-V/2} W_tilde_{so(-2n)}(G, sigma).
      Substituting `N = -M` (`M = 2n >= 2`) flips the sign of odd-Euler-genus non-orientable surfaces
      (`chi(S_hat) = 2 - k == k (mod 2)`), turning `-E * N^{V/2+1}` into `+E * M^{V/2+1} > 0`.
      Empirically (NOT yet proved in general), across ALL `165 / 165` 4-connected planar duals plus
      `K4, Prism3, Prism5, TruncTet, Dodecahedron` (`170 / 170` planar bridgeless cubics),
      `W_tilde_{so(-(2 + u))}(G) = 2^{V/2} W_{sp(2 + u), tr}(G)` has 100% strictly positive Taylor
      coefficients in `u = M - 2 >= 0` (hence zero real roots on `M in [2, inf)`), while failing on
      non-planar toroidal `Heawood_T2` (`min = -1,225,216 < 0`) and snark `Blanusa1` (`u^0 = 0`).

  [GATE 2] Exact Inductive Excess Algebra `Delta_G(u) := B_G(u) - b_0(G)(1 + 4u)^d`:
    - PROVED symbolically and verified constructively on 2-cut and 3-cut composites:
        * 2-edge-cut: `Delta_{G1 #_2 G2}(u) = b_0(G1)(1+4u)^{d1} Delta_{G2}(u) + b_0(G2)(1+4u)^{d2} Delta_{G1}(u) + Delta_{G1}(u) Delta_{G2}(u)`.
        * 3-edge-cut: `Delta_{G1 #_3 G2}(u) = (b_0(G1)/2)(1+4u)^{d1} Delta_{G2}(u) + (b_0(G2)/2)(1+4u)^{d2} Delta_{G1}(u) + (1/2) Delta_{G1}(u) Delta_{G2}(u)`.
    - PROVED unconditionally:
        * `Delta_G >= 0` holds for ALL bridgeless planar cubic multigraphs iff `Delta_G >= 0` holds
          for all cyclically 4-edge-connected planar cubics (`b_0(G) = 2`, duals of 4-connected
          simple spherical triangulations).
        * `delta_0(G) = 0`, `b_0(G) = 2^m` (`m` = number of 2-edge-cut prime factors).
        * `delta_1(G) = R_1(G) >= 5 b_0(G) = 5 * 2^m >= 10 > 0` for all `d(G) >= 1` (by `close_r2`
          Theorem 2 + 2-cut/3-cut induction), so `c_1(G) = b_0(G) + R_1(G)/(4 d) >= b_0(G)(1 + 5/(4 d))`
          (for 3-connected `b_0 = 2`: `c_1(G) = 2 + R_1(G)/(4 d) >= 2 + 5/(2 d) > 2 = c_0(G)`).
        * `delta_d(G) = 4^d (#Tait(G)/3 - b_0(G)) >= 0`: by `V_4 = Z_2 x Z_2` flow conservation
          (`#Tait(G1 #_2 G2) = #Tait(G1) #Tait(G2) / 3`, `#Tait(G1 #_3 G2) = #Tait(G1) #Tait(G2) / 6`)
          and free `S_3`-action `#Tait(G_i) >= 6` on each prime factor (unconditional on planar `G_i`
          by `FourColor/Main.lean`), `#Tait(G) >= 6^m / 3^{m-1} = 3 * 2^m = 3 b_0(G)` ALWAYS, making
          `b_0(G)(1 + 4u)^d` the exact tight lower envelope matching BOTH `k = 0` and `k = d` across
          arbitrary 2-cuts and 3-cuts of `K_4` and `Theta`!

  [GATE 3] Exact Closed Forms & Census for `delta_2(G) = 4(d-1)R_1(G) + R_2(G)` and `delta_{d-1}(G)`:
    - PROVED Universal Taylor-at-`1/4` Identity:
          B_G(u) = sum_{j=0}^d ((-1)^j R_G^{(j)}(1/4) / (4^j j!)) (1 + 4u)^{d - j}
          ==> delta_{d-1}(G) = 4^{d-1} [ d (#Tait(G)/3 - b_0(G)) - (1/4) R'_G(1/4) ],
      and Dual-Petrie / IHX identities `delta_2(G) = (4d - 3) R_1(G) + Q_2(G)` and
      `delta_2(G_H) - delta_2(G_I) = 4(d - 1) R_1(G_X) + R_2(G_X)` (when `d(G_I) = d(G_H) = d`).
    - PROVED Exact Closed Forms on `Tube4_m` (`V = 8m - 2`, `d = 2m - 2`, verified `m = 2..30`):
        * `delta_2(Tube4_2) = 32`, `delta_2(Tube4_m) = 105 m^2 - 95 m - 102 > 0` (`m >= 3`),
          `c_2(Tube4_m) -> 169/32 = 5.28125`;
        * `R'_{Tube4_m}(1/4) = (24/343) * ((20 - 21 m) 2^m + (7 m - 5) 4^{-(m-1)}) < 0` (`m >= 2`);
        * `delta_{d-1}(Tube4_m) = 4^{2m-3} [ (2m-2)(2^m - 2) + (6/343)((21m - 20) 2^m - (7m - 5) 4^{-(m-1)}) ] > 0`.
    - PROVED Exact Closed Forms on 3-Hub Watermelon `W_m*` (`V = 6m + 2`, `d = floor((3m - 1)/2)`, verified `m = 2..12`):
        * `#Tait(W_m*) = (2^{3m-1} + 12 * 2^m + 36 - 80 (-1)^m) / 3` (`m >= 2`);
        * `delta_2(W_2*) = 32`, `delta_2(W_3*) = 732`, and for all `m >= 4`:
          `delta_2(W_m*) = 4(floor((3m - 1)/2) - 1)(3 * 2^m + 4) + 2^{3m - 1} + 3 * 2^m + 32 > 0`.
    - Full Census (`Dodecahedron`, `V19_Dual`, `G28_Dual`, `T30_Dual`, `Buckyball_C60`, `169` 4-connected
      duals, & `breaker_r2` extreme SA champions up to `V = 126`): `0` violations of `delta_2 > 0` or
      `delta_{d-1} > 0` (`d >= 2`); global sharpest ratio `max -R_2/(4(d-1)R_1) = 7/11 = 0.636363... < 1`,
      `min_{d>=2} delta_2 = 32`, `min_{d>=2} c_2 = 4`, `min_{d>=2} delta_{d-1}/4^{d-1} = 11/2`,
      `min_{d>=2} c_{d-1} = 19/4 = 4.75`, all attained on `Tube4_2` (`= W_2*`, `V = 14, d = 2`).
"""
from __future__ import annotations

from collections import Counter, defaultdict
from concurrent.futures import Future, ThreadPoolExecutor
from fractions import Fraction
import json
from math import comb
from pathlib import Path
import random
import sys
import time

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

# Read-only imports from existing laboratory modules
from adv_review_needle2_bernstein import (
    bernstein_quarter_bigint,
    build_rand_t9_34,
    build_watermelon_3hub,
    eval_poly_frac,
    faces_to_dual_rot,
    poly_mul,
    run_probe_7b,
    splice_2cut_genus_additive,
    splice_3cut_oriented,
)
from breaker_r2_bernstein_counterexample_hunt import (
    ROOT_VT19_FACES,
    build_g28_faces,
    build_tube4_family,
)
from close_r2_penrose_bkw_and_b1 import (
    blind_Q_R_bernstein_from_penrose,
    blind_ihx_rewire_opp,
    blind_penrose_frontier_dp_from_opp,
    blind_rot_to_dart_opp,
    poly_add,
    poly_trim,
    sturm_count_open_interval,
)
from gauntlet import CubicWeb, build_gauntlet, build_web, dual_cubic_from_oriented_triangulation
from probe_2_genus_poly import make_extra_planar_cubics
from probe_7_bernstein_and_transfer_dp import build_buckyball_C60

OUT_JSON = HERE / "seed_p5_summary.json"


# ==================================================================================================
# SHARED HELPERS FOR MIN-CUTWIDTH ORDER, BRAUER TRANSFER DP, & DIRECT MATRIX TENSOR CONTRACTION
# ==================================================================================================

def min_cutwidth_vertex_order_from_opp(n: int, opp: list[int]) -> tuple[list[int], int]:
    """Deterministic greedy minimum edge-cutwidth vertex ordering from half-edge pairing `opp`."""
    v_adj = [{opp[3 * v + j] // 3 for j in range(3)} for v in range(n)]
    best_ord: list[int] = list(range(n))
    best_cw = 10 ** 9
    for s in range(n):
        used = [False] * n
        used[s] = True
        order = [s]
        touch = [0] * n
        for j in range(3):
            touch[opp[3 * s + j] // 3] += 1
        cur_c = 3
        max_c = 3
        for _ in range(1, n):
            cands = [u for u in range(n) if not used[u] and touch[u] > 0]
            if not cands:
                cands = [u for u in range(n) if not used[u]]
            u = max(cands, key=lambda x: (touch[x], sum(touch[w] for w in v_adj[x] if not used[w]), -x))
            used[u] = True
            order.append(u)
            cur_c += 3 - 2 * touch[u]
            if cur_c > max_c:
                max_c = cur_c
                if max_c >= best_cw:
                    break
            for j in range(3):
                nb = opp[3 * u + j] // 3
                if not used[nb]:
                    touch[nb] += 1
        if max_c < best_cw:
            best_cw = max_c
            best_ord = order
    return best_ord, best_cw


def soN_brauer_transfer_dp(rot: list[list[int]] | list[tuple[int, int, int]]) -> tuple[list[int], int, int]:
    """
    Exact polynomial W_tilde_{so(N)}(G, sigma) in Z[N] via unoriented Brauer strand-matching
    Frontier Transfer DP. At frontier cutwidth k, active strand states are fixed-point-free
    involutions on 2k ports (at most (2k - 1)!! states: 105 at k=4, 945 at k=5, 10395 at k=6).

    Returns (coeffs_low_to_high, cutwidth, max_active_states).
    """
    n, opp = blind_rot_to_dart_opp(rot)
    assert n % 2 == 0
    best_ord, best_cw = min_cutwidth_vertex_order_from_opp(n, opp)

    # (-1)^V = +1 because V = n is even for every trivalent graph.
    frontier: list[tuple[int, int]] = []  # sorted list of (eid, dart_in_S)
    states: dict[tuple[int, ...], dict[int, int]] = {(): {0: 1}}
    max_st = 1

    for v in best_ord:
        v_darts = [3 * v, 3 * v + 1, 3 * v + 2]
        v_eids = [min(d, opp[d]) for d in v_darts]
        assert len(set(v_eids)) == 3, "Self-loop not allowed"
        f_map = {eid: (idx, d_in) for idx, (eid, d_in) in enumerate(frontier)}
        closing_j = [j for j in range(3) if v_eids[j] in f_map]
        opening_j = [j for j in range(3) if v_eids[j] not in f_map]

        new_frontier = sorted(
            [(eid, d_in) for (eid, d_in) in frontier if eid not in set(v_eids)]
            + [(v_eids[j], v_darts[j]) for j in opening_j]
        )
        k_old = len(frontier)
        k_new = len(new_frontier)
        base_v = 2 * k_old

        surv_ports: list[int] = []
        for eid, _ in new_frontier:
            if eid in f_map:
                oi = f_map[eid][0]
                surv_ports.extend((2 * oi, 2 * oi + 1))
            else:
                jo = v_eids.index(eid)
                surv_ports.extend((base_v + 2 * jo, base_v + 2 * jo + 1))
        local_to_new = {lp: idx for idx, lp in enumerate(surv_ports)}

        # Each closing edge chooses untwisted (bit=0, weight -1: i<->j', j<->i')
        # or Mobius-twisted (bit=1, weight +1: i<->i', j<->j').
        twist_configs: list[tuple[int, dict[int, int]]] = []
        for tmask in range(1 << len(closing_j)):
            sgn = 1
            em: dict[int, int] = {}
            for bi, jc in enumerate(closing_j):
                oi = f_map[v_eids[jc]][0]
                p0, p1 = 2 * oi, 2 * oi + 1
                q0, q1 = base_v + 2 * jc, base_v + 2 * jc + 1
                if (tmask >> bi) & 1:
                    em[p0] = q0
                    em[q0] = p0
                    em[p1] = q1
                    em[q1] = p1
                else:
                    sgn = -sgn
                    em[p0] = q1
                    em[q1] = p0
                    em[p1] = q0
                    em[q0] = p1
            twist_configs.append((sgn, em))

        internal_ports = [p for p in range(2 * k_old + 6) if p not in local_to_new]
        next_states: dict[tuple[int, ...], dict[int, int]] = defaultdict(lambda: defaultdict(int))

        for mate, poly in states.items():
            # Fixed CCW vertex pairing from -tr(E_{i0 j0} E_{i1 j1} E_{i2 j2}):
            # j0 (base+1) <-> i1 (base+2), j1 (base+3) <-> i2 (base+4), j2 (base+5) <-> i0 (base+0)
            sv_mate = list(mate) + [base_v + 5, base_v + 2, base_v + 1, base_v + 4, base_v + 3, base_v + 0]
            for sgn, em in twist_configs:
                vis: set[int] = set()
                nmate = [0] * (2 * k_new)
                for ni, slp in enumerate(surv_ports):
                    cur = sv_mate[slp]
                    while cur in em:
                        vis.add(cur)
                        nxt = em[cur]
                        vis.add(nxt)
                        cur = sv_mate[nxt]
                    nmate[ni] = local_to_new[cur]
                add_loops = 0
                for ip in internal_ports:
                    if ip not in vis:
                        add_loops += 1
                        cur = ip
                        while cur not in vis:
                            vis.add(cur)
                            nxt = em[cur]
                            vis.add(nxt)
                            cur = sv_mate[nxt]
                t_nm = tuple(nmate)
                dest = next_states[t_nm]
                for lp_prev, cnt in poly.items():
                    nv = dest[lp_prev + add_loops] + cnt * sgn
                    if nv == 0:
                        del dest[lp_prev + add_loops]
                    else:
                        dest[lp_prev + add_loops] = nv
                if not dest:
                    del next_states[t_nm]

        states = next_states
        frontier = new_frontier
        if len(states) > max_st:
            max_st = len(states)

    assert frontier == []
    po = states.get((), {})
    if not po:
        return [0], best_cw, max_st
    return poly_trim([po.get(i, 0) for i in range(max(po) + 1)]), best_cw, max_st


def soN_bruteforce_2E_with_w1_split(rot: list[list[int]] | list[tuple[int, int, int]]) -> tuple[list[int], list[int], list[int]]:
    """
    Exact 2^E edge-twist ribbon state sum for W_tilde_{so(N)}(G, sigma), simultaneously
    splitting states tau in F_2^E into:
      - Orientable states (w_1(T_tau) == 0 <=> tau in C^*(G), the cut subspace im(delta)),
      - Non-orientable states (w_1(T_tau) != 0 <=> tau not in C^*(G)).
    Returns (W_tilde_total, W_hat_orientable, W_hat_nonorientable) as polynomials in N.
    """
    n, opp = blind_rot_to_dart_opp(rot)
    edges: list[tuple[int, int]] = []
    eid_of_dart = [0] * (3 * n)
    for d in range(3 * n):
        if d < opp[d]:
            eid = len(edges)
            edges.append((d, opp[d]))
            eid_of_dart[d] = eid
            eid_of_dart[opp[d]] = eid
    m_e = len(edges)
    assert m_e <= 18, "2^E brute force intended for V <= 12 (E <= 18)"

    # Build exact cut space C^*(G) = { delta(A) : A subset V } subset F_2^E (size 2^{V-1} for connected G)
    v_cut_mask = [0] * n
    for v in range(n):
        mk = 0
        for j in range(3):
            mk ^= 1 << eid_of_dart[3 * v + j]
        v_cut_mask[v] = mk

    cut_space: set[int] = set()
    for amask in range(1 << (n - 1)):
        cm = 0
        for v in range(n - 1):
            if (amask >> v) & 1:
                cm ^= v_cut_mask[v]
        # Verify cubic parity law: |delta(A)| == |A| (mod 2)
        assert (bin(cm).count("1") & 1) == (bin(amask).count("1") & 1)
        cut_space.add(cm)

    # Fixed vertex port matching on 0..6n-1
    v_mate = [0] * (6 * n)
    for v in range(n):
        b = 6 * v
        v_mate[b + 1], v_mate[b + 2] = b + 2, b + 1
        v_mate[b + 3], v_mate[b + 4] = b + 4, b + 3
        v_mate[b + 5], v_mate[b + 0] = b + 0, b + 5

    or_counts: Counter[int] = Counter()
    nonor_counts: Counter[int] = Counter()
    e_mate = [0] * (6 * n)

    for tau in range(1 << m_e):
        for ei, (d1, d2) in enumerate(edges):
            p0, p1 = 2 * d1, 2 * d1 + 1
            q0, q1 = 2 * d2, 2 * d2 + 1
            if (tau >> ei) & 1:
                e_mate[p0], e_mate[q0] = q0, p0
                e_mate[p1], e_mate[q1] = q1, p1
            else:
                e_mate[p0], e_mate[q1] = q1, p0
                e_mate[p1], e_mate[q0] = q0, p1
        vis = [False] * (6 * n)
        loops = 0
        for s in range(6 * n):
            if not vis[s]:
                loops += 1
                cur = s
                while not vis[cur]:
                    vis[cur] = True
                    m1 = v_mate[cur]
                    vis[m1] = True
                    cur = e_mate[m1]
        sgn_hat = -1 if (bin(tau).count("1") & 1) else 1
        if tau in cut_space:
            or_counts[loops] += sgn_hat
        else:
            nonor_counts[loops] += sgn_hat

    max_l = max(list(or_counts.keys()) + list(nonor_counts.keys()) + [0])
    w_hat_or = poly_trim([or_counts.get(i, 0) for i in range(max_l + 1)])
    w_hat_nonor = poly_trim([nonor_counts.get(i, 0) for i in range(max_l + 1)])
    w_hat_tot = poly_add(w_hat_or, w_hat_nonor)
    sgn_E = -1 if (m_e & 1) else 1
    w_tilde_tot = poly_trim([sgn_E * c for c in w_hat_tot])
    return w_tilde_tot, w_hat_or, w_hat_nonor


def _contract_3tensor_network_int(rot: list[list[int]] | list[tuple[int, int, int]],
                                  f_open: np.ndarray, f_raw: np.ndarray) -> int:
    """
    Fast exact int64/object sequential `np.tensordot` contraction of a trivalent Lie-algebra
    tensor network along min-cutwidth vertex order.
    Every undirected edge gets `f_open` at its first-visited endpoint (incorporating the scaled
    inverse metric `D * t^{ab}`) and `f_raw` at its second-visited endpoint.
    """
    n, opp = blind_rot_to_dart_opp(rot)
    dim = f_raw.shape[0]
    if dim == 0:
        return 0
    order, _ = min_cutwidth_vertex_order_from_opp(n, opp)
    eid_of_dart = [0] * (3 * n)
    n_edges = 0
    for d in range(3 * n):
        if d < opp[d]:
            eid_of_dart[d] = n_edges
            eid_of_dart[opp[d]] = n_edges
            n_edges += 1

    active: list[int] = []
    state = np.array(1, dtype=np.int64)

    for v in order:
        ve = [eid_of_dart[3 * v + j] for j in range(3)]
        # Build vertex tensor where newly opened legs already have scaled inverse metric applied
        vtens = f_raw
        for leg in range(3):
            if ve[leg] not in active:
                # Apply f_open matrix along this leg: f_open is (dim_dual, dim_raw)
                vtens = np.moveaxis(np.tensordot(f_open, vtens, axes=([1], [leg])), 0, leg)

        close_axes_state: list[int] = []
        close_axes_v: list[int] = []
        open_eids: list[int] = []
        for leg, eid in enumerate(ve):
            if eid in active:
                close_axes_state.append(active.index(eid))
                close_axes_v.append(leg)
            else:
                open_eids.append(eid)

        state = np.tensordot(state, vtens, axes=(close_axes_state, close_axes_v))
        assert int(np.max(np.abs(state))) < 10 ** 16, "int64 headroom guard triggered"
        active = [eid for eid in active if eid not in set(ve)] + open_eids

    assert active == [] and state.shape == ()
    return int(state.item())


def build_soN_structure_tensor(N: int) -> tuple[np.ndarray, np.ndarray]:
    """
    Construct explicit skew-symmetric basis {L_{ab} = E_{ab} - E_{ba}}_{1 <= a < b <= N} of so(N),
    verify exact orthonormality -(1/2) tr(L_{ab} L_{cd}) = delta_{ac} delta_{bd}, and return
    (identity_propagator, f_{ijk}) where f_{ijk} = -(1/2) tr(L_i [L_j, L_k]) in Z.
    """
    basis = []
    for a in range(N):
        for b in range(a + 1, N):
            M = np.zeros((N, N), dtype=np.int64)
            M[a, b] = 1
            M[b, a] = -1
            basis.append(M)
    dim = len(basis)
    if dim == 0:
        return np.zeros((0, 0), dtype=np.int64), np.zeros((0, 0, 0), dtype=np.int64)

    B = np.stack(basis, axis=0)  # (dim, N, N)
    # Verify exact orthonormality -(1/2) tr(B_i B_j) == I_dim
    gram_neg2 = np.einsum("ipq,jqp->ij", B, B)
    assert np.array_equal(gram_neg2, -2 * np.eye(dim, dtype=np.int64))

    # Commutators C_{jk} = [B_j, B_k] -> shape (dim, dim, N, N)
    comm = np.einsum("jpq,kqr->jkpr", B, B) - np.einsum("kpq,jqr->jkpr", B, B)
    f_neg2 = np.einsum("ipq,jkqp->ijk", B, comm)
    assert np.all(f_neg2 % 2 == 0)
    f_exact = (-f_neg2 // 2).astype(np.int64)
    eye_i64 = np.eye(dim, dtype=np.int64)
    return eye_i64, f_exact


def build_sp2n_trace_structure_tensor(n_half: int) -> tuple[np.ndarray, np.ndarray, int]:
    """
    Construct explicit basis {X = -J S : S = S^T} of sp(2n) (M = 2*n_half), metric t_{ij} = tr(X_i X_j),
    exact scaled integer inverse metric (scale * t^{ij}), and structure constants f_{ijk} = tr(X_i [X_j, X_k]).
    Returns (scaled_Ginv, f_{ijk}, scale_per_edge).
    """
    M = 2 * n_half
    J = np.zeros((M, M), dtype=np.int64)
    for i in range(n_half):
        J[i, n_half + i] = 1
        J[n_half + i, i] = -1

    basis = []
    for a in range(M):
        S = np.zeros((M, M), dtype=np.int64)
        S[a, a] = 1
        basis.append(-J @ S)
        for b in range(a + 1, M):
            S = np.zeros((M, M), dtype=np.int64)
            S[a, b] = 1
            S[b, a] = 1
            basis.append(-J @ S)
    dim = len(basis)
    assert dim == n_half * (2 * n_half + 1)

    B = np.stack(basis, axis=0)
    gram = np.einsum("ipq,jqp->ij", B, B)
    # Notice: for our basis X = -J S, tr(X_i X_j) has entries in {0, +-1, +-2}, diagonal/block-diagonal!
    G_sp = sp.Matrix(dim, dim, lambda r, c: int(gram[r, c]))
    G_inv = G_sp.inv()
    # Scale by 2 so scaled_Ginv is purely integer!
    scale = 2
    G_inv_scaled = np.empty((dim, dim), dtype=np.int64)
    for r in range(dim):
        for c in range(dim):
            val = scale * G_inv[r, c]
            assert val.is_integer
            G_inv_scaled[r, c] = int(val)

    comm = np.einsum("jpq,kqr->jkpr", B, B) - np.einsum("kpq,jqr->jkpr", B, B)
    f_tr = np.einsum("ipq,jkqp->ijk", B, comm).astype(np.int64)
    return G_inv_scaled, f_tr, scale


def build_160_four_connected_duals() -> tuple[list[tuple[str, list[tuple[int, int, int]], list[tuple[int, int, int]]]], list[tuple[int, int, int]]]:
    """
    Deterministically build the 160 diverse 4-connected planar triangulation duals (V_T = 6..13,
    V = 8..22) from `seed_r2`, also returning `J84_Dual` (`T8_1`, V = 12) faces explicitly.
    """
    rng4 = random.Random(777)
    out: list[tuple[str, list[tuple[int, int, int]], list[tuple[int, int, int]]]] = []
    j84_faces: list[tuple[int, int, int]] | None = None
    seen_nm: set[str] = set()

    for vt in range(6, 14):
        fs = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
        for nv in range(4, vt):
            a, b, c = fs.pop(rng4.randrange(len(fs)))
            fs.extend([(nv, a, b), (nv, b, c), (nv, c, a)])
        collected = 0
        for _ in range(800):
            ef: dict[tuple[int, int], list[int]] = {}
            adj_e: set[tuple[int, int]] = set()
            deg = [0] * vt
            for idx, (a, b, c) in enumerate(fs):
                for u, v in ((a, b), (b, c), (c, a)):
                    e = (min(u, v), max(u, v))
                    adj_e.add(e)
                    ef.setdefault(e, []).append(idx)
            for u, v in adj_e:
                deg[u] += 1
                deg[v] += 1
            if min(deg) >= 4:
                adj_s = [set() for _ in range(vt)]
                for u, v in adj_e:
                    adj_s[u].add(v)
                    adj_s[v].add(u)
                f_set = {tuple(sorted(f)) for f in fs}
                sep3 = sum(
                    1 for u in range(vt) for v in adj_s[u] if v > u
                    for w in (adj_s[u] & adj_s[v]) if w > v and (u, v, w) not in f_set
                )
                if sep3 == 0:
                    nm = f"T{vt}_{collected}"
                    if nm not in seen_nm:
                        seen_nm.add(nm)
                        rot = faces_to_dual_rot(fs, vt)
                        out.append((nm, rot, list(fs)))
                        if nm == "T8_1":
                            j84_faces = list(fs)
                        collected += 1
                        if collected >= 20:
                            break
            lows = {v for v in range(vt) if deg[v] < 4}
            cands = []
            for e, (f1, f2) in ef.items():
                u, v = e
                x = next(w for w in fs[f1] if w not in (u, v))
                y = next(w for w in fs[f2] if w not in (u, v))
                if x != y and (min(x, y), max(x, y)) not in adj_e and deg[u] >= 4 and deg[v] >= 4:
                    cands.append(((1 if x in lows else 0) + (1 if y in lows else 0), e))
            if not cands:
                break
            cands.sort(reverse=True)
            e = rng4.choice([ee for sc, ee in cands if (sc == cands[0][0] if lows else True)])
            f1, f2 = ef[e]
            u, v = e
            x = next(w for w in fs[f1] if w not in (u, v))
            y = next(w for w in fs[f2] if w not in (u, v))
            t1 = fs[f1]
            if (u, v) in ((t1[0], t1[1]), (t1[1], t1[2]), (t1[2], t1[0])):
                fs[f1], fs[f2] = (u, y, x), (v, x, y)
            else:
                fs[f1], fs[f2] = (u, x, y), (v, y, x)

    assert j84_faces is not None
    return out, j84_faces


# ==================================================================================================
# GATE 1 — BAR-NATAN REMARK 1.4 TEST: sl(N) vs. so(N) vs. sp(2n) & NON-ORIENTABLE BREAKDOWN
# ==================================================================================================

def run_gate1_barnatan_soN_sp2n(
    gaunt: dict[str, CubicWeb],
    extras: dict[str, CubicWeb],
    rot34: list[list[int]],
    duals_160: list[tuple[str, list[tuple[int, int, int]], list[tuple[int, int, int]]]],
    j84_faces: list[tuple[int, int, int]],
) -> dict:
    print("=" * 104)
    print("[GATE 1] BAR-NATAN REMARK 1.4 TEST — sl(N) vs. so(N) vs. sp(2n), w_1 SPLIT, & CVITANOVIC DUALITY")
    print("=" * 104)
    t0 = time.time()

    N_sym, u_sym, M_sym = sp.symbols("N u M")

    # Prebuild exact structure-constant tensors for so(2..6) and sp(2, 4, 6) once!
    so_tensors = {Nv: build_soN_structure_tensor(Nv) for Nv in range(2, 7)}
    sp_tensors = {nh: build_sp2n_trace_structure_tensor(nh) for nh in (1, 2, 3)}

    j84_rot = faces_to_dual_rot(j84_faces, 8)
    mandatory_10_plus_j84: list[tuple[str, list[list[int]] | list[tuple[int, int, int]], int | None]] = [
        ("K4", gaunt["K4"].rot, 6),
        ("Prism3", gaunt["Prism3"].rot, 6),
        ("Cube", gaunt["Cube"].rot, 24),
        ("Prism5", gaunt["Prism5"].rot, 30),
        ("TruncTet", extras["TruncTet"].rot, 6),
        ("J84_Dual", j84_rot, 18),
        ("RandT9_34", rot34, 18),
        ("Dodecahedron", gaunt["Dodecahedron"].rot, 60),
        ("Bridge10", gaunt["Bridge10"].rot, 0),
        ("K33_T2", gaunt["K33_T2"].rot, 12),
        ("Petersen_T2", gaunt["Petersen_T2"].rot, 0),
    ]

    poly_records = []
    for nm, rot, expected_tait in mandatory_10_plus_j84:
        V = len(rot)
        E = (3 * V) // 2
        sgn_E = -1 if (E & 1) else 1

        w_tilde, cw, max_st = soN_brauer_transfer_dp(rot)
        w_hat = poly_trim([sgn_E * c for c in w_tilde])
        w_tilde_expr = sum((c * (N_sym ** i) for i, c in enumerate(w_tilde)), sp.Integer(0))
        w_hat_expr = sum((c * (N_sym ** i) for i, c in enumerate(w_hat)), sp.Integer(0))

        # (1A-i) Cross-check against direct matrix structure-constant contraction for N = 2..maxN!
        max_so_N = 6 if V <= 12 else (5 if V <= 14 else 4)
        for Nv in range(2, max_so_N + 1):
            eye_p, f_so = so_tensors[Nv]
            val_tensor = _contract_3tensor_network_int(rot, eye_p, f_so)
            val_poly = int(w_tilde_expr.subs(N_sym, Nv))
            assert val_tensor == val_poly, f"so({Nv}) tensor vs Brauer DP mismatch on {nm}: {val_tensor} != {val_poly}"

        # (1A-ii) Cross-check against 2^E edge-twist brute force + exact w_1 orientable/non-orientable split (V <= 12)!
        _, opp = blind_rot_to_dart_opp(rot)
        pen_dict = blind_penrose_frontier_dp_from_opp(V, opp)
        P_slN_expr = sum((c * (N_sym ** f) for f, c in pen_dict.items()), sp.Integer(0))

        if V <= 12:
            bf_tilde, bf_hat_or, bf_hat_nonor = soN_bruteforce_2E_with_w1_split(rot)
            assert bf_tilde == w_tilde, f"2^E brute force mismatch on {nm}"
            # Verify orientable part (tau in C^*(G)) == (1/2) W_{sl(N)}(G)!
            or_expr = sum((c * (N_sym ** i) for i, c in enumerate(bf_hat_or)), sp.Integer(0))
            assert sp.expand(2 * or_expr - P_slN_expr) == 0, f"w_1=0 orientable split failed on {nm}"
            # Verify non-orientable part has degree <= V/2 + 1!
            if bf_hat_nonor != [0]:
                assert len(bf_hat_nonor) - 1 <= (V // 2) + 1

        # (1B) Verify universal specializations on planar bridgeless webs:
        val_N3_hat = int(w_hat_expr.subs(N_sym, 3))
        val_N4_hat = int(w_hat_expr.subs(N_sym, 4))
        val_Nm2_tilde = int(w_tilde_expr.subs(N_sym, -2))
        val_sl2 = int(P_slN_expr.subs(N_sym, 2))
        val_so3_tilde = int(w_tilde_expr.subs(N_sym, 3))

        # Universal identities holding for ALL oriented trivalent graphs (planar or non-planar!):
        assert val_sl2 == ((-2) ** (V // 2)) * val_so3_tilde, f"sl(2) vs so(3) sign law failed on {nm}"
        assert int(w_hat_expr.subs(N_sym, 4)) == (2 ** (1 + V // 2)) * val_N3_hat, f"so(4)=so(3)+so(3) law failed on {nm}"
        assert val_Nm2_tilde == (2 ** (V // 2)) * val_sl2 == ((-4) ** (V // 2)) * val_so3_tilde, f"Cvitanovic N=-2 failed on {nm}"
        if w_hat != [0]:
            for r0 in (0, 1, 2):
                assert int(w_hat_expr.subs(N_sym, r0)) == 0

        if nm not in ("Bridge10", "K33_T2", "Petersen_T2"):
            assert expected_tait is not None
            assert val_N3_hat == expected_tait
            assert val_Nm2_tilde == (4 ** (V // 2)) * expected_tait

        # (1D) Direct sp(2n) matrix-trace contraction cross-check (2n = 2, 4, 6 on V<=6; 2n = 2, 4 on V<=10; 2n = 2 on V<=14)!
        max_sp_nh = 3 if V <= 6 else (2 if V <= 10 else (1 if V <= 14 else 0))
        for nh in range(1, max_sp_nh + 1):
            ginv_sc, f_sp, sc = sp_tensors[nh]
            raw_sp_scaled = _contract_3tensor_network_int(rot, ginv_sc, f_sp)
            # Divided by sc^E, W_{sp(2n), tr} must equal 2^{-V/2} W_tilde_{so(-2n)}!
            # Since sc = 2 and E = 3V/2, sc^E * 2^{-V/2} = 2^{3V/2 - V/2} = 2^V!
            pred_scaled = (2 ** V) * int(w_tilde_expr.subs(N_sym, -2 * nh))
            assert raw_sp_scaled == pred_scaled, (
                f"sp({2*nh}) Cvitanovic duality mismatch on {nm}: {raw_sp_scaled} != {pred_scaled}"
            )

        # Taylor expansions around so(3) (N = 3 + u) and around sp(2) (M = -N = 2 + u)
        if w_hat == [0]:
            taylor_so3 = [0]
            taylor_sp2 = [0]
            sturm_gt3 = 0
        else:
            taylor_so3 = [int(x) for x in sp.Poly(sp.expand(w_hat_expr.subs(N_sym, 3 + u_sym)), u_sym).all_coeffs()[::-1]]
            taylor_sp2 = [int(x) for x in sp.Poly(sp.expand(w_tilde_expr.subs(N_sym, -(2 + u_sym))), u_sym).all_coeffs()[::-1]]
            sturm_gt3 = sturm_count_open_interval(w_hat, Fraction(3), Fraction(10 ** 6))

        factored_str = str(sp.factor(w_hat_expr))
        poly_records.append({
            "name": nm,
            "V": V,
            "cutwidth": cw,
            "max_brauer_states": max_st,
            "W_hat_soN_coeffs": w_hat,
            "W_hat_soN_factored": factored_str,
            "W_hat_at_3": val_N3_hat,
            "W_hat_at_4": val_N4_hat,
            "W_tilde_at_minus2": val_Nm2_tilde,
            "taylor_N_minus_3": taylor_so3,
            "taylor_sp_M_minus_2": taylor_sp2,
            "soN_taylor_all_positive": all(x > 0 for x in taylor_so3),
            "sp2n_taylor_all_positive": all(x > 0 for x in taylor_sp2),
            "soN_real_roots_gt_3": sturm_gt3,
        })
        print(
            f"  [1A/1B PASS] {nm:13s} (V={V:2d}, cw={cw}): W_hat_so(N) = {factored_str}\n"
            f"               so(3)={val_N3_hat}, so(4)={val_N4_hat}, sp(2)->W_tilde(-2)={val_Nm2_tilde} | "
            f"so(3+u)>0: {str(all(x > 0 for x in taylor_so3)):5s} (roots>3: {sturm_gt3}) | "
            f"sp(2+u)>0: {str(all(x > 0 for x in taylor_sp2)):5s}"
        )

    # (1C) Exact zero-float rational refutation of so(N) [3, inf) positivity on J84_Dual (V=12) & RandT9_34 (V=14)!
    j84_rec = next(r for r in poly_records if r["name"] == "J84_Dual")
    r34_rec = next(r for r in poly_records if r["name"] == "RandT9_34")
    dod_rec = next(r for r in poly_records if r["name"] == "Dodecahedron")

    N_rat = Fraction(16, 5)  # 3.2 in (3, 4)
    val_j84_32 = eval_poly_frac(j84_rec["W_hat_soN_coeffs"], N_rat)
    val_r34_32 = eval_poly_frac(r34_rec["W_hat_soN_coeffs"], N_rat)
    assert val_j84_32 == Fraction(-6994944, 390625) < 0
    assert val_r34_32 == Fraction(-41969664, 1953125) < 0
    assert j84_rec["soN_real_roots_gt_3"] == 2 and r34_rec["soN_real_roots_gt_3"] == 2

    # Check orientable vs non-orientable balance on RandT9_34 at N = 16/5:
    _, opp34 = blind_rot_to_dart_opp(rot34)
    pen34 = blind_penrose_frontier_dp_from_opp(14, opp34)
    _, R34_chk, b34_chk = blind_Q_R_bernstein_from_penrose(14, pen34)
    assert R34_chk == [2, 28, -48] and b34_chk == [2, 44, 96]
    or_half_34 = sum(Fraction(c, 2) * (N_rat ** f) for f, c in pen34.items())
    or_half_34_bern = (
        Fraction(1, 2)
        * (N_rat ** 3)
        * (N_rat ** 2 - 1)
        * sum(b34_chk[k] * ((N_rat ** 2 - 4) ** (2 - k)) for k in range(3))
    )
    assert or_half_34 == or_half_34_bern > 0
    nonor_34 = val_r34_32 - or_half_34
    assert nonor_34 < 0 and or_half_34 + nonor_34 == val_r34_32 < 0

    # Also verify triangle inflation law W_hat(J84_Dual #_3 K4) == (N - 2) * W_hat(J84_Dual)
    assert poly_mul([-2, 1], j84_rec["W_hat_soN_coeffs"]) == r34_rec["W_hat_soN_coeffs"]
    # And verify Dodecahedron negative (N - 3)^3 Taylor coefficient -41274 < 0 (and (N^2 - 9) failure on J84_Dual)
    assert dod_rec["taylor_N_minus_3"][3] == -41274 < 0

    print(
        f"\n  [1C PASS — EXACT REFUTATION OF so(N) ON [3, inf)] Non-orientability breaks so(N) positivity!\n"
        f"             Minimal 4-conn witness J84_Dual (V=12): W_hat(3)=+18, W_hat(16/5)={val_j84_32} < 0, W_hat(4)=+2304 (2 roots in (3,4));\n"
        f"             On RandT9_34 (V=14) at N=16/5: orientable (1/2)P_slN = +{float(or_half_34):.2f} > 0, "
        f"non-orientable (w_1!=0) = {float(nonor_34):.2f} < 0 ==> sum = {float(val_r34_32):.4f} < 0!"
    )

    # (1D) Audit all 160 4-connected duals (V = 8..22) + Tube4_2..4 + W_3..4 + non-planar controls Heawood_T2 & Blanusa1
    extended_planar = [(nm, rot) for nm, rot, _ in duals_160] + [
        ("Tube4_2", faces_to_dual_rot(build_tube4_family(2, "apex", "diag")[1], 9)),
        ("Tube4_3", faces_to_dual_rot(build_tube4_family(3, "apex", "diag")[1], 13)),
        ("Tube4_4", faces_to_dual_rot(build_tube4_family(4, "apex", "diag")[1], 17)),
        ("W_3", faces_to_dual_rot(build_watermelon_3hub(3)[1], 12)),
        ("W_4", faces_to_dual_rot(build_watermelon_3hub(4)[1], 15)),
    ]
    n_so_taylor_fail = 0
    n_so_roots_gt3 = 0
    n_sp_taylor_fail = 0
    n_sp_raw_neg = 0

    for nm, rot in extended_planar:
        V = len(rot)
        E = (3 * V) // 2
        sgn_E = -1 if (E & 1) else 1
        wt, _, _ = soN_brauer_transfer_dp(rot)
        wh = poly_trim([sgn_E * c for c in wt])
        wt_expr = sum(c * (N_sym ** i) for i, c in enumerate(wt))
        wh_expr = sum(c * (N_sym ** i) for i, c in enumerate(wh))
        t_so = [int(x) for x in sp.Poly(sp.expand(wh_expr.subs(N_sym, 3 + u_sym)), u_sym).all_coeffs()[::-1]]
        t_sp = [int(x) for x in sp.Poly(sp.expand(wt_expr.subs(N_sym, -(2 + u_sym))), u_sym).all_coeffs()[::-1]]
        raw_sp = [((-1) ** i) * ci for i, ci in enumerate(wt)]
        if any(x <= 0 for x in t_so):
            n_so_taylor_fail += 1
        if sturm_count_open_interval(wh, Fraction(3), Fraction(10 ** 6)) > 0:
            n_so_roots_gt3 += 1
        if any(x <= 0 for x in t_sp):
            n_sp_taylor_fail += 1
        if any(x < 0 for x in raw_sp):
            n_sp_raw_neg += 1

    # Non-planar controls for sp(2 + u): Heawood_T2 (toroidal colorable) & Blanusa1 (snark)
    wt_heawood, _, _ = soN_brauer_transfer_dp(gaunt["Heawood_T2"].rot)
    wt_blanusa, _, _ = soN_brauer_transfer_dp(gaunt["Blanusa1"].rot)
    tsp_heawood = [
        int(x)
        for x in sp.Poly(
            sp.expand(sum(c * (N_sym ** i) for i, c in enumerate(wt_heawood)).subs(N_sym, -(2 + u_sym))),
            u_sym,
        ).all_coeffs()[::-1]
    ]
    tsp_blanusa = [
        int(x)
        for x in sp.Poly(
            sp.expand(sum(c * (N_sym ** i) for i, c in enumerate(wt_blanusa)).subs(N_sym, -(2 + u_sym))),
            u_sym,
        ).all_coeffs()[::-1]
    ]
    assert min(tsp_heawood) == -1225216 < 0
    assert tsp_blanusa[0] == 0  # #Tait(Blanusa1) = 0

    assert n_sp_taylor_fail == 0
    print(
        f"  [1D PASS] Cvitanovic so(-2n) <-> sp(2n) census across {len(extended_planar)} 4-connected planar duals (V = 8..30):\n"
        f"            - so(3 + u) Taylor fails: {n_so_taylor_fail}/{len(extended_planar)}, "
        f"exact Sturm roots > 3: {n_so_roots_gt3}/{len(extended_planar)};\n"
        f"            - sp(2 + u) Taylor fails: {n_sp_taylor_fail}/{len(extended_planar)} "
        f"(100% strictly positive, despite {n_sp_raw_neg}/{len(extended_planar)} having negative raw M^k coeffs!),\n"
        f"              while FAILING on non-planar toroidal Heawood_T2 (min={min(tsp_heawood)}) and snark Blanusa1 (u^0=0)!"
    )
    print(f"  -> Gate 1 completed in {time.time() - t0:.2f}s.\n")

    return {
        "w1_orientable_decomposition_proved": "W_hat_{so(N)}(G) = (1/2)*W_{sl(N)}(G) + sum_{tau notin C*(G)} (-1)^|tau| N^{b(tau)}",
        "barnatan_eq4_sign_correction": "W_{sl(2)}(G) = (-2)^{V/2} * W_tilde_{so(3)}(G)",
        "cvitanovic_sp_so_duality": "W_{sp(2n), tr}(G) = (-1)^{V/2} W_{so(-2n), tr}(G) = 2^{-V/2} W_tilde_{so(-2n)}(G)",
        "soN_positivity_broken_by_nonorientability": True,
        "minimal_4conn_soN_counterexample": {
            "name": "J84_Dual (T8_1, dual of 8-vertex Snub Disphenoid J_84)",
            "V": 12,
            "W_hat_soN_factored": j84_rec["W_hat_soN_factored"],
            "value_at_3": 18,
            "value_at_16_over_5": f"{val_j84_32.numerator}/{val_j84_32.denominator}",
            "value_at_4": 2304,
            "sturm_real_roots_gt_3": 2,
        },
        "randt9_34_w1_balance_at_16_over_5": {
            "orientable_half_slN": f"{or_half_34.numerator}/{or_half_34.denominator}",
            "nonorientable_w1_nonzero": f"{nonor_34.numerator}/{nonor_34.denominator}",
            "total_W_hat_so": f"{val_r34_32.numerator}/{val_r34_32.denominator}",
        },
        "four_connected_census_165": {
            "graphs_tested": len(extended_planar),
            "so3_taylor_failures": n_so_taylor_fail,
            "soN_real_roots_gt_3_count": n_so_roots_gt3,
            "sp2_taylor_failures_planar": n_sp_taylor_fail,
            "spM_raw_negative_coeff_graphs": n_sp_raw_neg,
            "heawood_sp2_min_coeff": min(tsp_heawood),
            "blanusa1_sp2_u0": tsp_blanusa[0],
        },
        "mandatory_polynomials": poly_records,
    }


# ==================================================================================================
# GATE 2 — EXACT INDUCTIVE EXCESS ALGEBRA Delta_G(u) := B_G(u) - b_0(G)(1 + 4u)^d
# ==================================================================================================

def excess_coeffs(R: list[int]) -> list[int]:
    """Compute exact integer excess coefficients delta_k(G) = b_k(G) - b_0(G) * C(d, k) * 4^k."""
    b = bernstein_quarter_bigint(R)
    d = len(b) - 1
    b0 = b[0]
    return [b[k] - b0 * comb(d, k) * (1 << (2 * k)) for k in range(d + 1)]


def run_gate2_inductive_excess_algebra(gaunt: dict[str, CubicWeb], rot34: list[list[int]]) -> dict:
    print("=" * 104)
    print("[GATE 2] EXACT INDUCTIVE EXCESS ALGEBRA Delta_G(u) := B_G(u) - b_0(G)(1 + 4u)^d & #Tait >= 3 b_0(G)")
    print("=" * 104)
    t0 = time.time()

    # (2A) Symbolic proof of 2-edge-cut and 3-edge-cut excess laws in SymPy
    b01, b02, E1, E2, D1, D2 = sp.symbols("b01 b02 E1 E2 D1 D2")
    # E_i represents (1 + 4u)^{d_i}, B_i = b0_i * E_i + D_i, and E_{1+2} = E_1 * E_2 = (1 + 4u)^{d_1 + d_2}
    B1_sym = b01 * E1 + D1
    B2_sym = b02 * E2 + D2

    # 2-edge-cut: B = B1 * B2, b_0 = b01 * b02
    Delta_2cut_lhs = sp.expand(B1_sym * B2_sym - (b01 * b02) * (E1 * E2))
    Delta_2cut_rhs = sp.expand(b01 * E1 * D2 + b02 * E2 * D1 + D1 * D2)
    assert Delta_2cut_lhs == Delta_2cut_rhs

    # 3-edge-cut: B = (1/2) * B1 * B2, b_0 = (1/2) * b01 * b02
    Delta_3cut_lhs = sp.expand(sp.Rational(1, 2) * B1_sym * B2_sym - sp.Rational(1, 2) * b01 * b02 * E1 * E2)
    Delta_3cut_rhs = sp.expand(
        sp.Rational(1, 2) * b01 * E1 * D2 + sp.Rational(1, 2) * b02 * E2 * D1 + sp.Rational(1, 2) * D1 * D2
    )
    assert Delta_3cut_lhs == Delta_3cut_rhs
    print("  [2A PASS] Symbolic 2-edge-cut and 3-edge-cut excess identities algebraically verified!")

    # (2B) Constructive verification on multi-factor 2-cut, 3-cut, and mixed series-parallel / non-trivial composites
    k4 = gaunt["K4"].rot
    cube = gaunt["Cube"].rot
    p5 = gaunt["Prism5"].rot
    dod = gaunt["Dodecahedron"].rot

    # Build multi-factor composites:
    c_2cut_a = splice_2cut_genus_additive(cube, (0, cube[0][0]), p5, (0, p5[0][0]))
    c_2cut_b = splice_2cut_genus_additive(dod, (0, dod[0][0]), rot34, (0, rot34[0][0]))
    c_2cut_3fac = splice_2cut_genus_additive(c_2cut_a, (0, c_2cut_a[0][0]), rot34, (0, rot34[0][0]))
    c_2cut_k4x3 = splice_2cut_genus_additive(
        splice_2cut_genus_additive(k4, (0, k4[0][0]), k4, (0, k4[0][0])),
        (0, 1 if 1 in splice_2cut_genus_additive(k4, (0, k4[0][0]), k4, (0, k4[0][0]))[0] else splice_2cut_genus_additive(k4, (0, k4[0][0]), k4, (0, k4[0][0]))[0][0]),
        k4,
        (0, k4[0][0]),
    )
    c_3cut_a = splice_3cut_oriented(cube, 0, p5, 0, twist=False)
    c_3cut_b = splice_3cut_oriented(dod, 0, rot34, 0, twist=False)
    c_mixed = splice_3cut_oriented(c_2cut_a, 0, rot34, 0, twist=False)

    eval_map = run_probe_7b([
        ("K4", k4),
        ("Cube", cube),
        ("Prism5", p5),
        ("RandT9_34", rot34),
        ("Dodecahedron", dod),
        ("Cube_2cut_Prism5", c_2cut_a),
        ("Dod_2cut_Rand34", c_2cut_b),
        ("Cube_2cut_Prism5_2cut_Rand34", c_2cut_3fac),
        ("K4_2cut_x3", c_2cut_k4x3),
        ("Cube_3cut_Prism5", c_3cut_a),
        ("Dod_3cut_Rand34", c_3cut_b),
        ("Mixed_2cut_then_3cut", c_mixed),
    ])

    def base_pow_1p4u(d: int) -> list[int]:
        return [comb(d, k) * (1 << (2 * k)) for k in range(d + 1)]

    def verify_2cut_pair(nm_comp: str, nm1: str, nm2: str) -> dict:
        R, b = eval_map[nm_comp]
        R1, _ = eval_map[nm1]
        R2, _ = eval_map[nm2]
        d, d1, d2 = len(R) - 1, len(R1) - 1, len(R2) - 1
        assert d == d1 + d2 and R[0] == R1[0] * R2[0]
        del_c = excess_coeffs(R)
        del_1 = excess_coeffs(R1)
        del_2 = excess_coeffs(R2)
        t1 = [R1[0] * c for c in poly_mul(base_pow_1p4u(d1), del_2)]
        t2 = [R2[0] * c for c in poly_mul(base_pow_1p4u(d2), del_1)]
        t3 = poly_mul(del_1, del_2)
        rhs = poly_add(poly_add(t1, t2), t3)
        assert poly_trim(del_c) == poly_trim(rhs)
        tait_c = 3 * int(eval_poly_frac(R, Fraction(1, 4)))
        tait_1 = 3 * int(eval_poly_frac(R1, Fraction(1, 4)))
        tait_2 = 3 * int(eval_poly_frac(R2, Fraction(1, 4)))
        assert tait_c == (tait_1 * tait_2) // 3
        assert tait_c >= 3 * R[0]
        assert del_c[0] == 0 and del_c[-1] == (1 << (2 * d)) * (tait_c // 3 - R[0]) >= 0
        if d >= 1:
            assert del_c[1] == R[1] >= 5 * R[0]
        return {"name": nm_comp, "b0": R[0], "d": d, "tait": tait_c, "three_b0": 3 * R[0], "delta": del_c}

    def verify_3cut_pair(nm_comp: str, nm1: str, nm2: str) -> dict:
        R, b = eval_map[nm_comp]
        R1, _ = eval_map[nm1]
        R2, _ = eval_map[nm2]
        d, d1, d2 = len(R) - 1, len(R1) - 1, len(R2) - 1
        assert d == d1 + d2 and R[0] == (R1[0] * R2[0]) // 2
        del_c = excess_coeffs(R)
        del_1 = excess_coeffs(R1)
        del_2 = excess_coeffs(R2)
        t1 = [(R1[0] // 2) * c for c in poly_mul(base_pow_1p4u(d1), del_2)]
        t2 = [(R2[0] // 2) * c for c in poly_mul(base_pow_1p4u(d2), del_1)]
        t3_twice = poly_mul(del_1, del_2)
        assert all(c % 2 == 0 for c in t3_twice)
        t3 = [c // 2 for c in t3_twice]
        rhs = poly_add(poly_add(t1, t2), t3)
        assert poly_trim(del_c) == poly_trim(rhs)
        tait_c = 3 * int(eval_poly_frac(R, Fraction(1, 4)))
        tait_1 = 3 * int(eval_poly_frac(R1, Fraction(1, 4)))
        tait_2 = 3 * int(eval_poly_frac(R2, Fraction(1, 4)))
        assert tait_c == (tait_1 * tait_2) // 6
        assert tait_c >= 3 * R[0]
        assert del_c[0] == 0 and del_c[-1] == (1 << (2 * d)) * (tait_c // 3 - R[0]) >= 0
        if d >= 1:
            assert del_c[1] == R[1] >= 5 * R[0]
        return {"name": nm_comp, "b0": R[0], "d": d, "tait": tait_c, "three_b0": 3 * R[0], "delta": del_c}

    comp_rows = [
        verify_2cut_pair("Cube_2cut_Prism5", "Cube", "Prism5"),
        verify_2cut_pair("Dod_2cut_Rand34", "Dodecahedron", "RandT9_34"),
        verify_2cut_pair("Cube_2cut_Prism5_2cut_Rand34", "Cube_2cut_Prism5", "RandT9_34"),
        verify_3cut_pair("Cube_3cut_Prism5", "Cube", "Prism5"),
        verify_3cut_pair("Dod_3cut_Rand34", "Dodecahedron", "RandT9_34"),
        verify_3cut_pair("Mixed_2cut_then_3cut", "Cube_2cut_Prism5", "RandT9_34"),
    ]

    # Verify the tight double-endpoint gem on K4_2cut_x3 (m = 3 prime K4 factors, V = 12, b_0 = 2^3 = 8):
    R_k4x3, b_k4x3 = eval_map["K4_2cut_x3"]
    tait_k4x3 = build_web("K4_2cut_x3", "planar_bridgeless", c_2cut_k4x3, compute_tait=True).tait_count
    assert R_k4x3 == [8] and b_k4x3 == [8] and excess_coeffs(R_k4x3) == [0]
    assert tait_k4x3 == 24 == 3 * 8 == 3 * R_k4x3[0]

    for row in comp_rows:
        print(
            f"  [2B PASS] {row['name']:30s}: b_0={row['b0']}, d={row['d']}, "
            f"#Tait={row['tait']} >= 3*b_0={row['three_b0']}, delta={row['delta']}"
        )
    print(
        f"  [2C PASS — TIGHT ENVELOPE GEM] On K4 #_2 K4 #_2 K4 (m=3): b_0 = 2^3 = 8, #Tait = 6^3/3^2 = 24 = 3*b_0,\n"
        f"            d = 0, B_G(u) = 8 = b_0(1+4u)^0 ==> Delta_G(u) == 0 identically (matches BOTH k=0 and k=d)!"
    )
    print(f"  -> Gate 2 completed in {time.time() - t0:.2f}s.\n")

    return {
        "law_2cut_symbolic_verified": "Delta_{G1 #_2 G2}(u) = b_0(G1)(1+4u)^{d1} Delta_{G2}(u) + b_0(G2)(1+4u)^{d2} Delta_{G1}(u) + Delta_{G1}(u) Delta_{G2}(u)",
        "law_3cut_symbolic_verified": "Delta_{G1 #_3 G2}(u) = (b_0(G1)/2)(1+4u)^{d1} Delta_{G2}(u) + (b_0(G2)/2)(1+4u)^{d2} Delta_{G1}(u) + (1/2) Delta_{G1}(u) Delta_{G2}(u)",
        "reduction_to_cyclically_4_edge_connected": True,
        "unconditional_bounds": {
            "delta_0": "0",
            "delta_1": "R_1(G) >= 5 * b_0(G) = 5 * 2^m >= 10 > 0 (for d >= 1)",
            "c_1": "b_0(G) + R_1(G)/(4*d) >= b_0(G)*(1 + 5/(4*d))  [for b_0=2: 2 + R_1(G)/(4*d) >= 2 + 5/(2*d) > 2]",
            "delta_d": "4^d * (#Tait(G)/3 - b_0(G)) >= 0  <=>  #Tait(G) >= 3 * b_0(G) = 3 * 2^m (tight on all 2-cut/3-cut trees of K_4 and Theta)",
        },
        "composite_checks": comp_rows,
        "tight_series_parallel_witness": {
            "name": "K4_2cut_x3",
            "m_factors": 3,
            "b0": 8,
            "tait": tait_k4x3,
            "delta": [0],
        },
    }


# ==================================================================================================
# GATE 3 — EXACT ANALYSIS OF delta_2(G) = 4(d-1)R_1(G) + R_2(G) AND delta_{d-1}(G)
# ==================================================================================================

def pred_tube4_metrics(m: int) -> dict:
    """Exact closed-form expressions for Tube4_m (apex-diag, m >= 2, V = 8m - 2, d = 2m - 2)."""
    assert m >= 2
    d = 2 * m - 2
    R1 = 10 * m + 2
    R2 = -56 if m == 2 else (25 * m * m + 9 * m - 78)
    delta2 = 32 if m == 2 else (105 * m * m - 95 * m - 102)
    rp_quarter = Fraction(24, 343) * (
        (20 - 21 * m) * (1 << m) + Fraction(7 * m - 5, 1 << (2 * (m - 1)))
    )
    # delta_{d-1} / 4^{d-1} = d * (2^m - 2) - (1/4) * R'(1/4)
    dd1_scaled = Fraction(d * ((1 << m) - 2)) - rp_quarter / 4
    return {
        "m": m,
        "V": 8 * m - 2,
        "d": d,
        "R1": R1,
        "R2": R2,
        "delta_2": delta2,
        "c_2": Fraction(2) + Fraction(delta2, 8 * d * (d - 1)),
        "R_prime_quarter": rp_quarter,
        "delta_d_minus_1_over_4pow": dd1_scaled,
        "tait": 3 * (1 << m),
    }


def pred_watermelon_metrics(m: int) -> dict:
    """Exact closed-form expressions for 3-Hub Watermelon W_m* (m >= 2, V = 6m + 2, d = floor((3m-1)/2))."""
    assert m >= 2
    d = (3 * m - 1) // 2
    R1 = 22 if m == 2 else (3 * (1 << m) + 4)
    if m == 2:
        R2 = -56
    elif m == 3:
        R2 = 396
    else:
        R2 = (1 << (3 * m - 1)) + 3 * (1 << m) + 32
    delta2 = 4 * (d - 1) * R1 + R2
    sgn_m = 1 if (m % 2 == 0) else -1
    tait_num = (1 << (3 * m - 1)) + 12 * (1 << m) + 36 - 80 * sgn_m
    assert tait_num % 3 == 0
    tait = tait_num // 3
    return {
        "m": m,
        "V": 6 * m + 2,
        "d": d,
        "R1": R1,
        "R2": R2,
        "delta_2": delta2,
        "c_2": Fraction(2) + Fraction(delta2, 8 * d * (d - 1)),
        "tait": tait,
        "delta_d_over_4pow": Fraction(tait, 3) - 2,
    }


def run_gate3_delta2_and_deltad1_analysis(
    gaunt: dict[str, CubicWeb],
    duals_160: list[tuple[str, list[tuple[int, int, int]], list[tuple[int, int, int]]]],
    c60_future: Future[dict[str, tuple[list[int], list[int]]]],
) -> dict:
    print("=" * 104)
    print("[GATE 3] EXACT CLOSED FORMS & CENSUS OF delta_2(G) = 4(d-1)R_1 + R_2 AND delta_{d-1}(G)")
    print("=" * 104)
    t0 = time.time()

    # (3A-i) Symbolic derivation & recurrence verification of Tube4_m closed forms up to m = 30
    t_sym, z_sym = sp.symbols("t z")
    d3_p = [1, 15, -4]
    d2_p = [0, -10, -50, -36, 32]
    d1_p = [0, 0, 16, -48, 512]
    d0_p = [0, 0, 0, 48, -256]

    d3_t = 1 + 15 * t_sym - 4 * t_sym ** 2
    d2_t = -(10 * t_sym + 50 * t_sym ** 2 + 36 * t_sym ** 3 - 32 * t_sym ** 4)
    d1_t = 16 * t_sym ** 2 - 48 * t_sym ** 3 + 512 * t_sym ** 4
    d0_t = 48 * t_sym ** 3 - 256 * t_sym ** 4
    N_R = (
        2
        + (-8 * t_sym - 48 * t_sym ** 2) * z_sym
        + (8 * t_sym ** 2 - 8 * t_sym ** 3 + 448 * t_sym ** 4) * z_sym ** 2
        + (48 * t_sym ** 3 - 256 * t_sym ** 4) * z_sym ** 3
    )
    D_R = 1 - d3_t * z_sym - d2_t * z_sym ** 2 - d1_t * z_sym ** 3 - d0_t * z_sym ** 4

    # Verify exact generating functions for [t^1], [t^2], and d/dt|_{t=1/4}!
    gf_expr = N_R / D_R
    gf_t1 = sp.simplify(sp.diff(gf_expr, t_sym).subs(t_sym, 0))
    gf_t2 = sp.simplify(sp.diff(gf_expr, t_sym, 2).subs(t_sym, 0) / 2)
    gf_dt_quarter = sp.simplify(sp.diff(gf_expr, t_sym).subs(t_sym, sp.Rational(1, 4)))
    assert sp.simplify(gf_t1 - (22 * z_sym - 12 * z_sym ** 2) / (1 - z_sym) ** 2) == 0
    assert sp.simplify(gf_t2 - (-56 * z_sym + 342 * z_sym ** 2 - 332 * z_sym ** 3 + 96 * z_sym ** 4) / (1 - z_sym) ** 3) == 0
    assert sp.simplify(gf_dt_quarter - 48 * z_sym * (z_sym - 2) / ((z_sym - 4) ** 2 * (2 * z_sym - 1) ** 2)) == 0

    # Batch-evaluate Tube4_2..12, W_2..12, Dodecahedron, V19_Dual, G28_Dual, T30_Dual, and 169 4-connected duals via C++ DP
    # while Buckyball_C60 finishes concurrently on its dedicated worker core!
    vt_g28, fs_g28 = build_g28_faces()
    w_g28 = dual_cubic_from_oriented_triangulation("G28_Dual", "planar_bridgeless", vt_g28, fs_g28, compute_tait=False)

    batch_eval: list[tuple[str, list[list[int]] | list[tuple[int, int, int]]]] = []
    for m in range(2, 13):
        vt_t, fs_t = build_tube4_family(m, "apex", "diag")
        batch_eval.append((f"Tube4_{m}", faces_to_dual_rot(fs_t, vt_t)))
    for m in range(2, 13):
        vt_w, fs_w = build_watermelon_3hub(m)
        batch_eval.append((f"W_{m}", faces_to_dual_rot(fs_w, vt_w)))

    for nm, rot, _ in duals_160:
        batch_eval.append((nm, rot))

    batch_eval.extend([
        ("Dodecahedron", gaunt["Dodecahedron"].rot),
        ("V19_Dual", gaunt["V19_Dual"].rot),
        ("RootWitness_VT19", faces_to_dual_rot(ROOT_VT19_FACES, 19)),
        ("G28_Dual", w_g28.rot),
        ("T30_Dual", gaunt["T30_Dual"].rot),
    ])

    dp_res = run_probe_7b(batch_eval)
    c60_res = c60_future.result()
    dp_res.update(c60_res)
    batch_eval.append(("Buckyball_C60", []))

    # Extend Tube4_m via exact recurrence from m = 2..30 and check closed forms on every m = 2..30!
    R_tube_seq = [[2], dp_res["Tube4_2"][0], dp_res["Tube4_3"][0], dp_res["Tube4_4"][0]]
    for m in range(5, 31):
        R_next = poly_add(
            poly_add(poly_mul(d3_p, R_tube_seq[-1]), poly_mul(d2_p, R_tube_seq[-2])),
            poly_add(poly_mul(d1_p, R_tube_seq[-3]), poly_mul(d0_p, R_tube_seq[-4])),
        )
        if m <= 12:
            assert R_next == dp_res[f"Tube4_{m}"][0]
        R_tube_seq.append(R_next)

    tube4_table = []
    for m in range(2, 31):
        Rm = R_tube_seq[m - 1]
        del_m = excess_coeffs(Rm)
        pred = pred_tube4_metrics(m)
        d = len(Rm) - 1
        assert d == pred["d"]
        assert Rm[1] == pred["R1"] and Rm[2] == pred["R2"]
        assert del_m[2] == pred["delta_2"] > 0
        rp_act = sum(Fraction(g * rg, 1 << (2 * (g - 1))) for g, rg in enumerate(Rm) if g >= 1)
        assert rp_act == pred["R_prime_quarter"]
        assert Fraction(del_m[d - 1], 1 << (2 * (d - 1))) == pred["delta_d_minus_1_over_4pow"] > 0
        assert 3 * int(eval_poly_frac(Rm, Fraction(1, 4))) == pred["tait"]
        if m <= 10:
            tube4_table.append({
                "m": m,
                "V": pred["V"],
                "d": d,
                "R1": pred["R1"],
                "R2": pred["R2"],
                "delta_2": pred["delta_2"],
                "c_2_float": round(float(pred["c_2"]), 6),
                "R_prime_quarter": f"{rp_act.numerator}/{rp_act.denominator}",
                "delta_d_minus_1_over_4pow": f"{pred['delta_d_minus_1_over_4pow'].numerator}/{pred['delta_d_minus_1_over_4pow'].denominator}",
            })
    print("  [3A PASS] Tube4_m closed forms for R_1, R_2, delta_2 = 105 m^2 - 95 m - 102 (m>=3; 32 at m=2),")
    print("            R'(1/4), and delta_{d-1} verified bit-for-bit across ALL m = 2..30!")

    # (3A-ii) Verify Watermelon W_m* closed forms for m = 2..12!
    wm_table = []
    for m in range(2, 13):
        Rm, bm = dp_res[f"W_{m}"]
        del_m = excess_coeffs(Rm)
        pred = pred_watermelon_metrics(m)
        d = len(Rm) - 1
        assert d == pred["d"]
        assert Rm[1] == pred["R1"] and Rm[2] == pred["R2"]
        assert del_m[2] == pred["delta_2"] > 0
        tait_act = 3 * int(eval_poly_frac(Rm, Fraction(1, 4)))
        assert tait_act == pred["tait"]
        assert Fraction(del_m[d], 1 << (2 * d)) == pred["delta_d_over_4pow"]
        rp_act = sum(Fraction(g * rg, 1 << (2 * (g - 1))) for g, rg in enumerate(Rm) if g >= 1)
        dd1_sc = Fraction(del_m[d - 1], 1 << (2 * (d - 1)))
        assert dd1_sc == d * (Fraction(tait_act, 3) - 2) - rp_act / 4 > 0
        wm_table.append({
            "m": m,
            "V": pred["V"],
            "d": d,
            "R1": pred["R1"],
            "R2": pred["R2"],
            "tait": tait_act,
            "delta_2": pred["delta_2"],
            "R_prime_quarter": f"{rp_act.numerator}/{rp_act.denominator}",
            "delta_d_minus_1_over_4pow": f"{dd1_sc.numerator}/{dd1_sc.denominator}",
            "c_d_minus_1_float": round(float(Fraction(bm[d - 1], d * (1 << (2 * (d - 1))))), 6),
        })
    print("  [3B PASS] Watermelon W_m* closed forms for d = floor((3m-1)/2), #Tait(W_m*), R_1, R_2, and delta_2")
    print("            verified bit-for-bit across ALL m = 2..12 (with delta_{d-1} > 0 on every m)!")

    # (3B) Verify Universal Taylor-at-1/4 Identity & IHX delta_2 Jump Law on Dodecahedron (via C++ DP) and T8_1 (via Python DP)!
    _, opp_dod = blind_rot_to_dart_opp(gaunt["Dodecahedron"].rot)
    opp_dod_H, opp_dod_X = blind_ihx_rewire_opp(opp_dod, 0)
    rot_dod_H = [[opp_dod_H[3 * v + j] // 3 for j in range(3)] for v in range(20)]
    rot_dod_X = [[opp_dod_X[3 * v + j] // 3 for j in range(3)] for v in range(20)]
    ihx_dod_res = run_probe_7b([("Dod_H", rot_dod_H), ("Dod_X", rot_dod_X)])
    R_dod_I = dp_res["Dodecahedron"][0]
    R_dod_H = ihx_dod_res["Dod_H"][0]
    R_dod_X = ihx_dod_res["Dod_X"][0]
    assert poly_add(R_dod_H, R_dod_X, sgn=-1) == R_dod_I
    assert len(R_dod_I) - 1 == len(R_dod_H) - 1 == 4 and R_dod_X[0] == 0
    d_dod = 4
    assert excess_coeffs(R_dod_H)[2] - excess_coeffs(R_dod_I)[2] == 4 * (d_dod - 1) * R_dod_X[1] + R_dod_X[2]

    # Also cross-check pure-Python IHX delta_2 jump on T8_1 (J84_Dual, V = 12, d = 2)
    t8_1_rot = next(rot for nm, rot, _ in duals_160 if nm == "T8_1")
    _, opp_t8 = blind_rot_to_dart_opp(t8_1_rot)
    opp_t8_H, opp_t8_X = blind_ihx_rewire_opp(opp_t8, 0)
    _, R_t8_I, _ = blind_Q_R_bernstein_from_penrose(12, blind_penrose_frontier_dp_from_opp(12, opp_t8))
    _, R_t8_H, _ = blind_Q_R_bernstein_from_penrose(12, blind_penrose_frontier_dp_from_opp(12, opp_t8_H))
    _, R_t8_X, _ = blind_Q_R_bernstein_from_penrose(12, blind_penrose_frontier_dp_from_opp(12, opp_t8_X))
    assert poly_add(R_t8_H, R_t8_X, sgn=-1) == R_t8_I and R_t8_X[0] == 0
    if len(R_t8_I) == len(R_t8_H) == 3:
        r_x1 = R_t8_X[1] if len(R_t8_X) > 1 else 0
        r_x2 = R_t8_X[2] if len(R_t8_X) > 2 else 0
        assert excess_coeffs(R_t8_H)[2] - excess_coeffs(R_t8_I)[2] == 4 * r_x1 + r_x2

    # (3C) Full Census across 169 4-connected duals + Tube4_2..12 + W_2..12 + C60 + breaker_r2_records.json champions!
    census_items: list[tuple[str, list[int]]] = [(nm, dp_res[nm][0]) for nm, _ in batch_eval]
    rec_path = HERE / "breaker_r2_records.json"
    if rec_path.exists():
        rec_json = json.loads(rec_path.read_text(encoding="utf-8"))
        for ch in rec_json.get("verified_champions", []):
            census_items.append((f"breaker_{ch['label']}", ch["R"]))

    seen_names: set[str] = set()
    unique_census: list[tuple[str, list[int]]] = []
    for nm, R in census_items:
        if nm not in seen_names:
            seen_names.add(nm)
            unique_census.append((nm, R))

    max_rho2 = (Fraction(-10 ** 9), "")
    min_delta2 = (10 ** 30, "")
    min_c2 = (Fraction(10 ** 9), "")
    min_dd1_scaled = (Fraction(10 ** 9), "")
    min_cd1 = (Fraction(10 ** 9), "")
    headline_rows = {}

    for nm, R in unique_census:
        d = len(R) - 1
        b = bernstein_quarter_bigint(R)
        del_v = excess_coeffs(R)
        assert del_v[0] == 0 and all(x > 0 for x in del_v[1:]), f"Non-positive excess delta_k on {nm}: {del_v}"

        # Verify universal Taylor-at-1/4 formula for delta_{d-1} on every d >= 1 graph!
        if d >= 1:
            rp = sum(Fraction(g * rg, 1 << (2 * (g - 1))) for g, rg in enumerate(R) if g >= 1)
            tait = 3 * int(eval_poly_frac(R, Fraction(1, 4)))
            dd1_sc = Fraction(del_v[d - 1], 1 << (2 * (d - 1)))
            assert dd1_sc == d * (Fraction(tait, 3) - R[0]) - rp / 4

        if d >= 2:
            d2 = 4 * (d - 1) * R[1] + R[2]
            Q2 = R[2] - R[1]
            assert d2 == del_v[2] == (4 * d - 3) * R[1] + Q2 > 0
            rho2 = Fraction(-R[2], 4 * (d - 1) * R[1])
            c2 = Fraction(b[2], comb(d, 2) * 16)
            dd1_sc = Fraction(del_v[d - 1], 1 << (2 * (d - 1)))
            cd1 = Fraction(b[d - 1], d * (1 << (2 * (d - 1))))

            if rho2 > max_rho2[0]:
                max_rho2 = (rho2, nm)
            if d2 < min_delta2[0]:
                min_delta2 = (d2, nm)
            if c2 < min_c2[0]:
                min_c2 = (c2, nm)
            if dd1_sc < min_dd1_scaled[0]:
                min_dd1_scaled = (dd1_sc, nm)
            if cd1 < min_cd1[0]:
                min_cd1 = (cd1, nm)

            if nm in ("Tube4_2", "Dodecahedron", "V19_Dual", "G28_Dual", "T30_Dual", "Buckyball_C60"):
                headline_rows[nm] = {
                    "d": d,
                    "R0_R1_R2": R[:3],
                    "tait": 3 * int(eval_poly_frac(R, Fraction(1, 4))),
                    "delta_2": d2,
                    "rho_2_frac": f"{rho2.numerator}/{rho2.denominator}",
                    "rho_2_float": round(float(rho2), 6),
                    "c_2_float": round(float(c2), 6),
                    "delta_d_minus_1_over_4pow": f"{dd1_sc.numerator}/{dd1_sc.denominator}",
                    "c_d_minus_1_float": round(float(cd1), 6),
                }

    assert max_rho2[0] == Fraction(7, 11)
    assert min_delta2[0] == 32
    assert min_c2[0] == Fraction(4, 1)
    assert min_dd1_scaled[0] == Fraction(11, 2)
    assert min_cd1[0] == Fraction(19, 4)

    print(
        f"  [3C PASS] Audited {len(unique_census)} planar 4-connected webs & extreme champions (incl. Dodecahedron, T30_Dual, C60):\n"
        f"            - ALL {len(unique_census)} satisfy delta_k(G) > 0 for ALL 1 <= k <= d!\n"
        f"            - Global sharpest ratio max -R_2/(4(d-1)R_1) = {max_rho2[0]} ({float(max_rho2[0]):.6f} < 1) on {max_rho2[1]};\n"
        f"            - min_{{d>=2}} delta_2 = {min_delta2[0]} (c_2 = {min_c2[0]}), "
        f"min_{{d>=2}} delta_{{d-1}}/4^(d-1) = {min_dd1_scaled[0]} (c_{{d-1}} = {min_cd1[0]} = {float(min_cd1[0]):.2f})!"
    )
    for hnm in ("Tube4_2", "Dodecahedron", "V19_Dual", "G28_Dual", "T30_Dual", "Buckyball_C60"):
        hr = headline_rows[hnm]
        print(
            f"              * {hnm:13s} (d={hr['d']:2d}, #Tait={hr['tait']:6d}): "
            f"delta_2={hr['delta_2']:5d}, rho_2={hr['rho_2_frac']:>9s} ({hr['rho_2_float']:+.4f}), "
            f"c_2={hr['c_2_float']:.4f}, c_{{d-1}}={hr['c_d_minus_1_float']:.2f}"
        )
    print(f"  -> Gate 3 completed in {time.time() - t0:.2f}s.\n")

    return {
        "universal_identities": {
            "delta_2_dual_petrie": "delta_2(G) = 4*(d - 1)*R_1(G) + R_2(G) = (4*d - 3)*R_1(G) + Q_2(G)",
            "delta_2_ihx_jump": "delta_2(G_H) - delta_2(G_I) = 4*(d - 1)*R_1(G_X) + R_2(G_X) (when d(G_I)=d(G_H)=d)",
            "B_G_taylor_at_quarter": "B_G(u) = sum_{j=0}^d ((-1)^j R_G^{(j)}(1/4) / (4^j j!)) * (1 + 4u)^{d - j}",
            "delta_d_minus_1": "delta_{d-1}(G) = 4^{d-1} * [ d * (#Tait(G)/3 - b_0(G)) - (1/4) * R'_G(1/4) ]",
        },
        "tube4_closed_forms": {
            "d": "2*m - 2",
            "R_1": "10*m + 2  (m >= 2)",
            "R_2": "-56 (m = 2);  25*m^2 + 9*m - 78  (m >= 3)",
            "delta_2": "32 (m = 2);  105*m^2 - 95*m - 102  (m >= 3)",
            "c_2_limit": "169/32 = 5.28125",
            "R_prime_quarter": "(24/343) * ((20 - 21*m)*2^m + (7*m - 5)*4^{-(m-1)})  (m >= 1)",
            "delta_d_minus_1_over_4pow": "(2*m - 2)*(2^m - 2) + (6/343)*((21*m - 20)*2^m - (7*m - 5)*4^{-(m-1)})",
            "verified_range": "m = 2..30",
            "sample_m2_to_10": tube4_table,
        },
        "watermelon_closed_forms": {
            "d": "floor((3*m - 1)/2)  (m >= 2)",
            "tait": "(2^{3*m - 1} + 12*2^m + 36 - 80*(-1)^m) / 3  (m >= 2)",
            "R_1": "22 (m = 2);  3*2^m + 4  (m >= 3)",
            "R_2": "-56 (m = 2);  396 (m = 3);  2^{3*m - 1} + 3*2^m + 32  (m >= 4)",
            "delta_2": "32 (m = 2);  732 (m = 3);  4*(floor((3*m - 1)/2) - 1)*(3*2^m + 4) + 2^{3*m - 1} + 3*2^m + 32  (m >= 4)",
            "verified_range": "m = 2..12",
            "table_m2_to_12": wm_table,
        },
        "census_extremes": {
            "graphs_audited": len(unique_census),
            "all_delta_k_strictly_positive_for_k_ge_1": True,
            "sharpest_rho_2_frac": f"{max_rho2[0].numerator}/{max_rho2[0].denominator}",
            "sharpest_rho_2_float": float(max_rho2[0]),
            "sharpest_rho_2_witness": max_rho2[1],
            "min_delta_2_d_ge_2": min_delta2[0],
            "min_delta_2_witness": min_delta2[1],
            "min_c_2_d_ge_2": float(min_c2[0]),
            "min_delta_d_minus_1_over_4pow_d_ge_2": f"{min_dd1_scaled[0].numerator}/{min_dd1_scaled[0].denominator}",
            "min_c_d_minus_1_d_ge_2": float(min_cd1[0]),
            "min_d_minus_1_witness": min_dd1_scaled[1],
        },
        "headline_webs": headline_rows,
    }


def main() -> None:
    t_start = time.time()
    w_c60 = build_buckyball_C60()
    with ThreadPoolExecutor(max_workers=1) as pool:
        c60_future = pool.submit(run_probe_7b, [("Buckyball_C60", w_c60.rot)])
        gaunt = {w.name: w for w in build_gauntlet()}
        extras = {w.name: w for w in make_extra_planar_cubics()}
        rot34 = build_rand_t9_34()
        duals_160, j84_faces = build_160_four_connected_duals()

        res1 = run_gate1_barnatan_soN_sp2n(gaunt, extras, rot34, duals_160, j84_faces)
        res2 = run_gate2_inductive_excess_algebra(gaunt, rot34)
        res3 = run_gate3_delta2_and_deltad1_analysis(gaunt, duals_160, c60_future)

    elapsed = time.time() - t_start
    assert elapsed < 60.0, f"Runtime {elapsed:.2f}s exceeded 60s budget!"

    summary = {
        "status": "PASS",
        "elapsed_seconds": round(elapsed, 3),
        "gate1_barnatan_soN_sp2n": res1,
        "gate2_inductive_excess_algebra": res2,
        "gate3_delta2_and_deltad1_bounds": res3,
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("=" * 104)
    print(f"[ALL 3 GATES PASSED — {OUT_JSON.name} WRITTEN IN {elapsed:.2f}s (< 60s) — EXIT 0]")
    print("=" * 104)


if __name__ == "__main__":
    main()
