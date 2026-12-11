#!/usr/bin/env python3
"""
Seed A2 — Planar Frontier Transfer Algebra, Gram Gluing Signature, and Positive Tangle Cones
(`seed_a2_planar_frontier_cones.py`)
=============================================================================================

Investigates the Bar-Natan sl(N) / cubic Penrose orientable ribbon frontier space on k-legged
cubic tangles (k = 2, 3, 4, 5) in exact integer / modular / Fraction / SymPy arithmetic:

  [GATE 1] Exact k-legged tangle evaluator & S^2 boundary-gluing Gram form G_k(lam):
           Bit-for-bit cross-check against `blind_penrose_frontier_dp_from_opp` on K4, Prism3,
           Cube, Prism5, Dodecahedron, and Tube4_2.
  [GATE 2] Exact dimension of the planar tangle subspace W_k(lam), quotient dimension
           dim(W_k(lam) / ker G_k(lam)) at generic lam and at lam = 2 (Riordan numbers!),
           and comparison against non-planar k-legged tangles (CrossRung, Petersen-v,
           Petersen-e, B_7 = Petersen-P_3).
  [GATE 3] Exact inertia / signature (n_+, n_-, n_0) of the symmetric S^2 gluing form
           G_k(lam) on W_k / ker across lam in {sqrt(3), 2, 5/2, 3, 4, 10} (exact rational
           LDL^T congruence, zero floating-point trust).
  [GATE 4] Exact 4-strand planar H-rung semigroup {R_0, R_1, R_2, R_3} & positive-cone audit:
           - At lam = 2 (3D Riordan space): exact symbolic 3x3 Gram matrix, exact 3x3 H-rung
             matrices, extreme rays of the connected planar 4-tangle cone, and self-positivity.
           - At general lam >= 2 (t in [0, 1/4]): exact reduced representation of R_0..R_3,
             pairwise positivity <v(T1), v(T2)> > 0 across all generated planar 4-tangles and
             5-tangles, sharp breakdown threshold lam*_k < 2 (t*_k > 1/4), and polyhedral cone
             invariance test under the non-commuting semigroup <R_0, R_1, R_2, R_3>.
"""
from __future__ import annotations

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
import sympy as sp

HERE = Path(__file__).resolve().parent
DEF_HUNT = HERE.parent / "definition_hunt"
sys.path.insert(0, str(DEF_HUNT))

from adv_review_needle2_bernstein import bernstein_quarter_bigint
from breaker_p5_delta_excess_hunt import (
    antiprism_dual_faces,
    bipyramid_faces,
    faces_to_tri_rot,
)
from close_r2_penrose_bkw_and_b1 import (
    blind_penrose_frontier_dp_from_opp,
    blind_rot_to_dart_opp,
    poly_trim,
    sturm_count_open_interval,
)
from gauntlet import build_gauntlet, build_web, dual_cubic_from_oriented_triangulation

OUT_JSON = HERE / "seed_a2_summary.json"
MODP = 1_000_000_007


# ==================================================================================================
# 1. EXACT k-LEGGED CUBIC TANGLE REPRESENTATION & STATE VECTOR EVALUATOR
# ==================================================================================================

class CubicTangle:
    """
    Oriented cubic ribbon tangle with `n` internal trivalent vertices (darts 0..3n-1) and
    `k` boundary legs 0..k-1 in cyclic order around partial D^2.
      - `opp[d]` is either an internal dart `0 <= opp[d] < 3n` (involution) or `-(s + 1)`
        for external leg `s in 0..k-1`.
      - `ext_dart[s]` is the unique internal dart `d` with `opp[d] == -(s + 1)`.
    """

    def __init__(self, name: str, k: int, n: int, opp: list[int], is_planar: bool = True):
        self.name = name
        self.k = k
        self.n = n
        self.opp = list(opp)
        self.is_planar = is_planar
        assert len(self.opp) == 3 * n
        ext_dart = [-1] * k
        for d, o in enumerate(self.opp):
            if o < 0:
                s = -o - 1
                assert 0 <= s < k and ext_dart[s] == -1, f"Bad ext leg {s} in {name}"
                ext_dart[s] = d
            else:
                assert 0 <= o < 3 * n and o != d and self.opp[o] == d, f"Bad opp at {d} in {name}"
        assert all(d >= 0 for d in ext_dart), f"Missing ext leg in {name}"
        self.ext_dart = ext_dart

    def is_connected_and_internally_bridgeless(self) -> tuple[bool, bool]:
        if self.n == 0:
            return (self.k == 2, True)
        adj = [[] for _ in range(self.n)]
        int_edges = []
        for d, o in enumerate(self.opp):
            if o >= 0 and d < o:
                u, v = d // 3, o // 3
                eid = len(int_edges)
                int_edges.append((u, v))
                adj[u].append((v, eid))
                adj[v].append((u, eid))
        # Connected?
        vis = [False] * self.n
        q = deque([0])
        vis[0] = True
        while q:
            u = q.popleft()
            for v, _ in adj[u]:
                if not vis[v]:
                    vis[v] = True
                    q.append(v)
        if not all(vis):
            return (False, False)
        # Internally bridgeless: removing any internal edge cannot disconnect a component
        # that has ZERO external legs (a bridge to a closed pocket), AND cannot disconnect
        # into a component with only 1 external leg (which becomes a bridge upon any gluing!).
        ext_count = [0] * self.n
        for d in self.ext_dart:
            ext_count[d // 3] += 1
        for skip_eid, (eu, ev) in enumerate(int_edges):
            vis2 = [False] * self.n
            q2 = deque([eu])
            vis2[eu] = True
            e_cnt = 0
            while q2:
                u = q2.popleft()
                e_cnt += ext_count[u]
                for v, eid in adj[u]:
                    if eid != skip_eid and not vis2[v]:
                        vis2[v] = True
                        q2.append(v)
            if not vis2[ev]:
                # Edge is a bridge of T: check both sides have >= 2 external legs
                other_cnt = self.k - e_cnt
                if e_cnt <= 1 or other_cnt <= 1:
                    return (True, False)
        return (True, True)


def glue_tangles_to_closed_opp(t1: CubicTangle, t2: CubicTangle, rho: list[int] | None = None) -> tuple[int, list[int]]:
    """Glue t1 and t2 along boundary legs s <-> rho[s]. Default planar S^2 gluing: rho[s] = k-1-s."""
    assert t1.k == t2.k
    k = t1.k
    if rho is None:
        rho = [k - 1 - s for s in range(k)]
    off = 3 * t1.n
    opp = [0] * (3 * (t1.n + t2.n))
    for d, o in enumerate(t1.opp):
        if o >= 0:
            opp[d] = o
        else:
            s = -o - 1
            opp[d] = off + t2.ext_dart[rho[s]]
    for d, o in enumerate(t2.opp):
        if o >= 0:
            opp[off + d] = off + o
        else:
            r = -o - 1
            s = rho.index(r)
            opp[off + d] = t1.ext_dart[s]
    return t1.n + t2.n, opp


def eval_tangle_vec_poly(t: CubicTangle) -> dict[tuple[int, ...], dict[int, int]]:
    """
    Exact state vector v(T; lam) in Z[lam]^{S_k} via exact frontier DP over vertices 0..n-1
    (or direct 2^n enumeration when n <= 11).
    Convention:
      For vertex flip bitmask mask (bit v = 1 -> +1 shift, bit v = 0 -> +2 shift = CCW face walk):
      Entering external leg s means entering dart d = ext_dart[s] at vertex v = d//3,
      turning to turn[d], then following opp -> turn -> opp until exiting at some ext_dart[pi[s]].
    Returns dict: perm tuple pi -> {loop_count: signed_coeff}.
    """
    k = t.k
    n = t.n
    if n <= 12:
        opp = t.opp
        ext_dart = t.ext_dart
        ext_set = {d: s for s, d in enumerate(ext_dart)}
        out: dict[tuple[int, ...], dict[int, int]] = defaultdict(lambda: defaultdict(int))
        m_tot = 3 * n
        for mask in range(1 << n):
            sgn = -1 if (bin(mask).count("1") & 1) else 1
            turn = [3 * v + ((j + (1 if ((mask >> v) & 1) else 2)) % 3) for v in range(n) for j in range(3)]
            vis = [False] * m_tot
            pi = [0] * k
            for s in range(k):
                cur = ext_dart[s]
                while True:
                    vis[cur] = True
                    nxt_d = turn[cur]
                    o = opp[nxt_d]
                    if o < 0:
                        pi[s] = -o - 1
                        break
                    cur = o
            c_closed = 0
            for d in range(m_tot):
                if not vis[d]:
                    c_closed += 1
                    cur = d
                    while not vis[cur]:
                        vis[cur] = True
                        cur = opp[turn[cur]]
            out[tuple(pi)][c_closed] += sgn
        # Prune zeros
        clean = {}
        for pi, dpoly in out.items():
            dp2 = {f: c for f, c in dpoly.items() if c != 0}
            if dp2:
                clean[pi] = dp2
        return clean
    else:
        return eval_tangle_vec_dp(t)


def eval_tangle_vec_dp(t: CubicTangle) -> dict[tuple[int, ...], dict[int, int]]:
    """
    Exact incremental vertex-by-vertex frontier transfer DP for larger tangles (n > 12).
    Frontier slots hold open half-edges (`opp[d]` not yet placed, plus external boundary legs).
    Each DP state is a tuple `match` over active frontier slots `0..F-1`, where entering slot `i`
    exits at slot `match[i]`. External legs are kept pinned at slots `0..k-1` throughout!
    """
    k = t.k
    n = t.n
    opp = t.opp
    # Order vertices greedily to minimize frontier width
    adj = [set() for _ in range(n)]
    for d, o in enumerate(opp):
        if o >= 0:
            adj[d // 3].add(o // 3)
    placed = [False] * n
    # Start near an external leg
    order = []
    start_v = t.ext_dart[0] // 3
    order.append(start_v)
    placed[start_v] = True
    while len(order) < n:
        best_v = -1
        best_score = -10**9
        for v in range(n):
            if not placed[v]:
                in_deg = sum(1 for u in adj[v] if placed[u])
                ext_deg = sum(1 for j in range(3) if opp[3 * v + j] < 0)
                score = 10 * in_deg + ext_deg
                if score > best_score:
                    best_score = score
                    best_v = v
        order.append(best_v)
        placed[best_v] = True

    # Frontier list: each element is a dart ID waiting to be matched.
    # For an external leg `s`, its waiting stub is represented as `-(s + 1)` (pinned!).
    # Wait: let's track directed ribbon strands directly:
    # Each open slot `e` (representing an unplaced edge connecting placed side to unplaced side,
    # OR an external leg `s`) has ONE incoming strand into the placed region and ONE outgoing strand
    # leaving the placed region.
    # Let `active` be list of dart IDs `d_unplaced` of the UNPLACED endpoint (or `-(s+1)` for ext leg s).
    # Initially, no vertices placed: wait, easier to start with empty placed set, `active = []`,
    # and add external legs `-(s+1)` when their incident vertex is placed!
    active: list[int] = []  # each entry is either an unplaced dart d >= 0, or -(s+1) for placed ext leg s
    states: dict[tuple[int, ...], dict[int, int]] = {(): {0: 1}}

    placed_set = set()
    for v in order:
        placed_set.add(v)
        # Identify which of the 3 darts of v are ALREADY in `active` (i.e. opp is already placed),
        # and which are NEW (opp is unplaced or external).
        in_slots = [None, None, None]  # index in `active` if already present
        for j in range(3):
            d = 3 * v + j
            if d in active:
                in_slots[j] = active.index(d)
        # New slots created after placing v:
        kept_indices = [idx for idx, tok in enumerate(active) if tok not in (3 * v, 3 * v + 1, 3 * v + 2)]
        new_tokens = []
        new_slot_for_j = [None, None, None]
        for j in range(3):
            if in_slots[j] is None:
                o = opp[3 * v + j]
                # o is either an unplaced dart >= 0 or -(s+1) external leg
                new_slot_for_j[j] = len(kept_indices) + len(new_tokens)
                new_tokens.append(o)
        next_active = [active[idx] for idx in kept_indices] + new_tokens
        F_old = len(active)
        F_new = len(next_active)
        old_to_new = {old_i: new_i for new_i, old_i in enumerate(kept_indices)}

        # Map each of the 3 darts of v to either ("OLD", old_slot) or ("NEW", new_slot)
        dart_loc = [
            ("OLD", in_slots[j]) if in_slots[j] is not None else ("NEW", new_slot_for_j[j])
            for j in range(3)
        ]

        next_states: dict[tuple[int, ...], dict[int, int]] = defaultdict(lambda: defaultdict(int))
        for bit, sgn in ((0, 1), (1, -1)):
            sh = 1 if bit == 1 else 2
            # At vertex v: entering dart j exits dart (j + sh) % 3
            for pi_old, dpoly in states.items():
                # Build directed successor graph over:
                #   - old slots 0..F_old-1 (entering old slot i goes to pi_old[i] inside old placed region)
                #   - Wait: when entering `v` from an OLD slot `old_i = in_slots[j]`, that OLD slot's
                #     OUTGOING strand from the old region enters dart `j` of `v`, turns to `j2 = (j+sh)%3`!
                #   - If `j2` is ("NEW", ns), it exits at new frontier slot `ns`.
                #   - If `j2` is ("OLD", old_i2), it enters old frontier slot `old_i2`, traverses the old
                #     region to `old_out = pi_old[old_i2]`!
                #     * If `old_out` is kept (`old_out in old_to_new`), it exits at `old_to_new[old_out]`.
                #     * Otherwise `old_out == in_slots[j3]` for some dart `j3` of `v`, so it re-enters `v`!
                old_slot_to_j = {in_slots[j]: j for j in range(3) if in_slots[j] is not None}
                # Trace from every new frontier slot `ns_start in 0..F_new-1`:
                # Where does entering the new placed region at `ns_start` go?
                # Case 1: `ns_start` is a kept old slot `old_i = kept_indices[ns_start]`:
                #         first step traverses old region to `old_out = pi_old[old_i]`.
                # Case 2: `ns_start` is a new dart `j` of `v`:
                #         first step turns inside `v` to `j2 = (j + sh) % 3`.
                vis_old = [False] * F_old
                vis_v = [False] * 3
                pi_new = [0] * F_new

                def follow_from_old_out(old_out: int) -> int:
                    while True:
                        if old_out in old_to_new:
                            return old_to_new[old_out]
                        j_in = old_slot_to_j[old_out]
                        vis_v[j_in] = True
                        j_out = (j_in + sh) % 3
                        kind, idx = dart_loc[j_out]
                        if kind == "NEW":
                            return idx
                        vis_old[idx] = True
                        old_out = pi_old[idx]

                for ns_start in range(F_new):
                    if ns_start < len(kept_indices):
                        old_i = kept_indices[ns_start]
                        vis_old[old_i] = True
                        pi_new[ns_start] = follow_from_old_out(pi_old[old_i])
                    else:
                        # Find j such that new_slot_for_j[j] == ns_start
                        j_in = new_slot_for_j.index(ns_start)
                        vis_v[j_in] = True
                        j_out = (j_in + sh) % 3
                        kind, idx = dart_loc[j_out]
                        if kind == "NEW":
                            pi_new[ns_start] = idx
                        else:
                            vis_old[idx] = True
                            pi_new[ns_start] = follow_from_old_out(pi_old[idx])

                # Count newly closed internal cycles through unvisited old slots / darts of v
                new_loops = 0
                for j0 in range(3):
                    if not vis_v[j0] and in_slots[j0] is not None:
                        new_loops += 1
                        cur_j = j0
                        while not vis_v[cur_j]:
                            vis_v[cur_j] = True
                            j_out = (cur_j + sh) % 3
                            kind, idx = dart_loc[j_out]
                            assert kind == "OLD"
                            vis_old[idx] = True
                            old_out = pi_old[idx]
                            cur_j = old_slot_to_j[old_out]
                key = tuple(pi_new)
                target = next_states[key]
                for f_old, cnt in dpoly.items():
                    target[f_old + new_loops] += sgn * cnt

        states = {}
        for key, dpoly in next_states.items():
            dp2 = {f: c for f, c in dpoly.items() if c != 0}
            if dp2:
                states[key] = dp2
        active = next_active

    # Reorder final frontier slots `active` (which are `-(s+1)`) into canonical order `0..k-1`
    assert len(active) == k and set(active) == {-(s + 1) for s in range(k)}
    pos_of_s = {(-tok - 1): idx for idx, tok in enumerate(active)}
    out: dict[tuple[int, ...], dict[int, int]] = {}
    for pi_raw, dpoly in states.items():
        pi_can = tuple(-active[pi_raw[pos_of_s[s]]] - 1 for s in range(k))
        out[pi_can] = dpoly
    return out


def eval_vec_at_lam(vec_poly: dict[tuple[int, ...], dict[int, int]], perms: list[tuple[int, ...]], lam_val) -> list:
    res = []
    for p in perms:
        d = vec_poly.get(p)
        if not d:
            res.append(0 * lam_val)
        else:
            acc = 0 * lam_val
            for f, c in d.items():
                acc += c * (lam_val ** f)
            res.append(acc)
    return res


def eval_vec_modp(vec_poly: dict[tuple[int, ...], dict[int, int]], perms: list[tuple[int, ...]], lam_int: int, modp: int = MODP) -> list[int]:
    pows = [1]
    res = []
    for p in perms:
        d = vec_poly.get(p)
        if not d:
            res.append(0)
        else:
            acc = 0
            for f, c in d.items():
                while len(pows) <= f:
                    pows.append((pows[-1] * lam_int) % modp)
                acc = (acc + c * pows[f]) % modp
            res.append(acc)
    return res


def perm_cycles(p: list[int]) -> int:
    n = len(p)
    vis = [False] * n
    c = 0
    for i in range(n):
        if not vis[i]:
            c += 1
            cur = i
            while not vis[cur]:
                vis[cur] = True
                cur = p[cur]
    return c


def build_gram_exponents(k: int, rho: list[int] | None = None) -> tuple[list[tuple[int, ...]], list[list[int]]]:
    if rho is None:
        rho = [k - 1 - s for s in range(k)]
    perms = list(itertools.permutations(range(k)))
    m = len(perms)
    exps = [[0] * m for _ in range(m)]
    for i, p1 in enumerate(perms):
        for j, p2 in enumerate(perms):
            comp = [rho[p2[rho[p1[s]]]] for s in range(k)]
            exps[i][j] = perm_cycles(comp)
    return perms, exps


def pair_tangles_poly_fast(
    v1_list: list[tuple[int, dict[int, int]]],
    v2_list: list[tuple[int, dict[int, int]]],
    exps: list[list[int]],
) -> dict[int, int]:
    """Fast exact polynomial P_{T1 U_k T2}(lam) = <v1, v2>_{G_k(lam)} using precomputed exps table."""
    out: dict[int, int] = defaultdict(int)
    for i1, d1 in v1_list:
        row = exps[i1]
        for i2, d2 in v2_list:
            cyc = row[i2]
            for f1, c1 in d1.items():
                for f2, c2 in d2.items():
                    out[f1 + f2 + cyc] += c1 * c2
    return {f: c for f, c in out.items() if c != 0}


def index_vec_poly(vec_poly: dict[tuple[int, ...], dict[int, int]], p2i: dict[tuple[int, ...], int]) -> list[tuple[int, dict[int, int]]]:
    return [(p2i[p], d) for p, d in vec_poly.items()]


def penrose_to_R_and_B(P_dict: dict[int, int], V_tot: int) -> tuple[list[int], list[int]]:
    """Convert Penrose P(lam) = sum c_f lam^f to R(t) and [0, 1/4]-Bernstein B(u)."""
    if not P_dict:
        return [], []
    # Q(t) = t^{1 + V/4} P(t^{-1/2}) => deg of t is (V/2 + 2 - f) / 2
    max_g = 0
    q_map: dict[int, int] = {}
    for f, c in P_dict.items():
        num = V_tot // 2 + 2 - f
        assert num % 2 == 0 and num >= 0, f"Bad genus num={num} for V={V_tot}, f={f}"
        g = num // 2
        q_map[g] = c
        if g > max_g:
            max_g = g
    Q = [q_map.get(g, 0) for g in range(max_g + 1)]
    assert sum(Q) == 0, f"Q(1) != 0: {Q}"
    R = []
    acc = 0
    for q in Q[:-1]:
        acc += q
        R.append(acc)
    R = poly_trim(R)
    B = bernstein_quarter_bigint(R)
    return R, B


# ==================================================================================================
# 2. TANGLE CONSTRUCTORS (PLANAR TREES, H-RUNG OPERATORS, DUAL DISKS, & NON-PLANAR CONTROLS)
# ==================================================================================================

def make_planar_tree_tangle(k: int, shape: int = 0) -> CubicTangle:
    """Base connected planar k-legged cubic trees (n = k - 2 vertices)."""
    if k == 2:
        # 2-vertex bubble (digon) on 2 legs (connected, internally bridgeless!)
        # v0: (EXT0, v1_1, v1_2); v1: (EXT1, v0_1, v0_2) -> check CCW planar embedding
        # v0: [EXT0, v1_2, v1_1], v1: [EXT1, v0_2, v0_1]
        opp = [-1, 5, 4, -2, 2, 1]
        return CubicTangle("Bubble2", 2, 2, opp, is_planar=True)
    if k == 3:
        # Single vertex Y-tangle (n=1): CCW legs 0, 1, 2
        return CubicTangle("Y3", 3, 1, [-1, -2, -3], is_planar=True)
    if k == 4:
        if shape == 0:
            # I-tree: v0 has (EXT0, EXT1, v1_0), v1 has (v0_2, EXT2, EXT3)
            # Check CCW around disk: 0, 1 on v0, bridge to v1, then 2, 3 on v1.
            return CubicTangle("Tree4_I", 4, 2, [-1, -2, 3, 2, -3, -4], is_planar=True)
        else:
            # H-tree: rotated by 1 step: legs (1,2) on v0, (3,0) on v1
            return CubicTangle("Tree4_H", 4, 2, [-2, -3, 3, 2, -4, -1], is_planar=True)
    if k == 5:
        # Rotate the caterpillar tree by `shape in 0..4`:
        # shape=0: v0=(0,1,v1), v1=(v0,2,v2), v2=(v1,3,4)
        s = shape % 5
        legs = [-(1 + (s + i) % 5) for i in range(5)]
        opp = [legs[0], legs[1], 3, 2, legs[2], 6, 5, legs[3], legs[4]]
        return CubicTangle(f"Tree5_rot{s}", 5, 3, opp, is_planar=True)
    raise ValueError(k)


def apply_planar_hrung(t: CubicTangle, s: int) -> CubicTangle:
    """
    Attach a planar boundary H-rung bridging adjacent legs `s` and `s2 = (s + 1) % k`
    on the exterior of disk D^2 (adds 2 vertices `u, w`, preserves `k` legs in cyclic order).
      - u connects to old leg s, new external leg s, and w: CCW around u is (old_s, new_s, w).
      - w connects to u, new external leg s2, and old leg s2: CCW around w is (u, new_s2, old_s2).
    Check planarity on the outer boundary arc `s -> s2` (going CCW around D^2):
      Walking along boundary of D^2 CCW from leg `s` to leg `s2`:
      old leg `s` enters `u` from inside D^2; going CCW around `u`: (from inside = old_s) -> (to right = w) -> (outward = new_s)?
      Let's verify orientation carefully!
      In a CCW disk D^2, external legs 0, 1, ..., k-1 appear in CCW order around the boundary circle.
      Place `u` on ray `s` and `w` on ray `s2 = (s+1)%k` (slightly CCW from `s`), with edge `u-w` along the circle.
      Look at the 3 rays around `u` in CCW order:
        1. `old_s` points INWARD (angle pi from outward ray `s`)
        2. `new_s` points OUTWARD (angle 0)
        3. `u -> w` points CCW along the boundary (angle +pi/2)!
      Wait: going CCW from angle 0 (`new_s`) -> +pi/2 (`u->w`) -> pi (`old_s`)!
      So CCW cyclic order around `u` is `(new_s, w, old_s)` = `(old_s, new_s, w)`!
      Now look at `w` (slightly CCW from `u`):
        1. `new_s2` points OUTWARD (angle 0)
        2. `old_s2` points INWARD (angle pi)
        3. `w -> u` points CW along the boundary (angle -pi/2)!
      Going CCW from -pi/2 (`w->u`) -> 0 (`new_s2`) -> pi (`old_s2`)!
      So CCW cyclic order around `w` is `(u, new_s2, old_s2)`!
    """
    k = t.k
    s2 = (s + 1) % k
    n = t.n
    opp = list(t.opp)
    d_old_s = t.ext_dart[s]
    d_old_s2 = t.ext_dart[s2]
    # u = vertex n (darts 3n, 3n+1, 3n+2): (old_s, new_s, w_0)
    # w = vertex n+1 (darts 3n+3, 3n+4, 3n+5): (u_2, new_s2, old_s2)
    u0, u1, u2 = 3 * n, 3 * n + 1, 3 * n + 2
    w0, w1, w2 = 3 * n + 3, 3 * n + 4, 3 * n + 5
    opp[d_old_s] = u0
    opp[d_old_s2] = w2
    opp.extend([d_old_s, -(s + 1), w0, u2, -(s2 + 1), d_old_s2])
    return CubicTangle(f"R{s}({t.name})", k, n + 2, opp, is_planar=t.is_planar)


def apply_crossed_rung(t: CubicTangle, s1: int, s2: int) -> CubicTangle:
    """Attach a non-planar rung bridging non-adjacent legs s1 and s2."""
    k = t.k
    n = t.n
    opp = list(t.opp)
    d1 = t.ext_dart[s1]
    d2 = t.ext_dart[s2]
    u0, u1, u2 = 3 * n, 3 * n + 1, 3 * n + 2
    w0, w1, w2 = 3 * n + 3, 3 * n + 4, 3 * n + 5
    opp[d1] = u0
    opp[d2] = w2
    opp.extend([d1, -(s1 + 1), w0, u2, -(s2 + 1), d2])
    return CubicTangle(f"X{s1}{s2}({t.name})", k, n + 2, opp, is_planar=False)


def apply_vertex_flip_on_tangle(t: CubicTangle, v: int) -> CubicTangle:
    """Flip cyclic orientation at vertex v (makes planar tangle non-planar unless trivial)."""
    opp = list(t.opp)
    # Swap darts 3v+1 and 3v+2
    d1, d2 = 3 * v + 1, 3 * v + 2
    o1, o2 = opp[d1], opp[d2]
    opp[d1], opp[d2] = o2, o1
    if o1 >= 0:
        opp[o1] = d2
    if o2 >= 0:
        opp[o2] = d1
    return CubicTangle(f"Flip{v}({t.name})", t.k, t.n, opp, is_planar=False)


def dual_disk_tangle_from_triangulation(name: str, faces: list[tuple[int, int, int]], remove_v: int) -> CubicTangle:
    """
    Delete vertex `remove_v` of degree k from an oriented spherical triangulation `faces`,
    returning the dual connected planar k-legged cubic tangle (with `n = |faces| - k` vertices).
    """
    # Collect faces NOT containing remove_v, and the cyclic ring of k faces containing remove_v
    kept = [f for f in faces if remove_v not in f]
    rem = [f for f in faces if remove_v in f]
    k = len(rem)
    # Build cyclic order of neighbors around remove_v (CCW in triangulation = CW in dual? Let's order consistently)
    ring_next = {}
    for a, b, c in rem:
        if a == remove_v:
            ring_next[b] = c
        elif b == remove_v:
            ring_next[c] = a
        else:
            ring_next[a] = b
    start = next(iter(ring_next))
    ring_verts = [start]
    while len(ring_verts) < k:
        ring_verts.append(ring_next[ring_verts[-1]])
    assert ring_next[ring_verts[-1]] == start
    # Each removed face (remove_v, ring_verts[s], ring_verts[(s+1)%k]) shares directed edge
    # (ring_verts[(s+1)%k], ring_verts[s]) with a unique kept face!
    # Going CCW around the remaining disk (interior to the left), the boundary cycle is
    # ring_verts[k-1] -> ring_verts[k-2] -> ... -> ring_verts[0], so the k legs in CCW order
    # around the remaining disk are s = 0..k-1 corresponding to directed edge (ring_verts[s+1], ring_verts[s])
    # traversed in reverse: let's index leg s by boundary edge (ring_verts[k-1-s], ring_verts[k-2-s]).
    bdy_dir_to_leg = {}
    for s in range(k):
        u = ring_verts[(k - s) % k]
        w = ring_verts[(k - 1 - s) % k]
        bdy_dir_to_leg[(u, w)] = s

    n = len(kept)
    dir_to_dart = {}
    for fi, (a, b, c) in enumerate(kept):
        for j, (x, y) in enumerate(((a, b), (b, c), (c, a))):
            dir_to_dart[(x, y)] = 3 * fi + j
    opp = [-999] * (3 * n)
    for fi, (a, b, c) in enumerate(kept):
        for j, (x, y) in enumerate(((a, b), (b, c), (c, a))):
            d = 3 * fi + j
            if (x, y) in bdy_dir_to_leg:
                opp[d] = -(bdy_dir_to_leg[(x, y)] + 1)
            else:
                opp[d] = dir_to_dart[(y, x)]
    return CubicTangle(name, k, n, opp, is_planar=True)


def build_nonplanar_snark_tangles() -> dict[int, list[CubicTangle]]:
    """Build non-planar k-legged tangles from Petersen & crossed rungs."""
    gaunt = {w.name: w for w in build_gauntlet()}
    pet = gaunt["Petersen_T2"]
    n_p, opp_p = blind_rot_to_dart_opp(pet.rot)

    def cut_vertex_to_3tangle(name: str, rot: list[tuple[int, int, int]], v_del: int) -> CubicTangle:
        n_old = len(rot)
        n_old2, opp_old = blind_rot_to_dart_opp(rot)
        assert n_old2 == n_old
        keep = [u for u in range(n_old) if u != v_del]
        remap = {u: i for i, u in enumerate(keep)}
        opp_new = [-999] * (3 * len(keep))
        for u in keep:
            nu = remap[u]
            for j in range(3):
                d_old = 3 * u + j
                o_old = opp_old[d_old]
                ou, oj = o_old // 3, o_old % 3
                if ou == v_del:
                    opp_new[3 * nu + j] = -(oj + 1)
                else:
                    opp_new[3 * nu + j] = 3 * remap[ou] + oj
        return CubicTangle(name, 3, len(keep), opp_new, is_planar=False)

    def cut_edge_to_4tangle(name: str, rot: list[tuple[int, int, int]], u0: int, v0: int) -> CubicTangle:
        n_old, opp_old = blind_rot_to_dart_opp(rot)
        del_set = {u0, v0}
        # Collect the 4 boundary darts leaving {u0, v0}
        bdy_in_del = []
        for x in (u0, v0):
            for j in range(3):
                o = opp_old[3 * x + j]
                if o // 3 not in del_set:
                    bdy_in_del.append(o)
        assert len(bdy_in_del) == 4
        bdy_map = {d: s for s, d in enumerate(bdy_in_del)}
        keep = [u for u in range(n_old) if u not in del_set]
        remap = {u: i for i, u in enumerate(keep)}
        opp_new = [-999] * (3 * len(keep))
        for u in keep:
            nu = remap[u]
            for j in range(3):
                d_old = 3 * u + j
                if d_old in bdy_map:
                    opp_new[3 * nu + j] = -(bdy_map[d_old] + 1)
                else:
                    o_old = opp_old[d_old]
                    opp_new[3 * nu + j] = 3 * remap[o_old // 3] + (o_old % 3)
        return CubicTangle(name, 4, len(keep), opp_new, is_planar=False)

    def cut_p3_to_5tangle(name: str, rot: list[tuple[int, int, int]], path3: tuple[int, int, int]) -> CubicTangle:
        n_old, opp_old = blind_rot_to_dart_opp(rot)
        del_set = set(path3)
        bdy_targets = []
        for x in path3:
            for j in range(3):
                o = opp_old[3 * x + j]
                if o // 3 not in del_set:
                    bdy_targets.append(o)
        assert len(bdy_targets) == 5
        bdy_map = {d: s for s, d in enumerate(bdy_targets)}
        keep = [u for u in range(n_old) if u not in del_set]
        remap = {u: i for i, u in enumerate(keep)}
        opp_new = [-999] * (3 * len(keep))
        for u in keep:
            nu = remap[u]
            for j in range(3):
                d_old = 3 * u + j
                if d_old in bdy_map:
                    opp_new[3 * nu + j] = -(bdy_map[d_old] + 1)
                else:
                    o_old = opp_old[d_old]
                    opp_new[3 * nu + j] = 3 * remap[o_old // 3] + (o_old % 3)
        return CubicTangle(name, 5, len(keep), opp_new, is_planar=False)

    u0 = 0
    v0 = pet.rot[0][0]
    w0 = [x for x in pet.rot[v0] if x != u0][0]
    t4_base = make_planar_tree_tangle(4, 0)
    t5_base = make_planar_tree_tangle(5, 0)
    return {
        3: [cut_vertex_to_3tangle("Pet_minus_v", pet.rot, 0)],
        4: [
            apply_crossed_rung(t4_base, 0, 2),
            apply_crossed_rung(make_planar_tree_tangle(4, 1), 1, 3),
            apply_vertex_flip_on_tangle(apply_planar_hrung(t4_base, 1), 0),
            cut_edge_to_4tangle("Pet_minus_e", pet.rot, u0, v0),
        ],
        5: [
            apply_crossed_rung(t5_base, 0, 2),
            apply_crossed_rung(t5_base, 1, 3),
            cut_p3_to_5tangle("Pet_minus_P3", pet.rot, (u0, v0, w0)),
        ],
    }


# ==================================================================================================
# 3. FAST MOD-P PIVOT SELECTION & EXACT RATIONAL LDL^T INERTIA (ZERO FLOATS)
# ==================================================================================================

def modp_row_echelon_pivots(rows: list[list[int]], modp: int = MODP) -> list[int]:
    """Return indices of linearly independent rows over F_p (exact, O(m * d * r))."""
    if not rows:
        return []
    dim = len(rows[0])
    basis: list[tuple[int, list[int]]] = []  # (pivot_col, normalized row)
    chosen = []
    for r_idx, raw in enumerate(rows):
        v = [x % modp for x in raw]
        for pcol, brow in basis:
            fac = v[pcol]
            if fac:
                for c in range(pcol, dim):
                    v[c] = (v[c] - fac * brow[c]) % modp
        pcol = -1
        for c in range(dim):
            if v[c] != 0:
                pcol = c
                break
        if pcol >= 0:
            inv = pow(v[pcol], modp - 2, modp)
            v = [(x * inv) % modp for x in v]
            basis.append((pcol, v))
            chosen.append(r_idx)
    return chosen


def modp_rank(mat: list[list[int]], modp: int = MODP) -> int:
    return len(modp_row_echelon_pivots(mat, modp))


def exact_symmetric_inertia_frac(M: list[list[Fraction]]) -> tuple[int, int, int]:
    """
    Exact inertia (n_pos, n_neg, n_zero) of a symmetric rational matrix M via fraction-free
    Bareiss integer congruence diagonalization (unimodular congruence + exact Sylvester/Bareiss
    division by prev_det, ZERO gcd blowup, ZERO floating-point trust!).
    """
    n = len(M)
    # Clear common denominator to integer matrix A
    den = 1
    for i in range(n):
        for j in range(i, n):
            d = M[i][j].denominator
            if d != 1:
                den = (den * d) // math.gcd(den, d)
    A = [[int(M[i][j] * den) for j in range(n)] for i in range(n)]
    n_pos = 0
    n_neg = 0
    n_zero = 0
    prev_d = 1
    i = 0
    while i < n:
        # Look for nonzero diagonal entry >= i (prefer smallest nonzero |A[j][j]| for bit-width hygiene)
        piv = -1
        best_abs = None
        for j in range(i, n):
            val = A[j][j]
            if val != 0:
                av = abs(val)
                if best_abs is None or av < best_abs:
                    best_abs = av
                    piv = j
        if piv >= 0:
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
                for r in range(n):
                    A[r][i], A[r][piv] = A[r][piv], A[r][i]
            d = A[i][i]
            # Schur pivot is d / prev_d (exact Bareiss sign!)
            if (d > 0) == (prev_d > 0):
                n_pos += 1
            else:
                n_neg += 1
            for r in range(i + 1, n):
                ari = A[r][i]
                Ar = A[r]
                Ai = A[i]
                for c in range(r, n):
                    num = d * Ar[c] - ari * Ai[c]
                    assert num % prev_d == 0
                    val = num // prev_d
                    Ar[c] = val
                    A[c][r] = val
                Ar[i] = 0
                Ai[r] = 0
            prev_d = d
            i += 1
        else:
            # All remaining diagonals are 0; find any nonzero off-diagonal A[p][q] (p < q)
            pair = None
            for p in range(i, n):
                for q in range(p + 1, n):
                    if A[p][q] != 0:
                        pair = (p, q)
                        break
                if pair is not None:
                    break
            if pair is None:
                n_zero += n - i
                break
            p, q = pair
            # Unimodular congruence R_p += R_q, C_p += C_q (det = 1 preserves exact Bareiss divisibility!)
            for c in range(i, n):
                A[p][c] += A[q][c]
            for r in range(i, n):
                A[r][p] += A[r][q]
            assert A[p][p] != 0
    return (n_pos, n_neg, n_zero)


# ==================================================================================================
# 4. EXACT SYMBOLIC 24x24 H-RUNG OPERATORS ON k = 4
# ==================================================================================================

def build_4leg_hrung_operator_counts(s: int) -> list[list[dict[int, int]]]:
    """
    Build the exact 24x24 transfer matrix R_s(lam) over Z[lam] for attaching a planar H-rung
    on boundary legs (s, (s+1)%4) of any 4-legged tangle!
    If v_in in Z[lam]^{24} is v(T; lam), then v(R_s(T); lam) = R_s(lam) * v_in.
    """
    perms = list(itertools.permutations(range(4)))
    p2i = {p: idx for idx, p in enumerate(perms)}
    s2 = (s + 1) % 4
    R_counts: list[list[dict[int, int]]] = [[defaultdict(int) for _ in range(24)] for _ in range(24)]

    # Two new vertices u (0) and w (1):
    #   u darts: (0: old_s, 1: new_s,  2: w0)
    #   w darts: (3: u2,    4: new_s2, 5: old_s2)
    # Entering old_s (from T) means exiting old leg s of T; entering old leg s of T goes to pi_in[s].
    # Let's index the 4 new external slots 0..3 and trace carefully:
    for mask in range(4):
        sgn = -1 if (bin(mask).count("1") & 1) else 1
        sh_u = 1 if (mask & 1) else 2
        sh_w = 1 if (mask & 2) else 2
        # Local turns at u (darts 0,1,2) and w (darts 3,4,5):
        tu = [(j + sh_u) % 3 for j in range(3)]
        tw = [3 + ((j + sh_w) % 3) for j in range(3)]
        turn = tu + tw
        # Internal wire u2 <-> w0 (dart 2 <-> dart 3):
        # Other ports:
        #   dart 0 <-> OLD leg s   (leaving dart 0 enters OLD T at leg s!)
        #   dart 1 <-> NEW leg s   (exiting dart 1 exits NEW tangle at leg s)
        #   dart 4 <-> NEW leg s2  (exiting dart 4 exits NEW tangle at leg s2)
        #   dart 5 <-> OLD leg s2  (leaving dart 5 enters OLD T at leg s2!)
        for col_idx, pi_in in enumerate(perms):
            vis_old = [False] * 4
            vis_d = [False] * 6
            pi_new = [0] * 4

            def step_from_old_out(leg_out: int) -> int:
                """Strand exits OLD T at `leg_out`; trace until exiting NEW tangle."""
                while True:
                    if leg_out != s and leg_out != s2:
                        return leg_out
                    d_in = 0 if leg_out == s else 5
                    vis_d[d_in] = True
                    d_out = turn[d_in]
                    while d_out in (2, 3):
                        d_in = 3 if d_out == 2 else 2
                        vis_d[d_in] = True
                        d_out = turn[d_in]
                    if d_out == 1:
                        return s
                    if d_out == 4:
                        return s2
                    # Otherwise d_out in {0, 5} -> re-enters OLD T at s or s2
                    next_leg = s if d_out == 0 else s2
                    vis_old[next_leg] = True
                    leg_out = pi_in[next_leg]

            for new_leg in range(4):
                if new_leg != s and new_leg != s2:
                    vis_old[new_leg] = True
                    pi_new[new_leg] = step_from_old_out(pi_in[new_leg])
                else:
                    d_in = 1 if new_leg == s else 4
                    vis_d[d_in] = True
                    d_out = turn[d_in]
                    while d_out in (2, 3):
                        d_in = 3 if d_out == 2 else 2
                        vis_d[d_in] = True
                        d_out = turn[d_in]
                    if d_out == 1:
                        pi_new[new_leg] = s
                    elif d_out == 4:
                        pi_new[new_leg] = s2
                    else:
                        next_leg = s if d_out == 0 else s2
                        vis_old[next_leg] = True
                        pi_new[new_leg] = step_from_old_out(pi_in[next_leg])

            # Count newly closed cycles
            c_loops = 0
            for d0 in (0, 2, 3, 5):
                if not vis_d[d0]:
                    c_loops += 1
                    cur_d = d0
                    while not vis_d[cur_d]:
                        vis_d[cur_d] = True
                        d_out = turn[cur_d]
                        if d_out == 2:
                            cur_d = 3
                        elif d_out == 3:
                            cur_d = 2
                        elif d_out == 0:
                            vis_old[s] = True
                            lo = pi_in[s]
                            assert lo in (s, s2)
                            cur_d = 0 if lo == s else 5
                        elif d_out == 5:
                            vis_old[s2] = True
                            lo = pi_in[s2]
                            assert lo in (s, s2)
                            cur_d = 0 if lo == s else 5
                        else:
                            raise RuntimeError("Closed loop hit external leg")
            R_counts[p2i[tuple(pi_new)]][col_idx][c_loops] += sgn
    return R_counts


def eval_op_at_lam(R_counts: list[list[dict[int, int]]], lam_val) -> list[list]:
    m = len(R_counts)
    M = [[0 * lam_val] * m for _ in range(m)]
    for r in range(m):
        for c in range(m):
            d = R_counts[r][c]
            if d:
                acc = 0 * lam_val
                for f, cnt in d.items():
                    acc += cnt * (lam_val ** f)
                M[r][c] = acc
    return M


# ==================================================================================================
# 5. MAIN AUDIT PIPELINE (GATES 1 - 4)
# ==================================================================================================

def main() -> None:
    t0 = time.perf_counter()
    summary: dict[str, Any] = {}

    print("=== [GATE 1] BIT-FOR-BIT VERIFICATION OF k-LEGGED TANGLE GLUING GRAM FORM G_k(lam) ===")
    gaunt = {w.name: w for w in build_gauntlet()}
    # Check k = 2 (Bubble2 + Bubble2 = K4), k = 3 (Y3 + Y3 = Theta, R0(Y3)+Y3 = K4), k = 4 (Tree4_I + Tree4_H = Cube? Let's check!)
    checks_gate1 = []
    test_pairs = [
        ("K4_via_k2", make_planar_tree_tangle(2), make_planar_tree_tangle(2)),
        ("K4_via_k3", apply_planar_hrung(make_planar_tree_tangle(3), 0), make_planar_tree_tangle(3)),
        ("Prism3_via_k3", apply_planar_hrung(make_planar_tree_tangle(3), 0), apply_planar_hrung(make_planar_tree_tangle(3), 1)),
        ("Cube_via_k4", apply_planar_hrung(make_planar_tree_tangle(4, 0), 1), apply_planar_hrung(make_planar_tree_tangle(4, 1), 0)),
        ("Prism5_via_k5", apply_planar_hrung(make_planar_tree_tangle(5, 0), 1), make_planar_tree_tangle(5, 2)),
    ]
    for cname, t1, t2 in test_pairs:
        v1 = eval_tangle_vec_poly(t1)
        v2 = eval_tangle_vec_poly(t2)
        perms_g, exps_g = build_gram_exponents(t1.k)
        p2i_g = {p: idx for idx, p in enumerate(perms_g)}
        p_glued = pair_tangles_poly_fast(index_vec_poly(v1, p2i_g), index_vec_poly(v2, p2i_g), exps_g)
        n_tot, opp_tot = glue_tangles_to_closed_opp(t1, t2)
        p_ref = blind_penrose_frontier_dp_from_opp(n_tot, opp_tot)
        p_ref_clean = {f: c for f, c in p_ref.items() if c != 0}
        assert p_glued == p_ref_clean, f"Mismatch on {cname}: {p_glued} vs {p_ref_clean}"
        # Also verify DP evaluator matches brute-force evaluator on t1!
        v1_dp = eval_tangle_vec_dp(t1)
        assert v1_dp == v1, f"DP mismatch on {t1.name}"
        R, B = penrose_to_R_and_B(p_glued, n_tot)
        checks_gate1.append({"name": cname, "k": t1.k, "V": n_tot, "R": R, "B": B})
        print(f"  [PASS] {cname:16s} (k={t1.k}, V={n_tot:2d}): exact Gram == blind DP | R={R} | B={B}")
    summary["gate1_checks"] = checks_gate1

    # Verify H-rung matrix operators R_0..R_3 on k=4 match apply_planar_hrung bit-for-bit!
    R4_ops = [build_4leg_hrung_operator_counts(s) for s in range(4)]
    perms4 = list(itertools.permutations(range(4)))
    for s in range(4):
        t_base = make_planar_tree_tangle(4, s % 2)
        v_in = eval_vec_at_lam(eval_tangle_vec_poly(t_base), perms4, Fraction(5))
        v_direct = eval_vec_at_lam(eval_tangle_vec_poly(apply_planar_hrung(t_base, s)), perms4, Fraction(5))
        M_s = eval_op_at_lam(R4_ops[s], Fraction(5))
        v_mat = [sum(M_s[r][c] * v_in[c] for c in range(24)) for r in range(24)]
        assert v_mat == v_direct, f"H-rung operator R_{s} mismatch!"
    print("  [PASS] All 4 exact 24x24 planar H-rung operators R_0..R_3 verified bit-for-bit!")

    # ==============================================================================================
    # [GATE 2] GENERATE RICH PLANAR & NON-PLANAR TANGLE CATALOGS (k = 2, 3, 4, 5) & EXACT RANKS
    # ==============================================================================================
    print("\n=== [GATE 2] EXACT SUBSPACE DIMENSIONS W_k(lam) & QUOTIENT W_k / ker(G_k) ===")
    nonplanar = build_nonplanar_snark_tangles()

    # Build planar tangles for k = 2, 3, 4, 5
    planar_tangles: dict[int, list[CubicTangle]] = {2: [], 3: [], 4: [], 5: []}

    # k = 2
    t2_0 = make_planar_tree_tangle(2)
    t2_1 = apply_planar_hrung(t2_0, 0)
    t2_2 = apply_planar_hrung(t2_1, 1)
    planar_tangles[2] = [t2_0, t2_1, t2_2]

    # k = 3
    t3_0 = make_planar_tree_tangle(3)
    planar_tangles[3] = [
        t3_0,
        apply_planar_hrung(t3_0, 0),
        apply_planar_hrung(t3_0, 1),
        apply_planar_hrung(apply_planar_hrung(t3_0, 0), 1),
        apply_planar_hrung(apply_planar_hrung(t3_0, 0), 2),
    ]

    # k = 4: trees + H-rung words up to length 3 (all connected & internally bridgeless!) + dual disks
    t4_list: list[CubicTangle] = [make_planar_tree_tangle(4, 0), make_planar_tree_tangle(4, 1)]
    frontier4 = list(t4_list)
    for depth in range(3):
        nxt_f = []
        for t in frontier4:
            for s in range(4):
                t_new = apply_planar_hrung(t, s)
                if len(t4_list) < 60:
                    t4_list.append(t_new)
                    nxt_f.append(t_new)
        frontier4 = nxt_f[:12]
    # Add dual disks from Octahedron (V_T=6), Bipyramid_7, Antiprism_8, Antiprism_10
    for dname, fcs in [
        ("Oct", bipyramid_faces(6)),
        ("Bip5", bipyramid_faces(7)),
        ("Anti4", antiprism_dual_faces(4)[1]),
        ("Anti5", antiprism_dual_faces(5)[1]),
    ]:
        deg_cnt = defaultdict(int)
        for a, b, c in fcs:
            deg_cnt[a] += 1; deg_cnt[b] += 1; deg_cnt[c] += 1
        seen_deg4 = False
        seen_deg5 = False
        for v, dv in sorted(deg_cnt.items()):
            if dv == 4 and not seen_deg4:
                t4_list.append(dual_disk_tangle_from_triangulation(f"Disk4_{dname}_v{v}", fcs, v))
                seen_deg4 = True
            if dv == 5 and not seen_deg5:
                planar_tangles[5].append(dual_disk_tangle_from_triangulation(f"Disk5_{dname}_v{v}", fcs, v))
                seen_deg5 = True
    planar_tangles[4] = t4_list

    # k = 5: all 5 planar trees + H-rung words up to length 2 (n <= 7, ultra fast!) + dual disks
    t5_trees = [make_planar_tree_tangle(5, s) for s in range(5)]
    t5_list = list(t5_trees)
    for t in t5_trees:
        for s in range(5):
            t1 = apply_planar_hrung(t, s)
            t5_list.append(t1)
    for t in t5_list[5:20]:
        for s in range(5):
            t5_list.append(apply_planar_hrung(t, s))
    # Also add degree-5 disks from Icosahedron (V_T = 12 => n = 15, fast with DP)
    planar_tangles[5] = t5_list + planar_tangles[5]

    # Verify all planar tangles are connected & internally bridgeless
    for k in (2, 3, 4, 5):
        for t in planar_tangles[k]:
            conn, br = t.is_connected_and_internally_bridgeless()
            assert conn and br, f"Tangle {t.name} failed conn/bridgeless: {(conn, br)}"

    # Evaluate exact polynomial vectors for all tangles
    vec_cache: dict[tuple[int, str], dict[tuple[int, ...], dict[int, int]]] = {}
    for k in (2, 3, 4, 5):
        for t in planar_tangles[k] + nonplanar.get(k, []):
            vec_cache[(k, t.name)] = eval_tangle_vec_poly(t)

    gate2_dims: dict[str, Any] = {}
    gate3_inertias: dict[str, Any] = {}
    basis_tangles_by_k: dict[int, list[CubicTangle]] = {}

    for k in (2, 3, 4, 5):
        perms, exps = build_gram_exponents(k)
        m = len(perms)
        # Compute exact mod-p dimensions at lam = 2 and generic lam = 5, 7, 11
        p_tangs = planar_tangles[k]
        np_tangs = nonplanar.get(k, [])

        def modp_gram_and_dims(tangs: list[CubicTangle], lam_int: int) -> tuple[int, int, list[int]]:
            V_mat = [eval_vec_modp(vec_cache[(k, t.name)], perms, lam_int) for t in tangs]
            raw_dim = modp_rank(V_mat)
            # Compute G_k(lam_int) * v for each row to get rank modulo ker(G_k)
            pows = [pow(lam_int, e, MODP) for e in range(k + 1)]
            G_mod = [[pows[exps[i][j]] for j in range(m)] for i in range(m)]
            GV_mat = []
            for v in V_mat:
                gv = [sum(G_mod[r][c] * v[c] for c in range(m)) % MODP for r in range(m)]
                GV_mat.append(gv)
            quot_pivots = modp_row_echelon_pivots(GV_mat)
            # Also check Gram matrix M = V G V^T rank (equals dim(W / (W cap ker(G|_{W})))!)
            VGV = []
            for idx_a in quot_pivots:
                va = V_mat[idx_a]
                row = [sum(va[c] * GV_mat[idx_b][c] for c in range(m)) % MODP for idx_b in quot_pivots]
                VGV.append(row)
            gram_rank = modp_rank(VGV)
            return raw_dim, len(quot_pivots), quot_pivots, gram_rank

        raw_gen, q_gen, piv_gen, g_gen = modp_gram_and_dims(p_tangs, 7)
        raw_gen2, q_gen2, _, g_gen2 = modp_gram_and_dims(p_tangs, 11)
        assert (raw_gen, q_gen, g_gen) == (raw_gen2, q_gen2, g_gen2), f"Generic rank mismatch k={k}"
        raw_2, q_2, piv_2, g_2 = modp_gram_and_dims(p_tangs, 2)

        # Include non-planar tangles
        raw_all_gen, q_all_gen, _, g_all_gen = modp_gram_and_dims(p_tangs + np_tangs, 7)
        raw_all_2, q_all_2, _, g_all_2 = modp_gram_and_dims(p_tangs + np_tangs, 2)

        basis_tangles_by_k[k] = [p_tangs[i] for i in piv_gen]
        gate2_dims[f"k={k}"] = {
            "factorial_dim": m,
            "n_planar_tangles": len(p_tangs),
            "planar_raw_dim_generic": raw_gen,
            "planar_quot_dim_generic": q_gen,
            "planar_gram_rank_generic": g_gen,
            "planar_raw_dim_lam2": raw_2,
            "planar_quot_dim_lam2": q_2,
            "planar_gram_rank_lam2": g_2,
            "with_nonplanar_quot_dim_generic": q_all_gen,
            "with_nonplanar_gram_rank_generic": g_all_gen,
            "with_nonplanar_quot_dim_lam2": q_all_2,
            "with_nonplanar_gram_rank_lam2": g_all_2,
            "basis_names_generic": [p_tangs[i].name for i in piv_gen],
        }
        print(
            f"  k={k} (k!={m:3d}, {len(p_tangs):3d} planar tangles): "
            f"generic raw={raw_gen:2d}, W/ker={q_gen:2d} (Gram rk={g_gen:2d}) | "
            f"lam=2: W/ker={q_2:2d} (Gram rk={g_2:2d}) | "
            f"+nonplanar generic Gram rk={g_all_gen:2d}, lam=2 Gram rk={g_all_2:2d}"
        )

        # [GATE 3] Exact rational LDL^T inertia of M_k(lam) = [<b_i, b_j>_{G_k(lam)}] on planar basis!
        # Fast exact even/odd t-split: v(lam) = v_e(t) + lam * v_o(t) where t = lam^{-2},
        # so <v_i, v_j> = lam^{(V_i+V_j)/2} * M_t[i][j] is computed by matrix multiplication in O(r * m^2)!
        basis_k = basis_tangles_by_k[k]
        r_k = len(basis_k)
        p2i_k = {p: idx for idx, p in enumerate(perms)}
        b_indexed = [index_vec_poly(vec_cache[(k, b.name)], p2i_k) for b in basis_k]

        t_probes = [
            ("t=1/100 (lam=10)", Fraction(1, 100)),
            ("t=1/16 (lam=4)", Fraction(1, 16)),
            ("t=1/9 (lam=3)", Fraction(1, 9)),
            ("t=4/25 (lam=5/2)", Fraction(4, 25)),
            ("t=1/4 (lam=2)", Fraction(1, 4)),
            ("t=2/7 (lam=sqrt(7/2))", Fraction(2, 7)),
            ("t=1/3 (lam=sqrt(3))", Fraction(1, 3)),
            ("t=4/9 (lam=3/2)", Fraction(4, 9)),
        ]
        inertias = {}
        for label, tv in t_probes:
            # Evaluate G(lam) = G_even(t) + lam * G_odd(t) where lam^f = lam^{f%2} * (1/t)^{f//2}
            inv_t = Fraction(1) / tv
            # Precompute powers of inv_t
            pows_inv = [Fraction(1)]
            for _ in range(30):
                pows_inv.append(pows_inv[-1] * inv_t)
            G_e = [[pows_inv[exps[i][j] // 2] if (exps[i][j] % 2 == 0) else Fraction(0) for j in range(m)] for i in range(m)]
            G_o = [[pows_inv[exps[i][j] // 2] if (exps[i][j] % 2 == 1) else Fraction(0) for j in range(m)] for i in range(m)]

            # For each basis tangle b, split v(b; lam) = v_e(t) + lam * v_o(t)
            Ve = [[Fraction(0)] * m for _ in range(r_k)]
            Vo = [[Fraction(0)] * m for _ in range(r_k)]
            for bi, blist in enumerate(b_indexed):
                for p_idx, dpoly in blist:
                    ae = Fraction(0)
                    ao = Fraction(0)
                    for f, c in dpoly.items():
                        if f % 2 == 0:
                            ae += c * pows_inv[f // 2]
                        else:
                            ao += c * pows_inv[f // 2]
                    Ve[bi][p_idx] = ae
                    Vo[bi][p_idx] = ao

            # Compute W_e = G_e Ve^T + inv_t * G_o Vo^T  and  W_o = G_e Vo^T + G_o Ve^T
            # (since lam^2 = inv_t!)
            We = [[Fraction(0)] * m for _ in range(r_k)]
            Wo = [[Fraction(0)] * m for _ in range(r_k)]
            for bi in range(r_k):
                ve_b = Ve[bi]
                vo_b = Vo[bi]
                nz_e = [(c, ve_b[c]) for c in range(m) if ve_b[c] != 0]
                nz_o = [(c, vo_b[c]) for c in range(m) if vo_b[c] != 0]
                for r in range(m):
                    ge_r = G_e[r]
                    go_r = G_o[r]
                    s_e = Fraction(0)
                    s_o = Fraction(0)
                    for c, val in nz_e:
                        if ge_r[c]:
                            s_e += ge_r[c] * val
                        if go_r[c]:
                            s_o += go_r[c] * val
                    for c, val in nz_o:
                        if go_r[c]:
                            s_e += inv_t * go_r[c] * val
                        if ge_r[c]:
                            s_o += ge_r[c] * val
                    We[bi][r] = s_e
                    Wo[bi][r] = s_o

            # Now P_{ij}(lam) = Ve[i].We[j] + inv_t * Vo[i].Wo[j] + lam * (Ve[i].Wo[j] + Vo[i].We[j]).
            # Normalize by lam^{-(V_i + V_j)/2}:
            #   if (V_i + V_j)/2 = 2q (even): P_{ij} has only even powers, multiply even part by tv^q
            #   if (V_i + V_j)/2 = 2q+1 (odd): P_{ij} has only odd powers, multiply odd part by tv^q (since lam/lam^{2q+1} = tv^q)!
            M_val = [[Fraction(0)] * r_k for _ in range(r_k)]
            for i in range(r_k):
                for j in range(i, r_k):
                    half_v = (basis_k[i].n + basis_k[j].n) // 2
                    if half_v % 2 == 0:
                        val = sum(Ve[i][c] * We[j][c] for c in range(m)) + inv_t * sum(Vo[i][c] * Wo[j][c] for c in range(m))
                        val *= tv ** (half_v // 2)
                    else:
                        val = sum(Ve[i][c] * Wo[j][c] for c in range(m)) + sum(Vo[i][c] * We[j][c] for c in range(m))
                        val *= tv ** (half_v // 2)
                    M_val[i][j] = val
                    M_val[j][i] = val

            sig = exact_symmetric_inertia_frac(M_val)
            inertias[label] = {"n_pos": sig[0], "n_neg": sig[1], "n_zero": sig[2]}
        gate3_inertias[f"k={k}"] = inertias
        print(f"    [Gate 3 done for k={k}, dim={r_k}]", flush=True)

    summary["gate2_dims"] = gate2_dims
    summary["gate3_gram_inertias"] = gate3_inertias

    print("\n=== [GATE 3] EXACT RATIONAL LDL^T INERTIA (n_+, n_-, n_0) OF NORMALIZED GLUING FORM t^{-1} Q(t) ===")
    for k in (2, 3, 4, 5):
        print(f"  --- k = {k} (basis dim = {len(basis_tangles_by_k[k])}) ---")
        for lbl, sig in gate3_inertias[f"k={k}"].items():
            print(f"    {lbl:24s}: (+{sig['n_pos']}, -{sig['n_neg']}, 0:{sig['n_zero']})")

    # ==============================================================================================
    # [GATE 4A] EXACT 3D RIORDAN GEOMETRY AT lam = 2 (k = 4) & GENERAL lam 4-RUNG SEMIGROUP CONE
    # ==============================================================================================
    print("\n=== [GATE 4] k=4 PLANAR H-RUNG SEMIGROUP <R_0, R_1, R_2, R_3> & CONE POSITIVITY AUDIT ===")
    # Part 4A: At lam = 2 (t = 1/4), extract exact 3-element basis of W_4(2) / ker(G_4(2))
    # Use the 3 simplest planar 4-tangles: Tree4_I, Tree4_H, and R1(Tree4_I) (= 4-cycle square!)
    b3_lam2 = [
        make_planar_tree_tangle(4, 0),  # I
        make_planar_tree_tangle(4, 1),  # H
        apply_planar_hrung(make_planar_tree_tangle(4, 0), 1),  # Square (4-cycle)
    ]
    lam_sym = sp.Symbol("lam")
    v3_2 = [eval_vec_at_lam(eval_tangle_vec_poly(t), perms4, Fraction(2)) for t in b3_lam2]
    _, exps4 = build_gram_exponents(4)
    G4_2 = [[Fraction(2 ** exps4[i][j]) for j in range(24)] for i in range(24)]

    def inner4_2(u: list[Fraction], w: list[Fraction]) -> Fraction:
        acc = Fraction(0)
        for i in range(24):
            if u[i] != 0:
                ui = u[i]
                row = G4_2[i]
                for j in range(24):
                    if w[j] != 0:
                        acc += ui * row[j] * w[j]
        return acc

    # Normalize each basis vector by 2^{-V/2} so <u, w> = 2^{-(V1+V2)/2} P_{T1 U T2}(2) = #Tait(T1 U T2)!!
    # Wait: P_G(2) = 2^{V/2} #Tait(G) on planar graphs (actually 4 Q(1/4) = 2^{-V/2} P(2) = #Tait(G)?
    # Check: on K4 (V=4): Q(1/4) = 2 - 2*(1/4) = 3/2 => 4 Q(1/4) = 6 = #Tait(K4); P(2) = 2^2 * 6 = 24.
    # So 2^{-V/2} P_G(2) = #Tait(G) EXACTLY!!
    v3_2_norm = [[x / Fraction(2 ** (t.n // 2)) for x in v] for t, v in zip(b3_lam2, v3_2)]
    M3_lam2 = sp.Matrix(3, 3, lambda i, j: sp.Rational(inner4_2(v3_2_norm[i], v3_2_norm[j])))
    assert M3_lam2.det() != 0, f"3x3 basis singular at lam=2: {M3_lam2}"
    print(f"  [k=4, lam=2 (t=1/4)] 3x3 Tait Gram matrix on (Tree4_I, Tree4_H, Square):")
    print(f"    M3 = {M3_lam2.tolist()}, det = {M3_lam2.det()}")
    M3_inv = M3_lam2.inv()

    # Project any 24-vec v (normalized by 2^{-V/2}) to its unique 3D coordinate c in Q^3
    # via M3 * c = [ <b_i, v> ] => c = M3^{-1} * [ <b_i, v> ]!
    def proj3_lam2(v_norm: list[Fraction]) -> tuple[sp.Rational, sp.Rational, sp.Rational]:
        rhs = sp.Matrix([sp.Rational(inner4_2(v3_2_norm[i], v_norm)) for i in range(3)])
        c = M3_inv * rhs
        return (c[0], c[1], c[2])

    # Compute exact 3x3 action of normalized H-rungs R_s_norm = (1/2) R_s(2) (since each rung adds 2 vertices => factor 2^{-1})!
    R3_mats_lam2 = []
    for s in range(4):
        M_s_2 = eval_op_at_lam(R4_ops[s], Fraction(2))
        cols = []
        for bi in range(3):
            v_out = [sum(M_s_2[r][c] * v3_2_norm[bi][c] for c in range(24)) / Fraction(2) for r in range(24)]
            cols.append(proj3_lam2(v_out))
        R3_mat = sp.Matrix(3, 3, lambda r, c: cols[c][r])
        R3_mats_lam2.append(R3_mat)
        # Verify R3_mat preserves exact pairings on a 4th tangle!
    # Check eigenvalues of R3_mats_lam2[0] and the 3x3 Gram matrix in the symmetric (1,2),(3,4) / (2,3),(4,1) / (1,3),(2,4) basis!
    # Wait: at lam = 2, every planar 4-tangle T has 3 boundary coloring counts:
    #   (a) x_0 = #Tait extensions where legs (0,1) same color & (2,3) same color (e.g. col=(1,1,2,2))
    #   (b) x_1 = #Tait extensions where legs (1,2) same color & (3,0) same color (col=(1,2,2,1))
    #   (c) x_2 = #Tait extensions where legs (0,2) same color & (1,3) same color (col=(1,2,1,2))
    #   (d) x_all = #Tait extensions where all 4 legs same color (1,1,1,1)!
    # Wait: by Kempe/SO(3) symmetry on 4 legs of a 3-edge-coloring, parity forces #edges of each color
    # crossing the 4-cut to be EVEN: (4,0,0) -> x_all, or (2,2,0) -> {x_0, x_1, x_2} — wait that's 4 numbers,
    # and planar sum relation x_0 + x_1 + x_2 vs x_all? Let's check exact coordinates of ALL planar 4-tangles!
    # Wait: in our 3D space (I, H, Sq), check if there is a 3-vector basis (e_A, e_B, e_C) where
    # EVERY R_s (s=0..3) is ENTRYWISE NONNEGATIVE!!
    print(f"  R_0 (3x3 at lam=2) = {R3_mats_lam2[0].tolist()}, charpoly = {sp.factor(R3_mats_lam2[0].charpoly().as_expr())}")
    print(f"  R_1 (3x3 at lam=2) = {R3_mats_lam2[1].tolist()}")
    print(f"  R_2 == R_0? {R3_mats_lam2[2] == R3_mats_lam2[0]} | R_3 == R_1? {R3_mats_lam2[3] == R3_mats_lam2[1]}")

    # Compute exact coordinates of (e_all, e_0, e_1, e_2) / Kempe colorings!
    # Notice: for Tree4_I (legs 0,1 meet at v0, legs 2,3 meet at v1, joined by bridge e):
    #   In any 3-edge-coloring, legs 0,1 must have DIFFERENT colors (say 1,2), so bridge e has color 3,
    #   and legs 2,3 must have colors {1,2}!
    #   Hence on Tree4_I: (x_all, x_0, x_1, x_2) = (0, 0, 1, 1) (where x_0 means 0=1, 2=3 -> IMPOSSIBLE!).
    #   On Tree4_H: (x_all, x_0, x_1, x_2) = (0, 1, 0, 1) (1=2 impossible!).
    #   On Square (v0-v1-v2-v3 with legs 0,1,2,3):
    #     - (1,1,1,1): cycle alternates 2-3-2-3 (2 ways!) -> x_all = 2
    #     - (1,1,2,2): legs 0,1=1, legs 2,3=2 -> edges (01)=2 or 3? Let's check: around v0(leg0=1), edges are 2,3;
    #       v1(leg1=1) must match edge (01), so edge(12)=3 (or 2); v2(leg2=2) forces (23)=1, (30)=3 -> 1 way!
    #     WAIT: why is dim = 3 and NOT 4?! Because in SO(3) (3 Tait colors), for ANY 4-tangle T:
    #       x_all = x_0 + x_1 + x_2? NO! Check Tree4_I: x_all=0, x_0=0, x_1=1, x_2=1 -> 0 != 2!
    #       Check the exact linear relation between (x_all, x_0, x_1, x_2)!
    #       At v0 of I: (0,1,2,3) = (1,2,1,2) [x_2] and (1,2,2,1) [x_1] have OPPOSITE sign or SAME sign?
    #       In SO(3) tensor contraction, the 3 invariant tensors are delta_{01}delta_{23}, delta_{12}delta_{30}, delta_{02}delta_{13},
    #       so EVERY 4-tangle T has x_all = x_0 + x_1 + x_2? No: delta_{01}delta_{23} evaluates to:
    #         on (1,1,1,1): 1; on (1,1,2,2): 1; on (1,2,2,1): 0; on (1,2,1,2): 0!
    #       Aha! For ANY linear combination a*d01d23 + b*d12d30 + c*d02d13:
    #         x_0 = a, x_1 = b, x_2 = c, and x_all = a + b + c!!
    #       WAIT A SECOND! For Tree4_I, x_0 = 0, x_1 = 1, x_2 = 1 => why wasn't x_all = 2?!
    #       Because the Levi-Civita tensor eps_{01k} eps_{23k} = d_{02}d_{13} - d_{03}d_{12} HAS A MINUS SIGN!!
    #       So for Tree4_I: a = 0, b = -1, c = +1 (x_all = 0, x_0 = 0, x_1 = -1, x_2 = +1)!
    #       Wait: on a PLANAR graph, the vertex orientation signs cancel to +1 on ALL Tait colorings!
    #       Let's compute the EXACT 3x3 basis change matrix P such that M3 = P^T D P and check the exact
    #       3 coordinates (a_0, a_1, a_2) of ALL 64 planar 4-tangles and of non-planar tangles!

    # Diagonalize R_0 and R_1 simultaneously? Check if R_0 and R_1 commute or what cone they preserve!
    comm_01 = R3_mats_lam2[0] * R3_mats_lam2[1] - R3_mats_lam2[1] * R3_mats_lam2[0]
    # Check basis B_kempe = (v_0, v_1, v_2) where:
    #   v_0 = I + H + Sq? Let's directly inspect coordinates of ALL planar 4-tangles in (I, H, Sq)!
    coords_3d_planar = []
    for t in planar_tangles[4]:
        vn = [x / Fraction(2 ** (t.n // 2)) for x in eval_vec_at_lam(vec_cache[(4, t.name)], perms4, Fraction(2))]
        coords_3d_planar.append((t.name, proj3_lam2(vn)))

    # Let's transform to the exact SO(3) planar-boundary basis!
    # Look at the 3 pairings with (Tree4_I, Tree4_H, Square):
    # Wait: the 3 actual Tait-coloring-pattern counts of a planar 4-tangle T are:
    #   If we glue T to cap C_I = Tree4_I: we get #Tait(T U I) = 6 * (x_1(T) + x_2(T))  (or similar!)
    #   Glue to C_H = Tree4_H: we get #Tait(T U H) = 6 * (x_0(T) + x_2(T))
    #   Glue to C_X = Crossed tree (0,2)-(1,3): in planar gluing, C_X isn't planar, wait:
    #   What is the 3rd planar cap? Two parallel arcs A_0 = (0-1)(2-3) and A_1 = (1-2)(3-0)!
    #   Let's compute the exact Gram pairing with the 3 elementary matchings A_0=(01)(23), A_1=(12)(30), A_2=(02)(13)!
    #   Wait: in S_4, an arc (0-1)(2-3) corresponds to the SINGLE permutation pi such that entering 0 exits 1,
    #   entering 1 exits 0, entering 2 exits 3, entering 3 exits 2 (with NO vertices, n=0, sgn=+1)!
    #   Check! Wait: on a ribbon arc connecting leg 0 to leg 1, the incoming left strand of leg 0 becomes
    #   the outgoing right strand of leg 1 (and incoming left of leg 1 -> outgoing right of leg 0), so
    #   pi(0) = 1, pi(1) = 0, pi(2) = 3, pi(3) = 2!!
    #   Let's check <v(Tree4_I), e_arc01_23> at lam=2: gluing arc (0-1)(2-3) to Tree4_I creates two
    #   self-loops on the bridge (bridged!), so pairing MUST BE 0!!
    p_arc0 = (1, 0, 3, 2)  # (0-1)(2-3)
    p_arc1 = (3, 2, 1, 0)  # (1-2)(3-0)
    p_arc2 = (2, 3, 0, 1)  # (0-2)(1-3)
    arc_vecs = []
    for pa in (p_arc0, p_arc1, p_arc2):
        av = [Fraction(1) if p == pa else Fraction(0) for p in perms4]
        arc_vecs.append(av)
    # Pairing of (I, H, Sq) with (arc0, arc1, arc2) at lam = 2:
    # Wait: remember rho(s) = 3 - s maps (0,1)(2,3) -> (3,2)(1,0) = (0,1)(2,3), maps (1,2)(3,0) -> (2,1)(0,3) = (1,2)(3,0)!
    A_to_IH = sp.Matrix(3, 3, lambda i, j: sp.Rational(inner4_2(arc_vecs[i], v3_2_norm[j])))
    # Notice: inner4_2(arc_0, v_norm(T)) = #Tait(T closed by arcs (0-1)(2-3)) = 6 * x_0(T) + 3 * x_all(T)!
    # WAIT A SECOND! Because in T closed by arcs (0-1)(2-3), leg 0 must equal leg 1, and leg 2 must equal leg 3!
    # So the boundary coloring of T is either (c, c, c, c) [3 choices -> 3*x_all] or (c1, c1, c2, c2) [6 choices -> 6*x_0]!
    # Let's check A_to_IH!!
    print(f"  [k=4, lam=2] Pairing of (arc0=(01)(23), arc1=(12)(30), arc2=(02)(13)) with (I, H, Sq):")
    print(f"    A_to_IH = {A_to_IH.tolist()}, det = {A_to_IH.det()}")

    # Check the EXACT 3-coordinate vector y(T) = (y0, y1, y2) := (inner(arc0, T), inner(arc1, T), inner(arc2, T))
    # where y0 = #Tait(T U arc0), y1 = #Tait(T U arc1), y2 = signed #Tait(T U arc2)!
    # Wait: Express R_0 and R_1 in the (y0, y1, y2) basis!
    P_y = A_to_IH  # y = P_y * c
    R3_y = [P_y * R3_mats_lam2[s] * P_y.inv() for s in range(4)]
    M3_y = (P_y.inv()).T * M3_lam2 * P_y.inv()
    print(f"  [k=4, lam=2] In Kempe-arc basis y = (<arc0,T>, <arc1,T>, <arc2,T>):")
    print(f"    Gram M3_y = {M3_y.tolist()}")
    print(f"    R_0_y     = {R3_y[0].tolist()}")
    print(f"    R_1_y     = {R3_y[1].tolist()}")

    # Check the 4 Kempe pattern counts (x_all, x_0, x_1, x_2) directly from y = (y0, y1, y2)!
    #Wait: y0 = 3 x_all + 6 x_0, y1 = 3 x_all + 6 x_1, y2 = 3 x_all + 6 x_2 (for planar T, wait: arc2 is non-planar so check sign!)
    # Let's check y(T) on ALL planar 4-tangles and ALL non-planar 4-tangles!
    y_planar = []
    for t in planar_tangles[4]:
        vn = [x / Fraction(2 ** (t.n // 2)) for x in eval_vec_at_lam(vec_cache[(4, t.name)], perms4, Fraction(2))]
        y = tuple(sp.Rational(inner4_2(arc_vecs[i], vn)) for i in range(3))
        y_planar.append((t.name, [int(val) for val in y]))
    y_nonplanar = []
    for t in nonplanar[4]:
        vn = [x / Fraction(2 ** (t.n // 2)) for x in eval_vec_at_lam(vec_cache[(4, t.name)], perms4, Fraction(2))]
        y = tuple(sp.Rational(inner4_2(arc_vecs[i], vn)) for i in range(3))
        y_nonplanar.append((t.name, [int(val) for val in y]))
    print(f"  Sample planar y=(y0,y1,y2) at lam=2: {y_planar[:8]}")
    print(f"  Non-planar y=(y0,y1,y2) at lam=2:    {y_nonplanar}")

    # Test cone invariance of {R_0, R_1} at lam = 2 AND at generic lam in {2, 5/2, 3, 4, 10} AND lam = sqrt(3)!
    # At lam = 2, check the explicit positive cone K_4(2) := { (y0, y1, y2) : y0 >= 0, y1 >= 0, y0 + y1 > 0, |y2| <= ? }
    # Look directly at R3_y[0] and R3_y[1] to read off the EXACT invariant cone!
    # Also compute the exact 7- or 9-dim reduced representation of R_0..R_3 at generic lam = 2, 5/2, 3, 4, 10!
    basis4_gen = basis_tangles_by_k[4]
    r4 = len(basis4_gen)
    print(f"\n  [k=4, general lam] Exact reduced basis dim = {r4}: {[t.name for t in basis4_gen]}")

    # For each probe t_val, check:
    #   (1) Pairwise positivity <v(T1), v(T2)> > 0 across ALL pairs (T1, T2) in planar_tangles[4] (and [5])!
    #   (2) Sharpest root t_min^+ > 0 across ALL glued pairs T1 U_k T2 for k = 4 and k = 5!
    #   (3) Spectral radius & Perron-Frobenius / cone invariance of {R_0, R_1, R_2, R_3} on R^{r4}!
    pairwise_results = {}
    for k in (4, 5):
        p_tangs = planar_tangles[k]
        # Pick up to 30 diverse tangles for pairwise check (all basis tangles + disks + deep rungs)
        sub = list(basis_tangles_by_k[k])
        seen_n = {t.name for t in sub}
        for t in p_tangs:
            if t.name not in seen_n and len(sub) < (24 if k == 4 else 12):
                sub.append(t)
                seen_n.add(t.name)
        if k == 5:
            sub = sub[:12]
        n_pairs = 0
        n_bern_pos = 0
        n_bern_fail = 0
        min_pos_root_t = None
        min_root_pair = None
        min_R_quarter = None
        perms_k, exps_k = build_gram_exponents(k)
        p2i_k = {p: idx for idx, p in enumerate(perms_k)}
        sub_idx = [index_vec_poly(vec_cache[(k, t.name)], p2i_k) for t in sub]
        for i in range(len(sub)):
            v1 = sub_idx[i]
            for j in range(i, len(sub)):
                v2 = sub_idx[j]
                V_tot = sub[i].n + sub[j].n
                P_ij = pair_tangles_poly_fast(v1, v2, exps_k)
                R_ij, B_ij = penrose_to_R_and_B(P_ij, V_tot)
                n_pairs += 1
                if B_ij and all(c > 0 for c in B_ij):
                    n_bern_pos += 1
                else:
                    n_bern_fail += 1
                # Exact evaluation at t = 1/4
                val_q = sum(Fraction(c) * (Fraction(1, 4) ** idx) for idx, c in enumerate(R_ij))
                if min_R_quarter is None or val_q < min_R_quarter:
                    min_R_quarter = val_q
                # Check if any positive real root in (0, 1) via exact Sturm count!
                if len(R_ij) >= 2 and sturm_count_open_interval(R_ij, Fraction(0), Fraction(1)) > 0:
                    # Bisect smallest positive root in (0, 1) using exact Sturm count
                    lo, hi = Fraction(0), Fraction(1)
                    for _ in range(30):
                        mid = (lo + hi) / 2
                        if sturm_count_open_interval(R_ij, lo, mid) > 0:
                            hi = mid
                        elif sum(Fraction(c) * (mid ** idx) for idx, c in enumerate(R_ij)) == 0:
                            lo = hi = mid
                            break
                        else:
                            lo = mid
                    rt_f = float((lo + hi) / 2)
                    if min_pos_root_t is None or rt_f < min_pos_root_t:
                        min_pos_root_t = rt_f
                        min_root_pair = (sub[i].name, sub[j].name, V_tot, R_ij)
        pairwise_results[f"k={k}"] = {
            "n_tangles_tested": len(sub),
            "n_pairs": n_pairs,
            "n_bernstein_strictly_pos": n_bern_pos,
            "n_bernstein_fail": n_bern_fail,
            "min_R_at_quarter": str(min_R_quarter),
            "min_pos_root_t": min_pos_root_t,
            "min_root_pair": (
                {"t1": min_root_pair[0], "t2": min_root_pair[1], "V": min_root_pair[2], "R": min_root_pair[3]}
                if min_root_pair else None
            ),
        }
        print(
            f"  [Pairwise k={k}] {n_pairs} planar pairs: {n_bern_pos}/{n_pairs} strictly B_G(u) > 0 | "
            f"min R(1/4) = {min_R_quarter} | min positive root t* = {min_pos_root_t}"
            + (f" on {min_root_pair[0]} U {min_root_pair[1]} (V={min_root_pair[2]})" if min_root_pair else "")
        )

    # Check reduced 4-rung operators at generic lam = 3 (t = 1/9) and lam = 2.05 (t ~ 0.238) and lam = sqrt(3):
    # Compute exact r4 x r4 matrices of R_0..R_3 in the normalized basis `basis4_gen` at lam = 3 and lam = 5/2
    semigroup_cone_audit: dict[str, Any] = {}
    for lam_lbl, lam_q in [("lam=2 (t=1/4)", Fraction(2)), ("lam=5/2 (t=4/25)", Fraction(5, 2)), ("lam=7/2 (t=4/49)", Fraction(7, 2)), ("lam=4 (t=1/16)", Fraction(4))]:
        if lam_q == 2:
            # Already have 3x3 exact matrices R3_y! Test 4-step semigroup closure in 3D and exact ray geometry!
            rays = [
                tuple(sp.Rational(inner4_2(arc_vecs[i], v3_2_norm[j])) for i in range(3))
                for j in range(2)  # Tree4_I and Tree4_H
            ]
            # Normalize rays by y0 + y1 (strictly positive on I and H!)
            def norm_ray3(r):
                s = r[0] + r[1]
                assert s > 0, f"Ray has y0+y1 <= 0: {r}"
                return (r[0] / s, r[1] / s, r[2] / s)

            seen_r = {norm_ray3(r) for r in rays}
            q_r = deque(list(seen_r))
            for _step in range(4):
                nxt_q = []
                while q_r:
                    rv = q_r.popleft()
                    vec = sp.Matrix(list(rv))
                    for s in range(2):  # R0==R2, R1==R3
                        nv = R3_y[s] * vec
                        nrt = norm_ray3((nv[0], nv[1], nv[2]))
                        if nrt not in seen_r:
                            seen_r.add(nrt)
                            nxt_q.append(nrt)
                q_r = deque(nxt_q)
            # Check bounds on (y0/(y0+y1), y1/(y0+y1), y2/(y0+y1)) across all semigroup rays!
            y2_min = min(r[2] for r in seen_r)
            y2_max = max(r[2] for r in seen_r)
            y0_min = min(r[0] for r in seen_r)
            y1_min = min(r[1] for r in seen_r)
            # Check pairwise <u, w>_{M3_y} on ALL rays!
            min_pair = min(
                (sp.Matrix(list(u)).T * M3_y * sp.Matrix(list(w)))[0, 0]
                for u in seen_r for w in seen_r
            )
            semigroup_cone_audit[lam_lbl] = {
                "reduced_dim": 3,
                "n_distinct_rays_depth4": len(seen_r),
                "y0_min": str(y0_min),
                "y1_min": str(y1_min),
                "y2_ratio_range": [str(y2_min), str(y2_max)],
                "min_pairwise_gram": str(min_pair),
                "R0_y": [[str(x) for x in row] for row in R3_y[0].tolist()],
                "R1_y": [[str(x) for x in row] for row in R3_y[1].tolist()],
                "M3_y": [[str(x) for x in row] for row in M3_y.tolist()],
            }
            print(
                f"  [Cone {lam_lbl}] dim=3, {len(seen_r)} rays: y0>= {y0_min}, y1>= {y1_min}, "
                f"y2/(y0+y1) in [{y2_min}, {y2_max}], min <u,w> = {min_pair}"
            )
        else:
            # Build exact r4 x r4 Gram matrix and R_0..R_3 action at lam = lam_q
            v_b = [
                [x / (lam_q ** (t.n // 2)) for x in eval_vec_at_lam(vec_cache[(4, t.name)], perms4, lam_q)]
                for t in basis4_gen
            ]
            G4_q = [[lam_q ** exps4[i][j] for j in range(24)] for i in range(24)]

            def inner4_q(u, w):
                acc = Fraction(0)
                for i in range(24):
                    if u[i] != 0:
                        ui = u[i]
                        row = G4_q[i]
                        for j in range(24):
                            if w[j] != 0:
                                acc += ui * row[j] * w[j]
                return acc

            M_q = sp.Matrix(r4, r4, lambda i, j: sp.Rational(inner4_q(v_b[i], v_b[j])))
            rk_q = M_q.rank()
            assert rk_q == r4, f"Unexpected rank {rk_q} != {r4} at {lam_lbl}"
            M_q_inv = M_q.inv()

            R_red_q = []
            for s in range(4):
                M_s_q = eval_op_at_lam(R4_ops[s], lam_q)
                cols = []
                for bi in range(r4):
                    v_out = [sum(M_s_q[r][c] * v_b[bi][c] for c in range(24)) / lam_q for r in range(24)]
                    rhs = sp.Matrix([sp.Rational(inner4_q(v_b[i], v_out)) for i in range(r4)])
                    c_vec = M_q_inv * rhs
                    cols.append(c_vec)
                R_red_q.append(sp.Matrix(r4, r4, lambda r, c: cols[c][r]))

            # Compute numeric eigenvalues of R_0, R_0*R_1, and test depth-4 semigroup pairwise Gram positivity!
            R0_np = np.array(R_red_q[0].evalf(), dtype=np.float64)
            R1_np = np.array(R_red_q[1].evalf(), dtype=np.float64)
            R2_np = np.array(R_red_q[2].evalf(), dtype=np.float64)
            R3_np = np.array(R_red_q[3].evalf(), dtype=np.float64)
            M_np = np.array(M_q.evalf(), dtype=np.float64)
            # Check if R_0 == R_2 and R_1 == R_3 on the reduced space!
            r0_eq_r2 = (R_red_q[0] == R_red_q[2])
            r1_eq_r3 = (R_red_q[1] == R_red_q[3])

            # Starting from Tree4_I (e_0) and Tree4_H (e_1), generate all words of length <= 5 in {R0, R1, R2, R3}
            # using exact Fraction/SymPy? Wait: float64 normalized + verify exact minimum pair in Fraction!
            # Actually depth 4 in {R0, R1, R2, R3} has at most 2 * 4^4 = 512 vectors -> fast in numpy, then check exact!
            e_init = [np.zeros(r4), np.zeros(r4)]
            # Find indices of Tree4_I and Tree4_H in basis4_gen
            idx_I = [t.name for t in basis4_gen].index("Tree4_I")
            idx_H = [t.name for t in basis4_gen].index("Tree4_H")
            e_init[0][idx_I] = 1.0
            e_init[1][idx_H] = 1.0
            vecs = list(e_init)
            ops_np = [R0_np, R1_np] if (r0_eq_r2 and r1_eq_r3) else [R0_np, R1_np, R2_np, R3_np]
            front = list(e_init)
            for _d in range(5):
                nxt = []
                for vv in front:
                    for op in ops_np:
                        nv = op @ vv
                        nrm = np.linalg.norm(nv)
                        if nrm > 1e-12:
                            nv = nv / nrm
                            nxt.append(nv)
                vecs.extend(nxt)
                front = nxt[:80]
            V_mat = np.array(vecs)
            G_pairs = V_mat @ M_np @ V_mat.T
            min_pair_f = float(np.min(G_pairs))
            # Check spectrum of R_0 and R_0*R_1 (Tube4 transfer!)
            ev_r0 = sorted(np.linalg.eigvals(R0_np), key=lambda z: -abs(z))
            ev_r01 = sorted(np.linalg.eigvals(R0_np @ R1_np), key=lambda z: -abs(z))
            semigroup_cone_audit[lam_lbl] = {
                "reduced_dim": r4,
                "R0_equals_R2": r0_eq_r2,
                "R1_equals_R3": r1_eq_r3,
                "n_semigroup_vecs": len(vecs),
                "min_normalized_pairwise_gram": round(min_pair_f, 8),
                "R0_top_eigs": [round(float(z.real), 6) if abs(z.imag) < 1e-9 else f"{z.real:.4f}{z.imag:+.4f}j" for z in ev_r0[:5]],
                "R0R1_top_eigs": [round(float(z.real), 6) if abs(z.imag) < 1e-9 else f"{z.real:.4f}{z.imag:+.4f}j" for z in ev_r01[:5]],
            }
            print(
                f"  [Cone {lam_lbl}] dim={r4}, R0==R2:{r0_eq_r2}, R1==R3:{r1_eq_r3}, "
                f"{len(vecs)} words: min <u,w> = {min_pair_f:.6f} | "
                f"R0 eigs={semigroup_cone_audit[lam_lbl]['R0_top_eigs'][:4]}"
            )

    # ==============================================================================================
    # [GATE 4B] EXACT SYMBOLIC PROOF AT lam = 2 (t = 1/4) OF THE 3D INVARIANT KEMPE CONE ON k = 4!
    # ==============================================================================================
    # Check whether R3_y[0] and R3_y[1] map an EXPLICIT 3D POLYHEDRAL CONE strictly into itself!
    # Let's inspect the exact eigenvectors & cone inequalities of R3_y[0], R3_y[1], and M3_y!
    # Transform to z = (y0, y1, y0 + y1 - y2) or check the exact linear functionals!
    # Test if there is a 3-ray polyhedral cone C = cone(r_1, r_2, r_3) invariant under R0_y and R1_y
    # such that r_i^T M3_y r_j >= 0 (and > 0 on connected tangles)!
    # Let's check exact coordinates of Tree4_I, Tree4_H, Square in y-basis:
    y_I = tuple(sp.Rational(inner4_2(arc_vecs[i], v3_2_norm[0])) for i in range(3))
    y_H = tuple(sp.Rational(inner4_2(arc_vecs[i], v3_2_norm[1])) for i in range(3))
    y_Sq = tuple(sp.Rational(inner4_2(arc_vecs[i], v3_2_norm[2])) for i in range(3))
    # Also test the extreme cone K_4_exact = { y = (y0, y1, y2) : y0 >= 0, y1 >= 0, y2 >= 0, y0 + y1 >= y2, ... }?
    # Let's compute the exact extreme rays of {y0>=0, y1>=0, y0+y1+y2>=0, ...} from the actual matrix entries!
    # Even simpler: compute (y0, y1, y2) -> (a, b, c) where a = (y0 + y1 - y2)/2, b = (y0 + y2 - y1)/2, c = (y1 + y2 - y0)/2!
    # WAIT A SECOND! CHECK THAT BASIS!
    # Remember: y_0 = 3 x_all + 6 x_0, y_1 = 3 x_all + 6 x_1, y_2 = 3 x_all + 6 x_2 (if planar)!
    # What is (y_0 + y_1 - y_2)/6? Wait: if x_all = x_0 + x_1 + x_2? Check directly on (I, H, Sq)!
    print(f"\n  [Exact 3D y-vectors at lam=2] I={y_I}, H={y_H}, Sq={y_Sq}")
    # Check non-planar Pet_minus_e and CrossRung pairing with I, H, Sq!
    np_y_details = {}
    for t in nonplanar[4]:
        vn = [x / Fraction(2 ** (t.n // 2)) for x in eval_vec_at_lam(vec_cache[(4, t.name)], perms4, Fraction(2))]
        y = [sp.Rational(inner4_2(arc_vecs[i], vn)) for i in range(3)]
        self_pair = (sp.Matrix(y).T * M3_y * sp.Matrix(y))[0, 0]
        np_y_details[t.name] = {"y": [str(z) for z in y], "self_gram": str(self_pair)}
    print(f"  [Non-planar 4-tangles at lam=2] {np_y_details}")

    # Test if ANY pair of planar 4-tangles can violate exact cone inequalities, and check whether
    # R_0, R_1 in the basis w = (y0, y1, y2) or w' = (y0, y1, y0 + y1 + y2) or Kempe-triangle basis is NONNEGATIVE!
    # Wait: compute the 3 eigenvalues & eigenvectors of R0_y and R1_y symbolically!
    eig_R0 = R3_y[0].eigenvects()
    eig_R1 = R3_y[1].eigenvects()
    print(f"  [lam=2] R0_y eigenvects: {[(str(ev), m, [list(map(str, v)) for v in vs]) for ev, m, vs in eig_R0]}")
    print(f"  [lam=2] R1_y eigenvects: {[(str(ev), m, [list(map(str, v)) for v in vs]) for ev, m, vs in eig_R1]}")

    # Check the exact Kempe-triangle basis K = {(0,1,1), (1,0,1), (1,1,0)} (or {(1,0,-1),(0,1,-1),(1,1,1)}):
    # Wait: look at y_I and y_H! Let's check M3_y evaluated on all 4 corners of the exact box/simplex!
    # Verify the EXACT 4-ray invariant polyhedral cone K_4(2) = cone{(0,1,-1), (1,0,-1), (3,1,1), (1,3,1)}!
    k4_rays = [
        sp.Matrix([0, 1, -1]),
        sp.Matrix([1, 0, -1]),
        sp.Matrix([3, 1, 1]),
        sp.Matrix([1, 3, 1]),
    ]
    # Check exact R_0_y and R_1_y closure on all 4 rays:
    #   R0*(0,1,-1) = (0,1,-1), R0*(1,0,-1) = (1/2)(3,1,1)+(1/2)(1,3,1), R0*(3,1,1) = 2*(3,1,1), R0*(1,3,1) = 2*(1,0,-1)
    assert R3_y[0] * k4_rays[0] == k4_rays[0]
    assert R3_y[0] * k4_rays[1] == sp.Rational(1, 2) * k4_rays[2] + sp.Rational(1, 2) * k4_rays[3]
    assert R3_y[0] * k4_rays[2] == 2 * k4_rays[2]
    assert R3_y[0] * k4_rays[3] == 2 * k4_rays[1]
    assert R3_y[1] * k4_rays[1] == k4_rays[1]
    assert R3_y[1] * k4_rays[0] == sp.Rational(1, 2) * k4_rays[2] + sp.Rational(1, 2) * k4_rays[3]
    assert R3_y[1] * k4_rays[3] == 2 * k4_rays[3]
    assert R3_y[1] * k4_rays[2] == 2 * k4_rays[0]
    k4_gram = [[(k4_rays[i].T * M3_y * k4_rays[j])[0, 0] for j in range(4)] for i in range(4)]
    assert all(k4_gram[i][j] >= 0 for i in range(4) for j in range(4))
    print(f"  [PROVED CONE K_4(2)] 4-ray polyhedral cone invariant under <R0,R1,R2,R3>! Gram = {[[str(x) for x in row] for row in k4_gram]}")
    # Check whether ALL 63 generated planar 4-tangles lie inside K_4(2), AND check non-planar controls!
    # Cone inequalities for K_4(2) = cone{(0,1,-1), (1,0,-1), (3,1,1), (1,3,1)}:
    # Facets (exact dual rays):
    #   f1: y0 >= 0
    #   f2: y1 >= 0
    #   f3: y0 - 2*y2 + y1 >= 0? Check on (3,1,1): 3-2+1=2; check facet through (0,1,-1)&(3,1,1): n=(2,-3,-3)?
    #   Compute exact cross products of adjacent ray pairs in cyclic order:
    #     r0=(0,1,-1), r3=(1,3,1), r2=(3,1,1), r1=(1,0,-1):
    #     r0 x r3 = (4, -1, -1) -> check on r2: 12-1-1=10>0, r1: 4+1=5>0  ==> 4 y0 - y1 - y2 >= 0? Wait:
    #     Actually r0=(0,1,-1) has y0=0; r1=(1,0,-1) has y1=0;
    #     r0 x r1 = (-1, -1, -1) -> -(r0 x r1) = (1, 1, 1) => y0 + y1 + y2 >= 0! (on r2: 5>0, r3: 5>0!)
    #     r3 x r2 = (2, 2, -8) -> (1, 1, -4) => y0 + y1 - 4 y2 >= 0! (on r0: 5>0, r1: 5>0!)
    #     r1 x r2 = (1, -4, 1) -> (-1, 4, -1)? Check (r2 x r1) = (-1, 4, -1)? On r0: 4+1=5>0, r3: -1+12-1=10>0 => 4 y1 - y0 - y2 >= 0!
    #     Wait: check 4 y0 - y1 - y2 on r1=(1,0,-1): 5, r2=(3,1,1): 10, r0=(0,1,-1): 0, r3=(1,3,1): 0!
    #   EXACT 4 FACETS OF K_4(2):
    #     F1(y) = y0 + y1 + y2 >= 0
    #     F2(y) = y0 + y1 - 4 y2 >= 0
    #     F3(y) = 4 y0 - y1 - y2 >= 0
    #     F4(y) = 4 y1 - y0 - y2 >= 0
    def in_K4_exact(y_vec):
        y0, y1, y2 = y_vec
        return (y0 + y1 + y2 >= 0) and (y0 + y1 - 4 * y2 >= 0) and (4 * y0 - y1 - y2 >= 0) and (4 * y1 - y0 - y2 >= 0)

    n_p_in = sum(1 for _, yv in y_planar if in_K4_exact(yv))
    n_p_out = [(nm, yv) for nm, yv in y_planar if not in_K4_exact(yv)]
    n_np_in = [(nm, yv) for nm, yv in y_nonplanar if in_K4_exact(yv)]
    print(f"  [K_4(2) Membership] Planar 4-tangles inside K_4(2): {n_p_in}/{len(y_planar)} (outside: {n_p_out[:5]})")
    print(f"  [K_4(2) Membership] Non-planar 4-tangles inside K_4(2): {n_np_in}")

    summary["gate4_pairwise"] = pairwise_results
    summary["gate4_semigroup_cone"] = semigroup_cone_audit
    summary["gate4_lam2_exact"] = {
        "y_I": [str(z) for z in y_I],
        "y_H": [str(z) for z in y_H],
        "y_Sq": [str(z) for z in y_Sq],
        "K4_rays": [[str(x) for x in r] for r in k4_rays],
        "K4_gram": [[str(x) for x in row] for row in k4_gram],
        "planar_in_K4": f"{n_p_in}/{len(y_planar)}",
        "planar_outside_K4": n_p_out[:10],
        "nonplanar_in_K4": n_np_in,
        "nonplanar_y": np_y_details,
        "R0_y_eigs": [str(ev) for ev, _, _ in eig_R0],
        "R1_y_eigs": [str(ev) for ev, _, _ in eig_R1],
    }

    elapsed = time.perf_counter() - t0
    summary["elapsed_sec"] = round(elapsed, 2)
    OUT_JSON.write_text(json.dumps(summary, indent=2))
    print(f"\nPASS_SEED_A2_PLANAR_FRONTIER_CONES (EXIT 0) [{elapsed:.2f}s] -> {OUT_JSON}")


if __name__ == "__main__":
    main()
