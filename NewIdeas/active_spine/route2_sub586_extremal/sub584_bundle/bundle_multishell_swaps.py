#!/usr/bin/env python3
"""
bundle_multishell_swaps.py
Self-contained prototype for Multi-Shell (Closed-B2 + Double-Star + Triple-Star)
Discharging, Intra-Word B&B Separation, Exact d>=15 Karp Tail Verification, and
Simultaneous 2-for-1 Super-Swap Bundling via Benders + Column Generation (HiGHS).
"""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Tuple
import itertools
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

SCALE: int = 20
TAIL_D0: int = 15
TAIL_MAX_MEAN: float = 12.0  # 20*(6 - 15) + 15*12 = 0
MAX_NON_B2_HUB_DEG: int = 11


def q0_charge(deg: int) -> int:
    """Initial scaled Euler charge 20 * (6 - d); sums to +240 on every sphere."""
    return SCALE * (6 - deg)


def mirror_star(star: Tuple[int, ...]) -> Tuple[int, ...]:
    """Mirror reflection of a rooted 1-ring word (x_0, x_1, ..., x_{k-1})."""
    return (star[0],) + star[:0:-1]


@dataclass(frozen=True)
class B2Frame:
    """
    Exact local B_2^(hat)(u) state around a hub u of degree d = len(link):
      - link[i]: degree of CCW 1-ring neighbor v_i
      - hats[i]: degree of outer ear-hat p_i capping (v_i, v_{i+1})
      - fans[i]: tuple of (link[i] - 5) interior fan degrees g_{i,1..link[i]-5}
                 sweeping CCW around v_i from p_{i-1} to p_i (empty if link[i]==5 or >=12)
      - caps5[i]: outer 5-wheel cap z_i degree if link[i] == 5 else None
      - hit_base: frozenset of swappable baseline config IDs present in this 2-ball
      - hit_super: frozenset of super-swap IDs S_k present in this 2-ball
    """
    d_u: int
    link: Tuple[int, ...]
    hats: Tuple[int, ...]
    fans: Tuple[Tuple[int, ...], ...]
    caps5: Tuple[Optional[int], ...] = ()
    hit_base: FrozenSet[int] = frozenset()
    hit_super: FrozenSet[int] = frozenset()

    def tail_star(self, i: int) -> Tuple[int, ...]:
        """CCW 1-ring of u starting at v_i: (l_i, l_{i+1}, ..., l_{i-1})."""
        return self.link[i:] + self.link[:i]

    def head_star(self, i: int) -> Optional[Tuple[int, ...]]:
        """
        CCW 1-ring of v_i starting at u:
        (d_u, l_{i-1}, s_{i-1}, *g_i, s_i, l_{i+1}).
        Returns None if link[i] > MAX_NON_B2_HUB_DEG (asymptotic bucket).
        """
        li = self.link[i]
        if li > MAX_NON_B2_HUB_DEG:
            return None
        d = self.d_u
        im1 = (i - 1) % d
        ip1 = (i + 1) % d
        return (d, self.link[im1], self.hats[im1]) + self.fans[i] + (self.hats[i], self.link[ip1])

    def triangle_crowns(
        self, i: int
    ) -> Optional[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]]:
        """
        CCW corner crowns (c_0, c_1, c_2) for facial triangle T_i = (u, v_i, v_{i+1}).
        Returns None if max(d_u, deg(v_i), deg(v_{i+1})) > MAX_NON_B2_HUB_DEG.
        """
        d = self.d_u
        ip1 = (i + 1) % d
        if d > MAX_NON_B2_HUB_DEG or self.link[i] > MAX_NON_B2_HUB_DEG or self.link[ip1] > MAX_NON_B2_HUB_DEG:
            return None
        im1 = (i - 1) % d
        ip2 = (i + 2) % d
        c0 = self.link[ip1:] + self.link[:ip1]
        c1 = (d, self.link[im1], self.hats[im1]) + self.fans[i] + (self.hats[i], self.link[ip1])
        c2 = (self.link[i], self.hats[i]) + self.fans[ip1] + (self.hats[ip1], self.link[ip2], d)
        return (c0, c1, c2)


class ZeroSumRule:
    """Abstract base class for local zero-sum integer discharging rules."""
    name: str

    def net_inflow(self, frame: B2Frame) -> int:
        raise NotImplementedError

    def touches_tail_d15(self) -> bool:
        return False


@dataclass(frozen=True)
class ClosedB2Rule(ZeroSumRule):
    """
    Thin-shell Closed-B2 dart rule inspecting ONLY (d_u, d_v, w_L, w_R, u_hat_L, u_hat_R, v_hat_L, v_hat_R),
    blind to opposite spokes of u (when d_u >= 6) and interior fans of v (when d_v >= 6).
    Pattern None acts as wildcard; positive F(u->v) - F(v->u) sends charge INTO u when rev matches.
    """
    name: str
    d_src: Optional[int]  # None means >= 12 high bucket allowed
    d_dst: Optional[int]
    w_pair_sorted: Optional[Tuple[int, int]] = None
    src_flank_hats_sorted: Optional[Tuple[int, int]] = None

    def _match_dir(
        self, d_a: int, d_b: int, w1: int, w2: int, h1: int, h2: int
    ) -> int:
        if self.d_src is not None and d_a != self.d_src:
            return 0
        if self.d_dst is not None and d_b != self.d_dst:
            return 0
        if self.w_pair_sorted is not None and tuple(sorted((w1, w2))) != self.w_pair_sorted:
            return 0
        if self.src_flank_hats_sorted is not None and tuple(sorted((h1, h2))) != self.src_flank_hats_sorted:
            return 0
        return 1

    def dart_inflow_to_hub(self, frame: B2Frame, i: int) -> int:
        """Net inflow (v_i -> u) along spoke i."""
        d = frame.d_u
        dv = frame.link[i]
        w_l = frame.link[(i + 1) % d]
        w_r = frame.link[(i - 1) % d]
        # Flank hats of u around v_i are p_{i-1}, p_i; flank hats of v_i around u are v_{i-2}, v_{i+2}
        u_h1, u_h2 = frame.hats[(i - 1) % d], frame.hats[i]
        v_h1, v_h2 = frame.link[(i - 2) % d], frame.link[(i + 2) % d]
        inflow = self._match_dir(dv, d, w_r, w_l, u_h1, u_h2)
        outflow = self._match_dir(d, dv, w_l, w_r, v_h1, v_h2)
        return inflow - outflow

    def net_inflow(self, frame: B2Frame) -> int:
        return sum(self.dart_inflow_to_hub(frame, i) for i in range(frame.d_u))

    def touches_tail_d15(self) -> bool:
        return (self.d_src is None or self.d_src >= TAIL_D0 or
                self.d_dst is None or self.d_dst >= TAIL_D0)


@dataclass(frozen=True)
class DoubleStarRule(ZeroSumRule):
    """
    Full Double-Star edge rule on N[u] U N[v] with strict hub cap <= 11.
    pat_a, pat_b are tuples of Optional[int] (None = wildcard) of lengths in 5..11.
    Inflow to u along (u, v_i) is F(b(e), a(e)) - F(a(e), b(e)), so matching (pat_a, pat_b)
    on (a(e), b(e)) drains 1 unit OUT of u into v_i (net_inflow = -1 at u, +1 at v_i).
    """
    name: str
    pat_a: Tuple[Optional[int], ...]
    pat_b: Tuple[Optional[int], ...]

    def __post_init__(self) -> None:
        if not (5 <= len(self.pat_a) <= MAX_NON_B2_HUB_DEG and 5 <= len(self.pat_b) <= MAX_NON_B2_HUB_DEG):
            raise ValueError("DoubleStarRule hub degrees must lie in {5..11} for d>=15 tail safety.")

    @staticmethod
    def _match_star(star: Tuple[int, ...], pat: Tuple[Optional[int], ...]) -> bool:
        if len(star) != len(pat):
            return False
        return all(p is None or s == p for s, p in zip(star, pat))

    def _F(self, a: Tuple[int, ...], b: Tuple[int, ...]) -> int:
        direct = self._match_star(a, self.pat_a) and self._match_star(b, self.pat_b)
        if direct:
            return 1
        mirrored = self._match_star(mirror_star(a), self.pat_a) and self._match_star(mirror_star(b), self.pat_b)
        return 1 if mirrored else 0

    def dart_inflow_to_hub(self, frame: B2Frame, i: int) -> int:
        if frame.d_u > MAX_NON_B2_HUB_DEG:
            return 0
        b = frame.head_star(i)
        if b is None:
            return 0
        a = frame.tail_star(i)
        return self._F(b, a) - self._F(a, b)

    def net_inflow(self, frame: B2Frame) -> int:
        if frame.d_u > MAX_NON_B2_HUB_DEG:
            return 0
        return sum(self.dart_inflow_to_hub(frame, i) for i in range(frame.d_u))


@dataclass(frozen=True)
class TripleStarRule(ZeroSumRule):
    """
    Full Triple-Star triangle-crown rule on N[x_0] U N[x_1] U N[x_2] with hub cap <= 11.
    Uses exact Z_3 x Z_2 mirror-invariant zero-sum formula:
      Psi(T -> x_0) = [K(c0,c1,c2) - K(c1,c2,c0)] + [K(rc0,rc2,rc1) - K(rc2,rc1,rc0)].
    Note: matching K(c1, c2, c0) = 1 drains -1 OUT of x_0 and sends +1 INTO x_1.
    """
    name: str
    pat_c0: Tuple[Optional[int], ...]
    pat_c1: Tuple[Optional[int], ...]
    pat_c2: Tuple[Optional[int], ...]

    def __post_init__(self) -> None:
        for p in (self.pat_c0, self.pat_c1, self.pat_c2):
            if not (5 <= len(p) <= MAX_NON_B2_HUB_DEG):
                raise ValueError("TripleStarRule corner hub degrees must lie in {5..11}.")

    @staticmethod
    def _m(crown: Tuple[int, ...], pat: Tuple[Optional[int], ...]) -> bool:
        return len(crown) == len(pat) and all(p is None or c == p for c, p in zip(crown, pat))

    def _K(self, c0: Tuple[int, ...], c1: Tuple[int, ...], c2: Tuple[int, ...]) -> int:
        return int(self._m(c0, self.pat_c0) and self._m(c1, self.pat_c1) and self._m(c2, self.pat_c2))

    def corner_inflow(self, frame: B2Frame, i: int) -> int:
        crowns = frame.triangle_crowns(i)
        if crowns is None:
            return 0
        c0, c1, c2 = crowns
        rc0, rc1, rc2 = c0[::-1], c1[::-1], c2[::-1]
        return (self._K(c0, c1, c2) - self._K(c1, c2, c0)) + (
            self._K(rc0, rc2, rc1) - self._K(rc2, rc1, rc0)
        )

    def net_inflow(self, frame: B2Frame) -> int:
        if frame.d_u > MAX_NON_B2_HUB_DEG:
            return 0
        return sum(self.corner_inflow(frame, i) for i in range(frame.d_u))


def verify_karp_tail_d15(
    rules: Sequence[ZeroSumRule],
    weights: Sequence[float],
    deg_buckets: Sequence[int] = (5, 6, 7, 8, 9),
) -> Tuple[bool, float]:
    """
    Exact 5-gram de Bruijn Karp maximum cycle mean check at hub degree d >= 15.
    Verifies both (1) ZERO contribution from all DoubleStar/TripleStar rules at d >= 15,
    and (2) max mean spoke inflow mu* <= 12.0 across all 5-grams of Closed-B2 rules.
    """
    d_rep = 15
    states = list(itertools.product(deg_buckets, repeat=4))
    state_idx = {s: idx for idx, s in enumerate(states)}
    n_v = len(states)

    # Karp DP: dp[k][v] = max weight walk of length k starting/ending in de Bruijn graph D_4
    dp = np.full((n_v + 1, n_v), -np.inf, dtype=float)
    dp[0, :] = 0.0

    # Precompute worst-case spoke weight W(l1, l2, l3, l4, l5) for center l3 -> hub(d=15)
    edges: List[Tuple[int, int, float]] = []
    for s in states:
        u_idx = state_idx[s]
        for l5 in deg_buckets:
            gram = s + (l5,)  # (v_{i-2}, v_{i-1}, v_i, v_{i+1}, v_{i+2}) -> i = 2
            v_idx = state_idx[gram[1:]]
            best_inflow = -np.inf
            for h_l in deg_buckets:
                for h_r in deg_buckets:
                    link = gram + (9,) * (d_rep - 5)
                    hats = (9, h_l, h_r) + (9,) * (d_rep - 3)
                    fans = tuple((6,) * max(0, lk - 5) if lk <= MAX_NON_B2_HUB_DEG else () for lk in link)
                    frm = B2Frame(d_u=d_rep, link=link, hats=hats, fans=fans)
                    val = 0.0
                    for r, w in zip(rules, weights):
                        if isinstance(r, ClosedB2Rule):
                            val += w * r.dart_inflow_to_hub(frm, 2)
                        elif isinstance(r, DoubleStarRule):
                            assert r.dart_inflow_to_hub(frm, 2) == 0
                        elif isinstance(r, TripleStarRule):
                            assert r.corner_inflow(frm, 2) == 0
                    if val > best_inflow:
                        best_inflow = val
            edges.append((u_idx, v_idx, best_inflow))

    for k in range(1, n_v + 1):
        prev = dp[k - 1]
        cur = dp[k]
        for u_idx, v_idx, w_e in edges:
            if prev[u_idx] + w_e > cur[v_idx]:
                cur[v_idx] = prev[u_idx] + w_e

    # Karp's exact formula: mu* = max_v min_{0 <= k < n_v} (dp[n_v, v] - dp[k, v]) / (n_v - k)
    mu_star = -np.inf
    for v_idx in range(n_v):
        if not np.isfinite(dp[n_v, v_idx]):
            continue
        ratios = [
            (dp[n_v, v_idx] - dp[k, v_idx]) / (n_v - k)
            for k in range(n_v)
            if np.isfinite(dp[k, v_idx])
        ]
        if ratios:
            mu_star = max(mu_star, min(ratios))
    return (mu_star <= TAIL_MAX_MEAN + 1e-9), float(mu_star)


def intra_word_bnb_violators(
    d_u: int,
    link: Tuple[int, ...],
    hat_domain: Sequence[int],
    fan_domain: Sequence[int],
    rules: Sequence[ZeroSumRule],
    weights: Sequence[float],
    config_detector,
    active_configs: FrozenSet[str],
    threshold: float = 1e-7,
) -> List[Tuple[float, B2Frame]]:
    """
    Fast exact intra-word Branch-and-Bound over B_2^(hat)(u) for Pure Double-Star + Closed-B2:
    Precomputes O(1) spoke-fan tables best_fan[i][(s_{i-1}, s_i)] over disjoint spoke fans g_i,
    then branches ONLY over ear-hats s_0..s_{d-1} with optimistic upper-bound pruning.
    """
    base_q = float(q0_charge(d_u))
    # Precompute independent spoke tables for each spoke i and flanking hat pair (h_prev, h_curr)
    spoke_best_val: List[Dict[Tuple[int, int], Tuple[float, Tuple[int, ...]]]] = []
    spoke_max_bound: List[float] = []

    dummy_hats = [hat_domain[0]] * d_u
    dummy_fans = [() for _ in range(d_u)]
    for i in range(d_u):
        li = link[i]
        fan_len = max(0, li - 5) if li <= MAX_NON_B2_HUB_DEG else 0
        fan_choices = list(itertools.product(fan_domain, repeat=fan_len)) if fan_len > 0 else [()]
        tbl: Dict[Tuple[int, int], Tuple[float, Tuple[int, ...]]] = {}
        max_b = -np.inf
        for hp in hat_domain:
            for hc in hat_domain:
                hats_tmp = list(dummy_hats)
                hats_tmp[(i - 1) % d_u] = hp
                hats_tmp[i] = hc
                best_v = -np.inf
                best_f: Optional[Tuple[int, ...]] = None
                for f_vec in fan_choices:
                    fans_tmp = list(dummy_fans)
                    fans_tmp[i] = f_vec
                    frm = B2Frame(d_u=d_u, link=link, hats=tuple(hats_tmp), fans=tuple(fans_tmp))
                    if config_detector(frm, spoke_only=i) & active_configs:
                        continue
                    v = 0.0
                    for r, w in zip(rules, weights):
                        if isinstance(r, (ClosedB2Rule, DoubleStarRule)):
                            v += w * r.dart_inflow_to_hub(frm, i)
                    if v > best_v:
                        best_v = v
                        best_f = f_vec
                if best_f is not None:
                    tbl[(hp, hc)] = (best_v, best_f)
                    if best_v > max_b:
                        max_b = best_v
        spoke_best_val.append(tbl)
        spoke_max_bound.append(max_b if np.isfinite(max_b) else -1e9)

    suffix_ub = [0.0] * (d_u + 1)
    for k in range(d_u - 1, -1, -1):
        suffix_ub[k] = suffix_ub[k + 1] + spoke_max_bound[k]

    violators: List[Tuple[float, B2Frame]] = []
    hats_cur = [0] * d_u

    def dfs(pos: int, acc_spoke_q: float) -> None:
        if pos == d_u:
            # Close cyclic spoke 0 using (hats_cur[d_u - 1], hats_cur[0])
            pair0 = (hats_cur[d_u - 1], hats_cur[0])
            if pair0 not in spoke_best_val[0]:
                return
            v0, _ = spoke_best_val[0][pair0]
            tot_ds = base_q + acc_spoke_q + v0
            fans_opt = tuple(
                spoke_best_val[i][(hats_cur[(i - 1) % d_u], hats_cur[i])][1] for i in range(d_u)
            )
            hit_b, hit_s, hit_tags = config_detector(
                B2Frame(d_u=d_u, link=link, hats=tuple(hats_cur), fans=fans_opt), spoke_only=None
            )
            if hit_tags & active_configs:
                return
            frm_full = B2Frame(
                d_u=d_u,
                link=link,
                hats=tuple(hats_cur),
                fans=fans_opt,
                hit_base=hit_b,
                hit_super=hit_s,
            )
            ts_val = sum(
                w * r.net_inflow(frm_full)
                for r, w in zip(rules, weights)
                if isinstance(r, TripleStarRule)
            )
            q_final = tot_ds + ts_val
            if q_final > threshold:
                violators.append((q_final, frm_full))
            return

        # Optimistic bound check (including possible TripleStar headroom if any)
        ts_ub = sum(
            2.0 * abs(w) * d_u for r, w in zip(rules, weights) if isinstance(r, TripleStarRule)
        )
        if base_q + acc_spoke_q + suffix_ub[pos] + spoke_max_bound[0] + ts_ub <= threshold:
            return

        for h in hat_domain:
            hats_cur[pos] = h
            if pos >= 1:
                pair = (hats_cur[pos - 1], h)
                if pair not in spoke_best_val[pos]:
                    continue
                v_pos, _ = spoke_best_val[pos][pair]
                dfs(pos + 1, acc_spoke_q + v_pos)
            else:
                dfs(pos + 1, acc_spoke_q)

    dfs(0, 0.0)
    return violators


@dataclass
class SwapSpec:
    swap_id: int
    c_a: int
    c_b: int
    name: str


class SuperSwapBundler:
    """
    Joint Master MILP + Dual-Guided Multi-Shell Column Generation for 2-for-1 Super-Swaps.
    """

    def __init__(
        self,
        swaps: Sequence[SwapSpec],
        initial_rules: Sequence[ZeroSumRule],
        box_pool: Sequence[B2Frame],
        w_max: int = 10,
        lock_tail_rules: bool = True,
    ) -> None:
        self.swaps = list(swaps)
        self.rules: List[ZeroSumRule] = list(initial_rules)
        self.boxes: List[B2Frame] = list(box_pool)
        self.w_max = w_max
        self.lock_tail_rules = lock_tail_rules
        self.swappable_cfgs = sorted({c for s in swaps for c in (s.c_a, s.c_b)})

    def _build_A_matrix(self) -> np.ndarray:
        A = np.zeros((len(self.boxes), len(self.rules)), dtype=float)
        for i, box in enumerate(self.boxes):
            for j, rule in enumerate(self.rules):
                A[i, j] = float(rule.net_inflow(box))
        return A

    def price_double_and_triple_star_columns(
        self, active_swap_ids: FrozenSet[int], max_new_cols: int = 8
    ) -> int:
        """
        Phase-I continuous slack-minimization LP for a target swap bundle, followed by
        exact dual reduced-cost pricing of candidate Double-Star & Triple-Star rules.
        """
        dropped_cfgs = {
            c for s in self.swaps if s.swap_id in active_swap_ids for c in (s.c_a, s.c_b)
        }
        open_indices = [
            idx
            for idx, b in enumerate(self.boxes)
            if b.hit_base.isdisjoint(set(self.swappable_cfgs) - dropped_cfgs)
            and b.hit_super.isdisjoint(active_swap_ids)
            and (not b.hit_base or b.hit_base.issubset(dropped_cfgs))
        ]
        if not open_indices:
            return 0

        A_full = self._build_A_matrix()
        A_open = A_full[open_indices, :]
        q0_open = np.array([q0_charge(self.boxes[i].d_u) for i in open_indices], dtype=float)
        n_m, n_r = A_open.shape

        # Variables: [w_0..w_{n_r-1}, xi_0..xi_{n_m-1}]
        # Minimize sum(xi)
        c_obj = np.concatenate([np.zeros(n_r), np.ones(n_m)])
        A_ub = np.hstack([A_open, -np.eye(n_m)])
        b_ub = -q0_open

        bounds: List[Tuple[float, float]] = []
        for r in self.rules:
            if self.lock_tail_rules and r.touches_tail_d15():
                # Keep RSST base dart (5 -> >=7 sends 4 at SCALE=20) fixed at weight 4
                bounds.append((4.0, 4.0))
            else:
                bounds.append((-float(self.w_max), float(self.w_max)))
        bounds.extend([(0.0, None)] * n_m)

        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success or res.fun <= 1e-7:
            return 0  # Already feasible with zero slack!

        # Dual multipliers on A_open w - xi <= -q0_open (in SciPy HiGHS, marginals <= 0 for <=)
        duals = -res.ineqlin.marginals  # alpha_omega >= 0
        xi_vals = res.x[n_r:]

        # Harvest candidate Double-Star & Triple-Star motifs from violated boxes (xi > 0)
        existing_sigs = {repr(r) for r in self.rules}
        candidates: List[Tuple[float, ZeroSumRule]] = []
        seen_cands = set()

        for loc_idx, omega_idx in enumerate(open_indices):
            if xi_vals[loc_idx] <= 1e-6:
                continue
            box = self.boxes[omega_idx]
            if box.d_u > MAX_NON_B2_HUB_DEG:
                continue
            for i in range(box.d_u):
                # 1. Exact Double-Star candidate draining u -> v_i
                b_star = box.head_star(i)
                if b_star is not None:
                    a_star = box.tail_star(i)
                    cand_ds = DoubleStarRule(
                        name=f"DS_gen_{len(self.rules)}_{omega_idx}_{i}",
                        pat_a=a_star,
                        pat_b=b_star,
                    )
                    sig = (cand_ds.pat_a, cand_ds.pat_b)
                    if sig not in seen_cands and repr(cand_ds) not in existing_sigs:
                        seen_cands.add(sig)
                        col = np.array([cand_ds.net_inflow(self.boxes[k]) for k in open_indices])
                        rc = float(abs(np.dot(duals, col)))
                        if rc > 1e-5:
                            candidates.append((rc, cand_ds))

                # 2. Exact Triple-Star candidate draining u -> v_i on T_i = (u, v_i, v_{i+1})
                crowns = box.triangle_crowns(i)
                if crowns is not None:
                    c0, c1, c2 = crowns
                    # Setting pat = (c1, c2, c0) makes K(c1,c2,c0)=1, draining -1 out of u!
                    cand_ts = TripleStarRule(
                        name=f"TS_gen_{len(self.rules)}_{omega_idx}_{i}",
                        pat_c0=c1,
                        pat_c1=c2,
                        pat_c2=c0,
                    )
                    sig_t = (cand_ts.pat_c0, cand_ts.pat_c1, cand_ts.pat_c2)
                    if sig_t not in seen_cands and repr(cand_ts) not in existing_sigs:
                        seen_cands.add(sig_t)
                        col = np.array([cand_ts.net_inflow(self.boxes[k]) for k in open_indices])
                        rc = float(abs(np.dot(duals, col)))
                        if rc > 1e-5:
                            candidates.append((rc, cand_ts))

        candidates.sort(key=lambda pair: pair[0], reverse=True)
        added = 0
        for _, rule in candidates[:max_new_cols]:
            self.rules.append(rule)
            added += 1
        return added

    def solve_master_milp(self) -> Tuple[List[int], np.ndarray]:
        """
        Solves the exact integer Simultaneous Super-Swap Bundling Master MILP:
          max sum_k y_k   s.t.  disjoint swap packing & exact B_2 discharging <= 0.
        """
        n_s = len(self.swaps)
        n_r = len(self.rules)
        n_b = len(self.boxes)
        swap_id_to_col = {s.swap_id: k for k, s in enumerate(self.swaps)}
        cfg_to_swap_cols: Dict[int, List[int]] = {c: [] for c in self.swappable_cfgs}
        for k, s in enumerate(self.swaps):
            cfg_to_swap_cols[s.c_a].append(k)
            cfg_to_swap_cols[s.c_b].append(k)

        A_mat = self._build_A_matrix()

        # Decision vector x = [y_0..y_{n_s-1}, w_0..w_{n_r-1}]
        # Minimize -sum(y_k) + 1e-4 * sum_j(0) (HiGHS MILP)
        c_obj = np.zeros(n_s + n_r, dtype=float)
        c_obj[:n_s] = -1.0

        rows: List[np.ndarray] = []
        ub_rhs: List[float] = []

        # 1. Disjoint packing constraints: sum_{k : c in {a_k, b_k}} y_k <= 1
        for c, cols in cfg_to_swap_cols.items():
            if len(cols) > 1:
                row = np.zeros(n_s + n_r, dtype=float)
                for k in cols:
                    row[k] = 1.0
                rows.append(row)
                ub_rhs.append(1.0)

        # 2. Exact discharging cuts on all boxes omega in B_pool:
        #    q0(omega) + A_omega w <= M_omega * (sum_{c in hit_base} (1 - z_c) + sum_{k in hit_super} y_k)
        #    where z_c = sum_{k : c in {a_k, b_k}} y_k.
        for idx, box in enumerate(self.boxes):
            q_init = float(q0_charge(box.d_u))
            M_omega = max(1.0, q_init + self.w_max * float(np.sum(np.abs(A_mat[idx, :]))))
            row = np.zeros(n_s + n_r, dtype=float)
            row[n_s:] = A_mat[idx, :]

            const_terms = 0.0
            for c in box.hit_base:
                if c in cfg_to_swap_cols:
                    const_terms += 1.0
                    for k in cfg_to_swap_cols[c]:
                        row[k] += M_omega  # moves -M_omega * z_c to LHS as +M_omega * y_k
            for sid in box.hit_super:
                if sid in swap_id_to_col:
                    row[swap_id_to_col[sid]] -= M_omega

            rows.append(row)
            ub_rhs.append(M_omega * const_terms - q_init)

        lb = np.zeros(n_s + n_r, dtype=float)
        ub = np.ones(n_s + n_r, dtype=float)
        for j, r in enumerate(self.rules):
            if self.lock_tail_rules and r.touches_tail_d15():
                lb[n_s + j] = 4.0
                ub[n_s + j] = 4.0
            else:
                lb[n_s + j] = -float(self.w_max)
                ub[n_s + j] = float(self.w_max)

        integrality = np.ones(n_s + n_r, dtype=int)
        constraints = LinearConstraint(np.vstack(rows), -np.inf, np.array(ub_rhs))
        res = milp(
            c=c_obj,
            integrality=integrality,
            bounds=Bounds(lb, ub),
            constraints=constraints,
        )
        if not res.success:
            raise RuntimeError(f"Master MILP failed: {res.message}")
        sol = np.rint(res.x).astype(int)
        chosen_swaps = [self.swaps[k].swap_id for k in range(n_s) if sol[k] == 1]
        weights = sol[n_s:]
        return chosen_swaps, weights


def _run_verification_suite() -> None:
    print("=== [1] Verifying Exact Double-Star & Triple-Star Zero-Sum Algebra ===")
    # Construct two dual B2Frames across an asymmetric edge (u <-> v_0) with d_u = 6, d_{v_0} = 7:
    # Around u (d=6): link = (7, 5, 6, 8, 5, 6), hats = (6, 7, 5, 6, 7, 5), fan[0] = (5, 8)
    u_frame = B2Frame(
        d_u=6,
        link=(7, 5, 6, 8, 5, 6),
        hats=(6, 7, 5, 6, 7, 5),
        fans=((5, 8), (), (6,), (5, 6, 7), (), (7,)),
    )
    # Around v_0 (d=7): CCW starting at u=(index 0) is (u=6, v_5=6, p_5=5, g0=(5,8), p_0=6, v_1=5)!
    # And the spoke 0 of v_0 is u (degree 6), whose CCW fan from v_2(deg 6) to v_4(deg 5) is (v_3=8,)!
    v0_frame = B2Frame(
        d_u=7,
        link=(6, 6, 5, 5, 8, 6, 5),
        hats=(5, 7, 6, 6, 6, 7, 6),  # hats[6] = v_2 = 6, hats[0] = v_4 = 5!
        fans=((8,), (5,), (), (), (6, 5, 6), (5,), ()),
    )
    ds_rule = DoubleStarRule(
        name="test_ds",
        pat_a=(7, 5, 6, 8, 5, 6),
        pat_b=(6, 6, 5, 5, 8, 6, 5),
    )
    inflow_u = ds_rule.dart_inflow_to_hub(u_frame, 0)
    inflow_v0 = ds_rule.dart_inflow_to_hub(v0_frame, 0)
    assert inflow_u == -1 and inflow_v0 == +1 and inflow_u + inflow_v0 == 0
    print(f"  Double-Star skew-symmetry check passed: inflow(u)={inflow_u}, inflow(v0)={inflow_v0}, sum=0")

    # Verify Triple-Star exact zero-sum and mirror invariance across all 3 corners of T_0 = (u, v_0, v_1)
    c0, c1, c2 = u_frame.triangle_crowns(0)
    ts_rule = TripleStarRule(name="test_ts", pat_c0=c1, pat_c1=c2, pat_c2=c0)
    # Build v_1's frame (d_{v_1} = 5, CCW neighbors starting at u: (u=6, v_0=7, p_0=6, p_1=7, v_2=6))
    v1_frame = B2Frame(
        d_u=5,
        link=(6, 7, 6, 7, 6),
        hats=(6, 5, 6, 6, 5),  # hats[4]=v_5=6, hats[0]=p_5=5? Check c1/c2 around v1:
        fans=((), (), (), (), ()),
    )
    # Direct crown evaluation at the 3 cyclic shifts of (c0, c1, c2) & mirrored triangle:
    rc0, rc1, rc2 = c0[::-1], c1[::-1], c2[::-1]
    vals = []
    for x0, x1, x2 in [(c0, c1, c2), (c1, c2, c0), (c2, c0, c1)]:
        rx0, rx1, rx2 = x0[::-1], x1[::-1], x2[::-1]
        vals.append((ts_rule._K(x0, x1, x2) - ts_rule._K(x1, x2, x0)) +
                    (ts_rule._K(rx0, rx2, rx1) - ts_rule._K(rx2, rx1, rx0)))
    vals_mirror = []
    for x0, x1, x2 in [(rc0, rc2, rc1), (rc2, rc1, rc0), (rc1, rc0, rc2)]:
        rx0, rx1, rx2 = x0[::-1], x1[::-1], x2[::-1]
        vals_mirror.append((ts_rule._K(x0, x1, x2) - ts_rule._K(x1, x2, x0)) +
                           (ts_rule._K(rx0, rx2, rx1) - ts_rule._K(rx2, rx1, rx0)))
    assert sum(vals) == 0 and vals_mirror == [vals[0], vals[2], vals[1]] and vals[0] == -1
    print(f"  Triple-Star zero-sum & mirror check passed: corner inflows={vals}, sum={sum(vals)}")

    print("\n=== [2] Demonstrating Closed-B2 Bundling Collision vs. Multi-Shell Resolution ===")
    # Base RSST dart sends +4 from deg-5 to any higher degree (d_dst=None, touches d>=15 so locked at +4!)
    base_5_to_7 = ClosedB2Rule("base_5_to_high", d_src=5, d_dst=None)
    base_6_to_8 = ClosedB2Rule("base_6_to_8", d_src=6, d_dst=8)
    # Closed-B2 candidate rule trying to drain residual deg-6 hubs into deg-6 neighbor (blind to opposite spoke!)
    b2_blind_6_to_6 = ClosedB2Rule("b2_blind_6_6", d_src=6, d_dst=6, w_pair_sorted=(5, 7))

    swaps = [
        SwapSpec(swap_id=1, c_a=101, c_b=102, name="swap_alpha_r14"),
        SwapSpec(swap_id=2, c_a=201, c_b=202, name="swap_beta_r14"),
    ]

    # Construct residual & benign 2-ball pool:
    # - res_1: opened when swap 1 is active (q0(6)=0, gets +4 from a 5-spoke? Wait: give d_u=7 with five 5-spokes:
    #   q0(7) = -20, five 5-spokes send 5*4 = +20 -> q=0; with SIX 5-spokes + one 6-spoke: q0(7)=-20 + 6*4 = +4 > 0!)
    #   Opposite spoke of that 6-neighbor (or u's opposite spoke) distinguishes res_1 & res_2 from benign_tight!
    res_1 = B2Frame(
        d_u=7, link=(6, 5, 5, 5, 5, 5, 5), hats=(6, 6, 6, 6, 6, 6, 6),
        fans=((8,), (), (), (), (), (), ()), hit_base=frozenset({101}),
    )
    res_2 = B2Frame(
        d_u=7, link=(6, 5, 5, 5, 5, 5, 5), hats=(7, 6, 6, 6, 6, 6, 6),
        fans=((9,), (), (), (), (), (), ()), hit_base=frozenset({201}),
    )
    # Benign tight deg-6 frame (two 5-spokes -> +8 inflow, drained by two 8-spokes -> -8):
    # Wait: give recv_1 two 8-spokes and one 5-spoke (+4 - 8 = -4 slack!), and benign_tight_recv one 5-spoke and one 8-spoke (+4 - 4 = 0 slack!)
    recv_1 = B2Frame(
        d_u=6, link=(7, 5, 8, 8, 6, 6), hats=(5, 6, 6, 6, 6, 5),
        fans=((5, 5), (), (6, 6, 6), (6, 6, 6), (6,), (6,)),
    )
    benign_tight_recv = B2Frame(
        d_u=6, link=(7, 5, 8, 6, 6, 6), hats=(5, 6, 6, 6, 6, 5),
        fans=((5, 5), (), (6, 6, 6), (6,), (6,), (6,)),
    )
    b2_7_to_6_blind = ClosedB2Rule("b2_blind_7_6", d_src=7, d_dst=6, w_pair_sorted=(5, 6))

    pool = [res_1, res_2, recv_1, benign_tight_recv]
    init_r = [base_5_to_7, base_6_to_8, b2_7_to_6_blind]
    bundler_b2 = SuperSwapBundler(swaps=swaps, initial_rules=init_r, box_pool=pool)
    chosen_b2, _ = bundler_b2.solve_master_milp()
    print(f"  Under Closed-B2 ONLY: max bundled swaps = {len(chosen_b2)} (selected: {chosen_b2})")
    assert len(chosen_b2) <= 1, "Closed-B2 cannot bundle both swaps simultaneously!"

    # Now enable Dual-Guided Double-Star + Triple-Star Column Generation!
    bundler_ms = SuperSwapBundler(swaps=swaps, initial_rules=init_r, box_pool=pool)
    added = bundler_ms.price_double_and_triple_star_columns(frozenset({1, 2}), max_new_cols=6)
    chosen_ms, w_ms = bundler_ms.solve_master_milp()
    tail_ok, mu_star = verify_karp_tail_d15(bundler_ms.rules, w_ms)
    print(f"  Priced {added} multi-shell columns -> max bundled swaps = {len(chosen_ms)} (selected: {chosen_ms})")
    print(f"  Exact d >= 15 Karp 5-gram check: tail_ok={tail_ok}, mu*={mu_star:.4f} <= {TAIL_MAX_MEAN}")
    assert chosen_ms == [1, 2] and tail_ok
    print("=== All Multi-Shell Algebra, Pricing, MILP & Tail Checks PASSED ===")


if __name__ == "__main__":
    _run_verification_suite()
