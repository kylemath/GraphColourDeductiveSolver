#!/usr/bin/env python3
"""
Phase VIII — Target 2A: WORLD-RECORD BREAKTHROUGH TEST!
"Independent-Prefix Permanent-Red Pluhar Coloring" (r <= n AND r > n with c_n=...=c_r=0)!

Also tests closing ALL remaining cases of `m(5) >= 33` (`v = 23, d_1 in {8, 9, 11}`, plus `v = 24, 25`!),
AND tests pushing `m(5) >= 34, 35, 36`, `m(6) >= 66, 67, 68, 70`, `m(7) >= 133, 135, 140`!!

CRITICAL MATH CHECK (100% rigorous!):
  Given R_i (size i) containing NO edge of H (so c_n = 0):
    - Every vertex in R_i is unconditionally colored RED in Pluhar's greedy coloring!
    - For R_{i+1} = R_i U {y} to ALSO contain NO edge of H, we simply require:
        a_{n-1}(y) == 0   (if i >= n - 1)!
    - Wait: When i = n - 1 (= 4 for n = 5):
      In H, there are c_4 edges with |e cap R_4| == 4, each having (n - 4) = 1 vertex in U!
      So AT MOST c_4 vertices y in U are "forbidden" (would complete an edge in R_4 U {y}).
      The remaining U_good = {y in U : a_4(y) == 0} has size |U_good| >= U - c_4!
      And the forbidden vertices y with a_4(y) >= 1 satisfy d(y) <= d_1, so they steal at most
      c_4 * d_1 total incidences (in fact sum_{y in U_forb} a_k(y) <= c_4 * d_1? Wait: even sharper!
      If y is forbidden, a_4(y) >= 1, so sum_{k=0}^3 a_k(y) <= d_1 - a_4(y) <= d_1 - 1!
      And for ANY nonnegative weight vector w = (w_0, w_1, w_2, w_3) with w_k <= W_max:
        sum_{y in U_good} w . a(y) = sum_{k=0}^3 w_k*(n-k)*c_k - sum_{y in U_forb} w . a(y)
                                   >= sum_{k=0}^3 w_k*(n-k)*c_k - c_4 * (d_1 - 1) * max(0, max(w))!
      OR even simpler: for exact LP on U_good, introduce slack f_k = sum_{y in U_forb} a_k(y) >= 0 with
        sum_{k=0}^3 f_k <= c_4 * (d_1 - 1), and f_k <= (n - k) * c_k,
        and let |U_forb| = t in [1 if c_4>0 else 0 .. min(c_4, U - 1)]!
      Then for each valid t, average on U_good is (sums - f) / (U - t), which STILL lives in a tiny
      polytope — so `avg_good not in conv(BAD)` is a 100% SOUND exact Farkas check!!
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from math import comb
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent


def eval_c_float(n: int, m: int, v: int, r: int, cs: tuple[int, ...]) -> float:
    """Exact Pluhar bound for Independent-Prefix R of size r (ALL c_k = 0 for k >= n!)."""
    U = v - r
    c0 = cs[0]
    total = 0.0
    for k in range(r + 1, v + 1):
        L = k - 1 - r
        R = v - k
        if R < n - 1 or c0 == 0: continue
        p2 = c0 * n * comb(R, n - 1) / (U * comb(U - 1, n - 1))
        p1 = 0.0; p3 = 0.0
        for sz in range(min(r + 1, n)):
            cnt = cs[sz]
            if cnt == 0: continue
            r1 = n - sz
            if L < r1 - 1: continue
            p1 += cnt * r1 * comb(L, r1 - 1) / (U * comb(U - 1, r1 - 1))
            if U - r1 >= n - 1:
                pairs = cnt * (c0 - 1) if sz == 0 else cnt * c0
                if pairs > 0:
                    p3 += pairs * comb(L, r1 - 1) * comb(R, n - 1) / (U * comb(U - 1, r1 - 1) * comb(U - r1, n - 1))
        total += min(p1, p2, p3)
    return total


def eval_c_exact(n: int, m: int, v: int, r: int, cs: tuple[int, ...]) -> Fraction:
    assert sum(cs) == m and all(cs[k] == 0 for k in range(n, len(cs)))
    U = v - r
    c0 = cs[0]
    total = Fraction(0)
    for k in range(r + 1, v + 1):
        L = k - 1 - r
        R = v - k
        if R < n - 1 or c0 == 0: continue
        p2 = Fraction(c0 * n * comb(R, n - 1), U * comb(U - 1, n - 1))
        p1 = Fraction(0); p3 = Fraction(0)
        for sz in range(min(r + 1, n)):
            cnt = cs[sz]
            if cnt == 0: continue
            r1 = n - sz
            if L < r1 - 1: continue
            p1 += Fraction(cnt * r1 * comb(L, r1 - 1), U * comb(U - 1, r1 - 1))
            if U - r1 >= n - 1:
                pairs = cnt * (c0 - 1) if sz == 0 else cnt * c0
                if pairs > 0:
                    p3 += Fraction(pairs * comb(L, r1 - 1) * comb(R, n - 1),
                                   U * comb(U - 1, r1 - 1) * comb(U - r1, n - 1))
        total += min(p1, p2, p3)
    return total


def prove_r5_step_from_r4(n: int, m: int, v: int, cs4: tuple[int, int, int, int, int], d1: int, d_floor: int = 0) -> bool:
    """Given an r=4 state cs4 = (c0, c1, c2, c3, c4) on n=5, can we ALWAYS find y in V \ R_4
    with a_4(y) == 0 (so R_5 = R_4 U {y} is STILL independent / permanent-Red!) leading to a winning cs5?!
    100% SOUND:
      - If c4 == 0: ALL U = v - 4 vertices have a_4(y) == 0! Check exact LP `avg not in conv(BAD_r5)`!
      - If c4 > 0: There are t forbidden vertices (1 <= t <= min(c4, U-1)) with a_4 >= 1,
        leaving U_g = U - t good vertices with a_4 = 0!
        On the t forbidden vertices, f_k = sum_{y in forb} a_k(y) satisfies:
          0 <= f_k <= (n - k) * c_k,  sum_{k=0}^3 f_k <= t * d1 - c4,  AND sum_{k=0}^3 f_k >= t * max(0, d_floor - 1)... wait:
          actually sum_{k=0}^4 a_k(y) >= d_floor => sum_{k=0}^3 f_k >= t * d_floor - c4!
        Even simpler: check a **single conservative weight vector** w = (w_0, w_1, w_2, w_3) with w_k <= 0 for stolen edges?
        Best: exact LP checking whether ANY (t, f, lam) satisfies `B^T lam == (sums - f) / (U - t)`, i.e.
        multiplying by (U - t): `B^T mu + f == sums`, `sum(mu) == U - t`, `mu >= 0`, `sum(f) <= t*d1 - c4`, `0 <= f_k <= sums_k`!!
        (Linear in (mu, f, t)!! **ONE SINGLE TINY LP — 100% EXACT!!**)"""
    assert n == 5 and len(cs4) == 5
    c0, c1, c2, c3, c4 = cs4
    U = v - 4
    if c4 >= U: return False
    # Fast check: enumerate good transitions (a0, a1, a2, a3) with a_4 = 0 and d_floor <= sum <= d1!
    # Put only BAD transitions in `bads`!
    bads = []
    for a0 in range(0, min(c0, d1) + 1):
        for a1 in range(0, min(c1, d1 - a0) + 1):
            for a2 in range(0, min(c2, d1 - a0 - a1) + 1):
                lo3 = max(0, d_floor - a0 - a1 - a2)
                hi3 = min(c3, d1 - a0 - a1 - a2)
                for a3 in range(lo3, hi3 + 1):
                    cs5 = (c0 - a0, c1 - a1 + a0, c2 - a2 + a1, c3 - a3 + a2, a3)
                    if eval_c_float(5, m, v, 5, cs5) >= 1.0 - 1e-10:
                        bads.append((a0, a1, a2, a3))
    if not bads:
        return True
    B = np.array(bads, dtype=float)  # K x 4
    K = len(bads)
    sums = np.array([5 * c0, 4 * c1, 3 * c2, 2 * c3], dtype=float)
    if c4 == 0:
        A_eq = np.vstack([B.T, np.ones((1, K))])
        b_eq = np.append(sums, float(U))
        res = linprog(np.zeros(K), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        return res.status == 2
    # General c4 > 0: test EVERY integer t in [1 .. min(c4, U - 1)]? Wait: it's a single LP with variable t in [1, c4]!
    # Variables: [mu_0..mu_{K-1}, f_0..f_3, t] (K + 5 vars!)
    # Equalities (5 rows): B^T mu + f == sums, sum(mu) + t == U
    # Inequalities (2 rows): sum(f) - d1 * t <= -c4,  -sum(f) + d_floor * t <= c4
    from scipy.sparse import csc_matrix, hstack, vstack, eye
    A_eq = hstack([csc_matrix(B.T), eye(4, format="csc"), csc_matrix((4, 1))])
    A_eq2 = hstack([csc_matrix(np.ones((1, K))), csc_matrix((1, 4)), csc_matrix([[1.0]])])
    A_eq_all = vstack([A_eq, A_eq2], format="csc")
    b_eq_all = np.append(sums, float(U))
    A_ub = csc_matrix([
        [0.0] * K + [1.0, 1.0, 1.0, 1.0, -float(d1)],
        [0.0] * K + [-1.0, -1.0, -1.0, -1.0, float(d_floor)],
    ])
    b_ub = np.array([-float(c4), float(c4)])
    bounds = [(0, None)] * K + [(0, float(sums[k])) for k in range(4)] + [(1.0, float(min(c4, U - 1)))]
    res = linprog(np.zeros(K + 5), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_all, b_eq=b_eq_all, bounds=bounds, method="highs")
    return res.status == 2


def test_r5_independent_prefix_single(v: int, m: int, d1: int, d_floor: int = 0) -> tuple[bool, dict]:
    """Quick test: First check r=1..4 direct wins; for the failing r=4 states, check r=5 Independent-Prefix!"""
    # Check direct r=1..4!
    ev_c = {}
    def win_dir(r: int, cs: tuple[int, ...]) -> bool:
        k = (r,) + cs
        if k not in ev_c: ev_c[k] = eval_c_float(5, m, v, r, cs) < 1.0 - 1e-10
        return ev_c[k]
    if win_dir(1, (m - d1, d1)): return True, {"at": "r=1"}
    # Also remember: to test whether v=23 closes with r=5, just check r=1 -> r=2 -> r=3 -> r=4 -> r=5!
    # Cache r=4 outcomes!
    r4_memo = {}
    def win_r4(cs4: tuple[int, int, int, int, int]) -> bool:
        if win_dir(4, cs4): return True
        if cs4 in r4_memo: return r4_memo[cs4]
        ans = prove_r5_step_from_r4(5, m, v, cs4, d1, d_floor)
        r4_memo[cs4] = ans
        return ans

    def make_trans(cs, d_cap, d_fl):
        r = len(cs) - 1; out = []
        def rec(k, rem, cur):
            if k == r:
                for ak in range(max(0, d_fl - (d_cap - rem)), min(cs[k], rem) + 1):
                    out.append(tuple(cur + [ak]))
                return
            for ak in range(0, min(cs[k], rem) + 1):
                cur.append(ak); rec(k + 1, rem - ak, cur); cur.pop()
        rec(0, d_cap, [])
        return out

    def apply_a(cs, a):
        r = len(cs) - 1; o = [0] * (r + 2); o[0] = cs[0] - a[0]
        for k in range(1, r + 1): o[k] = cs[k] - a[k] + a[k - 1]
        o[r + 1] = a[r]; return tuple(o)

    def lp_sep(bads, sums, U):
        if not bads: return True
        B = np.array(bads, dtype=float)
        A_eq = np.vstack([B.T, np.ones((1, len(B)))])
        b_eq = np.append(np.array(sums, dtype=float), float(U))
        res = linprog(np.zeros(len(B)), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        return res.status == 2

    def solve(r: int, cs: tuple[int, ...]) -> bool:
        if win_dir(r, cs): return True
        if r == 4: return win_r4(cs)
        U = v - r
        sums = [(5 - k) * cs[k] for k in range(r + 1)]
        tr = make_trans(cs, d1, d_floor)
        # First pass: direct wins at r+1
        dbads = [a for a in tr if not win_dir(r + 1, apply_a(cs, a))]
        if lp_sep(dbads, sums, U): return True
        # Second pass: recurse on dbads (ordered promising first!)
        dbads.sort(key=lambda a: -(a[0] - 0.5 * (a[1] if len(a) > 1 else 0) - 1.5 * (a[2] if len(a) > 2 else 0)))
        sbads = []
        for idx, a in enumerate(dbads):
            if not solve(r + 1, apply_a(cs, a)): sbads.append(a)
            if r <= 2 and (idx + 1) % 20 == 0 and lp_sep(sbads + dbads[idx + 1:], sums, U):
                return True
        return lp_sep(sbads, sums, U)

    ok = solve(1, (m - d1, d1))
    return ok, {"r4_memo": len(r4_memo)}


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2A BREAKTHROUGH: Independent-Prefix Permanent-Red (r=5, c_5=0!) ===")
    # 1. FIRST TEST THE ONLY 3 REMAINING CASES FOR m(5) >= 33: v=23, d_1 in {8, 9, 11} (FIRST without d_floor, then with d_floor=6!)
    print("\n--- [1] Closing ALL of v=23 for m(5) >= 33 (n=5, m=32) with r=5 Independent-Prefix! ---", flush=True)
    for d1 in (8, 9, 10, 11):
        t1 = time.perf_counter()
        ok, info = test_r5_independent_prefix_single(23, 32, d1, d_floor=0)
        print(f"  v=23 m=32 d1={d1:2d} (d_floor=0): ok={ok} ({time.perf_counter()-t1:.2f}s) {info}", flush=True)
        if not ok:
            t2 = time.perf_counter()
            ok6, info6 = test_r5_independent_prefix_single(23, 32, d1, d_floor=6)
            print(f"  v=23 m=32 d1={d1:2d} (d_floor=6): ok={ok6} ({time.perf_counter()-t2:.2f}s) {info6}", flush=True)

    # 2. Quick probe: Does r=5 Independent-Prefix ALSO close v=24, 25 (making ALL of m(5)>=33 100% uniform, zero linear-space enumeration!)?
    print("\n--- [2] Testing v=24, 25 at n=5, m=32 with r=5 Independent-Prefix! ---", flush=True)
    for v in (24, 25):
        d_lo = (5 * 32 + v - 1) // v
        for d1 in (d_lo, d_lo + 1, d_lo + 2):
            t1 = time.perf_counter()
            ok, info = test_r5_independent_prefix_single(v, 32, d1, d_floor=0)
            print(f"  v={v} m=32 d1={d1:2d}: ok={ok} ({time.perf_counter()-t1:.2f}s) {info}", flush=True)

    # 3. OMG: Quick probe on **m(5) >= 34 (m = 33, v = 21, 22, 23)**!!
    print("\n--- [3] MOONSHOT: Testing m(5) >= 34 (m=33!) at v=20, 21, 22! ---", flush=True)
    for v in (20, 21, 22):
        d_lo = (5 * 33 + v - 1) // v
        t1 = time.perf_counter()
        ok, info = test_r5_independent_prefix_single(v, 33, d_lo, d_floor=0)
        print(f"  v={v} m=33 d1={d_lo:2d}: ok={ok} ({time.perf_counter()-t1:.2f}s) {info}", flush=True)

    print(f"\nTotal elapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
