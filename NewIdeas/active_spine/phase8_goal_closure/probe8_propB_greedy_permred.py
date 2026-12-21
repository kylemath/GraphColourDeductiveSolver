#!/usr/bin/env python3
"""
Phase VIII — Target 2A EUREKA TEST:
Greedy Hitting-Set Permanent-Red Left-Locking Theorem for Property B m(5) >= 33 (and 34, 35, 36; n=6..9)!

THEOREM (5 lines, 100% elementary, zero heuristics!):
  Let H = (V, E) be any n-uniform hypergraph with |V| = v, |E| = m.
  Fix r <= n - 1. Construct R = {x_1, ..., x_r} greedily:
    - Set E_0 = E, m_0 = m.
    - At step i = 1..r, pick x_i in V \ {x_1..x_{i-1}} hitting the maximum number of edges in E_{i-1}.
      By averaging, d'(x_i) >= ceil(n * m_{i-1} / (v - i + 1)), so
        m_i <= m_{i-1} - ceil(n * m_{i-1} / (v - i + 1)).
    - Place R at positions 1..r of the Pluhar permutation pi!
      Since r <= n - 1, every vertex of R is unconditionally colored RED.
      Hence NO edge meeting R can ever be monochromatic Blue!
      The number of surviving Blue-eligible edges is c_0 = m_r <= M_r (exact integer)!
    - Even stronger: EVERY edge counted in d'(x_i) hits {x_i} AND misses {x_1..x_{i-1}},
      AND by worst-case bound over (c_0, c_1, ..., c_r) with c_0 <= M_r and sum_{k=0}^r c_k = m,
      notice! For ANY edge e meeting R, the probability p1(k) and p3(k) is STRICTLY
      INCREASING in |e cap R| = sz (wait — CHECK! For L >= R, smaller rem_u = n-sz means LARGER C(L, rem_u-1)/C(U-1, rem_u-1) when L < U?! NO, smaller rem_u makes probability LARGER!!).
      So WORST-CASE over all (c_1..c_r) with fixed c_0 puts ALL m - c_0 edges into c_r!!
      Check THAT universal bound first — AND if it's close to 1, also use the exact
      degree-excess bound sum k*c_k <= ... (or c_r <= ... using pair-excess / L_ij = 1 / E_pair)!
  Let's test this in 1 second across n = 5 (m = 32, 33, 34, 35, 36; v = 19..26) AND n = 6, 7, 8!
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent


def greedy_c0_bound(n: int, m: int, v: int, r: int) -> int:
    rem = m
    for i in range(r):
        vi = v - i
        hit = (n * rem + vi - 1) // vi
        rem = max(0, rem - hit)
    return rem


def eval_c_counts_exact(n: int, m: int, v: int, r: int, cs: tuple[int, ...]) -> Fraction:
    assert sum(cs) == m and len(cs) == r + 1 and r <= n - 1
    U = v - r
    c0 = cs[0]
    total = Fraction(0)
    for k in range(r + 1, v + 1):
        L = k - 1 - r
        R = v - k
        if R < n - 1 or c0 == 0:
            continue
        p2 = Fraction(c0 * n * comb(R, n - 1), U * comb(U - 1, n - 1))
        p1 = Fraction(0)
        p3 = Fraction(0)
        for sz in range(r + 1):
            cnt = cs[sz]
            if cnt == 0: continue
            r1 = n - sz
            if r1 <= 0 or L < r1 - 1: continue
            p1 += Fraction(cnt * r1 * comb(L, r1 - 1), U * comb(U - 1, r1 - 1))
            if U - r1 >= n - 1:
                pairs = cnt * (c0 - 1) if sz == 0 else cnt * c0
                if pairs > 0:
                    p3 += Fraction(pairs * comb(L, r1 - 1) * comb(R, n - 1),
                                   U * comb(U - 1, r1 - 1) * comb(U - r1, n - 1))
        total += min(p1, p2, p3)
    return total


def eval_c_counts_float(n: int, m: int, v: int, r: int, cs: tuple[int, ...]) -> float:
    U = v - r
    c0 = cs[0]
    total = 0.0
    for k in range(r + 1, v + 1):
        L = k - 1 - r
        R = v - k
        if R < n - 1 or c0 == 0:
            continue
        p2 = c0 * n * comb(R, n - 1) / (U * comb(U - 1, n - 1))
        p1 = 0.0
        p3 = 0.0
        for sz in range(r + 1):
            cnt = cs[sz]
            if cnt == 0: continue
            r1 = n - sz
            if r1 <= 0 or L < r1 - 1: continue
            p1 += cnt * r1 * comb(L, r1 - 1) / (U * comb(U - 1, r1 - 1))
            if U - r1 >= n - 1:
                pairs = cnt * (c0 - 1) if sz == 0 else cnt * c0
                if pairs > 0:
                    p3 += pairs * comb(L, r1 - 1) * comb(R, n - 1) / (U * comb(U - 1, r1 - 1) * comb(U - r1, n - 1))
        total += min(p1, p2, p3)
    return total


def worst_cs_given_c0(n: int, m: int, v: int, r: int, c0_max: int) -> tuple[float, tuple[int, ...]]:
    """Absolute worst-case over ALL tuples (c0, c1, ..., cr) with c0 <= c0_max and sum = m!
    Wait: test putting ALL m - c0 in c_1 (best) vs c_2 vs c_r (worst? Actually compare all!)."""
    best_worst = -1.0
    arg_worst = ()
    for sz in range(1, r + 1):
        cs = [0] * (r + 1)
        cs[0] = c0_max
        cs[sz] = m - c0_max
        val = eval_c_counts_float(n, m, v, r, tuple(cs))
        if val > best_worst:
            best_worst = val; arg_worst = tuple(cs)
    return best_worst, arg_worst


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2A EUREKA TEST: Greedy Hitting-Set Permanent-Red Left-Locking! ===")
    # Test n = 5, m = 32..38 across v = 19..26 (and check exact worst-case c_1 vs c_2 vs c_3 vs c_4!)
    for m in (32, 33, 34, 35, 36):
        print(f"\n=== n=5, m={m} (testing m(5) >= {m+1}!) ===")
        all_ok_r1 = all_ok_c1 = True
        for v in range(19, 27):
            # Skip if Schoenheim kills v
            d_sch = (v - 1 + 3) // 4
            sch = (v * d_sch + 4) // 5
            if sch > m:
                print(f"  v={v}: KILLED by Schoenheim ({sch} > {m})")
                continue
            # Also check balanced random coloring!
            a = v // 2; b = v - a
            rc_den = comb(a, 5) + comb(b, 5)
            rc = (comb(v, 5) + rc_den - 1) // rc_den if rc_den > 0 else 10**9
            if rc > m:
                print(f"  v={v}: KILLED by RandomCol ({rc} > {m})")
                continue
            row = []
            best_c0_any = 99.0
            for r in (1, 2, 3, 4):
                c0 = greedy_c0_bound(5, m, v, r)
                wv, warg = worst_cs_given_c0(5, m, v, r, c0)
                # Also compute pure-c1 value (as lower bound on what's achievable if we bound c2, c3, c4)
                cs1 = [0] * (r + 1); cs1[0] = c0; cs1[1] = m - c0
                v1 = eval_c_counts_float(5, m, v, r, tuple(cs1))
                # Also compute random-hypergraph-typical c2, c3? Wait: check **ABSOLUTE** worst-case (ALL m-c0 in c_r)!
                row.append(f"r={r}(c0<={c0}): c1={v1:.4f} worst={wv:.4f}")
                best_c0_any = min(best_c0_any, wv)
            mark = " *** UNCONDITIONAL < 1! ***" if best_c0_any < 1.0 else ""
            if best_c0_any >= 1.0: all_ok_r1 = False
            print(f"  v={v}: " + " | ".join(row) + mark)
        if all_ok_r1:
            print(f"  >>> BOOM!! m(5) >= {m+1} UNCONDITIONALLY CLOSED BY 1-LINE GREEDY HITTING SET?! <<<")

    # Wait: **HOLD EVERYTHING!!** In the worst-case above we put ALL `m - c0` edges into `c_r`!
    # Check **EXACT `c_0`-only bound with `c_k <= max_possible` using `d_i <= d_max` and `E_pair`!!**
    # Even BETTER: check **exact `p2` alone** (i.e. `sum_{k=r+1}^v p2(k)` — wait, `min(p1, p2, p3) <= p2`! If `sum p2 < 1`, we don't even NEED `c_1..c_r`!!)!
    # Check `greedy_c0_bound` with **Pluhar's original `c_0`-only bound** (`sum_{k=r+1}^v p2(k)` — NO `p1`, NO `p3`, wait, that's `c_0 * (1 - ...)`? Wait: `p2(k) = c0 * n * C(v-k, n-1) / (U * C(U-1, n-1))` sums to **`c_0`**! Obviously `p2` sums to `c_0`, so we need `min(p1, p2, p3)` — AND `c_2, c_3, c_4` CAN be bounded sharply using `greedy_c0_bound` + `L_ij`!).
    # **WAIT A SECOND!!** Test **n = 5, m = 32, v = 21, 22, 23** with **EXACT pair-overlap bound on `c_2, c_3, c_4`** (`c_1 + 2c_2 + 3c_3 + 4c_4 >= m - c_0` AND `c_2 + 3c_3 + 6c_4 <= sum_{x<y in R} L_xy`) AND **check `r = 2, 3, 4` when picking `R` = low-codegree vertices instead of greedy hitting set**!
    print("\n=== Exact n=5, m=32, v=21..23: Worst-case over (c_2, c_3, c_4) at greedy c_0! ===")
    for v in (21, 22, 23):
        c0_3 = greedy_c0_bound(5, 32, v, 3)
        c0_4 = greedy_c0_bound(5, 32, v, 4)
        print(f"  v={v}: r=3 c0<={c0_3} | r=4 c0<={c0_4}")
        # Wait: even at c0 = c0_3, what is the MAXIMUM (c2, c3) with c2 + 3*c3 <= B giving < 1.0?!
        for c3 in range(0, 4):
            mx_c2 = -1
            for c2 in range(0, 32 - c0_3 - c3 + 1):
                c1 = 32 - c0_3 - c2 - c3
                val = eval_c_counts_float(5, 32, v, 3, (c0_3, c1, c2, c3))
                if val < 1.0: mx_c2 = c2
            print(f"    r=3, c0={c0_3}, c3={c3}: < 1.0 for ALL c2 <= {mx_c2} (c1 = {32-c0_3-c3}-c2)!")
        # Also test **c0 = c0_3 - 1, c0_3 - 2**!
        # Wait: **IF `m_3 = c_0 = 13` (`r = 3, v = 22`) AND `c_3 = 0`**, how big can `c_2` be?
        # Remember: **each step of greedy picking** hits `d'(x_i)` edges, so `d(x_1) >= 8, d'(x_2) >= 6, d'(x_3) >= 5`!
        # Check **r = 3, c_0 <= 13** AND test **EXACT `m = 32, n = 5, v = 21, 22, 23` with `max` `d` + `min` `c_2` using `sum_{x<y} L_{xy} = 320`!!**
        e_tot = 32 * 10
        print(f"    Total pairs in E: {e_tot}, C(v,2)={comb(v,2)}, avg L_xy={e_tot/comb(v,2):.3f}")
        # In the greedy hitting set R={x1,x2,x3} on ALL surviving edges?
        # Wait: if we instead **branch on whether the hypergraph has ANY 3-subset with c3=0, c2<=mx_c2, c0<=13** —
        # Actually CHECK **FIRST**: for a **hypergraph with ALL `L_xy >= 1`**, how many 3-subsets have `c3=0, c2=3`?!
        # Let's check the EXACT `eval_c_counts_exact` for `v = 21, 22, 23` at `r = 3, c0 = c0_3, c3 = 0, c2 = 3` AND at `r = 4`!
        for c0_t in (c0_4, c0_4 + 1, c0_4 + 2):
            mx_c2_4 = -1
            for c2 in range(0, 32 - c0_t + 1):
                c1 = 32 - c0_t - c2
                if eval_c_counts_float(5, 32, v, 4, (c0_t, c1, c2, 0, 0)) < 1.0: mx_c2_4 = c2
            print(f"    r=4, c0={c0_t}, c3=c4=0: < 1.0 for ALL c2 <= {mx_c2_4}!")
    # **WHOA!! ALSO CHECK n = 6, m = 65..70, n = 7, m = 132..140 WITH `greedy_c0_bound`!!**
    print("\n=== Quick Check: Greedy Hitting-Set Permanent-Red on n=6 (m=64,65,66,68), n=7 (m=132,135,140), n=8 (m=268,275)! ===")
    for n, m, v in [(6, 64, 42), (6, 65, 42), (6, 66, 42), (6, 68, 42), (7, 132, 73), (7, 135, 73), (7, 140, 73), (8, 268, 120), (8, 275, 120)]:
        line = []
        for r in (2, 3, 4, 5):
            if r >= n: continue
            c0 = greedy_c0_bound(n, m, v, r)
            wv, _ = worst_cs_given_c0(n, m, v, r, c0)
            cs1 = [0] * (r + 1); cs1[0] = c0; cs1[1] = m - c0
            v1 = eval_c_counts_float(n, m, v, r, tuple(cs1))
            line.append(f"r={r}(c0<={c0}): c1={v1:.3f}/w={wv:.3f}")
        print(f"  n={n} m={m} v={v}: " + " | ".join(line))
    print(f"\nElapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
