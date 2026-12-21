#!/usr/bin/env python3
"""
Phase VIII — Target 2A Deep Probe:
Can Permanent-Red Left-Locking (R at 1..r, r<=4) + Right-Locking (X at v-s+1..v) OR
Pure Permanent-Red Left-Locking (branching on (c_3, c_2, c_1)) UNCONDITIONALLY close
v = 21, 22, 23 for Property B m(5) >= 33 (n = 5, m = 32)?

First test:
  1. Generate 200 adversarial 5-uniform hypergraphs on v = 21, 22, 23 with m = 32 edges
     (regular-ish degrees, minimal pair overlaps = linear-ish, trying to BREAK Pluhar!).
     For EACH hypergraph, check:
       - Can we ALWAYS find a permanent-red left-set R of size r=2, 3, or 4 giving bound < 1.0?
       - What is the WORST (highest) min_{R} exact_s_bound across all 200 adversarial hypergraphs?
  2. Test the exact **average over ALL C(v, r) subsets R** (exact hypergraph averaging / pigeonhole!):
     In ANY (v, m, n) hypergraph, we KNOW exact sums over all R in C(V, r):
       - sum_R c_k(R) = sum_{e in E} ... Wait: we know exact E[sum |e cap R|] = r * m * n / v!
       - We know exact E[sum C(|e cap R|, 2)] = C(r, 2) * m * C(n, 2) / C(v, 2)!
       - Wait: if we pick a **uniformly random** R of size r = 3 (or 4) and put it at 1..r, that's
         just a random permutation! **NON-uniform** selection picks R minimizing c_3, c_2 (or
         maximizing c_1 - 2*c_2 - 3*c_3 — wait, in fact maximizing **edges with |e cap R| == 1**!).
       - CHECK: For r = 3, what is **f(R) = c_1(R) + alpha*c_2(R) + beta*c_3(R)** where the Pluhar
         bound `< 1`?! If `E[f(R)] > threshold`, then BY PIGEONHOLE, some R satisfies `f(R) >= E[f(R)]`!!
       - OMG!! **CHECK IF `threshold < E[f(R)]` AT `v = 21, 22, 23, n = 5, m = 32`!!**
         If YES, THAT'S A **5-LINE UNCONDITIONAL PROOF OF `m(5) >= 33`!!**
"""
from __future__ import annotations

import itertools
import json
import random
import time
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent


def eval_perm_red_exact_float(n: int, v: int, r: int, l_dict: dict[int, int]) -> float:
    """Fast exact-formula float evaluation for pos = [1..r] (Permanent-Red Left-Locking!).
    Wait: ALSO check **Pluhar ordering of the r locked vertices** (all r! perms? Symmetrized first)."""
    U = v - r
    active = [(A, cnt, n - bin(A).count("1")) for A, cnt in l_dict.items() if cnt > 0]
    total = 0.0
    # Positions 1..r have p1=p2=p3=0 (no edge can be completed inside R since r < n!).
    for k in range(r + 1, v + 1):
        L = k - 1 - r
        R = v - k
        # Left types: ANY A subset of {0..r-1} (all are subset of left_mask!).
        # Right types: ONLY A == 0 (since NO locked vertex is to the right of k!).
        p1 = 0.0
        p2 = 0.0
        lt = []
        rt0 = 0
        for A, cnt, rem_u in active:
            if rem_u <= 0: continue
            lt.append((A, cnt, rem_u))
            if L >= rem_u - 1:
                p1 += cnt * rem_u * comb(L, rem_u - 1) / (U * comb(U - 1, rem_u - 1))
            if A == 0:
                rt0 = cnt
                if R >= n - 1:
                    p2 += cnt * n * comb(R, n - 1) / (U * comb(U - 1, n - 1))
        p3 = 0.0
        if p1 > 0 and p2 > 0 and rt0 > 0 and R >= n - 1:
            for A1, c1, r1 in lt:
                if L < r1 - 1 or U - r1 < n - 1: continue
                pairs = c1 * (rt0 - 1) if A1 == 0 else c1 * rt0
                if pairs > 0:
                    p3 += pairs * comb(L, r1 - 1) * comb(R, n - 1) / (U * comb(U - 1, r1 - 1) * comb(U - r1, n - 1))
        total += min(p1, p2, p3)
    return total


def eval_c_counts(n: int, m: int, v: int, r: int, cs: tuple[int, ...]) -> float:
    """Notice! In eval_perm_red_exact_float for pos=[1..r], EVERY locked vertex is strictly to the LEFT of k,
    so the bound depends **EXCLUSIVELY** on (c_0, c_1, ..., c_r) — NOT on individual masks or permutations!!
    WAIT A SECOND! VERIFY THAT!
      - At k <= r: bound = 0 (since r < n).
      - At k > r: left_mask = ALL r locked vertices, right_mask = EMPTY!
      - So p1 depends ONLY on sum_{k=0}^r c_k * (n-k) * C(L, n-k-1) / ...!
      - p2 depends ONLY on c_0!
      - p3 depends ONLY on c_0 and c_k (minus c_0 when A1 == 0)!
    WHOA! THAT'S A **1-LINE LINEAR/QUADRATIC FORMULA IN (c_0, c_1, ..., c_r)**!!"""
    assert sum(cs) == m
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


def main() -> None:
    t0 = time.perf_counter()
    n, m = 5, 32
    print("=== Target 2A Deep Probe: Exact Permanent-Red (c_0..c_r) + Linear-Hypergraph / Adversarial Test ===")
    # Note: Verify the 1-line formula matches eval_perm_red_exact_float identically!
    chk1 = eval_perm_red_exact_float(5, 21, 3, {0: 13, 1: 5, 2: 5, 4: 6, 3: 1, 5: 1, 6: 1})
    chk2 = eval_c_counts(5, 32, 21, 3, (13, 16, 3, 0))
    assert abs(chk1 - chk2) < 1e-12, (chk1, chk2)
    print(f"  [Control] 1-line formula exact match: {chk1:.12f} == {chk2:.12f}")

    # Wait: Test **EXACT** average of (c_0..c_r) AND find the **WORST** adversarial hypergraph on v = 21, 22, 23!
    # ALSO: notice for a fixed hypergraph H, **pick R = an r-subset maximizing c_1, minimizing c_2, c_3**,
    # OR even better: **take ANY disjoint pair/triple of vertices with LOW c_2, c_3 and HIGH d_R**!
    rng = random.Random(2026)
    summary = {}
    for v in (21, 22, 23):
        print(f"\n--- v = {v} (n={n}, m={m}) ---")
        # First check **exact** value of eval_c_counts at RANDOM-average (c_0..c_r) for r = 2, 3, 4!
        # Wait: AND test r = 4 where **sum_e |e cap R|** is maximized among c_3=c_4=0!
        # Build 60 random-nearly-regular hypergraphs (minimizing sum d(v)^2 + sum L_ij^2 = HARDEST for Pluhar!)
        worst_r = {2: 0.0, 3: 0.0, 4: 0.0}
        worst_all = 0.0
        for trial in range(40):
            # Greedy balanced hypergraph (each edge picks 5 vertices of lowest current degree!)
            deg = [0] * v
            edges = []
            e_set = set()
            for _ in range(m):
                for _attempt in range(50):
                    # Weighted pick favoring low degree
                    order = list(range(v))
                    rng.shuffle(order)
                    order.sort(key=lambda u: deg[u] + rng.random() * (0.5 if trial < 20 else 2.5))
                    e = tuple(sorted(order[:n]))
                    if e not in e_set:
                        e_set.add(e); edges.append(e)
                        for u in e: deg[u] += 1
                        break
            # Convert edges to bitmasks
            em = [sum(1 << u for u in e) for e in edges]
            best_v = {2: 99.0, 3: 99.0, 4: 99.0}
            for r in (2, 3, 4):
                # Sample all C(v,2), C(v,3), or 2000 random 4-subsets (focus on high-deg vertices too!)
                if r == 2:
                    subsets = itertools.combinations(range(v), 2)
                elif r == 3:
                    subsets = itertools.combinations(range(v), 3)
                else:
                    # Top-12 degree vertices C(12,4)=495 + 600 random!
                    top = sorted(range(v), key=lambda u: -deg[u])[:12]
                    subsets = list(itertools.combinations(top, 4)) + [tuple(rng.sample(range(v), 4)) for _ in range(600)]
                for R in subsets:
                    rmask = sum(1 << u for u in R)
                    cs = [0] * (r + 1)
                    for e in em:
                        cs[bin(e & rmask).count("1")] += 1
                    val = eval_c_counts(n, m, v, r, tuple(cs))
                    if val < best_v[r]:
                        best_v[r] = val
            for r in (2, 3, 4):
                worst_r[r] = max(worst_r[r], best_v[r])
            worst_all = max(worst_all, min(best_v.values()))
        print(f"  40 adversarial hypergraphs (max over H of min over R):")
        print(f"    r=2: {worst_r[2]:.6f} | r=3: {worst_r[3]:.6f} | r=4: {worst_r[4]:.6f} | min(r=2..4): {worst_all:.6f}")

        # NOW check **EXACT** `max_{H} min_{R}` for **r = 3** using a **DIFFERENTIAL** linear-program test!
        # Wait: for r = 2 (pos = 1, 2): ALL pairs {x, y} in V satisfy:
        #   - c_2(x,y) = L_{xy},  c_1(x,y) + 2*c_2(x,y) = d(x) + d(y),  c_0 = m - c_1 - c_2.
        #   Check for which (L_xy, d_x + d_y) pairs `eval_c_counts(5, 32, v, 2, (m - s + L, s - 2*L, L)) < 1.0`!!
        print(f"  Exact r=2 threshold table (minimum d_x + d_y giving < 1.0 for each L_xy):")
        r2_tab = {}
        for Lxy in range(0, 6):
            req_s = None
            for s in range(2 * Lxy, 33):
                if eval_c_counts(n, m, v, 2, (m - s + Lxy, s - 2 * Lxy, Lxy)) < 1.0:
                    req_s = s; break
            r2_tab[Lxy] = req_s
        print(f"    L_xy -> min (d_x + d_y): {r2_tab}")

        # WAIT A SECOND!! CHECK `r2_tab`!!
        # Average `d_x + d_y` = `2 * 160 / v` = 15.24 (v=21), 14.55 (v=22), 13.91 (v=23)!
        # If `r2_tab` says `min (d_x + d_y) <= 15` (even at `L_xy = 0, 1, 2`!), STOP EVERYTHING —
        # **WE JUST PROVED `m(5) >= 33` AT `v = 21` IN THREE LINES!!**
        # Also check **r = 3** threshold table (min `d_x + d_y + d_z` giving < 1.0 for `(c_3, c_2)`):
        print(f"  Exact r=3 threshold table (minimum sum_deg giving < 1.0 for (c3, c2)):")
        r3_tab = {}
        for c3 in (0, 1):
            for c2 in range(0, 6):
                req_s = None
                for s in range(2 * c2 + 3 * c3, 45):
                    c1 = s - 2 * c2 - 3 * c3
                    if c1 + c2 + c3 > m: break
                    if eval_c_counts(n, m, v, 3, (m - c1 - c2 - c3, c1, c2, c3)) < 1.0:
                        req_s = s; break
                r3_tab[f"({c3},{c2})"] = req_s
        print(f"    (c3,c2) -> min sum_deg: {r3_tab}")
        summary[str(v)] = {"worst_r": worst_r, "worst_all": worst_all, "r2_tab": r2_tab, "r3_tab": r3_tab}

        # ALSO CHECK **r = 4**!! Wait: **r = 4** puts ALL 4 vertices at `1..4`! They are ALL PERMANENT RED!
        # What is `eval_c_counts` for random-avg `(c0..c4)` at `r = 4`?!
        # And what is the exact **d_max^4** `r = 4` threshold table for `(c4=0, c3=0..1, c2=3..6)`?!
        print(f"  Exact r=4 threshold table (c4=0, min sum_deg giving < 1.0 for (c3, c2)):")
        r4_tab = {}
        for c3 in (0, 1, 2):
            for c2 in range(0, 8):
                req_s = None
                for s in range(2 * c2 + 3 * c3, 55):
                    c1 = s - 2 * c2 - 3 * c3
                    if c1 + c2 + c3 > m: break
                    if eval_c_counts(n, m, v, 4, (m - c1 - c2 - c3, c1, c2, c3, 0)) < 1.0:
                        req_s = s; break
                r4_tab[f"({c3},{c2})"] = req_s
        print(f"    (c3,c2) -> min sum_deg: {r4_tab}")
        summary[str(v)]["r4_tab"] = r4_tab

        # Check **EXACT** `max_{H} min_{R}` for **r = 4** using `min(sum_d - 2*c2 - 3*c3)` vs expected!
        e_d4 = 4 * m * n / v
        e_c4 = comb(4, 4) * m * comb(n, 4) / comb(v, 4)
        e_c3 = comb(4, 3) * m * comb(n, 3) / comb(v, 3) - 4 * e_c4
        e_c2 = comb(4, 2) * m * comb(n, 2) / comb(v, 2) - 3 * e_c3 - 6 * e_c4
        e_c1 = e_d4 - 2 * e_c2 - 3 * e_c3 - 4 * e_c4
        print(f"    r=4 avg: sum_deg={e_d4:.2f}, E[c2]={e_c2:.2f}, E[c3]={e_c3:.2f}, E[c4]={e_c4:.3f}, E[c1]={e_c1:.2f}")

    out_p = HERE / "probe8_propB_m5_deep_summary.json"
    out_p.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
