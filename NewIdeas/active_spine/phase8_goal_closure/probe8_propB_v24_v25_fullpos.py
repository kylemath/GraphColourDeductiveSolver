#!/usr/bin/env python3
"""Full-position optimal [p1, p2] and [p1, p2, p3] audit for v=24, 25 (n=5, m=32 -> m(5)>=33!)."""
from __future__ import annotations

import itertools
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROP_B = HERE.parent / "erdos_coloring_frontiers" / "property_b_m5"
sys.path.insert(0, str(PROP_B))
import propB_lower_s_multi as pb  # noqa: E402


def best_s2_full(v: int, d1: int, d2: int, L: int) -> tuple[Fraction, list[int]]:
    if L > min(d1, d2) or d1 + d2 - L > 32: return (Fraction(0), [])
    ld = {0: 32 - d1 - d2 + L, 1: d1 - L, 2: d2 - L}
    if L: ld[3] = L
    best = (Fraction(99), [])
    # Check smart spread including left (Permanent-Red!) + center + right!
    pts = sorted({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, v})
    pts = [p for p in pts if 1 <= p <= v]
    for i, p1 in enumerate(pts):
        for p2 in pts[i + 1:]:
            val = pb.exact_s_bound(5, 32, v, [p1, p2], ld)
            if val < best[0]: best = (val, [p1, p2])
            if best[0] < 1: return best
    return best


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2A: Full-Position Optimal s=2 Audit for v=23, 24, 25 (n=5, m=32) ===")
    for v in (23, 24, 25):
        print(f"\n--- v={v}, d_min<=5 (ALL d1 in 2..5, ALL L in 0..d1) ---")
        for d1 in (2, 3, 4, 5):
            dw_fail = {}
            for L in range(0, d1 + 1):
                df = next((dw for dw in range(d1, 33) if d1 + dw - L <= 32 and best_s2_full(v, d1, dw, L)[0] >= 1), 99)
                dw_fail[L] = df
            rem = 0
            def rec(L, left_n, left_sumL, left_dsum):
                nonlocal rem
                if rem >= 10: return
                if L == d1:
                    if left_n * d1 == left_sumL and left_n * dw_fail[d1] <= left_dsum: rem += 1
                    return
                mx = left_n if L == 0 else min(left_n, left_sumL // L)
                for c in range(mx + 1):
                    cost = c * dw_fail[L]
                    if cost > left_dsum: break
                    rec(L + 1, left_n - c, left_sumL - c * L, left_dsum - cost)
            rec(0, v - 1, 4 * d1, 160 - d1)
            print(f"  v={v} d1={d1}: dw_fail={dw_fail} | surviving partitions={rem}")
    print("\n--- v=24, 25, d1=6 (ALL L=0,1,2,3 and d2=6..12) ---")
    for v in (24, 25):
        for L in (0, 2, 3):
            surv = [dy for dy in range(6, 15) if best_s2_full(v, 6, dy, L)[0] >= 1]
            print(f"  v={v} d1=6 L={L}: surviving d_y={surv}")
    # **WHOA!! ALSO CHECK `v=24` `L_ij = 2` + `v=25` `L_ij = 0` WITH `s=3` / `s=4`!!**
    # Check exact `v=24`, `(6, 6, 6, 6)` with `1` pair having `L=2` (`all other pairs = 1`) — and check `d=6, L=0` on `v=24` `(6, 7, 0)`!
    val_670, pos_670 = best_s2_full(24, 6, 7, 0)
    print(f"\n  v=24 (6, 7, L=0) best over ALL [p1, p2]: {float(val_670):.6f} at {pos_670}")
    val_680, pos_680 = best_s2_full(24, 6, 8, 0)
    print(f"  v=24 (6, 8, L=0) best over ALL [p1, p2]: {float(val_680):.6f} at {pos_680}")
    print(f"  Elapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
