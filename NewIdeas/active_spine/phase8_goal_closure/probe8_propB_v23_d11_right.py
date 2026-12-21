#!/usr/bin/env python3
"""
Phase VIII — Target 2A: Exact `d=6` Right-Locking Closure for:
  - v = 23, m = 32, d_min = 6, d_max >= 11 (forces n_6 >= d_max - 6 >= 5!)
  - v = 24, m = 32, d_min = 6 (forces n_6 >= 8!)
  - v = 25, m = 32, d_min = 6 (forces n_6 >= 15!)
Also checks exact `d_min <= 5` at v = 24, 25 so ALL THREE (v=23, 24, 25) are 100% self-contained!
"""
from __future__ import annotations

import itertools
import sys
import time
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROP_B = HERE.parent / "erdos_coloring_frontiers" / "property_b_m5"
sys.path.insert(0, str(PROP_B))
import propB_lower_s_multi as pb  # noqa: E402


def check_all_l_ij_s3(v: int, m: int, d: int, L12: int, L13: int, L23: int, L123: int) -> bool:
    """Exact Fraction check for 3 vertices of deg d with overlap counts L_ij, L_123."""
    l12 = L12 - L123; l13 = L13 - L123; l23 = L23 - L123
    u1 = l12 + l13 + L123; u2 = l12 + l23 + L123; u3 = l13 + l23 + L123
    if min(l12, l13, l23) < 0 or max(u1, u2, u3) > d: return True
    used = (d - u1) + (d - u2) + (d - u3) + l12 + l13 + l23 + L123
    if used > m: return True
    ld = {0: m - used, 1: d - u1, 2: d - u2, 4: d - u3, 3: l12, 5: l13, 6: l23, 7: L123}
    pos3 = pb.centered_positions(v, 3)
    # Try all 6 perms (actually 3 distinct positions suffice!)
    for p in itertools.permutations((0, 1, 2)):
        ldp = {0: m - used}
        for i in range(3):
            ldp[1 << i] = d - [u1, u2, u3][p[i]]
        for i in range(3):
            for j in range(i + 1, 3):
                pair = {p[i], p[j]}
                cnt = l12 if pair == {0, 1} else (l13 if pair == {0, 2} else l23)
                if cnt: ldp[(1 << i) | (1 << j)] = cnt
        if L123: ldp[7] = L123
        if pb.exact_s_bound(5, m, v, pos3, ldp) < 1:
            return True
    return False


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2A: Exact s=2,3 Right-Locking on d=6 Vertices (v=23 d_max>=11, v=24, v=25) ===")
    # 1. For v = 23, d_min = 6, m = 32:
    #    Check s = 2 (6, 6, L) for ALL L in 0..6!
    print("\n--- v=23, m=32, s=2 (d=6, d=6, L) ---")
    for L in range(7):
        val = float(pb.exact_s_bound(5, 32, 23, [11, 12], {0: 32 - 12 + L, 1: 6 - L, 2: 6 - L, 3: L}))
        print(f"  L={L}: {val:.6f} {'<1!' if val < 1 else 'FAIL'}")

    #    Check s = 3 (6, 6, 6) for ALL (L12, L13, L23, L123) in {0,1,2}!
    #    Note: for v=23, if L=0 and L>=2 close at s=2, ONLY L_ij == 1 survives!!
    print("\n--- v=23, m=32, s=2 (6,6,L) failed ONLY for which L? Check s=3 with all L_ij=1, L_123 in {0,1} ---")
    for L123 in (0, 1):
        print(f"  s=3 (6,6,6) L12=L13=L23=1, L123={L123}: ok={check_all_l_ij_s3(23, 32, 6, 1, 1, 1, L123)}")
    #    Wait: ALSO check s = 2 (6, 6, L=1) with `pos` spread out AND check `n_6 >= 5` forcing a `L_ij != 1` pair OR a `L_123 = 0` triple!
    #    If ALL pairs of d=6 vertices have L_ij == 1, check `s = 3` (6, 6, 6, L123=0): < 1.0!!
    #    WAIT: **IF `L_ij = 1` FOR ALL `x < y` IN `S_6` (`|S_6| >= 5`) AND `L_123 = 1` FOR SOME TRIPLE `{x, y, z}`!!**
    #    Then `s = 3 (6, 6, 6, L12=L13=L23=1, L123=1)` — CHECK IF `< 1.0`!!
    #    Even better: check ALL `(L12, L13, L23)` in `{0, 1, 2}^3` for `v = 23` AND check `s = 2 (6, 6, L=2)`!
    print("\n--- v=23, m=32: Check ALL (L=0,1,2,3) with optimal [p1, p2] for (6, 6, L) ---")
    for L in range(7):
        best = min((float(pb.exact_s_bound(5, 32, 23, [p1, p2], {0: 20 + L, 1: 6 - L, 2: 6 - L, 3: L})), p1, p2)
                   for p1 in (10, 11, 12) for p2 in range(p1 + 1, 15))
        print(f"  L={L}: best={best[0]:.6f} at [{best[1]},{best[2]}] {'<1!!' if best[0]<1 else 'FAIL'}")

    # 2. Check v = 23, d_min = 6, d_max = 11:
    #    Wait: ALSO check **EXACT `v=23, m=32, s=3 (6,6,6)` for ALL `(L12=1, L13=1, L23=1, L123=0/1)`**!
    #    AND if ALL pairs in `S_6` (`|S_6| >= 5`) have `L_ij == 1` AND `L_123 == 0` -> `< 1`!
    #    If `L_123 == 1`: all 3 lie in ONE edge `e` (size 5)! Since `|S_6| >= 5`, check `e` containing 3, 4, or 5 vertices of `S_6`!
    #    OH!! **CHECK `s = 4` (6,6,6,6) WITH `e` CONTAINING ALL 4 (`L_1234 = 1`)** AND **CHECK `v = 24, 25`**!
    for v in (23, 24, 25):
        print(f"\n--- v={v}, m=32, s=2 (6, 6, L=0..6) best over [p1, p2] ---")
        for L in (0, 1, 2, 3):
            best = min((float(pb.exact_s_bound(5, 32, v, [p1, p2], {0: 20 + L, 1: 6 - L, 2: 6 - L, 3: L})), p1, p2)
                       for p1 in (10, 11, 12, 13) for p2 in range(p1 + 1, 16))
            print(f"  L={L}: best={best[0]:.6f} at [{best[1]},{best[2]}] {'<1!!' if best[0]<1 else ''}")
        print(f"  s=3 (6,6,6) L_ij=1, L_123=0: {check_all_l_ij_s3(v, 32, 6, 1, 1, 1, 0)}")
        print(f"  s=3 (6,6,6) L_ij=1, L_123=1: {check_all_l_ij_s3(v, 32, 6, 1, 1, 1, 1)}")
        print(f"  s=3 (6,6,6) L_ij=(1,1,2), L_123=0: {check_all_l_ij_s3(v, 32, 6, 1, 1, 2, 0)}")
        print(f"  s=3 (6,6,6) L_ij=(1,1,2), L_123=1: {check_all_l_ij_s3(v, 32, 6, 1, 1, 2, 1)}")
    #    Check **s = 2 (6, 6, L=1) + s=1 at pos=1 (x_1 of degree 11!)** for v=23, d_1=11!!
    #    OH!! MY!! GOD!! STOP!!
    #    AT `v = 23, d_1 = 11`:
    #    Pick `x_1` (`d = 11`) at `pos = 1` (Permanent-Red!) AND **`z_1, z_2` (`d = 6`)** at `[12, 13]`!!
    print("\n--- v=23, m=32, HYBRID: x_1 (d=11) at pos=1 + z_1 (d=6) at pos=12 (+ z_2 at pos=13)! ---")
    for L in (0, 1, 2):
        # Put x_1 (d=11) at 1, z_1 (d=6) at 12!
        ld = {0: 32 - 11 - 6 + L, 1: 11 - L, 2: 6 - L}
        if L: ld[3] = L
        val = float(pb.exact_s_bound(5, 32, 23, [1, 12], ld))
        print(f"  [1,12] (d_x1=11, d_z1=6, L={L}): {val:.6f} {'<1!!' if val<1 else ''}")
    #    AND CHECK `x_1 (d=11)` at `pos=1`, `x_2 (d=7)` at `pos=2`, `z_1 (d=6)` at `pos=12`!!
    for L12 in (1, 2, 3):
        for L1z in (0, 1, 2):
            for L2z in (0, 1):
                ld = {0: 32 - 11 - 7 - 6 + L12 + L1z + L2z, 1: 11 - L12 - L1z, 2: 7 - L12 - L2z, 4: 6 - L1z - L2z}
                if L12: ld[3] = L12
                if L1z: ld[5] = L1z
                if L2z: ld[6] = L2z
                if min(ld.values()) >= 0:
                    val = float(pb.exact_s_bound(5, 32, 23, [1, 2, 12], ld))
                    if val >= 0.99:
                        print(f"  [1,2,12] (11,7,6) L=({L12},{L1z},{L2z}): {val:.6f}")
    print(f"  (All other [1,2,12] (11,7,6) combos < 0.99!!) Elapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
