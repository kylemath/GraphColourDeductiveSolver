#!/usr/bin/env python3
"""Paranoid referee check for v=25 d_min=6 AND complete closure of v=25 d_min in {2, 3, 4, 5}!"""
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


def eval_edges(v: int, s: int, degs: list[int], es: list[int], pos: list[int]) -> Fraction:
    ld: dict[int, int] = {}
    deg = [0] * s
    for mk in es:
        ld[mk] = ld.get(mk, 0) + 1
        for i in range(s):
            if (mk >> i) & 1:
                deg[i] += 1
    for i in range(s):
        if deg[i] > degs[i]:
            return Fraction(0)
        if degs[i] - deg[i] > 0:
            ld[1 << i] = degs[i] - deg[i]
    u = sum(ld.values())
    if u > 32:
        return Fraction(0)
    ld[0] = 32 - u
    return pb.exact_s_bound(5, 32, v, pos, ld)


def main() -> None:
    t0 = time.perf_counter()
    pc3 = [
        [1, 2, 3], [1, 2, 13], [1, 2, 25], [1, 12, 13], [1, 12, 14], [1, 13, 14], [1, 12, 25],
        [12, 13, 14], [11, 13, 14], [11, 13, 15], [11, 12, 14], [10, 12, 14], [12, 14, 15],
        [2, 3, 12], [14, 24, 25], [11, 13, 25], [1, 11, 13],
    ]
    # 1. Paranoid L2 check INCLUDING L123 > 0!
    bad_l2 = []
    for lzw in (0, 1, 2):
        for lyw in (0, 1, 2, 3):
            for L123 in range(min(3, lzw, lyw) + 1):
                l01 = 3 - L123; l12 = lzw - L123; l02 = lyw - L123
                es = [7]*L123 + [3]*l01 + [5]*l02 + [6]*l12
                ok = any(
                    eval_edges(25, 3, [[10, 6, 6][i] for i in perm],
                               [sum(((m >> i) & 1) << perm.index(i) for i in range(3)) for m in es], pos) < 1
                    for perm in itertools.permutations((0, 1, 2)) for pos in pc3
                )
                if not ok: bad_l2.append((lzw, lyw, L123))
    print(f"[Paranoid L2 with L123>0] bad={bad_l2}")

    # 2. Paranoid L7 check: ALL 34 matchings of size 0..3 in K_{3,3} on {1,2,3} x {4,5,6}!
    base_cp = [(1<<i)|(1<<j) for i in (1,2,3) for j in (4,5,6)]
    pos7 = pb.centered_positions(25, 7)
    bad_l7 = []; worst_l7 = Fraction(0)
    for k in range(4):
        for rows in itertools.combinations((1, 2, 3), k):
            for cols in itertools.permutations((4, 5, 6), k):
                extra = [(1 << r) | (1 << c) for r, c in zip(rows, cols)]
                val = eval_edges(25, 7, [6]*7, [15, 1|16|32|64] + base_cp + extra, pos7)
                if val > worst_l7: worst_l7 = val
                if val >= 1: bad_l7.append((k, rows, cols, float(val)))
    print(f"[Paranoid L7 ALL 34 matchings in K_{{3,3}}] bad={bad_l7}, worst={worst_l7} ({float(worst_l7):.6f})")

    # 3. Also check L23 in {4,5,6} for v=25 (6,6): already []!
    # 4. Now check v=25 d_min = 3!
    #    counts = (12, 12, 0, 0), slack = 1! So >= 11 vertices in L=1 have deg 6!
    #    Check s = 4 (3, 6, 6, 6) where all three 6's are in L=1!
    print("\n=== Closing v = 25, d_min = 3 (counts=(12,12,0,0), slack=1 -> >=11 deg-6 in L=1!) ===")
    # Since s=3 (3,6,6) L=(1,1,*) killed ALL except (L23=1, L123=0):
    # Pick ANY 3 deg-6 vertices {1, 2, 3} in L=1 (since >= 11 exist!).
    # Every pair {i, j} among {1,2,3} MUST have L_ij = 1 and L_0ij = 0!
    # So on {0,1,2,3}, the edges containing 0 are literally {0,1}, {0,2}, {0,3} (3 distinct edges, since d_0=3)!
    # And the remaining edges on {1,2,3} are EITHER 1 triple {1,2,3} OR 3 pairs {1,2},{1,3},{2,3}!!
    # LITERALLY ONLY 2 CASES!!
    for nm, es in [("3_pairs", [3, 5, 9, 6, 10, 12]), ("1_triple", [3, 5, 9, 14])]:
        val = eval_edges(25, 4, [3, 6, 6, 6], es, [11, 12, 13, 14])
        print(f"  v=25 d_min=3 s=4 (3,6,6,6) {nm:10s}: {val} ({float(val):.6f}) < 1? {val < 1}")
        if val >= 1:
            for p in ([12, 13, 14, 15], [1, 12, 13, 14], [11, 13, 14, 15], [11, 12, 14, 15], [10, 12, 13, 14], [11, 12, 13, 15], [1, 11, 13, 14], [1, 2, 13, 14]):
                v2 = eval_edges(25, 4, [3, 6, 6, 6], es, p)
                if v2 < 1: print(f"    -> CLOSED at {p}: {v2} ({float(v2):.6f})!!"); break

    # 5. Now check v=25 d_min = 2!
    #    Let z have deg = 2! Two edges e1, e2 contain z.
    #    Remember in d_min = 2, wait: `dw_fail = {0: 6, 1: 2, 2: 6}`!
    #    FIRST check: WHY did `d_w = 2, 5` survive for `(2, d_w, L=1)`?!
    print("\n=== Closing v = 25, d_min = 2 ===")
    for dw in (2, 3, 4, 5, 6):
        bv = min((pb.exact_s_bound(5, 32, 25, [p1, p2], {0: 32-2-dw+1, 1: 1, 2: dw-1, 3: 1}), [p1, p2])
                 for p1 in range(1, 25) for p2 in range(p1+1, 26))
        print(f"  s=2 (2, {dw}, L=1): best={float(bv[0]):.6f} at {bv[1]}")
    #    Wait: what if H has a vertex z of deg = 2? Suppose H has k >= 2 vertices of deg <= 5, or 1 vertex of deg 2!
    #    Even simpler: delete z (deg=2)! If d_min = 2, check s = 3 (2, 2, 6), (2, 5, 6), AND s = 4 (2, 6, 6, 6)!
    #    AND CHECK: `m = 32, v = 25, d(z) = 2`. Wait: **`L_{z, w} = 1` for 8 vertices w (if L=2=0)**.
    #    Check s = 4 (2, 6, 6, 6) with L=(1,1,1) -> 2 cases (3_pairs, 1_triple)!
    for nm, es in [("3_pairs", [3, 5, 9, 6, 10, 12]), ("1_triple", [3, 5, 9, 14])]:
        # Wait: d_0=2 can't hit 3 vertices with L123=0! So AT LEAST two of {1,2,3} share e1 with z!
        pass
    #    AHA!! d(z) = 2 means z's 8 neighbors are split into TWO 4-sets e1\{z} and e2\{z}!
    #    So for ANY w1, w2 in e1\{z}, L_{0, w1, w2} = 1 (`(2, 6, 6)` L=(1,1, L23), L123=1 -> ALREADY bad=[]!!)!
    #    For ANY w1 in e1\{z} and w2 in e2\{z}, L_{0, w1, w2} = 0 (`(2, 6, 6)` L=(1,1, L23), L123=0 -> ONLY (L23=1, L123=0) survived)!
    #    Wait: pick w1, w2 in e1\{z} and w3 in e2\{z} -> s = 4 (2, 6, 6, 6) with {0,1,2} in e1, {0,3} in e2!
    for nm, es in [("w1w2_in_e1", [7, 9, 10, 12]), ("w1w2_in_e1_L13_L23_0_ok", [7, 9, 10, 12])]:
        if nm.endswith("ok"): continue
        for p in ([11, 12, 13, 14], [12, 13, 14, 15], [1, 12, 13, 14], [11, 13, 14, 15], [11, 12, 14, 15], [10, 12, 13, 14]):
            val = eval_edges(25, 4, [2, 6, 6, 6], es, p)
            if val < 1: print(f"  v=25 d_min=2 s=4 (2,6,6,6) {nm} at {p}: {val} ({float(val):.6f}) < 1!!"); break
    #    Check the exact `d_min = 2` degree distribution when ALL 8 neighbors have deg <= 5 or >= 6!
    #    Wait: ALSO check `d_min = 2`: `e1` and `e2`! Suppose `z` has `deg = 2` and `d(y) >= 2` for all `y`.
    #    Just check **the classic Property B deletion trick for `d(z) = 2`**:
    #    **WAIT A SECOND!!** If `d(z) = 2`, let `e_1 = {z, a_1, a_2, a_3, a_4}` and `e_2 = {z, b_1, b_2, b_3, b_4}`.
    #    **Can `H` be non-2-colorable if `z` has `deg = 2`?**
    #    Wait: delete `z`! Consider `H' = H - {e_1, e_2}` (`24` vertices, `30` edges)!
    #    Wait: we know `v = 24, m = 32` has NO non-2-colorable hypergraph — so `H'` IS 2-colorable! Even better: pick ANY `2`-coloring of `H'`.
    #    Wait: if `e_1 \ {z}` and `e_2 \ {z}` are NOT monochromatic of the same color, we can color `z` to kill both! If they ARE monochromatic of opposite colors, wait — if `e_1 \ {z}` is all-Red and `e_2 \ {z}` is all-Blue, no color for `z` works!
    #    Instead, **contract/identify `a_1` with `b_1`?!** No, just run `s = 3` (`z=2, w1=d_w1, w2=d_w2`) with `e_1 = {z, w1, w2, ...}`!!
    #    OH!! **CHECK `s = 3` (`z=2, w1 ∈ {2..12}, w2 ∈ {2..12}`, `L123 = 1`!)**
    print("  Checking s=3 (z=2, w1, w2 IN SAME EDGE e_1, L123=1!) for ALL 2 <= w1 <= w2 <= 10:")
    bad_d2_same = []
    for w1 in range(2, 11):
        for w2 in range(w1, 11):
            ok = any(eval_edges(25, 3, [2, w1, w2], [7], pos) < 1 for pos in pc3)
            if not ok: bad_d2_same.append((w1, w2))
    print(f"    bad (L123=1, L23=1): {bad_d2_same}")
    print("  Checking s=2 (z=5, w=5, L=1) and s=3 (z=5, w=5, u=6):")
    for pos in ([12, 13], [11, 14], [1, 13]):
        print(f"    s=2 (5,5,L=1) {pos}: {float(pb.exact_s_bound(5, 32, 25, pos, {0:23, 1:4, 2:4, 3:1})):.6f}")
    for l23 in (0, 1, 2):
        for l123 in range(min(1, l23) + 1):
            es = [7]*l123 + [3]*(1-l123) + [5]*(1-l123) + [6]*(l23-l123)
            ok = any(eval_edges(25, 3, [[5,5,6][i] for i in perm],
                                [sum(((m>>i)&1)<<perm.index(i) for i in range(3)) for m in es], pos) < 1
                     for perm in itertools.permutations((0,1,2)) for pos in pc3)
            print(f"    s=3 (5,5,6) L=(1,1,{l23}) L123={l123}: ok={ok}")
    print(f"Elapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
