#!/usr/bin/env python3
"""
Exact Rational Multi-Locked-Vertex (arbitrary s >= 1) Pluhar Greedy Coloring Lower Bound Engine!
Generalizes Grill & Linzmayer (arXiv:2403.05674v3) to arbitrary s locked vertices at positions pos[0..s-1]
with exact subset-edge-counts l_A (A subset of {0..s-1}).
First tests the canonical "pairwise-1, triple-0" (L_i = l, L_ij = 1, L_ijk = 0) configuration AND
generalized worst-case checks across all surviving v for (n, m)!
"""
from math import comb
from fractions import Fraction
import time


def exact_s_bound(n, m, v, pos, l_dict):
    """
    Exact rational upper bound on P(Pluhar greedy coloring fails) when s vertices {0..s-1}
    are locked at 1-indexed sorted positions pos[0] < pos[1] < ... < pos[s-1] in {1..v},
    and l_dict maps bitmask A in [0, 2^s) to number of edges e with e cap {0..s-1} == A.
    Returns exact Fraction.
    """
    s = len(pos)
    assert sum(l_dict.values()) == m
    U = v - s  # number of non-locked vertices
    pos_set = {p: i for i, p in enumerate(pos)}
    # Active non-zero types A
    active = [(A, cnt) for A, cnt in l_dict.items() if cnt > 0]

    # Precompute binomial coefficients for speed
    # For each position k in 1..v:
    total = Fraction(0)
    for k in range(1, v + 1):
        # Count locked positions strictly < k and strictly > k
        left_mask = 0
        right_mask = 0
        n_locked_left = 0
        n_locked_right = 0
        for i, p in enumerate(pos):
            if p < k:
                left_mask |= (1 << i)
                n_locked_left += 1
            elif p > k:
                right_mask |= (1 << i)
                n_locked_right += 1

        if k in pos_set:
            i = pos_set[k]
            bit_i = 1 << i
            L = (k - 1) - n_locked_left  # non-locked positions < k
            R = (v - k) - n_locked_right # non-locked positions > k
            assert L + R == U

            # p1: i is LAST in some edge of type A (i in A and (A & ~bit_i) subset of left_mask)
            p1 = Fraction(0)
            p2 = Fraction(0)
            left_types = []
            right_types = []
            for A, cnt in active:
                if not (A & bit_i):
                    continue
                remA = A ^ bit_i
                sz = bin(A).count("1")
                rem_u = n - sz
                if rem_u < 0:
                    continue
                if (remA & ~left_mask) == 0:
                    left_types.append((A, cnt, rem_u))
                    if L >= rem_u:
                        p1 += Fraction(cnt * comb(L, rem_u), comb(U, rem_u))
                if (remA & ~right_mask) == 0:
                    right_types.append((A, cnt, rem_u))
                    if R >= rem_u:
                        p2 += Fraction(cnt * comb(R, rem_u), comb(U, rem_u))

            # p3: ordered pair (e1 in left_types, e2 in right_types) disjoint off {i}
            p3 = Fraction(0)
            for A1, c1, r1 in left_types:
                if L < r1:
                    continue
                for A2, c2, r2 in right_types:
                    if R < r2 or U - r1 < r2:
                        continue
                    pairs = c1 * (c1 - 1) if A1 == A2 else c1 * c2
                    if pairs == 0:
                        continue
                    p3 += Fraction(pairs * comb(L, r1) * comb(R, r2),
                                   comb(U, r1) * comb(U - r1, r2))
            total += min(p1, p2, p3)
        else:
            # k is NON-LOCKED!
            L = (k - 1) - n_locked_left
            R = (v - k) - n_locked_right
            assert L + R == U - 1

            p1 = Fraction(0)
            p2 = Fraction(0)
            left_types = []
            right_types = []
            for A, cnt in active:
                sz = bin(A).count("1")
                rem_u = n - sz
                if rem_u <= 0:
                    continue  # edge has no non-locked vertices
                if (A & ~left_mask) == 0:
                    left_types.append((A, cnt, rem_u))
                    if L >= rem_u - 1:
                        p1 += Fraction(cnt * rem_u * comb(L, rem_u - 1),
                                       U * comb(U - 1, rem_u - 1))
                if (A & ~right_mask) == 0:
                    right_types.append((A, cnt, rem_u))
                    if R >= rem_u - 1:
                        p2 += Fraction(cnt * rem_u * comb(R, rem_u - 1),
                                       U * comb(U - 1, rem_u - 1))

            p3 = Fraction(0)
            for A1, c1, r1 in left_types:
                if L < r1 - 1:
                    continue
                for A2, c2, r2 in right_types:
                    if R < r2 - 1 or U - r1 < r2 - 1:
                        continue
                    pairs = c1 * (c1 - 1) if A1 == A2 else c1 * c2
                    if pairs == 0:
                        continue
                    p3 += Fraction(pairs * comb(L, r1 - 1) * comb(R, r2 - 1),
                                   U * comb(U - 1, r1 - 1) * comb(U - r1, r2 - 1))
            total += min(p1, p2, p3)
    return total


def centered_positions(v, s):
    """Place s locked vertices consecutively centered around (v+1)/2."""
    start = (v - s) // 2 + 1
    return list(range(start, start + s))


def canonical_l_dict(m, s, deg, pair_codeg=1):
    """
    Canonical configuration where every locked vertex has degree `deg`,
    every pair {i, j} has co-degree `pair_codeg` (0 or 1), and all triples have co-degree 0!
    """
    l = {}
    used = 0
    if pair_codeg > 0:
        for i in range(s):
            for j in range(i + 1, s):
                l[(1 << i) | (1 << j)] = pair_codeg
                used += pair_codeg
    for i in range(s):
        rem = deg - (s - 1) * pair_codeg
        if rem < 0:
            return None
        l[1 << i] = rem
        used += rem
    if used > m:
        return None
    l[0] = m - used
    return l


def schoenheim_lb(n, v):
    d = (v - 1 + n - 2) // (n - 1)
    return (v * d + n - 1) // n


def random_coloring_lb(n, v):
    a = v // 2
    b = v - a
    den = comb(a, n) + comb(b, n)
    if den == 0:
        return 10**9
    return (comb(v, n) + den - 1) // den


if __name__ == "__main__":
    # Quick probe on worst-case v for each target (n, m) across s = 1..8!
    # Also check how many min-degree vertices MUST exist by pigeonhole!
    cases = [
        (5, 31, 25, "Control m(5)>=32"),
        (5, 32, 25, "NEW m(5)>=33 (v=25)"),
        (5, 32, 24, "NEW m(5)>=33 (v=24)"),
        (5, 32, 23, "NEW m(5)>=33 (v=23)"),
        (5, 32, 22, "NEW m(5)>=33 (v=22)"),
        (5, 32, 21, "NEW m(5)>=33 (v=21)"),
        (6, 64, 42, "NEW m(6)>=65 (v=42)"),
        (6, 64, 41, "NEW m(6)>=65 (v=41)"),
        (6, 64, 40, "NEW m(6)>=65 (v=40)"),
        (7, 128, 73, "NEW m(7)>=129 (v=73)"),
        (7, 129, 73, "NEW m(7)>=130 (v=73)"),
        (8, 263, 120, "NEW m(8)>=264 (v=120)"),
        (8, 264, 120, "NEW m(8)>=265 (v=120)"),
        (8, 265, 120, "NEW m(8)>=266 (v=120)"),
        (9, 538, 193, "NEW m(9)>=539 (v=193)"),
        (9, 539, 193, "NEW m(9)>=540 (v=193)"),
        (9, 540, 193, "NEW m(9)>=541 (v=193)"),
        (9, 541, 193, "NEW m(9)>=542 (v=193)"),
    ]
    for n, m, v, label in cases:
        d_min = (v - 1 + n - 2) // (n - 1)
        excess = m * n - v * d_min
        min_dmin_verts = max(0, v - excess)
        avg_deg = m * n / v
        print(f"\n=== {label}: n={n}, m={m}, v={v}, d_min={d_min}, excess={excess}, >= {min_dmin_verts} verts of deg {d_min} ===")
        for s in [1, 2, 3, 4, 5, 6]:
            pos = centered_positions(v, s)
            # Test canonical (L_i=d_min, L_ij=1, L_ijk=0) AND (L_i=d_min, L_ij=0) if possible
            ld1 = canonical_l_dict(m, s, d_min, pair_codeg=1)
            if ld1 is not None:
                val = exact_s_bound(n, m, v, pos, ld1)
                mark = "  <-- < 1.0!!" if val < 1 else ""
                print(f"  s={s} (deg={d_min}, L_ij=1, L_ijk=0): {float(val):.6f}{mark}")
            # Also test deg = d_min + 1 if d_min + 1 <= avg_deg
            if d_min + 1 <= (m * n) // v:
                ld2 = canonical_l_dict(m, s, d_min + 1, pair_codeg=1)
                if ld2 is not None:
                    val2 = exact_s_bound(n, m, v, pos, ld2)
                    mark2 = "  <-- < 1.0!!" if val2 < 1 else ""
                    print(f"  s={s} (deg={d_min+1}, L_ij=1, L_ijk=0): {float(val2):.6f}{mark2}")
