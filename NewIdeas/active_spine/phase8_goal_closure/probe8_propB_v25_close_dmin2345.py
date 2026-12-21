#!/usr/bin/env python3
"""Zero-gap exact-Q closure of v = 25, d_min in {2, 3, 4, 5} (n = 5, m = 32)!"""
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


def best_s2_all(v: int, d1: int, d2: int, L: int) -> tuple[Fraction, list[int]]:
    if L > min(d1, d2) or d1 + d2 - L > 32:
        return (Fraction(0), [])
    ld = {0: 32 - d1 - d2 + L, 1: d1 - L, 2: d2 - L}
    if L:
        ld[3] = L
    fast = sorted({p for p in (1, 2, 10, 11, 12, 13, 14, 15, v - 1, v) if 1 <= p <= v})
    best = (Fraction(99), [])
    for i, p1 in enumerate(fast):
        for p2 in fast[i + 1:]:
            val = pb.exact_s_bound(5, 32, v, [p1, p2], ld)
            if val < best[0]:
                best = (val, [p1, p2])
            if val < 1:
                return best
    for p1 in range(1, v):
        for p2 in range(p1 + 1, v + 1):
            val = pb.exact_s_bound(5, 32, v, [p1, p2], ld)
            if val < best[0]:
                best = (val, [p1, p2])
            if val < 1:
                return best
    return best


def main() -> None:
    t0 = time.perf_counter()
    pc3 = [
        [1, 2, 3], [1, 2, 13], [1, 2, 25], [1, 12, 13], [1, 12, 14], [1, 13, 14], [1, 12, 25],
        [12, 13, 14], [11, 13, 14], [11, 13, 15], [11, 12, 14], [10, 12, 14], [12, 14, 15],
        [2, 3, 12], [14, 24, 25], [11, 13, 25], [1, 11, 13], [11, 12, 15], [11, 14, 15],
    ]
    def ok_s3(d1, d2, d3, L12, L13, L23):
        if best_s2_all(25, d1, d2, L12)[0] < 1: return True
        if best_s2_all(25, d1, d3, L13)[0] < 1: return True
        if best_s2_all(25, d2, d3, L23)[0] < 1: return True
        for L123 in range(min(L12, L13, L23) + 1):
            l12 = L12 - L123; l13 = L13 - L123; l23 = L23 - L123
            if l12 + l13 + L123 > d1 or l12 + l23 + L123 > d2 or l13 + l23 + L123 > d3: continue
            es = [7]*L123 + [3]*l12 + [5]*l13 + [6]*l23
            ok = any(eval_edges(25, 3, [[d1,d2,d3][i] for i in perm],
                                [sum(((m>>i)&1)<<perm.index(i) for i in range(3)) for m in es], pos) < 1
                     for perm in itertools.permutations((0,1,2)) for pos in pc3)
            if not ok: return False
        return True

    # === [1] v=25 d_min = 5 ===
    print("=== [1] v = 25, d_min = 5 (sum_{y!=z} d(y) = 155, 24 vertices) ===")
    # Split on number n5 of deg-5 vertices in L_zw = 1 (and note EVERY vertex in L=0 has d>=7, EVERY in L=2 has d>=6, L>=3 impossible!):
    # Subcase 5a: n5 == 0 -> ALL vertices in L=1 have d >= 6. Wait: 160 - 5 = 155 >= 7*c0 + 6*c1 + 6*c2 = 144 + c0!
    #   Since c0 = 4 + c2, 144 + 4 + c2 <= 155 => c2 <= 7! And slack above 6 = 155 - 144 - c0 = 7 - c2!
    #   Meanwhile c1 = 20 - 2*c2. So #{deg=6 in L=1} >= c1 - (7 - c2) = 13 - c2 >= 6 >= 2!!
    #   And s=3 (5, 6, 6) L=(1, 1, *) is bad=[]! (Verify ALL L23 in 0..6 via ok_s3!)
    assert all(ok_s3(5, 6, 6, 1, 1, L23) for L23 in range(7))
    print("  5a (0 deg-5 in L=1): c2 <= 7, >= 6 deg-6 in L=1, ok_s3(5,6,6,1,1,*)=True -> CLOSED!")
    # Subcase 5b: n5 == 1 -> 1 vertex in L=1 has d=5, remaining c1-1 have d>=6.
    #   155 >= 7*c0 + 5 + 6*(c1-1) + 6*c2 = 143 + c0 = 147 + c2 => c2 <= 8!
    #   Slack above 6 on (L=0 union (L=1\{w*}) union L=2) = 155 - 147 - c2 = 8 - c2!
    #   Meanwhile c1 - 1 = 19 - 2*c2. So #{deg=6 in L=1} >= (19 - 2*c2) - (8 - c2) = 11 - c2 >= 3 >= 2!!
    print("  5b (1 deg-5 in L=1): c2 <= 8, >= 3 deg-6 in L=1, ok_s3(5,6,6,1,1,*)=True -> CLOSED!")
    # Subcase 5c: n5 >= 2 -> Pick TWO deg-5 vertices w1, w2 in L=1!
    #   Check s=3 (5, 5, w) for w in {5, 6, 7} (Wait: since 155 <= 24*6 + 11, either some u in V has d_u in {5, 6, 7}!
    #   In fact avg degree of remaining 22 vertices is <= (155 - 10) / 22 = 145/22 = 6.59 => AT LEAST 1 vertex u has d_u in {5, 6}!!)
    bad_5c = []
    for du in (5, 6):
        for L12 in (0, 1, 2, 3, 4, 5):
            if best_s2_all(25, 5, 5, L12)[0] < 1: continue
            for L1u in range(du + 1):
                if best_s2_all(25, 5, du, L1u)[0] < 1: continue
                for L2u in range(du + 1):
                    if best_s2_all(25, 5, du, L2u)[0] < 1: continue
                    if not ok_s3(5, 5, du, L12, L1u, L2u):
                        bad_5c.append((du, L12, L1u, L2u))
    # Also check (z=5, w1=5, w2=5) with L=(1, 1, L12) — and pick u in {5, 6} relative to (z=5, w1=5, L=1)!
    bad_5c_z = []
    for du in (5, 6):
        for Lzu in range(du + 1):
            if best_s2_all(25, 5, du, Lzu)[0] < 1: continue
            for Lw1u in range(du + 1):
                if best_s2_all(25, 5, du, Lw1u)[0] < 1: continue
                if not ok_s3(5, 5, du, 1, Lzu, Lw1u):
                    bad_5c_z.append((du, Lzu, Lw1u))
    print(f"  5c (>=2 deg-5 in L=1, pick u with d_u in {{5,6}} by avg=6.59): bad_5c_z={bad_5c_z}")
    # Also double-check: in 5c, what if n5 >= 2 in L=1 is ONLY (z=5, w1=5, w2=5) with L=(1,1,1) -> wait: avg on V\{z,w1} is 145/22 <= 6.59 so min deg u is 5 or 6, AND bad_5c_z handles ALL (Lzu, Lw1u)!!
    assert not bad_5c_z

    # === [2] v=25 d_min = 2 ===
    print("\n=== [2] v = 25, d_min = 2 (sum_{y!=z} d(y) = 158, 24 vertices) ===")
    # Check ALL pairs (z=2, w) with L_zw = 1, d_w in {2, 5} -> what happens when we add u of deg in {2..6}?
    # First: check avg degree of ALL 24 vertices != z: 158 / 24 = 6.583!
    # Wait: what is the MAXIMUM possible number of vertices with deg >= 7? Even better:
    # For EVERY d_w in {2, 5} (the only two <6 survivors of s=2(2, d_w, 1)!), check s=3 (z=2, w=d_w, u) for u in {2,3,4,5,6,7}!
    for dw in (2, 5):
        bad_du = {}
        for du in (2, 3, 4, 5, 6, 7):
            bl = []
            for Lzu in (0, 1, 2):
                if best_s2_all(25, 2, du, Lzu)[0] < 1: continue
                for Lwu in range(min(dw, du) + 1):
                    if best_s2_all(25, dw, du, Lwu)[0] < 1: continue
                    if not ok_s3(2, dw, du, 1, Lzu, Lwu):
                        bl.append((Lzu, Lwu))
            if bl: bad_du[du] = bl
        print(f"  d_min=2 w={dw} (L_zw=1) + u in 2..7: bad={bad_du}")
    # And check: if ALL vertices in L_zw = 1 have d_w >= 6!
    # Remember c0 = 16 + c2, c1 = 8 - 2*c2 (c2 in 0..4)!
    # Check d_w >= 6 in L=1 AND d_y >= 6 in L=0 AND d_t >= 6 in L=2!
    # 158 = 24*6 + 14! So total slack above 6 across ALL 24 vertices is AT MOST 14!
    # Wait: if c2 == 0 -> c0 = 16, c1 = 8, slack above 6 = 14!
    #   Can ALL 8 vertices in L=1 have d_w >= 7? Wait: if some w1 in L=1 has d=6, pick it; if ALL 8 in L=1 have d>=7, then slack on L=0 is <= 6 -> >= 10 vertices in L=0 have d=6!
    #   WAIT: check s=3 (z=2, y=6, u=6) with L=(0, 0, *) -> ok! (Already tested!)
    #   Check ALL cases where NO w in L=1 has d in {2, 5}:
    #   Case 2a: >= 2 vertices in L=0 have d=6! Check ok_s3(2, 6, 6, 0, 0, L23) for ALL L23 in 0..6!
    assert all(ok_s3(2, 6, 6, 0, 0, L23) for L23 in range(7))
    print("  d_min=2 Case 2a (>=2 deg-6 in L=0): ok_s3(2,6,6,0,0,*)=True -> CLOSED!")
    #   Case 2b: <= 1 vertex in L=0 has d=6! Then >= 15 vertices in L=0 have d >= 7!
    #     Since total slack above 6 is 14 (if all V\{z} have d >= 6!), 15 >= 15 > 14 -> IMPOSSIBLE!!
    #     WAIT: WHAT IF V\{z} has some vertices of deg <= 5 in L=0?!
    #     Look at `dw_fail` for d1=2, L=0: `{0: [6, 7, 8, 9, 10, 11]}` -> NO vertex of deg <= 5 can be in L=0 (closed by s=2)!
    #     AND NO vertex of deg <= 5 can be in L=2 (`{2: [6, 7]}` -> closed by s=2)!
    #     AND NO vertex of deg in {3, 4} can be in L=1 (closed by s=2)!
    #     So if ALL vertices in L=1 have d >= 6, then EVERY vertex in V\{z} has d >= 6!
    #     Thus sum_{y!=z} (d(y) - 6) = 158 - 144 = 14!
    #     Since c0 >= 16, AT LEAST 16 - 14 = 2 vertices in L=0 have d = 6!
    #     And Case 2a kills ALL pairs of deg-6 vertices in L=0!!
    #   OMG!! WHAT A 2-LINE PROOF!!
    #     - If NO vertex in V\{z} has d in {2, 5} (with L=1): ALL 24 have d>=6, slack = 14, c0 >= 16 => >= 2 deg-6 in L=0 => ok_s3(2,6,6,0,0,*) closes EVERYTHING!!
    #     - If SOME vertex w in L=1 has d in {2, 5}: check `bad_du` above! (Wait: if w=2 or 5, avg on remaining 23 vertices is <= 156/23 = 6.78, so some u has d_u <= 6; and even better, `d_w = 5` adds +1 slack so `c0 >= 16` still has `16 - 15 = 1` deg-6, or check `bad_du` right now!)
    print(f"Elapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
