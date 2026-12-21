#!/usr/bin/env python3
"""
Phase VIII — Target 2A: Crack v = 25 (n = 5, m = 32, |S_6| >= 15)!
Tests:
  1. s = 8 on S_6 for `1_quad+pairs`, `1_quad+1_tri+pairs`, `1_quad+2_tri+pairs`, `2_disj_quad+pairs`!
  2. d_min = 6, L_ij = 0 / L_ij = 2 / L_ij = 3!
  3. d_min <= 5 partitions!
"""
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
            if (mk >> i) & 1: deg[i] += 1
    for i in range(s):
        if deg[i] > degs[i]: return Fraction(0)
        if degs[i] - deg[i] > 0: ld[1 << i] = degs[i] - deg[i]
    u = sum(ld.values())
    if u > 32: return Fraction(0)
    ld[0] = 32 - u
    return pb.exact_s_bound(5, 32, v, pos, ld)


def main() -> None:
    t0 = time.perf_counter()
    print("=== v = 25 Crack Test (n=5, m=32, |S_6| >= 15!) ===")
    # [1] s = 8 linear spaces (all pairs L_ij = 1, max edge sz <= 4)!
    #     Note: if vertex i is in NO quad and NO triple, it has 7 pair edges -> impossible (deg=6)!
    #     So on s = 8, EVERY vertex must lie in at least 1 edge of size >= 3!
    #     Check canonical linear spaces on 8 vertices with deg <= 6:
    print("\n--- [1] v=25 s=8 linear spaces (deg<=6, L_ij=1, sz<=4) ---")
    def complete_pairs(s, big_edges):
        covered = set()
        for m in big_edges:
            for i in range(s):
                if not ((m >> i) & 1): continue
                for j in range(i + 1, s):
                    if (m >> j) & 1:
                        assert (i, j) not in covered
                        covered.add((i, j))
        es = list(big_edges)
        for i in range(s):
            for j in range(i + 1, s):
                if (i, j) not in covered:
                    es.append((1 << i) | (1 << j))
        return es

    pos8 = [pb.centered_positions(25, 8), [1, 10, 11, 12, 13, 14, 15, 16], [8, 9, 10, 11, 13, 14, 15, 16],
            [9, 10, 11, 12, 13, 14, 15, 16], [8, 9, 10, 11, 12, 13, 14, 15]]
    for nm, big in [
        ("2_disj_quad", [15, 240]),
        ("1_quad+1_tri_disj", [15, 16|32|64]),
        ("1_quad+2_tri_hit", [15, 1|16|32, 2|64|128]),
        ("1_quad+4_tri_cover", [15, 16|32|64, 1|16|128]),  # check deg
        ("2_quad_hit1", [15, 1|16|32|64]),
        ("4_tri_2pair", [7, 56, 1|64|128]),
        ("3_disj_tri", [7, 56, 1|64|128]),  # 012, 345, 067 -> deg(0)=6!
        ("4_disj_tri_no", [7, 56, 1|64|128, 8|64|0]),
    ]:
        if nm == "4_disj_tri_no": continue
        if nm == "4_tri_2pair": continue
        try:
            es = complete_pairs(8, big)
        except AssertionError:
            continue
        # check max deg
        dg = [sum(1 for m in es if (m >> i) & 1) for i in range(8)]
        if max(dg) > 6 or len(es) + sum(6 - d for d in dg) > 32:
            print(f"  {nm:22s}: SKIP (dg={dg}, used={len(es)+sum(6-d for d in dg)})")
            continue
        bv = Fraction(99); bp = None
        for p in pos8:
            val = eval_edges(25, 8, [6]*8, es, p)
            if val < bv: bv = val; bp = p
            if val < 1: break
        print(f"  s=8 {nm:20s}: dg={dg} best={float(bv):.6f} at {bp} {'<1!!' if bv<1 else 'FAIL'}")

    # [2] Check v=25 s=3 (6,6,6) with L_ij in {0, 1, 2}!
    print("\n--- [2] v=25 s=3 (6,6,6) with L=0 or L=2! ---")
    pc3 = [[1, 2, 3], [1, 2, 13], [1, 12, 13], [12, 13, 14], [11, 13, 14], [11, 13, 15], [1, 2, 25]]
    for l12, l13, l23 in [(0,0,0),(0,0,1),(0,0,2),(0,1,1),(0,1,2),(0,2,2),(1,1,2),(1,2,2),(2,2,2),(1,1,1)]:
        for L123 in range(min(l12, l13, l23) + 1):
            l12x, l13x, l23x = l12 - L123, l13 - L123, l23 - L123
            if max(l12x+l13x+L123, l12x+l23x+L123, l13x+l23x+L123) > 6: continue
            es = [7]*L123 + [3]*l12x + [5]*l13x + [6]*l23x
            ok = False; bv = Fraction(99); bp = None
            for perm in itertools.permutations((0, 1, 2)):
                ep = [sum(((m >> i) & 1) << perm.index(i) for i in range(3)) for m in es]
                for p in pc3:
                    val = eval_edges(25, 3, [6]*3, ep, p)
                    if val < bv: bv = val; bp = p
                    if val < 1: ok = True; break
                if ok: break
            print(f"  (6,6,6) L=({l12},{l13},{l23}) L123={L123}: ok={ok} ({float(bv):.6f} at {bp})")

    # [3] Check v=25 s=2 (6, 10, L=3) at ALL [p1, p2]!
    ld = {0: 32 - 16 + 3, 1: 3, 2: 7, 3: 3}
    bv = min((pb.exact_s_bound(5, 32, 25, [p1, p2], ld), [p1, p2]) for p1 in range(1, 25) for p2 in range(p1+1, 26))
    print(f"\n--- [3] v=25 (6, 10, L=3) best over ALL [p1, p2]: {float(bv[0]):.6f} at {bv[1]} ---")
    print(f"Elapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
