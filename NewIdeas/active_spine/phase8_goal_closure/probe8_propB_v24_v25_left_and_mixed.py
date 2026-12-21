#!/usr/bin/env python3
"""
Phase VIII — Target 2A: Crack ALL remaining v = 24 and v = 25 gaps for m(5) >= 33 (n=5, m=32)!
Uses FULL position freedom in exact_s_bound (left-locked Permanent-Red, right-locked, non-adjacent,
and mixed left+center+right!) — pure exact Fraction!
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


def search_best_pos_s3(v: int, degs: list[int], es: list[int], pos_cands: list[list[int]]) -> tuple[bool, Fraction, list[int]]:
    bv = Fraction(99); bp: list[int] = []
    for p in itertools.permutations((0, 1, 2)):
        ds = [degs[i] for i in p]
        ep = [sum(((m >> i) & 1) << p.index(i) for i in range(3)) for m in es]
        for pos in pos_cands:
            val = eval_edges(v, 3, ds, ep, pos)
            if val < bv:
                bv = val; bp = pos
            if val < 1:
                return (True, val, pos)
    return (False, bv, bp)


def pos_cands_s3(v: int) -> list[list[int]]:
    cands = [
        [1, 2, 3], [1, 2, 4], [1, 2, 12], [1, 2, 13], [1, 2, v],
        [1, 11, 12], [1, 12, 13], [1, 12, 14], [1, 12, v],
        [v - 2, v - 1, v], [1, v - 1, v],
        pb.centered_positions(v, 3),
        [v // 2 - 2, v // 2, v // 2 + 2],
        [v // 2 - 1, v // 2 + 1, v // 2 + 2],
        [v // 2 - 1, v // 2, v // 2 + 2],
        [v // 2 - 2, v // 2, v // 2 + 1],
    ]
    out = []
    seen = set()
    for p in cands:
        tp = tuple(sorted(p))
        if len(set(tp)) == 3 and 1 <= tp[0] and tp[2] <= v and tp not in seen:
            seen.add(tp); out.append(list(tp))
    return out


def pos_cands_s4(v: int) -> list[list[int]]:
    cands = [
        [1, 2, 3, 4], [1, 2, 3, 12], [1, 2, 3, v],
        [1, 2, 12, 13], [1, 2, v - 1, v],
        [1, 11, 12, 13], [1, 11, 12, 14], [1, 12, 13, 14],
        [1, 11, 13, v],
        pb.centered_positions(v, 4),
        [v // 2 - 2, v // 2 - 1, v // 2 + 1, v // 2 + 2],
        [v // 2 - 2, v // 2, v // 2 + 1, v // 2 + 2],
        [v // 2 - 1, v // 2, v // 2 + 1, v // 2 + 3],
        [v // 2 - 3, v // 2 - 1, v // 2 + 1, v // 2 + 3],
        [v // 2 - 2, v // 2 - 1, v // 2, v // 2 + 2],
        [v // 2 - 1, v // 2, v // 2 + 2, v // 2 + 3],
        [v // 2 - 2, v // 2, v // 2 + 2, v // 2 + 4],
        [v - 3, v - 2, v - 1, v],
    ]
    out = []
    seen = set()
    for p in cands:
        tp = tuple(sorted(p))
        if len(set(tp)) == 4 and 1 <= tp[0] and tp[3] <= v and tp not in seen:
            seen.add(tp); out.append(list(tp))
    return out


def main() -> None:
    t0 = time.perf_counter()
    print("=== v=24 & v=25 Left/Mixed/Non-Adjacent Position Exploration (n=5, m=32) ===")

    # [1] v=24, d_min=6: (z=6, y in {7,8}, w=6) with L_zy=0, L_zw in {1,2}, L_yw in {0,1,2}
    print("\n--- [1] v=24 s=3 (z=6, y in {7,8}, w=6) L_zy=0 with FULL pos_cands_s3 ---")
    pc3_24 = pos_cands_s3(24)
    for dy in (7, 8):
        for lzw in (1, 2):
            for lyw in (0, 1, 2):
                es = [6] * lzw + [3] * lyw  # 0=y, 1=w, 2=z
                ok, bv, bp = search_best_pos_s3(24, [dy, 6, 6], es, pc3_24)
                print(f"  (y={dy}, w=6, z=6) L_zy=0, L_zw={lzw}, L_yw={lyw}: ok={ok} ({float(bv):.6f} at {bp})")

    # [2] v=24 s=4 (6,6,6,6) with 2 disjoint pairs L=2 + 4 pairs L=1
    print("\n--- [2] v=24 s=4 (6,6,6,6) 2 disj L=2 + 4x L=1 (and other L_ij=2 patterns) ---")
    pc4_24 = pos_cands_s4(24)
    es_2L2 = [3, 3, 12, 12, 5, 9, 6, 10]
    for nm, es in [
        ("2_disj_L2_4x_L1", es_2L2),
        ("2_adj_L2_4x_L1", [3, 3, 5, 5, 9, 6, 10, 12]),
        ("1_tri_1_L2_other_L1", [7, 3, 9, 10, 12]),  # triple 012, extra 01 -> L01=2, L02=1, L12=1, L*3=1
        ("3_L2_matching_plus_1", [3, 3, 12, 12, 5, 5, 9, 6, 10]),
        ("1_L2_5x_L1", [3, 3, 5, 9, 6, 10, 12]),
        ("all_6_L1", [3, 5, 9, 6, 10, 12]),
        ("1_L2_1_L0_4x_L1", [3, 3, 5, 9, 6, 10]),  # L23=0!
        ("2_L2_disj_0_L12_0", [3, 3, 12, 12, 5, 6, 10]),  # L03=0!
    ]:
        ok_any = False; bv = Fraction(99); bp: list[int] = []
        # Try distinct permutations of {0,1,2,3}
        for p in itertools.permutations((0, 1, 2, 3)):
            ep = [sum(((m >> i) & 1) << p.index(i) for i in range(4)) for m in es]
            for pos in pc4_24:
                val = eval_edges(24, 4, [6]*4, ep, pos)
                if val < bv:
                    bv = val; bp = pos
                if val < 1:
                    ok_any = True; break
            if ok_any:
                break
        print(f"  v=24 s=4 {nm:24s}: ok={ok_any} ({float(bv):.6f} at {bp})")

    # [3] v=24 d_min=2: exact (2,6,6) L=(1,1,1) with FULL pos_cands_s3!
    print("\n--- [3] v=24 s=3 (2,6,6) L=(1,1,1) FULL pos_cands_s3 ---")
    ok, bv, bp = search_best_pos_s3(24, [2, 6, 6], [3, 5, 6], pc3_24)
    print(f"  (2,6,6) L=(1,1,1): ok={ok} ({float(bv):.6f} at {bp})")

    # [4] v=25 s=2 (6, 6, L=0) with FULL pos (check [1, 2]!) and s=7 1_quad+pairs / 1_quad+1_tri+pairs!
    print("\n--- [4] v=25 s=2 (6, 6, L=0,1,2,3) at [1, 2] and [1, 25] ---")
    for L in (0, 1, 2, 3):
        ld = {0: 20 + L, 1: 6 - L, 2: 6 - L}
        if L: ld[3] = L
        for pos in ([1, 2], [1, 13], [12, 13], [11, 14]):
            val = float(pb.exact_s_bound(5, 32, 25, pos, ld))
            if val < 1.03:
                print(f"  v=25 (6,6,L={L}) {pos}: {val:.6f} {'<1!!' if val<1 else ''}")

    print("\n--- [5] v=25 s=7 linear spaces with left/mixed/non-adjacent positions ---")
    def try_s7(nm, es, pos_list):
        bv = Fraction(99); bp = []
        for pos in pos_list:
            val = eval_edges(25, 7, [6]*7, es, pos)
            if val < bv:
                bv = val; bp = pos
            if val < 1:
                print(f"  v=25 s=7 {nm:20s}: OK! {float(val):.6f} at {pos}")
                return
        print(f"  v=25 s=7 {nm:20s}: FAIL best={float(bv):.6f} at {bp}")

    s7_pos = [
        pb.centered_positions(25, 7),
        [1, 2, 3, 4, 12, 13, 14],
        [1, 2, 3, 4, 5, 6, 7],
        [1, 2, 11, 12, 13, 14, 15],
        [1, 2, 3, 11, 12, 13, 14],
        [8, 9, 10, 11, 12, 13, 14],
        [10, 11, 12, 13, 14, 15, 16],
        [7, 9, 11, 12, 13, 15, 17],
        [6, 8, 10, 12, 14, 16, 18],
        [9, 10, 11, 13, 14, 15, 16],
        [8, 10, 11, 12, 13, 14, 16],
    ]
    es_q = [15] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not (i<4 and j<4)]
    es_qt = [15, 1|16|32] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not (i<4 and j<4) and not ({i,j}<={0,4,5})]
    es_q2t = [15, 1|16|32, 2|16|64] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not (i<4 and j<4) and not ({i,j}<={0,4,5}) and not ({i,j}<={1,4,6})]
    es_5 = [31] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not (i<5 and j<5)]
    try_s7("1_quad+pairs", es_q, s7_pos)
    try_s7("1_quad+1_tri+pairs", es_qt, s7_pos)
    try_s7("1_quad+2_tri+pairs", es_q2t, s7_pos)
    try_s7("1_quint+pairs", es_5, s7_pos)
    # Also try shifting the quad vertices (0,1,2,3) to middle vs edges!
    es_q_mid = [(2|4|8|16)] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not ({i,j}<={1,2,3,4})]
    es_q_split = [(1|2|32|64)] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not ({i,j}<={0,1,5,6})]
    try_s7("1_quad_mid+pairs", es_q_mid, s7_pos)
    try_s7("1_quad_split+pairs", es_q_split, s7_pos)
    # Test pure s=6 (6,6,6,6,6,6) at [1..6] and [1,2,3,4,5,6] (wait: all-Red prefix of size 6!)
    print("\n--- [6] v=25 s=5,6,7,8 PURE LEFT [1..s] (Permanent-Red prefix of degree-6 vertices!) ---")
    for s in (4, 5, 6, 7, 8):
        es_all = [(1<<i)|(1<<j) for i in range(s) for j in range(i+1, s)]
        pos = list(range(1, s + 1))
        val = eval_edges(25, s, [6]*s, es_all, pos)
        print(f"  v=25 s={s} all_pairs at [1..{s}]: {float(val):.6f} {'<1!!' if val<1 else ''}")
    # Test v=25 s=6 with 1_quad+pairs at [1..6] vs centered!
    for nm, es in [
        ("1_quad+pairs", [15] + [(1<<i)|(1<<j) for i in range(6) for j in range(i+1,6) if not (i<4 and j<4)]),
        ("1_quint+pairs", [31] + [(1<<i)|(1<<j) for i in range(6) for j in range(i+1,6) if not (i<5 and j<5)]),
        ("1_quad_at_1234", [15] + [(1<<i)|(1<<j) for i in range(6) for j in range(i+1,6) if not (i<4 and j<4)]),
    ]:
        for pos in ([1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 12, 13], [1, 2, 3, 4, 5, 13], pb.centered_positions(25, 6)):
            val = eval_edges(25, 6, [6]*6, es, pos)
            if val < 1.03:
                print(f"  v=25 s=6 {nm:15s} {pos}: {float(val):.6f} {'<1!!' if val<1 else ''}")
    print(f"\nElapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
