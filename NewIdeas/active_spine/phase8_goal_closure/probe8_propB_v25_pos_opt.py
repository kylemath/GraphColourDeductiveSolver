#!/usr/bin/env python3
"""Optimize positions `pos` AND subsets for the 3 remaining v=25, d_min=6 blockers!"""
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


def opt_pos(v: int, s: int, degs: list[int], es: list[int], pos0: list[int] | None = None,
            starts: int = 8) -> tuple[Fraction, list[int]]:
    """Coordinate-descent exact position optimizer (pure exact Fraction!)."""
    best_v = Fraction(99); best_p: list[int] = []
    init_list = [
        pb.centered_positions(v, s),
        list(range(1, s + 1)),
        list(range(v - s + 1, v + 1)),
        [1] + pb.centered_positions(v, s - 1),
        [1, 2] + pb.centered_positions(v, s - 2),
        list(range(1, v + 1, max(1, v // s)))[:s],
        [1] + pb.centered_positions(v, s - 2) + [v],
        [1, 2] + pb.centered_positions(v, s - 4) + [v - 1, v] if s >= 4 else pb.centered_positions(v, s),
    ]
    if pos0 is not None:
        init_list.insert(0, pos0)
    for p_init in init_list[:starts]:
        p = sorted(set(p_init))
        if len(p) != s or p[0] < 1 or p[-1] > v:
            continue
        cur = eval_edges(v, s, degs, es, p)
        if cur < best_v: best_v = cur; best_p = list(p)
        if cur < 1: return (cur, p)
        for _ in range(3):
            improved = False
            for i in range(s):
                used = set(p) - {p[i]}
                for q in range(1, v + 1):
                    if q in used or q == p[i]: continue
                    p2 = sorted(used | {q})
                    val = eval_edges(v, s, degs, es, p2)
                    if val < cur:
                        cur = val; p = p2; improved = True
                        if cur < best_v: best_v = cur; best_p = list(p)
                        if cur < 1: return (cur, p)
            if not improved:
                break
    return (best_v, best_p)


def main() -> None:
    t0 = time.perf_counter()
    print("=== v = 25 Position-Optimized Check on the 3 Remaining Blockers ===")
    # 1. s=3 (y=7, z=6, w=6) L_zy=0, L_zw=1, L_yw=1 — check ALL 6 perms + coordinate descent!
    print("\n--- [1] s=3 (y=7, z=6, w=6) L_zy=0, L_zw=1, L_yw=1 ---")
    for p in itertools.permutations((0, 1, 2)):
        ds = [[7, 6, 6][i] for i in p]
        ep = [sum(((m >> i) & 1) << p.index(i) for i in range(3)) for m in [6, 3]]
        vv, pp = opt_pos(25, 3, ds, ep)
        print(f"  perm={p} ds={ds}: {float(vv):.6f} at {pp}")
        if vv < 1: break

    # 2. s=6 2_quad_hit2 ({0,1,2,3} & {0,1,4,5}, all deg=6) — try permutations of (0,1) vs (2,3,4,5) + coord descent!
    print("\n--- [2] s=6 2_quad_hit2 ({0,1,2,3} & {0,1,4,5}) ---")
    base_2q2 = [15, 3 | 16 | 32] + [(1<<i)|(1<<j) for i in (2,3) for j in (4,5)]
    for nm, p in [
        ("01_left", (0, 1, 2, 3, 4, 5)),
        ("01_mid", (2, 3, 0, 1, 4, 5)),
        ("01_split", (0, 2, 3, 4, 5, 1)),
    ]:
        ep = [sum(((m >> i) & 1) << p.index(i) for i in range(6)) for m in base_2q2]
        vv, pp = opt_pos(25, 6, [6]*6, ep)
        print(f"  {nm:10s}: {float(vv):.6f} at {pp}")
        if vv < 1: break
    # Also check ALL subsets of 2_quad_hit2 (s=5, s=4)!
    for sub_nm, es_sub, s_sub in [
        ("s4_quad+L2", [15, 3], 4),
        ("s5_quad+01_4", [15, 3 | 16, 4 | 16, 8 | 16], 5),
        ("s5_quad+01_4+L2_24", [15, 3 | 16, 4 | 16, 4 | 16, 8 | 16], 5),
    ]:
        vv, pp = opt_pos(25, s_sub, [6]*s_sub, es_sub)
        print(f"  {sub_nm:20s}: {float(vv):.6f} at {pp}")
    # Also check s=7: 2_quad_hit2 + 1 vertex `6` from S_6! (6 connects to all of 0..5!)
    es_2q2_plus1 = base_2q2 + [(64 | (1 << i)) for i in range(6)]
    vv, pp = opt_pos(25, 7, [6]*7, es_2q2_plus1)
    print(f"  s7_2q2+1_pairs      : {float(vv):.6f} at {pp}")

    # 3. s=7 2_quad_hit1 ({0,1,2,3} & {0,4,5,6}) with 1_tri_124 and 1_quad_1245!
    print("\n--- [3] s=7 2_quad_hit1 with 1_tri_124 and 1_quad_1245 (coord descent + subsets!) ---")
    base_cp = [(1<<i)|(1<<j) for i in (1,2,3) for j in (4,5,6)]
    es_t = [15, 1|16|32|64, 2|4|16] + [m for m in base_cp if m not in (2|16, 4|16)]
    es_q = [15, 1|16|32|64, 2|4|16|32] + [m for m in base_cp if m not in (2|16, 2|32, 4|16, 4|32)]
    for nm, es in [("1_tri_124", es_t), ("1_quad_1245", es_q)]:
        vv, pp = opt_pos(25, 7, [6]*7, es)
        print(f"  s7 {nm:14s}: {float(vv):.6f} at {pp}")
    # Drop vertex 0? No, drop 3 and 6 from 1_quad_1245 -> s=5: {0,1,2} in Q1, {0,4,5} in Q2, {1,2,4,5} in Q3!
    es_q_s5 = [7, 1|8|16, 2|4|8|16]  # 012, 034, 1234!
    vv, pp = opt_pos(25, 5, [6]*5, es_q_s5)
    print(f"  s5_3_4edges_drop36  : {float(vv):.6f} at {pp}")
    # Drop vertex 3 -> s=6: {0,1,2}, {0,4,5,6}, {1,2,4,5}, (1,6), (2,6)
    es_q_s6 = [7, 1|8|16|32, 2|4|8|16, 2|32, 4|32]
    vv, pp = opt_pos(25, 6, [6]*6, es_q_s6)
    print(f"  s6_1_quad_drop3     : {float(vv):.6f} at {pp}")
    # Drop vertex 3 from 1_tri_124 -> s=6: {0,1,2}, {0,4,5,6}, {1,2,4}, 15,16,25,26
    es_t_s6 = [7, 1|8|16|32, 2|4|8, 2|16, 2|32, 4|16, 4|32]
    vv, pp = opt_pos(25, 6, [6]*6, es_t_s6)
    print(f"  s6_1_tri_drop3      : {float(vv):.6f} at {pp}")
    print(f"\nElapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
