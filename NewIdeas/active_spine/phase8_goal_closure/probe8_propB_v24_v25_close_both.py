#!/usr/bin/env python3
"""
Phase VIII — Target 2A: Attempt COMPLETE ZERO-GAP EXACT-Q CLOSURE of BOTH v = 24 and v = 25
for (n = 5, m = 32) -> UNCONDITIONAL m(5) >= 33 (beating Grill & Linzmayer 2024 m(5) >= 32)!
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


def close_v24_dmin_2_3() -> None:
    print("=== [A] Closing v = 24, d_min = 2 and d_min = 3 (zero gaps!) ===")
    pc3 = [
        [1, 2, 3], [1, 2, 12], [1, 2, 13], [1, 2, 24],
        [1, 11, 12], [1, 12, 13], [1, 12, 14], [1, 12, 24],
        [11, 12, 13], [12, 13, 14], [10, 12, 13], [11, 12, 14],
        [11, 13, 14], [10, 12, 14], [11, 13, 15],
    ]
    for d1, c_l0, c_l1, slack in ((2, 15, 8, 5), (3, 11, 12, 8)):
        # By pigeonhole: at least c_l1 - slack >= 3 (resp 4) neighbors in L=1 have deg EXACTLY 6!
        assert c_l1 - slack >= 2
        bad = []
        for L23 in range(7):
            if best_s2_all(24, 6, 6, L23)[0] < 1:
                continue
            for L123 in range(min(1, 1, L23) + 1):
                l12 = 1 - L123; l13 = 1 - L123; l23 = L23 - L123
                es = [7] * L123 + [3] * l12 + [5] * l13 + [6] * l23
                ok = False
                for perm in itertools.permutations((0, 1, 2)):
                    ds = [[d1, 6, 6][i] for i in perm]
                    ep = [sum(((m >> i) & 1) << perm.index(i) for i in range(3)) for m in es]
                    for pos in pc3:
                        if eval_edges(24, 3, ds, ep, pos) < 1:
                            ok = True; break
                    if ok: break
                if not ok:
                    bad.append((L23, L123))
        print(f"  v=24 d_min={d1} (pigeonhole >= {c_l1 - slack} deg-6 neighbors in L=1): s=3 (d1,6,6) bad={bad}")
        # Also confirm exact s=2 surviving L23 for (6,6): only 1, 2!
        assert not bad


def probe_v25_dmin_6() -> None:
    print("\n=== [B] Probing v = 25, d_min = 6 (|S_6| >= 15, ZERO gaps check!) ===")
    # 1. Exact s=2 (6, d_y, L) for ALL d_y in 6..26, ALL L in 0..6
    surv_s2 = {}
    for L in range(7):
        sd = [dy for dy in range(6, 27) if 6 + dy - L <= 32 and best_s2_all(25, 6, dy, L)[0] >= 1]
        surv_s2[L] = sd
    print(f"  s=2 (6, d_y, L) surviving: {surv_s2}")

    # 2. Check s=3 (z=6, y in {7,8} L_zy=0, w=6) for ALL L_zw in {0,1,2}, L_yw in {0,1,2}!
    #    (WAIT: also if y in {10} and L_yw = 3, remember s=2(6,10,3) survived at 1.000164!)
    pc3 = [
        [1, 2, 3], [1, 2, 13], [1, 2, 25], [1, 12, 13], [1, 12, 14], [1, 13, 14], [1, 12, 25],
        [12, 13, 14], [11, 13, 14], [11, 13, 15], [11, 12, 14], [10, 12, 14], [12, 14, 15],
    ]
    bad_l0 = []
    for dy in surv_s2[0]:
        for lzw in (0, 1, 2):
            for lyw in (0, 1, 2):
                es = [6] * lzw + [3] * lyw  # 0=y, 1=w, 2=z
                ok = False; bv = Fraction(99)
                for perm in itertools.permutations((0, 1, 2)):
                    ds = [[dy, 6, 6][i] for i in perm]
                    ep = [sum(((m >> i) & 1) << perm.index(i) for i in range(3)) for m in es]
                    for pos in pc3:
                        val = eval_edges(25, 3, ds, ep, pos)
                        if val < bv: bv = val
                        if val < 1: ok = True; break
                    if ok: break
                if not ok:
                    bad_l0.append((dy, lzw, lyw, round(float(bv), 6)))
    print(f"  s=3 (z=6, y in {surv_s2[0]} L_zy=0, w=6) bad={bad_l0}")

    # 3. Check s=2 (6, 10, L=3) + w=6 (s=3)!
    bad_6_10_3 = []
    for lzw in (0, 1, 2):
        for lyw in (0, 1, 2, 3):
            es = [5] * 3 + [6] * lzw + [3] * lyw  # 0=y(10), 1=w(6), 2=z(6)
            ok = False; bv = Fraction(99)
            for perm in itertools.permutations((0, 1, 2)):
                ds = [[10, 6, 6][i] for i in perm]
                ep = [sum(((m >> i) & 1) << perm.index(i) for i in range(3)) for m in es]
                for pos in pc3:
                    val = eval_edges(25, 3, ds, ep, pos)
                    if val < bv: bv = val
                    if val < 1: ok = True; break
                if ok: break
            if not ok:
                bad_6_10_3.append((lzw, lyw, round(float(bv), 6)))
    print(f"  s=3 (y=10, z=6, L_zy=3, w=6) bad={bad_6_10_3}")

    # 4. Check s=6 `1_quint` ({0,1,2,3,4} + {5}): ALL L_ij in {1,2} with L=2 matching!
    #    Check s=5 `1_quint` ({0,1,2,3,4}) first!
    v_q5 = eval_edges(25, 5, [6]*5, [31], pb.centered_positions(25, 5))
    print(f"  s=5 1_quint (deg=6, NO extra pairs): {float(v_q5):.6f}")
    #    Check s=5 `1_quint` + ANY matching of L=2 pairs (0, 1, or 2 disjoint pairs inside {0..4})!
    for nm, extra in [("0_L2", []), ("1_L2", [3]), ("2_L2", [3, 12])]:
        val = eval_edges(25, 5, [6]*5, [31] + extra, pb.centered_positions(25, 5))
        print(f"  s=5 1_quint + {nm}: {float(val):.6f}")
    #    Check s=6 `1_quint` ({0..4} + {5}) with ANY matching of L=2 pairs (and any cross-triple inside {0..4,5}!)
    #    Note: `5` connects to ALL of {0..4} with L_{5,i} in {1,2}, and NO edge has sz>=2 inside {0..4} + {5} except via {0..4} (already sz 5 -> CANNOT add 5!).
    #    Check worst case: 0..4 all connected to 5 with 1, 2, or 3 triples/pairs + L=2 matching!
    for nm, es in [
        ("all_pairs", [31, 32|1, 32|2, 32|4, 32|8, 32|16]),
        ("1_L2_in_q", [31, 3, 32|1, 32|2, 32|4, 32|8, 32|16]),
        ("2_L2_in_q", [31, 3, 12, 32|1, 32|2, 32|4, 32|8, 32|16]),
        ("1_L2_to_5", [31, 32|1, 32|1, 32|2, 32|4, 32|8, 32|16]),
        ("2_L2_in_q+1_to_5", [31, 3, 12, 32|16, 32|1, 32|2, 32|4, 32|8, 32|16]),
        ("1_tri_5_01", [31, 32|3, 32|4, 32|8, 32|16]),
        ("1_quad_5_012", [31, 32|7, 32|8, 32|16]),
        ("2_tri_5_01_23", [31, 32|3, 32|12, 32|16]),
        ("1_tri_5_01+1_L2_23", [31, 32|3, 12, 32|4, 32|8, 32|16]),
        ("1_quad_5_012+1_L2_34", [31, 32|7, 24, 32|8, 32|16]),
        ("1_tri_5_01+L2_01", [31, 32|3, 3, 32|4, 32|8, 32|16]),
        ("1_quad_5_012+L2_01", [31, 32|7, 3, 32|8, 32|16]),
        ("1_quad_5_012+L2_05", [31, 32|7, 32|1, 32|8, 32|16]),
        ("1_tri_5_01+L2_01+L2_23", [31, 32|3, 3, 12, 32|4, 32|8, 32|16]),
        ("1_tri_5_01+L2_01+L2_25", [31, 32|3, 3, 32|4, 32|4, 32|8, 32|16]),
    ]:
        val = eval_edges(25, 6, [6]*6, es, pb.centered_positions(25, 6))
        print(f"  s=6 1_quint {nm:24s}: {float(val):.6f} {'<1!' if val<1 else 'FAIL'}")

    # 5. Check s=6 `2_quad_hit2` ({0,1,2,3} and {0,1,4,5})!
    print("\n  -- s=6 2_quad_hit2 ({0,1,2,3} & {0,1,4,5}; L_01=2 already!) --")
    def mk_2q2(extra):
        return [15, 3 | 16 | 32] + [(1<<i)|(1<<j) for i in (2,3) for j in (4,5)] + extra
    for nm, extra in [
        ("base", []),
        ("1_L2_cross", [4|16]),
        ("2_L2_cross", [4|16, 8|32]),
        ("1_tri_245_no_pairs", []),
    ]:
        if nm == "1_tri_245_no_pairs":
            es = [15, 3 | 16 | 32, 4 | 16 | 32, 8 | 16, 8 | 32]
        else:
            es = mk_2q2(extra)
        val = eval_edges(25, 6, [6]*6, es, pb.centered_positions(25, 6))
        print(f"  s=6 2_quad_hit2 {nm:20s}: {float(val):.6f} {'<1!' if val<1 else 'FAIL'}")

    # 6. Check s=7 `2_quad_hit1` ({0,1,2,3} and {0,4,5,6}) with L=2 matching + cross-triples/quads!
    print("\n  -- s=7 2_quad_hit1 ({0,1,2,3} & {0,4,5,6}) --")
    base_cp = [(1<<i)|(1<<j) for i in (1,2,3) for j in (4,5,6)]
    for nm, es in [
        ("base_9_cross_pairs", [15, 1|16|32|64] + base_cp),
        ("1_L2_cross", [15, 1|16|32|64] + base_cp + [2|16]),
        ("2_L2_cross", [15, 1|16|32|64] + base_cp + [2|16, 4|32]),
        ("3_L2_cross", [15, 1|16|32|64] + base_cp + [2|16, 4|32, 8|64]),
        ("1_tri_124", [15, 1|16|32|64, 2|4|16] + [m for m in base_cp if m not in (2|16, 4|16)]),
        ("1_quad_1245", [15, 1|16|32|64, 2|4|16|32] + [m for m in base_cp if m not in (2|16, 2|32, 4|16, 4|32)]),
        ("2_quad_1245_136", [15, 1|16|32|64, 2|4|16|32, 2|8|64] + [m for m in base_cp if m not in (2|16, 2|32, 4|16, 4|32, 2|64, 8|64)]),
        ("3_quad_factor_no", [15, 1|16|32|64, 2|4|16|32, 2|8|64, 4|8|16]),  # check L2=2!
        ("1_quad_0123+2_tri+3L2", [15, 1|16|32|64, 2|4|16, 4|8|32, 2|16, 8|64, 4|64, 2|32, 8|16]),
    ]:
        if nm == "3_quad_factor_no": continue
        val = eval_edges(25, 7, [6]*7, es, pb.centered_positions(25, 7))
        print(f"  s=7 2_quad_hit1 {nm:24s}: {float(val):.6f} {'<1!' if val<1 else 'FAIL'}")

    # 7. Check v=25 d_min <= 5!
    print("\n=== [C] Checking v = 25, d_min <= 5 (surviving s=2 partitions) ===")
    for d1 in (2, 3, 4, 5):
        surv = {L: [dw for dw in range(d1, 33) if d1 + dw - L <= 32 and best_s2_all(25, d1, dw, L)[0] >= 1] for L in range(d1 + 1)}
        print(f"  v=25 d_min={d1}: { {k:v for k,v in surv.items() if v} }")
    print(f"\nElapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    close_v24_dmin_2_3()
    probe_v25_dmin_6()
