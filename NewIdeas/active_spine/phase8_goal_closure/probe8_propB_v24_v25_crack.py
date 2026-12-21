#!/usr/bin/env python3
"""Crack v = 24 and v = 25 for m(5) >= 33 (n = 5, m = 32) — zero-gap exact Fraction!"""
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


def chk(v: int, s: int, degs: list[int], es: list[int], pos: list[int] | None = None) -> tuple[bool, Fraction, list[int]]:
    ld: dict[int, int] = {}
    deg = [0] * s
    for mk in es:
        ld[mk] = ld.get(mk, 0) + 1
        for i in range(s):
            if (mk >> i) & 1: deg[i] += 1
    for i in range(s):
        if deg[i] > degs[i]: return (True, Fraction(0), [])
        if degs[i] - deg[i] > 0: ld[1 << i] = degs[i] - deg[i]
    u = sum(ld.values())
    if u > 32: return (True, Fraction(0), [])
    ld[0] = 32 - u
    if pos is not None:
        val = pb.exact_s_bound(5, 32, v, pos, ld)
        return (val < 1, val, pos)
    p0 = pb.centered_positions(v, s)
    best = (pb.exact_s_bound(5, 32, v, p0, ld), p0)
    if best[0] < 1: return (True, best[0], best[1])
    for sh in (-2, -1, 1, 2):
        p2 = [p + sh for p in p0]
        if p2[0] >= 1 and p2[-1] <= v:
            vv = pb.exact_s_bound(5, 32, v, p2, ld)
            if vv < best[0]: best = (vv, p2)
            if best[0] < 1: return (True, best[0], best[1])
    return (False, best[0], best[1])


def main() -> None:
    t0 = time.perf_counter()
    print("=== Cracking v=24 and v=25 (n=5, m=32 -> m(5)>=33!) ===")
    # 1. At v=24, if d_min=6 and some z in S_6 has a non-neighbor y (d_y in {7,8}, L_{zy}=0):
    #    Check s=3 with (z=6, y in {7,8}, w=6) where L_zy=0, L_zw=1, L_yw in {0,1,2}!
    #    (WAIT: remember |S_6| >= 8, and z can have at most 2 non-neighbors y in V\S_6 since e_pair(z)=1?
    #    Actually if z has k_0 non-neighbors in V\S_6, then z STILL has >= 7 neighbors in S_6, all with L=1 or 2!)
    print("\n--- [1] v=24 d_min=6: (z=6, y in {7,8} L_zy=0, w=6 L_zw in {1,2}, L_yw in {0,1,2}) ---")
    for dy in (7, 8):
        for lzw in (1, 2):
            for lyw in (0, 1, 2):
                es = [5] * 0 + [6] * lzw + [3] * lyw  # 0=y, 1=w, 2=z: L_yw=01(3), L_zw=12(6), L_zy=0!
                ok_any = False; bv = Fraction(99)
                for p in itertools.permutations((0, 1, 2)):
                    ds = [[dy, 6, 6][i] for i in p]
                    ep = [sum(((m >> i) & 1) << p.index(i) for i in range(3)) for m in es]
                    # Also try placing y at pos 1 (RED!)
                    for ppos in (pb.centered_positions(24, 3), [1, 12, 13], [11, 12, 14], [10, 12, 13]):
                        ok, vv, _ = chk(24, 3, ds, ep, ppos)
                        if vv < bv: bv = vv
                        if ok: ok_any = True; break
                    if ok_any: break
                print(f"  v=24 (z=6, y={dy}, w=6) L_zy=0, L_zw={lzw}, L_yw={lyw}: ok={ok_any} ({float(bv):.6f})")

    # 2. Check v=24, d_min=6 with ALL pairs in S_6 having L_{ij} == 1 (except wait: what if ALL 8 in S_6 have L_ij=1
    #    with EVERY vertex in S_6, AND z in S_6 has NO non-neighbors in S_6 -> already proved by matching if L=0 only outside S_6?
    #    Check s=4 (6,6,6,6) with 1 pair L=2 and 5 pairs L=1 (NO triples)!)
    print("\n--- [2] v=24 s=4 (6,6,6,6) with 1 pair L=2 (pairs 01) + 5 pairs L=1 ---")
    es_1L2 = [3, 3, 5, 9, 6, 10, 12]
    print(f"  v=24 s=4 (1x L=2, 5x L=1): {chk(24, 4, [6]*4, es_1L2)}")
    #    AND what if BOTH {0,1} and {2,3} have L=2? (Independent matching!)
    es_2L2 = [3, 3, 12, 12, 5, 9, 6, 10]
    print(f"  v=24 s=4 (2 disj L=2, 4x L=1): {chk(24, 4, [6]*4, es_2L2)}")
    #    Also check v=24 s=5 (6,6,6,6,6) with ALL pairs = 1 (already 0.9838 at s=4)!

    # 3. Check v=24 d_min <= 5 surviving cases using s=3 (z=d1, w=6, u=6)!
    #    Remember for v=24, d1=5: L_zw=0 -> ONLY d_w=7,8 survive; L_zw=1 -> d_w>=6 survives; L_zw=2 -> d_w>=6 survives!
    print("\n--- [3] v=24 d_min <= 5: Check s=3 (d1, 6, 6) with L=(1,1,1) ---")
    for d1 in (2, 3, 4, 5):
        for l12, l13, l23 in [(1,1,1),(0,1,1),(1,2,1)]:
            if l12 > d1 or l13 > d1: continue
            es = [3]*l12 + [5]*l13 + [6]*l23
            ok_any = False; bv = Fraction(99)
            for p in itertools.permutations((0, 1, 2)):
                ds = [[d1, 6, 6][i] for i in p]
                ep = [sum(((m >> i) & 1) << p.index(i) for i in range(3)) for m in es]
                ok, vv, _ = chk(24, 3, ds, ep)
                if vv < bv: bv = vv
                if ok: ok_any = True; break
            print(f"  v=24 s=3 ({d1},6,6) L=({l12},{l13},{l23}): ok={ok_any} ({float(bv):.6f})")

    # 4. **OH!! CHECK `v=24` WITH `r = 5` AND `r = 6` INDEPENDENT-PREFIX (`c_5 = c_6 = 0`!)** — quick canonical check!
    print("\n--- [4] v=24, 25: Check `r = 5, 6` Independent-Prefix canonical (avg c_k)!! ---")
    from math import comb
    import sys as _s
    _s.path.insert(0, str(HERE))
    import probe8_propB_indep_prefix_breakthrough as ip
    for v in (24, 25):
        for r in (4, 5, 6, 7):
            e_inc = r * 160 / v
            e_c5 = 0; e_c4 = comb(r,4)*32*5/comb(v,4)
            e_c3 = comb(r,3)*32*10/comb(v,3) - 4*e_c4
            e_c2 = comb(r,2)*32*10/comb(v,2) - 3*e_c3 - 6*e_c4
            e_c1 = e_inc - 2*e_c2 - 3*e_c3 - 4*e_c4
            # Round to valid integer vector with c_5 = 0!
            c4 = max(0, int(round(e_c4))); c3 = max(0, int(round(e_c3))); c2 = max(0, int(round(e_c2))); c1 = max(0, int(round(e_c1)))
            c0 = 32 - c1 - c2 - c3 - c4
            cs = (c0, c1, c2, c3, c4) + (0,) * max(0, r - 4)
            val = ip.eval_c_float(5, 32, v, r, cs)
            print(f"  v={v} r={r} avg cs={cs[:5]} (c5+=0): {val:.6f} {'<1!!' if val<1 else ''}")

    # 5. Also check v=25 s=7 linear spaces on S_6 (reproducing RESULTS_SUMMARY.md!)
    print("\n--- [5] v=25 s=7 (all deg=6, L_ij=1) key cases ---")
    for nm, es in [
        ("all_pairs", [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7)]),
        ("1_tri+pairs", [7] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not (i<3 and j<3)]),
        ("2_disj_tri+pairs", [7, 56] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not (i<3 and j<3) and not (3<=i<6 and 3<=j<6)]),
        ("1_quad+pairs", [15] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not (i<4 and j<4)]),
        ("1_quad+1_tri+pairs", [15, 1|16|32] + [(1<<i)|(1<<j) for i in range(7) for j in range(i+1,7) if not (i<4 and j<4) and not ({i,j}<={0,4,5})]),
    ]:
        ok, vv, pp = chk(25, 7, [6]*7, es)
        print(f"  v=25 s=7 {nm:20s}: ok={ok} ({float(vv):.6f})")
    print(f"\nElapsed: {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
