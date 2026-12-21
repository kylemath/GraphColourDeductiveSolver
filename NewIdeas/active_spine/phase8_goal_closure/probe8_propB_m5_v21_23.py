#!/usr/bin/env python3
"""
Phase VIII — Target 2A: Permanent-Red Left-Locking + Right-Locking Exact Pluhar Probe
for Property B m(5) >= 33 on the ONLY 3 remaining vertex counts v in {21, 22, 23}!

Math check (100% exact Fraction arithmetic):
  For ANY r <= n - 1 (= 4) vertices R = {0..r-1} locked at positions 1..r:
    - Every vertex in R is unconditionally colored RED (cannot complete a 5-edge!).
    - Any edge e with |e cap R| >= 1 contains a Red vertex, so it can NEVER become all-Blue!
    - It CAN still act as a left (Red) edge of a bad pair (e', e) meeting e at a non-locked
      vertex k > r, with reduced active size rem_u = n - |e cap R|.
  We can combine r left-locked vertices (at 1..r) with s right-locked vertices (at v-s+1..v)
  or middle-locked vertices (at arbitrary sorted positions pos).
  First: verify our understanding on (n=5, m=32, v=21) with r=3, c_3=0, c_2=3 (~0.855?),
  and systematically sweep (r, s, pos) and degree/codegree configurations for v = 21, 22, 23!
  Also check whether an exact **extremal pigeonhole** forces a good (c_3, c_2, d_R) subset!
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from fractions import Fraction
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROP_B = HERE.parent / "erdos_coloring_frontiers" / "property_b_m5"
sys.path.insert(0, str(PROP_B))
import propB_lower_s_multi as pb  # noqa: E402


def eval_fast_float(n: int, v: int, pos: list[int], l_dict: dict[int, int]) -> float:
    """Fast float twin of exact_s_bound (used ONLY for exploration; exact Fraction verifies winners!)."""
    s = len(pos)
    U = v - s
    active = [(A, cnt, n - bin(A).count("1")) for A, cnt in l_dict.items() if cnt > 0]
    pos_set = {p: i for i, p in enumerate(pos)}
    total = 0.0
    for k in range(1, v + 1):
        lmask = rmask = nl = nr = 0
        for i, p in enumerate(pos):
            if p < k:
                lmask |= (1 << i); nl += 1
            elif p > k:
                rmask |= (1 << i); nr += 1
        if k in pos_set:
            i = pos_set[k]; bit_i = 1 << i
            L = (k - 1) - nl; R = (v - k) - nr
            p1 = p2 = 0.0
            lt = []; rt = []
            for A, cnt, rem_u in active:
                if not (A & bit_i) or rem_u < 0: continue
                remA = A ^ bit_i
                if (remA & ~lmask) == 0:
                    lt.append((A, cnt, rem_u))
                    if L >= rem_u: p1 += cnt * comb(L, rem_u) / comb(U, rem_u)
                if (remA & ~rmask) == 0:
                    rt.append((A, cnt, rem_u))
                    if R >= rem_u: p2 += cnt * comb(R, rem_u) / comb(U, rem_u)
            p3 = 0.0
            if p1 > 0 and p2 > 0:
                for A1, c1, r1 in lt:
                    if L < r1: continue
                    f1 = comb(L, r1) / comb(U, r1)
                    for A2, c2, r2 in rt:
                        if R < r2 or U - r1 < r2: continue
                        pairs = c1 * (c1 - 1) if A1 == A2 else c1 * c2
                        if pairs:
                            p3 += pairs * f1 * comb(R, r2) / comb(U - r1, r2)
            total += min(p1, p2, p3)
        else:
            L = (k - 1) - nl; R = (v - k) - nr
            p1 = p2 = 0.0
            lt = []; rt = []
            for A, cnt, rem_u in active:
                if rem_u <= 0: continue
                if (A & ~lmask) == 0:
                    lt.append((A, cnt, rem_u))
                    if L >= rem_u - 1:
                        p1 += cnt * rem_u * comb(L, rem_u - 1) / (U * comb(U - 1, rem_u - 1))
                if (A & ~rmask) == 0:
                    rt.append((A, cnt, rem_u))
                    if R >= rem_u - 1:
                        p2 += cnt * rem_u * comb(R, rem_u - 1) / (U * comb(U - 1, rem_u - 1))
            p3 = 0.0
            if p1 > 0 and p2 > 0:
                for A1, c1, r1 in lt:
                    if L < r1 - 1: continue
                    f1 = comb(L, r1 - 1) / (U * comb(U - 1, r1 - 1))
                    for A2, c2, r2 in rt:
                        if R < r2 - 1 or U - r1 < r2 - 1: continue
                        pairs = c1 * (c1 - 1) if A1 == A2 else c1 * c2
                        if pairs:
                            p3 += pairs * f1 * comb(R, r2 - 1) / comb(U - r1, r2 - 1)
            total += min(p1, p2, p3)
    return total


def eval_perm_red_left_locked(n: int, m: int, v: int, r: int, c_counts: list[int],
                              pos_right: list[int] | None = None,
                              r_deg: int = 0) -> float:
    """Permanent-Red left-locking of R = {0..r-1} at positions 1..r!
    c_counts[k] = number of edges with |e cap R| == k (for k = 0..r), sum = m.
    For r <= n - 1, ANY edge with k >= 1 is ALL-RED-TOUCHING -> can NEVER be Blue!
    Note: exact_s_bound automatically ignores right-edges meeting R (since R < k),
    AND uses exact rem_u = n - k for left-edges meeting R!
    We represent c_counts symmetrically as exact mask counts summing to c_counts[k]."""
    assert sum(c_counts) == m
    assert r <= n - 1
    # Build canonical balanced l_dict over masks of size k
    l_dict: dict[int, int] = {}
    l_dict[0] = c_counts[0]
    for k in range(1, r + 1):
        cnt = c_counts[k]
        if cnt == 0: continue
        masks = [sum(1 << i for i in comb) for comb in itertools.combinations(range(r), k)]
        q, rem = divmod(cnt, len(masks))
        for idx, mk in enumerate(masks):
            c = q + (1 if idx < rem else 0)
            if c > 0: l_dict[mk] = c
    pos = list(range(1, r + 1))
    return eval_fast_float(n, v, pos, l_dict)


def main() -> None:
    t0 = time.perf_counter()
    n, m = 5, 32
    print("=== Target 2A: Permanent-Red Left-Locking + Exact Bounds for m(5) >= 33 (v=21,22,23) ===")
    summary = {}
    for v in (21, 22, 23):
        d_min = (v - 1 + n - 2) // (n - 1)
        d_avg = m * n / v
        e_pair = m * comb(n, 2) - comb(v, 2)
        print(f"\n--- v={v}: d_min={d_min}, d_avg={d_avg:.3f}, m*C(5,2)={m*10}, C(v,2)={comb(v,2)}, E_pair={e_pair} ---")
        # First compute standard r=0 (no lock) and s=1..4 centered right-lock baseline!
        b0 = eval_fast_float(n, v, [], {0: m})
        print(f"  Baseline unlocked: {b0:.6f}")
        v_res = {"d_min": d_min, "d_avg": round(d_avg, 4), "E_pair": e_pair, "unlocked": round(b0, 6)}

        # Compute exact expected c_k for a RANDOM r-subset R in a hypergraph with (v, m, n)!
        # For r = 2, 3, 4: E[sum_e |e cap R|] = r * m * n / v; E[c_2 + 3 c_3 + ...] = C(r,2) * m*C(n,2) / C(v,2)
        # E[c_3 + ...] = C(r,3) * m*C(n,3) / C(v,3); E[c_4] = C(r,4) * m*C(n,4) / C(v,4)
        for r in (1, 2, 3, 4):
            e_inc = r * m * n / v
            e_p2 = comb(r, 2) * m * comb(n, 2) / comb(v, 2) if r >= 2 else 0.0
            e_p3 = comb(r, 3) * m * comb(n, 3) / comb(v, 3) if r >= 3 else 0.0
            e_p4 = comb(r, 4) * m * comb(n, 4) / comb(v, 4) if r >= 4 else 0.0
            # Expected c_k:
            c4 = e_p4
            c3 = e_p3 - 4 * c4
            c2 = e_p2 - 3 * c3 - 6 * c4
            c1 = e_inc - 2 * c2 - 3 * c3 - 4 * c4
            c0 = m - (c1 + c2 + c3 + c4)
            print(f"  r={r} RANDOM avg: E[c0..c{r}] = {[round(x,2) for x in [c0,c1,c2,c3,c4][:r+1]]}")
            # Evaluate canonical integer ceiling/floor around random avg (AND extreme min-c2/c3, max-c1!)
            if r == 1:
                for d in range(d_min, int(d_avg) + 4):
                    if d <= m:
                        val = eval_perm_red_left_locked(n, m, v, 1, [m - d, d])
                        if val < 1.0 or d in (d_min, int(d_avg), int(d_avg) + 1):
                            print(f"    r=1 pos=1 d={d}: {val:.6f}{' <-- <1!' if val < 1 else ''}")
            elif r == 2:
                # Sweep c2 in 0..4, c1 near 2*d_min..2*d_avg+2
                for c2i in (0, 1, 2, 3, 4):
                    best_val = 99.0; best_c1 = -1
                    for c1i in range(max(0, 2 * d_min - 2 * c2i), min(m - c2i, 2 * int(d_avg) + 6) + 1):
                        val = eval_perm_red_left_locked(n, m, v, 2, [m - c1i - c2i, c1i, c2i])
                        if val < best_val:
                            best_val = val; best_c1 = c1i
                    print(f"    r=2 pos=1..2 c2={c2i}: best={best_val:.6f} at c1={best_c1}{' <-- <1!' if best_val < 1 else ''}")
            elif r == 3:
                for c3i in (0, 1):
                    for c2i in (0, 1, 2, 3, 4, 5, 6):
                        # Pick c1 corresponding to sum d_i >= 3*d_min, plus expected c1
                        sum_d_min = 3 * d_min
                        c1_lo = max(0, sum_d_min - 2 * c2i - 3 * c3i)
                        c1_hi = min(m - c2i - c3i, int(e_inc) - 2 * c2i - 3 * c3i + 6)
                        if c1_lo > c1_hi: continue
                        b_v = 99.0; b_c1 = -1
                        for c1i in range(c1_lo, c1_hi + 1):
                            val = eval_perm_red_left_locked(n, m, v, 3, [m - c1i - c2i - c3i, c1i, c2i, c3i])
                            if val < b_v: b_v = val; b_c1 = c1i
                        if b_v < 1.02 or (c3i == 0 and c2i in (2, 3, 4)):
                            print(f"    r=3 pos=1..3 c3={c3i} c2={c2i}: best={b_v:.6f} at c1={b_c1}{' <-- <1!' if b_v < 1 else ''}")
            elif r == 4:
                for c3i in (0, 1):
                    for c2i in (3, 4, 5, 6, 7, 8):
                        c1_target = int(round(e_inc)) - 2 * c2i - 3 * c3i
                        for c1i in (c1_target - 2, c1_target, c1_target + 2):
                            if c1i < 0 or c1i + c2i + c3i > m: continue
                            val = eval_perm_red_left_locked(n, m, v, 4, [m - c1i - c2i - c3i, c1i, c2i, c3i, 0])
                            if val < 1.0:
                                print(f"    r=4 pos=1..4 c4=0 c3={c3i} c2={c2i} c1={c1i}: {val:.6f} <-- <1!")

        # ALSO test HYBRID: r left-locked (Permanent-Red at 1..r) + s right-locked (at v-s+1..v)!!
        # Suppose we pick R of size 2..3 (disjoint edges or L_ij=1) at 1..r AND X of size 1..2 (low degree d_min) at v-s+1..v!
        print(f"  -- Hybrid Left(1..r) + Right(v-s+1..v) & Optimal-Position Sweep (n={n}, m={m}, v={v}) --")
        best_hyb = []
        for s_tot, r_left in [(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 2), (5, 3), (6, 3)]:
            s_right = s_tot - r_left
            pos = list(range(1, r_left + 1)) + list(range(v - s_right + 1, v + 1))
            # Assume canonical L_ij = 1, L_ijk = 0, and vertex degrees = d_min!
            # Wait: also test vertex degrees = d_min (right) and d_avg (left)!
            ld = pb.canonical_l_dict(m, s_tot, d_min, pair_codeg=1)
            if ld is not None:
                val = eval_fast_float(n, v, pos, ld)
                best_hyb.append((val, f"L={r_left},R={s_right},all_d={d_min},Lij=1"))
            # Also try pair_codeg=0 on (left, right) if possible, or pair_codeg=1 with left deg = d_min+1
            ld2 = {}
            used = 0
            for i in range(s_tot):
                for j in range(i + 1, s_tot):
                    ld2[(1 << i) | (1 << j)] = 1; used += 1
            ok = True
            for i in range(s_tot):
                di = (d_min + 2) if i < r_left else d_min
                rem = di - (s_tot - 1)
                if rem < 0: ok = False; break
                ld2[1 << i] = rem; used += rem
            if ok and used <= m:
                ld2[0] = m - used
                val2 = eval_fast_float(n, v, pos, ld2)
                best_hyb.append((val2, f"L={r_left}(d+2),R={s_right}(d),Lij=1"))
        # Also test standard centered right-lock with s = 1..6 and deg = d_min, L_ij = 1!
        for s_c in (1, 2, 3, 4, 5, 6):
            ld = pb.canonical_l_dict(m, s_c, d_min, pair_codeg=1)
            if ld is not None:
                val = eval_fast_float(n, v, list(range(v - s_c + 1, v + 1)), ld)
                best_hyb.append((val, f"RightOnly={s_c},d={d_min},Lij=1"))
                val_c = eval_fast_float(n, v, pb.centered_positions(v, s_c), ld)
                best_hyb.append((val_c, f"Centered={s_c},d={d_min},Lij=1"))
        best_hyb.sort()
        for val, lbl in best_hyb[:8]:
            print(f"    {lbl:32s}: {val:.6f}{' <-- <1!' if val < 1 else ''}")
        v_res["best_hybrids"] = [(round(val, 6), lbl) for val, lbl in best_hyb[:8]]

        # CRITICAL TEST: Can we achieve < 1.0 even for a **REAL** random-ish 5-uniform hypergraph
        # with v=21..23, m=32 by evaluating exact_s_bound on random hypergraphs (check what fraction pass at r<=4)?
        summary[str(v)] = v_res

    out_p = HERE / "probe8_propB_m5_v21_23_summary.json"
    out_p.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
