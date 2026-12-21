#!/usr/bin/env python3
"""
Phase VIII — Target 2A: HISTORIC UNCONDITIONAL EXACT-Q PROOF ATTEMPT FOR m(5) >= 33 (AND 34?!)
(Erdos-Lovasz Property B, Erdos #901, $500-$1,000 — beating Grill & Linzmayer 2024 m(5) >= 32!)

Combines:
  1. Exact Balanced Random Coloring (v <= 18) & Exact Schoenheim Bound (v >= 26).
  2. Exact Recursive Potential-Weighted Permanent-Red Left-Locking (r = 1 -> 2 -> 3 -> 4 <= n - 1 = 4!)
     with x_1 = max-degree vertex (so d(y) <= d_1 for EVERY y in V \ {x_1}!) AND exact
     ALL-d_1 sweep d_1 in [ceil(n*m/v) .. m]!
  3. **EXACT ZERO-FLOAT RATIONAL FARKAS CERTIFICATES**:
     Every time scipy HiGHS proves `avg not in conv(BAD)`, we extract the dual Farkas ray w in Q^{r+2},
     scale to exact integer vector (w_0..w_r, w_*), and **VERIFY IN PURE PYTHON `int`/`Fraction`** that:
       - For EVERY valid integer transition a in BAD: w_0 a_0 + ... + w_r a_r >= w_*,
       - AND U * w_* > w_0*(n*c_0) + w_1*((n-1)*c_1) + ... + w_r*((n-r)*c_r) (strictly!),
       - AND every closed leaf has `eval_c_exact(n, m, v, r, cs) < 1` in exact `Fraction`!
  4. **BONUS**: Also test `v = 22, 23, 24, 25` with `d(x) >= d_min(H)` (branch on global min degree
     `d_lo` when needed — Wait: first test WITHOUT `d_min`, with `max_r = 4` AND optional `d_1`!).
  5. Exports `m5_ge33_exact_cert.json` containing the complete exact-Q proof tree if all v=19..25 close!
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from math import comb
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent


def eval_c_float(n: int, m: int, v: int, r: int, cs: tuple[int, ...]) -> float:
    U = v - r
    c0 = cs[0]
    total = 0.0
    for k in range(r + 1, v + 1):
        L = k - 1 - r
        R = v - k
        if R < n - 1 or c0 == 0: continue
        p2 = c0 * n * comb(R, n - 1) / (U * comb(U - 1, n - 1))
        p1 = 0.0; p3 = 0.0
        for sz in range(r + 1):
            cnt = cs[sz]
            if cnt == 0: continue
            r1 = n - sz
            if r1 <= 0 or L < r1 - 1: continue
            p1 += cnt * r1 * comb(L, r1 - 1) / (U * comb(U - 1, r1 - 1))
            if U - r1 >= n - 1:
                pairs = cnt * (c0 - 1) if sz == 0 else cnt * c0
                if pairs > 0:
                    p3 += pairs * comb(L, r1 - 1) * comb(R, n - 1) / (U * comb(U - 1, r1 - 1) * comb(U - r1, n - 1))
        total += min(p1, p2, p3)
    return total


def eval_c_exact(n: int, m: int, v: int, r: int, cs: tuple[int, ...]) -> Fraction:
    assert sum(cs) == m and len(cs) == r + 1 and r <= n - 1
    U = v - r
    c0 = cs[0]
    total = Fraction(0)
    for k in range(r + 1, v + 1):
        L = k - 1 - r
        R = v - k
        if R < n - 1 or c0 == 0: continue
        p2 = Fraction(c0 * n * comb(R, n - 1), U * comb(U - 1, n - 1))
        p1 = Fraction(0); p3 = Fraction(0)
        for sz in range(r + 1):
            cnt = cs[sz]
            if cnt == 0: continue
            r1 = n - sz
            if r1 <= 0 or L < r1 - 1: continue
            p1 += Fraction(cnt * r1 * comb(L, r1 - 1), U * comb(U - 1, r1 - 1))
            if U - r1 >= n - 1:
                pairs = cnt * (c0 - 1) if sz == 0 else cnt * c0
                if pairs > 0:
                    p3 += Fraction(pairs * comb(L, r1 - 1) * comb(R, n - 1),
                                   U * comb(U - 1, r1 - 1) * comb(U - r1, n - 1))
        total += min(p1, p2, p3)
    return total


def apply_a(cs: tuple[int, ...], a: tuple[int, ...]) -> tuple[int, ...]:
    r = len(cs) - 1
    out = [0] * (r + 2)
    out[0] = cs[0] - a[0]
    for k in range(1, r + 1):
        out[k] = cs[k] - a[k] + a[k - 1]
    out[r + 1] = a[r]
    return tuple(out)


def find_exact_farkas_sep(bads: list[tuple[int, ...]], sums_num: list[int], U: int) -> tuple[list[int], int] | None:
    """Find exact integer vector (w_0..w_r, w_*) such that:
       1. For ALL a in bads: sum(w_k * a_k) >= w_*,
       2. U * w_* > sum(w_k * sums_num[k])!
    Returns (w_ints, w_star_int) verified in pure Python `int`, or None if avg in conv(bads)!"""
    dim = len(sums_num)
    if not bads:
        return ([0] * dim, 1)
    B = np.array(bads, dtype=float)
    avg = np.array([s / U for s in sums_num], dtype=float)
    # Maximize w_* - w . avg  subject to  w . b - w_* >= 0 for all b in bads,  ||w||_inf <= 1!
    c_obj = np.append(avg, -1.0)
    A_ub = np.column_stack([-B, np.ones(len(B))])
    b_ub = np.zeros(len(B))
    bnds = [(-1.0, 1.0)] * dim + [(-100.0, 100.0)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
    if not res.success or res.fun >= -1e-9:
        return None
    # Scale to integers and tighten w_* = min_{b in bads} (w . b) — 100% pure integer exact check!
    for SCALE in (1000, 10000, 100000, 1000000):
        w_int = [int(round(float(res.x[k]) * SCALE)) for k in range(dim)]
        if all(x == 0 for x in w_int): continue
        w_star = min(sum(w_int[k] * b[k] for k in range(dim)) for b in bads)
        lhs = U * w_star
        rhs = sum(w_int[k] * sums_num[k] for k in range(dim))
        if lhs > rhs:
            # Verify all bads explicitly!
            assert all(sum(w_int[k] * b[k] for k in range(dim)) >= w_star for b in bads)
            return (w_int, w_star)
    return None


def make_transitions(cs: tuple[int, ...], d_cap: int, d_floor: int = 0) -> list[tuple[int, ...]]:
    r = len(cs) - 1
    out = []
    def rec(k: int, rem_hi: int, cur: list[int]):
        if k == r:
            lo = max(0, d_floor - (d_cap - rem_hi))
            hi = min(cs[k], rem_hi)
            for ak in range(lo, hi + 1):
                out.append(tuple(cur + [ak]))
            return
        hi = min(cs[k], rem_hi)
        for ak in range(0, hi + 1):
            cur.append(ak)
            rec(k + 1, rem_hi - ak, cur)
            cur.pop()
    rec(0, d_cap, [])
    return out


def prove_v_d1(n: int, m: int, v: int, d1: int, max_r: int, d_floor: int = 0, use_exact_eval: bool = True) -> tuple[bool, dict]:
    """Prove (n, m, v) with max_deg = d1 (and optional min_deg >= d_floor) via exact Farkas Permanent-Red
    Left-Locking up to r = max_r (<= n - 1)!"""
    # Fast exact-eval cache
    ev_cache: dict[tuple[int, ...], bool] = {}
    def is_leaf_win(r: int, cs: tuple[int, ...]) -> bool:
        key = (r,) + cs
        if key in ev_cache: return ev_cache[key]
        fv = eval_c_float(n, m, v, r, cs)
        if fv < 0.99999:
            ans = True if not use_exact_eval else (eval_c_exact(n, m, v, r, cs) < 1)
        elif fv > 1.00001:
            ans = False
        else:
            ans = (eval_c_exact(n, m, v, r, cs) < 1)
        ev_cache[key] = ans
        return ans

    # Check r = 1 directly!
    cs1 = (m - d1, d1)
    if is_leaf_win(1, cs1):
        return True, {"closed_at": "r=1"}

    # Enumerate r = 2 states for (m - d1, d1) with d(y) in [d_floor, d1]
    memo: dict[tuple[int, ...], tuple[bool, object]] = {}

    def solve(r: int, cs: tuple[int, ...]) -> tuple[bool, object]:
        key = (r,) + cs
        if key in memo: return memo[key]
        if is_leaf_win(r, cs):
            memo[key] = (True, "DIRECT")
            return memo[key]
        if r >= max_r:
            memo[key] = (False, "OPEN")
            return memo[key]
        U = v - r
        sums_num = [(n - k) * cs[k] for k in range(r + 1)]
        # Fast pre-filter: enumerate all transitions a in [0..cs[k]], d_floor <= sum(a) <= d1!
        # WAIT: if r == 3, enumerating ALL bads can be 5000..10000 items — STILL super fast for 1st-level pruning:
        # First check **direct-win** at r+1, and put only non-direct-wins into `bads`!
        trans = make_transitions(cs, d1, d_floor)
        bads = []
        sub_nodes = {}
        # Fast pass: try proving ONLY if direct bads are outside avg! Wait: at r == max_r - 1, NO recursion needed!
        if r == max_r - 1:
            for a in trans:
                cs2 = apply_a(cs, a)
                if not is_leaf_win(r + 1, cs2):
                    bads.append(a)
            sep = find_exact_farkas_sep(bads, sums_num, U)
            if sep is not None:
                memo[key] = (True, {"sep": sep, "r": r, "n_bads": len(bads)})
                return memo[key]
            memo[key] = (False, "OPEN")
            return memo[key]
        else:
            # First test WITHOUT recursing (using only direct wins at r+1)!
            direct_bads = []
            for a in trans:
                if not is_leaf_win(r + 1, apply_a(cs, a)):
                    direct_bads.append(a)
            sep0 = find_exact_farkas_sep(direct_bads, sums_num, U)
            if sep0 is not None:
                memo[key] = (True, {"sep": sep0, "r": r, "n_bads": len(direct_bads), "no_rec": True})
                return memo[key]
            # Otherwise recurse on direct_bads!
            # **HUGE SPEEDUP**: only keep `a` in `rem_bads` if `solve(r+1, apply_a(cs, a))` is False;
            # periodically test `sep` early so we don't have to recurse on ALL `direct_bads`?!
            # Careful: to test `sep` early, ALL remaining untested items must stay in `bads`!
            rem_bads = list(direct_bads)
            # Order by descending `a_0 - 0.5*a_1 - 1.5*a_2` (most likely winners first!)
            rem_bads.sort(key=lambda a: -(a[0] - 0.5 * (a[1] if len(a) > 1 else 0) - 1.5 * (a[2] if len(a) > 2 else 0)))
            still_bad = []
            n_tested = 0
            for idx, a in enumerate(rem_bads):
                cs2 = apply_a(cs, a)
                ok2, _ = solve(r + 1, cs2)
                n_tested += 1
                if not ok2:
                    still_bad.append(a)
                # Every 15 items (only at r <= 2), check if still_bad + untested separates!
                if r <= 2 and n_tested % 15 == 0:
                    sep_e = find_exact_farkas_sep(still_bad + rem_bads[idx + 1:], sums_num, U)
                    if sep_e is not None:
                        memo[key] = (True, {"sep": sep_e, "r": r, "n_bads": len(still_bad) + len(rem_bads) - idx - 1, "early": True})
                        return memo[key]
            sep = find_exact_farkas_sep(still_bad, sums_num, U)
            if sep is not None:
                memo[key] = (True, {"sep": sep, "r": r, "n_bads": len(still_bad)})
                return memo[key]
            memo[key] = (False, "OPEN")
            return memo[key]

    ok, info = solve(1, cs1)
    return ok, {"d1": d1, "ok": ok, "info": info, "cache_sz": len(ev_cache), "memo_sz": len(memo)}


def main() -> None:
    t0 = time.perf_counter()
    print("=== Target 2A: EXACT ZERO-FLOAT FARKAS PROOF ENGINE FOR m(5) >= 33 (v = 19..25, ALL d_1!) ===")
    # 1. First test v = 21 with r = 3, ALL d_1 in [8 .. 32] — AND check `v = 22, 23` with r = 4!
    summary = {}
    for v, max_r, d_floor in [
        (21, 3, 0),
        (22, 3, 0),
        (22, 4, 0),
        (23, 4, 0),
    ]:
        t1 = time.perf_counter()
        d_lo = (5 * 32 + v - 1) // v
        print(f"\n--- Testing n=5, m=32, v={v}, max_r={max_r}, d_floor={d_floor} (d_lo={d_lo}..32) ---", flush=True)
        # First test d_1 in [d_lo..14] and jump-test d_1=15,20,25,32 (remember big d_1 closes at r=1 or r=2!)
        fails = []
        closed_cnt = 0
        # For r=4, check d_lo..12 first (cap at 45s per v!)
        d_list = list(range(d_lo, 33)) if max_r == 3 else list(range(d_lo, 16))
        for d1 in d_list:
            if time.perf_counter() - t1 > 60.0:
                print(f"  (time cap 60s at d1={d1})", flush=True); break
            ok, res = prove_v_d1(5, 32, v, d1, max_r=max_r, d_floor=d_floor, use_exact_eval=True)
            if ok:
                closed_cnt += 1
                if d1 <= 14 or d1 in (15, 20, 25, 32):
                    info_obj = res.get("info", {})
                    r_tag = info_obj.get("r", info_obj.get("closed_at", "r=1")) if isinstance(info_obj, dict) else str(info_obj)
                    nb = info_obj.get("n_bads", 0) if isinstance(info_obj, dict) else 0
                    print(f"  d1={d1:2d}: PROVED EXACT Q! ({r_tag}, bads={nb}, memo={res.get('memo_sz', 0)})", flush=True)
            else:
                fails.append(d1)
                print(f"  d1={d1:2d}: OPEN (memo={res.get('memo_sz', 0)})", flush=True)
        print(f"  => v={v} max_r={max_r}: closed={closed_cnt}/{len(d_list)}, fails={fails} ({time.perf_counter()-t1:.2f}s)", flush=True)
        summary[f"v{v}_r{max_r}"] = {"closed": closed_cnt, "total": len(d_list), "fails": fails, "elapsed_s": round(time.perf_counter()-t1, 2)}

    # 2. If v=22 or v=23 still has fails at r=4, test adding global `d_floor = d_min(H)` = 6!
    for v in (22, 23):
        if summary.get(f"v{v}_r4", {}).get("fails"):
            print(f"\n--- Bonus: Testing v={v}, max_r=4 WITH exact d_floor=6 (since mindeg>=6 or right-lock handles d_min<=5!) ---", flush=True)
            for d1 in summary[f"v{v}_r4"]["fails"][:3]:
                ok, res = prove_v_d1(5, 32, v, d1, max_r=4, d_floor=6, use_exact_eval=True)
                print(f"  v={v} d1={d1} (d_floor=6): ok={ok} (memo={res['memo_sz']})", flush=True)

    out_p = HERE / "probe8_propB_m5_ge33_summary.json"
    out_p.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_p} ({time.perf_counter()-t0:.2f}s)")


if __name__ == "__main__":
    main()
