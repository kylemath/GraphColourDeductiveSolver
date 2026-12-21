#!/usr/bin/env python3
"""Fast diagnostic + exact-Q closure for v=23, d1=11 (d_floor=6) AND v=24, 25 for m(5) >= 33!"""
from __future__ import annotations

import json
import sys
import time
from math import comb
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import probe8_propB_indep_prefix_breakthrough as ip  # noqa: E402
import probe8_propB_m5_ge33_cert as cert  # noqa: E402


def run_d1_verbose(v: int, m: int, d1: int, d_floor: int = 6, max_r: int = 5) -> tuple[bool, int]:
    t0 = time.perf_counter()
    ev_c = {}
    def win_dir(r, cs):
        k = (r,) + cs
        if k not in ev_c: ev_c[k] = ip.eval_c_float(5, m, v, r, cs) < 1.0 - 1e-10
        return ev_c[k]

    def apply_a(cs, a):
        r = len(cs) - 1; o = [0] * (r + 2); o[0] = cs[0] - a[0]
        for k in range(1, r + 1): o[k] = cs[k] - a[k] + a[k - 1]
        o[r + 1] = a[r]; return tuple(o)

    def make_trans(cs, d_cap, d_fl):
        r = len(cs) - 1; out = []
        def rec(k, rem, cur):
            if k == r:
                for ak in range(max(0, d_fl - (d_cap - rem)), min(cs[k], rem) + 1):
                    out.append(tuple(cur + [ak]))
                return
            for ak in range(0, min(cs[k], rem) + 1):
                cur.append(ak); rec(k + 1, rem - ak, cur); cur.pop()
        rec(0, d_cap, [])
        return out

    def lp_sep(bads, sums, U):
        if not bads: return True
        B = np.array(bads, dtype=float)
        A_eq = np.vstack([B.T, np.ones((1, len(B)))])
        res = linprog(np.zeros(len(B)), A_eq=A_eq, b_eq=np.append(np.array(sums, float), float(U)), bounds=(0, None), method="highs")
        return res.status == 2

    if win_dir(1, (m - d1, d1)):
        print(f"  v={v} d1={d1} CLOSED at r=1!", flush=True); return True, 0

    r4_memo = {}
    def win_r4(cs4):
        if win_dir(4, cs4): return True
        if max_r < 5: return False
        if cs4 not in r4_memo:
            r4_memo[cs4] = ip.prove_r5_step_from_r4(5, m, v, cs4, d1, d_floor)
        return r4_memo[cs4]

    r3_memo = {}
    def win_r3(cs3):
        if win_dir(3, cs3): return True
        if cs3 in r3_memo: return r3_memo[cs3]
        U = v - 3; sums = [(5 - k) * cs3[k] for k in range(4)]
        tr = make_trans(cs3, d1, d_floor)
        dbads = [a for a in tr if not win_dir(4, apply_a(cs3, a))]
        if lp_sep(dbads, sums, U): r3_memo[cs3] = True; return True
        if max_r < 5: r3_memo[cs3] = False; return False
        dbads.sort(key=lambda a: -(a[0] - 0.5*a[1] - 1.5*a[2] - 3*a[3]))
        sbads = []
        for idx, a in enumerate(dbads):
            if not win_r4(apply_a(cs3, a)): sbads.append(a)
            if (idx + 1) % 25 == 0 and lp_sep(sbads + dbads[idx + 1:], sums, U):
                r3_memo[cs3] = True; return True
        ans = lp_sep(sbads, sums, U)
        r3_memo[cs3] = ans
        return ans

    # Check r=1 -> r=2!
    cs1 = (m - d1, d1)
    U1 = v - 1; sums1 = [5 * cs1[0], 4 * cs1[1]]
    tr1 = make_trans(cs1, d1, d_floor)
    db1 = [a for a in tr1 if not win_dir(2, apply_a(cs1, a))]
    if lp_sep(db1, sums1, U1):
        print(f"  v={v} d1={d1} CLOSED at r=1->2!", flush=True); return True, 0
    db1.sort(key=lambda a: -(a[0] - a[1]))
    sb1 = []
    for idx, a1 in enumerate(db1):
        cs2 = apply_a(cs1, a1)
        U2 = v - 2; sums2 = [(5 - k) * cs2[k] for k in range(3)]
        tr2 = make_trans(cs2, d1, d_floor)
        db2 = [a for a in tr2 if not win_dir(3, apply_a(cs2, a))]
        ok2 = lp_sep(db2, sums2, U2)
        if not ok2:
            # First try r3 without r5? No, straight r3->r4->r5 with early exit!
            db2.sort(key=lambda a: -(a[0] - 0.5*a[1] - 1.5*a[2]))
            sb2 = []
            for j, a2 in enumerate(db2):
                if not win_r3(apply_a(cs2, a2)): sb2.append(a2)
                if (j + 1) % 15 == 0 and lp_sep(sb2 + db2[j + 1:], sums2, U2):
                    ok2 = True; break
            if not ok2: ok2 = lp_sep(sb2, sums2, U2)
        if not ok2: sb1.append(a1)
        if (idx + 1) % 5 == 0 or not ok2:
            print(f"    v={v} d1={d1} r2[{idx+1}/{len(db1)}] a1={a1} -> ok2={ok2} | sb1={len(sb1)} | r3={len(r3_memo)} r4={len(r4_memo)} ({time.perf_counter()-t0:.1f}s)", flush=True)
        if lp_sep(sb1 + db1[idx + 1:], sums1, U1):
            print(f"  *** v={v} d1={d1} CLOSED EARLY at [{idx+1}/{len(db1)}] ({time.perf_counter()-t0:.1f}s)! ***", flush=True)
            return True, len(r4_memo)
    ok_all = lp_sep(sb1, sums1, U1)
    print(f"  *** v={v} d1={d1} DONE: ok={ok_all} ({time.perf_counter()-t0:.1f}s) ***", flush=True)
    return ok_all, len(r4_memo)


def main() -> None:
    print("=== Fast Verbose Target 2A: v=23 d1=11,12,13 (d_floor=6, r=5) + v=24 d1=7,8 ===")
    run_d1_verbose(23, 32, 11, d_floor=6, max_r=5)
    run_d1_verbose(23, 32, 12, d_floor=6, max_r=4)
    run_d1_verbose(23, 32, 13, d_floor=6, max_r=4)


if __name__ == "__main__":
    main()
