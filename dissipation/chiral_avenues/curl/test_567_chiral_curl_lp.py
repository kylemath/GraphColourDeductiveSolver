#!/usr/bin/env python3
"""Avenue 4 (Part 3): Exact LP Evaluation of Chiral Triangle/Diamond Curl Rules
vs Achiral Diamond/Kite Rules on the W16 5/6/7 World (world_567_7_std.pkl).

Tests four exact LP models on world_567_7_std.pkl (110,087 R7 rows, 2,020 S5 rows, 1,984 C6 rows):
1. Model 1A (Achiral 1-Ring Diamond): edge flow depends on (d_u, d_v, {x, y})unordered.
2. Model 1B (Chiral 1-Ring Triangle/Diamond Curl): edge flow depends on ordered (d_u, d_v, x_CW, y_CCW),
   including chiral triangle curls (5,6,7)_CCW vs (5,7,6)_CW and chiral 7->7 diamond curls (5,7,6) vs (6,7,5),
   evaluated on the full mirror-complete world (N and mirror(N) both admissible).
3. Model 2A (Achiral Closed-Overlap Kite, open=false): edge flow depends on unordered pair of
   side tuples {(x, h_x, g_x), (y, h_y, g_y)}.
4. Model 2B (Chiral Closed-Overlap Kite + Face-Curl, open=false): edge flow depends on ordered
   ((x_CW, h_CW, g_CW), (y_CCW, h_CCW, g_CCW)) on the full mirror-complete world.
5. Negative Control (Single-Orientation Unchecked Mirror World): what happens if chiral rules are
   evaluated ONLY on the dihedrally-canonical representative N without enforcing its admissible mirror
   partner mirror(N)? Demonstrates why omitting mirror(N) creates a false chiral shortcut on
   individual asymmetric rows, whereas on the true S^2 world (where both N and mirror(N) are admissible)
   t* is identically equal to the achiral bound (Reynolds Z2 theorem).
"""
import collections
import json
import os
import pickle
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
PKL = "/Users/fulkanjou/GraphColour/dissipation/w16/data/world_567_7_std.pkl"


def b7(x):
    return 1 if x >= 7 else 0


def mirror_s5(w5, H, F):
    # Reflection of S5(w5, H, F): reverse w5 and F, reverse H shifted by 1
    # Because H[j] is the hat between w5[j] and w5[(j+1)%5]
    rw = tuple(reversed(w5))
    rF = tuple(reversed(F))
    rH = tuple(H[(4 - 1 - j) % 5] for j in range(5))
    return (rw, rH, rF)


def mirror_c6(L6, sc):
    rL = tuple(reversed(L6))
    rsc = tuple(sc[(5 - 1 - j) % 6] for j in range(6))
    return (rL, rsc)


def mirror_r7(w7, s7):
    rw = tuple(reversed(w7))
    rs = tuple(s7[(6 - 1 - j) % 7] for j in range(7))
    return (rw, rs)


def solve_world_lp(s_list, c_list, r_list, chiral=False, kite=False):
    t0 = time.time()
    var_idx = {}

    def get_var(k):
        if k not in var_idx:
            var_idx[k] = len(var_idx) + 1  # 0 is t
        return var_idx[k]

    def side_pair(s_cw, s_ccw):
        if chiral:
            return (s_cw, s_ccw)
        return tuple(sorted([s_cw, s_ccw]))

    Ai, Aj, Av, b = [], [], [], []
    Ei, Ej, Ev, be = [], [], [], []

    for w5, H, F in s_list:
        r = len(b)
        b.append(-1.0)
        Ai.append(r); Aj.append(0); Av.append(-1.0)
        coef = collections.Counter()
        for j in range(5):
            v = w5[j]
            x, y = w5[(j - 1) % 5], w5[(j + 1) % 5]
            hx, hy = w5[(j - 2) % 5], w5[(j + 2) % 5]
            gx7, gy7 = H[(j - 1) % 5], H[j]
            if not kite:
                if v == 7:
                    k = ("57", side_pair(x, y))
                    coef[get_var(k)] += 1.0
                elif v == 6:
                    k = ("56", side_pair(x, y))
                    coef[get_var(k)] += 1.0
            else:
                if v == 7:
                    k = ("57", side_pair((x, hx, gx7), (y, hy, gy7)))
                    coef[get_var(k)] += 1.0
                elif v == 6:
                    o6 = F[j]
                    k = ("56", side_pair((x, b7(hx), gx7), (y, b7(hy), gy7)), o6)
                    coef[get_var(k)] += 1.0
        for vid, val in coef.items():
            if val != 0.0:
                Ai.append(r); Aj.append(vid); Av.append(-val)

    for L6, sc in c_list:
        r = len(be)
        be.append(0.0)
        coef = collections.Counter()
        for i in range(6):
            u = L6[i]
            x, y = L6[(i - 1) % 6], L6[(i + 1) % 6]
            hx, hy = L6[(i - 2) % 6], L6[(i + 2) % 6]
            gx7, gy7 = b7(sc[(i - 1) % 6]), b7(sc[i])
            if not kite:
                if u == 5:
                    # Note: when u=5 sends to this 6, from u=5's perspective CW is y and CCW is x!
                    k = ("56", side_pair(y, x))
                    coef[get_var(k)] += 1.0
                elif u == 7:
                    k = ("67", side_pair(x, y))
                    coef[get_var(k)] -= 1.0
                elif u == 6:
                    k_in = ("66", side_pair(y, x))
                    k_out = ("66", side_pair(x, y))
                    coef[get_var(k_in)] += 1.0
                    coef[get_var(k_out)] -= 1.0
            else:
                if u == 5:
                    o6 = b7(L6[(i + 3) % 6])
                    # From sender 5's perspective looking at 6: CW side is y, CCW side is x!
                    k = ("56", side_pair((y, b7(sc[i]), b7(hy)), (x, b7(sc[(i - 1) % 6]), b7(hx))), o6)
                    coef[get_var(k)] += 1.0
                elif u == 7:
                    k = ("67", side_pair((x, hx, gx7), (y, hy, gy7)))
                    coef[get_var(k)] -= 1.0
                elif u == 6:
                    k_in = ("66", side_pair((y, gy7, b7(hy)), (x, gx7, b7(hx))))
                    k_out = ("66", side_pair((x, b7(hx), gx7), (y, b7(hy), gy7)))
                    coef[get_var(k_in)] += 1.0
                    coef[get_var(k_out)] -= 1.0
        for vid, val in coef.items():
            if val != 0.0:
                Ei.append(r); Ej.append(vid); Ev.append(val)

    for w7, s7 in r_list:
        r = len(b)
        b.append(1.0)
        Ai.append(r); Aj.append(0); Av.append(-1.0)
        coef = collections.Counter()
        for i in range(7):
            u = w7[i]
            x, y = w7[(i - 1) % 7], w7[(i + 1) % 7]
            gx7, gy7 = b7(w7[(i - 2) % 7]), b7(w7[(i + 2) % 7])
            hx, hy = s7[(i - 1) % 7], s7[i]
            if not kite:
                if u == 5:
                    k = ("57", side_pair(y, x))
                    coef[get_var(k)] += 1.0
                elif u == 6:
                    k = ("67", side_pair(y, x))
                    coef[get_var(k)] += 1.0
                elif u == 7:
                    k_in = ("77", side_pair(y, x))
                    k_out = ("77", side_pair(x, y))
                    coef[get_var(k_in)] += 1.0
                    coef[get_var(k_out)] -= 1.0
            else:
                if u == 5:
                    k = ("57", side_pair((y, hy, gy7), (x, hx, gx7)))
                    coef[get_var(k)] += 1.0
                elif u == 6:
                    k = ("67", side_pair((y, hy, gy7), (x, hx, gx7)))
                    coef[get_var(k)] += 1.0
                elif u == 7:
                    s_in = side_pair((y, hy, w7[(i + 2) % 7]), (x, hx, w7[(i - 2) % 7]))
                    s_out = side_pair((x, w7[(i - 2) % 7], hx), (y, w7[(i + 2) % 7], hy))
                    coef[get_var(("77", s_in))] += 1.0
                    coef[get_var(("77", s_out))] -= 1.0
        for vid, val in coef.items():
            if val != 0.0:
                Ai.append(r); Aj.append(vid); Av.append(val)

    nv = len(var_idx) + 1
    A = coo_matrix((Av, (Ai, Aj)), shape=(len(b), nv)).tocsr()
    E = coo_matrix((Ev, (Ei, Ej)), shape=(len(be), nv)).tocsr()
    c = np.zeros(nv); c[0] = 1.0
    bounds = [(None, None)] + [(-3.0, 3.0)] * (nv - 1)
    res = linprog(c, A_ub=A, b_ub=np.array(b), A_eq=E, b_eq=np.array(be), bounds=bounds, method="highs")
    return {
        "status": int(res.status),
        "t_star": float(res.fun) if res.status == 0 else None,
        "n_vars": nv - 1,
        "n_ub_rows": len(b),
        "n_eq_rows": len(be),
        "elapsed_s": round(time.time() - t0, 2),
    }


def main():
    rows = pickle.load(open(PKL, "rb"))
    s_orig = [(r[1], r[2], r[3]) for r in rows if r[0] == "S"]
    c_orig = [(r[1], r[2]) for r in rows if r[0] == "C"]
    r_orig = [(r[2], r[3]) for r in rows if r[0] == "R"]

    # Build mirror-complete row sets (including both N and mirror(N) for every admissible row)
    s_full = list(dict.fromkeys(s_orig + [mirror_s5(*x) for x in s_orig]))
    c_full = list(dict.fromkeys(c_orig + [mirror_c6(*x) for x in c_orig]))
    r_full = list(dict.fromkeys(r_orig + [mirror_r7(*x) for x in r_orig]))

    results = {}
    print("Running 1A: Achiral 1-Ring Diamond LP...")
    results["1A_achiral_1ring_diamond"] = solve_world_lp(s_orig, c_orig, r_orig, chiral=False, kite=False)
    print("  ->", results["1A_achiral_1ring_diamond"])

    print("Running 1B: Chiral 1-Ring Triangle/Diamond Curl LP (mirror-complete S^2 world)...")
    results["1B_chiral_1ring_curl_mirror_complete"] = solve_world_lp(s_full, c_full, r_full, chiral=True, kite=False)
    print("  ->", results["1B_chiral_1ring_curl_mirror_complete"])

    print("Running 1C (Negative Control): Chiral 1-Ring Curl on half-world (omitting mirror(N))...")
    results["1C_nc_chiral_1ring_half_world"] = solve_world_lp(s_orig, c_orig, r_orig, chiral=True, kite=False)
    print("  ->", results["1C_nc_chiral_1ring_half_world"])

    print("Running 2A: Achiral Closed-Overlap Kite LP...")
    results["2A_achiral_closed_kite"] = solve_world_lp(s_orig, c_orig, r_orig, chiral=False, kite=True)
    print("  ->", results["2A_achiral_closed_kite"])

    print("Running 2B: Chiral Closed-Overlap Kite + Face-Curl LP (mirror-complete S^2 world)...")
    results["2B_chiral_closed_kite_mirror_complete"] = solve_world_lp(s_full, c_full, r_full, chiral=True, kite=True)
    print("  ->", results["2B_chiral_closed_kite_mirror_complete"])

    out_path = os.path.join(HERE, "w16_chiral_curl_lp_results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print("Saved to", out_path)


if __name__ == "__main__":
    main()
