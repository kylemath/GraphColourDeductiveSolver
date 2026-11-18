#!/usr/bin/env python3
"""Solve the exact R -> inf 2-ball discharging LP (and Farkas dual) on surviving {5,6,7} 2-balls."""
import json
import os
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

IN_PATH = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/surviving_567_2balls.txt"
OUT_PATH = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/lp_567_r14_result.json"


def edge_tuple(d, w, s, i):
    d_u = d
    d_v = w[i]
    w_R = w[(i - 1) % d]
    w_L = w[(i + 1) % d]
    s_R = s[(i - 1) % d]
    s_L = s[i]
    w_RR = w[(i - 2) % d]
    w_LL = w[(i + 2) % d]
    return (d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL)


def rev_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)


def main():
    t0 = time.time()
    rows_2b = []
    with open(IN_PATH) as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            d = int(parts[0])
            w = tuple(int(c) for c in parts[1])
            s = tuple(int(c) for c in parts[2])
            rows_2b.append((d, w, s))
    print(f"Loaded {len(rows_2b)} surviving 2-balls in {time.time()-t0:.2f}s")

    # Map canonical undirected edge keys (excluding self-inverse e == rev(e))
    edge_map = {}
    Ai, Aj, Av = [], [], []
    rhs = np.zeros(len(rows_2b), dtype=float)

    for r_idx, (d, w, s) in enumerate(rows_2b):
        # Initial charge = 6 - d. Constraint: (6 - d) - sum_i f(e_i) <= t  <=>  -t - sum_i f(e_i) <= -(6 - d)
        rhs[r_idx] = -(6.0 - d)
        # Variable 0 is t
        Ai.append(r_idx)
        Aj.append(0)
        Av.append(-1.0)
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            re = rev_edge(e)
            if e == re:
                continue
            if e < re:
                key, sgn = e, -1.0
            else:
                key, sgn = re, 1.0
            if key not in edge_map:
                edge_map[key] = 1 + len(edge_map)
            Ai.append(r_idx)
            Aj.append(edge_map[key])
            Av.append(sgn)

    nvars = 1 + len(edge_map)
    A_ub = coo_matrix((Av, (Ai, Aj)), shape=(len(rows_2b), nvars)).tocsr()
    c = np.zeros(nvars, dtype=float)
    c[0] = 1.0  # minimize t
    bounds = [(None, None)] + [(-2.0, 2.0)] * (nvars - 1)

    # Row generation: start with 1000 rows per degree (3000 total), add 2000 most-violated per iter
    d5_idx = [i for i, (d, _, _) in enumerate(rows_2b) if d == 5]
    d6_idx = [i for i, (d, _, _) in enumerate(rows_2b) if d == 6]
    d7_idx = [i for i, (d, _, _) in enumerate(rows_2b) if d == 7]
    active = d5_idx[:1000] + d6_idx[:1000] + d7_idx[:1000]
    active_set = set(active)

    res = None
    for it in range(50):
        act_arr = np.array(sorted(active_set), dtype=int)
        A_sub = A_ub[act_arr]
        b_sub = rhs[act_arr]
        res = linprog(c, A_ub=A_sub, b_ub=b_sub, bounds=bounds, method="highs-ipm")
        assert res.status == 0, f"LP failed: {res.message}"
        viol = A_ub @ res.x - rhs
        order = np.argsort(-viol)
        added = []
        for idx in order:
            idx = int(idx)
            if viol[idx] <= 1e-7 or len(added) >= 3000:
                break
            if idx not in active_set:
                added.append(idx)
        print(f"iter {it}: active={len(active_set)}, t={res.fun:.10f}, max_viol={viol.max():.3e}, adding={len(added)}", flush=True)
        if not added:
            break
        active_set.update(added)

    # Final exact vertex solve with dual simplex on converged active set
    act_arr = np.array(sorted(active_set), dtype=int)
    res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ds")
    print(f"Converged! t* = {res.fun:.10f} in {time.time()-t0:.2f}s")

    out = {
        "n_rows": len(rows_2b),
        "n_active_rows": len(active_set),
        "n_edge_vars": len(edge_map),
        "status": int(res.status),
        "t_star": float(res.fun) if res.fun is not None else None,
    }
    if res.status == 0 and res.ineqlin is not None:
        act_sorted = sorted(active_set)
        lam = -np.asarray(res.ineqlin.marginals)
        supp_pos = np.where(lam > 1e-9)[0]
        print(f"Dual support size: {len(supp_pos)}, sum(lam)={lam[supp_pos].sum():.6f}")
        deg_mass = {5: 0.0, 6: 0.0, 7: 0.0}
        supp_list = []
        for pos in supp_pos:
            idx = act_sorted[pos]
            d, w, s = rows_2b[idx]
            wgt = float(lam[pos])
            deg_mass[d] += wgt
            supp_list.append({
                "weight": wgt,
                "d": d,
                "w": "".join(map(str, w)),
                "s": "".join(map(str, s)),
            })
        supp_list.sort(key=lambda x: -x["weight"])
        print("Dual degree mass:", deg_mass)
        print("Top 10 dual 2-balls:", supp_list[:10])
        out["dual_support_size"] = len(supp_pos)
        out["dual_deg_mass"] = deg_mass
        out["dual_support"] = supp_list

    with open(OUT_PATH, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {OUT_PATH}")


if __name__ == "__main__":
    main()
