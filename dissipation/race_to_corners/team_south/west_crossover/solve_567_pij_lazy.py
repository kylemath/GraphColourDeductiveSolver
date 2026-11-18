#!/usr/bin/env python3
"""Lazy p_{i,j}-oracle row-generation LP on {5,6,7} 2-balls vs Pure-D(r<=14)."""
import json
import os
import subprocess
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

IN_PATH = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/surviving_567_2balls.txt"
CHECK_BIN = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/check_pij_dual"
TMP_TARGETS = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/pij_targets.txt"
OUT_PATH = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover/lp_567_pij_verified.json"


def edge_tuple(d, w, s, i):
    return (d, w[i], w[(i - 1) % d], w[(i + 1) % d], s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d])


def rev_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)


def mirror_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_u, d_v, w_L, w_R, s_L, s_R, w_LL, w_RR)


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
    print(f"Loaded {len(rows_2b)} 0+w+s-surviving 2-balls in {time.time()-t0:.2f}s", flush=True)

    edge_map = {}
    Ai, Aj, Av = [], [], []
    rhs = np.zeros(len(rows_2b), dtype=float)
    for r_idx, (d, w, s) in enumerate(rows_2b):
        rhs[r_idx] = -(6.0 - d)
        Ai.append(r_idx); Aj.append(0); Av.append(-1.0)
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e))
            cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr:
                continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            if key not in edge_map:
                edge_map[key] = 1 + len(edge_map)
            Ai.append(r_idx); Aj.append(edge_map[key]); Av.append(sgn)

    nvars = 1 + len(edge_map)
    A_ub = coo_matrix((Av, (Ai, Aj)), shape=(len(rows_2b), nvars)).tocsr()
    c = np.zeros(nvars, dtype=float)
    c[0] = 1.0
    bounds = [(None, None)] + [(-2.0, 2.0)] * (nvars - 1)

    pij_cache = {}  # (d, w_str, s_str) -> "ALIVE" or "DEAD"
    dead_mask = np.zeros(len(rows_2b), dtype=bool)

    d5_idx = [i for i, (d, _, _) in enumerate(rows_2b) if d == 5]
    d6_idx = [i for i, (d, _, _) in enumerate(rows_2b) if d == 6]
    d7_idx = [i for i, (d, _, _) in enumerate(rows_2b) if d == 7]
    active_set = set(d5_idx[:1000] + d6_idx[:1000] + d7_idx[:1000])

    for rnd in range(30):
        # Row-generation with highs-ipm:
        # If t > 1e-7 after >= 12 iters, we can already test the Farkas dual with check_pij_dual.
        # If t <= 1e-7, we MUST continue until added == [] (max_viol <= 1e-6 across all rows)!
        for it in range(500):
            act_arr = np.array(sorted(i for i in active_set if not dead_mask[i]), dtype=int)
            res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
            assert res.status == 0, f"LP failed: {res.message}"
            viol = A_ub @ res.x - rhs
            viol[dead_mask] = -1e9
            order = np.argsort(-viol)
            added = []
            for idx in order:
                idx = int(idx)
                if viol[idx] <= 1e-6 or len(added) >= 3000:
                    break
                if idx not in active_set and not dead_mask[idx]:
                    added.append(idx)
            print(f"  [rnd {rnd} it {it}] active={len(act_arr)} t={res.fun:.8f} max_viol={viol.max():.3e} add={len(added)}", flush=True)
            if not added:
                break
            active_set.update(added)
            if res.fun > 1e-7 and it >= 11:
                break

        # Solve final active_set with highs-ipm (already does crossover and gives exact marginals)
        act_arr = np.array(sorted(i for i in active_set if not dead_mask[i]), dtype=int)
        res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
        assert res.status == 0
        t_val = float(res.fun)
        lam = -np.asarray(res.ineqlin.marginals)
        supp_pos = np.where(lam > 1e-9)[0]
        print(f"[ROUND {rnd}] active={len(act_arr)} dead={int(dead_mask.sum())} t*={t_val:.10f} dual_supp={len(supp_pos)}", flush=True)

        if t_val <= 1e-7:
            viol_all = A_ub @ res.x - rhs
            viol_all[dead_mask] = -1e9
            mv = float(viol_all.max())
            if mv > 1e-6:
                print(f"[ROUND {rnd}] t* <= 0 but max_viol_all={mv:.3e} > 1e-6; continuing row-gen!", flush=True)
                order = np.argsort(-viol_all)
                for idx in order[:3000]:
                    idx = int(idx)
                    if viol_all[idx] <= 1e-6:
                        break
                    if not dead_mask[idx]:
                        active_set.add(idx)
                continue
            print(f"CLOSURE REACHED (t* <= 0, max_viol_all={mv:.3e})!")
            # Save nonzero edge transfers
            nz_edges = []
            inv_edge = {v: k for k, v in edge_map.items()}
            for var_idx in range(1, nvars):
                val = float(res.x[var_idx])
                if abs(val) > 1e-7:
                    nz_edges.append({"edge": list(inv_edge[var_idx]), "weight": val})
            out = {
                "status": "CLOSURE_REACHED",
                "t_star": t_val,
                "max_viol_all": float(viol_all.max()),
                "n_active": len(act_arr),
                "n_dead_pij": int(dead_mask.sum()),
                "n_nonzero_edges": len(nz_edges),
                "nonzero_edges": nz_edges,
                "elapsed_s": time.time() - t0,
            }
            with open(OUT_PATH, "w") as f:
                json.dump(out, f, indent=2)
            print(f"Saved {OUT_PATH} ({len(nz_edges)} nonzero edge rules)")
            return

        # Check p_{i,j} survival on dual support
        to_check = []
        supp_rows = []
        for pos in supp_pos:
            idx = int(act_arr[pos])
            d, w, s = rows_2b[idx]
            key = (d, "".join(map(str, w)), "".join(map(str, s)))
            supp_rows.append((idx, float(lam[pos]), key))
            if key not in pij_cache:
                to_check.append(key)

        if to_check:
            with open(TMP_TARGETS, "w") as f:
                for d, ws, ss in to_check:
                    f.write(f"{d} {ws} {ss}\n")
            proc = subprocess.run([CHECK_BIN, TMP_TARGETS], text=True, capture_output=True, check=True)
            for line in proc.stdout.splitlines():
                parts = line.split()
                if len(parts) == 4:
                    pij_cache[(int(parts[0]), parts[1], parts[2])] = parts[3]

        n_dead_supp = 0
        for idx, wgt, key in supp_rows:
            if pij_cache[key] == "DEAD":
                dead_mask[idx] = True
                active_set.discard(idx)
                n_dead_supp += 1
        print(f"[ROUND {rnd}] p_{{i,j}} check: {len(supp_rows)} supp rows, {n_dead_supp} DEAD, {len(supp_rows)-n_dead_supp} ALIVE", flush=True)

        if n_dead_supp == 0:
            print("ALL DUAL SUPPORT ROWS SURVIVE p_{i,j}! CERTIFIED OBSTRUCTION!")
            deg_mass = {5: 0.0, 6: 0.0, 7: 0.0}
            supp_list = []
            for idx, wgt, (d, ws, ss) in supp_rows:
                deg_mass[d] += wgt
                supp_list.append({"weight": wgt, "d": d, "w": ws, "s": ss})
            supp_list.sort(key=lambda x: -x["weight"])
            out = {
                "status": "CERTIFIED_OBSTRUCTION",
                "t_star": t_val,
                "n_active": len(act_arr),
                "n_dead_pij": int(dead_mask.sum()),
                "dual_support_size": len(supp_rows),
                "dual_deg_mass": deg_mass,
                "dual_support": supp_list,
                "elapsed_s": time.time() - t0,
            }
            with open(OUT_PATH, "w") as f:
                json.dump(out, f, indent=2)
            print(f"Saved {OUT_PATH}")
            return

    out = {"status": "CLOSED_OR_MAXROUND", "t_star": t_val, "n_dead_pij": int(dead_mask.sum()), "elapsed_s": time.time() - t0}
    with open(OUT_PATH, "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
