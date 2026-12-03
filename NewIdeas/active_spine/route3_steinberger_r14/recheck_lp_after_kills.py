#!/usr/bin/env python3
"""
Re-solve the exact mirror-symmetric {5,6,7} 2-ball discharging LP after removing:
  1. All 313 exhaustively-proved-DEAD d=5 tiles (killed inside 0+w+s by missing r<=14 Pure-D configs!)
  2. All 74 newly-proved-DEAD d=6,7 tiles from the 189 dual-support audit!
  3. All tiles removed by Wheel-AC!
Reports the new t*, new dual support size, and new lower bound V >= ceil(12 / t*)!
"""
import json, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
ORIG_LP = "/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_south/west_crossover/lp_567_pij_verified.json"

def edge_tuple(d, w, s, i):
    return (d, w[i], w[(i-1)%d], w[(i+1)%d], s[(i-1)%d], s[i], w[(i-2)%d], w[(i+2)%d])
def rev_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)
def mirror_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_u, d_v, w_L, w_R, s_L, s_R, w_LL, w_RR)

def main():
    t0 = time.time()
    true_d5 = set()
    for line in open(f"{BASE}/true_alive_d5.txt"):
        p = line.split()
        if p: true_d5.add((int(p[0]), p[1], p[2]))
    alive_189 = set()
    for line in open(f"{BASE}/alive_of_189.txt"):
        p = line.split()
        if p: alive_189.add((int(p[0]), p[1], p[2]))
    orig = json.load(open(ORIG_LP))
    dead_189 = set((x["d"], x["w"], x["s"]) for x in orig["dual_support"] if (x["d"], x["w"], x["s"]) not in alive_189)

    rows = []
    for line in open(f"{BASE}/wheel_ac_survivors.txt"):
        p = line.split()
        if not p: continue
        d = int(p[0])
        key = (d, p[1], p[2])
        if d == 5 and key not in true_d5:
            continue
        if key in dead_189:
            continue
        rows.append((d, tuple(int(c) for c in p[1]), tuple(int(c) for c in p[2])))
    print(f"Filtered Wheel-AC + True-d5 + Dead-189: {len(rows)} rows (d5={sum(1 for r in rows if r[0]==5)}, d6={sum(1 for r in rows if r[0]==6)}, d7={sum(1 for r in rows if r[0]==7)})")

    edge_map = {}
    Ai, Aj, Av = [], [], []
    rhs = np.zeros(len(rows), dtype=float)
    for r_idx, (d, w, s) in enumerate(rows):
        rhs[r_idx] = -(6.0 - d)
        Ai.append(r_idx); Aj.append(0); Av.append(-1.0)
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e))
            cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr: continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            if key not in edge_map: edge_map[key] = 1 + len(edge_map)
            Ai.append(r_idx); Aj.append(edge_map[key]); Av.append(sgn)
    nvars = 1 + len(edge_map)
    A_ub = coo_matrix((Av, (Ai, Aj)), shape=(len(rows), nvars)).tocsr()
    c = np.zeros(nvars); c[0] = 1.0
    bounds = [(None, None)] + [(-2.0, 2.0)] * (nvars - 1)

    d5_i = [i for i, (d, _, _) in enumerate(rows) if d == 5]
    d6_i = [i for i, (d, _, _) in enumerate(rows) if d == 6]
    d7_i = [i for i, (d, _, _) in enumerate(rows) if d == 7]
    active = set(d5_i + d6_i[:2000] + d7_i[:2000])
    for it in range(30):
        act_arr = np.array(sorted(active), dtype=int)
        res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
        assert res.status == 0, res.message
        viol = A_ub @ res.x - rhs
        order = np.argsort(-viol)
        added = []
        for idx in order:
            idx = int(idx)
            if viol[idx] <= 1e-6 or len(added) >= 4000: break
            if idx not in active: added.append(idx)
        print(f"  [it {it}] active={len(act_arr)} t={res.fun:.10f} max_viol={viol.max():.3e} add={len(added)}", flush=True)
        if not added: break
        active.update(added)

    t_new = float(res.fun)
    lam = -np.asarray(res.ineqlin.marginals)
    supp_pos = np.where(lam > 1e-9)[0]
    deg_mass = {5: 0.0, 6: 0.0, 7: 0.0}
    supp_out = []
    for pos in supp_pos:
        idx = int(act_arr[pos])
        d, w, s = rows[idx]
        wgt = float(lam[pos])
        deg_mass[d] += wgt
        supp_out.append({"weight": wgt, "d": d, "w": "".join(map(str, w)), "s": "".join(map(str, s))})
    supp_out.sort(key=lambda x: -x["weight"])
    print(f"\nNEW LP OPTIMUM (after exact d5 + dead-189 pruning): t* = {t_new:.10f} (12/t* = {12.0/t_new if t_new>1e-9 else float('inf'):.2f})")
    print(f"New dual support size: {len(supp_out)}, deg_mass: {deg_mass}, elapsed={time.time()-t0:.1f}s")
    with open(f"{BASE}/lp_after_d5_pruning.json", "w") as f:
        json.dump({"t_star": t_new, "dual_support_size": len(supp_out), "dual_deg_mass": deg_mass, "dual_support": supp_out}, f, indent=2)
    with open(f"{BASE}/new_dual_targets.txt", "w") as f:
        for x in supp_out:
            f.write(f"{x['d']} {x['w']} {x['s']}\n")

if __name__ == "__main__":
    main()
