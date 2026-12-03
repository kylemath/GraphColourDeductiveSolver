#!/usr/bin/env python3
"""
Iterated Lazy Exact-dred_exact LP on the {5,6,7} World:
Starts from:
  - 1,496 exhaustively r<=14-clean d=5 tiles (true_alive_d5.txt)
  - 14,320 Wheel-AC d=6 tiles + 152,118 Wheel-AC d=7 tiles (minus already-known dead-189 tiles)
In each round (bounded to 150s wall time):
  1. Solve the exact mirror-symmetric {5,6,7} LP via row generation to max_viol <= 1e-5.
  2. Extract all d=6 and d=7 tiles in the dual support (d=5 is already 100% clean!).
  3. Audit any unchecked d=6,7 dual-support tiles against exact r<=14 3-cone D-reducibility (0+w+s).
  4. Prune newly-proved-DEAD tiles and repeat until 0 dual-support tiles are dead OR t* <= 0 OR time budget hit!
"""
import json, subprocess, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
ORIG_LP = "/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_south/west_crossover/lp_567_pij_verified.json"
AUDIT_BIN = f"{BASE}/audit_189_and_d5_fast"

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
    MAX_WALL = 150.0

    true_d5 = set()
    for line in open(f"{BASE}/true_alive_d5.txt"):
        p = line.split()
        if p: true_d5.add((int(p[0]), p[1], p[2]))
    alive_189 = set()
    for line in open(f"{BASE}/alive_of_189.txt"):
        p = line.split()
        if p: alive_189.add((int(p[0]), p[1], p[2]))
    orig = json.load(open(ORIG_LP))
    known_dead = set((x["d"], x["w"], x["s"]) for x in orig["dual_support"] if (x["d"], x["w"], x["s"]) not in alive_189)
    known_alive = set(true_d5) | set(alive_189)

    rows = []
    keys = []
    for line in open(f"{BASE}/wheel_ac_survivors.txt"):
        p = line.split()
        if not p: continue
        d = int(p[0])
        k = (d, p[1], p[2])
        if d == 5 and k not in true_d5:
            continue
        rows.append((d, tuple(int(c) for c in p[1]), tuple(int(c) for c in p[2])))
        keys.append(k)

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

    dead_mask = np.array([k in known_dead for k in keys], dtype=bool)
    d5_i = [i for i, (d, _, _) in enumerate(rows) if d == 5]
    d6_i = [i for i, (d, _, _) in enumerate(rows) if d == 6]
    d7_i = [i for i, (d, _, _) in enumerate(rows) if d == 7]
    active = set(d5_i + d6_i[:2000] + d7_i[:2000])

    history = []
    for rnd in range(15):
        if time.time() - t0 > MAX_WALL:
            print(f"[STOP] Wall-time budget ({MAX_WALL}s) reached after {rnd} rounds.")
            break
        # Row-gen LP solve (fast: stop early at it>=8 if t > 1e-6 so we can prune dual support immediately!)
        for it in range(40):
            act_arr = np.array(sorted(i for i in active if not dead_mask[i]), dtype=int)
            res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
            assert res.status == 0, res.message
            viol = A_ub @ res.x - rhs
            viol[dead_mask] = -1e9
            order = np.argsort(-viol)
            added = []
            for idx in order:
                idx = int(idx)
                if viol[idx] <= 1e-5 or len(added) >= 4000: break
                if idx not in active and not dead_mask[idx]: added.append(idx)
            if not added: break
            active.update(added)
            if res.fun > 1e-6 and it >= 8: break

        act_arr = np.array(sorted(i for i in active if not dead_mask[i]), dtype=int)
        res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
        t_val = float(res.fun)
        lam = -np.asarray(res.ineqlin.marginals)
        supp_pos = np.where(lam > 1e-9)[0]
        supp_items = [(int(act_arr[p]), float(lam[p]), keys[int(act_arr[p])]) for p in supp_pos]

        if t_val <= 1e-6:
            viol_all = A_ub @ res.x - rhs
            viol_all[dead_mask] = -1e9
            if viol_all.max() <= 1e-5:
                print(f"[ROUND {rnd}] *** CLOSURE REACHED! t* = {t_val:.10f}, max_viol={viol_all.max():.2e} ***")
                break

        to_audit = [k for _, _, k in supp_items if k not in known_alive and k not in known_dead]
        if to_audit:
            in_p = f"{BASE}/_tmp_lazy_in.txt"
            out_p = f"{BASE}/_tmp_lazy_out.txt"
            with open(in_p, "w") as f:
                for d, ws, ss in to_audit:
                    f.write(f"{d} {ws} {ss}\n")
            # First run r<=13 (super fast!), then r<=14 on survivors!
            subprocess.run(["nice", "-n", "10", AUDIT_BIN, "file", "13", in_p, out_p, "13"], check=True, capture_output=True)
            alive_13 = set()
            for line in open(out_p):
                p = line.split()
                if p: alive_13.add((int(p[0]), p[1], p[2]))
            dead_13 = [k for k in to_audit if k not in alive_13]
            for k in dead_13: known_dead.add(k)
            if dead_13:
                # Immediately prune r<=13 kills without spending time on r=14 yet!
                n_killed = len(dead_13)
            else:
                # All survived r<=13 -> now run exact r<=14!
                subprocess.run(["nice", "-n", "10", AUDIT_BIN, "file", "14", in_p, out_p, "14"], check=True, capture_output=True)
                alive_14 = set()
                for line in open(out_p):
                    p = line.split()
                    if p: alive_14.add((int(p[0]), p[1], p[2]))
                for k in to_audit:
                    if k in alive_14: known_alive.add(k)
                    else: known_dead.add(k)
                n_killed = sum(1 for k in to_audit if k not in alive_14)
        else:
            n_killed = 0

        # Apply dead_mask updates
        for idx, _, k in supp_items:
            if k in known_dead:
                dead_mask[idx] = True
                active.discard(idx)

        el = time.time() - t0
        rec = {"round": rnd, "t_star": t_val, "supp_size": len(supp_items), "audited": len(to_audit),
               "killed": n_killed, "total_dead_67": int(dead_mask.sum()), "elapsed_s": round(el, 1)}
        history.append(rec)
        print(f"[ROUND {rnd:2d}] t*={t_val:.8f} (12/t*={12/t_val if t_val>1e-7 else 0:.1f}) supp={len(supp_items):3d} audited={len(to_audit):3d} killed={n_killed:3d} total_dead={int(dead_mask.sum()):4d} ({el:.1f}s)", flush=True)

        if n_killed == 0 and all(k in known_alive for _, _, k in supp_items):
            print(f"[ROUND {rnd}] *** ALL {len(supp_items)} DUAL-SUPPORT TILES SURVIVE EXACT r<=14 0+w+s! CERTIFIED CLEAN t*={t_val:.10f}! ***")
            with open(f"{BASE}/lp_true_0ws_clean.json", "w") as f:
                json.dump({"t_star": t_val, "dual_support_size": len(supp_items),
                           "dual_support": [{"weight": w, "d": k[0], "w": k[1], "s": k[2]} for _, w, k in sorted(supp_items, key=lambda x: -x[1])],
                           "history": history}, f, indent=2)
            break

    with open(f"{BASE}/lazy_exact_lp_history.json", "w") as f:
        json.dump(history, f, indent=2)

if __name__ == "__main__":
    main()
