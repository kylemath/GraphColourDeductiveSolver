#!/usr/bin/env python3
"""
Phase 2b: Accelerated Resume of Catalogue-Complete Exact-dred_exact Benders LP (r <= 14 + p_{i,j}).
Loads all 489 already-discovered Pure-D configs instantly via LOAD_BANK (~3s), sweeps all 165k tiles,
and runs 10x-accelerated tiered r=12/13/14 (min_m=8/9/10 + early_stop=24) followed by 100% lossless
min_m=2 full certification + exact p_{i,j} outer-ring audit!
"""
import json, os, subprocess, sys, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
ORIG_LP = "/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/dissipation/race_to_corners/team_south/west_crossover/lp_567_pij_verified.json"
SERVER_BIN = f"{BASE}/benders_oracle_server"

def edge_tuple(d, w, s, i):
    return (d, w[i], w[(i - 1) % d], w[(i + 1) % d], s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d])
def rev_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_v, d_u, w_L, w_R, w_LL, w_RR, s_L, s_R)
def mirror_edge(e):
    d_u, d_v, w_R, w_L, s_R, s_L, w_RR, w_LL = e
    return (d_u, d_v, w_L, w_R, s_L, s_R, w_LL, w_RR)

def verify_dual_balance(supp_list):
    edge_bal = {}
    for x in supp_list:
        d = x["d"]; w = [int(c) for c in x["w"]]; s = [int(c) for c in x["s"]]; wgt = x["weight"]
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e))
            cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr: continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            edge_bal[key] = edge_bal.get(key, 0.0) + wgt * sgn
    return max((abs(v) for v in edge_bal.values()), default=0.0), len(edge_bal)

def main():
    max_wall = float(sys.argv[1]) if len(sys.argv) >= 2 else 360.0
    t0 = time.time()
    bank_path = f"{BASE}/benders_discovered_pured_bank.txt"
    dead189_path = f"{BASE}/dead_of_189.txt"
    alive189_path = f"{BASE}/alive_of_189.txt"

    alive_189 = set()
    for line in open(alive189_path):
        p = line.split()
        if p: alive_189.add((int(p[0]), p[1], p[2]))

    # Load previous history so combined trajectory is seamless
    prev_hist = []
    if os.path.exists(f"{BASE}/benders_checkpoint.json"):
        prev_hist = json.load(open(f"{BASE}/benders_checkpoint.json")).get("history", [])
    start_rnd = len(prev_hist)

    proc = subprocess.Popen(["nice", "-n", "10", SERVER_BIN], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def send(cmd):
        proc.stdin.write(cmd + "\n"); proc.stdin.flush()
    def recv():
        line = proc.stdout.readline()
        if not line: raise RuntimeError("Oracle server exited")
        return line.strip()

    send(f"INIT {BASE}/wheel_ac_survivors.txt {BASE}/true_alive_d5.txt {dead189_path} {alive189_path} {bank_path}")
    ir = recv().split(); assert ir[0] == "OK"
    print(f"[RESUME INIT] alive={ir[2]} (d5={ir[3]}, d6={ir[4]}, d7={ir[5]}) [{time.time()-t0:.1f}s]", flush=True)

    send(f"LOAD_BANK {bank_path}")
    lr = recv().split(); assert lr[0] == "LOAD_RESULT", lr
    n_loaded, sk, wk, rem, c5, c6, c7 = map(int, lr[1:8])
    print(f"[LOAD_BANK] loaded={n_loaded} configs, sweep_killed={sk}, wheel_killed={wk} -> alive={rem} (d5={c5}, d6={c6}, d7={c7}) [{time.time()-t0:.1f}s]", flush=True)

    alive_dump = f"{BASE}/_benders_resume_alive.txt"
    send(f"DUMP_ALIVE {alive_dump}")
    assert recv().split()[0] == "OK"

    master_ids, rows, keys = [], [], []
    master_to_row = {}
    with open(alive_dump) as f:
        for line in f:
            p = line.split()
            if not p: continue
            mid = int(p[0]); d = int(p[1])
            r_idx = len(rows); master_to_row[mid] = r_idx
            master_ids.append(mid)
            rows.append((d, tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3])))
            keys.append((d, p[2], p[3]))
    os.remove(alive_dump)

    edge_map = {}
    Ai, Aj, Av = [], [], []
    rhs = np.zeros(len(rows), dtype=float)
    for r_idx, (d, w, s) in enumerate(rows):
        rhs[r_idx] = -(6.0 - d)
        Ai.append(r_idx); Aj.append(0); Av.append(-1.0)
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e)); cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr: continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            if key not in edge_map: edge_map[key] = 1 + len(edge_map)
            Ai.append(r_idx); Aj.append(edge_map[key]); Av.append(sgn)
    nvars = 1 + len(edge_map)
    A_ub = coo_matrix((Av, (Ai, Aj)), shape=(len(rows), nvars)).tocsr()
    c = np.zeros(nvars); c[0] = 1.0
    bounds = [(None, None)] + [(-2.0, 2.0)] * (nvars - 1)
    dead_mask = np.zeros(len(rows), dtype=bool)
    d5_rows = [i for i, (d, _, _) in enumerate(rows) if d == 5]
    d6_rows = [i for i, (d, _, _) in enumerate(rows) if d == 6]
    d7_rows = [i for i, (d, _, _) in enumerate(rows) if d == 7]
    active = set(d5_rows + d6_rows[:3000] + d7_rows[:3000])

    clean_0ws_fast = set(i for i, k in enumerate(keys) if k[0] == 5 or k in alive_189)
    clean_0ws_full = set(i for i, k in enumerate(keys) if k[0] == 5 or k in alive_189)
    clean_pij_r14 = set()

    total_cfgs = n_loaded
    history = list(prev_hist)
    status_final = "TIME_LIMIT"

    for step in range(80):
        rnd = start_rnd + step
        if time.time() - t0 >= max_wall:
            print(f"[STOP] Resume wall limit ({max_wall}s) reached at round {rnd}.", flush=True)
            break

        for it in range(60):
            act_arr = np.array(sorted(i for i in active if not dead_mask[i]), dtype=int)
            res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
            assert res.status == 0
            viol = A_ub @ res.x - rhs; viol[dead_mask] = -1e9
            if float(viol.max()) <= 1e-6: break
            order = np.argsort(-viol)
            added = [int(idx) for idx in order[:4000] if viol[int(idx)] > 1e-6 and int(idx) not in active and not dead_mask[int(idx)]]
            if not added: break
            active.update(added)
            if res.fun > 1e-5 and it >= 10: break

        act_arr = np.array(sorted(i for i in active if not dead_mask[i]), dtype=int)
        res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
        t_val = float(res.fun)
        viol_all = A_ub @ res.x - rhs; viol_all[dead_mask] = -1e9
        mv_all = float(viol_all.max())

        if t_val <= 1e-7:
            if mv_all > 1e-6:
                order = np.argsort(-viol_all)
                for idx in order[:5000]:
                    if viol_all[int(idx)] <= 1e-6: break
                    if not dead_mask[int(idx)]: active.add(int(idx))
                continue
            status_final = "OUTCOME_A_CLOSURE"
            inv_edge = {v: k for k, v in edge_map.items()}
            nz_edges = [{"edge": list(inv_edge[j]), "weight": float(res.x[j])} for j in range(1, nvars) if abs(res.x[j]) > 1e-8]
            with open(f"{BASE}/benders_outcome_A_closure.json", "w") as f:
                json.dump({"status": status_final, "t_star": t_val, "max_viol_all": mv_all,
                           "total_discovered_pured_cfgs": total_cfgs, "n_nonzero_edge_rules": len(nz_edges),
                           "nonzero_edge_rules": nz_edges, "history": history}, f, indent=2)
            print(f"\n*** [OUTCOME A — CLOSURE REACHED!] t*={t_val:.10f}, viol={mv_all:.2e}, cfgs={total_cfgs} ***", flush=True)
            break

        lam = -np.asarray(res.ineqlin.marginals)
        supp_pos = np.where(lam > 1e-9)[0]
        supp_rows = [(int(act_arr[p]), float(lam[p])) for p in supp_pos]
        supp_objs = [{"row": r, "weight": w, "d": keys[r][0], "w": keys[r][1], "s": keys[r][2]} for r, w in supp_rows]
        max_bal, n_ec = verify_dual_balance(supp_objs)
        assert max_bal < 1e-10

        # Prioritize highest-weight unchecked dual-support tiles FIRST!
        supp_sorted_r = [r for r, _ in sorted(supp_rows, key=lambda x: -x[1])]
        unchecked_fast = [r for r in supp_sorted_r if r not in clean_0ws_fast and not dead_mask[r]]
        bk_tot = sk_tot = wk_tot = nc_tot = pij_killed = 0
        tier_used = "NONE"

        if unchecked_fast:
            # Fast tiers: (12, 8, 24) -> (13, 9, 24) -> (14, 10, 24)!
            for mr, mm, es in [(12, 8, 24), (13, 9, 24), (14, 10, 24)]:
                tier_used = f"fast_r{mr}m{mm}"
                mids = [master_ids[r] for r in unchecked_fast if not dead_mask[r]]
                if not mids: break
                send(f"AUDIT_BATCH {mr} {mm} {es} {len(mids)} " + " ".join(map(str, mids)))
                rline = recv().split(); assert rline[0] == "RESULT", rline
                bk, sk, wk, nc = map(int, rline[1:5])
                kline = recv().split(); assert kline[0] == "KILLED"
                nk = int(kline[1])
                for mid in (int(x) for x in kline[2:2 + nk]):
                    ri = master_to_row.get(mid, -1)
                    if ri != -1: dead_mask[ri] = True; active.discard(ri)
                bk_tot += bk; sk_tot += sk; wk_tot += wk; nc_tot += nc; total_cfgs += nc
                if bk > 0 or sk > 0 or wk > 0: break
                if mr == 14:
                    for r in unchecked_fast:
                        if not dead_mask[r]: clean_0ws_fast.add(r)

        if bk_tot == 0 and sk_tot == 0 and wk_tot == 0:
            if mv_all > 1e-6:
                tier_used = "LP_TIGHTEN"
                order = np.argsort(-viol_all)
                for idx in order[:4000]:
                    if viol_all[int(idx)] <= 1e-6: break
                    if not dead_mask[int(idx)]: active.add(int(idx))
            else:
                # 1. Run p_{i,j} outer-ring check FIRST (super fast!) before doing slow min_m=2 certification!
                pij_todo = [r for r in supp_sorted_r if r not in clean_pij_r14 and not dead_mask[r]]
                if pij_todo:
                    tier_used = "PIJ_r14"
                    mids = [master_ids[r] for r in pij_todo]
                    send(f"AUDIT_PIJ 14 {len(mids)} " + " ".join(map(str, mids)))
                    pline = recv().split(); assert pline[0] == "PIJ_RESULT", pline
                    pk, wk = int(pline[1]), int(pline[2])
                    kline = recv().split(); assert kline[0] == "KILLED"
                    nk = int(kline[1])
                    for mid in (int(x) for x in kline[2:2 + nk]):
                        ri = master_to_row.get(mid, -1)
                        if ri != -1: dead_mask[ri] = True; active.discard(ri)
                    pij_killed = pk; wk_tot += wk
                    if pk == 0:
                        for r in pij_todo: clean_pij_r14.add(r)
                else:
                    # 2. Final lossless min_m=2 full certification on all unchecked_full tiles!
                    unchecked_full = [r for r in supp_sorted_r if r not in clean_0ws_full and not dead_mask[r]]
                    if unchecked_full:
                        tier_used = "CERT_DENS_r14"
                        mids = [master_ids[r] for r in unchecked_full]
                        send(f"AUDIT_BATCH 14 -1 16 {len(mids)} " + " ".join(map(str, mids)))
                        rline = recv().split(); assert rline[0] == "RESULT", rline
                        bk, sk, wk, nc = map(int, rline[1:5])
                        kline = recv().split(); assert kline[0] == "KILLED"
                        nk = int(kline[1])
                        for mid in (int(x) for x in kline[2:2 + nk]):
                            ri = master_to_row.get(mid, -1)
                            if ri != -1: dead_mask[ri] = True; active.discard(ri)
                        bk_tot += bk; sk_tot += sk; wk_tot += wk; nc_tot += nc; total_cfgs += nc
                        if bk == 0:
                            for r in unchecked_full: clean_0ws_full.add(r)

        rem_alive = int((~dead_mask).sum())
        rem_d5 = sum(1 for i in d5_rows if not dead_mask[i])
        rem_d6 = sum(1 for i in d6_rows if not dead_mask[i])
        rem_d7 = sum(1 for i in d7_rows if not dead_mask[i])
        el = time.time() - t0
        rec = {
            "round": rnd, "t_star": t_val, "v_floor": 12.0 / t_val, "max_viol_all": mv_all,
            "max_dual_bal": max_bal, "supp_size": len(supp_rows), "tier": tier_used,
            "batch_killed": bk_tot, "pij_killed": pij_killed, "sweep_killed": sk_tot, "wheel_killed": wk_tot,
            "new_cfgs": nc_tot, "total_cfgs": total_cfgs,
            "alive_rem": rem_alive, "alive_d5": rem_d5, "alive_d6": rem_d6, "alive_d7": rem_d7, "elapsed_s": round(el, 1)
        }
        history.append(rec)
        print(
            f"[RND {rnd:2d}] t*={t_val:.8f} (V>={12/t_val:5.1f}) viol={mv_all:.1e} bal={max_bal:.1e} "
            f"supp={len(supp_rows):3d} tier={tier_used:13s} kill(b={bk_tot},pij={pij_killed},sw={sk_tot},wh={wk_tot}) "
            f"+cfgs={nc_tot:2d}(tot={total_cfgs:3d}) rem={rem_alive:6d}({rem_d5},{rem_d6},{rem_d7}) [+{el:.1f}s]",
            flush=True,
        )

        with open(f"{BASE}/benders_checkpoint.json", "w") as f:
            json.dump({"status": "RUNNING", "total_discovered_cfgs": total_cfgs, "history": history}, f, indent=2)

        if (mv_all <= 1e-6 and bk_tot == 0 and pij_killed == 0 and sk_tot == 0 and wk_tot == 0
                and all(r in clean_0ws_full and r in clean_pij_r14 for r, _ in supp_rows)):
            status_final = "OUTCOME_B_CERTIFIED_OBSTRUCTION"
            deg_mass = {5: 0.0, 6: 0.0, 7: 0.0}
            for x in supp_objs: deg_mass[x["d"]] += x["weight"]
            supp_sorted = sorted(supp_objs, key=lambda x: -x["weight"])
            with open(f"{BASE}/benders_outcome_B_obstruction.json", "w") as f:
                json.dump({
                    "status": status_final, "t_star": t_val, "v_floor": 12.0 / t_val,
                    "max_viol_all": mv_all, "max_dual_bal": max_bal, "n_edge_classes": n_ec,
                    "dual_support_size": len(supp_sorted), "dual_deg_mass": deg_mass,
                    "total_discovered_pured_cfgs": total_cfgs,
                    "alive_remaining": {"total": rem_alive, "d5": rem_d5, "d6": rem_d6, "d7": rem_d7},
                    "dual_support": [{"weight": x["weight"], "d": x["d"], "w": x["w"], "s": x["s"]} for x in supp_sorted],
                    "history": history
                }, f, indent=2)
            print(f"\n*** [OUTCOME B — GENUINE CATALOGUE-COMPLETE OBSTRUCTION!] t*_true={t_val:.10f} (V>={12/t_val:.2f}), supp={len(supp_sorted)}, bal={max_bal:.2e} ***", flush=True)
            break

    with open(f"{BASE}/benders_checkpoint.json", "w") as f:
        json.dump({"status": status_final, "total_discovered_cfgs": total_cfgs, "history": history}, f, indent=2)
    send("QUIT")
    proc.wait(timeout=10)
    print(f"[EXIT] status={status_final}, total_cfgs={total_cfgs}, resume_elapsed={time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
