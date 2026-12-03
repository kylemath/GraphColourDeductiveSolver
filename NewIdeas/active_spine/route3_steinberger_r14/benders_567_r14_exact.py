#!/usr/bin/env python3
"""
Phase 2: Catalogue-Complete Exact-dred_exact Lazy Benders LP on the {5, 6, 7} World (r <= 14).

Connects persistently to `benders_oracle_server` (4 threads, nice -n 10):
  - Initializes from Wheel-AC survivors + exhaustively verified true_alive_d5.txt + dead-189 kills.
  - Seed-harvests Pure-D configs from the 313 dead d=5 + 108 dead-189 tiles and sweeps ALL 168k tiles!
  - Runs exact mirror-symmetric 8-butterfly Benders LP rounds:
      * Verifies exact edge balance max |A^T lam| < 1e-12 on every dual support!
      * Tiered exact 3-cone dred_exact oracle: r<=12 -> r<=13 -> r<=14 in 0+w+s
      * Every newly discovered Pure-D config is IMMEDIATELY swept across ALL alive tiles + Wheel-AC cascade!
      * Once a dual support survives 100% of r<=14 0+w+s checks (and LP max_viol <= 1e-6), runs exact
        p_{i,j} outer-ring instantiation verification!
  - Stops cleanly upon:
      * Outcome A (t* <= 0, max_viol_all <= 1e-6): saves primal discharging rules & Pure-D config bank!
      * Outcome B (t* > 0, 0 dead in 0+w+s AND p_{i,j} up to r<=14): saves certified clean dual obstruction!
      * Wall-time limit (default 840s = 14 min): saves full checkpointed trajectory!
"""
import json
import os
import subprocess
import sys
import time
from collections import Counter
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
        d = x["d"]
        w = [int(c) for c in x["w"]]
        s = [int(c) for c in x["s"]]
        wgt = x["weight"]
        for i in range(d):
            e = edge_tuple(d, w, s, i)
            cf = min(e, mirror_edge(e))
            cr = min(rev_edge(e), mirror_edge(rev_edge(e)))
            if cf == cr:
                continue
            key, sgn = (cf, -1.0) if cf < cr else (cr, 1.0)
            edge_bal[key] = edge_bal.get(key, 0.0) + wgt * sgn
    return max((abs(v) for v in edge_bal.values()), default=0.0), len(edge_bal)

def main():
    max_wall = float(sys.argv[1]) if len(sys.argv) >= 2 else 840.0
    t0 = time.time()

    # Prepare dead_189.txt and seed_dead_all.txt (313 dead d=5 + 108 dead 189-support)
    orig = json.load(open(ORIG_LP))
    alive_189 = set()
    for line in open(f"{BASE}/alive_of_189.txt"):
        p = line.split()
        if p: alive_189.add((int(p[0]), p[1], p[2]))
    dead_189 = [(x["d"], x["w"], x["s"]) for x in orig["dual_support"] if (x["d"], x["w"], x["s"]) not in alive_189]
    dead189_path = f"{BASE}/dead_of_189.txt"
    with open(dead189_path, "w") as f:
        for d, ws, ss in dead_189:
            f.write(f"{d} {ws} {ss}\n")

    true_d5 = set()
    for line in open(f"{BASE}/true_alive_d5.txt"):
        p = line.split()
        if p: true_d5.add((int(p[0]), p[1], p[2]))
    dead_d5 = []
    for line in open(f"{BASE}/wheel_ac_survivors.txt"):
        p = line.split()
        if p and int(p[0]) == 5 and (5, p[1], p[2]) not in true_d5:
            dead_d5.append((5, p[1], p[2]))
    seed_dead_path = f"{BASE}/seed_dead_tiles.txt"
    seen_sd = set()
    with open(seed_dead_path, "w") as f:
        for t in dead_d5 + dead_189:
            if t not in seen_sd:
                seen_sd.add(t)
                f.write(f"{t[0]} {t[1]} {t[2]}\n")
    print(f"Prepared seed_dead_tiles.txt: {len(seen_sd)} known-dead tiles ({len(dead_d5)} d5 + {len(dead_189)} dead-189)", flush=True)

    bank_path = f"{BASE}/benders_discovered_pured_bank.txt"
    if os.path.exists(bank_path):
        os.remove(bank_path)

    proc = subprocess.Popen(
        ["nice", "-n", "10", SERVER_BIN],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
        bufsize=1,
    )

    def send(cmd):
        proc.stdin.write(cmd + "\n")
        proc.stdin.flush()

    def recv():
        line = proc.stdout.readline()
        if not line:
            raise RuntimeError("Oracle server exited unexpectedly")
        return line.strip()

    # 1. Initialize server
    send(f"INIT {BASE}/wheel_ac_survivors.txt {BASE}/true_alive_d5.txt {dead189_path} {BASE}/alive_of_189.txt {bank_path}")
    init_resp = recv().split()
    assert init_resp[0] == "OK", init_resp
    n_master, alive_init, d5_i, d6_i, d7_i = map(int, init_resp[1:6])
    print(f"[INIT] master={n_master}, after initial Wheel-AC: alive={alive_init} (d5={d5_i}, d6={d6_i}, d7={d7_i}) [{time.time()-t0:.1f}s]", flush=True)

    # 2. Seed harvest + global sweep from the known-dead tiles (fast r<=13 first, then r<=14!)
    for sr in (13, 14):
        send(f"SEED_SWEEP {seed_dead_path} {sr}")
        sresp = recv().split()
        assert sresp[0] == "SEED_RESULT", sresp
        kline = recv().split()
        assert kline[0] == "KILLED"
        nc, sk, wk, rem, c5, c6, c7 = map(int, sresp[1:8])
        print(f"[SEED_SWEEP r<={sr}] new_cfgs={nc}, sweep_killed={sk}, wheel_killed={wk} -> alive={rem} (d5={c5}, d6={c6}, d7={c7}) [{time.time()-t0:.1f}s]", flush=True)

    # 3. Dump remaining alive tiles with exact master IDs and build sparse LP matrix
    alive_dump = f"{BASE}/_benders_init_alive.txt"
    send(f"DUMP_ALIVE {alive_dump}")
    dresp = recv().split()
    assert dresp[0] == "OK"

    master_ids = []
    rows = []
    keys = []
    master_to_row = {}
    with open(alive_dump) as f:
        for line in f:
            p = line.split()
            if not p: continue
            mid = int(p[0]); d = int(p[1])
            r_idx = len(rows)
            master_to_row[mid] = r_idx
            master_ids.append(mid)
            rows.append((d, tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3])))
            keys.append((d, p[2], p[3]))
    os.remove(alive_dump)
    print(f"[LP BUILD] Building mirror-symmetric matrix on {len(rows)} alive tiles...", flush=True)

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
    print(f"[LP READY] shape={A_ub.shape}, nnz={A_ub.nnz} [{time.time()-t0:.1f}s]", flush=True)

    dead_mask = np.zeros(len(rows), dtype=bool)
    d5_rows = [i for i, (d, _, _) in enumerate(rows) if d == 5]
    d6_rows = [i for i, (d, _, _) in enumerate(rows) if d == 6]
    d7_rows = [i for i, (d, _, _) in enumerate(rows) if d == 7]
    active = set(d5_rows + d6_rows[:3000] + d7_rows[:3000])

    # Track which rows have been exhaustively verified clean at r<=14 in 0+w+s and p_{i,j}
    clean_0ws_r14 = set()
    for i, k in enumerate(keys):
        if k[0] == 5 or k in alive_189:
            clean_0ws_r14.add(i)
    clean_pij_r14 = set()

    history = []
    total_cfgs = int(sresp[1]) if 'sresp' in locals() else 0
    # Re-count bank lines accurately
    if os.path.exists(bank_path):
        total_cfgs = sum(1 for _ in open(bank_path))
    status_final = "TIME_LIMIT"

    for rnd in range(100):
        elapsed = time.time() - t0
        if elapsed >= max_wall:
            print(f"[STOP] Wall-clock limit ({max_wall}s) reached at round {rnd}.", flush=True)
            break

        # Check if any d=5 tiles remain at all!
        rem_d5 = sum(1 for i in d5_rows if not dead_mask[i])
        if rem_d5 == 0:
            print(f"[ROUND {rnd}] *** ZERO d=5 TILES REMAIN -> TRIVIAL CLOSURE (t* <= 0)! ***", flush=True)
            status_final = "CLOSURE_NO_D5"
            break

        # Row-generation LP solve!
        full_converged_lp = False
        for it in range(60):
            act_arr = np.array(sorted(i for i in active if not dead_mask[i]), dtype=int)
            res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
            assert res.status == 0, f"LP failed: {res.message}"
            viol = A_ub @ res.x - rhs
            viol[dead_mask] = -1e9
            mv = float(viol.max())
            if mv <= 1e-6:
                full_converged_lp = True
                break
            order = np.argsort(-viol)
            added = []
            for idx in order:
                idx = int(idx)
                if viol[idx] <= 1e-6 or len(added) >= 4000:
                    break
                if idx not in active and not dead_mask[idx]:
                    added.append(idx)
            if not added:
                full_converged_lp = True
                break
            active.update(added)
            # Only cut row-gen early if t* is clearly positive AND we've done >= 10 iters AND we still expect kills
            if res.fun > 1e-5 and it >= 10:
                break

        act_arr = np.array(sorted(i for i in active if not dead_mask[i]), dtype=int)
        res = linprog(c, A_ub=A_ub[act_arr], b_ub=rhs[act_arr], bounds=bounds, method="highs-ipm")
        assert res.status == 0
        t_val = float(res.fun)
        viol_all = A_ub @ res.x - rhs
        viol_all[dead_mask] = -1e9
        mv_all = float(viol_all.max())

        # Check Outcome A: t* <= 0 with full primal feasibility across ALL alive rows!
        if t_val <= 1e-7:
            if mv_all > 1e-6:
                # Must finish row-gen completely before claiming closure!
                print(f"[ROUND {rnd}] t*={t_val:.8f} <= 0 but max_viol={mv_all:.3e}; continuing row-gen to full feasibility...", flush=True)
                order = np.argsort(-viol_all)
                for idx in order[:5000]:
                    idx = int(idx)
                    if viol_all[idx] <= 1e-6: break
                    if not dead_mask[idx]: active.add(idx)
                continue
            # TRUE OUTCOME A: CLOSURE REACHED!
            status_final = "OUTCOME_A_CLOSURE"
            inv_edge = {v: k for k, v in edge_map.items()}
            nz_edges = [{"edge": list(inv_edge[j]), "weight": float(res.x[j])}
                        for j in range(1, nvars) if abs(res.x[j]) > 1e-8]
            out_a = {
                "status": status_final,
                "t_star": t_val,
                "max_viol_all": mv_all,
                "alive_remaining": int((~dead_mask).sum()),
                "total_discovered_pured_cfgs": total_cfgs,
                "n_nonzero_edge_rules": len(nz_edges),
                "nonzero_edge_rules": nz_edges,
                "history": history,
                "elapsed_s": time.time() - t0,
            }
            with open(f"{BASE}/benders_outcome_A_closure.json", "w") as f:
                json.dump(out_a, f, indent=2)
            print(f"\n*** [OUTCOME A — POSITIVE BREAKTHROUGH!] PURE-D r<=14 CLOSES {{5,6,7}}! t*={t_val:.10f}, max_viol={mv_all:.2e}, rules={len(nz_edges)}, discovered_cfgs={total_cfgs} ***", flush=True)
            break

        # Extract dual support and check exact edge balance!
        lam = -np.asarray(res.ineqlin.marginals)
        supp_pos = np.where(lam > 1e-9)[0]
        supp_rows = [(int(act_arr[p]), float(lam[p])) for p in supp_pos]
        supp_objs = [{"row": r, "weight": w, "d": keys[r][0], "w": keys[r][1], "s": keys[r][2]} for r, w in supp_rows]
        max_bal, n_ec = verify_dual_balance(supp_objs)
        assert max_bal < 1e-10, f"Dual edge balance error: {max_bal}"

        # Tiered 0+w+s exact dred_exact auditing: try r<=12, then r<=13, then r<=14!
        unchecked = [r for r, _ in supp_rows if r not in clean_0ws_r14 and not dead_mask[r]]
        bk_tot = sk_tot = wk_tot = nc_tot = 0
        tier_used = "NONE"

        if unchecked:
            for mr in (12, 13, 14):
                tier_used = f"0ws_r{mr}"
                mids = [master_ids[r] for r in unchecked if not dead_mask[r]]
                if not mids:
                    break
                send(f"AUDIT_BATCH {mr} {len(mids)} " + " ".join(map(str, mids)))
                rline = recv().split()
                assert rline[0] == "RESULT", rline
                bk, sk, wk, nc, rem_srv, c5, c6, c7 = map(int, rline[1:9])
                kline = recv().split()
                assert kline[0] == "KILLED"
                nk = int(kline[1])
                killed_mids = [int(x) for x in kline[2:2 + nk]]
                for mid in killed_mids:
                    r_i = master_to_row.get(mid, -1)
                    if r_i != -1:
                        dead_mask[r_i] = True
                        active.discard(r_i)
                bk_tot += bk; sk_tot += sk; wk_tot += wk; nc_tot += nc; total_cfgs += nc
                if bk > 0 or sk > 0 or wk > 0:
                    break
                if mr == 14:
                    # All unchecked survived r<=14 in 0+w+s!
                    for r in unchecked:
                        if not dead_mask[r]:
                            clean_0ws_r14.add(r)

        # If 0 killed in 0+w+s up to r<=14:
        # First ensure LP itself is fully converged across ALL remaining rows (max_viol <= 1e-6)!
        pij_killed = 0
        if bk_tot == 0 and sk_tot == 0 and wk_tot == 0:
            if mv_all > 1e-6:
                tier_used = "LP_TIGHTEN"
                order = np.argsort(-viol_all)
                for idx in order[:4000]:
                    idx = int(idx)
                    if viol_all[idx] <= 1e-6: break
                    if not dead_mask[idx]: active.add(idx)
            else:
                # Dual support is 100% 0+w+s clean up to r<=14 AND LP is globally feasible (max_viol <= 1e-6)!
                # Now run p_{i,j} outer-ring audit on all dual-support tiles not yet p_{i,j}-verified!
                pij_todo = [r for r, _ in supp_rows if r not in clean_pij_r14 and not dead_mask[r]]
                if pij_todo:
                    tier_used = "PIJ_r14"
                    mids = [master_ids[r] for r in pij_todo]
                    send(f"AUDIT_PIJ 14 {len(mids)} " + " ".join(map(str, mids)))
                    pline = recv().split()
                    assert pline[0] == "PIJ_RESULT", pline
                    pk, wk, nc, rem_srv = map(int, pline[1:5])
                    kline = recv().split()
                    assert kline[0] == "KILLED"
                    nk = int(kline[1])
                    for mid in (int(x) for x in kline[2:2 + nk]):
                        r_i = master_to_row.get(mid, -1)
                        if r_i != -1:
                            dead_mask[r_i] = True
                            active.discard(r_i)
                    pij_killed = pk; wk_tot += wk
                    if pk == 0:
                        for r in pij_todo:
                            clean_pij_r14.add(r)

        rem_alive = int((~dead_mask).sum())
        rem_d5 = sum(1 for i in d5_rows if not dead_mask[i])
        rem_d6 = sum(1 for i in d6_rows if not dead_mask[i])
        rem_d7 = sum(1 for i in d7_rows if not dead_mask[i])
        el = time.time() - t0
        rec = {
            "round": rnd,
            "t_star": t_val,
            "v_floor": 12.0 / t_val if t_val > 1e-9 else None,
            "max_viol_all": mv_all,
            "max_dual_bal": max_bal,
            "supp_size": len(supp_rows),
            "tier": tier_used,
            "batch_killed": bk_tot,
            "pij_killed": pij_killed,
            "sweep_killed": sk_tot,
            "wheel_killed": wk_tot,
            "new_cfgs": nc_tot,
            "total_cfgs": total_cfgs,
            "alive_rem": rem_alive,
            "alive_d5": rem_d5,
            "alive_d6": rem_d6,
            "alive_d7": rem_d7,
            "elapsed_s": round(el, 1),
        }
        history.append(rec)
        print(
            f"[RND {rnd:2d}] t*={t_val:.8f} (V>={12/t_val:5.1f}) viol={mv_all:.1e} bal={max_bal:.1e} "
            f"supp={len(supp_rows):3d} tier={tier_used:10s} kill(b={bk_tot},pij={pij_killed},sw={sk_tot},wh={wk_tot}) "
            f"+cfgs={nc_tot:2d}(tot={total_cfgs:3d}) rem={rem_alive:6d}({rem_d5},{rem_d6},{rem_d7}) [{el:.1f}s]",
            flush=True,
        )

        # Save live checkpoint every round
        with open(f"{BASE}/benders_checkpoint.json", "w") as f:
            json.dump({"status": "RUNNING", "history": history}, f, indent=2)

        # Check Outcome B: globally feasible LP + 0 dead in 0+w+s AND 0 dead in p_{i,j}!
        if (mv_all <= 1e-6 and bk_tot == 0 and pij_killed == 0 and sk_tot == 0 and wk_tot == 0
                and all(r in clean_0ws_r14 and r in clean_pij_r14 for r, _ in supp_rows)):
            status_final = "OUTCOME_B_CERTIFIED_OBSTRUCTION"
            deg_mass = {5: 0.0, 6: 0.0, 7: 0.0}
            for x in supp_objs:
                deg_mass[x["d"]] += x["weight"]
            supp_sorted = sorted(supp_objs, key=lambda x: -x["weight"])
            out_b = {
                "status": status_final,
                "t_star": t_val,
                "v_floor": 12.0 / t_val,
                "max_viol_all": mv_all,
                "max_dual_bal": max_bal,
                "n_edge_classes": n_ec,
                "dual_support_size": len(supp_sorted),
                "dual_deg_mass": deg_mass,
                "total_discovered_pured_cfgs": total_cfgs,
                "alive_remaining": {"total": rem_alive, "d5": rem_d5, "d6": rem_d6, "d7": rem_d7},
                "dual_support": [{"weight": x["weight"], "d": x["d"], "w": x["w"], "s": x["s"]} for x in supp_sorted],
                "history": history,
                "elapsed_s": time.time() - t0,
            }
            with open(f"{BASE}/benders_outcome_B_obstruction.json", "w") as f:
                json.dump(out_b, f, indent=2)
            print(f"\n*** [OUTCOME B — GENUINE CATALOGUE-COMPLETE OBSTRUCTION!] t*_true={t_val:.10f} (V>={12/t_val:.2f}), supp={len(supp_sorted)}, bal={max_bal:.2e}, 0+w+s & p_ij 100% ALIVE! ***", flush=True)
            break

    # Final checkpoint save & clean shutdown
    with open(f"{BASE}/benders_checkpoint.json", "w") as f:
        json.dump({"status": status_final, "total_discovered_cfgs": total_cfgs, "history": history}, f, indent=2)
    send("QUIT")
    proc.wait(timeout=10)
    print(f"[EXIT] status={status_final}, total_cfgs={total_cfgs}, elapsed={time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
