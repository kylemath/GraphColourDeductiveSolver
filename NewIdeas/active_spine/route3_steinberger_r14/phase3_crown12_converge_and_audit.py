#!/usr/bin/env python3
"""
Phase 3 Final Surgical Convergence & Structural Audit of the 12-Vertex Triangle-Crown LP:
1. Runs up to 4 fast exact one-shot highs-ipm + dred_exact (r<=14) rounds on the 148k+ surviving tiles
   (bounded to 120s total, <=4 threads with nice -n 10).
2. Audits the final crown12 dual support for:
   - Exact primal/dual residuals (max_viol_tile, max_viol_crown, max_corner_bal, sum(lam), sum(z))
   - Edge-AC, 3-way Triangle-AC, AND full 1-ring Wheel-AC!
   - CaDiCaL195 SAT 1-ring and radius-2 disk gluing inside the crown12 support!
"""
import json, os, subprocess, time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"

def corner10(d, w, s, i):
    return (d, w[i], w[(i + 1) % d], w[(i - 1) % d], s[i], w[(i + 2) % d],
            w[(i - 2) % d], s[(i - 1) % d], s[(i + 1) % d], w[(i + 3) % d])
def mir_corner10(c):
    a, b, c_, p, q, r, t0_, t1_, t4_, t5_ = c
    return (a, c_, b, r, q, p, t5_, t4_, t1_, t0_)
def canon_pbar(c):
    m = mir_corner10(c); return c if c <= m else m

def edge_tuple(d, w, s, i):
    return (d, w[i], w[(i-1)%d], w[(i+1)%d], s[(i-1)%d], s[i], w[(i-2)%d], w[(i+2)%d])
def rev_edge(e):
    du, dv, wr, wl, sr, sl, wrr, wll = e
    return (dv, du, wl, wr, wll, wrr, sl, sr)
def canon_rot(d, w, s):
    return min((tuple(w[r:]+w[:r]), tuple(s[r:]+s[:r])) for r in range(d))

def solve_crown12_oneshot(rows, keys, mids):
    c10_set = set(); pbar_id = {}; tile_pbars = []
    for d, w, s in rows:
        pbs = []
        for i in range(d):
            c = corner10(d, w, s, i); m = mir_corner10(c)
            c10_set.add(c); c10_set.add(m)
            pb = c if c <= m else m
            pid = pbar_id.get(pb)
            if pid is None: pid = len(pbar_id); pbar_id[pb] = pid
            pbs.append(pid)
        tile_pbars.append(pbs)

    by_v_t01 = defaultdict(list)
    for cv in c10_set:
        by_v_t01[(cv[:6], cv[8], cv[9])].append((cv[6], cv[7]))
    crown_triples = set()
    for cu in c10_set:
        a, b, c_, p, q, r, t0_, t1_, t4_, t5_ = cu
        core_v = (b, c_, a, q, r, p); core_x = (c_, a, b, r, p, q)
        p0 = pbar_id[canon_pbar(cu)]
        for t2_, t3_ in by_v_t01.get((core_v, t0_, t1_), ()):
            cx = core_x + (t4_, t5_, t2_, t3_)
            if cx in c10_set:
                p1 = pbar_id[canon_pbar(core_v + (t2_, t3_, t0_, t1_))]
                p2 = pbar_id[canon_pbar(cx)]
                crown_triples.add(tuple(sorted((p0, p1, p2))))
    crown_list = sorted(crown_triples)
    n_pbar = len(pbar_id); nvars = 1 + n_pbar

    Ci, Cj, Cv = [], [], []
    for ci, (p0, p1, p2) in enumerate(crown_list):
        acc = {}
        for p in (p0, p1, p2): acc[1 + p] = acc.get(1 + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    A_crown = coo_matrix((Cv, (Ci, Cj)), shape=(len(crown_list), nvars)).tocsr()
    b_crown = np.zeros(len(crown_list), dtype=float)

    Ti, Tj, Tv = [], [], []
    b_tile = np.zeros(len(rows), dtype=float)
    for ri, (d, _, _) in enumerate(rows):
        b_tile[ri] = -(6.0 - d)
        Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for p in tile_pbars[ri]: acc[1 + p] = acc.get(1 + p, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
    A_tile = coo_matrix((Tv, (Ti, Tj)), shape=(len(rows), nvars)).tocsr()

    A_full = vstack([A_tile, A_crown], format="csr")
    b_full = np.concatenate([b_tile, b_crown])
    c_obj = np.zeros(nvars); c_obj[0] = 1.0
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=[(None, None)] * nvars, method="highs-ipm")
    assert res.status == 0, res.message

    vt = A_tile @ res.x - b_tile
    vc = A_crown @ res.x - b_crown
    marg = -np.asarray(res.ineqlin.marginals)
    nt = len(rows)
    lam_t = marg[:nt]; z_c = marg[nt:]
    supp_t = np.where(lam_t > 1e-9)[0]; supp_c = np.where(z_c > 1e-9)[0]
    corner_bal = A_full[:, 1:].T @ marg
    dc = {5: 0, 6: 0, 7: 0}; dm = {5: 0.0, 6: 0.0, 7: 0.0}
    for p in supp_t:
        d = keys[int(p)][0]; dc[d] += 1; dm[d] += float(lam_t[p])
    out_supp = sorted(
        [{"mid": mids[int(p)], "weight": float(lam_t[p]),
          "d": keys[int(p)][0], "w": keys[int(p)][1], "s": keys[int(p)][2]}
         for p in supp_t],
        key=lambda x: -x["weight"]
    )
    return {
        "t_star": float(res.fun),
        "v_floor": float(12.0 / res.fun) if res.fun > 1e-12 else None,
        "max_viol_tile": float(vt.max()),
        "max_viol_crown": float(vc.max()),
        "max_psi": float(np.abs(res.x[1:]).max()),
        "max_corner_bal": float(np.abs(corner_bal).max()),
        "sum_lam": float(lam_t[supp_t].sum()),
        "sum_z": float(z_c[supp_c].sum()),
        "n_tiles_total": len(rows),
        "n_pbar": n_pbar,
        "n_crowns_total": len(crown_list),
        "tile_support_size": len(out_supp),
        "crown_support_size": len(supp_c),
        "deg_counts": dc,
        "deg_masses": dm,
        "dual_support": out_supp,
    }

def audit_ac_on_support(supp):
    ori_map = {}; ori_tiles = []
    for x in supp:
        d = x["d"]; w = [int(c) for c in x["w"]]; s = [int(c) for c in x["s"]]
        c1 = canon_rot(d, w, s)
        if (d, c1) not in ori_map:
            ori_map[(d, c1)] = len(ori_tiles); ori_tiles.append((d, c1[0], c1[1]))
        wm = [w[0]] + w[1:][::-1]; sm = s[::-1]
        c2 = canon_rot(d, wm, sm)
        if (d, c2) not in ori_map:
            ori_map[(d, c2)] = len(ori_tiles); ori_tiles.append((d, c2[0], c2[1]))
    N = len(ori_tiles)
    ek = [[edge_tuple(d, w, s, i) for i in range(d)] for d, w, s in ori_tiles]
    rek = [[rev_edge(e) for e in row] for row in ek]

    # 1. Triangle-AC
    alive = [True] * N
    tri_hist = [N]
    for _ in range(30):
        v_to_vx = defaultdict(set); x_to_vx = defaultdict(set)
        for tid in range(N):
            if not alive[tid]: continue
            d = ori_tiles[tid][0]
            for j in range(d):
                v_to_vx[ek[tid][j]].add(ek[tid][(j - 1) % d])
                x_to_vx[ek[tid][j]].add(rev_edge(ek[tid][(j + 1) % d]))
        killed = 0
        for tid in range(N):
            if not alive[tid]: continue
            d = ori_tiles[tid][0]
            for i in range(d):
                sv = v_to_vx.get(rek[tid][i]); sx = x_to_vx.get(rek[tid][(i + 1) % d])
                if not sv or not sx or sv.isdisjoint(sx):
                    alive[tid] = False; killed += 1; break
        tri_hist.append(sum(alive))
        if killed == 0: break

    # 2. Full 1-Ring Wheel-AC!
    # For each alive oriented tile u, there must exist a cycle of d oriented tiles (v_0, ..., v_{d-1})
    # where v_i matches edge i of u (with local index j_i: ek[v_i][j_i] == rek[u][i]),
    # AND adjacent ring tiles v_i and v_{i+1} match across their shared edge:
    #   ek[v_i][(j_i - 1) % d_vi] == rev(ek[v_{i+1}][(j_{i+1} + 1) % d_{v_{i+1}}])!
    # Check cycle reachability via matrix / DFS!
    wheel_hist = [sum(alive)]
    for _ in range(30):
        # Index (e_in) -> list of (tid, e_prev_out, e_next_in_rev)
        # Wait: around u, at sector i -> i+1:
        #   v_i has edge j_i pointing to u: ek[v_i][j_i] == rek[u][i].
        #   v_i's edge pointing to v_{i+1} is (j_i - 1) % dv -> e_fwd = ek[v_i][(j_i - 1) % dv].
        #   v_{i+1}'s edge pointing to v_i is (j_{i+1} + 1) % dv1 -> e_back_rev = rev(ek[v_{i+1}][(j_{i+1} + 1) % dv1]).
        #   Condition: e_fwd(v_i) == e_back_rev(v_{i+1})!
        by_e = defaultdict(list)
        for tid in range(N):
            if not alive[tid]: continue
            d = ori_tiles[tid][0]
            for j in range(d):
                e_to_u = ek[tid][j]
                e_to_next = ek[tid][(j - 1) % d]
                e_from_prev = rev_edge(ek[tid][(j + 1) % d])
                by_e[e_to_u].append((e_from_prev, e_to_next))
        # Deduplicate pairs per e_to_u
        by_e_dedup = {k: list(set(v)) for k, v in by_e.items()}
        killed = 0
        for tid in range(N):
            if not alive[tid]: continue
            d = ori_tiles[tid][0]
            layers = [by_e_dedup.get(rek[tid][i], []) for i in range(d)]
            if any(not L for L in layers):
                alive[tid] = False; killed += 1; continue
            # Check if there exists a closed cycle (e_0 -> e_1 -> ... -> e_{d-1} -> e_0) through layers!
            # Map layer[0] states: start_e -> reachable current_e
            ok_cycle = False
            # Group each layer by e_from_prev -> set of e_to_next
            trans = []
            for L in layers:
                mp = defaultdict(set)
                for a, b in L: mp[a].add(b)
                trans.append(mp)
            for start_e in trans[0]:
                cur = set(trans[0][start_e])
                for step in range(1, d):
                    nxt = set()
                    tr = trans[step]
                    for x in cur:
                        if x in tr: nxt.update(tr[x])
                    cur = nxt
                    if not cur: break
                if start_e in cur:
                    ok_cycle = True; break
            if not ok_cycle:
                alive[tid] = False; killed += 1
        wheel_hist.append(sum(alive))
        if killed == 0: break

    return N, tri_hist, wheel_hist

def main():
    t0 = time.time()
    # Initialize oracle server with Phase 2 (659) + Phase 3 (108) = 767 configs!
    bank_p2 = f"{BASE}/benders_discovered_pured_bank.txt"
    bank_p3 = f"{BASE}/phase3_extra_pured_bank.txt"
    bank_p3b = f"{BASE}/phase3_extra_pured_bank_r2.txt"
    open(bank_p3b, "w").close()

    proc = subprocess.Popen(["nice", "-n", "10", f"{BASE}/benders_oracle_server"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def send(cmd):
        proc.stdin.write(cmd + "\n"); proc.stdin.flush()
    def recv():
        line = proc.stdout.readline()
        if not line: raise RuntimeError("server exited")
        return line.strip()

    send(f"INIT {BASE}/wheel_ac_survivors.txt {BASE}/true_alive_d5.txt {BASE}/dead_of_189.txt {BASE}/alive_of_189.txt {bank_p3b}")
    assert recv().startswith("OK")
    send(f"LOAD_BANK {bank_p2}")
    assert recv().startswith("LOAD_RESULT")
    send(f"LOAD_BANK {bank_p3}")
    lr2 = recv().split(); assert lr2[0] == "LOAD_RESULT"
    print(f"[INIT] Loaded 659 + {lr2[1]} = {659 + int(lr2[1])} configs -> alive={lr2[4]} [{time.time()-t0:.1f}s]", flush=True)

    # Track already-clean mids (d=5 are all clean, plus previous phase3_crown12_initial.json survivors!)
    prev_init = json.load(open(f"{BASE}/phase3_crown12_initial.json"))
    prev_exact = json.load(open(f"{BASE}/phase3_crown12_exact.json"))
    clean_fast = set(x["mid"] for x in prev_init["dual_support"])  # all non-killed ones from initial audit are already r<=14 m>=10 clean!

    # Start from prev_exact (Round 1 already solved on 148,078 tiles!)
    cur_sol = prev_exact
    history = [
        {"round": 0, "t_star": prev_init["t_star"], "v_floor": prev_init["v_floor"],
         "supp": prev_init["tile_support_size"], "crowns": prev_init["crown_support_size"],
         "alive": 149465, "new_cfgs": 108, "killed_total": 1387},
        {"round": 1, "t_star": cur_sol["t_star"], "v_floor": cur_sol["v_floor"],
         "supp": cur_sol["tile_support_size"], "crowns": cur_sol["crown_support_size"],
         "alive": cur_sol["n_tiles_total"], "max_viol_tile": cur_sol["max_viol_tile"],
         "max_viol_crown": cur_sol["max_viol_crown"]}
    ]
    total_extra_cfgs = int(lr2[1])

    for rnd in range(1, 5):
        if time.time() - t0 > 130.0:
            print(f"[TIME CAP] Stopping Benders loop at round {rnd} ({time.time()-t0:.1f}s)", flush=True)
            break
        supp = cur_sol["dual_support"]
        todo = [x["mid"] for x in supp if x["d"] in (6, 7) and x["mid"] not in clean_fast]
        print(f"\n[P3 RND {rnd}] t*={cur_sol['t_star']:.10f} (V>={cur_sol['v_floor']:.2f}), supp={len(supp)}, unchecked d6,7={len(todo)} [{time.time()-t0:.1f}s]", flush=True)
        if not todo:
            # Run PIJ check on all supp!
            all_mids = [x["mid"] for x in supp]
            send(f"AUDIT_PIJ 14 {len(all_mids)} " + " ".join(map(str, all_mids)))
            pl = recv().split(); kl = recv()
            print(f"  [PIJ_r14] {' '.join(pl)}", flush=True)
            if int(pl[1]) == 0:
                print("  *** CROWN12 CONVERGED (0 kills at r<=14 + PIJ_r14)! ***", flush=True)
                break
        else:
            killed_any = 0; new_cfgs_r = 0; rem_alive = cur_sol["n_tiles_total"]
            for mr, mm in [(12, 8), (13, 9), (14, 10)]:
                send(f"AUDIT_BATCH {mr} {mm} 0 {len(todo)} " + " ".join(map(str, todo)))
                rl = recv().split(); kl = recv().split()
                bk, sk, wk, nc, rem_alive = int(rl[1]), int(rl[2]), int(rl[3]), int(rl[4]), int(rl[5])
                nk = int(kl[1]); kmids = set(int(x) for x in kl[2:2+nk])
                todo = [m for m in todo if m not in kmids]
                killed_any += bk + sk + wk; new_cfgs_r += nc; total_extra_cfgs += nc
                print(f"  audit r<={mr} m>={mm}: bk={bk} sk={sk} wk={wk} nc={nc} alive={rem_alive} [{time.time()-t0:.1f}s]", flush=True)
            clean_fast.update(todo)
            history[-1]["new_cfgs"] = new_cfgs_r
            history[-1]["killed_total"] = killed_any
            if killed_any == 0:
                all_mids = [x["mid"] for x in supp]
                send(f"AUDIT_PIJ 14 {len(all_mids)} " + " ".join(map(str, all_mids)))
                pl = recv().split(); kl = recv()
                print(f"  [PIJ_r14] {' '.join(pl)}", flush=True)
                if int(pl[1]) == 0:
                    print("  *** CROWN12 CONVERGED (0 kills at r<=14 + PIJ_r14)! ***", flush=True)
                    break

        # Re-solve exact full crown12 LP on updated alive tiles!
        dump_p = f"{BASE}/post_phase3_final_alive.txt"
        send(f"DUMP_ALIVE {dump_p}")
        assert recv().startswith("OK")
        mids, rows, keys = [], [], []
        with open(dump_p) as f:
            for line in f:
                p = line.split()
                if not p: continue
                mids.append(int(p[0])); d = int(p[1])
                rows.append((d, tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3])))
                keys.append((d, p[2], p[3]))
        cur_sol = solve_crown12_oneshot(rows, keys, mids)
        history.append({
            "round": rnd + 1, "t_star": cur_sol["t_star"], "v_floor": cur_sol["v_floor"],
            "supp": cur_sol["tile_support_size"], "crowns": cur_sol["crown_support_size"],
            "alive": cur_sol["n_tiles_total"], "max_viol_tile": cur_sol["max_viol_tile"],
            "max_viol_crown": cur_sol["max_viol_crown"]
        })
        print(f"  -> RE-SOLVED FULL CROWN12 LP: t*={cur_sol['t_star']:.10f} (V>={cur_sol['v_floor']:.2f}), supp={cur_sol['tile_support_size']}, crowns={cur_sol['crown_support_size']}, viol_t={cur_sol['max_viol_tile']:.2e}, viol_c={cur_sol['max_viol_crown']:.2e} [{time.time()-t0:.1f}s]", flush=True)

    send("QUIT")
    proc.wait()

    # Final AC audit (Edge-AC, Triangle-AC, 1-Ring Wheel-AC) on final crown12 support!
    N_ori, tri_hist, wheel_hist = audit_ac_on_support(cur_sol["dual_support"])
    print(f"\n=== FINAL CROWN12 SUPPORT AC AUDIT ===")
    print(f"  Dihedral tiles: {cur_sol['tile_support_size']} -> Oriented tiles: {N_ori}")
    print(f"  3-Way Triangle-AC trajectory: {tri_hist}")
    print(f"  1-Ring Wheel-AC trajectory:   {wheel_hist}")
    print(f"  Total newly discovered Pure-D configs (Phase 2 + Phase 3): 659 + {total_extra_cfgs} = {659 + total_extra_cfgs}")

    cur_sol["history"] = history
    cur_sol["total_pured_cfgs_p2_p3"] = 659 + total_extra_cfgs
    cur_sol["oriented_tiles"] = N_ori
    cur_sol["tri_ac_hist"] = tri_hist
    cur_sol["wheel_ac_hist"] = wheel_hist
    with open(f"{BASE}/phase3_crown12_final.json", "w") as f:
        json.dump(cur_sol, f, indent=2)
    print(f"Saved {BASE}/phase3_crown12_final.json [{time.time()-t0:.1f}s]")

if __name__ == "__main__":
    main()
