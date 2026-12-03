#!/usr/bin/env python3
"""
Phase 6 Step A: Drive crown15 Diameter-4 dred_exact (r <= 14) Pruning to FULL 0-Kill Convergence!
Resumes directly from P5-A RND 2 (49,382 alive crown15 crowns, 145,894 alive 2-balls, t* = 0.016642).
Uses fast tiered off=4 (m >= r-4) rounds until 0 kills, then full lossless off=5 (m >= r-5) certification!
"""
import json, os, subprocess, sys, time
from collections import defaultdict, Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"

def corner12(d, w, s, i):
    p = w[(i - 1) % d]; r = w[(i + 2) % d]
    return (d, w[i], w[(i + 1) % d], p, s[i], r,
            w[(i - 2) % d], s[(i - 1) % d], s[(i + 1) % d], w[(i + 3) % d],
            s[(i - 2) % d] if p == 5 else 0, s[(i + 2) % d] if r == 5 else 0)
def mir_corner12(c):
    a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = c
    return (a, c_, b, r, q, p, t5_, t4_, t1_, t0_, zr, zp)
def canon_p12(c):
    m = mir_corner12(c); return c if c <= m else m

def rot_c12(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_ = C
    return (b,c_,a,q,r,p,t2_,t3_,t4_,t5_,t0_,t1_)
def mir_c12(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_ = C
    return (a,c_,b,r,q,p,t5_,t4_,t3_,t2_,t1_,t0_)
def canon_c12(C):
    r1 = rot_c12(C); r2 = rot_c12(r1)
    return min(C, r1, r2, mir_c12(C), mir_c12(r1), mir_c12(r2))

def rot_c15(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = C
    return (b,c_,a,q,r,p,t2_,t3_,t4_,t5_,t0_,t1_,zq,zr,zp)
def mir_c15(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = C
    return (a,c_,b,r,q,p,t5_,t4_,t3_,t2_,t1_,t0_,zr,zq,zp)
def canon_c15(C):
    r1 = rot_c15(C); r2 = rot_c15(r1)
    return min(C, r1, r2, mir_c15(C), mir_c15(r1), mir_c15(r2))

def main():
    max_wall = float(sys.argv[1]) if len(sys.argv) >= 2 else 480.0
    t0 = time.time()

    # Load all_49k_crown15.txt orb IDs (preserving exact orb indexing from Phase 5!)
    orb_id_of_cc = {}
    with open(f"{BASE}/all_49k_crown15.txt") as f:
        for line in f:
            p = list(map(int, line.split()))
            if p: orb_id_of_cc[tuple(p[1:])] = p[0]
    n_orbs = len(orb_id_of_cc)

    dead_orb = np.zeros(n_orbs, dtype=bool)
    with open(f"{BASE}/dead_49k_crown15.txt") as f:
        for line in f:
            if line.strip(): dead_orb[int(line.strip())] = True
    print(f"Loaded {n_orbs} crown15 orbs, {int(dead_orb.sum())} already dead from Phase 5 [{time.time()-t0:.1f}s]", flush=True)

    # Load 145,894 alive tiles from post_phase5_stepB_alive.txt
    mids, rows, keys = [], [], []
    with open(f"{BASE}/post_phase5_stepB_alive.txt") as f:
        for line in f:
            p = line.split()
            if not p: continue
            mids.append(int(p[0])); d = int(p[1])
            rows.append((d, tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3])))
            keys.append((d, p[2], p[3]))

    c12_set = set(); p12_id = {}; tile_p12s = []
    for d, w, s in rows:
        pbs = []
        for i in range(d):
            c = corner12(d, w, s, i); m = mir_corner12(c)
            c12_set.add(c); c12_set.add(m)
            pb = c if c <= m else m
            pid = p12_id.get(pb)
            if pid is None: pid = len(p12_id); p12_id[pb] = pid
            pbs.append(pid)
        tile_p12s.append(pbs)

    by_v = defaultdict(list)
    for cv in c12_set:
        by_v[(cv[:6], cv[8], cv[9], cv[11])].append((cv[6], cv[7], cv[10]))

    tr_to_orb = {}
    for cu in c12_set:
        a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = cu
        core_v = (b, c_, a, q, r, p); core_x = (c_, a, b, r, p, q)
        p0 = p12_id[canon_p12(cu)]
        for t2_, t3_, zq in by_v.get((core_v, t0_, t1_, zp), ()):
            cx = core_x + (t4_, t5_, t2_, t3_, zr, zq)
            if cx in c12_set:
                cc = canon_c15((a, b, c_, p, q, r, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr))
                oid = orb_id_of_cc.get(cc, -1)
                if oid == -1 or dead_orb[oid]: continue
                p1 = p12_id[canon_p12(core_v + (t2_, t3_, t0_, t1_, zq, zp))]
                p2 = p12_id[canon_p12(cx)]
                tr = tuple(sorted((p0, p1, p2)))
                tr_to_orb[tr] = oid

    tr_list = sorted(tr_to_orb.keys())
    tr_oids = np.array([tr_to_orb[tr] for tr in tr_list], dtype=int)
    print(f"Active crown15 table on {len(rows)} tiles: P12={len(p12_id)}, alive crown15={len(tr_list)} [{time.time()-t0:.1f}s]", flush=True)

    cfg_out = f"{BASE}/phase6_crown15_cfgs.txt"
    open(cfg_out, "w").close()

    proc = subprocess.Popen(["nice", "-n", "10", f"{BASE}/crown15_server"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def send(cmd): proc.stdin.write(cmd + "\n"); proc.stdin.flush()
    def recv():
        line = proc.stdout.readline()
        if not line: raise RuntimeError("crown15_server exited")
        return line.strip()

    send(f"INIT {BASE}/all_49k_crown15.txt {cfg_out}")
    assert recv().startswith("OK")
    send(f"LOAD_DEAD {BASE}/dead_49k_crown15.txt")
    print(f"[crown15_server] {recv()} [{time.time()-t0:.1f}s]", flush=True)

    n_p12 = len(p12_id); nvars = 1 + n_p12
    Ti, Tj, Tv = [], [], []
    b_tile = np.zeros(len(rows), dtype=float)
    for ri, (d, _, _) in enumerate(rows):
        b_tile[ri] = -(6.0 - d)
        Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for p in tile_p12s[ri]: acc[1 + p] = acc.get(1 + p, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
    A_tile = coo_matrix((Tv, (Ti, Tj)), shape=(len(rows), nvars)).tocsr()

    Ci, Cj, Cv = [], [], []
    for ci, (p0, p1, p2) in enumerate(tr_list):
        acc = {}
        for p in (p0, p1, p2): acc[1 + p] = acc.get(1 + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    A_crown_all = coo_matrix((Cv, (Ci, Cj)), shape=(len(tr_list), nvars)).tocsr()
    c_obj = np.zeros(nvars); c_obj[0] = 1.0
    bounds = [(None, None)] * nvars

    history = []
    total_new_cfgs = 0
    best_sol = None
    cur_off = 4  # Fast tier m >= r - 4 first; automatically escalates to lossless off = 5 once 0 kills!
    status_final = "TIME_LIMIT"

    for rnd in range(20):
        alive_idx = np.where(~dead_orb[tr_oids])[0]
        A_crown = A_crown_all[alive_idx]
        b_crown = np.zeros(len(alive_idx), dtype=float)
        A_full = vstack([A_tile, A_crown], format="csr")
        b_full = np.concatenate([b_tile, b_crown])

        tlp0 = time.time()
        res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
        assert res.status == 0, res.message
        dt_lp = time.time() - tlp0

        vt = A_tile @ res.x - b_tile; vc = A_crown @ res.x
        marg = -np.asarray(res.ineqlin.marginals)
        nt = len(rows); lam_t = marg[:nt]; z_c = marg[nt:]
        supp_t = np.where(lam_t > 1e-9)[0]; supp_c = np.where(z_c > 1e-9)[0]
        bal = A_full[:, 1:].T @ marg
        t_val = float(res.fun)
        v_fl = float(12.0 / t_val) if t_val > 1e-12 else None

        dc = {5: 0, 6: 0, 7: 0}; dm = {5: 0.0, 6: 0.0, 7: 0.0}
        for p in supp_t:
            d = keys[int(p)][0]; dc[d] += 1; dm[d] += float(lam_t[p])

        out_supp = sorted(
            [{"mid": mids[int(p)], "weight": float(lam_t[p]),
              "d": keys[int(p)][0], "w": keys[int(p)][1], "s": keys[int(p)][2]}
             for p in supp_t],
            key=lambda x: -x["weight"]
        )
        best_sol = {
            "round": rnd, "t_star": t_val, "v_floor": v_fl,
            "max_viol_tile": float(vt.max()), "max_viol_crown": float(vc.max()),
            "max_psi": float(np.abs(res.x[1:]).max()), "max_corner12_bal": float(np.abs(bal).max()),
            "sum_lam": float(lam_t[supp_t].sum()), "sum_z": float(z_c[supp_c].sum()),
            "n_tiles_total": len(rows), "n_p12": n_p12, "n_crown15_alive": len(alive_idx),
            "n_crown15_dead_total": int(dead_orb.sum()),
            "tile_support_size": len(out_supp), "crown15_support_size": len(supp_c),
            "deg_counts": dc, "deg_masses": dm, "total_new_p6_cfgs": total_new_cfgs,
            "dual_support": out_supp,
        }
        print(f"\n[P6-A RND {rnd} off={cur_off}] t*={t_val:.10f} (V>={v_fl:.2f}) alive_c15={len(alive_idx)} supp_t={len(supp_t)} supp_c={len(supp_c)} viol_t={vt.max():.2e} viol_c={vc.max():.2e} lp={dt_lp:.1f}s [{time.time()-t0:.1f}s]", flush=True)

        if t_val <= 1e-7:
            status_final = "OUTCOME_A_CLOSURE"
            print("  *** OUTCOME A: CLOSURE REACHED UNDER CROWN15!! ***", flush=True)
            history.append({"round": rnd, "off": cur_off, "t_star": t_val, "v_floor": v_fl, "alive_c15": len(alive_idx), "bk": 0, "sk": 0, "nc": 0})
            break
        if time.time() - t0 >= max_wall:
            print(f"  [TIME CAP {max_wall}s reached]", flush=True)
            history.append({"round": rnd, "off": cur_off, "t_star": t_val, "v_floor": v_fl, "alive_c15": len(alive_idx), "bk": 0, "sk": 0, "nc": 0})
            break

        act_oids = [int(tr_oids[alive_idx[j]]) for j in sorted(supp_c, key=lambda j: -z_c[j])]
        ta0 = time.time()
        send(f"AUDIT 14 {cur_off} {len(act_oids)} " + " ".join(map(str, act_oids)))
        rl = recv().split(); assert rl[0] == "RESULT", rl
        bk, sk, nc, rem_o, csz = map(int, rl[1:6])
        kl = recv().split(); assert kl[0] == "KILLED"
        nk = int(kl[1])
        for oid in (int(x) for x in kl[2:2+nk]): dead_orb[oid] = True
        total_new_cfgs += nc
        dt_a = time.time() - ta0
        print(f"  [AUDIT_C15 off={cur_off}] act={len(act_oids)} -> bk={bk}, sk={sk}, nc={nc} (tot_p6={total_new_cfgs}), dead_tot={int(dead_orb.sum())}, cache={csz} ({dt_a:.1f}s)", flush=True)
        history.append({"round": rnd, "off": cur_off, "t_star": t_val, "v_floor": v_fl, "alive_c15": len(alive_idx),
                        "supp_t": len(supp_t), "supp_c": len(supp_c), "bk": bk, "sk": sk, "nc": nc, "dead_tot": int(dead_orb.sum())})

        if bk == 0 and sk == 0:
            if cur_off == 4:
                print("  >>> Fast tier (m >= r - 4) reached 0 kills! Escalating to lossless m >= r - 5 certification...", flush=True)
                cur_off = 5
                # Immediately run off=5 on the same active support without re-solving LP!
                ta1 = time.time()
                send(f"AUDIT 14 5 {len(act_oids)} " + " ".join(map(str, act_oids)))
                rl2 = recv().split(); assert rl2[0] == "RESULT", rl2
                bk2, sk2, nc2, rem_o2, csz2 = map(int, rl2[1:6])
                kl2 = recv().split(); assert kl2[0] == "KILLED"
                for oid in (int(x) for x in kl2[2:2+int(kl2[1])]): dead_orb[oid] = True
                total_new_cfgs += nc2
                print(f"  [CERT off=5] act={len(act_oids)} -> bk={bk2}, sk={sk2}, nc={nc2} (tot_p6={total_new_cfgs}), dead_tot={int(dead_orb.sum())}, cache={csz2} ({time.time()-ta1:.1f}s)", flush=True)
                history.append({"round": rnd, "off": 5, "t_star": t_val, "v_floor": v_fl, "alive_c15": len(alive_idx),
                                "supp_t": len(supp_t), "supp_c": len(supp_c), "bk": bk2, "sk": sk2, "nc": nc2, "dead_tot": int(dead_orb.sum())})
                if bk2 == 0 and sk2 == 0:
                    status_final = "CROWN15_CONVERGED_0_KILLS"
                    print("  *** FULL STEP A CONVERGENCE CERTIFIED: 0 ACTIVE CROWN15 CROWNS DEAD AT r <= 14 (m >= r - 5)!! ***", flush=True)
                    break
            else:
                status_final = "CROWN15_CONVERGED_0_KILLS"
                print("  *** FULL STEP A CONVERGENCE CERTIFIED: 0 ACTIVE CROWN15 CROWNS DEAD AT r <= 14 (m >= r - 5)!! ***", flush=True)
                break

    send("QUIT"); proc.wait()

    # Save updated dead_49k_crown15_p6.txt
    with open(f"{BASE}/dead_49k_crown15_p6.txt", "w") as fout:
        for oid in np.where(dead_orb)[0]: fout.write(f"{int(oid)}\n")

    # Standalone dred_exact verification of ALL phase6_crown15_cfgs.txt!
    cfg_lines = []
    with open(cfg_out) as f:
        for line in f:
            s = line.strip()
            if not s.startswith("CFG "): continue
            parts = s.split()
            cid = parts[1]; r = int(parts[2].split("=")[1]); m = int(parts[3].split("=")[1])
            s0_exp = int(parts[4].split("=")[1]); ne = int(parts[7].split("=")[1])
            uvs = []
            for tok in parts[8:8+ne]: u, v = tok.split(":"); uvs.extend([u, v])
            cfg_lines.append((f"P6C_{cid}", r, m, s0_exp, f"P6C_{cid} {r} {m} {ne} " + " ".join(uvs)))

    if cfg_lines:
        def run_chunk(chunk):
            if not chunk: return []
            rp = subprocess.run(["nice", "-n", "10", f"{BASE}/dred_exact"],
                                input="\n".join(x[4] for x in chunk) + "\n",
                                text=True, capture_output=True, check=True)
            return rp.stdout.strip().splitlines()
        with ThreadPoolExecutor(max_workers=6) as ex:
            outs = [ln for sub in ex.map(run_chunk, [cfg_lines[i::6] for i in range(6)]) for ln in sub if ln.strip()]
        exp_s0 = {x[0]: x[3] for x in cfg_lines}
        ok_d = sum(1 for ln in outs if dict(t.split("=", 1) for t in ln.split()[1:])["D"] == "true")
        bad_s0 = sum(1 for ln in outs if int(dict(t.split("=", 1) for t in ln.split()[1:])["S0"]) != exp_s0[ln.split()[0]])
        rm_cnt = Counter((x[1], x[2]) for x in cfg_lines)
        print(f"\n[STANDALONE DRED_EXACT] Phase 6 crown15 configs: {ok_d}/{len(cfg_lines)} D=true, S0_mismatch={bad_s0}")
        print(f"  By (r, m): {dict(sorted(rm_cnt.items()))}")
        assert ok_d == len(cfg_lines) and bad_s0 == 0

    # Sweep new configs across 2-balls too!
    proc2 = subprocess.Popen(["nice", "-n", "10", f"{BASE}/benders_oracle_server"],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def s2(cmd): proc2.stdin.write(cmd + "\n"); proc2.stdin.flush()
    def r2(): return proc2.stdout.readline().strip()
    s2(f"INIT {BASE}/wheel_ac_survivors.txt {BASE}/true_alive_d5.txt {BASE}/dead_of_189.txt {BASE}/alive_of_189.txt {BASE}/_tmp_p6_unused.txt")
    assert r2().startswith("OK")
    for bp in ["benders_discovered_pured_bank.txt", "phase3_extra_pured_bank.txt", "phase3_extra_pured_bank_r2.txt",
               "phase4_crown_non2ball_cfgs.txt", "phase5_crown15_cfgs.txt", "phase6_crown15_cfgs.txt"]:
        s2(f"LOAD_BANK {BASE}/{bp}")
        print(f"SWEEP 2-balls {bp}: {r2()}", flush=True)
    s2(f"DUMP_ALIVE {BASE}/post_phase6_stepA_alive.txt")
    assert r2().startswith("OK")
    s2("QUIT"); proc2.wait()
    if os.path.exists(f"{BASE}/_tmp_p6_unused.txt"): os.remove(f"{BASE}/_tmp_p6_unused.txt")

    sys.path.insert(0, BASE)
    from phase3_crown12_converge_and_audit import audit_ac_on_support
    N_ori, tri_hist, wheel_hist = audit_ac_on_support(best_sol["dual_support"])
    best_sol["status"] = status_final
    best_sol["history"] = history
    best_sol["total_new_p6_cfgs"] = len(cfg_lines)
    best_sol["oriented_tiles"] = N_ori
    best_sol["tri_ac_hist"] = tri_hist
    best_sol["wheel_ac_hist"] = wheel_hist
    print(f"  Final P6 Step A AC: status={status_final}, ori={N_ori}, Tri-AC={tri_hist}, Wheel-AC={wheel_hist}")

    with open(f"{BASE}/phase6_stepA_crown15_converged.json", "w") as f:
        json.dump(best_sol, f, indent=2)
    print(f"Saved {BASE}/phase6_stepA_crown15_converged.json [{time.time()-t0:.1f}s]")

if __name__ == "__main__":
    main()
