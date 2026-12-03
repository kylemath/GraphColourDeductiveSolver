#!/usr/bin/env python3
"""
Phase 5 Step A: Lazy Exact dred_exact (r <= 14) Pruning of 15-Vertex Wing-Cap Crowns (crown15)!
Discovers diameter-4 non-2-ball r <= 14 Pure-D configurations touching z_p, z_q, z_r,
sweeps them across all 49,627 crown15 crowns, re-solves full one-shot unbounded highs-ipm crown15 LP,
and iterates to convergence (or wall cap).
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
    max_wall = float(sys.argv[1]) if len(sys.argv) >= 2 else 380.0
    t0 = time.time()

    dead_cids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_cids}

    mids, rows, keys = [], [], []
    with open(f"{BASE}/post_phase4_stepA_alive.txt") as f:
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

    tr_to_orbs = defaultdict(set)
    all_orbs = {}
    for cu in c12_set:
        a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = cu
        core_v = (b, c_, a, q, r, p); core_x = (c_, a, b, r, p, q)
        p0 = p12_id[canon_p12(cu)]
        for t2_, t3_, zq in by_v.get((core_v, t0_, t1_, zp), ()):
            cx = core_x + (t4_, t5_, t2_, t3_, zr, zq)
            if cx in c12_set:
                if canon_c12((a, b, c_, p, q, r, t0_, t1_, t2_, t3_, t4_, t5_)) in dead_c12:
                    continue
                p1 = p12_id[canon_p12(core_v + (t2_, t3_, t0_, t1_, zq, zp))]
                p2 = p12_id[canon_p12(cx)]
                tr = tuple(sorted((p0, p1, p2)))
                cc = canon_c15((a, b, c_, p, q, r, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr))
                if cc not in all_orbs: all_orbs[cc] = len(all_orbs)
                tr_to_orbs[tr].add(all_orbs[cc])

    tr_list = sorted(tr_to_orbs.keys())
    tr_orbs_list = [sorted(tr_to_orbs[tr]) for tr in tr_list]
    multi = sum(1 for v in tr_orbs_list if len(v) > 1)
    print(f"Crown15 bijection check: tr={len(tr_list)}, unique D3-orbs={len(all_orbs)}, multi-orb trs={multi} [{time.time()-t0:.1f}s]", flush=True)

    crowns_txt = f"{BASE}/all_49k_crown15.txt"
    with open(crowns_txt, "w") as fout:
        for cc, cid in sorted(all_orbs.items(), key=lambda kv: kv[1]):
            fout.write(f"{cid} " + " ".join(map(str, cc)) + "\n")

    cfg_out = f"{BASE}/phase5_crown15_cfgs.txt"
    open(cfg_out, "w").close()

    # Launch persistent 6-thread crown15_server!
    proc = subprocess.Popen(["nice", "-n", "10", f"{BASE}/crown15_server"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def send(cmd): proc.stdin.write(cmd + "\n"); proc.stdin.flush()
    def recv():
        line = proc.stdout.readline()
        if not line: raise RuntimeError("crown15_server exited")
        return line.strip()

    send(f"INIT {crowns_txt} {cfg_out}")
    ir = recv().split(); assert ir[0] == "OK", ir
    print(f"[crown15_server INIT] entries={ir[1]}, topo_impossible_I6C={ir[2]} [{time.time()-t0:.1f}s]", flush=True)

    # Pre-build static A_tile (145,972 x (1+n_p12)) and full A_crown (len(tr_list) x (1+n_p12))!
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

    dead_orb = np.zeros(len(all_orbs), dtype=bool)
    # Note: we'll track alive tr indices dynamically (a tr dies iff ALL its orbs are dead!)
    # First check if any orbs died topologically during INIT (rare/0, handled cleanly on first audit if any)
    history = []
    total_new_cfgs = 0
    best_sol = None

    for rnd in range(12):
        alive_tr = np.array([ci for ci, orbs in enumerate(tr_orbs_list) if any(not dead_orb[o] for o in orbs)], dtype=int)
        A_crown = A_crown_all[alive_tr]
        b_crown = np.zeros(len(alive_tr), dtype=float)
        A_full = vstack([A_tile, A_crown], format="csr")
        b_full = np.concatenate([b_tile, b_crown])

        tlp0 = time.time()
        res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
        assert res.status == 0, res.message
        dt_lp = time.time() - tlp0

        vt = A_tile @ res.x - b_tile
        vc = A_crown @ res.x - b_crown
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
            "n_tiles_total": len(rows), "n_p12": n_p12, "n_crown15_alive": len(alive_tr),
            "n_crown15_pruned": len(tr_list) - len(alive_tr),
            "tile_support_size": len(out_supp), "crown15_support_size": len(supp_c),
            "deg_counts": dc, "deg_masses": dm, "total_new_crown15_cfgs": total_new_cfgs,
            "dual_support": out_supp,
        }
        print(f"\n[P5-A RND {rnd}] t*={t_val:.10f} (V>={v_fl:.2f}) alive_c15={len(alive_tr)}/{len(tr_list)} supp_t={len(supp_t)} supp_c={len(supp_c)} viol_t={vt.max():.2e} viol_c={vc.max():.2e} lp={dt_lp:.1f}s [{time.time()-t0:.1f}s]", flush=True)

        if t_val <= 1e-7:
            print("  *** OUTCOME A: CLOSURE REACHED UNDER CROWN15!! ***", flush=True)
            history.append({"round": rnd, "t_star": t_val, "v_floor": v_fl, "alive_c15": len(alive_tr), "supp_t": len(supp_t), "supp_c": len(supp_c), "bk": 0, "sk": 0, "nc": 0})
            break
        if time.time() - t0 >= max_wall:
            print(f"  [TIME CAP {max_wall}s reached]", flush=True)
            history.append({"round": rnd, "t_star": t_val, "v_floor": v_fl, "alive_c15": len(alive_tr), "supp_t": len(supp_t), "supp_c": len(supp_c), "bk": 0, "sk": 0, "nc": 0})
            break

        # Collect all alive orbs of active crowns in supp_c (sorted by descending z_c weight!)
        act_orbs = []
        seen_o = set()
        for idx_c in sorted(supp_c, key=lambda j: -z_c[j]):
            ci = int(alive_tr[idx_c])
            for o in tr_orbs_list[ci]:
                if not dead_orb[o] and o not in seen_o:
                    seen_o.add(o); act_orbs.append(o)

        ta0 = time.time()
        send(f"AUDIT 14 {len(act_orbs)} " + " ".join(map(str, act_orbs)))
        rl = recv().split(); assert rl[0] == "RESULT", rl
        bk, sk, nc, rem_o, csz = map(int, rl[1:6])
        kl = recv().split(); assert kl[0] == "KILLED"
        nk = int(kl[1])
        for oid in (int(x) for x in kl[2:2+nk]):
            dead_orb[oid] = True
        total_new_cfgs += nc
        dt_a = time.time() - ta0
        print(f"  [AUDIT_C15] active_orbs={len(act_orbs)} -> batch_killed={bk}, sweep_killed={sk}, new_cfgs={nc} (tot={total_new_cfgs}), rem_orbs={rem_o}, cache={csz} ({dt_a:.1f}s)", flush=True)
        history.append({"round": rnd, "t_star": t_val, "v_floor": v_fl, "alive_c15": len(alive_tr),
                        "supp_t": len(supp_t), "supp_c": len(supp_c), "bk": bk, "sk": sk, "nc": nc, "rem_orbs": rem_o})
        if bk == 0 and sk == 0:
            print("  *** STEP A CONVERGED: 0 ACTIVE CROWN15 CROWNS KILLED AT r <= 14! ***", flush=True)
            break

    send("QUIT"); proc.wait()

    # Save dead crown15 orb IDs for Step B!
    with open(f"{BASE}/dead_49k_crown15.txt", "w") as fout:
        for oid in np.where(dead_orb)[0]:
            fout.write(f"{int(oid)}\n")

    # Standalone dred_exact verification of ALL newly discovered phase5_crown15_cfgs.txt!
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
            cfg_lines.append((f"P5C_{cid}", r, m, s0_exp, f"P5C_{cid} {r} {m} {ne} " + " ".join(uvs)))

    if cfg_lines:
        def run_chunk(chunk):
            if not chunk: return []
            res_p = subprocess.run(["nice", "-n", "10", f"{BASE}/dred_exact"],
                                   input="\n".join(x[4] for x in chunk) + "\n",
                                   text=True, capture_output=True, check=True)
            return res_p.stdout.strip().splitlines()
        with ThreadPoolExecutor(max_workers=6) as ex:
            outs = [ln for sub in ex.map(run_chunk, [cfg_lines[i::6] for i in range(6)]) for ln in sub if ln.strip()]
        exp_s0 = {x[0]: x[3] for x in cfg_lines}
        ok_d = sum(1 for ln in outs if dict(t.split("=", 1) for t in ln.split()[1:])["D"] == "true")
        bad_s0 = sum(1 for ln in outs if int(dict(t.split("=", 1) for t in ln.split()[1:])["S0"]) != exp_s0[ln.split()[0]])
        rm_cnt = Counter((x[1], x[2]) for x in cfg_lines)
        print(f"\n[STANDALONE DRED_EXACT] Phase 5 crown15 configs: {ok_d}/{len(cfg_lines)} D=true, S0_mismatch={bad_s0}")
        print(f"  By (r, m): {dict(sorted(rm_cnt.items()))}")
        assert ok_d == len(cfg_lines) and bad_s0 == 0

    # AC audit on final Step A support
    sys.path.insert(0, BASE)
    from phase3_crown12_converge_and_audit import audit_ac_on_support
    N_ori, tri_hist, wheel_hist = audit_ac_on_support(best_sol["dual_support"])
    best_sol["history"] = history
    best_sol["total_new_crown15_cfgs"] = len(cfg_lines)
    best_sol["oriented_tiles"] = N_ori
    best_sol["tri_ac_hist"] = tri_hist
    best_sol["wheel_ac_hist"] = wheel_hist
    print(f"  Final Step A AC: ori={N_ori}, Tri-AC={tri_hist}, Wheel-AC={wheel_hist}")

    with open(f"{BASE}/phase5_stepA_crown15_pruned.json", "w") as f:
        json.dump(best_sol, f, indent=2)
    print(f"Saved {BASE}/phase5_stepA_crown15_pruned.json [{time.time()-t0:.1f}s]")

if __name__ == "__main__":
    main()
