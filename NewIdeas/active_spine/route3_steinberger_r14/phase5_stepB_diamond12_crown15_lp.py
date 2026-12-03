#!/usr/bin/env python3
"""
Phase 5 Step B: Exact 12-Vertex Edge-Diamond (diamond12) + 15-Vertex Pruned Triangle-Crown (crown15) LP!
Primal discharging theorem (100% unconditional for ANY finite {5,6,7} sphere T, chiral or achiral):
  Variables: t in R, psi(P12_bar) [crown15], phi(S10_bar) & omega(W8_bar) [diamond12].
  (1) Vertex inequalities (every surviving 2-ball tile k):
        (6 - d_k) + sum_i psi(P12_{k,i}) + sum_i phi(S10_{k,i}) + sum_i omega(W8_{k,i}) <= t
  (2) Triangle-crown inequalities (every surviving crown15 C):
        psi(P12_0) + psi(P12_1) + psi(P12_2) >= 0
  (3) Edge-diamond inequalities (every realizable diamond12 D across edge {u,v} with wings p,x):
        phi(S10_u) + phi(S10_v) + omega(W8_p) + omega(W8_x) >= 0
  Summing (1) over all V vertices groups psi over all F facial triangles (>=0 by (2))
  and groups phi+omega over all E undirected edges (>=0 by (3)), proving 12 <= t * V!
"""
import json, subprocess, sys, time
from collections import defaultdict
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

def spoke10(d, w, s, i):
    return (d, w[i], w[(i-1)%d], w[(i+1)%d], s[(i-1)%d], s[i], w[(i-2)%d], w[(i+2)%d], s[(i-2)%d], s[(i+1)%d])
def mir_spoke10(s10):
    u, v, p, x, t1, q, t0_, r, fpu, fxu = s10
    return (u, v, x, p, q, t1, r, t0_, fxu, fpu)
def canon_s10(s10):
    m = mir_spoke10(s10); return s10 if s10 <= m else m

def wing8(d, w, s, k):
    return (d, w[k], w[(k+1)%d], w[(k-1)%d], s[k], w[(k+2)%d], w[(k-2)%d], w[(k+3)%d])
def mir_wing8(w8):
    p, v, u, t1, x, t0_, fpv, fpu = w8
    return (p, u, v, t0_, x, t1, fpu, fpv)
def canon_w8(w8):
    m = mir_wing8(w8); return w8 if w8 <= m else m

def main():
    t0 = time.time()

    # 1. Sweep the 69 new Phase 5 Step A crown15 configs across the 2-ball table too!
    proc = subprocess.Popen(["nice", "-n", "10", f"{BASE}/benders_oracle_server"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def send(cmd): proc.stdin.write(cmd + "\n"); proc.stdin.flush()
    def recv(): return proc.stdout.readline().strip()

    send(f"INIT {BASE}/wheel_ac_survivors.txt {BASE}/true_alive_d5.txt {BASE}/dead_of_189.txt {BASE}/alive_of_189.txt {BASE}/_tmp_p5_unused.txt")
    assert recv().startswith("OK")
    for bp in ["benders_discovered_pured_bank.txt", "phase3_extra_pured_bank.txt",
               "phase3_extra_pured_bank_r2.txt", "phase4_crown_non2ball_cfgs.txt", "phase5_crown15_cfgs.txt"]:
        send(f"LOAD_BANK {BASE}/{bp}")
        print(f"LOAD {bp}: {recv()}", flush=True)
    alive_path = f"{BASE}/post_phase5_stepB_alive.txt"
    send(f"DUMP_ALIVE {alive_path}")
    assert recv().startswith("OK")
    send("QUIT"); proc.wait()

    # Load alive 2-balls
    mids, rows, keys = [], [], []
    with open(alive_path) as f:
        for line in f:
            p = line.split()
            if not p: continue
            mids.append(int(p[0])); d = int(p[1])
            rows.append((d, tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3])))
            keys.append((d, p[2], p[3]))
    nt = len(rows)

    # Load dead crown12 (1,129) and dead crown15 (245) canonical sets
    dead_c12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15.txt") if ln.split()}
    dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}
    print(f"Loaded {nt} alive tiles, {len(dead_c12)} dead crown12, {len(dead_c15)} dead crown15 [{time.time()-t0:.1f}s]", flush=True)

    # Build P12_bar, S10_bar, W8_bar indices
    c12_set = set(); p12_id = {}; tile_p12 = []
    s10_set = set(); s10_id = {}; tile_s10 = []
    w8_set = set();  w8_id = {};  tile_w8 = []

    for d, w, s in rows:
        tp, ts, tw = [], [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_set.add(c); c12_set.add(mc)
            pb = c if c <= mc else mc
            pid = p12_id.get(pb)
            if pid is None: pid = len(p12_id); p12_id[pb] = pid
            tp.append(pid)

            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_set.add(s10); s10_set.add(ms10)
            sb = s10 if s10 <= ms10 else ms10
            sid = s10_id.get(sb)
            if sid is None: sid = len(s10_id); s10_id[sb] = sid
            ts.append(sid)

            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            wb = w8 if w8 <= mw8 else mw8
            wid = w8_id.get(wb)
            if wid is None: wid = len(w8_id); w8_id[wb] = wid
            tw.append(wid)
        tile_p12.append(tp); tile_s10.append(ts); tile_w8.append(tw)

    n_p12 = len(p12_id); n_s10 = len(s10_id); n_w8 = len(w8_id)

    # Build surviving crown15 constraints
    by_v12 = defaultdict(list)
    for cv in c12_set:
        by_v12[(cv[:6], cv[8], cv[9], cv[11])].append((cv[6], cv[7], cv[10]))
    c15_triples = set()
    for cu in c12_set:
        a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = cu
        core_v = (b, c_, a, q, r, p); core_x = (c_, a, b, r, p, q)
        p0 = p12_id[canon_p12(cu)]
        for t2_, t3_, zq in by_v12.get((core_v, t0_, t1_, zp), ()):
            cx = core_x + (t4_, t5_, t2_, t3_, zr, zq)
            if cx in c12_set:
                if canon_c12((a, b, c_, p, q, r, t0_, t1_, t2_, t3_, t4_, t5_)) in dead_c12: continue
                if canon_c15((a, b, c_, p, q, r, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr)) in dead_c15: continue
                p1 = p12_id[canon_p12(core_v + (t2_, t3_, t0_, t1_, zq, zp))]
                p2 = p12_id[canon_p12(cx)]
                c15_triples.add(tuple(sorted((p0, p1, p2))))
    crown_list = sorted(c15_triples)

    # Build realizable diamond12 constraints!
    by_e8_v = defaultdict(list)
    for sv10 in s10_set:
        by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
    diam_set = set()
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = s10_id[canon_s10(su10)]
        for fxv, fpv in by_e8_v.get(rev_e8, ()):
            wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
            if wp8 not in w8_set: continue
            wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
            if wx8 not in w8_set: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            wb1 = w8_id[canon_w8(wp8)]
            wb2 = w8_id[canon_w8(wx8)]
            sk = (sb1, sb2) if sb1 <= sb2 else (sb2, sb1)
            wk = (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)
            diam_set.add((sk, wk))
    diam_list = sorted(diam_set)
    print(f"Built tables: P12={n_p12}, S10={n_s10}, W8={n_w8}, crown15={len(crown_list)}, diamond12={len(diam_list)} [{time.time()-t0:.1f}s]", flush=True)

    b_tile = np.array([-(6.0 - d) for d, _, _ in rows], dtype=float)

    # ---- RUN 1: PURE DIAMOND12 LP ----
    nvars_d = 1 + n_s10 + n_w8
    Di, Dj, Dv = [], [], []
    for di, ((sb1, sb2), (wb1, wb2)) in enumerate(diam_list):
        acc = {}
        for col in (1 + sb1, 1 + sb2, 1 + n_s10 + wb1, 1 + n_s10 + wb2):
            acc[col] = acc.get(col, 0.0) - 1.0
        for col, val in acc.items(): Di.append(di); Dj.append(col); Dv.append(val)
    A_diam_only = coo_matrix((Dv, (Di, Dj)), shape=(len(diam_list), nvars_d)).tocsr()

    Ti, Tj, Tv = [], [], []
    for ri in range(nt):
        Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for s in tile_s10[ri]: acc[1 + s] = acc.get(1 + s, 0.0) + 1.0
        for w in tile_w8[ri]:  acc[1 + n_s10 + w] = acc.get(1 + n_s10 + w, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
    A_tile_d = coo_matrix((Tv, (Ti, Tj)), shape=(nt, nvars_d)).tocsr()
    A_d_full = vstack([A_tile_d, A_diam_only], format="csr")
    b_d_full = np.concatenate([b_tile, np.zeros(len(diam_list))])
    c_d = np.zeros(nvars_d); c_d[0] = 1.0
    print(f"\n[1] Solving PURE DIAMOND12 LP {A_d_full.shape} (nnz={A_d_full.nnz})...", flush=True)
    res_d = linprog(c_d, A_ub=A_d_full, b_ub=b_d_full, bounds=[(None, None)] * nvars_d, method="highs-ipm")
    assert res_d.status == 0, res_d.message
    vt_d = A_tile_d @ res_d.x - b_tile; vd_d = A_diam_only @ res_d.x
    marg_d = -np.asarray(res_d.ineqlin.marginals)
    sp_td = np.where(marg_d[:nt] > 1e-9)[0]; sp_dd = np.where(marg_d[nt:] > 1e-9)[0]
    print(f"  >>> PURE DIAMOND12: t* = {res_d.fun:.10f} (V >= {12.0/res_d.fun:.2f} -> ceil={int(np.ceil(12.0/res_d.fun))}), supp_t={len(sp_td)}, supp_diam={len(sp_dd)}, sum(w_D)={marg_d[nt:][sp_dd].sum():.6f} (Euler 3-t*/2={3.0-res_d.fun/2:.6f}), viol_t={vt_d.max():.2e}, viol_d={vd_d.max():.2e} [{time.time()-t0:.1f}s]", flush=True)

    # ---- RUN 2: COMBINED (49,382 PRUNED CROWN15 + 41,964 DIAMOND12) LP ----
    # Columns: 0=t, 1..n_p12=psi, (1+n_p12)..(n_p12+n_s10)=phi, (1+n_p12+n_s10)..=omega
    off_s = 1 + n_p12
    off_w = 1 + n_p12 + n_s10
    nvars = 1 + n_p12 + n_s10 + n_w8

    Ci, Cj, Cv = [], [], []
    for ci, (p0, p1, p2) in enumerate(crown_list):
        acc = {}
        for p in (p0, p1, p2): acc[1 + p] = acc.get(1 + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    A_crown = coo_matrix((Cv, (Ci, Cj)), shape=(len(crown_list), nvars)).tocsr()

    Di2, Dj2, Dv2 = [], [], []
    for di, ((sb1, sb2), (wb1, wb2)) in enumerate(diam_list):
        acc = {}
        for col in (off_s + sb1, off_s + sb2, off_w + wb1, off_w + wb2):
            acc[col] = acc.get(col, 0.0) - 1.0
        for col, val in acc.items(): Di2.append(di); Dj2.append(col); Dv2.append(val)
    A_diam = coo_matrix((Dv2, (Di2, Dj2)), shape=(len(diam_list), nvars)).tocsr()

    Ti2, Tj2, Tv2 = [], [], []
    for ri in range(nt):
        Ti2.append(ri); Tj2.append(0); Tv2.append(-1.0)
        acc = {}
        for p in tile_p12[ri]: acc[1 + p] = acc.get(1 + p, 0.0) + 1.0
        for s in tile_s10[ri]: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in tile_w8[ri]:  acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        for col, val in acc.items(): Ti2.append(ri); Tj2.append(col); Tv2.append(val)
    A_tile = coo_matrix((Tv2, (Ti2, Tj2)), shape=(nt, nvars)).tocsr()

    A_full = vstack([A_tile, A_crown, A_diam], format="csr")
    b_full = np.concatenate([b_tile, np.zeros(len(crown_list)), np.zeros(len(diam_list))])
    c_obj = np.zeros(nvars); c_obj[0] = 1.0
    print(f"\n[2] Solving COMBINED (PRUNED CROWN15 + DIAMOND12) LP {A_full.shape} (nnz={A_full.nnz}) via highs-ipm...", flush=True)
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=[(None, None)] * nvars, method="highs-ipm")
    assert res.status == 0, res.message

    vt = A_tile @ res.x - b_tile; vc = A_crown @ res.x; vd = A_diam @ res.x
    marg = -np.asarray(res.ineqlin.marginals)
    nc_r = len(crown_list)
    lam_t = marg[:nt]; z_c = marg[nt:nt+nc_r]; w_d = marg[nt+nc_r:]
    supp_t = np.where(lam_t > 1e-9)[0]; supp_c = np.where(z_c > 1e-9)[0]; supp_d = np.where(w_d > 1e-9)[0]
    bal = A_full[:, 1:].T @ marg
    dc = {5: 0, 6: 0, 7: 0}; dm = {5: 0.0, 6: 0.0, 7: 0.0}
    for p in supp_t:
        d = keys[int(p)][0]; dc[d] += 1; dm[d] += float(lam_t[p])

    t_val = float(res.fun)
    print(f"\n=== PHASE 5 STEP B: COMBINED (PRUNED CROWN15 + DIAMOND12) LP [{time.time()-t0:.1f}s] ===")
    if t_val > 1e-9:
        print(f"  t*_crown15_diam12 = {t_val:.10f}  (rigorous floor V >= {12.0/t_val:.2f} -> ceil = {int(np.ceil(12.0/t_val))})")
    else:
        print(f"  *** OUTCOME A: CLOSURE REACHED ON {{5,6,7}} AT r <= 14!! t* = {t_val:.10f} ***")
    print(f"  max_viol_tile = {vt.max():.3e}, max_viol_crown = {vc.max():.3e}, max_viol_diam = {vd.max():.3e}")
    print(f"  tile_supp = {len(supp_t)}, crown15_supp = {len(supp_c)}, diam12_supp = {len(supp_d)}")
    print(f"  sum(lam) = {lam_t[supp_t].sum():.12f}, sum(z_crown) = {z_c[supp_c].sum():.12f} (Euler={2-t_val/3:.12f}), sum(w_diam) = {w_d[supp_d].sum():.12f} (Euler={3-t_val/2:.12f})")
    print(f"  deg_counts = {dc}, deg_masses = {dm}")
    print(f"  max |bal_p12| = {np.abs(bal[:n_p12]).max():.3e}, max |bal_s10| = {np.abs(bal[n_p12:n_p12+n_s10]).max():.3e}, max |bal_w8| = {np.abs(bal[n_p12+n_s10:]).max():.3e}")

    out_supp = sorted(
        [{"mid": mids[int(p)], "weight": float(lam_t[p]),
          "d": keys[int(p)][0], "w": keys[int(p)][1], "s": keys[int(p)][2]}
         for p in supp_t],
        key=lambda x: -x["weight"]
    )
    sys.path.insert(0, BASE)
    from phase3_crown12_converge_and_audit import audit_ac_on_support
    N_ori, tri_hist, wheel_hist = audit_ac_on_support(out_supp)
    print(f"  Oriented tiles: {N_ori}")
    print(f"  3-Way Triangle-AC: {tri_hist}")
    print(f"  1-Ring Wheel-AC:   {wheel_hist}")

    with open(f"{BASE}/phase5_stepB_crown15_diamond12.json", "w") as f:
        json.dump({
            "pure_diamond12_t_star": float(res_d.fun),
            "pure_diamond12_v_floor": float(12.0 / res_d.fun) if res_d.fun > 1e-12 else None,
            "pure_diamond12_supp_t": len(sp_td),
            "pure_diamond12_supp_d": len(sp_dd),
            "t_star": t_val,
            "v_floor": float(12.0 / t_val) if t_val > 1e-12 else None,
            "max_viol_tile": float(vt.max()),
            "max_viol_crown": float(vc.max()),
            "max_viol_diam": float(vd.max()),
            "max_bal_p12": float(np.abs(bal[:n_p12]).max()),
            "max_bal_s10": float(np.abs(bal[n_p12:n_p12+n_s10]).max()),
            "max_bal_w8": float(np.abs(bal[n_p12+n_s10:]).max()),
            "sum_lam": float(lam_t[supp_t].sum()),
            "sum_z_crown": float(z_c[supp_c].sum()),
            "sum_w_diam": float(w_d[supp_d].sum()),
            "n_tiles_total": nt,
            "n_p12": n_p12, "n_s10": n_s10, "n_w8": n_w8,
            "n_crown15_alive": len(crown_list), "n_diamond12": len(diam_list),
            "tile_support_size": len(out_supp),
            "crown15_support_size": len(supp_c),
            "diamond12_support_size": len(supp_d),
            "deg_counts": dc, "deg_masses": dm,
            "oriented_tiles": N_ori,
            "tri_ac_hist": tri_hist, "wheel_ac_hist": wheel_hist,
            "dual_support": out_supp,
        }, f, indent=2)
    print(f"Saved {BASE}/phase5_stepB_crown15_diamond12.json")

if __name__ == "__main__":
    main()
