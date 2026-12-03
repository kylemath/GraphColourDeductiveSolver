#!/usr/bin/env python3
"""
Phase 7 Step B: Exact One-Shot Unbounded highs-ipm LP for:
  (1) Pure Pruned diamond12 (removing Phase 6's 315 dead active diamonds + 58 swept tiles)
  (2) Combined Converged crown15 (49,378) + Pruned diamond12 on post_phase6_final_alive.txt (145,836 tiles)!
"""
import json, sys, time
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

def canon_d12(d12):
    u,v,p,x,t0,t1,q,r,fpu,fpv,fxu,fxv = d12
    s0 = d12
    s1 = (u,v,x,p,r,q,t1,t0,fxu,fxv,fpu,fpv)
    s2 = (v,u,x,p,q,r,t0,t1,fxv,fxu,fpv,fpu)
    s3 = (v,u,p,x,t1,t0,r,q,fpv,fpu,fxv,fxu)
    return min(s0, s1, s2, s3)

def main():
    t0 = time.time()
    mids, rows, keys = [], [], []
    with open(f"{BASE}/post_phase6_final_alive.txt") as f:
        for line in f:
            p = line.split()
            if not p: continue
            mids.append(int(p[0])); d = int(p[1])
            rows.append((d, tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3])))
            keys.append((d, p[2], p[3]))
    nt = len(rows)

    dead_c12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p6.txt") if ln.split()}
    dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}

    act_d = {int(l.split()[0]): tuple(map(int, l.split()[1:])) for l in open(f"{BASE}/active_diamond12.txt") if l.split()}
    dead_d12_ids = {int(l.split()[0]) for l in open(f"{BASE}/dead_active_diamond12.txt") if l.split()}
    dead_d12 = {act_d[k] for k in dead_d12_ids}
    assert len(dead_d12) == 315
    print(f"Loaded {nt} tiles, {len(dead_c12)} dead crown12, {len(dead_c15)} dead crown15, {len(dead_d12)} dead diamond12 [{time.time()-t0:.1f}s]", flush=True)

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

    # Surviving crown15 constraints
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

    # Surviving PRUNED diamond12 constraints!
    by_e8_v = defaultdict(list)
    for sv10 in s10_set:
        by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
    diam_set = set()
    n_killed_d12_hit = 0
    dead_hit_set = set()
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = s10_id[canon_s10(su10)]
        for fxv, fpv in by_e8_v.get(rev_e8, ()):
            wp8 = (p_, v_, u_, t1, x_, t0_, fpv, fpu)
            if wp8 not in w8_set: continue
            wx8 = (x_, u_, v_, r, p_, q, fxu, fxv)
            if wx8 not in w8_set: continue
            d12_can = canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv))
            if d12_can in dead_d12:
                dead_hit_set.add(d12_can)
                continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            wb1 = w8_id[canon_w8(wp8)]
            wb2 = w8_id[canon_w8(wx8)]
            sk = (sb1, sb2) if sb1 <= sb2 else (sb2, sb1)
            wk = (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)
            diam_set.add((sk, wk))
    diam_list = sorted(diam_set)
    print(f"Tables: P12={n_p12}, S10={n_s10}, W8={n_w8}, crown15={len(crown_list)}, pruned_diam12={len(diam_list)} (removed {len(dead_hit_set)}/315 dead tuples) [{time.time()-t0:.1f}s]", flush=True)

    b_tile = np.array([-(6.0 - d) for d, _, _ in rows], dtype=float)

    # 1. Pure Pruned diamond12 LP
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
    A_d_full = vstack([A_tile_d, A_diam_only], format="csc")
    b_d_full = np.concatenate([b_tile, np.zeros(len(diam_list))])
    c_d = np.zeros(nvars_d); c_d[0] = 1.0
    print(f"\n[1] Solving PURE PRUNED DIAMOND12 LP {A_d_full.shape}...", flush=True)
    res_d = linprog(c_d, A_ub=A_d_full, b_ub=b_d_full, bounds=[(None, None)] * nvars_d, method="highs-ipm")
    assert res_d.status == 0, res_d.message
    vt_d = A_tile_d @ res_d.x - b_tile; vd_d = A_diam_only @ res_d.x
    print(f"  >>> PURE PRUNED DIAMOND12: t* = {res_d.fun:.10f} (V >= {12.0/res_d.fun:.2f} -> ceil={int(np.ceil(12.0/res_d.fun))}), viol_t={vt_d.max():.2e}, viol_d={vd_d.max():.2e} [{time.time()-t0:.1f}s]", flush=True)

    # 2. Combined Converged crown15 + Pruned diamond12 LP
    off_s = 1 + n_p12; off_w = 1 + n_p12 + n_s10; nvars = 1 + n_p12 + n_s10 + n_w8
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
    A_full = vstack([A_tile, A_crown, A_diam], format="csc")
    b_full = np.concatenate([b_tile, np.zeros(len(crown_list)), np.zeros(len(diam_list))])
    c_obj = np.zeros(nvars); c_obj[0] = 1.0
    print(f"\n[2] Solving COMBINED (CONVERGED CROWN15 + PRUNED DIAMOND12) LP {A_full.shape}...", flush=True)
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
    print(f"\n=== PHASE 7: COMBINED (CONVERGED CROWN15 + PRUNED DIAMOND12) [{time.time()-t0:.1f}s] ===")
    print(f"  t*_crown15_pruned_diam12 = {t_val:.10f}  (V >= {12.0/t_val:.2f} -> ceil={int(np.ceil(12.0/t_val))})")
    print(f"  viol: tile={vt.max():.2e}, crown={vc.max():.2e}, diam={vd.max():.2e}")
    print(f"  supp: tile={len(supp_t)}, crown={len(supp_c)}, diam={len(supp_d)}")
    print(f"  sum_lam={lam_t[supp_t].sum():.12f}, sum_z={z_c[supp_c].sum():.12f}, sum_w={w_d[supp_d].sum():.12f}")
    print(f"  deg_counts={dc}, deg_masses={dm}")
    print(f"  max |bal|: p12={np.abs(bal[:n_p12]).max():.2e}, s10={np.abs(bal[n_p12:n_p12+n_s10]).max():.2e}, w8={np.abs(bal[n_p12+n_s10:]).max():.2e}")

    out_supp = sorted(
        [{"mid": mids[int(p)], "weight": float(lam_t[p]),
          "d": keys[int(p)][0], "w": keys[int(p)][1], "s": keys[int(p)][2]}
         for p in supp_t],
        key=lambda x: -x["weight"]
    )
    sys.path.insert(0, BASE)
    from phase3_crown12_converge_and_audit import audit_ac_on_support
    N_ori, tri_hist, wheel_hist = audit_ac_on_support(out_supp)
    print(f"  AC audit: oriented={N_ori}, Tri-AC={tri_hist}, Wheel-AC={wheel_hist}")

    out_p = f"{BASE}/phase7_pruned_diamond12_crown15.json"
    with open(out_p, "w") as f:
        json.dump({
            "pure_pruned_diamond12_t_star": float(res_d.fun),
            "pure_pruned_diamond12_v_floor": float(12.0 / res_d.fun) if res_d.fun > 1e-12 else None,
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
            "n_crown15_alive": len(crown_list),
            "n_diamond12_alive": len(diam_list),
            "dead_diamond12_removed": len(dead_hit_set),
            "tile_support_size": len(out_supp),
            "crown15_support_size": len(supp_c),
            "diamond12_support_size": len(supp_d),
            "deg_counts": dc, "deg_masses": dm,
            "oriented_tiles": N_ori, "tri_ac_hist": tri_hist, "wheel_ac_hist": wheel_hist,
            "wall_seconds": time.time() - t0,
        }, f, indent=2)
    print(f"Saved {out_p} [{time.time()-t0:.1f}s]")

if __name__ == "__main__":
    main()
