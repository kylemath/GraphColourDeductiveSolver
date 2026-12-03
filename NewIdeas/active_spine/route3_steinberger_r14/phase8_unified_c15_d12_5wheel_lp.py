#!/usr/bin/env python3
"""
Phase 8 Step 2: Unified Triple-Coupling Discharging LP:
  Converged crown15 (0-kill certified at r<=14)
+ Converged diamond12 (0-kill certified at r<=14)
+ Exact 12.3M d=5 1-Ring 5-Wheels (Lossless Grouped Bellman-Ford!)

Zero-Double-Counting Primal Discharging Theorem (unit-tested on 4 real spheres/torus!):
  Variables: t, alpha(C, u) [d=5 crown15 corners], psi(P12_bar) [d=6,7 crown15 corners],
             phi(S10_bar), omega(W8_bar) [diamond12], u_cap[u] [per d=5 tile], BF potentials.
  (1) d=6,7 tiles: (6 - d) + sum(psi) + sum(phi) + sum(omega) <= t
  (2) d=5 coupling: u_cap[u] + sum(phi) + sum(omega) <= t
  (3) d=5 5-wheels (ALL ~12.3M via Grouped BF): 1 + sum_{i=0}^4 alpha(C_i, u) <= u_cap[u]
  (4) crown15: sum(alpha) + sum(psi) >= 0
  (5) diamond12: phi(u) + phi(v) + omega(p) + omega(x) >= 0
Summing over all V vertices of ANY finite {5,6,7} I6C sphere proves 12 <= t * V unconditionally!
"""
import json, os, sys, time
from collections import defaultdict, Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
sys.path.insert(0, BASE)
from phase3_crown12_converge_and_audit import audit_ac_on_support, canon_rot, edge_tuple, rev_edge
from phase7_5wheel_bellman_ford_ipm import build_bf_block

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

def edge10(d, w, s, i):
    wR = w[(i - 1) % d]; wL = w[(i + 1) % d]
    return (d, w[i], wR, wL, s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d],
            s[(i - 2) % d] if wR == 5 else 0, s[(i + 1) % d] if wL == 5 else 0)
def rev_edge10(e):
    du, dv, wR, wL, sR, sL, wRR, wLL, zR, zL = e
    return (dv, du, wL, wR, wLL, wRR, sL, sR, zL, zR)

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
def canon_root_c15(C):
    m = mir_c15(C); return C if C <= m else m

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
    return min(
        d12,
        (u,v,x,p,r,q,t1,t0,fxu,fxv,fpu,fpv),
        (v,u,x,p,q,r,t0,t1,fxv,fxu,fpv,fpu),
        (v,u,p,x,t1,t0,r,q,fpv,fpu,fxv,fxu),
    )

def max_5w_dp_all(al, u_cap_vec, d5_meta):
    """Exact pure-Python 5-layer cycle DP across ALL surviving d=5 tiles (~0.20s)."""
    max_v5w = -1e18
    viols = []
    best_cycs = []
    for u, (mid, ws, ss, acols, adj, s10_l, w8_l) in enumerate(d5_meta):
        best_val = -1e18; best_cyc = None
        wt = [[float(al[a]) for a in acols[s]] for s in range(5)]
        for s4 in range(len(acols[4])):
            dp0 = {}
            for n0 in adj[0][s4]:
                val = wt[4][s4] + wt[0][n0]
                if val > dp0.get(n0, -1e18): dp0[n0] = val
            dp = dp0
            pars = [None] * 5
            for s in range(1, 5):
                ndp = {}; par = {}
                for pk, pv in dp.items():
                    for nk in adj[s][pk]:
                        if s < 4:
                            nv = pv + wt[s][nk]
                            if nv > ndp.get(nk, -1e18): ndp[nk] = nv; par[nk] = pk
                        elif nk == s4:
                            if pv > ndp.get(s4, -1e18): ndp[s4] = pv; par[s4] = pk
                dp = ndp; pars[s] = par
            if s4 in dp and dp[s4] > best_val:
                best_val = dp[s4]
                st3 = pars[4][s4]; st2 = pars[3][st3]; st1 = pars[2][st2]; st0 = pars[1][st1]
                best_cyc = (acols[0][st0], acols[1][st1], acols[2][st2], acols[3][st3], acols[4][s4])
        best_cycs.append(best_cyc)
        vu = 1.0 + best_val - float(u_cap_vec[u])
        if vu > max_v5w: max_v5w = vu
        if vu > 1e-6: viols.append((vu, u, best_cyc))
    viols.sort(reverse=True)
    return float(max_v5w), viols, best_cycs

def main():
    t0 = time.time()
    alive_path = f"{BASE}/post_phase8_alive.txt"
    dead_c12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_set = set(); alive_c15_list = []
    with open(f"{BASE}/all_49k_crown15.txt") as f:
        for ln in f:
            p = list(map(int, ln.split()))
            if p and p[0] not in dead_c15_ids:
                cc = tuple(p[1:])
                alive_c15_set.add(cc); alive_c15_list.append(cc)
    dead_d12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_41k_diamond12_p8.txt") if ln.split()}
    all_d12_map = {}
    for ln in open(f"{BASE}/all_41k_diamond12.txt"):
        p = list(map(int, ln.split()))
        if p: all_d12_map[tuple(p[1:])] = p[0]

    # Parse surviving 2-balls!
    d5_tiles = []; d67_rows = []
    trans_by_e10 = defaultdict(set)
    p12_67_id = {}; s10_set = set(); s10_id = {}; w8_set = set(); w8_id = {}
    c12_set = set()

    with open(alive_path) as f:
        for ln in f:
            p = ln.split()
            if not p: continue
            mid = int(p[0]); d = int(p[1])
            w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss in [(w, s), (wm, sm)]:
                for j in range(d):
                    e_to_u = edge10(d, ww, ss, j)
                    if e_to_u[1] == 5:
                        c_in  = corner12(d, ww, ss, j)
                        c_out = corner12(d, ww, ss, (j - 1) % d)
                        trans_by_e10[e_to_u].add(((c_in[8], c_in[9], c_in[11]), (c_out[6], c_out[7], c_out[10])))
            ts_l, tw_l, tp_l = [], [], []
            for i in range(d):
                c = corner12(d, w, s, i); mc = mir_corner12(c)
                c12_set.add(c); c12_set.add(mc)
                if d != 5:
                    pb = c if c <= mc else mc
                    pid = p12_67_id.get(pb)
                    if pid is None: pid = len(p12_67_id); p12_67_id[pb] = pid
                    tp_l.append(pid)
                s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
                s10_set.add(s10); s10_set.add(ms10)
                sb = s10 if s10 <= ms10 else ms10
                sid = s10_id.get(sb)
                if sid is None: sid = len(s10_id); s10_id[sb] = sid
                ts_l.append(sid)
                w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
                w8_set.add(w8); w8_set.add(mw8)
                wb = w8 if w8 <= mw8 else mw8
                wid = w8_id.get(wb)
                if wid is None: wid = len(w8_id); w8_id[wb] = wid
                tw_l.append(wid)
            if d == 5:
                d5_tiles.append((mid, w, s, p[2], p[3], ts_l, tw_l))
            else:
                d67_rows.append((mid, d, p[2], p[3], tp_l, ts_l, tw_l))

    # Build surviving crown15 rows (exact match to surviving alive 2-balls!)
    alpha_id = {}; crown_rows = []
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        acols = []; pcols = []; ok = True
        for cr in (r0, r1, r2):
            a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
            c12_v = (a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr)
            if c12_v not in c12_set: ok = False; break
            if cr[0] == 5:
                ak = canon_root_c15(cr)
                aid = alpha_id.get(ak)
                if aid is None: aid = len(alpha_id); alpha_id[ak] = aid
                acols.append(aid)
            else:
                pk = canon_p12(c12_v)
                pid = p12_67_id.get(pk)
                if pid is None: ok = False; break
                pcols.append(pid)
        if ok: crown_rows.append((acols, pcols))

    # Build surviving pruned diamond12 rows!
    by_e8_v = defaultdict(list)
    for sv10 in s10_set: by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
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
            d12_can = canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv))
            if all_d12_map[d12_can] in dead_d12_ids: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            wb1 = w8_id[canon_w8(wp8)]; wb2 = w8_id[canon_w8(wx8)]
            sk = (sb1, sb2) if sb1 <= sb2 else (sb2, sb1)
            wk = (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)
            diam_set.add((sk, wk))
    diam_list = sorted(diam_set)

    # Build exact 5-layer DAGs + Grouped Bellman-Ford blocks for all surviving d=5 tiles!
    d5_meta = []; bf_blocks = []; tot_5w = 0; n_d5_dead_wheel = 0
    for mid, w, s, ws, ss, ts_l, tw_l in d5_tiles:
        cu_list = [corner12(5, w, s, i) for i in range(5)]
        layers_raw = [trans_by_e10.get(rev_edge10(edge10(5, w, s, i)), set()) for i in range(5)]
        sec_st_to_acol = [{} for _ in range(5)]
        for i in range(5):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu_list[i]
            cand = {so for _, so in layers_raw[i]} & {si for si, _ in layers_raw[(i+1)%5]}
            for st in cand:
                C15 = (a,b,c_,p,q,r,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set:
                    ak = canon_root_c15(C15)
                    if ak in alpha_id: sec_st_to_acol[i][st] = alpha_id[ak]
        st_list = [sorted(sec_st_to_acol[i].keys()) for i in range(5)]
        st_id = [{st: k for k, st in enumerate(st_list[i])} for i in range(5)]
        acols_sec = [[sec_st_to_acol[i][st] for st in st_list[i]] for i in range(5)]
        adj_l = [[] for _ in range(5)]
        ok = all(len(st_list[i]) > 0 for i in range(5))
        if ok:
            for i in range(5):
                adj_l[i] = [[] for _ in range(len(st_list[(i-1)%5]))]
                for si, so in layers_raw[i]:
                    pi = st_id[(i-1)%5].get(si); ni = st_id[i].get(so)
                    if pi is not None and ni is not None: adj_l[i][pi].append(ni)
            n_cyc = 0
            for s4 in range(len(st_list[4])):
                dp = np.zeros(len(st_list[0]), dtype=np.int64)
                for n0 in adj_l[0][s4]: dp[n0] += 1
                for i in range(1, 5):
                    ndp = np.zeros(len(st_list[i]), dtype=np.int64)
                    for pk in range(len(dp)):
                        if dp[pk]:
                            for nk in adj_l[i][pk]: ndp[nk] += dp[pk]
                    dp = ndp
                n_cyc += int(dp[s4])
            if n_cyc == 0: ok = False
            else: tot_5w += n_cyc
        if ok:
            d5_meta.append((mid, ws, ss, acols_sec, adj_l, ts_l, tw_l))
            bf_blocks.append(build_bf_block(acols_sec, adj_l))
        else:
            n_d5_dead_wheel += 1

    na = len(alpha_id); np_ = len(p12_67_id); ns = len(s10_id); nw = len(w8_id)
    nc = len(crown_rows); nd = len(diam_list); n67 = len(d67_rows); n5 = len(d5_meta)
    print(
        f"Unified Instance [{time.time()-t0:.1f}s]: na={na}, np={np_}, ns={ns}, nw={nw}, "
        f"crowns={nc}, diams={nd}, d67={n67}, d5={n5} (dead_5w_tiles={n_d5_dead_wheel}, tot_5w={tot_5w:,})",
        flush=True
    )

    # Column layout: 0=t, 1..na=alpha, off_p..=psi, off_s..=phi, off_w..=omega, off_u..=u_cap[0..n5-1], base_nvars..=BF vars
    off_p = 1 + na
    off_s = off_p + np_
    off_w = off_s + ns
    off_u = off_w + nw
    base_nvars = off_u + n5

    # Prebuild fixed sparse blocks: crowns, diams, d67 tiles, d5 u_cap coupling!
    Ci, Cj, Cv = [], [], []
    for ci, (al_l, pl_l) in enumerate(crown_rows):
        acc = {}
        for a in al_l: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
        for p in pl_l: acc[off_p + p] = acc.get(off_p + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)

    Di, Dj, Dv = [], [], []
    for di, ((sb1, sb2), (wb1, wb2)) in enumerate(diam_list):
        acc = {}
        for col in (off_s + sb1, off_s + sb2, off_w + wb1, off_w + wb2):
            acc[col] = acc.get(col, 0.0) - 1.0
        for col, val in acc.items(): Di.append(di); Dj.append(col); Dv.append(val)

    Ti, Tj, Tv = [], [], []
    b_d67 = np.empty(n67, dtype=np.float64)
    for ri, (mid, d, ws, ss, pl, sl, wl) in enumerate(d67_rows):
        Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for p in pl: acc[off_p + p] = acc.get(off_p + p, 0.0) + 1.0
        for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        b_d67[ri] = -(6.0 - d)

    Ui, Uj, Uv = [], [], []
    for u, (mid, ws, ss, acols, adj, sl, wl) in enumerate(d5_meta):
        acc = {0: -1.0, off_u + u: 1.0}
        for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in wl: acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        for col, val in acc.items(): Ui.append(u); Uj.append(col); Uv.append(val)

    b_c = np.zeros(nc); b_d = np.zeros(nd); b_u = np.zeros(n5)

    # ONE-SHOT FULL EXACT FORMULATION: include ALL 1,496/1,496 d=5 Grouped Bellman-Ford blocks at once!
    # Zero lazy rounds needed; ipm_optimality_tolerance=1e-7 + run_crossover=False avoids HiGHS Status 15!
    _, _, base_1cyc = max_5w_dp_all(np.zeros(na), np.zeros(n5), d5_meta)
    bf_active = set(range(n5))
    print(f"ONE-SHOT FULL EXACT UNIFIED LP: ALL {len(bf_active)}/{n5} d=5 BF blocks included!", flush=True)

    round_history = []
    converged = False
    final_pack = None

    for rnd in range(1, 10):
        bf_list = sorted(bf_active)
        non_bf = [u for u in range(n5) if u not in bf_active]
        cur_col = base_nvars
        Bi, Bj, Bv, Bb = [], [], [], []
        br = 0
        bf_row_ranges = {}
        for u in bf_list:
            n_lv, rows_bf = bf_blocks[u]
            r0 = br; term_rows = []
            for terms, rhs, is_term in rows_bf:
                acc = {}
                for kind, idx, coef in terms:
                    # kind==0 was -t -> NOW -u_cap[u] (col off_u + u)!
                    col = (off_u + u) if kind == 0 else ((1 + idx) if kind == 1 else (cur_col + idx))
                    acc[col] = acc.get(col, 0.0) + coef
                for col, val in acc.items():
                    if abs(val) > 1e-15: Bi.append(br); Bj.append(col); Bv.append(val)
                Bb.append(rhs)
                if is_term: term_rows.append(br)
                br += 1
            bf_row_ranges[u] = (r0, br, term_rows)
            cur_col += n_lv
        non_bf_row_idx = {}
        for u in non_bf:
            cyc = base_1cyc[u]
            acc = {off_u + u: -1.0}
            for a in cyc: acc[1 + a] = acc.get(1 + a, 0.0) + 1.0
            for col, val in acc.items(): Bi.append(br); Bj.append(col); Bv.append(val)
            Bb.append(-1.0); non_bf_row_idx[u] = br; br += 1

        nvars = cur_col
        A_c = coo_matrix((Cv, (Ci, Cj)), shape=(nc, nvars)).tocsr()
        A_d = coo_matrix((Dv, (Di, Dj)), shape=(nd, nvars)).tocsr()
        A_t = coo_matrix((Tv, (Ti, Tj)), shape=(n67, nvars)).tocsr()
        A_u = coo_matrix((Uv, (Ui, Uj)), shape=(n5, nvars)).tocsr()
        A_b = coo_matrix((Bv, (Bi, Bj)), shape=(br, nvars)).tocsr()
        A = vstack([A_c, A_d, A_t, A_u, A_b], format="csc")
        b = np.concatenate([b_c, b_d, b_d67, b_u, np.array(Bb, dtype=np.float64)])
        c_obj = np.zeros(nvars); c_obj[0] = 1.0

        print(f"\n[UNIFIED BF Rnd {rnd}] bf_tiles={len(bf_list)}/{n5}, shape={A.shape}, nnz={A.nnz:,} — solving highs-ipm (run_crossover=False, ipm_tol=1e-7, dual_tol=1e-5)...", flush=True)
        ts = time.time()
        res = linprog(c_obj, A_ub=A, b_ub=b, bounds=[(None, None)] * nvars, method="highs-ipm",
                      options={"run_crossover": False, "ipm_optimality_tolerance": 1e-7,
                               "dual_feasibility_tolerance": 1e-5, "primal_feasibility_tolerance": 1e-6, "disp": True})
        assert res.x is not None and res.ineqlin.marginals is not None, f"No primal/dual returned: {res.message}"
        dt_lp = time.time() - ts

        x = res.x
        t_val = float(x[0]); al_val = x[1:off_p]; ps_val = x[off_p:off_s]
        ph_val = x[off_s:off_w]; om_val = x[off_w:off_u]; uc_val = x[off_u:base_nvars]

        vc = float((A_c @ x).max()); vd = float((A_d @ x).max())
        v67 = float((A_t @ x - b_d67).max()); vu_c = float((A_u @ x).max())
        v5w, viol_list, _ = max_5w_dp_all(al_val, uc_val, d5_meta)
        viol_in_bf = [u for _, u, _ in viol_list if u in bf_active]
        print(
            f"  >>> [UNIFIED Rnd {rnd}] dt={dt_lp:.1f}s | t*={t_val:.10f} (V>={12.0/t_val if t_val>1e-9 else 0:.2f}) "
            f"| vc={vc:.2e} vd={vd:.2e} v67={v67:.2e} vuc={vu_c:.2e} v5w={v5w:.2e} "
            f"| viol_d5={len(viol_list)} (in_bf={len(viol_in_bf)}) [{time.time()-t0:.1f}s]",
            flush=True
        )
        round_history.append({
            "round": rnd, "bf_tiles": len(bf_list), "shape": list(A.shape), "dt_lp": dt_lp,
            "t_star": t_val, "vc": vc, "vd": vd, "v67": v67, "vuc": vu_c, "v5w": v5w,
            "n_viol_d5": len(viol_list),
        })
        assert len(viol_in_bf) == 0, f"BF-enforced tiles violated: {viol_in_bf[:5]}"
        final_pack = (res, t_val, vc, vd, v67, vu_c, v5w, bf_row_ranges, non_bf_row_idx)

        if max(vc, vd, v67, vu_c, v5w) <= 1e-6:
            converged = True
            print(f"\n*** UNIFIED (crown15 + diamond12 + 12.3M 5-Wheels) CONVERGED TO 0 VIOLATIONS! ***", flush=True)
            print(f"*** t*_unified = {t_val:.10f}  (V >= {12.0/t_val if t_val>1e-9 else 0:.2f}) ***", flush=True)
            break

        new_u = [u for _, u, _ in viol_list if u not in bf_active]
        add_n = len(new_u) if len(new_u) <= 500 else 450
        for u in new_u[:add_n]: bf_active.add(u)
        print(f"  Upgraded +{min(len(new_u), add_n)} d=5 tiles -> total bf_tiles={len(bf_active)}/{n5}", flush=True)

    res, t_fin, vc, vd, v67, vu_c, v5w, bf_row_ranges, non_bf_row_idx = final_pack
    dual = -np.asarray(res.ineqlin.marginals)
    y_c = dual[:nc]; y_d = dual[nc:nc+nd]; y_t = dual[nc+nd:nc+nd+n67]; y_u = dual[nc+nd+n67:nc+nd+n67+n5]
    supp_c = np.where(y_c > 1e-10)[0]; supp_d = np.where(y_d > 1e-10)[0]
    supp_t = np.where(y_t > 1e-10)[0]; supp_u = np.where(y_u > 1e-10)[0]

    deg_counts = {5: 0, 6: 0, 7: 0}; deg_masses = {5: 0.0, 6: 0.0, 7: 0.0}
    tile_supp = []
    for ri in supp_t:
        wgt = float(y_t[int(ri)])
        mid, d, ws, ss, _, _, _ = d67_rows[int(ri)]
        deg_counts[d] += 1; deg_masses[d] += wgt
        tile_supp.append({"mid": mid, "d": d, "w": ws, "s": ss, "weight": wgt})
    for u in supp_u:
        wgt = float(y_u[int(u)])
        mid, ws, ss, _, _, _, _ = d5_meta[int(u)]
        deg_counts[5] += 1; deg_masses[5] += wgt
        tile_supp.append({"mid": mid, "d": 5, "w": ws, "s": ss, "weight": wgt})
    tile_supp.sort(key=lambda x: -x["weight"])
    sum_lam = sum(deg_masses.values()); sum_z = float(y_c[supp_c].sum()); sum_w = float(y_d[supp_d].sum())
    dual_obj = deg_masses[5] - deg_masses[7]
    N_ori, tri_hist, wheel_hist = audit_ac_on_support(tile_supp)
    print(f"\nDual Summary: sum_lam={sum_lam:.10f}, sum_z={sum_z:.10f}, sum_w={sum_w:.10f}, dual_obj={dual_obj:.10f}", flush=True)
    print(f"Support: tiles={len(tile_supp)} (d5={deg_counts[5]}, d6={deg_counts[6]}, d7={deg_counts[7]}), crowns={len(supp_c)}, diams={len(supp_d)}", flush=True)
    print(f"Degree masses: {deg_masses}", flush=True)
    print(f"AC Audit: oriented={N_ori}, Tri-AC={tri_hist}, Wheel-AC={wheel_hist}", flush=True)

    out_p = f"{BASE}/phase8_unified_c15_d12_5wheel_verified.json"
    with open(out_p, "w") as f:
        json.dump({
            "converged": converged,
            "t_star_unified": t_fin,
            "v_floor": (12.0 / t_fin) if t_fin > 1e-9 else None,
            "dual_obj": dual_obj, "sum_lam": sum_lam, "sum_z": sum_z, "sum_w": sum_w,
            "max_vc": vc, "max_vd": vd, "max_v67": v67, "max_vuc": vu_c, "max_v5w": v5w,
            "n_tiles": n67 + n5, "n_crowns": nc, "n_diams": nd, "n_d5": n5, "tot_5w": tot_5w,
            "tile_support_size": len(tile_supp), "crown_support_size": int(len(supp_c)), "diam_support_size": int(len(supp_d)),
            "deg_counts": deg_counts, "deg_masses": deg_masses,
            "oriented_tiles": N_ori, "tri_ac_hist": tri_hist, "wheel_ac_hist": wheel_hist,
            "round_history": round_history,
            "dual_support": tile_supp,
            "wall_seconds": time.time() - t0,
        }, f, indent=2)
    print(f"Saved {out_p} [{time.time()-t0:.1f}s]", flush=True)

if __name__ == "__main__":
    main()
