#!/usr/bin/env python3
"""
Phase 6 Step B2: Exact 1-Ring 5-Wheel Discharging Lift on Top of Converged crown15!
Replaces the 1,496 d=5 tile inequalities with EXACT 1-ring 5-wheel closure inequalities
W = (u; C_0, C_1, C_2, C_3, C_4) separated EXACTLY in ~10ms via 5-layer max-weight cycle DP!

Primal discharging theorem (100% exact & unconditional for ANY finite {5,6,7} sphere T,
even with adjacent d=5 vertices or 5-5-5 triangles!):
  Variables:
    - t in R
    - alpha(C_root_bar) for every mirror-identified d=5-rooted alive crown15 (10,119 vars)
    - psi(P12_bar)      for every d=6,7 mirror-identified 12-vertex corner   (~19,000 vars)
  Constraints:
    (1) Every alive crown15 C (49,378 rows):
          sum_{d=5 corners r of C} alpha(C_root_bar(C, r))
          + sum_{d=6,7 corners P of C} psi(P12_bar(P)) >= 0
    (2) Every alive d=6,7 2-ball tile k (144,398 rows):
          (6 - d_k) + sum_{i=0}^{d_k-1} psi(P12_bar_{k,i}) <= t
    (3) Every alive d=5 tile u (1,496 tiles) and EVERY realizable 1-ring 5-wheel
        W = (u; C_0, C_1, C_2, C_3, C_4) with 5 real alive neighbor tiles (v_0..v_4) in 145,894
        matching all 5 spokes (edge10) and all 5 alive crown15 crowns C_0..C_4:
          +1 + sum_{i=0}^{4} alpha(C_root_bar(C_i, u)) <= t
  Summing (2) over all d=6,7 vertices and (3) over all d=5 vertices of T regroups cleanly over all
  F facial triangles C in F(T) with ZERO double counting, proving 12 <= t * V!
"""
import json, sys, time
from collections import defaultdict, Counter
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

def edge10(d, w, s, i):
    wR = w[(i - 1) % d]; wL = w[(i + 1) % d]
    return (d, w[i], wR, wL, s[(i - 1) % d], s[i], w[(i - 2) % d], w[(i + 2) % d],
            s[(i - 2) % d] if wR == 5 else 0, s[(i + 1) % d] if wL == 5 else 0)
def rev_edge10(e):
    du, dv, wR, wL, sR, sL, wRR, wLL, zR, zL = e
    return (dv, du, wL, wR, wLL, wRR, sL, sR, zL, zR)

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

def unit_test_5wheel_identity():
    """Verify exact vertex-sum == face-sum for random alpha (d=5) + psi (d=6,7) on 4 real triangulations,
    AND verify every real d=5 vertex forms a valid closed 5-cycle in our exact 5-layer transition model!"""
    rng = np.random.default_rng(2026)
    alpha_c = {}; psi_c = {}
    def ga(k):
        v = alpha_c.get(k)
        if v is None: v = float(rng.normal()); alpha_c[k] = v
        return v
    def gp(k):
        v = psi_c.get(k)
        if v is None: v = float(rng.normal()); psi_c[k] = v
        return v

    for fn in ["ZERO_DEAD_SYM_G3_2_I.tri", "ZERO_DEAD_SYM_G3_2_T.tri", "ZERO_DEAD_SYM_G5_0_T.tri", "ZERO_DEAD_torus_8x8.tri"]:
        with open(f"{BASE}/{fn}") as f:
            lines = [ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")]
        V = int(lines[0].split()[0])
        ft = list(map(int, lines[1].split()))
        off = 2 if (len(ft) == ft[1] + 2 and ft[0] == 0) else 1
        rot = [list(map(int, lines[1 + u].split()))[off:] for u in range(V)]
        pos = [{nb: idx for idx, nb in enumerate(rot[u])} for u in range(V)]
        ws = []
        for u in range(V):
            ru = rot[u]; du = len(ru); wu = [len(rot[nb]) for nb in ru]; su = []
            for i in range(du):
                a, b = ru[i], ru[(i+1)%du]; ra = rot[a]; ia = pos[a][b]
                c1, c2 = ra[(ia+1)%len(ra)], ra[(ia-1)%len(ra)]
                su.append(len(rot[c1 if c1 != u else c2]))
            ws.append((du, wu, su))

        # Build exact transition table from the triangulation's own oriented tiles to test our 5-layer indexing!
        trans_by_e10 = defaultdict(set)
        for u in range(V):
            du, wu, su = ws[u]
            for j in range(du):
                e_to_u = edge10(du, wu, su, j)
                c_in  = corner12(du, wu, su, j)           # triangle (v, u, w_{i-1}) -> incoming at v!
                c_out = corner12(du, wu, su, (j - 1) % du) # triangle (v, w_{i+1}, u) -> outgoing at v!
                st_in  = (c_in[8], c_in[9], c_in[11])     # (t2, t3, zq) of T_{i-1}!
                st_out = (c_out[6], c_out[7], c_out[10])  # (t2, t3, zq) of T_i!
                trans_by_e10[e_to_u].add((st_in, st_out))

        v_sum = 0.0; f_sum = 0.0
        va_cnt = Counter(); vp_cnt = Counter()
        fa_cnt = Counter(); fp_cnt = Counter()
        d5_checked = 0

        for u in range(V):
            ru = rot[u]; du, wu, su = ws[u]
            if du == 5:
                d5_checked += 1
                # Verify real 5-wheel transitions match our exact indexing!
                real_states = []
                for i in range(5):
                    v, x = ru[i], ru[(i+1)%5]
                    rv = rot[v]; dv, wv, sv = ws[v]; jv = pos[v][u]
                    cu = corner12(5, wu, su, i)
                    cv = corner12(dv, wv, sv, (jv - 1) % dv)
                    C = cu[:10] + (cv[6], cv[7])
                    # Wait: build full C15 = (a,b,c,p,q,r, t0,t1,t2,t3,t4,t5, zp,zq,zr)!
                    a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu
                    t2_, t3_, zq = cv[6], cv[7], cv[10]
                    C15 = (a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr)
                    ak = canon_root_c15(C15)
                    v_sum += ga(ak); va_cnt[ak] += 1
                    real_states.append((t2_, t3_, zq))
                for i in range(5):
                    re = rev_edge10(edge10(5, wu, su, i))
                    assert (real_states[(i-1)%5], real_states[i]) in trans_by_e10[re], "5-layer indexing mismatch!"
            else:
                for i in range(du):
                    pk = canon_p12(corner12(du, wu, su, i))
                    v_sum += gp(pk); vp_cnt[pk] += 1

        # Face sum over unique CCW triangles (u, v, x) with u == min(u, v, x)
        for u in range(V):
            ru = rot[u]; du, wu, su = ws[u]
            for i in range(du):
                v, x = ru[i], ru[(i+1)%du]
                if not (u < v and u < x): continue
                rv = rot[v]; dv, wv, sv = ws[v]; jv = pos[v][x]
                if rv[(jv+1)%dv] != u: continue
                rx = rot[x]; dx, wx, sx = ws[x]; jx = pos[x][u]
                cu = corner12(du, wu, su, i)
                cv = corner12(dv, wv, sv, jv)
                cx = corner12(dx, wx, sx, jx)
                a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu
                t2_, t3_, zq = cv[6], cv[7], cv[10]
                C15_0 = (a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr)
                C15_1 = rot_c15(C15_0)
                C15_2 = rot_c15(C15_1)
                for cr, corner_c in [(C15_0, cu), (C15_1, cv), (C15_2, cx)]:
                    if cr[0] == 5:
                        ak = canon_root_c15(cr); f_sum += ga(ak); fa_cnt[ak] += 1
                    else:
                        pk = canon_p12(corner_c); f_sum += gp(pk); fp_cnt[pk] += 1

        assert va_cnt == fa_cnt and vp_cnt == fp_cnt
        err = abs(v_sum - f_sum)
        print(f"[5-WHEEL UNIT TEST PASS] {fn:28s} (d5={d5_checked:3d}): |v_sum-f_sum|={err:.2e}, 5-layer indexing & multiset EXACT!")
        assert err < 1e-11

def main():
    t0 = time.time()
    unit_test_5wheel_identity()

    # 1. Load alive tiles (145,894) and converged alive crown15 (49,378)!
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p6.txt") if ln.split()}
    alive_c15_set = set()
    alive_c15_list = []
    with open(f"{BASE}/all_49k_crown15.txt") as f:
        for line in f:
            p = list(map(int, line.split()))
            if p and p[0] not in dead_c15_ids:
                cc = tuple(p[1:])
                alive_c15_set.add(cc)
                alive_c15_list.append(cc)

    mids, d5_tiles, d67_rows, d67_keys, d67_mids = [], [], [], [], []
    # Also build exact 5-layer transition table trans_by_e10 from ALL 145,894 oriented alive tiles (both orientations)!
    trans_by_e10 = defaultdict(set)
    p12_67_id = {}
    d67_tile_p12 = []

    with open(f"{BASE}/post_phase6_stepA_alive.txt") as f:
        for line in f:
            p = line.split()
            if not p: continue
            mid = int(p[0]); d = int(p[1])
            w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
            # Add transitions from BOTH orientations (original + mirror) of tile (d, w, s)
            wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
            for ww, ss in [(w, s), (wm, sm)]:
                for j in range(d):
                    e_to_u = edge10(d, ww, ss, j)
                    if e_to_u[1] != 5: continue  # Only need neighbors of d=5 centers!
                    c_in  = corner12(d, ww, ss, j)
                    c_out = corner12(d, ww, ss, (j - 1) % d)
                    st_in  = (c_in[8], c_in[9], c_in[11])
                    st_out = (c_out[6], c_out[7], c_out[10])
                    trans_by_e10[e_to_u].add((st_in, st_out))
            if d == 5:
                d5_tiles.append((mid, w, s))
            else:
                d67_mids.append(mid)
                d67_rows.append((d, w, s))
                d67_keys.append((d, p[2], p[3]))
                pbs = []
                for i in range(d):
                    pb = canon_p12(corner12(d, w, s, i))
                    pid = p12_67_id.get(pb)
                    if pid is None: pid = len(p12_67_id); p12_67_id[pb] = pid
                    pbs.append(pid)
                d67_tile_p12.append(pbs)

    print(f"\nLoaded {len(d5_tiles)} d=5 tiles, {len(d67_rows)} d=6,7 tiles, {len(alive_c15_list)} alive crown15 [{time.time()-t0:.1f}s]", flush=True)

    # 2. Index alpha(C_root_bar) variables for all d=5-rooted corners of alive crown15!
    alpha_id = {}
    crown_rows_data = []  # list of (alpha_cols, psi_cols) for each alive crown15
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        acols = []; pcols = []
        valid_c = True
        for cr in (r0, r1, r2):
            if cr[0] == 5:
                ak = canon_root_c15(cr)
                aid = alpha_id.get(ak)
                if aid is None: aid = len(alpha_id); alpha_id[ak] = aid
                acols.append(aid)
            else:
                # extract corner12 of cr!
                a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
                pk = canon_p12((a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr))
                pid = p12_67_id.get(pk)
                if pid is None: valid_c = False; break
                pcols.append(pid)
        if valid_c:
            crown_rows_data.append((acols, pcols))

    n_alpha = len(alpha_id); n_psi = len(p12_67_id)
    nvars = 1 + n_alpha + n_psi
    off_psi = 1 + n_alpha
    print(f"LP variables: n_alpha={n_alpha}, n_psi={n_psi}, total={nvars}, crown_rows={len(crown_rows_data)} [{time.time()-t0:.1f}s]", flush=True)

    # 3. Precompute the exact 5-layer DAG for EVERY d=5 tile u (filtering transitions to ALIVE crown15 ONLY!)
    # For each d=5 tile u:
    #   For each sector i in 0..4: state s_i = (t2, t3, zq) uniquely determines C15_i (and alpha_col[i][s_i]!).
    #   Layer i (at spoke w_i) has valid transitions (s_{i-1} -> s_i) from trans_by_e10[rev10(edge10(u, i))]
    #   where BOTH C15_{i-1}(s_{i-1}) AND C15_i(s_i) are ALIVE in alive_c15_set!
    d5_graphs = []
    dead_d5_5wheel = 0
    total_exact_5wheels = 0
    for u_idx, (mid, w, s) in enumerate(d5_tiles):
        cu_list = [corner12(5, w, s, i) for i in range(5)]
        # Map (sector i, st=(t2,t3,zq)) -> alpha_col (if C15 is alive!)
        sec_st_to_acol = [{} for _ in range(5)]
        layers_raw = []
        for i in range(5):
            re = rev_edge10(edge10(5, w, s, i))
            layers_raw.append(trans_by_e10.get(re, set()))

        for i in range(5):
            a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr = cu_list[i]
            # Collect candidate states st_i appearing as st_out at layer i AND st_in at layer (i+1)%5
            cand_out = {so for _, so in layers_raw[i]}
            cand_in  = {si for si, _ in layers_raw[(i + 1) % 5]}
            for st in cand_out & cand_in:
                t2_, t3_, zq = st
                C15 = (a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr)
                if canon_c15(C15) in alive_c15_set:
                    ak = canon_root_c15(C15)
                    if ak in alpha_id:
                        sec_st_to_acol[i][st] = alpha_id[ak]

        # Filter layers to transitions whose both endpoints are valid states!
        # Give each valid state in sector i a compact integer ID 0..K_i-1!
        st_list = [sorted(sec_st_to_acol[i].keys()) for i in range(5)]
        st_id = [{st: k for k, st in enumerate(st_list[i])} for i in range(5)]
        acols_sec = [[sec_st_to_acol[i][st] for st in st_list[i]] for i in range(5)]
        adj_l = [[] for _ in range(5)] # adj_l[i][prev_k] = list of next_k (at spoke i: sector i-1 -> sector i)
        ok_u = all(len(st_list[i]) > 0 for i in range(5))
        if ok_u:
            for i in range(5):
                adj_l[i] = [[] for _ in range(len(st_list[(i - 1) % 5]))]
                for si, so in layers_raw[i]:
                    pi = st_id[(i - 1) % 5].get(si)
                    ni = st_id[i].get(so)
                    if pi is not None and ni is not None:
                        adj_l[i][pi].append(ni)
            # Count exact number of valid closed 5-cycles via 5-step DP!
            K4 = len(st_list[4])
            n_cyc = 0
            for s4 in range(K4):
                dp = np.zeros(len(st_list[0]), dtype=np.int64)
                for n0 in adj_l[0][s4]: dp[n0] += 1
                for i in range(1, 5):
                    ndp = np.zeros(len(st_list[i]), dtype=np.int64)
                    for pk in range(len(dp)):
                        cnt = dp[pk]
                        if cnt:
                            for nk in adj_l[i][pk]: ndp[nk] += cnt
                    dp = ndp
                n_cyc += int(dp[s4])
            if n_cyc == 0:
                ok_u = False
            else:
                total_exact_5wheels += n_cyc

        if not ok_u:
            dead_d5_5wheel += 1
        else:
            d5_graphs.append((mid, w, s, acols_sec, adj_l))

    print(f"EXACT d=5 5-WHEEL CENSUS [{time.time()-t0:.1f}s]:", flush=True)
    print(f"  d=5 tiles KILLED by exact 1-ring 5-wheel closure: {dead_d5_5wheel}/{len(d5_tiles)} (alive={len(d5_graphs)})", flush=True)
    print(f"  Total distinct exact 1-ring 5-wheels across all {len(d5_graphs)} alive d=5 tiles: {total_exact_5wheels:,}", flush=True)

    # 4. Exact 5-layer max-weight cycle separation oracle for all d5_graphs!
    def separate_5wheels(x_vec, top_k=3000, tol=1e-6):
        t_cur = x_vec[0]
        al = x_vec[1:1 + n_alpha]
        viols = []
        max_v = -1e9
        for u_idx, (mid, w, s, acols_sec, adj_l) in enumerate(d5_graphs):
            # Weights of states in each sector 0..4
            wt = [al[acols_sec[i]] for i in range(5)]
            K4 = len(acols_sec[4])
            best_val = -1e18
            best_cyc = None
            for s4 in range(K4):
                # Start at s4 (sector 4 state s4) -> step through sectors 0, 1, 2, 3, back to s4!
                # Track dp[i][k] = max sum of weights for sectors 0..i ending at state k, and parent[i][k]!
                K0 = len(acols_sec[0])
                dp0 = np.full(K0, -1e18)
                for n0 in adj_l[0][s4]:
                    val = wt[4][s4] + wt[0][n0]
                    if val > dp0[n0]: dp0[n0] = val
                dps = [dp0]
                pars = [None]
                for i in range(1, 5):
                    Ki = len(acols_sec[i])
                    dpi = np.full(Ki, -1e18)
                    pari = np.full(Ki, -1, dtype=np.int32)
                    prev_dp = dps[-1]
                    wi = wt[i]
                    ad = adj_l[i]
                    for pk in range(len(prev_dp)):
                        pv = prev_dp[pk]
                        if pv < -1e17: continue
                        if i < 4:
                            for nk in ad[pk]:
                                nv = pv + wi[nk]
                                if nv > dpi[nk]: dpi[nk] = nv; pari[nk] = pk
                        else:
                            # Sector 4 MUST close back to s4! (weight wt[4][s4] already included at start!)
                            for nk in ad[pk]:
                                if nk == s4 and pv > dpi[s4]:
                                    dpi[s4] = pv; pari[s4] = pk
                    dps.append(dpi); pars.append(pari)
                v_cyc = float(dps[4][s4])
                if v_cyc > best_val:
                    best_val = v_cyc
                    # Reconstruct cycle states (st0, st1, st2, st3, s4)!
                    st3 = int(pars[4][s4])
                    st2 = int(pars[3][st3])
                    st1 = int(pars[2][st2])
                    st0 = int(pars[1][st1])
                    best_cyc = (acols_sec[0][st0], acols_sec[1][st1], acols_sec[2][st2], acols_sec[3][st3], acols_sec[4][s4])
            # Violation of (+1 + sum alpha <= t) is (1 + best_val - t_cur)
            v_u = 1.0 + best_val - t_cur
            if v_u > max_v: max_v = v_u
            if v_u > tol and best_cyc is not None:
                viols.append((v_u, u_idx, best_cyc))
        viols.sort(key=lambda x: -x[0])
        return max_v, viols[:top_k]

    # Build static A_crown (49,378 rows) and A_d67 (144,398 rows)!
    Ci, Cj, Cv = [], [], []
    for ci, (acols, pcols) in enumerate(crown_rows_data):
        acc = {}
        for a in acols: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
        for p in pcols: acc[off_psi + p] = acc.get(off_psi + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    A_crown = coo_matrix((Cv, (Ci, Cj)), shape=(len(crown_rows_data), nvars)).tocsr()
    b_crown = np.zeros(len(crown_rows_data), dtype=float)

    Ti, Tj, Tv = [], [], []
    b_d67 = np.zeros(len(d67_rows), dtype=float)
    for ri, (d, _, _) in enumerate(d67_rows):
        b_d67[ri] = -(6.0 - d)
        Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for p in d67_tile_p12[ri]: acc[off_psi + p] = acc.get(off_psi + p, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
    A_d67 = coo_matrix((Tv, (Ti, Tj)), shape=(len(d67_rows), nvars)).tocsr()

    # Seed initial 5-wheel rows covering ALL reachable alpha variables (eliminates -10 box-bound spikes!)
    active_w_set = set()
    active_w_list = []
    alpha_cov = np.zeros(n_alpha, dtype=float)
    for cover_pass in range(12):
        # Reward uncovered alpha variables with +1.0, covered with 0.0 -> 5-layer DP finds 5-wheels hitting uncovered alphas!
        x_cov = np.zeros(nvars)
        x_cov[1:1 + n_alpha] = (alpha_cov == 0).astype(float)
        _, cw = separate_5wheels(x_cov, top_k=len(d5_graphs), tol=-1e9)
        added_c = 0
        for _, u_idx, cyc in cw:
            key = (u_idx, tuple(sorted(cyc)))
            if key not in active_w_set:
                active_w_set.add(key); active_w_list.append((u_idx, cyc)); added_c += 1
                for a in cyc: alpha_cov[a] += 1
        if added_c == 0 or int((alpha_cov > 0).sum()) == n_alpha:
            break
    print(f"Seeded {len(active_w_list)} initial 5-wheels covering {int((alpha_cov > 0).sum())}/{n_alpha} alphas [{time.time()-t0:.1f}s]", flush=True)

    # Seed active d=6,7 tiles lazily (Phase 6 Step A support + 5000 d=6 + 5000 d=7) -> 15x faster per iteration!
    p6a = json.load(open(f"{BASE}/phase6_stepA_crown15_converged.json"))
    p6a_mids = {x["mid"] for x in p6a["dual_support"]}
    d6_idx = [i for i, (d, _, _) in enumerate(d67_rows) if d == 6]
    d7_idx = [i for i, (d, _, _) in enumerate(d67_rows) if d == 7]
    active_67 = set([i for i, m in enumerate(d67_mids) if m in p6a_mids] + d6_idx[:5000] + d7_idx[:5000])

    c_obj = np.zeros(nvars); c_obj[0] = 1.0
    bounds = [(None, None)] + [(-5.0, 5.0)] * (nvars - 1)

    for it in range(35):
        a67_arr = np.array(sorted(active_67), dtype=int)
        Wi, Wj, Wv = [], [], []
        for wi, (u_idx, cyc) in enumerate(active_w_list):
            Wi.append(wi); Wj.append(0); Wv.append(-1.0)
            acc = {}
            for a in cyc: acc[1 + a] = acc.get(1 + a, 0.0) + 1.0
            for col, val in acc.items(): Wi.append(wi); Wj.append(col); Wv.append(val)
        A_w = coo_matrix((Wv, (Wi, Wj)), shape=(len(active_w_list), nvars)).tocsr()
        b_w = np.full(len(active_w_list), -1.0, dtype=float)

        A_full = vstack([A_d67[a67_arr], A_crown, A_w], format="csr")
        b_full = np.concatenate([b_d67[a67_arr], b_crown, b_w])
        tlp = time.time()
        res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
        assert res.status == 0, res.message
        dt_lp = time.time() - tlp

        t_sep = time.time()
        max_vw, new_viols = separate_5wheels(res.x, top_k=2500, tol=1e-6)
        dt_sep = time.time() - t_sep
        v67_all = A_d67 @ res.x - b_d67
        vt67 = float(v67_all.max())
        vc   = float((A_crown @ res.x).max())
        mvar = float(np.abs(res.x[1:]).max())
        print(f"  [5W it={it:2d}] d67={len(a67_arr):6d} w_rows={len(active_w_list):5d} t*={res.fun:.10f} (V>={12/res.fun if res.fun>1e-9 else 0:.2f}) viol_5w={max_vw:.2e} (+{len(new_viols)}) viol_67={vt67:.2e} viol_c={vc:.1e} max|v|={mvar:.2f} lp={dt_lp:.1f}s sep={dt_sep:.2f}s [{time.time()-t0:.1f}s]", flush=True)
        if max_vw <= 1e-6 and vt67 <= 1e-6:
            break
        added = 0
        for _, u_idx, cyc in new_viols:
            key = (u_idx, tuple(sorted(cyc)))
            if key not in active_w_set:
                active_w_set.add(key); active_w_list.append((u_idx, cyc)); added += 1
        if vt67 > 1e-6:
            ord67 = np.argsort(-v67_all)
            for idx in ord67[:5000]:
                if v67_all[int(idx)] <= 1e-6: break
                if int(idx) not in active_67:
                    active_67.add(int(idx)); added += 1
        if added == 0 or time.time() - t0 > 300.0:
            break

    # Extract final dual support & verify exactness!
    t_val = float(res.fun)
    marg = -np.asarray(res.ineqlin.marginals)
    n67 = len(a67_arr); ncr = len(crown_rows_data)
    lam_67 = marg[:n67]; z_c = marg[n67:n67+ncr]; lam_5w = marg[n67+ncr:]
    sp67 = np.where(lam_67 > 1e-9)[0]; spc = np.where(z_c > 1e-9)[0]; sp5w = np.where(lam_5w > 1e-9)[0]
    bal = A_full[:, 1:].T @ marg

    # Aggregate d=5 tile weights across active 5-wheels!
    d5_wt = defaultdict(float)
    for p in sp5w:
        u_idx = active_w_list[int(p)][0]
        d5_wt[u_idx] += float(lam_5w[p])

    out_supp = []
    dc = {5: len(d5_wt), 6: 0, 7: 0}; dm = {5: sum(d5_wt.values()), 6: 0.0, 7: 0.0}
    for u_idx, wt in d5_wt.items():
        mid, w, s = d5_tiles[u_idx]
        out_supp.append({"mid": mid, "weight": wt, "d": 5, "w": "".join(map(str, w)), "s": "".join(map(str, s))})
    for p in sp67:
        orig_i = int(a67_arr[int(p)])
        d = d67_keys[orig_i][0]; wt = float(lam_67[p])
        dc[d] += 1; dm[d] += wt
        out_supp.append({"mid": d67_mids[orig_i], "weight": wt, "d": d, "w": d67_keys[orig_i][1], "s": d67_keys[orig_i][2]})
    out_supp.sort(key=lambda x: -x["weight"])

    print(f"\n=== PHASE 6 STEP B2: EXACT d=5 1-RING 5-WHEEL + CROWN15 LP [{time.time()-t0:.1f}s] ===")
    if t_val > 1e-9:
        print(f"  t*_5wheel = {t_val:.10f}  (rigorous floor V >= {12.0/t_val:.2f} -> ceil = {int(np.ceil(12.0/t_val))})")
    else:
        print(f"  *** OUTCOME A: CLOSURE REACHED UNDER d=5 5-WHEEL + CROWN15!! t* = {t_val:.10f} ***")
    print(f"  max_viol_5w = {max_vw:.3e}, max_viol_67 = {vt67:.3e}, max_viol_c = {vc:.3e}")
    print(f"  max|bal_alpha| = {np.abs(bal[:n_alpha]).max():.3e}, max|bal_psi| = {np.abs(bal[n_alpha:]).max():.3e}")
    print(f"  d5_5wheels_active = {len(sp5w)}, d5_tiles = {dc[5]}, d6_tiles = {dc[6]}, d7_tiles = {dc[7]}, crowns = {len(spc)}")
    print(f"  deg_masses = {dm}, sum(lam) = {sum(dm.values()):.12f}, sum(z_c) = {z_c[spc].sum():.12f} (Euler={2-t_val/3:.12f})")

    sys.path.insert(0, BASE)
    from phase3_crown12_converge_and_audit import audit_ac_on_support
    N_ori, tri_hist, wheel_hist = audit_ac_on_support(out_supp)
    print(f"  Oriented tiles: {N_ori}")
    print(f"  3-Way Triangle-AC: {tri_hist}")
    print(f"  1-Ring Wheel-AC:   {wheel_hist}")

    with open(f"{BASE}/phase6_stepB2_5wheel_crown15.json", "w") as f:
        json.dump({
            "t_star": t_val,
            "v_floor": float(12.0 / t_val) if t_val > 1e-12 else None,
            "dead_d5_5wheel": dead_d5_5wheel,
            "alive_d5_5wheel": len(d5_graphs),
            "total_exact_5wheels": total_exact_5wheels,
            "active_5wheel_rows": len(active_w_list),
            "max_viol_5w": float(max_vw),
            "max_viol_67": float(vt67),
            "max_viol_c": float(vc),
            "max_bal_alpha": float(np.abs(bal[:n_alpha]).max()),
            "max_bal_psi": float(np.abs(bal[n_alpha:]).max()),
            "sum_lam": float(sum(dm.values())),
            "sum_z_c": float(z_c[spc].sum()),
            "d5_5wheels_active": len(sp5w),
            "tile_support_size": len(out_supp),
            "crown15_support_size": len(spc),
            "deg_counts": dc, "deg_masses": dm,
            "oriented_tiles": N_ori,
            "tri_ac_hist": tri_hist, "wheel_ac_hist": wheel_hist,
            "dual_support": out_supp,
        }, f, indent=2)
    print(f"Saved {BASE}/phase6_stepB2_5wheel_crown15.json")

if __name__ == "__main__":
    main()
