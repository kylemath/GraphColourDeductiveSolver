#!/usr/bin/env python3
"""
Phase 7: Exact All-Crowns + Active-Set (d67 + 5-wheel) BOXSTEP Continuation highs-ipm Solver
for the 12,311,057-Constraint Exact 1-Ring 5-Wheel + Converged crown15 Discharging LP!

Key Design:
  - Keeps ALL 49,378 crowns permanently in the LP (only 3 nnz/row -> vc === 0 ALWAYS!).
  - Because vc === 0 identically on every iteration, EVERY iteration yields an instant
    100% CERTIFIED UPPER BOUND t_UB = t_out + max(0, v67, v5w) valid for the FULL UNBOUNDED LP!
  - Lazily generates ONLY d67 tiles (out of 144,340) and 5-wheels (out of 12,311,057)
    via our exact ~3ms C++ 5-layer cycle DP oracle, with gentle pruning (age >= 4)!
  - BOXSTEP continuation: rho = 0.05 -> 0.20 -> 0.80 -> 3.0 -> UNBOUNDED!
  - Caches Phase 6 warm center in phase7_crown15_warm_center.npz so startup is < 1s on reruns.
"""
import ctypes, json, os, sys, time
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix, csc_matrix, vstack
from scipy.optimize import linprog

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
def rot_c15(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = C
    return (b,c_,a,q,r,p,t2_,t3_,t4_,t5_,t0_,t1_,zq,zr,zp)
def mir_c15(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = C
    return (a,c_,b,r,q,p,t5_,t4_,t3_,t2_,t1_,t0_,zr,zq,zp)
def canon_root_c15(C):
    m = mir_c15(C); return C if C <= m else m

def load_oracle():
    lib = ctypes.CDLL(f"{BASE}/libsep5w.so")
    lib.oracle_load.argtypes = [ctypes.c_char_p, ctypes.POINTER(ctypes.c_int)]
    lib.oracle_load.restype = ctypes.c_int
    lib.oracle_separate.argtypes = [
        ctypes.c_double,
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.c_double,
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
    ]
    lib.oracle_separate.restype = None
    dims = (ctypes.c_int * 5)()
    rc = lib.oracle_load(f"{BASE}/phase7_5wheel_instance.txt".encode(), dims)
    assert rc == 0
    return lib, tuple(dims)

def load_python_instance():
    with open(f"{BASE}/phase7_5wheel_instance.txt") as f:
        toks = f.read().split()
    it = iter(toks)
    na = int(next(it)); np_ = int(next(it)); nc = int(next(it)); n67 = int(next(it)); n5 = int(next(it))
    crowns = []
    for _ in range(nc):
        k1 = int(next(it)); al = [int(next(it)) for _ in range(k1)]
        k2 = int(next(it)); pl = [int(next(it)) for _ in range(k2)]
        crowns.append((al, pl))
    d67 = []
    for _ in range(n67):
        mid = int(next(it)); d = int(next(it)); ws = next(it); ss = next(it)
        pl = [int(next(it)) for _ in range(d)]
        d67.append((mid, d, ws, ss, pl))
    d5_meta = []
    for _ in range(n5):
        mid = int(next(it)); ws = next(it); ss = next(it)
        acols = []
        for _s in range(5):
            K = int(next(it)); acols.append([int(next(it)) for _ in range(K)])
        adj = []
        for _l in range(5):
            ne = int(next(it))
            a = defaultdict(list)
            for _e in range(ne):
                pk = int(next(it)); nk = int(next(it))
                a[pk].append(nk)
            adj.append(a)
        d5_meta.append((mid, ws, ss, acols, adj))
    return na, np_, crowns, d67, d5_meta

def get_warm_center(na, np_):
    cache_p = f"{BASE}/phase7_crown15_warm_center.npz"
    if os.path.exists(cache_p):
        z = np.load(cache_p)
        t0_val = float(z["t0"])
        al0 = z["al0"]; ps0 = z["ps0"]; tight_d67 = z["tight_d67"].tolist()
        print(f"Loaded cached warm center from {cache_p}: t0={t0_val:.10f}, tight_d67={len(tight_d67)}", flush=True)
        return t0_val, al0, ps0, tight_d67

    ts = time.time()
    dead_c15_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_49k_crown15_p6.txt") if ln.split()}
    alive_c15_list = []
    with open(f"{BASE}/all_49k_crown15.txt") as f:
        for line in f:
            p = list(map(int, line.split()))
            if p and p[0] not in dead_c15_ids:
                alive_c15_list.append(tuple(p[1:]))

    p12_all_id = {}; p12_67_id = {}; p12_67_to_all = []
    tile_p12 = []; tile_d = []
    with open(f"{BASE}/post_phase6_final_alive.txt") as f:
        for line in f:
            p = line.split()
            if not p: continue
            d = int(p[1])
            w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
            pbs = []
            for i in range(d):
                pb = canon_p12(corner12(d, w, s, i))
                aid = p12_all_id.get(pb)
                if aid is None: aid = len(p12_all_id); p12_all_id[pb] = aid
                pbs.append(aid)
                if d != 5 and pb not in p12_67_id:
                    p12_67_id[pb] = len(p12_67_id)
                    p12_67_to_all.append(aid)
            tile_p12.append(pbs); tile_d.append(d)
    assert len(p12_67_id) == np_

    alpha_id = {}; alpha_to_all = []; crown_p12_rows = []
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        pcols_all = []; ok = True
        for cr in (r0, r1, r2):
            a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
            pk = canon_p12((a,b,c_,p,q,r,t0_,t1_,t4_,t5_,zp,zr))
            if cr[0] == 5:
                ak = canon_root_c15(cr)
                if ak not in alpha_id:
                    alpha_id[ak] = len(alpha_id)
                    alpha_to_all.append(p12_all_id[pk])
                pcols_all.append(p12_all_id[pk])
            else:
                if pk not in p12_67_id: ok = False; break
                pcols_all.append(p12_all_id[pk])
        if ok: crown_p12_rows.append(pcols_all)
    assert len(alpha_id) == na

    n_p12 = len(p12_all_id); nvars = 1 + n_p12; nt = len(tile_p12); nc = len(crown_p12_rows)
    Ti, Tj, Tv = [], [], []
    for ri, pbs in enumerate(tile_p12):
        Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for pid in pbs: acc[1 + pid] = acc.get(1 + pid, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
    A_t = coo_matrix((Tv, (Ti, Tj)), shape=(nt, nvars)).tocsr()
    Ci, Cj, Cv = [], [], []
    for ci, pbs in enumerate(crown_p12_rows):
        acc = {}
        for pid in pbs: acc[1 + pid] = acc.get(1 + pid, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    A_c = coo_matrix((Cv, (Ci, Cj)), shape=(nc, nvars)).tocsr()
    A = vstack([A_t, A_c], format="csc")
    b = np.concatenate([np.array([-(6.0 - d) for d in tile_d]), np.zeros(nc)])
    c = np.zeros(nvars); c[0] = 1.0
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * nvars, method="highs-ipm")
    assert res.success, res.message
    t0_val = float(res.x[0]); psi_all = res.x[1:]
    al0 = np.array([psi_all[idx] for idx in alpha_to_all], dtype=np.float64)
    ps0 = np.array([psi_all[idx] for idx in p12_67_to_all], dtype=np.float64)
    slack_all = res.ineqlin.residual
    tight_d67 = []
    d67_idx = 0
    for ri, d in enumerate(tile_d):
        if d != 5:
            if slack_all[ri] < 1e-2: tight_d67.append(d67_idx)
            d67_idx += 1
    np.savez(cache_p, t0=t0_val, al0=al0, ps0=ps0, tight_d67=np.array(tight_d67, dtype=np.int32))
    print(f"Solved & cached warm-center crown15 LP in {time.time()-ts:.2f}s: t0={t0_val:.10f}, tight_d67={len(tight_d67)}", flush=True)
    return t0_val, al0, ps0, tight_d67

def pure_python_verify_all(t_val, al, ps, crowns, d67, d5_meta):
    max_vc = max(-(sum(al[a] for a in a_l) + sum(ps[p] for p in p_l)) for a_l, p_l in crowns)
    max_v67 = max((6.0 - d) - t_val + sum(ps[p] for p in pl) for _, d, _, _, pl in d67)
    max_v5w = -1e18
    for mid, ws, ss, acols, adj in d5_meta:
        best_val = -1e18
        wt = [[float(al[a]) for a in acols[s]] for s in range(5)]
        for s4 in range(len(acols[4])):
            dp0 = {}
            for n0 in adj[0].get(s4, ()):
                val = wt[4][s4] + wt[0][n0]
                if val > dp0.get(n0, -1e18): dp0[n0] = val
            dp = dp0
            for s in range(1, 5):
                ndp = {}
                for pk, pv in dp.items():
                    for nk in adj[s].get(pk, ()):
                        if s < 4:
                            nv = pv + wt[s][nk]
                            if nv > ndp.get(nk, -1e18): ndp[nk] = nv
                        elif nk == s4:
                            if pv > ndp.get(s4, -1e18): ndp[s4] = pv
                dp = ndp
            if s4 in dp and dp[s4] > best_val:
                best_val = dp[s4]
        vu = 1.0 + best_val - t_val
        if vu > max_v5w: max_v5w = vu
    return float(max_vc), float(max_v67), float(max_v5w)

def main():
    t0 = time.time()
    max_wall = float(sys.argv[1]) if len(sys.argv) >= 2 else 360.0
    lib, (na, np_, nc, n67, n5) = load_oracle()
    na2, np2, crowns, d67, d5_meta = load_python_instance()
    assert (na, np_, nc, n67, n5) == (na2, np2, len(crowns), len(d67), len(d5_meta))
    nvars = 1 + na + np_

    MAX_RET = 3000
    buf_max = (ctypes.c_double * 3)()
    buf_cnt = (ctypes.c_int * 3)()
    buf_ret = (ctypes.c_int * 3)()
    buf_c   = (ctypes.c_int * MAX_RET)()
    buf_67  = (ctypes.c_int * MAX_RET)()
    buf_5u  = (ctypes.c_int * MAX_RET)()
    buf_5cy = (ctypes.c_int * (5 * MAX_RET))()

    def separate(t_cur, al_arr, ps_arr, tol=1e-6, mc=0, m67=1500, m5=1000):
        al_c = np.ascontiguousarray(al_arr, dtype=np.float64)
        ps_c = np.ascontiguousarray(ps_arr, dtype=np.float64)
        lib.oracle_separate(
            float(t_cur),
            al_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ps_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            float(tol), min(mc, MAX_RET), min(m67, MAX_RET), min(m5, MAX_RET),
            buf_max, buf_cnt, buf_ret, buf_c, buf_67, buf_5u, buf_5cy
        )
        rc, r67, r5 = buf_ret[0], buf_ret[1], buf_ret[2]
        c_idx = [buf_c[i] for i in range(rc)]
        d_idx = [buf_67[i] for i in range(r67)]
        w5_list = [(buf_5u[i], tuple(buf_5cy[5*i + k] for k in range(5))) for i in range(r5)]
        return (buf_max[0], buf_max[1], buf_max[2]), (buf_cnt[0], buf_cnt[1], buf_cnt[2]), (c_idx, d_idx, w5_list)

    # 1. Exact 100%-feasible warm center
    t_cert, al_c, ps_c, tight_d67 = get_warm_center(na, np_)
    (vc0, v670, v5w0), _, (_, _, w5_tight) = separate(t_cert, al_c, ps_c, tol=-1e-2, mc=0, m67=0, m5=1500)
    print(f"Warm center verified across ALL 12.3M 5-wheels: vc={vc0:.2e}, v67={v670:.2e}, v5w={v5w0:.2e} (tight_5w={len(w5_tight)})", flush=True)
    assert max(vc0, v670, v5w0) < 1e-8

    # 2. Prebuild fixed sparse block A_crowns (ALL 49,378 crowns, 3 nnz/row -> vc === 0 ALWAYS!)
    Ci, Cj, Cv = [], [], []
    for ci, (al_l, pl_l) in enumerate(crowns):
        acc = {}
        for a in al_l: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
        for p in pl_l: acc[1 + na + p] = acc.get(1 + na + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    A_crowns = coo_matrix((Cv, (Ci, Cj)), shape=(nc, nvars)).tocsc()
    b_crowns = np.zeros(nc, dtype=np.float64)

    # Dynamic active rows ONLY for d67 (kind=1) and 5-wheels (kind=2)!
    dyn_rows = []
    dyn_age = []
    in_67 = set(); in_5w = set()

    def add_d67(di):
        if di in in_67: return False
        in_67.add(di)
        mid, d, ws, ss, pl = d67[di]
        acc = {0: -1.0}
        for p in pl: acc[1 + na + p] = acc.get(1 + na + p, 0.0) + 1.0
        dyn_rows.append((1, di, tuple(acc.keys()), tuple(acc.values()), -(6.0 - d)))
        dyn_age.append(0)
        return True

    def add_5w(u, cyc):
        key = (u, tuple(sorted(cyc)))
        if key in in_5w: return False
        in_5w.add(key)
        acc = {0: -1.0}
        for a in cyc: acc[1 + a] = acc.get(1 + a, 0.0) + 1.0
        dyn_rows.append((2, (u, cyc), tuple(acc.keys()), tuple(acc.values()), -1.0))
        dyn_age.append(0)
        return True

    for di in tight_d67: add_d67(di)
    for u, cyc in w5_tight: add_5w(u, cyc)
    print(f"Initial LP: fixed_crowns={nc}, dyn_d67={len(in_67)}, dyn_5w={len(in_5w)} (total m={nc+len(dyn_rows)}) [{time.time()-t0:.1f}s]", flush=True)

    c_obj = np.zeros(nvars, dtype=np.float64); c_obj[0] = 1.0
    rho_schedule = [0.05, 0.20, 0.80, 3.0, None]
    stage_idx = 0
    converged_unbounded = False
    best_cert_t = t_cert
    best_cert_x = (t_cert, al_c.copy(), ps_c.copy())
    best_cert_res = None
    best_cert_dyn = None
    stage_history = [{"stage": "crown15_init", "rho": 0.0, "t_cert": t_cert, "v_floor": 12.0/t_cert, "wall": time.time()-t0}]

    for it in range(1, 201):
        rho = rho_schedule[stage_idx]
        md = len(dyn_rows)
        tot_nnz = sum(len(r[2]) for r in dyn_rows)
        r_arr = np.empty(tot_nnz, dtype=np.int32)
        c_arr = np.empty(tot_nnz, dtype=np.int32)
        v_arr = np.empty(tot_nnz, dtype=np.float64)
        b_dyn = np.empty(md, dtype=np.float64)
        pos = 0
        for ri, (_, _, cols_t, vals_t, rhs) in enumerate(dyn_rows):
            k = len(cols_t)
            r_arr[pos:pos+k] = ri; c_arr[pos:pos+k] = cols_t; v_arr[pos:pos+k] = vals_t
            b_dyn[ri] = rhs; pos += k
        A_dyn = csc_matrix((v_arr, (r_arr, c_arr)), shape=(md, nvars))
        A = vstack([A_crowns, A_dyn], format="csc")
        b = np.concatenate([b_crowns, b_dyn])

        if rho is None:
            bounds = [(None, None)] * nvars
        else:
            bounds = [(None, None)] + [(float(v - rho), float(v + rho)) for v in al_c] + [(float(v - rho), float(v + rho)) for v in ps_c]

        ts = time.time()
        res = linprog(c_obj, A_ub=A, b_ub=b, bounds=bounds, method="highs-ipm")
        dt_lp = time.time() - ts
        if not res.success:
            print(f"  [WARN it={it} rho={rho}] highs-ipm failed ({res.message}); using rho=8.0", flush=True)
            bounds = [(None, None)] + [(float(v - 8.0), float(v + 8.0)) for v in al_c] + [(float(v - 8.0), float(v + 8.0)) for v in ps_c]
            res = linprog(c_obj, A_ub=A, b_ub=b, bounds=bounds, method="highs-ipm")
            assert res.success, res.message

        x = res.x
        t_out = float(x[0]); al_out = x[1:1+na]; ps_out = x[1+na:]
        max_step = float(max(np.max(np.abs(al_out - al_c)), np.max(np.abs(ps_out - ps_c))))
        max_var  = float(max(np.max(np.abs(al_out)), np.max(np.abs(ps_out))))

        tsep = time.time()
        (vc, v67, v5w), (nc_v, n67_v, n5_v), (_, d_out, w5_out) = separate(
            t_out, al_out, ps_out, tol=1e-6, mc=0, m67=1500, m5=800
        )
        max_v = max(vc, v67, v5w)

        # Because vc === 0 ALWAYS, t_feas_now = t_out + max(0, v67, v5w) is an INSTANT 100% CERTIFIED UPPER BOUND!
        if vc <= 1e-8:
            t_feas_now = t_out + max(0.0, v67, v5w)
            if t_feas_now < best_cert_t - 1e-9:
                best_cert_t = t_feas_now
                best_cert_x = (t_feas_now, al_out.copy(), ps_out.copy())

        # Quick ray check along (1-th)*center + th*out (vc <= 0 for ALL th in [0,1]!) to tighten certified UB!
        if max_v > 1e-4:
            for th in (0.15, 0.35, 0.60, 0.85):
                al_t = (1.0 - th)*al_c + th*al_out
                ps_t = (1.0 - th)*ps_c + th*ps_out
                (vct, v67t, v5wt), _, _ = separate(0.0, al_t, ps_t, tol=1e9, mc=0, m67=0, m5=0)
                if vct <= 1e-8:
                    tf = max(v67t, v5wt)
                    if tf < best_cert_t - 1e-9:
                        best_cert_t = tf
                        best_cert_x = (tf, al_t.copy(), ps_t.copy())

        # In-Out midpoint cuts
        d_io, w5_io = [], []
        if max_v > 1e-4:
            al_io = 0.5*al_c + 0.5*al_out
            ps_io = 0.5*ps_c + 0.5*ps_out
            t_io  = 0.5*t_cert + 0.5*t_out
            _, _, (_, d_io, w5_io) = separate(t_io, al_io, ps_io, tol=1e-6, mc=0, m67=500, m5=350)
        dt_sep = time.time() - tsep

        rtag = "UNB " if rho is None else f"{rho:4.2f}"
        print(
            f"  [it={it:3d} rho={rtag}] m={nc+md:5d}(d={len(in_67):5d},5w={len(in_5w):4d}) "
            f"t={t_out:+.8f} certUB={best_cert_t:+.8f} (V>={12.0/t_out if t_out>1e-9 else 0:6.1f}) "
            f"vc={vc:.1e} v67={v67:.2e}({n67_v}) v5w={v5w:.2e}({n5_v}) "
            f"step={max_step:.3f} lp={dt_lp:.2f}s [{time.time()-t0:.1f}s]",
            flush=True
        )

        if max_v <= 1e-6:
            t_cert = t_out
            al_c = al_out.copy(); ps_c = ps_out.copy()
            if t_out <= best_cert_t + 1e-9:
                best_cert_t = t_out
                best_cert_x = (t_out, al_out.copy(), ps_out.copy())
            best_cert_res = res
            best_cert_dyn = list(dyn_rows)
            stage_history.append({
                "stage": f"rho={rho}", "rho": rho, "t_cert": t_out,
                "v_floor": (12.0/t_out) if t_out > 1e-9 else None,
                "max_step": max_step, "max_var": max_var, "m": nc + md, "wall": time.time()-t0
            })
            print(f"  >>> STAGE CONVERGED [rho={rho}]: CERTIFIED t = {t_out:.10f} (V >= {12.0/t_out if t_out>1e-9 else 0:.2f}), max_step={max_step:.4f} <<<", flush=True)
            if rho is None:
                converged_unbounded = True
                print(f"\n*** UNBOUNDED GLOBAL OPTIMUM CONVERGED! t*_5wheel = {t_out:.10f} ***", flush=True)
                break
            elif max_step < rho - 1e-3:
                print(f"  >>> Box inactive (max_step={max_step:.4f} < rho={rho})! Running final UNBOUNDED verification...", flush=True)
                stage_idx = len(rho_schedule) - 1
            else:
                stage_idx = min(stage_idx + 1, len(rho_schedule) - 1)
            continue

        if time.time() - t0 >= max_wall:
            print(f"  [TIME CAP {max_wall:.0f}s reached]", flush=True)
            break

        # Gentle slack pruning ONLY for dynamic rows (d67 > 22k or 5w > 4k) with age >= 4!
        slack_dyn = res.ineqlin.residual[nc:]
        dual_dyn  = -res.ineqlin.marginals[nc:]
        for ri in range(md):
            if slack_dyn[ri] > 1e-3 and abs(dual_dyn[ri]) < 1e-10:
                dyn_age[ri] += 1
            else:
                dyn_age[ri] = 0
        if len(in_67) > 22000 or len(in_5w) > 4000:
            new_dyn, new_age = [], []
            for ri, row in enumerate(dyn_rows):
                prune_ok = (row[0] == 1 and len(in_67) > 22000) or (row[0] == 2 and len(in_5w) > 4000)
                if prune_ok and dyn_age[ri] >= 4 and slack_dyn[ri] > 1e-3 and abs(dual_dyn[ri]) < 1e-10:
                    if row[0] == 1: in_67.discard(row[1])
                    else: in_5w.discard((row[1][0], tuple(sorted(row[1][1]))))
                else:
                    new_dyn.append(row); new_age.append(dyn_age[ri])
            dyn_rows = new_dyn; dyn_age = new_age

        ad = a5 = 0
        for di in d_out:
            if add_d67(di): ad += 1
            if ad >= 1200: break
        for di in d_io:
            if add_d67(di): ad += 1
            if ad >= 1600: break
        for u, cyc in w5_out:
            if add_5w(u, cyc): a5 += 1
            if a5 >= 700: break
        for u, cyc in w5_io:
            if add_5w(u, cyc): a5 += 1
            if a5 >= 950: break
        if ad + a5 == 0:
            print("  [No new rows added!]", flush=True)
            break

    # Independent Pure-Python verification across ALL 12,311,057 5-wheels!
    t_fin, al_fin, ps_fin = best_cert_x
    tv0 = time.time()
    py_vc, py_v67, py_v5w = pure_python_verify_all(t_fin, al_fin, ps_fin, crowns, d67, d5_meta)
    print(f"\nIndependent Pure-Python Verification [{time.time()-tv0:.2f}s]: "
          f"t_cert={t_fin:.10f}, vc={py_vc:.3e}, v67={py_v67:.3e}, v5w={py_v5w:.3e}", flush=True)

    out = {
        "converged_unbounded": converged_unbounded,
        "t_star_5wheel": t_fin,
        "v_floor": (12.0 / t_fin) if t_fin > 1e-9 else None,
        "py_verified_max_vc": py_vc,
        "py_verified_max_v67": py_v67,
        "py_verified_max_v5w": py_v5w,
        "stage_history": stage_history,
        "wall_seconds": time.time() - t0,
    }

    if best_cert_res is not None:
        dual = -best_cert_res.ineqlin.marginals
        bal_a = np.zeros(na, dtype=np.float64); bal_p = np.zeros(np_, dtype=np.float64)
        sum_lam = 0.0; sum_z = 0.0
        deg_masses = {5: 0.0, 6: 0.0, 7: 0.0}
        cr_supp = []; d67_supp = []; d5_w_supp = []; d5_tile_mass = defaultdict(float)
        for ci in range(nc):
            y = float(dual[ci])
            if y <= 1e-10: continue
            sum_z += y; cr_supp.append((ci, y))
            al_l, pl_l = crowns[ci]
            for a in al_l: bal_a[a] -= y
            for p in pl_l: bal_p[p] -= y
        for ri, (kind, key, cols_t, vals_t, rhs) in enumerate(best_cert_dyn):
            y = float(dual[nc + ri])
            if y <= 1e-10: continue
            if kind == 1:
                sum_lam += y
                mid, d, ws, ss, pl = d67[key]
                deg_masses[d] += y
                d67_supp.append({"mid": mid, "d": d, "w": ws, "s": ss, "weight": y})
                for p in pl: bal_p[p] += y
            else:
                u, cyc = key
                sum_lam += y
                deg_masses[5] += y
                mid, ws, ss, _, _ = d5_meta[u]
                d5_tile_mass[mid] += y
                d5_w_supp.append({"u_idx": u, "mid": mid, "w": ws, "s": ss, "cyc": list(cyc), "weight": y})
                for a in cyc: bal_a[a] += y
        dual_obj = deg_masses[5] - deg_masses[7]
        max_ba = float(np.max(np.abs(bal_a))); max_bp = float(np.max(np.abs(bal_p)))
        print(f"Dual summary: sum_lam={sum_lam:.12f}, sum_z={sum_z:.12f}, dual_obj={dual_obj:.10f}, "
              f"max_bal_a={max_ba:.3e}, max_bal_p={max_bp:.3e}", flush=True)
        print(f"Dual support: crowns={len(cr_supp)}, d67={len(d67_supp)}, 5wheels={len(d5_w_supp)} "
              f"(distinct d=5 tiles={len(d5_tile_mass)}), deg_masses={deg_masses}", flush=True)

        d5_mid_info = {mid: (ws, ss) for mid, ws, ss, _, _ in d5_meta}
        tile_supp = list(d67_supp)
        for mid, wgt in d5_tile_mass.items():
            ws, ss = d5_mid_info[mid]
            tile_supp.append({"mid": mid, "d": 5, "w": ws, "s": ss, "weight": wgt})
        tile_supp.sort(key=lambda x: -x["weight"])
        sys.path.insert(0, BASE)
        from phase3_crown12_converge_and_audit import audit_ac_on_support
        N_ori, tri_hist, wheel_hist = audit_ac_on_support(tile_supp)
        print(f"AC audit on converged 5-wheel support: oriented={N_ori}, Tri-AC={tri_hist}, Wheel-AC={wheel_hist}", flush=True)
        out.update({
            "dual_obj": dual_obj, "sum_lam": sum_lam, "sum_z": sum_z,
            "max_bal_alpha": max_ba, "max_bal_psi": max_bp,
            "n_crown_support": len(cr_supp), "n_d67_support": len(d67_supp),
            "n_5wheel_support": len(d5_w_supp), "n_d5_distinct_tiles": len(d5_tile_mass),
            "deg_masses": {str(k): v for k, v in deg_masses.items()},
            "oriented_tiles": N_ori, "tri_ac_hist": tri_hist, "wheel_ac_hist": wheel_hist,
            "d5_wheel_support": sorted(d5_w_supp, key=lambda x: -x["weight"]),
            "d67_tile_support": sorted(d67_supp, key=lambda x: -x["weight"]),
        })

    out_p = f"{BASE}/phase7_5wheel_verified.json"
    with open(out_p, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {out_p} [{time.time()-t0:.1f}s]", flush=True)

if __name__ == "__main__":
    main()
