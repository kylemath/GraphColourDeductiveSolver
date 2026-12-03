#!/usr/bin/env python3
"""
Phase 7: Exact Active-Set In-Out Cutting-Plane highs-ipm Solver for the
12,311,057-Constraint Exact 1-Ring 5-Wheel + Converged crown15 Discharging LP!

- Compact active LP (m ~ 5k..24k rows -> ~0.3-2.0s per highs-ipm solve)
- Exact ~3ms C++ separation oracle across ALL 49,378 crowns, 144,340 d=6,7 tiles,
  and 12,311,057 exact 1-ring 5-wheels (via 5-layer max-weight cycle DP)
- Ben-Ameur & Neto In-Out stabilization with certified feasible primal incumbent t_UB
- Final UNBOUNDED highs-ipm verification + independent pure-Python 5-layer DP check!
"""
import ctypes, json, os, sys, time
from collections import defaultdict
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import linprog

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"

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
    assert rc == 0, "Failed to load phase7_5wheel_instance.txt in C++ oracle"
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

def pure_python_verify_all(t_val, al, ps, crowns, d67, d5_meta):
    """100% independent pure-Python verification over ALL 49k crowns, 144k d67, and 12.3M 5-wheels!"""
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
    print(f"Loaded instance [{time.time()-t0:.2f}s]: nvars={nvars} (1+{na}+{np_}), crowns={nc}, d67={n67}, d5={n5}", flush=True)

    # Preallocate ctypes buffers for fast oracle calls
    MAX_RET = 2500
    buf_max = (ctypes.c_double * 3)()
    buf_cnt = (ctypes.c_int * 3)()
    buf_ret = (ctypes.c_int * 3)()
    buf_c   = (ctypes.c_int * MAX_RET)()
    buf_67  = (ctypes.c_int * MAX_RET)()
    buf_5u  = (ctypes.c_int * MAX_RET)()
    buf_5cy = (ctypes.c_int * (5 * MAX_RET))()

    def separate(t_cur, al_arr, ps_arr, tol=1e-6, mc=1000, m67=1000, m5=1000):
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

    # Active row registry:
    # Each row entry: (kind, key, cols_tuple, vals_tuple, rhs)
    # kind 0: crown ci, kind 1: d67 di, kind 2: 5w (u, sorted_cyc)
    active_rows = []
    active_age = []
    in_c = set(); in_67 = set(); in_5w = set()

    def add_crown(ci):
        if ci in in_c: return False
        in_c.add(ci)
        al_l, pl_l = crowns[ci]
        acc = {}
        for a in al_l: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
        for p in pl_l: acc[1 + na + p] = acc.get(1 + na + p, 0.0) - 1.0
        active_rows.append((0, ci, tuple(acc.keys()), tuple(acc.values()), 0.0))
        active_age.append(0)
        return True

    def add_d67(di):
        if di in in_67: return False
        in_67.add(di)
        mid, d, ws, ss, pl = d67[di]
        acc = {0: -1.0}
        for p in pl: acc[1 + na + p] = acc.get(1 + na + p, 0.0) + 1.0
        active_rows.append((1, di, tuple(acc.keys()), tuple(acc.values()), -(6.0 - d)))
        active_age.append(0)
        return True

    def add_5w(u, cyc):
        key = (u, tuple(sorted(cyc)))
        if key in in_5w: return False
        in_5w.add(key)
        acc = {0: -1.0}
        for a in cyc: acc[1 + a] = acc.get(1 + a, 0.0) + 1.0
        active_rows.append((2, (u, cyc), tuple(acc.keys()), tuple(acc.values()), -1.0))
        active_age.append(0)
        return True

    # Smart seed (~4,900 rows -> ~0.15s solve!):
    # 1. Active d67 tiles from Phase 6 converged crown15 + evenly sampled d67 tiles
    p6 = json.load(open(f"{BASE}/phase6_stepA_crown15_converged.json"))
    p6_mids = {x["mid"] for x in p6["dual_support"]}
    p6_active_psi = set()
    for di, (mid, d, ws, ss, pl) in enumerate(d67):
        if mid in p6_mids:
            add_d67(di)
            p6_active_psi.update(pl)
    for di in range(0, n67, 100):
        add_d67(di)
    # 2. Crowns touching active Phase 6 psi vars (subset) + crowns touching d=5
    for ci, (al_l, pl_l) in enumerate(crowns):
        if (al_l and ci % 4 == 0) or (any(p in p6_active_psi for p in pl_l) and ci % 6 == 0):
            add_crown(ci)
    # 3. 1 initial 5-wheel per d=5 tile (all 1,496)
    _, _, (_, _, w5_init) = separate(-100.0, np.ones(na), np.zeros(np_), tol=-1e9, mc=0, m67=0, m5=2000)
    for u, cyc in w5_init:
        add_5w(u, cyc)
    print(f"Seeded compact active LP: m={len(active_rows)} (c={len(in_c)}, d67={len(in_67)}, 5w={len(in_5w)}) [{time.time()-t0:.2f}s]", flush=True)

    # Strictly feasible interior incumbent for Ben-Ameur & Neto In-Out stabilization!
    al_in = np.full(na, 0.005, dtype=np.float64)
    ps_in = np.full(np_, 0.005, dtype=np.float64)
    (vc0, v670, v5w0), _, _ = separate(0.0, al_in, ps_in, tol=1e9, mc=0, m67=0, m5=0)
    t_in = max(v670, v5w0) + 1e-6
    assert vc0 <= 0.0
    print(f"Initial feasible center: t_in={t_in:.6f}, vc={vc0:.4e}", flush=True)

    c_obj = np.zeros(nvars, dtype=np.float64); c_obj[0] = 1.0
    box = 10.0
    unbounded_mode = False
    converged = False
    best_res = None
    best_t_lb = -1e9
    last_viols = (1e9, 1e9, 1e9)

    for it in range(1, 201):
        # Build sparse CSC matrix directly from active_rows
        m = len(active_rows)
        tot_nnz = sum(len(r[2]) for r in active_rows)
        r_arr = np.empty(tot_nnz, dtype=np.int32)
        c_arr = np.empty(tot_nnz, dtype=np.int32)
        v_arr = np.empty(tot_nnz, dtype=np.float64)
        b_arr = np.empty(m, dtype=np.float64)
        pos = 0
        for ri, (_, _, cols_t, vals_t, rhs) in enumerate(active_rows):
            k = len(cols_t)
            r_arr[pos:pos+k] = ri
            c_arr[pos:pos+k] = cols_t
            v_arr[pos:pos+k] = vals_t
            b_arr[ri] = rhs
            pos += k
        A = csc_matrix((v_arr, (r_arr, c_arr)), shape=(m, nvars))
        bounds = [(None, None)] * nvars if unbounded_mode else [(None, None)] + [(-box, box)] * (nvars - 1)

        ts = time.time()
        res = linprog(c_obj, A_ub=A, b_ub=b_arr, bounds=bounds, method="highs-ipm")
        dt_lp = time.time() - ts
        if not res.success:
            print(f"  [WARN it={it}] highs-ipm failed (status={res.status}: {res.message}), retrying with box=12", flush=True)
            unbounded_mode = False
            box = 12.0
            bounds = [(None, None)] + [(-box, box)] * (nvars - 1)
            res = linprog(c_obj, A_ub=A, b_ub=b_arr, bounds=bounds, method="highs-ipm")
            assert res.success, f"LP failed: {res.message}"

        x = res.x
        t_out = float(x[0])
        al_out = x[1:1+na]
        ps_out = x[1+na:]
        max_var = float(max(np.max(np.abs(al_out)), np.max(np.abs(ps_out))))
        if unbounded_mode or max_var < box - 1e-2:
            best_t_lb = max(best_t_lb, t_out)

        # Exact separation at x_out (~4ms)
        tsep = time.time()
        (vc, v67, v5w), (nc_v, n67_v, n5_v), (c_out, d_out, w5_out) = separate(
            t_out, al_out, ps_out, tol=1e-6, mc=900, m67=900, m5=900
        )
        max_v = max(vc, v67, v5w)
        last_viols = (vc, v67, v5w)

        # Update feasible incumbent t_in along ray (1 - theta)*in + theta*out (only ~25ms!)
        # Find max theta in [0, 1] with crown violation <= 0
        if vc <= 1e-9:
            th_c = 1.0
        else:
            lo, hi = 0.0, 1.0
            for _ in range(8):
                mid = 0.5 * (lo + hi)
                (vcm, _, _), _, _ = separate(0.0, (1.0 - mid)*al_in + mid*al_out, (1.0 - mid)*ps_in + mid*ps_out, tol=1e9, mc=0, m67=0, m5=0)
                if vcm <= 0.0: lo = mid
                else: hi = mid
            th_c = lo
        # Check a few points in (0, th_c] to descend t_in monotonically!
        best_th = 0.0; best_tf = t_in
        if th_c > 1e-4:
            for frac in (0.25, 0.5, 0.75, 0.95, 1.0):
                th = th_c * frac
                al_t = (1.0 - th)*al_in + th*al_out
                ps_t = (1.0 - th)*ps_in + th*ps_out
                (vct, v67t, v5wt), _, _ = separate(0.0, al_t, ps_t, tol=1e9, mc=0, m67=0, m5=0)
                if vct <= 1e-9:
                    tf = max(v67t, v5wt)
                    if tf < best_tf - 1e-8:
                        best_tf = tf; best_th = th
        if best_th > 0.0:
            # Keep tiny strict slack on crowns if possible; update incumbent!
            al_in = (1.0 - best_th)*al_in + best_th*al_out
            ps_in = (1.0 - best_th)*ps_in + best_th*ps_out
            t_in = best_tf

        # In-Out separation point (Ben-Ameur & Neto): cuts deep across the interior!
        lam_io = min(0.95, max(0.35, th_c + 0.10)) if max_v > 1e-3 else 0.75
        al_io = (1.0 - lam_io)*al_in + lam_io*al_out
        ps_io = (1.0 - lam_io)*ps_in + lam_io*ps_out
        t_io  = (1.0 - lam_io)*t_in  + lam_io*t_out
        _, _, (c_io, d_io, w5_io) = separate(t_io, al_io, ps_io, tol=1e-6, mc=450, m67=450, m5=450)
        dt_sep = time.time() - tsep

        print(
            f"  [IPM it={it:3d}{'*U' if unbounded_mode else '  '}] m={m:5d} "
            f"t_LB={t_out:+.8f} t_UB={t_in:+.8f} (V>={12.0/t_out if t_out>1e-9 else 0:6.1f}) "
            f"vc={vc:.2e}({nc_v}) v67={v67:.2e}({n67_v}) v5w={v5w:.2e}({n5_v}) "
            f"|x|={max_var:.2f} lp={dt_lp:.2f}s sep={dt_sep*1000:.0f}ms [{time.time()-t0:.1f}s]",
            flush=True
        )

        # Check convergence!
        if max_v <= 1e-6:
            if not unbounded_mode:
                print(f"  >>> Box-bounded LP converged (max_v={max_v:.2e})! Switching to UNBOUNDED highs-ipm verification...", flush=True)
                unbounded_mode = True
                continue
            else:
                converged = True
                best_res = (res, t_out, al_out.copy(), ps_out.copy())
                print(f"\n*** UNBOUNDED CONVERGED! t*_5wheel = {t_out:.10f} (V >= {12.0/t_out if t_out>1e-9 else 0:.2f}) ***", flush=True)
                break

        best_res = (res, t_out, al_out.copy(), ps_out.copy())
        if time.time() - t0 >= max_wall:
            print(f"  [TIME CAP {max_wall:.0f}s reached]", flush=True)
            break

        # Update slack age and prune stale inactive rows when m > 18,000!
        slack = res.ineqlin.residual
        dual = -res.ineqlin.marginals
        for ri in range(m):
            if slack[ri] > 1e-3 and abs(dual[ri]) < 1e-10:
                active_age[ri] += 1
            else:
                active_age[ri] = 0
        if m > 18000:
            new_rows, new_age = [], []
            dropped = 0
            for ri, row in enumerate(active_rows):
                if active_age[ri] >= 3 and slack[ri] > 1e-3 and abs(dual[ri]) < 1e-10:
                    kind, key = row[0], row[1]
                    if kind == 0: in_c.discard(key)
                    elif kind == 1: in_67.discard(key)
                    else: in_5w.discard((key[0], tuple(sorted(key[1]))))
                    dropped += 1
                else:
                    new_rows.append(row); new_age.append(active_age[ri])
            active_rows = new_rows; active_age = new_age

        # Add cuts from BOTH x_out and In-Out x_io (capped to keep LP fast!)
        added_c = added_67 = added_5w = 0
        for ci in c_out:
            if add_crown(ci): added_c += 1
            if added_c >= 700: break
        for ci in c_io:
            if add_crown(ci): added_c += 1
            if added_c >= 1000: break

        for di in d_out:
            if add_d67(di): added_67 += 1
            if added_67 >= 700: break
        for di in d_io:
            if add_d67(di): added_67 += 1
            if added_67 >= 1000: break

        for u, cyc in w5_out:
            if add_5w(u, cyc): added_5w += 1
            if added_5w >= 700: break
        for u, cyc in w5_io:
            if add_5w(u, cyc): added_5w += 1
            if added_5w >= 1000: break

        if added_c + added_67 + added_5w == 0:
            print("  [No new rows added!]", flush=True)
            if not unbounded_mode:
                unbounded_mode = True
                continue
            break

    # Independent pure-Python verification & dual support analysis!
    res, t_fin, al_fin, ps_fin = best_res
    t_ver0 = time.time()
    py_vc, py_v67, py_v5w = pure_python_verify_all(t_fin, al_fin, ps_fin, crowns, d67, d5_meta)
    print(f"Independent Pure-Python Verification [{time.time()-t_ver0:.2f}s]: "
          f"vc={py_vc:.3e}, v67={py_v67:.3e}, v5w={py_v5w:.3e}", flush=True)

    # Extract dual support and check exact balance residuals
    dual = -res.ineqlin.marginals
    bal_a = np.zeros(na, dtype=np.float64)
    bal_p = np.zeros(np_, dtype=np.float64)
    sum_lam = 0.0; sum_z = 0.0
    deg_masses = {5: 0.0, 6: 0.0, 7: 0.0}
    d5_wheel_support = []
    d67_tile_support = []
    crown_support = []
    d5_tile_mass = defaultdict(float)

    for ri, (kind, key, cols_t, vals_t, rhs) in enumerate(active_rows):
        y = float(dual[ri])
        if y <= 1e-11: continue
        if kind == 0:
            sum_z += y
            crown_support.append((int(key), y))
            al_l, pl_l = crowns[key]
            for a in al_l: bal_a[a] -= y
            for p in pl_l: bal_p[p] -= y
        elif kind == 1:
            sum_lam += y
            mid, d, ws, ss, pl = d67[key]
            deg_masses[d] += y
            d67_tile_support.append({"mid": mid, "d": d, "w": ws, "s": ss, "lam": y})
            for p in pl: bal_p[p] += y
        else:
            u, cyc = key
            sum_lam += y
            deg_masses[5] += y
            mid, ws, ss, _, _ = d5_meta[u]
            d5_tile_mass[mid] += y
            d5_wheel_support.append({"u_idx": u, "mid": mid, "w": ws, "s": ss, "cyc": list(cyc), "lam": y})
            for a in cyc: bal_a[a] += y

    max_bal_a = float(np.max(np.abs(bal_a))) if na else 0.0
    max_bal_p = float(np.max(np.abs(bal_p))) if np_ else 0.0
    dual_obj = deg_masses[5] * 1.0 + deg_masses[6] * 0.0 + deg_masses[7] * (-1.0)
    print(f"Dual summary: sum_lam={sum_lam:.12f}, sum_z={sum_z:.12f}, dual_obj={dual_obj:.10f}, "
          f"max_bal_a={max_bal_a:.3e}, max_bal_p={max_bal_p:.3e}", flush=True)
    print(f"Dual support sizes: crowns={len(crown_support)}, d67_tiles={len(d67_tile_support)}, "
          f"5wheels={len(d5_wheel_support)} (distinct d=5 tiles={len(d5_tile_mass)})", flush=True)
    print(f"Degree masses: d5={deg_masses[5]:.6f}, d6={deg_masses[6]:.6f}, d7={deg_masses[7]:.6f}", flush=True)

    # Save exact checkpoint JSON!
    out = {
        "converged": converged,
        "unbounded_mode": unbounded_mode,
        "t_star_5wheel": t_fin,
        "t_ub_incumbent": float(t_in),
        "v_floor": (12.0 / t_fin) if t_fin > 1e-9 else None,
        "dual_obj": dual_obj,
        "sum_lam": sum_lam,
        "sum_z": sum_z,
        "max_bal_alpha": max_bal_a,
        "max_bal_psi": max_bal_p,
        "py_verified_max_vc": py_vc,
        "py_verified_max_v67": py_v67,
        "py_verified_max_v5w": py_v5w,
        "active_rows_final": len(active_rows),
        "n_crown_support": len(crown_support),
        "n_d67_support": len(d67_tile_support),
        "n_5wheel_support": len(d5_wheel_support),
        "n_d5_distinct_tiles": len(d5_tile_mass),
        "deg_masses": {str(k): v for k, v in deg_masses.items()},
        "d5_wheel_support": sorted(d5_wheel_support, key=lambda x: -x["lam"]),
        "d67_tile_support": sorted(d67_tile_support, key=lambda x: -x["lam"]),
        "crown_support_top50": sorted(crown_support, key=lambda x: -x[1])[:50],
        "wall_seconds": time.time() - t0,
    }
    out_p = f"{BASE}/phase7_5wheel_verified.json"
    with open(out_p, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Saved {out_p} [{time.time()-t0:.1f}s]", flush=True)

if __name__ == "__main__":
    main()
