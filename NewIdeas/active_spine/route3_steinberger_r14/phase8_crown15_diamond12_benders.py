#!/usr/bin/env python3
"""
Phase 8: Coupled Lazy crown15 + diamond12 Benders Loop Toward t* -> 0 (Closure)
or Full 0-Kill Convergence (with run_crossover=False, 6-thread persistent diamond12_server,
100% standalone dred_exact + textbook Python r<=11 verification, and automatic strict
spherical margin closure certifier!).
"""
import json, os, shutil, subprocess, sys, time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

BASE = "/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14"
sys.path.insert(0, BASE)
from phase3_crown12_converge_and_audit import audit_ac_on_support
from verify_textbook_dred import check_dred_textbook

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
    return min(
        d12,
        (u,v,x,p,r,q,t1,t0,fxu,fxv,fpu,fpv),
        (v,u,x,p,q,r,t0,t1,fxv,fxu,fpv,fpu),
        (v,u,p,x,t1,t0,r,q,fpv,fpu,fxv,fxu),
    )

def verify_cfg_file(cfg_path):
    """Independently verify 100% of configs via standalone dred_exact + textbook Python for r<=11!"""
    lines = [ln.strip() for ln in open(cfg_path) if ln.startswith("CFG ")]
    if not lines:
        return 0, 0
    stdin_rows = []
    parsed = []
    for idx, ln in enumerate(lines):
        toks = ln.split()
        r = int(toks[2].split("=")[1])
        m = int(toks[3].split("=")[1])
        s0_exp = int(toks[4].split("=")[1])
        ne = int(toks[7].split("=")[1])
        edges = [tuple(map(int, t.split(":"))) for t in toks[8:8+ne]]
        assert len(edges) == ne
        parsed.append((idx, r, m, s0_exp, edges, ln))
        row = f"c{idx} {r} {m} {ne} " + " ".join(f"{a} {b}" for a, b in edges)
        stdin_rows.append(row)

    # 1. Standalone dred_exact verification on 100% of configs
    p = subprocess.run(
        ["nice", "-n", "5", f"{BASE}/dred_exact"],
        input="\n".join(stdin_rows) + "\n",
        capture_output=True, text=True, check=True
    )
    out_lines = [ln.strip() for ln in p.stdout.splitlines() if ln.strip()]
    assert len(out_lines) == len(parsed), f"dred_exact output count mismatch {len(out_lines)} vs {len(parsed)}"
    for (idx, r, m, s0_exp, edges, _), oln in zip(parsed, out_lines):
        assert "D=true" in oln, f"FALSE POSITIVE DETECTED: {oln}"
        s0_got = int([t.split("=")[1] for t in oln.split() if t.startswith("S0=")][0])
        assert s0_got == s0_exp, f"S0 mismatch on c{idx}: got {s0_got} vs {s0_exp}"

    # 2. Pure-Python textbook 3-cone verifier on 100% of r<=11 new configs!
    n_tb = 0
    for idx, r, m, s0_exp, edges, _ in parsed:
        if r <= 11:
            ok = check_dred_textbook(r, m, edges, f"P8_c{idx}")
            assert ok is True, f"TEXTBOOK VERIFIER REJECTED c{idx} (r={r}, m={m})!"
            n_tb += 1
    return len(parsed), n_tb

def build_and_solve_lp(alive_tiles_path, dead_c12_set, dead_c15_ids, all_c15_map, dead_d12_ids, all_d12_map, use_crossover=False):
    ts = time.time()
    mids, rows, keys = [], [], []
    with open(alive_tiles_path) as f:
        for line in f:
            p = line.split()
            if not p: continue
            mids.append(int(p[0])); d = int(p[1])
            rows.append((d, tuple(int(c) for c in p[2]), tuple(int(c) for c in p[3])))
            keys.append((d, p[2], p[3]))
    nt = len(rows)

    c12_set = set(); p12_id = {}; tile_p12 = []
    s10_set = set(); s10_id = {}; tile_s10 = []
    w8_set = set();  w8_id = {};  tile_w8 = []

    for d, w, s in rows:
        tp, ts_, tw = [], [], []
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
            ts_.append(sid)

            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            wb = w8 if w8 <= mw8 else mw8
            wid = w8_id.get(wb)
            if wid is None: wid = len(w8_id); w8_id[wb] = wid
            tw.append(wid)
        tile_p12.append(tp); tile_s10.append(ts_); tile_w8.append(tw)

    n_p12 = len(p12_id); n_s10 = len(s10_id); n_w8 = len(w8_id)

    # Build surviving crown15 rows + map each LP row to canonical all_49k_crown15 ID!
    by_v12 = defaultdict(list)
    for cv in c12_set:
        by_v12[(cv[:6], cv[8], cv[9], cv[11])].append((cv[6], cv[7], cv[10]))
    c15_map_row = {} # triple -> canonical c15_id
    for cu in c12_set:
        a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = cu
        core_v = (b, c_, a, q, r, p); core_x = (c_, a, b, r, p, q)
        p0 = p12_id[canon_p12(cu)]
        for t2_, t3_, zq in by_v12.get((core_v, t0_, t1_, zp), ()):
            cx = core_x + (t4_, t5_, t2_, t3_, zr, zq)
            if cx in c12_set:
                if canon_c12((a, b, c_, p, q, r, t0_, t1_, t2_, t3_, t4_, t5_)) in dead_c12_set: continue
                cc = canon_c15((a, b, c_, p, q, r, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr))
                cid = all_c15_map[cc]
                if cid in dead_c15_ids: continue
                p1 = p12_id[canon_p12(core_v + (t2_, t3_, t0_, t1_, zq, zp))]
                p2 = p12_id[canon_p12(cx)]
                c15_map_row[tuple(sorted((p0, p1, p2)))] = cid
    crown_items = sorted(c15_map_row.items())
    crown_list = [k for k, _ in crown_items]
    crown_cids = [v for _, v in crown_items]

    # Build surviving diamond12 rows + exact 1-to-1 map to canonical all_41k_diamond12 ID!
    by_e8_v = defaultdict(list)
    for sv10 in s10_set:
        by_e8_v[sv10[:8]].append((sv10[8], sv10[9]))
    diam_map_row = {} # (sk, wk) -> canonical d12_id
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
            did = all_d12_map[d12_can]
            if did in dead_d12_ids: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            wb1 = w8_id[canon_w8(wp8)]
            wb2 = w8_id[canon_w8(wx8)]
            sk = (sb1, sb2) if sb1 <= sb2 else (sb2, sb1)
            wk = (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)
            diam_map_row[(sk, wk)] = did
    diam_items = sorted(diam_map_row.items())
    diam_list = [k for k, _ in diam_items]
    diam_cids = [v for _, v in diam_items]

    off_s = 1 + n_p12; off_w = 1 + n_p12 + n_s10; nvars = 1 + n_p12 + n_s10 + n_w8
    b_tile = np.array([-(6.0 - d) for d, _, _ in rows], dtype=np.float64)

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

    opts = {"run_crossover": use_crossover, "threads": 4}
    ts_lp = time.time()
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=[(None, None)] * nvars, method="highs-ipm", options=opts)
    if not res.success:
        print(f"  [WARN] run_crossover={use_crossover} failed ({res.message}); retrying with run_crossover=True", flush=True)
        res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=[(None, None)] * nvars, method="highs-ipm", options={"threads": 4})
    assert res.success, res.message
    dt_lp = time.time() - ts_lp

    vt = A_tile @ res.x - b_tile; vc = A_crown @ res.x; vd = A_diam @ res.x
    marg = -np.asarray(res.ineqlin.marginals)
    nc_r = len(crown_list)
    lam_t = marg[:nt]; z_c = marg[nt:nt+nc_r]; w_d = marg[nt+nc_r:]
    supp_t = np.where(lam_t > 1e-9)[0]
    supp_c = np.where(z_c > 1e-9)[0]
    supp_d = np.where(w_d > 1e-9)[0]
    bal = A_full[:, 1:].T @ marg
    dc = {5: 0, 6: 0, 7: 0}; dm = {5: 0.0, 6: 0.0, 7: 0.0}
    for p in supp_t:
        d = keys[int(p)][0]; dc[d] += 1; dm[d] += float(lam_t[p])

    out_supp = sorted(
        [{"mid": mids[int(p)], "weight": float(lam_t[p]),
          "d": keys[int(p)][0], "w": keys[int(p)][1], "s": keys[int(p)][2]}
         for p in supp_t],
        key=lambda x: -x["weight"]
    )
    active_c_cids = [crown_cids[int(i)] for i in supp_c]
    active_d_cids = [diam_cids[int(i)] for i in supp_d]
    # Sort active diamond IDs by decreasing dual weight so highest-impact diamonds audit first!
    active_d_weighted = sorted([(float(w_d[int(i)]), diam_cids[int(i)]) for i in supp_d], reverse=True)
    active_c_weighted = sorted([(float(z_c[int(i)]), crown_cids[int(i)]) for i in supp_c], reverse=True)

    return {
        "res": res, "t_star": float(res.fun), "dt_lp": dt_lp, "dt_build": ts_lp - ts,
        "nt": nt, "n_p12": n_p12, "n_s10": n_s10, "n_w8": n_w8,
        "n_crowns": len(crown_list), "n_diams": len(diam_list),
        "viol_t": float(vt.max()), "viol_c": float(vc.max()), "viol_d": float(vd.max()),
        "bal_p12": float(np.abs(bal[:n_p12]).max()),
        "bal_s10": float(np.abs(bal[n_p12:n_p12+n_s10]).max()),
        "bal_w8": float(np.abs(bal[n_p12+n_s10:]).max()),
        "sum_lam": float(lam_t[supp_t].sum()),
        "sum_z": float(z_c[supp_c].sum()),
        "sum_w": float(w_d[supp_d].sum()),
        "dc": dc, "dm": dm,
        "out_supp": out_supp,
        "active_c_cids": active_c_cids, "active_d_cids": active_d_cids,
        "active_d_weighted": active_d_weighted, "active_c_weighted": active_c_weighted,
        # Keep sparse matrices for strict spherical margin closure certification if t* <= 1e-6!
        "rows": rows, "tile_p12": tile_p12, "tile_s10": tile_s10, "tile_w8": tile_w8,
        "A_crown": A_crown, "A_diam": A_diam, "crown_list": crown_list, "diam_list": diam_list,
    }

def certify_strict_spherical_closure(pack):
    """
    When t* <= 1e-6 (all-6 flat torus floor), solve the Strict Spherical Margin LP:
      min s  s.t.  1 + disch(v) <= s  (d=5),
                   (6 - d) + disch(v) <= 0  (d=6,7),
                   crown >= 0,  diamond >= 0.
    If s* < 0, independently verify EVERY single tile, crown, and diamond in pure Python!
    """
    print("\n*** POTENTIAL CLOSURE (t* <= 1e-6) — RUNNING STRICT SPHERICAL MARGIN LP! ***", flush=True)
    rows = pack["rows"]; nt = pack["nt"]
    n_p12 = pack["n_p12"]; n_s10 = pack["n_s10"]; n_w8 = pack["n_w8"]
    off_s = 1 + n_p12; off_w = 1 + n_p12 + n_s10; nvars = 1 + n_p12 + n_s10 + n_w8
    Ti, Tj, Tv = [], [], []
    b_t = np.empty(nt, dtype=np.float64)
    for ri, (d, _, _) in enumerate(rows):
        if d == 5:
            Ti.append(ri); Tj.append(0); Tv.append(-1.0)
        acc = {}
        for p in pack["tile_p12"][ri]: acc[1 + p] = acc.get(1 + p, 0.0) + 1.0
        for s in pack["tile_s10"][ri]: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        for w in pack["tile_w8"][ri]:  acc[off_w + w] = acc.get(off_w + w, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        b_t[ri] = -(6.0 - d)
    A_t = coo_matrix((Tv, (Ti, Tj)), shape=(nt, nvars)).tocsr()
    A_full = vstack([A_t, pack["A_crown"], pack["A_diam"]], format="csc")
    b_full = np.concatenate([b_t, np.zeros(pack["n_crowns"]), np.zeros(pack["n_diams"])])
    c_obj = np.zeros(nvars); c_obj[0] = 1.0
    bounds = [(-1.0, None)] + [(-50.0, 50.0)] * (nvars - 1)
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm",
                  options={"run_crossover": False, "threads": 4})
    assert res.success, res.message
    s_star = float(res.x[0])
    psi = res.x[1:1+n_p12]; phi = res.x[off_s:off_w]; omg = res.x[off_w:]

    # 100% pure-Python independent primal verification!
    max_d5 = -1e18; max_d6 = -1e18; max_d7 = -1e18
    for ri, (d, _, _) in enumerate(rows):
        net = (6.0 - d) + sum(psi[p] for p in pack["tile_p12"][ri]) + sum(phi[s] for s in pack["tile_s10"][ri]) + sum(omg[w] for w in pack["tile_w8"][ri])
        if d == 5: max_d5 = max(max_d5, net)
        elif d == 6: max_d6 = max(max_d6, net)
        else: max_d7 = max(max_d7, net)
    min_cr = min(psi[p0] + psi[p1] + psi[p2] for p0, p1, p2 in pack["crown_list"])
    min_di = min(phi[s1] + phi[s2] + omg[w1] + omg[w2] for (s1, s2), (w1, w2) in pack["diam_list"])

    print(f"  STRICT SPHERICAL MARGIN RESULT: s* = {s_star:.10f}", flush=True)
    print(f"  Pure-Python Primal Check: max_d5={max_d5:.10f}, max_d6={max_d6:.3e}, max_d7={max_d7:.3e}, "
          f"min_crown={min_cr:.3e}, min_diam={min_di:.3e}", flush=True)
    np.savez(f"{BASE}/phase8_CLOSURE_CERTIFICATE.npz", s_star=s_star, psi=psi, phi=phi, omega=omg)
    return {
        "s_star": s_star, "max_d5": float(max_d5), "max_d6": float(max_d6), "max_d7": float(max_d7),
        "min_crown": float(min_cr), "min_diam": float(min_di),
        "strict_closure_certified": bool(max_d5 < -1e-5 and max_d6 <= 1e-8 and max_d7 <= 1e-8 and min_cr >= -1e-8 and min_di >= -1e-8),
    }

def sweep_2balls_with_new_cfgs(alive_out_path, p8_cfg_path):
    """Sweep all 145k 2-balls using benders_oracle_server + all verified banks including Phase 6 & Phase 8!"""
    proc = subprocess.Popen(["nice", "-n", "5", f"{BASE}/benders_oracle_server"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def send(c): proc.stdin.write(c + "\n"); proc.stdin.flush()
    def recv(): return proc.stdout.readline().strip()
    send(f"INIT {BASE}/wheel_ac_survivors.txt {BASE}/true_alive_d5.txt {BASE}/dead_of_189.txt {BASE}/alive_of_189.txt {BASE}/_tmp_p8_unused.txt")
    assert recv().startswith("OK")
    banks = [
        "benders_discovered_pured_bank.txt", "phase3_extra_pured_bank.txt", "phase3_extra_pured_bank_r2.txt",
        "phase4_crown_non2ball_cfgs.txt", "phase5_crown15_cfgs.txt", "phase6_crown15_cfgs.txt",
        "phase6_diamond12_cfgs.txt",
    ]
    for bp in banks:
        send(f"LOAD_BANK {BASE}/{bp}")
        recv()
    if os.path.exists(p8_cfg_path) and os.path.getsize(p8_cfg_path) > 0:
        send(f"LOAD_BANK {p8_cfg_path}")
        res_ln = recv()
    else:
        res_ln = "NO_P8_CFGS"
    send(f"DUMP_ALIVE {alive_out_path}")
    dump_ln = recv()
    send("QUIT"); proc.wait()
    n_alive = sum(1 for ln in open(alive_out_path) if ln.strip())
    return n_alive, res_ln, dump_ln

def main():
    t0 = time.time()
    max_rounds = int(sys.argv[1]) if len(sys.argv) >= 2 else 15

    # Working files for Phase 8 (never overwrite Phase 6 frozen files!)
    alive_tiles_path = f"{BASE}/post_phase8_alive.txt"
    dead_c15_path = f"{BASE}/dead_49k_crown15_p8.txt"
    dead_d12_path = f"{BASE}/dead_41k_diamond12_p8.txt"
    aud_d12_path  = f"{BASE}/audited_diamond12_cache.txt"
    p8_cfg_path   = f"{BASE}/phase8_diamond12_cfgs.txt"
    p8_c15_cfg_path = f"{BASE}/phase8_crown15_cfgs.txt"

    if not os.path.exists(alive_tiles_path):
        shutil.copyfile(f"{BASE}/post_phase6_final_alive.txt", alive_tiles_path)
    if not os.path.exists(dead_c15_path):
        shutil.copyfile(f"{BASE}/dead_49k_crown15_p6.txt", dead_c15_path)
    if not os.path.exists(p8_cfg_path):
        open(p8_cfg_path, "w").close()
    if not os.path.exists(p8_c15_cfg_path):
        open(p8_c15_cfg_path, "w").close()

    # Load canonical maps
    dead_c12_ids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_23k_crowns.txt") if ln.split()}
    dead_c12_set = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}

    all_c15_map = {}
    for ln in open(f"{BASE}/all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if p: all_c15_map[tuple(p[1:])] = p[0]
    dead_c15_ids = {int(ln.split()[0]) for ln in open(dead_c15_path) if ln.split()}

    all_d12_map = {}
    for ln in open(f"{BASE}/all_41k_diamond12.txt"):
        p = list(map(int, ln.split()))
        if p: all_d12_map[tuple(p[1:])] = p[0]
    dead_d12_ids = {int(ln.split()[0]) for ln in open(dead_d12_path) if ln.split()}
    aud_d12 = {}
    if os.path.exists(aud_d12_path):
        for ln in open(aud_d12_path):
            p = ln.split()
            if len(p) >= 2: aud_d12[int(p[0])] = int(p[1])

    # Launch persistent 6-thread diamond12_server!
    dsrv = subprocess.Popen(["nice", "-n", "5", f"{BASE}/diamond12_server"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def dsend(c): dsrv.stdin.write(c + "\n"); dsrv.stdin.flush()
    def drecv(): return dsrv.stdout.readline().strip()
    dsend(f"INIT {BASE}/all_41k_diamond12.txt"); assert drecv().startswith("OK_INIT")
    if os.path.getsize(p8_cfg_path) > 0:
        dsend(f"LOAD_KEYS {p8_cfg_path}"); assert drecv().startswith("OK_KEYS")
    dsend(f"LOAD_DEAD {dead_d12_path}"); print("dsrv:", drecv(), flush=True)
    dsend(f"LOAD_AUDITED {aud_d12_path}"); print("dsrv:", drecv(), flush=True)

    # Also launch persistent 6-thread crown15_server so we can sweep/verify active crown15 crowns too!
    csrv = subprocess.Popen(["nice", "-n", "5", f"{BASE}/crown15_server"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
    def csend(c): csrv.stdin.write(c + "\n"); csrv.stdin.flush()
    def crecv(): return csrv.stdout.readline().strip()
    csend(f"INIT {BASE}/all_49k_crown15.txt {p8_c15_cfg_path}"); assert crecv().startswith("OK")
    csend(f"LOAD_DEAD {dead_c15_path}"); print("csrv:", crecv(), flush=True)

    history = []
    tot_new_d12_cfgs = sum(1 for ln in open(p8_cfg_path) if ln.startswith("CFG "))
    tot_new_c15_cfgs = sum(1 for ln in open(p8_c15_cfg_path) if ln.startswith("CFG "))
    tot_tb_verified = 0
    final_status = "RUNNING"
    closure_cert = None
    last_pack = None

    for rnd in range(max_rounds):
        print(f"\n================ PHASE 8 BENDERS ROUND {rnd} [{time.time()-t0:.1f}s] ================", flush=True)
        pack = build_and_solve_lp(alive_tiles_path, dead_c12_set, dead_c15_ids, all_c15_map, dead_d12_ids, all_d12_map, use_crossover=False)
        last_pack = pack
        t_val = pack["t_star"]
        v_fl = (12.0 / t_val) if t_val > 1e-9 else None
        N_ori, tri_hist, wheel_hist = audit_ac_on_support(pack["out_supp"])

        print(
            f"  [P8 RND {rnd}] t* = {t_val:.10f} (V >= {f'{v_fl:.2f} -> ceil={int(np.ceil(v_fl))}' if v_fl else 'INF/CLOSURE!'}) "
            f"| tiles={pack['nt']} crowns={pack['n_crowns']} diams={pack['n_diams']} "
            f"| lp={pack['dt_lp']:.1f}s build={pack['dt_build']:.1f}s",
            flush=True
        )
        print(
            f"    viol=(t:{pack['viol_t']:.2e}, c:{pack['viol_c']:.2e}, d:{pack['viol_d']:.2e}) "
            f"| bal=(p12:{pack['bal_p12']:.2e}, s10:{pack['bal_s10']:.2e}, w8:{pack['bal_w8']:.2e})",
            flush=True
        )
        print(
            f"    supp=(t:{len(pack['out_supp'])}, c:{len(pack['active_c_cids'])}, d:{len(pack['active_d_cids'])}) "
            f"| deg_masses={pack['dm']}",
            flush=True
        )
        print(f"    AC: oriented={N_ori}, Tri-AC={tri_hist}, Wheel-AC={wheel_hist}", flush=True)

        rec = {
            "round": rnd, "t_star": t_val, "v_floor": v_fl, "dt_lp": pack["dt_lp"],
            "n_tiles": pack["nt"], "n_crowns": pack["n_crowns"], "n_diams": pack["n_diams"],
            "dead_d12_total": len(dead_d12_ids), "dead_c15_total": len(dead_c15_ids),
            "viol_t": pack["viol_t"], "viol_c": pack["viol_c"], "viol_d": pack["viol_d"],
            "bal_p12": pack["bal_p12"], "bal_s10": pack["bal_s10"], "bal_w8": pack["bal_w8"],
            "sum_lam": pack["sum_lam"], "sum_z": pack["sum_z"], "sum_w": pack["sum_w"],
            "supp_tiles": len(pack["out_supp"]), "supp_crowns": len(pack["active_c_cids"]),
            "supp_diams": len(pack["active_d_cids"]),
            "deg_counts": pack["dc"], "deg_masses": pack["dm"],
            "oriented_tiles": N_ori, "tri_ac_hist": tri_hist, "wheel_ac_hist": wheel_hist,
            "tot_new_d12_cfgs": tot_new_d12_cfgs, "tot_new_c15_cfgs": tot_new_c15_cfgs,
            "wall": time.time() - t0,
        }
        history.append(rec)

        # Save live checkpoint!
        with open(f"{BASE}/phase8_benders_checkpoint.json", "w") as f:
            json.dump({"status": final_status, "history": history}, f, indent=2)

        # CHECK 1: CLOSURE (t* <= 1e-6 -> flat hexagonal torus floor!)
        if t_val <= 1e-6:
            closure_cert = certify_strict_spherical_closure(pack)
            final_status = "CLOSURE_CERTIFIED" if closure_cert["strict_closure_certified"] else "T_ZERO_UNVERIFIED_MARGIN"
            rec["closure_cert"] = closure_cert
            break

        # CHECK 2: Audit unaudited active diamond12 edge-diamonds!
        act_d_sorted = [cid for _, cid in pack["active_d_weighted"]]
        todo_off4 = [cid for cid in act_d_sorted if aud_d12.get(cid, 0) < 4]
        todo_off5 = [cid for cid in act_d_sorted if aud_d12.get(cid, 0) < 5]
        print(f"    Active diamond12 audit queue: total_active={len(act_d_sorted)}, todo_off4={len(todo_off4)}, todo_off5={len(todo_off5)}", flush=True)

        killed_any = 0
        # Try fast m >= r - 4 first if there are unaudited diamonds at off=4!
        if todo_off4:
            batch_cfg = f"{BASE}/_tmp_p8_batch_cfgs.txt"
            dsend(f"AUDIT 14 4 {batch_cfg} {len(todo_off4)} " + " ".join(map(str, todo_off4)))
            res_ln = drecv(); k_ln = drecv()
            toks = res_ln.split()
            bk, sk, nnew, rem, csz = int(toks[1]), int(toks[2]), int(toks[3]), int(toks[4]), int(toks[5])
            k_ids = list(map(int, k_ln.split()[2:]))
            for kid in k_ids: dead_d12_ids.add(kid)
            for cid in todo_off4:
                if cid not in dead_d12_ids: aud_d12[cid] = max(aud_d12.get(cid, 0), 4)
            print(f"    [AUDIT off=4] bk={bk}, sweep_k={sk}, new_cfgs={nnew}, rem_d12={rem}, cache={csz}", flush=True)
            if nnew > 0:
                nv, ntb = verify_cfg_file(batch_cfg)
                tot_new_d12_cfgs += nv; tot_tb_verified += ntb
                with open(p8_cfg_path, "a") as fa, open(batch_cfg) as fb:
                    fa.write(fb.read())
                print(f"    [VERIFIED] {nv}/{nv} standalone dred_exact PASS (r<=11 textbook={ntb}/{ntb}); total P8 d12 cfgs={tot_new_d12_cfgs}", flush=True)
                n_al_new, _, _ = sweep_2balls_with_new_cfgs(alive_tiles_path, p8_cfg_path)
                print(f"    [SWEEP 2-BALLS] alive 2-balls -> {n_al_new}", flush=True)
            dsend(f"DUMP_STATE {dead_d12_path} {aud_d12_path}"); assert drecv().startswith("OK_DUMP")
            killed_any += bk + sk
            rec["audit_off4"] = {"todo": len(todo_off4), "bk": bk, "sk": sk, "new_cfgs": nnew}

        # If off=4 found < 8 kills (or 0 todo_off4), escalate to LOSSLESS off=5 (m >= r - 5)!
        if killed_any < 8:
            todo_off5 = [cid for cid in act_d_sorted if cid not in dead_d12_ids and aud_d12.get(cid, 0) < 5]
            if todo_off5:
                batch_cfg = f"{BASE}/_tmp_p8_batch_cfgs.txt"
                dsend(f"AUDIT 14 5 {batch_cfg} {len(todo_off5)} " + " ".join(map(str, todo_off5)))
                res_ln = drecv(); k_ln = drecv()
                toks = res_ln.split()
                bk, sk, nnew, rem, csz = int(toks[1]), int(toks[2]), int(toks[3]), int(toks[4]), int(toks[5])
                k_ids = list(map(int, k_ln.split()[2:]))
                for kid in k_ids: dead_d12_ids.add(kid)
                for cid in todo_off5:
                    if cid not in dead_d12_ids: aud_d12[cid] = 5
                print(f"    [AUDIT LOSSLESS off=5] bk={bk}, sweep_k={sk}, new_cfgs={nnew}, rem_d12={rem}, cache={csz}", flush=True)
                if nnew > 0:
                    nv, ntb = verify_cfg_file(batch_cfg)
                    tot_new_d12_cfgs += nv; tot_tb_verified += ntb
                    with open(p8_cfg_path, "a") as fa, open(batch_cfg) as fb:
                        fa.write(fb.read())
                    print(f"    [VERIFIED] {nv}/{nv} standalone dred_exact PASS (r<=11 textbook={ntb}/{ntb}); total P8 d12 cfgs={tot_new_d12_cfgs}", flush=True)
                    n_al_new, _, _ = sweep_2balls_with_new_cfgs(alive_tiles_path, p8_cfg_path)
                    print(f"    [SWEEP 2-BALLS] alive 2-balls -> {n_al_new}", flush=True)
                dsend(f"DUMP_STATE {dead_d12_path} {aud_d12_path}"); assert drecv().startswith("OK_DUMP")
                killed_any += bk + sk
                rec["audit_off5"] = {"todo": len(todo_off5), "bk": bk, "sk": sk, "new_cfgs": nnew}

        # CHECK 3: If 0 active diamond12 edge-diamonds died at lossless off=5, ALSO audit active crown15 crowns at lossless off=5!
        if killed_any == 0:
            act_c = [cid for _, cid in pack["active_c_weighted"] if cid not in dead_c15_ids]
            print(f"    [diamond12 0-kill at off=5! Auditing {len(act_c)} active crown15 crowns at lossless off=5...]", flush=True)
            old_c15_lines = sum(1 for ln in open(p8_c15_cfg_path) if ln.startswith("CFG "))
            csend(f"AUDIT 14 5 {len(act_c)} " + " ".join(map(str, act_c)))
            cres = crecv(); ckln = crecv()
            ctoks = cres.split()
            cbk, csk, cnnew, crem, ccsz = int(ctoks[1]), int(ctoks[2]), int(ctoks[3]), int(ctoks[4]), int(ctoks[5])
            ck_ids = list(map(int, ckln.split()[2:]))
            for kid in ck_ids: dead_c15_ids.add(kid)
            with open(dead_c15_path, "w") as fd:
                for kid in sorted(dead_c15_ids): fd.write(f"{kid}\n")
            print(f"    [CROWN15 LOSSLESS off=5] bk={cbk}, sk={csk}, new_cfgs={cnnew}, rem_c15={crem}", flush=True)
            if cnnew > 0:
                # Verify newly appended lines in p8_c15_cfg_path!
                all_c15_lns = [ln for ln in open(p8_c15_cfg_path) if ln.startswith("CFG ")]
                tmp_c15 = f"{BASE}/_tmp_p8_c15_new.txt"
                with open(tmp_c15, "w") as ft: ft.writelines(all_c15_lns[old_c15_lines:])
                nv, ntb = verify_cfg_file(tmp_c15)
                tot_new_c15_cfgs += nv; tot_tb_verified += ntb
                print(f"    [VERIFIED CROWN15] {nv}/{nv} standalone dred_exact PASS (r<=11 textbook={ntb}/{ntb})", flush=True)
                dsend(f"LOAD_KEYS {tmp_c15}"); drecv()
                dsend("SWEEP_BANK_KEYS 14 5"); sres = drecv(); skln = drecv()
                for kid in map(int, skln.split()[2:]): dead_d12_ids.add(kid)
                dsend(f"DUMP_STATE {dead_d12_path} {aud_d12_path}"); drecv()
                # Also sweep 2-balls!
                with open(p8_cfg_path, "a") as fa: fa.writelines(all_c15_lns[old_c15_lines:])
                sweep_2balls_with_new_cfgs(alive_tiles_path, p8_cfg_path)
            rec["crown15_audit_off5"] = {"bk": cbk, "sk": csk, "new_cfgs": cnnew}
            if cbk + csk == 0:
                final_status = "CROWN15_DIAMOND12_CONVERGED_0_KILLS"
                print(f"\n*** FULL 0-KILL CONVERGENCE OF COUPLED crown15 + diamond12 AT t* = {t_val:.10f} (V >= {12.0/t_val:.2f})! ***", flush=True)
                break

    dsend("QUIT"); dsrv.wait()
    csend("QUIT"); csrv.wait()

    # Final exact report JSON
    final_out = {
        "status": final_status,
        "t_star": last_pack["t_star"],
        "v_floor": (12.0 / last_pack["t_star"]) if last_pack["t_star"] > 1e-9 else None,
        "n_tiles": last_pack["nt"],
        "n_crowns": last_pack["n_crowns"],
        "n_diams": last_pack["n_diams"],
        "dead_d12_total": len(dead_d12_ids),
        "dead_c15_total": len(dead_c15_ids),
        "audited_d12_cache_size": len(aud_d12),
        "tot_new_p8_d12_cfgs": tot_new_d12_cfgs,
        "tot_new_p8_c15_cfgs": tot_new_c15_cfgs,
        "tot_textbook_r11_verified": tot_tb_verified,
        "closure_cert": closure_cert,
        "history": history,
        "dual_support": last_pack["out_supp"],
        "wall_seconds": time.time() - t0,
    }
    out_p = f"{BASE}/phase8_crown15_diamond12_converged.json"
    with open(out_p, "w") as f:
        json.dump(final_out, f, indent=2)
    print(f"\nSaved {out_p} (status={final_status}) [{time.time()-t0:.1f}s]", flush=True)

if __name__ == "__main__":
    main()
