#!/usr/bin/env python3
"""
Phase 4 Step B2: Exact 15-Vertex Triangle-Crown (12-Vertex Wing-Cap Corner) Face-Discharging LP!
Includes exact z_p = s[i-2] (when p==5) and z_r = s[i+2] (when r==5) inside every triangle corner,
strictly unifying and dominating BOTH crown12 (22,543 exhaustively pruned crowns) AND edge10 (1,833 classes)!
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

def rot_c12(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_ = C
    return (b,c_,a,q,r,p,t2_,t3_,t4_,t5_,t0_,t1_)
def mir_c12(C):
    a,b,c_,p,q,r,t0_,t1_,t2_,t3_,t4_,t5_ = C
    return (a,c_,b,r,q,p,t5_,t4_,t3_,t2_,t1_,t0_)
def canon_c12(C):
    r1 = rot_c12(C); r2 = rot_c12(r1)
    return min(C, r1, r2, mir_c12(C), mir_c12(r1), mir_c12(r2))

def unit_test_crown15_identity():
    rng = np.random.default_rng(98765)
    psi = {}
    def gp(pb):
        v = psi.get(pb)
        if v is None: v = float(rng.normal()); psi[pb] = v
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
        v_sum = 0.0; vc = Counter()
        for u in range(V):
            du, wu, su = ws[u]
            if u % 2 == 1: wu = [wu[0]] + wu[1:][::-1]; su = su[::-1]
            for i in range(du):
                pb = canon_p12(corner12(du, wu, su, i))
                v_sum += gp(pb); vc[pb] += 1
        f_sum = 0.0; fc = Counter()
        for u in range(V):
            ru = rot[u]; du, wu, su = ws[u]
            for i in range(du):
                v, x = ru[i], ru[(i+1)%du]
                if not (u < v and u < x): continue
                rv = rot[v]; dv, wv, sv = ws[v]; jv = pos[v][x]
                if rv[(jv+1)%dv] != u: continue
                rx = rot[x]; dx, wx, sx = ws[x]; jx = pos[x][u]
                for pb in (canon_p12(corner12(du, wu, su, i)),
                           canon_p12(corner12(dv, wv, sv, jv)),
                           canon_p12(corner12(dx, wx, sx, jx))):
                    f_sum += gp(pb); fc[pb] += 1
        assert vc == fc and abs(v_sum - f_sum) < 1e-11
        print(f"[CROWN15 UNIT TEST PASS] {fn:28s}: |v_sum - f_sum| = {abs(v_sum - f_sum):.2e}, exact corner12 multiset MATCH!")

def main():
    t0 = time.time()
    unit_test_crown15_identity()

    dead_cids = {int(ln.split()[0]) for ln in open(f"{BASE}/dead_23k_crowns.txt") if ln.split()}
    dead_crowns = {tuple(map(int, ln.split()[1:])) for ln in open(f"{BASE}/all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_cids}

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

    c15_triples = set()
    for cu in c12_set:
        a, b, c_, p, q, r, t0_, t1_, t4_, t5_, zp, zr = cu
        core_v = (b, c_, a, q, r, p); core_x = (c_, a, b, r, p, q)
        p0 = p12_id[canon_p12(cu)]
        for t2_, t3_, zq in by_v.get((core_v, t0_, t1_, zp), ()):
            cx = core_x + (t4_, t5_, t2_, t3_, zr, zq)
            if cx in c12_set:
                if canon_c12((a, b, c_, p, q, r, t0_, t1_, t2_, t3_, t4_, t5_)) in dead_crowns:
                    continue
                p1 = p12_id[canon_p12(core_v + (t2_, t3_, t0_, t1_, zq, zp))]
                p2 = p12_id[canon_p12(cx)]
                c15_triples.add(tuple(sorted((p0, p1, p2))))
    crown_list = sorted(c15_triples)
    n_p12 = len(p12_id); nvars = 1 + n_p12
    print(f"CROWN15 LP: {len(rows)} tiles, {n_p12} P12_bar vars, {len(crown_list)} crown15 face constraints [{time.time()-t0:.1f}s]", flush=True)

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
        for p in tile_p12s[ri]: acc[1 + p] = acc.get(1 + p, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
    A_tile = coo_matrix((Tv, (Ti, Tj)), shape=(len(rows), nvars)).tocsr()

    A_full = vstack([A_tile, A_crown], format="csr")
    b_full = np.concatenate([b_tile, b_crown])
    c_obj = np.zeros(nvars); c_obj[0] = 1.0
    print(f"Solving FULL ONE-SHOT UNBOUNDED CROWN15 LP {A_full.shape} (nnz={A_full.nnz}) via highs-ipm...", flush=True)
    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=[(None, None)] * nvars, method="highs-ipm")
    assert res.status == 0, res.message

    vt = A_tile @ res.x - b_tile; vc = A_crown @ res.x - b_crown
    marg = -np.asarray(res.ineqlin.marginals)
    nt = len(rows); lam_t = marg[:nt]; z_c = marg[nt:]
    supp_t = np.where(lam_t > 1e-9)[0]; supp_c = np.where(z_c > 1e-9)[0]
    bal = A_full[:, 1:].T @ marg
    dc = {5: 0, 6: 0, 7: 0}; dm = {5: 0.0, 6: 0.0, 7: 0.0}
    for p in supp_t:
        d = keys[int(p)][0]; dc[d] += 1; dm[d] += float(lam_t[p])

    print(f"\n=== PHASE 4 STEP B2: EXACT 15-VERTEX TRIANGLE-CROWN (CROWN15) LP [{time.time()-t0:.1f}s] ===")
    if res.fun > 1e-9:
        print(f"  t*_crown15 = {res.fun:.10f}  (rigorous floor V >= {12.0/res.fun:.2f} -> ceil = {int(np.ceil(12.0/res.fun))})")
    else:
        print(f"  *** CLOSURE!! t*_crown15 = {res.fun:.10f} ***")
    print(f"  max_viol_tile = {vt.max():.3e}, max_viol_crown = {vc.max():.3e}, max|psi| = {np.abs(res.x[1:]).max():.3f}")
    print(f"  tile support = {len(supp_t)}, crown15 support = {len(supp_c)}, sum(lam) = {lam_t[supp_t].sum():.12f}, sum(z) = {z_c[supp_c].sum():.12f}")
    print(f"  deg_counts = {dc}, deg_masses = {dm}")
    print(f"  max |12-vertex corner balance| = {np.abs(bal).max():.3e}")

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
    print(f"  3-Way Triangle-AC (edge8): {tri_hist}")
    print(f"  1-Ring Wheel-AC (edge8):   {wheel_hist}")

    with open(f"{BASE}/phase4_stepB_crown15.json", "w") as f:
        json.dump({
            "t_star": float(res.fun),
            "v_floor": float(12.0 / res.fun) if res.fun > 1e-12 else None,
            "max_viol_tile": float(vt.max()),
            "max_viol_crown": float(vc.max()),
            "max_psi": float(np.abs(res.x[1:]).max()),
            "max_corner12_bal": float(np.abs(bal).max()),
            "sum_lam": float(lam_t[supp_t].sum()),
            "sum_z": float(z_c[supp_c].sum()),
            "n_tiles_total": len(rows),
            "n_p12": n_p12,
            "n_crown15_total": len(crown_list),
            "tile_support_size": len(out_supp),
            "crown15_support_size": len(supp_c),
            "deg_counts": dc,
            "deg_masses": dm,
            "oriented_tiles": N_ori,
            "tri_ac_hist": tri_hist,
            "wheel_ac_hist": wheel_hist,
            "dual_support": out_supp,
        }, f, indent=2)
    print(f"Saved {BASE}/phase4_stepB_crown15.json")

if __name__ == "__main__":
    main()
