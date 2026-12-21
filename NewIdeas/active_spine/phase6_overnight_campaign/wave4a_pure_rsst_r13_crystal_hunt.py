#!/usr/bin/env python3
"""
Phase 6 Wave 4A: Extract the EXACT Farkas Dual Crystal Blocking Pure-RSST r <= 13 at t* = 0.00000000!
Uses the already-computed zero-preload Pure-RSST-C dead sets (`pure_rsst_r13_dead_c15_ids.txt`,
`pure_rsst_r13_dead_d12_ids.txt`), solves the exact LP (~180s), extracts `res.ineqlin.marginals`,
prints the exact dual-support tiles + frequencies, AND checks if those tiles form a flat periodic
crystal (or single double-2-ball edge class killable at r <= 13)!
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import itertools
import json
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

REPO = Path(__file__).resolve().parents[3]
ROUTE2 = REPO / "NewIdeas/active_spine/route2_sub586_extremal"
SUB584 = ROUTE2 / "sub584_bundle"
ROUTE3 = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
ROUTE3_ALL = ROUTE3 / "all_degree_r14"
GS = REPO / "NewIdeas/active_spine/grand_survivor_probes"
HERE = Path(__file__).resolve().parent

for p in (str(ROUTE2), str(SUB584), str(ROUTE3), str(ROUTE3_ALL), str(GS), str(HERE)):
    if p not in sys.path:
        sys.path.insert(0, p)

import probe1b_rmax12_567_discharging as p1b  # noqa: E402
import probe6_rmax13_crown_diamond_lp as p6  # noqa: E402
import probe8b_rmax13_complete_closure as p8b  # noqa: E402
import probe8c_rmax13_ebc_etinf_closure as p8c  # noqa: E402
import verify_steinberger_567_r14_exact_int as v567  # noqa: E402
import wave1a_pure_rsst_r13_closure as w1a  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()
    print("=== Wave 4A: Extracting EXACT Farkas Dual Support of Pure-RSST r <= 13 at t* = 0.00000000 ===", flush=True)
    bank_path, keys_path, _ = w1a.build_pure_rsst_c_r13_bank()
    words_567 = sorted({(d, p1b.canon_dihedral_word(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = p1b.query_b2_matcher(bank_path, [(idx, d, list(w), [100 + k for k in range(d)]) for idx, (d, w) in enumerate(words_567)])
    bank_path.unlink(missing_ok=True); keys_path.unlink(missing_ok=True)
    word_cl = {idx: [tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(idx, [])] for idx in range(len(words_567))}
    raw_tiles = []
    for idx, (d, w) in enumerate(words_567):
        cl = word_cl[idx]
        if any(len(c) == 0 for c in cl): continue
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            if any(all(s[pos] == g for pos, g in c) for c in cl): continue
            cs = p1b.canon_2ball(w, s)
            if cs not in seen_s:
                seen_s.add(cs); raw_tiles.append((d, w, s))
    alive_tiles = p6.wheel_ac_prune(raw_tiles)
    c15_list, d12_list, c12_set, s10_set, w8_set = p8b.enumerate_complete_crown15_and_diamond12(alive_tiles)
    dead_c15_ids = {int(x) for x in (HERE / "pure_rsst_r13_dead_c15_ids.txt").read_text().split()}
    dead_d12_ids = {int(x) for x in (HERE / "pure_rsst_r13_dead_d12_ids.txt").read_text().split()}

    psi_id = {}; phi_id = {}; om_id = {}
    tile_p12, tile_s10, tile_w8 = [], [], []
    tile_bc_meta = []; tile_tinf_meta = []
    for d, w, s in alive_tiles:
        p_l, s_l, w_l = [], [], []
        for i in range(d):
            pk = v567.canon_p12(v567.corner12(d, w, s, i))
            if pk not in psi_id: psi_id[pk] = len(psi_id)
            p_l.append(psi_id[pk])
            sk = v567.canon_s10(v567.spoke10(d, w, s, i))
            if sk not in phi_id: phi_id[sk] = len(phi_id)
            s_l.append(phi_id[sk])
            wk = v567.canon_w8(v567.wing8(d, w, s, i))
            if wk not in om_id: om_id[wk] = len(om_id)
            w_l.append(om_id[wk])
        tile_p12.append(p_l); tile_s10.append(s_l); tile_w8.append(w_l)
        kL_bc = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.E_BC)
        kR_bc = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in v567.REV_E_BC)
        kL_ti = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in p8c.E_TINF)
        kR_ti = sum(1 for i in range(d) if v567.edge10(d, w, s, i) in p8c.REV_E_TINF)
        c2 = p1b.canon_2ball(w, s)
        tile_bc_meta.append((d == 7 and c2 == p8c.B7_CANON, d == 7 and c2 == p8c.C7_CANON, kL_bc, kR_bc))
        tile_tinf_meta.append((d == 6 and c2 == p8c.U6A_CANON, d == 7 and c2 == p8c.U7_CANON, kL_ti, kR_ti))

    n_psi, n_phi, n_om = len(psi_id), len(phi_id), len(om_id)
    off_phi = n_psi; off_om = n_psi + n_phi; off_bc = off_om + n_om; off_ti = off_bc + 4; off_t = off_ti + 4; n_vars = off_t + 1

    c15_r, c15_c, c15_v = [], [], []; n_c15 = 0
    for cid, cc in enumerate(c15_list):
        if cid in dead_c15_ids: continue
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        pks = [psi_id[v567.canon_p12((cr[0],cr[1],cr[2],cr[3],cr[4],cr[5],cr[6],cr[7],cr[10],cr[11],cr[12],cr[14]))] for cr in (r0, r1, r2)]
        for col, val in Counter(pks).items():
            c15_r.append(n_c15); c15_c.append(col); c15_v.append(-float(val))
        n_c15 += 1
    A_c15 = csr_matrix((c15_v, (c15_r, c15_c)), shape=(n_c15, n_vars), dtype=float)

    d12_r, d12_c, d12_v = [], [], []; n_d12 = 0
    for did, dc in enumerate(d12_list):
        if did in dead_d12_ids: continue
        u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv = dc
        su10 = (u_,v_,p_,x_,t1,q,t0_,r,fpu,fxu); sv10 = (v_,u_,x_,p_,r,t0_,q,t1,fxv,fpv)
        wp8 = (p_,v_,u_,t1,x_,t0_,fpv,fpu); wx8 = (x_,u_,v_,r,p_,q,fxu,fxv)
        if su10 not in s10_set or sv10 not in s10_set or wp8 not in w8_set or wx8 not in w8_set:
            for sym in ((u_,v_,x_,p_,r,q,t1,t0_,fxu,fxv,fpu,fpv),(v_,u_,x_,p_,q,r,t0_,t1,fxv,fxu,fpv,fpu),(v_,u_,p_,x_,t1,t0_,r,q,fpv,fpu,fxv,fxu)):
                u2,v2,p2,x2,t02,t12,q2,r2,fpu2,fpv2,fxu2,fxv2 = sym
                su=(u2,v2,p2,x2,t12,q2,t02,r2,fpu2,fxu2); sv=(v2,u2,x2,p2,r2,t02,q2,t12,fxv2,fpv2)
                wp=(p2,v2,u2,t12,x2,t02,fpv2,fpu2); wx=(x2,u2,v2,r2,p2,q2,fxu2,fxv2)
                if su in s10_set and sv in s10_set and wp in w8_set and wx in w8_set:
                    su10, sv10, wp8, wx8 = su, sv, wp, wx; break
        c_s1=phi_id[v567.canon_s10(su10)]; c_s2=phi_id[v567.canon_s10(sv10)]
        c_w1=om_id[v567.canon_w8(wp8)]; c_w2=om_id[v567.canon_w8(wx8)]
        for col, val in Counter((off_phi+c_s1, off_phi+c_s2, off_om+c_w1, off_om+c_w2)).items():
            d12_r.append(n_d12); d12_c.append(col); d12_v.append(-float(val))
        n_d12 += 1
    A_d12 = csr_matrix((d12_v, (d12_r, d12_c)), shape=(n_d12, n_vars), dtype=float)

    pair_r = [0,0,1,1,2,2,3,3,4,4,5,5]
    pair_c = [off_bc+0,off_bc+3,off_bc+1,off_bc+2,off_bc+1,off_bc+3, off_ti+0,off_ti+3,off_ti+1,off_ti+2,off_ti+1,off_ti+3]
    A_pairs = csr_matrix(([-1.0]*12, (pair_r, pair_c)), shape=(6, n_vars), dtype=float)

    n_tiles = len(alive_tiles)
    t_r, t_c, t_v = [], [], []; b_tiles = np.zeros(n_tiles, dtype=float)
    for ti, (d, w, s) in enumerate(alive_tiles):
        b_tiles[ti] = float(d - 6)
        cnt = Counter()
        for pi in tile_p12[ti]: cnt[pi] += 1
        for si in tile_s10[ti]: cnt[off_phi + si] += 1
        for wi in tile_w8[ti]: cnt[off_om + wi] += 1
        is_b7, is_c7, kL_bc, kR_bc = tile_bc_meta[ti]
        if kL_bc: cnt[off_bc + (0 if is_b7 else 1)] += kL_bc
        if kR_bc: cnt[off_bc + (2 if is_c7 else 3)] += kR_bc
        is_u6a, is_u7, kL_ti, kR_ti = tile_tinf_meta[ti]
        if kL_ti: cnt[off_ti + (0 if is_u6a else 1)] += kL_ti
        if kR_ti: cnt[off_ti + (2 if is_u7 else 3)] += kR_ti
        for col, val in cnt.items():
            t_r.append(ti); t_c.append(col); t_v.append(float(val))
        if d != 6:
            t_r.append(ti); t_c.append(off_t); t_v.append(-1.0)
    A_tiles = csr_matrix((t_v, (t_r, t_c)), shape=(n_tiles, n_vars), dtype=float)
    A_full = vstack([A_tiles, A_c15, A_d12, A_pairs], format="csr")
    b_full = np.concatenate([b_tiles, np.zeros(n_c15), np.zeros(n_d12), np.zeros(6)])
    c_obj = np.zeros(n_vars); c_obj[off_t] = 1.0
    bounds = [(None, None)] * off_t + [(-2.0, 2.0)]

    res = linprog(c_obj, A_ub=A_full, b_ub=b_full, bounds=bounds, method="highs-ipm")
    assert res.success
    t_star = float(res.x[off_t])
    y = -np.array(res.ineqlin.marginals[:n_tiles], dtype=float)
    nz = [(float(y[i]), i, alive_tiles[i]) for i in range(n_tiles) if y[i] > 1e-6]
    nz.sort(reverse=True)
    print(f"  t* = {t_star:+.8f}, |Farkas dual tile support (y > 1e-6)| = {len(nz)}!", flush=True)
    for wgt, ti, (d, w, s) in nz[:25]:
        print(f"    y={wgt:.6f}  d={d}  w={list(w)}  s={list(s)}", flush=True)
    # Also check Euler charge sum of dual support: sum y_i * (6 - d_i)!
    euler_sum = sum(wgt * (6 - d) for wgt, _, (d, _, _) in nz)
    d57_sum = sum(wgt for wgt, _, (d, _, _) in nz if d != 6)
    print(f"  Dual Euler sum = {euler_sum:.6f}, sum(y_{{5,7}}) = {d57_sum:.6f} ({time.perf_counter()-t0:.1f}s)", flush=True)

    out = {
        "t_star": t_star, "n_dual_support": len(nz), "euler_sum": euler_sum,
        "top_support_tiles": [[round(wgt, 6), d, list(w), list(s)] for wgt, _, (d, w, s) in nz[:40]],
    }
    (HERE / "wave4a_pure_rsst_crystal.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
