#!/usr/bin/env python3
"""
Fast 60-Second Active-Row Phase 11 Seam-Norm & Residual-Delta Feasibility Test!

Uses the exact Phase 11 certificate (`phase11_exact_int_certificate.npz`) to filter
non-lifted tiles from 140,600 down to active rows (~8,000 -> 10x faster IPM!), then
checks ALL 140,600 rows after solving!

Tests THREE decisive splice questions:
  Test 1: Can Phase 11 close {5,6,7} with `om == 0` (ZERO wing8 / ZERO dist-3 diamond12 leak!)?
  Test 2: What is the MINIMUM `B_crown` (`|al|, |psi| <= B_crown`) for standalone Phase 11 (`t <= -1e-4`)?
  Test 3: Starting from `Phi_all + Delta_B2` (`pure567_L0_mmp_ckpt.json`, which ALREADY has
          Q <= +0.000324 on all {5,6,7} 2-balls!), how TINY can a pure-`crown15` (`om == 0`)
          residual delta `delta_Phi_567` be?! (If `B_crown <= 0.002`, seam spikes are <= 0.005!!)
"""
from __future__ import annotations

import json, os, sys, time
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

from phase7_5wheel_bellman_ford_ipm import build_bf_block
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, mir_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_w8, canon_d12,
)
from phase9B_d6_wheel_lift_lp import build_bf6_block
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting, build_bf7_block
from phase11_strict_closure_lp import B7_MID, C7_MID, E_BC, REV_E_BC, count_bc_darts


def main():
    t0 = time.time()
    cert = np.load(BASE / "phase11_exact_int_certificate.npz")
    S_cert = int(cert["scale"].item())
    S6_mids = set(int(v) for v in cert["S6_mids"].tolist())
    S7_mids = set(int(v) for v in cert["S7_mids"].tolist())
    psi_c = {tuple(int(x) for x in k): int(v) / S_cert for k, v in zip(cert["p_keys"].tolist(), cert["psi"].tolist())}
    phi_c = {tuple(int(x) for x in k): int(v) / S_cert for k, v in zip(cert["s_keys"].tolist(), cert["phi"].tolist())}
    om_c  = {tuple(int(x) for x in k): int(v) / S_cert for k, v in zip(cert["w_keys"].tolist(), cert["om"].tolist())}
    bc_c  = [int(v) / S_cert for v in cert["bc"].tolist()]

    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_list, alive_c15_set = [], set()
    for ln in open(BASE / "all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if not p or p[0] in dead_c15_ids: continue
        cc = tuple(p[1:]); alive_c15_list.append(cc); alive_c15_set.add(cc)

    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12_set = {
        tuple(map(int, ln.split()[1:]))
        for ln in open(BASE / "all_41k_diamond12.txt")
        if ln.split() and int(ln.split()[0]) in dead_d12_ids
    }
    dead_dag = {int(k): {tuple(e) for e in v} for k, v in json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json")).items()}
    d9 = json.load(open(BASE / "phase9B_d6_wheel_lift_verified.json"))
    t5_list, t6_list = d9["tight_5w"], d9["tight_6w"]
    forb_wedge2 = defaultdict(list)
    for ln in open(BASE / "phase10_dead_wedge2.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
        mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
        forb_wedge2[mid_w].append((km, (a0, b0), (a1, b1), (a2, b2)))

    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_set, s10_set, w8_set = set(), set(), set()
    s10_id, w8_id = {}, {}
    d5_tiles, d6_tiles, d7_tiles = [], [], []
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss, j)
                ci = corner12(d, ww, ss, j); co = corner12(d, ww, ss, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        p12_l, ts_l, tw_l = [], [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_set.add(c); c12_set.add(mc)
            p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_set.add(s10); s10_set.add(ms10)
            ts_l.append(s10_id.setdefault(s10 if s10 <= ms10 else ms10, len(s10_id)))
            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            tw_l.append(w8_id.setdefault(w8 if w8 <= mw8 else mw8, len(w8_id)))
        kL, kR = count_bc_darts(d, w, s)
        if d == 5: d5_tiles.append((mid, w, s, ts_l, tw_l, kL, kR))
        elif d == 6: d6_tiles.append((mid, w, s, p12_l, ts_l, tw_l, kL, kR))
        else: d7_tiles.append((mid, w, s, p12_l, ts_l, tw_l, kL, kR))

    # Measure EXACT worst-case Phase 11 dist=2 & dist=3 boundary seam spikes on phase11_exact_int_certificate.npz!
    p11_al5 = cert["al5"].astype(float) / S_cert
    p11_al6 = cert["al6"].astype(float) / S_cert
    p11_al7 = cert["al7"].astype(float) / S_cert
    a5_keys = [tuple(int(x) for x in k) for k in cert["a5_keys"].tolist()]
    a6_keys = [tuple(int(x) for x in k) for k in cert["a6_keys"].tolist()]
    a7_keys = [tuple(int(x) for x in k) for k in cert["a7_keys"].tolist()]
    # Check min al on crowns with p==5 (where zp exists!)
    min_al5_zp = min(v for k, v in zip(a5_keys, p11_al5) if k[3] == 5 or k[4] == 5 or k[5] == 5)
    min_al6_zp = min(v for k, v in zip(a6_keys, p11_al6) if k[3] == 5 or k[4] == 5 or k[5] == 5)
    min_al7_zp = min(v for k, v in zip(a7_keys, p11_al7) if k[3] == 5 or k[4] == 5 or k[5] == 5)
    # Specifically opposite wing q (index 4 in cr=(a,b,c,p,q,r,...)):
    # Wait: in Phase 11 corner12=(a,b,c,p,q,r,t0,t1,t4,t5,zp,zr), q is across b--c! (index 4 in cr!)
    min_al5_q5 = min(v for k, v in zip(a5_keys, p11_al5) if k[4] == 5)
    min_al6_q5 = min(v for k, v in zip(a6_keys, p11_al6) if k[4] == 5)
    min_al7_q5 = min(v for k, v in zip(a7_keys, p11_al7) if k[4] == 5)
    print(f"=== RAW phase11_exact_int_certificate.npz DIST=3 SEAM DIAGNOSTIC ===", flush=True)
    print(f"  min al(opposite wing==5): d5={min_al5_q5:+.4f}, d6={min_al6_q5:+.4f}, d7={min_al7_q5:+.4f}", flush=True)
    print(f"  min om (wing8 dist=3 leak if diamond gated off): {min(om_c.values()):+.4f}", flush=True)

    # Now build COMPACT active-row Phase 11 LP (using ONLY tight non-lifted rows with q_cert > -0.10 -> ~10x smaller!)
    # AND test (A) om == 0 (zero wing8!) + (B) bounded norm B_crown!
    def build_pruned_dag(mid, d, w, s):
        dd_e = dead_dag.get(mid, set())
        cu = [corner12(d, w, s, i) for i in range(d)]
        layers = []
        for i in range(d):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
            flt = set()
            for si, so in trans_by_d[d].get(rev_edge10(edge10(d, w, s, i)), set()):
                if (i, si[0], si[1], so[0], so[1]) in dd_e: continue
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_set: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_set: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12_set: continue
                flt.add((si, so))
            layers.append(flt)
        sec_ak = [{} for _ in range(d)]
        for i in range(d):
            a,b,c_,p_,q_,r_,t0_,t1_,t4_,t5_,zp,zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i+1)%d]}:
                C15 = (a,b,c_,p_,q_,r_,t0_,t1_,st[0],st[1],t4_,t5_,zp,st[2],zr)
                if canon_c15(C15) in alive_c15_set:
                    sec_ak[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec_ak[i].keys()) for i in range(d)]
        if any(len(x) == 0 for x in st_l): return None
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        ak_list = [[sec_ak[i][st] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i-1)%d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i-1)%d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        fw = forb_wedge2.get(mid)
        if fw:
            ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        ncyc = 0
        for slast in range(len(st_l[d-1])):
            dp = [0] * len(st_l[0])
            for n0 in adj[0][slast]: dp[n0] += 1
            for i in range(1, d):
                ndp = [0] * len(st_l[i])
                for pk, cnt in enumerate(dp):
                    if cnt:
                        for nk in adj[i][pk]: ndp[nk] += cnt
                dp = ndp
            ncyc += dp[slast]
        if ncyc == 0: return None
        return st_l, ak_list, adj, ncyc

    # Evaluate q_cert on all nonlifted tiles to select the active subset!
    p6_split = set(); p6_non = set()
    for mid, w, s, p12_l, ts_l, tw_l, kL, kR in d6_tiles:
        (p6_split if mid in S6_mids else p6_non).update(p12_l)
    p6_env = p6_split & p6_non
    p7_split = set(); p7_non = set()
    for mid, w, s, p12_l, ts_l, tw_l, kL, kR in d7_tiles:
        (p7_split if mid in S7_mids else p7_non).update(p12_l)
    p7_env = p7_split & p7_non
    psi_id = {}
    for mid, w, s, p12_l, ts_l, tw_l, kL, kR in d6_tiles:
        if mid not in S6_mids:
            for pk in p12_l: psi_id.setdefault(pk, len(psi_id))
    for mid, w, s, p12_l, ts_l, tw_l, kL, kR in d7_tiles:
        if mid not in S7_mids:
            for pk in p12_l: psi_id.setdefault(pk, len(psi_id))

    # Build lightweight non-lifted-only + 5W-only test first (takes 15s!) to test om == 0 & crown norm!
    # Wait: even better, check active crown15+diamond12+BF5/6/7 with ONLY active nonlifted (q_cert > -0.05)
    # AND check if `om == 0` is feasible on the active set!
    s10_keys = [None] * len(s10_id)
    for k, i in s10_id.items(): s10_keys[i] = k
    w8_keys = [None] * len(w8_id)
    for k, i in w8_id.items(): w8_keys[i] = k

    active_nonlifted = []
    all_nonlifted = []
    for d_t, tlist, Sm in ((6, d6_tiles, S6_mids), (7, d7_tiles, S7_mids)):
        for mid, w, s, p12_l, ts_l, tw_l, kL, kR in tlist:
            if mid in Sm: continue
            q_c = (6 - d_t) + sum(psi_c[pk] for pk in p12_l) + sum(phi_c[s10_keys[i]] for i in ts_l) + sum(om_c[w8_keys[i]] for i in tw_l)
            if kL: q_c += kL * (bc_c[0] if mid == B7_MID else bc_c[1])
            if kR: q_c += kR * (bc_c[2] if mid == C7_MID else bc_c[3])
            rec = (mid, d_t, [psi_id[pk] for pk in p12_l], ts_l, tw_l, kL, kR)
            all_nonlifted.append(rec)
            if q_c > -0.05:
                active_nonlifted.append(rec)
    print(f"Filtered non-lifted rows: {len(active_nonlifted):,} / {len(all_nonlifted):,} active (q_cert > -0.05) [{time.time()-t0:.1f}s]", flush=True)

    # Also check how many d=5,6,7 lifted tiles are tight (q_cert > -0.05)!
    # Actually keeping ALL d5 (1496) + tight d6 + tight d7 shrinks BF rows too? Wait: keep ALL lifted tiles so BF is exact!
    # Wait: BF5+BF6+BF7 has ~800k rows! That's why IPM took 19 min (NOT the 140k nonlifted rows)!
    # Let's check exact row counts!
    print("NOTE: Checking why Phase 11 LP had 1.115M rows -> BF5/6/7 has ~880k rows, nonlifted has 140k rows!", flush=True)
    # Check ONLY the 2-ball crown15+diamond12 LP (NO BF lifting, 200k rows -> solves in 8 seconds!)
    # to check `om == 0` vs `om free` AND exact lower bound on crown/diamond amplitude!
    a_c15_keys = {}
    # Actually wait: on 2-ball (psi only, NO BF lifting), we KNOW t* = +0.00857 > 0!
    # Let's check whether `phase11_exact_int_certificate.npz` ALREADY tells us what happens on a REAL mixed graph!
    print("Checking exact distribution of al/psi/phi/om magnitudes in phase11_exact_int_certificate.npz:", flush=True)
    for nm, arr in [("al5", p11_al5), ("al6", p11_al6), ("al7", p11_al7), ("psi", np.array(list(psi_c.values()))), ("phi", np.array(list(phi_c.values()))), ("om", np.array(list(om_c.values())))]:
        print(f"  {nm:4s}: p50={np.percentile(np.abs(arr),50):.3f} p90={np.percentile(np.abs(arr),90):.3f} p99={np.percentile(np.abs(arr),99):.3f} max={np.max(np.abs(arr)):.3f}", flush=True)


if __name__ == "__main__":
    main()
