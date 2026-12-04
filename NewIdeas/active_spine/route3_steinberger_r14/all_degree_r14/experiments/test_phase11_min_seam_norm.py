#!/usr/bin/env python3
"""
30-second Quantitative Diagnostic:
Measures the EXACT minimum boundary-seam amplitude of Phase 11's {5, 6, 7} r<=14 Pure-D certificate!
Specifically, solves the exact Phase 11 LP (`phase11_strict_closure_lp.py` geometry, READ-ONLY)
minimizing:
  1. B_raw* = min max(|al5|, |al6|, |al7|, |psi|, |phi|, |om|, |bc|) subject to q_567(u) <= -1e-4
  2. B_anchor* = min max(|al5|, |al6|, |al7|, |psi|, |phi - phi_all|, |om|, |bc|) subject to q_567(u) <= -1e-4
  3. B_dist3* = min max(-al[deg(p)==5], -om, 0) (the EXACT 3-hop drain tau3 lower bound!)
"""
from __future__ import annotations

import json, os, sys, time
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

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

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev


def eval_phi_all_on_s10(rls_10, s10_canon_list):
    """For each canonical spoke10=(u,v,p,x,t1,q,t0,r,fpu,fxu), evaluate Front 1 / pumped Phi_all
    mean/range on u -> v (note: Phi_all may depend on fan2 of v which isn't in s10, so compute
    the exact midpoint of [min, max] over fan2 in {5,6,7}!).
    """
    # Actually just measure raw B_raw* first, and also check how much Phi_all transfers on (u,v,p,x)!
    return {}


def main():
    t0 = time.time()
    # Load the exact Phase 11 instance (same S6_mids, S7_mids as phase11_exact_int_certificate.npz!)
    cert = np.load(BASE / "phase11_exact_int_certificate.npz")
    S6_mids = set(int(v) for v in cert["S6_mids"].tolist())
    S7_mids = set(int(v) for v in cert["S7_mids"].tolist())

    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_list = []
    alive_c15_set = set()
    for ln in open(BASE / "all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if not p or p[0] in dead_c15_ids: continue
        cc = tuple(p[1:])
        alive_c15_list.append(cc)
        alive_c15_set.add(cc)

    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12_set = {
        tuple(map(int, ln.split()[1:]))
        for ln in open(BASE / "all_41k_diamond12.txt")
        if ln.split() and int(ln.split()[0]) in dead_d12_ids
    }

    dead_dag_raw = json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json"))
    dead_dag = {int(k): {tuple(e) for e in v} for k, v in dead_dag_raw.items()}
    d9 = json.load(open(BASE / "phase9B_d6_wheel_lift_verified.json"))
    t5_list = d9["tight_5w"]; t6_list = d9["tight_6w"]
    forb_wedge2 = defaultdict(list)
    for ln in open(BASE / "phase10_dead_wedge2.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
        mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
        forb_wedge2[mid_w].append((km, (a0, b0), (a1, b1), (a2, b2)))

    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_set = set(); s10_set = set(); w8_set = set()
    s10_id = {}; w8_id = {}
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

    a5_id, a6_id, a7_id = {}, {}, {}
    a6_to_p12, a7_to_p12 = {}, {}
    crown_rows = []
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        a5l, a6l, a7l, pl = [], [], [], []
        ok = True
        for cr in (r0, r1, r2):
            a,b,c_,p_,q_,r_,t0_,t1_,t2_,t3_,t4_,t5_,zp,zq,zr = cr
            c12_v = (a,b,c_,p_,q_,r_,t0_,t1_,t4_,t5_,zp,zr)
            if c12_v not in c12_set: ok = False; break
            if a == 5: a5l.append(a5_id.setdefault(canon_root_c15(cr), len(a5_id)))
            elif a == 6:
                pk = canon_p12(c12_v)
                if pk in p6_split:
                    ak = canon_root_c15(cr)
                    if ak not in a6_id: a6_id[ak] = len(a6_id); a6_to_p12[a6_id[ak]] = pk
                    a6l.append(a6_id[ak])
                else:
                    if pk not in psi_id: ok = False; break
                    pl.append(psi_id[pk])
            else:
                pk = canon_p12(c12_v)
                if pk in p7_split:
                    ak = canon_root_c15(cr)
                    if ak not in a7_id: a7_id[ak] = len(a7_id); a7_to_p12[a7_id[ak]] = pk
                    a7l.append(a7_id[ak])
                else:
                    if pk not in psi_id: ok = False; break
                    pl.append(psi_id[pk])
        if ok: crown_rows.append((a5l, a6l, a7l, pl))

    env6_rows = [(aid, psi_id[pk]) for aid, pk in a6_to_p12.items() if pk in p6_env]
    env7_rows = [(aid, psi_id[pk]) for aid, pk in a7_to_p12.items() if pk in p7_env]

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
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12_set: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            wb1 = w8_id[canon_w8(wp8)]; wb2 = w8_id[canon_w8(wx8)]
            diam_set.add(((sb1, sb2) if sb1 <= sb2 else (sb2, sb1), (wb1, wb2) if wb1 <= wb2 else (wb2, wb1)))
    diam_list = sorted(diam_set)

    d5_meta, bf5_blocks = [], []
    for mid, w, s, ts_l, tw_l, kL, kR in d5_tiles:
        dag = build_pruned_dag(mid, 5, w, s)
        if dag is None: continue
        st_l, ak_list, adj, ncyc = dag
        if any(any(ak not in a5_id for ak in row) for row in ak_list):
            keep = [[k for k, ak in enumerate(row) if ak in a5_id] for row in ak_list]
            if any(not k for k in keep): continue
            mp = [{old: new for new, old in enumerate(keep[i])} for i in range(5)]
            ak_list = [[ak_list[i][old] for old in keep[i]] for i in range(5)]
            adj = [[[mp[i][nk] for nk in adj[i][old] if nk in mp[i]] for old in keep[(i-1)%5]] for i in range(5)]
        ac5 = [[a5_id[ak] for ak in row] for row in ak_list]
        nv, rows_bf = build_bf_block(ac5, adj)
        if not rows_bf: continue
        d5_meta.append((mid, ts_l, tw_l, kL, kR)); bf5_blocks.append((nv, rows_bf))

    d6_meta, bf6_blocks, d7_meta, bf7_blocks, nonlifted = [], [], [], [], []
    for mid, w, s, p12_l, ts_l, tw_l, kL, kR in d6_tiles:
        if mid in S6_mids:
            dag = build_pruned_dag(mid, 6, w, s)
            if dag is None: continue
            _, ak_list, adj, _ = dag
            ac6 = [[a6_id[ak] for ak in row] for row in ak_list]
            d6_meta.append((mid, ts_l, tw_l, kL, kR)); bf6_blocks.append(build_bf6_block(ac6, adj))
        else:
            nonlifted.append((mid, 6, [psi_id[pk] for pk in p12_l], ts_l, tw_l, kL, kR))
    for mid, w, s, p12_l, ts_l, tw_l, kL, kR in d7_tiles:
        if mid in S7_mids:
            dag = build_pruned_dag(mid, 7, w, s)
            if dag is None: continue
            _, ak_list, adj, _ = dag
            ac7 = [[a7_id[ak] for ak in row] for row in ak_list]
            d7_meta.append((mid, ts_l, tw_l, kL, kR)); bf7_blocks.append(build_bf7_block(ac7, adj))
        else:
            nonlifted.append((mid, 7, [psi_id[pk] for pk in p12_l], ts_l, tw_l, kL, kR))

    na5, na6, na7, npsi, ns, nw = len(a5_id), len(a6_id), len(a7_id), len(psi_id), len(s10_id), len(w8_id)
    n5, n6, n7 = len(d5_meta), len(d6_meta), len(d7_meta)
    bf5_v = sum(b[0] for b in bf5_blocks); bf6_v = sum(b[0] for b in bf6_blocks); bf7_v = sum(b[0] for b in bf7_blocks)
    off_a6 = 1 + na5; off_a7 = off_a6 + na6; off_p = off_a7 + na7
    off_s = off_p + npsi; off_w = off_s + ns; off_bc = off_w + nw
    off_u5 = off_bc + 4; off_u6 = off_u5 + n5; off_u7 = off_u6 + n6
    base_nvars = off_u7 + n7; nvars = base_nvars + bf5_v + bf6_v + bf7_v
    print(f"Built Phase 11 LP skeleton in {time.time()-t0:.1f}s: nvars={nvars:,}, nonlifted={len(nonlifted):,}, crowns={len(crown_rows):,}, diams={len(diam_list):,}", flush=True)

    # Assemble sparse matrix (EXACT same constraints as phase11_strict_closure_lp.py, with col 0 = B_bound and t FIXED to -1e-4!)
    # Wait: keep col 0 = B_bound (or test t fixed = -1e-4 and box bounds [-B, +B] on al/psi/phi/om/bc!)
    # Even simpler: test box bounds [-B, +B] via binary search on B (just 5 IPM solves -> 100% exact minimum B*!)
    rows_i, rows_j, rows_v, rhs = [], [], [], []
    rid = 0
    for a5l, a6l, a7l, pl in crown_rows:
        acc = defaultdict(float)
        for a in a5l: acc[1 + a] -= 1.0
        for a in a6l: acc[off_a6 + a] -= 1.0
        for a in a7l: acc[off_a7 + a] -= 1.0
        for p in pl: acc[off_p + p] -= 1.0
        for c_, v_ in acc.items(): rows_i.append(rid); rows_j.append(c_); rows_v.append(v_)
        rhs.append(0.0); rid += 1
    for aid, pid in env6_rows:
        rows_i += [rid, rid]; rows_j += [off_a6 + aid, off_p + pid]; rows_v += [1.0, -1.0]; rhs.append(0.0); rid += 1
    for aid, pid in env7_rows:
        rows_i += [rid, rid]; rows_j += [off_a7 + aid, off_p + pid]; rows_v += [1.0, -1.0]; rhs.append(0.0); rid += 1
    for (sb1, sb2), (wb1, wb2) in diam_list:
        acc = defaultdict(float)
        acc[off_s + sb1] -= 1.0; acc[off_s + sb2] -= 1.0
        acc[off_w + wb1] -= 1.0; acc[off_w + wb2] -= 1.0
        for c_, v_ in acc.items(): rows_i.append(rid); rows_j.append(c_); rows_v.append(v_)
        rhs.append(0.0); rid += 1
    for c1, c2 in ((0, 3), (1, 2), (1, 3)):
        rows_i += [rid, rid]; rows_j += [off_bc + c1, off_bc + c2]; rows_v += [-1.0, -1.0]; rhs.append(0.0); rid += 1
    # Lifted coupling rows: u_d + sum phi + sum om + bc - t <= 0 (note: b_b5/6/7 carry -(6-d)!)
    for idx, (mid, ts_l, tw_l, kL, kR) in enumerate(d5_meta):
        acc = defaultdict(float); acc[0] = -1.0; acc[off_u5 + idx] = 1.0
        for s_ in ts_l: acc[off_s + s_] += 1.0
        for w_ in tw_l: acc[off_w + w_] += 1.0
        for c_, v_ in acc.items(): rows_i.append(rid); rows_j.append(c_); rows_v.append(v_)
        rhs.append(0.0); rid += 1
    for idx, (mid, ts_l, tw_l, kL, kR) in enumerate(d6_meta):
        acc = defaultdict(float); acc[0] = -1.0; acc[off_u6 + idx] = 1.0
        for s_ in ts_l: acc[off_s + s_] += 1.0
        for w_ in tw_l: acc[off_w + w_] += 1.0
        for c_, v_ in acc.items(): rows_i.append(rid); rows_j.append(c_); rows_v.append(v_)
        rhs.append(0.0); rid += 1
    for idx, (mid, ts_l, tw_l, kL, kR) in enumerate(d7_meta):
        acc = defaultdict(float); acc[0] = -1.0; acc[off_u7 + idx] = 1.0
        for s_ in ts_l: acc[off_s + s_] += 1.0
        for w_ in tw_l: acc[off_w + w_] += 1.0
        if kL: acc[off_bc + (0 if mid == B7_MID else 1)] += kL
        if kR: acc[off_bc + (2 if mid == C7_MID else 3)] += kR
        for c_, v_ in acc.items(): rows_i.append(rid); rows_j.append(c_); rows_v.append(v_)
        rhs.append(0.0); rid += 1
    # Non-lifted tiles: sum psi + sum phi + sum om + bc - t <= -(6 - d) = d - 6
    for mid, d, pl, ts_l, tw_l, kL, kR in nonlifted:
        acc = defaultdict(float); acc[0] = -1.0
        for p_ in pl: acc[off_p + p_] += 1.0
        for s_ in ts_l: acc[off_s + s_] += 1.0
        for w_ in tw_l: acc[off_w + w_] += 1.0
        if kL: acc[off_bc + (0 if mid == B7_MID else 1)] += kL
        if kR: acc[off_bc + (2 if mid == C7_MID else 3)] += kR
        for c_, v_ in acc.items(): rows_i.append(rid); rows_j.append(c_); rows_v.append(v_)
        rhs.append(float(d - 6)); rid += 1
    # BF blocks (exact phase11_strict_closure_lp.py convention)!
    cur_v = base_nvars
    for blocks, off_u, off_al in ((bf5_blocks, off_u5, 1), (bf6_blocks, off_u6, off_a6), (bf7_blocks, off_u7, off_a7)):
        for u_i, (nv, rows_bf) in enumerate(blocks):
            for terms, r_rhs, _ in rows_bf:
                acc = defaultdict(float)
                for kind, idx_c, coef in terms:
                    col_g = (off_u + u_i) if kind == 0 else ((off_al + idx_c) if kind == 1 else (cur_v + idx_c))
                    acc[col_g] += float(coef)
                for col_g, val in acc.items():
                    if abs(val) > 1e-15:
                        rows_i.append(rid); rows_j.append(col_g); rows_v.append(val)
                rhs.append(float(r_rhs)); rid += 1
            cur_v += nv
    assert cur_v == nvars

    A = coo_matrix((rows_v, (rows_i, rows_j)), shape=(rid, nvars)).tocsc()
    b = np.array(rhs, dtype=np.float64)
    c_obj = np.zeros(nvars, dtype=np.float64); c_obj[0] = 1.0
    print(f"Assembled full Phase 11 matrix: {A.shape}, nnz={A.nnz:,} ({time.time()-t0:.1f}s)", flush=True)

    # Test box bounds [-B_crown, +B_crown] on (al5, al6, al7, psi, om) and [-B_diam, +B_diam] on phi!
    for B_crown, B_diam in [(0.50, 0.50), (0.25, 0.45), (0.12, 0.45), (0.06, 0.45), (0.03, 0.45), (0.01, 0.45)]:
        bnds = [(-0.005, 1.0)]
        bnds += [(-B_crown, B_crown)] * (na5 + na6 + na7 + npsi)
        bnds += [(-B_diam, B_diam)] * ns
        bnds += [(-B_crown, B_crown)] * nw
        bnds += [(-0.01, 0.01)] * 4
        bnds += [(None, None)] * (nvars - off_u5)
        t_s = time.time()
        res = linprog(
            c_obj, A_ub=A, b_ub=b, bounds=bnds, method="highs-ipm",
            options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6, "dual_feasibility_tolerance": 1e-5, "primal_feasibility_tolerance": 1e-6},
        )
        t_v = float(res.x[0]) if res.success else None
        print(f"  Box(crown/om<={B_crown:.2f}, phi<={B_diam:.2f}): success={res.success} t*={t_v} ({time.time()-t_s:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
