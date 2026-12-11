#!/usr/bin/env python3
"""
Guaranteed-Feasible Shifted-Seam `dist == 2`-Sound Clamped-`I` LP (`t = -0.0002`, zero dense columns!):
Tests exact simultaneous seam matching on ALL 147,663 clamped `I`-tiles (`U_144k U U_reopened(7)`):
  - Shared clamping-invariant edge baseline `phi_BI`:
      `phi_rsst8` shifted by `d57` on `5 -> 7` and `d67` on `6 -> 7`!
  - Per-pair seam edge tolerances `B_E[u_B, v_I]` (from task-2479):
      (5<-5): 0.02, (5<-6): 0.07, (5<-7): 0.01,
      (6<-5): 0.03, (6<-6): 0.07, (6<-7): 0.03,
      (7<-5): b75,  (7<-6): b76,  (7<-7): 0.11.
  - Hard face bounds: `a56_7` (`al(5;7,*) >= 0`, `al(6;7,*) >= 0`), all other corners `>= -0.10`.
  - Soft face targets: `B_F56_target` (default 0.06) on `7 not in {b,c}`, `B_F7a7_target` (default 0.08) on `a=7, 7 in {b,c}`.
  - Objective: minimizes `10.0 * sum(xi_edge) + 5.0 * sum(eta56) + 2.0 * sum(eta7a7) + 1e-4 * sum(tau)`.
  - ALWAYS saves `experiments/clamped_I_shifted_seam_diag.npz` + prints exact residual summary!
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

sys.path.insert(0, str(BASE))
sys.path.insert(0, str(F1))
sys.path.insert(0, str(EXP))

from phase4_stepB_crown15_lp import canon_c12
from phase7_5wheel_bellman_ford_ipm import build_bf_block
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_d12,
)
from phase9B_d6_wheel_lift_lp import build_bf6_block
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting, build_bf7_block
from phase11_strict_closure_lp import B7_MID, C7_MID, count_bc_darts
import solve_signed_b2_r14_lp as lp
from solve_clamped_I_fixed_t_seam import phi_rsst8, canon_w, canon_ws


def main():
    t0 = time.time()
    D57 = float(sys.argv[1]) if len(sys.argv) > 1 else 0.15
    D67 = float(sys.argv[2]) if len(sys.argv) > 2 else 0.20
    B75 = float(sys.argv[3]) if len(sys.argv) > 3 else 0.10
    B76 = float(sys.argv[4]) if len(sys.argv) > 4 else 0.05
    BF56_TGT = float(sys.argv[5]) if len(sys.argv) > 5 else 0.06
    BF7A_TGT = float(sys.argv[6]) if len(sys.argv) > 6 else 0.08
    T_TARGET = float(sys.argv[7]) if len(sys.argv) > 7 else -0.0002

    BE_PAIR = {
        (5, 5): 0.02, (5, 6): 0.07, (5, 7): 0.01,
        (6, 5): 0.03, (6, 6): 0.07, (6, 7): 0.03,
        (7, 5): B75,  (7, 6): B76,  (7, 7): 0.11,
    }
    print(f"=== SHIFTED-SEAM dist==2 CLAMPED-I LP: d57={D57}, d67={D67}, b75={B75}, b76={B76}, BF56_tgt={BF56_TGT}, BF7a_tgt={BF7A_TGT}, t={T_TARGET} ===", flush=True)

    def phi_BI(sk):
        v, u = int(sk[0]), int(sk[1])
        val = phi_rsst8(sk)
        # d57 > 0 means 5 sends +d57 more to 7 -> phi_BI(5 -> 7) decreases by d57, phi_BI(7 -> 5) increases by d57!
        if v == 5 and u == 7: val -= D57
        elif v == 7 and u == 5: val += D57
        elif v == 6 and u == 7: val -= D67
        elif v == 7 and u == 6: val += D67
        return val

    cert_om0 = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S6_orig = set(int(v) for v in cert_om0["S6_mids"].tolist())
    S7_orig = set(int(v) for v in cert_om0["S7_mids"].tolist())

    alive_567 = set()
    alive_tiles_raw = []
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        cw, cs = canon_ws(w, s); alive_567.add((d, cw, cs))
        alive_tiles_raw.append((mid, d, w, s))

    words = sorted({(d, canon_w(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = lp.query_matcher_stage(OUT / "unified_pured_r14_bank_alldeg.txt",
                                   [(i, d, list(w), [100 + k for k in range(d)]) for i, (d, w) in enumerate(words)], -1, 2)
    word_cl = {i: sorted({tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(i, [])}, key=len) for i in range(len(words))}

    reop_tiles = []
    for i, (d, w) in enumerate(words):
        cl = word_cl[i]; wm = (w[0],) + w[1:][::-1]
        ops = [(m, r) for m, ww in ((False, w), (True, wm)) for r in range(d) if ww[r:] + ww[:r] == w]
        seen = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            sm = s[::-1]; cs = min((sm if m else s)[r:] + (sm if m else s)[:r] for m, r in ops)
            if cs in seen: continue
            seen.add(cs)
            cw2, cs2 = canon_ws(w, cs)
            if (d, cw2, cs2) in alive_567 or 7 not in cs: continue
            s9 = tuple(9 if x == 7 else x for x in cs)
            if not any(all(s9[idx] == g for idx, g in c) for c in cl):
                pos55 = [j for j in range(d) if cs[j] == 7 and w[j] == 5 and w[(j + 1) % d] == 5]
                mk55 = len(pos55)
                for k in range(len(pos55)):
                    found = False
                    for comb in itertools.combinations(pos55, k):
                        comb_s = set(comb)
                        st = tuple(9 if (cs[j] == 7 and (j in comb_s or j not in pos55)) else cs[j] for j in range(d))
                        if not any(all(st[idx] == g for idx, g in c) for c in cl):
                            found = True; break
                    if found: mk55 = k; break
                reop_tiles.append((d, w, cs, mk55))

    dead_c12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}
    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}

    reop_dag = defaultdict(set)
    for ln in open(EXP / "reopened_dist2_dag_5344.txt"):
        p = list(map(int, ln.split()))
        if p: reop_dag[p[0]].add((p[1], p[2], p[3], p[4], p[5]))
    reop_w = defaultdict(set)
    for ln in open(EXP / "reopened_dist2_wedge2_5344.txt"):
        p = list(map(int, ln.split()))
        if p: reop_w[p[0]].add((p[1], (p[2], p[3]), (p[4], p[5]), (p[6], p[7])))

    dead_dag_raw = {int(k): {tuple(e) for e in v} for k, v in json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json")).items()}
    dead_dag = {mid: es - reop_dag[mid] for mid, es in dead_dag_raw.items()}
    d9 = json.load(open(BASE / "phase9B_d6_wheel_lift_verified.json"))
    t5_list, t6_list = d9["tight_5w"], d9["tight_6w"]
    forb_wedge2 = defaultdict(list)
    for ln in open(BASE / "phase10_dead_wedge2.txt"):
        p = list(map(int, ln.split()))
        if not p: continue
        wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
        mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
        item = (km, (a0, b0), (a1, b1), (a2, b2))
        if item not in reop_w[mid_w]:
            forb_wedge2[mid_w].append(item)

    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_ext = set(); s10_ext = set(); s10_id = {}; w8_ext = set()
    d5_tiles, d6_tiles, d7_tiles, reop_parsed = [], [], [], []
    for mid, d, w, s in alive_tiles_raw:
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        p12_l, ts_l = [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc); p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_ext.add(s10); s10_ext.add(ms10)
            ts_l.append(s10_id.setdefault(s10 if s10 <= ms10 else ms10, len(s10_id)))
            w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))
        kL, kR = count_bc_darts(d, w, s)
        if d == 5: d5_tiles.append((mid, w, s, ts_l, kL, kR))
        elif d == 6: d6_tiles.append((mid, w, s, p12_l, ts_l, kL, kR))
        else: d7_tiles.append((mid, w, s, p12_l, ts_l, kL, kR))

    for idx_r, (d, w, s, mk55) in enumerate(reop_tiles):
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        p12_l, ts_l = [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc); p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_ext.add(s10); s10_ext.add(ms10)
            ts_l.append(s10_id.setdefault(s10 if s10 <= ms10 else ms10, len(s10_id)))
            w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))
        kL, kR = count_bc_darts(d, w, s)
        reop_parsed.append((idx_r, d, w, s, p12_l, ts_l, kL, kR, mk55))

    by_c1 = defaultdict(list)
    for c1 in c12_ext:
        b, c_, a, q, r, p_, t2, t3, t0_, t1, zq, zp = c1
        by_c1[(b, c_, a, q, r, p_, t0_, t1, zp)].append((t2, t3, zq))
    alive_c15_ext = set()
    for c0 in c12_ext:
        a, b, c_, p_, q, r, t0_, t1, t4, t5, zp, zr = c0
        for t2, t3, zq in by_c1.get((b, c_, a, q, r, p_, t0_, t1, zp), ()):
            c2 = (c_, a, b, r, p_, q, t4, t5, t2, t3, zr, zq)
            if c2 not in c12_ext: continue
            if canon_c12((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5)) in dead_c12: continue
            cc = canon_c15((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5, zp, zq, zr))
            if cc not in dead_c15: alive_c15_ext.add(cc)
    alive_c15_list = sorted(alive_c15_ext)

    def build_pruned_dag(mid, d, w, s):
        dd_e = dead_dag.get(mid, set())
        cu = [corner12(d, w, s, i) for i in range(d)]
        layers = []
        for i in range(d):
            u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
            flt = set()
            for si, so in trans_by_d[d].get(rev_edge10(edge10(d, w, s, i)), set()):
                if (i, si[0], si[1], so[0], so[1]) in dd_e: continue
                if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in w8_ext: continue
                if (x_, u_, v_, r, p_, q, fxu, so[1]) not in w8_ext: continue
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12: continue
                flt.add((si, so))
            layers.append(flt)
        sec_ak = [{} for _ in range(d)]
        for i in range(d):
            a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr = cu[i]
            for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i + 1) % d]}:
                C15 = (a, b, c_, p_, q_, r_, t0_, t1_, st[0], st[1], t4_, t5_, zp, st[2], zr)
                if canon_c15(C15) in alive_c15_ext:
                    sec_ak[i][st] = canon_root_c15(C15)
        st_l = [sorted(sec_ak[i].keys()) for i in range(d)]
        if any(len(x) == 0 for x in st_l): return None
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        ak_list = [[sec_ak[i][st] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i - 1) % d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i - 1) % d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None: adj[i][pi].append(ni)
        fw = forb_wedge2.get(mid)
        if fw: ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        return st_l, ak_list, adj

    p5_split, p5_non, p6_split, p6_non, p7_split, p7_non = set(), set(), set(), set(), set(), set()
    for mid, w, s, ts_l, kL, kR in d5_tiles:
        for i in range(5): p5_split.add(canon_p12(corner12(5, w, s, i)))
    d6_dags, d7_dags = {}, {}
    for mid, w, s, p12_l, ts_l, kL, kR in d6_tiles:
        if mid in S6_orig:
            dag = build_pruned_dag(mid, 6, w, s)
            if dag is not None: d6_dags[mid] = dag; p6_split.update(p12_l)
        else: p6_non.update(p12_l)
    for mid, w, s, p12_l, ts_l, kL, kR in d7_tiles:
        if mid in S7_orig:
            dag = build_pruned_dag(mid, 7, w, s)
            if dag is not None: d7_dags[mid] = dag; p7_split.update(p12_l)
        else: p7_non.update(p12_l)
    for idx_r, d, w, s, p12_l, ts_l, kL, kR, mk55 in reop_parsed:
        if d == 5: p5_non.update(p12_l)
        elif d == 6: p6_non.update(p12_l)
        else: p7_non.update(p12_l)

    psi_id = {pk: idx for idx, pk in enumerate(sorted(p5_non | p6_non | p7_non))}
    alpha5_id, alpha6_id, alpha7_id = {}, {}, {}
    a5_to_p12, a6_to_p12, a7_to_p12 = {}, {}, {}
    crown_rows = []
    for cc in alive_c15_list:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        a5l, a6l, a7l, pl = [], [], [], []
        ok = True
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            c12_v = (a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)
            if c12_v not in c12_ext: ok = False; break
            pk = canon_p12(c12_v)
            if a == 5:
                if pk in p5_split:
                    ak = canon_root_c15(cr)
                    aid = alpha5_id.setdefault(ak, len(alpha5_id)); a5_to_p12[aid] = pk; a5l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
            elif a == 6:
                if pk in p6_split:
                    ak = canon_root_c15(cr)
                    aid = alpha6_id.setdefault(ak, len(alpha6_id)); a6_to_p12[aid] = pk; a6l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
            else:
                if pk in p7_split:
                    ak = canon_root_c15(cr)
                    aid = alpha7_id.setdefault(ak, len(alpha7_id)); a7_to_p12[aid] = pk; a7l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
        if ok: crown_rows.append((a5l, a6l, a7l, pl))

    env5_rows = [(aid, psi_id[pk]) for aid, pk in a5_to_p12.items() if pk in (p5_split & p5_non)]
    env6_rows = [(aid, psi_id[pk]) for aid, pk in a6_to_p12.items() if pk in (p6_split & p6_non)]
    env7_rows = [(aid, psi_id[pk]) for aid, pk in a7_to_p12.items() if pk in (p7_split & p7_non)]

    by_e8 = defaultdict(list)
    for sv10 in s10_ext: by_e8[sv10[:8]].append((sv10[8], sv10[9]))
    diam_pairs = set()
    for su10 in s10_ext:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = s10_id[canon_s10(su10)]
        for fxv, fpv in by_e8.get(rev_e8, ()):
            if (p_, v_, u_, t1, x_, t0_, fpv, fpu) not in w8_ext: continue
            if (x_, u_, v_, r, p_, q, fxu, fxv) not in w8_ext: continue
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            diam_pairs.add((sb1, sb2) if sb1 <= sb2 else (sb2, sb1))
    diam_pairs = sorted(diam_pairs)

    d5_meta, bf5_blocks = [], []
    for mid, w, s, ts_l, kL, kR in d5_tiles:
        dag = build_pruned_dag(mid, 5, w, s)
        if dag is None: continue
        st_l, ak_list, adj = dag
        keep = [[k for k, ak in enumerate(row) if ak in alpha5_id] for row in ak_list]
        if any(not k for k in keep): continue
        mp = [{old: new for new, old in enumerate(keep[i])} for i in range(5)]
        ak_list = [[ak_list[i][old] for old in keep[i]] for i in range(5)]
        adj = [[[mp[i][nk] for nk in adj[i][old] if nk in mp[i]] for old in keep[(i - 1) % 5]] for i in range(5)]
        nv, rows_bf = build_bf_block([[alpha5_id[ak] for ak in row] for row in ak_list], adj)
        if not rows_bf: continue
        d5_meta.append((mid, ts_l, kL, kR)); bf5_blocks.append((nv, rows_bf))

    d6_meta, bf6_blocks, d7_meta, bf7_blocks, nonlifted = [], [], [], [], []
    for mid, w, s, p12_l, ts_l, kL, kR in d6_tiles:
        if mid in d6_dags:
            st_l, ak_list, adj = d6_dags[mid]
            d6_meta.append((mid, ts_l, kL, kR)); bf6_blocks.append(build_bf6_block([[alpha6_id[ak] for ak in row] for row in ak_list], adj))
        else: nonlifted.append((mid, 6, [psi_id[pk] for pk in p12_l], ts_l, kL, kR, 0))
    for mid, w, s, p12_l, ts_l, kL, kR in d7_tiles:
        if mid in d7_dags:
            st_l, ak_list, adj = d7_dags[mid]
            d7_meta.append((mid, ts_l, kL, kR)); bf7_blocks.append(build_bf7_block([[alpha7_id[ak] for ak in row] for row in ak_list], adj))
        else: nonlifted.append((mid, 7, [psi_id[pk] for pk in p12_l], ts_l, kL, kR, 0))
    for idx_r, d, w, s, p12_l, ts_l, kL, kR, mk55 in reop_parsed:
        nonlifted.append((-1 - idx_r, d, [psi_id[pk] for pk in p12_l], ts_l, kL, kR, mk55))

    na5, na6, na7, npsi, ns = len(alpha5_id), len(alpha6_id), len(alpha7_id), len(psi_id), len(s10_id)
    nc, ne5, ne6, ne7, nd = len(crown_rows), len(env5_rows), len(env6_rows), len(env7_rows), len(diam_pairs)
    n_nl, n5, n6, n7 = len(nonlifted), len(d5_meta), len(d6_meta), len(d7_meta)
    bf5_v = sum(b[0] for b in bf5_blocks); bf6_v = sum(b[0] for b in bf6_blocks); bf7_v = sum(b[0] for b in bf7_blocks)

    a5_keys = [None] * na5
    for k, i in alpha5_id.items(): a5_keys[i] = k
    a6_keys = [None] * na6
    for k, i in alpha6_id.items(): a6_keys[i] = k
    a7_keys = [None] * na7
    for k, i in alpha7_id.items(): a7_keys[i] = k
    p_keys = [None] * npsi
    for k, i in psi_id.items(): p_keys[i] = k
    s10_keys = [None] * ns
    for k, i in s10_id.items(): s10_keys[i] = k

    seam_spokes = []
    for i, sk in enumerate(s10_keys):
        v_i, u_b = int(sk[0]), int(sk[1])
        if u_b == 5 and max(int(sk[4]), int(sk[5])) <= 6:
            continue
        seam_spokes.append((i, phi_BI(sk) - BE_PAIR[(u_b, v_i)]))
    n_xi = len(seam_spokes)

    all_fkeys = a5_keys + a6_keys + a7_keys + p_keys
    face_bounds = []
    eta56_cols, eta7a_cols = [], []
    for cf, k in enumerate(all_fkeys):
        a_, b_, c_ = int(k[0]), int(k[1]), int(k[2])
        if a_ in (5, 6) and (b_ == 7 or c_ == 7):
            face_bounds.append((0.0, 0.20))
        elif a_ == 7 and (b_ == 7 or c_ == 7):
            face_bounds.append((-0.10, 0.20))
            if BF7A_TGT < 0.0999: eta7a_cols.append(cf)
        else:
            face_bounds.append((-0.10, 0.20))
            if BF56_TGT < 0.0999: eta56_cols.append(cf)
    n_e56, n_e7a = len(eta56_cols), len(eta7a_cols)

    off_a5 = 0; off_a6 = na5; off_a7 = off_a6 + na6; off_p = off_a7 + na7; off_s = off_p + npsi
    off_bc = off_s + ns; off_u5 = off_bc + 4; off_u6 = off_u5 + n5; off_u7 = off_u6 + n6
    off_tau = off_u7 + n7; off_xi = off_tau + 3; off_e56 = off_xi + n_xi; off_e7a = off_e56 + n_e56
    base_nvars = off_e7a + n_e7a; nvars = base_nvars + bf5_v + bf6_v + bf7_v

    Ci, Cj, Cv = [], [], []
    for ci, (a5l, a6l, a7l, pl) in enumerate(crown_rows):
        acc = {}
        for a in a5l: acc[off_a5 + a] = acc.get(off_a5 + a, 0.0) - 1.0
        for a in a6l: acc[off_a6 + a] = acc.get(off_a6 + a, 0.0) - 1.0
        for a in a7l: acc[off_a7 + a] = acc.get(off_a7 + a, 0.0) - 1.0
        for p in pl:  acc[off_p + p]  = acc.get(off_p + p, 0.0)  - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    def build_env(rows, off_a):
        Ei, Ej, Ev = [], [], []
        for ei, (aid, pid) in enumerate(rows):
            Ei.extend((ei, ei)); Ej.extend((off_a + aid, off_p + pid)); Ev.extend((1.0, -1.0))
        return coo_matrix((Ev, (Ei, Ej)), shape=(len(rows), nvars)).tocsr()
    A_c = coo_matrix((Cv, (Ci, Cj)), shape=(nc, nvars)).tocsr()
    A_e5, A_e6, A_e7 = build_env(env5_rows, off_a5), build_env(env6_rows, off_a6), build_env(env7_rows, off_a7)
    Di, Dj, Dv = [], [], []
    for di, (sb1, sb2) in enumerate(diam_pairs):
        if sb1 == sb2: Di.append(di); Dj.append(off_s + sb1); Dv.append(-2.0)
        else: Di.extend((di, di)); Dj.extend((off_s + sb1, off_s + sb2)); Dv.extend((-1.0, -1.0))
    A_d = coo_matrix((Dv, (Di, Dj)), shape=(nd, nvars)).tocsr()
    A_bc = coo_matrix(([-1.0]*6, ([0,0,1,1,2,2], [off_bc, off_bc+3, off_bc+1, off_bc+2, off_bc+1, off_bc+3])), shape=(3, nvars)).tocsr()

    Si, Sj, Sv, Sb = [], [], [], []
    sr = 0
    for k_xi, (si, lb_s) in enumerate(seam_spokes):
        Si.extend((sr, sr)); Sj.extend((off_s + si, off_xi + k_xi)); Sv.extend((-1.0, -1.0)); Sb.append(-lb_s); sr += 1
    for idx, cf in enumerate(eta56_cols):
        Si.extend((sr, sr)); Sj.extend((cf, off_e56 + idx)); Sv.extend((-1.0, -1.0)); Sb.append(BF56_TGT); sr += 1
    for idx, cf in enumerate(eta7a_cols):
        Si.extend((sr, sr)); Sj.extend((cf, off_e7a + idx)); Sv.extend((-1.0, -1.0)); Sb.append(BF7A_TGT); sr += 1
    A_sl = coo_matrix((Sv, (Si, Sj)), shape=(sr, nvars)).tocsr()
    b_sl = np.array(Sb, dtype=np.float64)

    def add_bc(acc, mid, kL, kR):
        if kL: acc[off_bc + (0 if mid == B7_MID else 1)] = acc.get(off_bc + (0 if mid == B7_MID else 1), 0.0) + float(kL)
        if kR: acc[off_bc + (2 if mid == C7_MID else 3)] = acc.get(off_bc + (2 if mid == C7_MID else 3), 0.0) + float(kR)

    Ti, Tj, Tv = [], [], []; b_nl = np.empty(n_nl, dtype=np.float64)
    for ri, (mid, d, pl, sl, kL, kR, mk55) in enumerate(nonlifted):
        acc = {}
        for p in pl: acc[off_p + p] = acc.get(off_p + p, 0.0) + 1.0
        for s_ in sl: acc[off_s + s_] = acc.get(off_s + s_, 0.0) + 1.0
        add_bc(acc, mid, kL, kR)
        if mk55: acc[off_tau + (d - 5)] = acc.get(off_tau + (d - 5), 0.0) - 2.0 * float(mk55)
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        b_nl[ri] = T_TARGET - (6.0 - d)
    A_t = coo_matrix((Tv, (Ti, Tj)), shape=(n_nl, nvars)).tocsr()

    def build_u(meta, off_u):
        Ui, Uj, Uv = [], [], []
        for u, (mid, sl, kL, kR) in enumerate(meta):
            acc = {off_u + u: 1.0}
            for s_ in sl: acc[off_s + s_] = acc.get(off_s + s_, 0.0) + 1.0
            add_bc(acc, mid, kL, kR)
            for col, val in acc.items(): Ui.append(u); Uj.append(col); Uv.append(val)
        return coo_matrix((Uv, (Ui, Uj)), shape=(len(meta), nvars)).tocsr(), np.full(len(meta), T_TARGET, dtype=np.float64)
    A_u5, b_u5 = build_u(d5_meta, off_u5); A_u6, b_u6 = build_u(d6_meta, off_u6); A_u7, b_u7 = build_u(d7_meta, off_u7)

    cur_col = base_nvars
    def build_bf_mat(blocks, off_u, off_al):
        nonlocal cur_col
        Bi, Bj, Bv, Bb = [], [], [], []; br = 0
        for u, (n_lv, rows_bf) in enumerate(blocks):
            for terms, rhs, _ in rows_bf:
                acc = {}
                for kind, idx, coef in terms:
                    col = (off_u + u) if kind == 0 else ((off_al + idx) if kind == 1 else (cur_col + idx))
                    acc[col] = acc.get(col, 0.0) + coef
                for col, val in acc.items():
                    if abs(val) > 1e-15: Bi.append(br); Bj.append(col); Bv.append(val)
                Bb.append(rhs); br += 1
            cur_col += n_lv
        return coo_matrix((Bv, (Bi, Bj)), shape=(br, nvars)).tocsr(), np.array(Bb, dtype=np.float64)
    A_b5, b_b5 = build_bf_mat(bf5_blocks, off_u5, off_a5)
    A_b6, b_b6 = build_bf_mat(bf6_blocks, off_u6, off_a6)
    A_b7, b_b7 = build_bf_mat(bf7_blocks, off_u7, off_a7)

    A = vstack([A_c, A_e5, A_e6, A_e7, A_d, A_bc, A_sl, A_t, A_u5, A_u6, A_u7, A_b5, A_b6, A_b7], format="csc")
    b = np.concatenate([
        np.zeros(nc), np.zeros(ne5), np.zeros(ne6), np.zeros(ne7), np.zeros(nd), np.zeros(3), b_sl,
        b_nl, b_u5, b_u6, b_u7, b_b5, b_b6, b_b7,
    ])
    bnds = (
        face_bounds
        + [(-2.0, 2.0)] * ns
        + [(-0.05, 0.05)] * 4
        + [(None, None)] * (n5 + n6 + n7)
        + [(0.0, 0.10), (0.0, 0.05), (0.0, 0.05)]
        + [(0.0, None)] * (n_xi + n_e56 + n_e7a)
        + [(None, None)] * (bf5_v + bf6_v + bf7_v)
    )
    c_obj = np.zeros(nvars)
    c_obj[off_xi:off_xi + n_xi] = 10.0
    c_obj[off_e56:off_e56 + n_e56] = 5.0
    c_obj[off_e7a:off_e7a + n_e7a] = 2.0
    c_obj[off_tau:off_tau + 3] = 1e-4

    print(f"Assembled shape={A.shape}, nnz={A.nnz:,} (xi={n_xi:,}, e56={n_e56:,}, e7a={n_e7a:,}) [{time.time()-t0:.1f}s]...", flush=True)
    ts = time.time()
    res = linprog(
        c_obj, A_ub=A, b_ub=b, bounds=bnds, method="highs-ipm",
        options={"ipm_optimality_tolerance": 1e-6, "dual_feasibility_tolerance": 1e-6, "primal_feasibility_tolerance": 1e-6, "disp": True},
    )
    print(f"\nHiGHS finished in {time.time()-ts:.1f}s | status={res.status} | obj={res.fun} | msg={res.message}", flush=True)
    if res.x is not None:
        xi_v = res.x[off_xi:off_xi + n_xi]
        e56_v = res.x[off_e56:off_e56 + n_e56] if n_e56 else np.zeros(1)
        e7a_v = res.x[off_e7a:off_e7a + n_e7a] if n_e7a else np.zeros(1)
        tau_v = res.x[off_tau:off_tau + 3].tolist()
        print(f"*** RESULT: xi_edge: sum={xi_v.sum():.6f} max={xi_v.max():.6f} n>1e-4={(xi_v>1e-4).sum()}/{n_xi} ***", flush=True)
        print(f"*** RESULT: e56(>{BF56_TGT}): sum={e56_v.sum():.6f} max={e56_v.max():.6f} n>1e-4={(e56_v>1e-4).sum()}/{n_e56} ***", flush=True)
        print(f"*** RESULT: e7a(>{BF7A_TGT}): sum={e7a_v.sum():.6f} max={e7a_v.max():.6f} n>1e-4={(e7a_v>1e-4).sum()}/{n_e7a} ***", flush=True)
        print(f"*** RESULT: tau={tau_v} ***", flush=True)
        by_vu = defaultdict(list)
        for k_xi, (si, lb_s) in enumerate(seam_spokes):
            if xi_v[k_xi] > 1e-4:
                sk = s10_keys[si]
                by_vu[(sk[0], sk[1])].append((float(xi_v[k_xi]), sk, float(res.x[off_s + si]), float(phi_BI(sk))))
        for vu, lst in sorted(by_vu.items()):
            lst.sort(reverse=True)
            print(f"  viol (v={vu[0]} -> u={vu[1]}): count={len(lst)}, max_xi={lst[0][0]:.5f}, worst_sk={lst[0][1]} phi={lst[0][2]:+.4f} phi_BI={lst[0][3]:+.4f}", flush=True)
        out_p = EXP / "clamped_I_shifted_seam_diag.npz"
        np.savez_compressed(
            out_p, d57=D57, d67=D67, b75=B75, b76=B76, bf56_tgt=BF56_TGT, bf7a_tgt=BF7A_TGT, t=T_TARGET, tau=np.array(tau_v),
            a5_keys=np.array(a5_keys, dtype=np.int16), al5=res.x[off_a5:off_a6],
            a6_keys=np.array(a6_keys, dtype=np.int16), al6=res.x[off_a6:off_a7],
            a7_keys=np.array(a7_keys, dtype=np.int16), al7=res.x[off_a7:off_p],
            p_keys=np.array(p_keys, dtype=np.int16), psi=res.x[off_p:off_s],
            s_keys=np.array(s10_keys, dtype=np.int16), phi=res.x[off_s:off_bc],
            bc=res.x[off_bc:off_u5],
            S6_mids=np.array(sorted(S6_orig), dtype=np.int32),
            S7_mids=np.array(sorted(S7_orig), dtype=np.int32),
        )
        print(f"Saved {out_p}", flush=True)


if __name__ == "__main__":
    main()
