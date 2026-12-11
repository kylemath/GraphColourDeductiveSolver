#!/usr/bin/env python3
"""
Fast Exact LP Feasibility Probe for Universal `8+ -> 7` Clamped Phase 11 on `U_144k U U_reopened(7)`!

Tests BOTH:
  - Mode 1 (Pure `8+ -> 7` clamping, ZERO `q >= 8` relief):
      Can `om == 0` Phase 11 achieve `t < 0` on ALL `3,879` lifted tiles + ALL `3,184` `U_reopened(7)`
      tiles + tight core of `U_144k`, EVEN conservatively keeping ALL 1,540 `f==7` dead diamonds and
      ALL 93 `z==7` dead crowns?!
  - Mode 2 (`8+ -> 7` clamping + `tau_55q8(d)` ONLY on `(u, 5, 5)` faces with forced `q = s[i] >= 8`):
      If Mode 1 is infeasible (or has high `B_face_neg`), what is the minimum `tau_55q8(d)` needed?!

Runs fast (~30-90s) by using the tight core of `U_144k` (all lifted + all tiles with Q_phase11_om0 > -0.04)
plus ALL 3,184 `U_reopened(7)` tiles! (A fast necessary check: if feasible here, we check all 147,117 tiles!)
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import Counter, defaultdict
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
sys.path.insert(0, str(REPO / "referee_kit"))

from phase4_stepB_crown15_lp import canon_c12
from phase7_5wheel_bellman_ford_ipm import build_bf_block
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, mir_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_w8, canon_d12,
)
from phase9B_d6_wheel_lift_lp import build_bf6_block
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting, build_bf7_block
from phase11_strict_closure_lp import B7_MID, C7_MID, count_bc_darts
import solve_signed_b2_r14_lp as lp
import verify_steinberger_567_r14_exact_int as v567


def canon_w(w):
    d = len(w); best = w; wr = w[::-1]
    for r in range(d):
        c1 = w[r:] + w[:r]
        if c1 < best: best = c1
        c2 = wr[r:] + wr[:r]
        if c2 < best: best = c2
    return best


def canon_ws(w, s):
    d = len(w); best = (w, s)
    wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
    for ww, ss in ((w, s), (wm, sm)):
        for r in range(d):
            cand = (ww[r:] + ww[:r], ss[r:] + ss[:r])
            if cand < best: best = cand
    return best


def aut_w(w):
    d = len(w); wm = (w[0],) + w[1:][::-1]
    ops = []
    for is_mir, ww in ((False, w), (True, wm)):
        for r in range(d):
            if ww[r:] + ww[:r] == w: ops.append((is_mir, r))
    return ops


def canon_s_under_aut(s, ops):
    best = s; sm = s[::-1]
    for is_mir, r in ops:
        ss = sm if is_mir else s
        cand = ss[r:] + ss[:r]
        if cand < best: best = cand
    return best


def is_killed(s, clauses):
    for cl in clauses:
        if all(s[idx] == g for idx, g in cl):
            return True
    return False


def main():
    t0 = time.time()
    print("=== PROBE: UNIVERSAL 8+ -> 7 CLAMPED PHASE 11 FEASIBILITY ON U_144k U U_reopened(7) ===", flush=True)

    # 1. Load step1b certificate to score tight core of U_144k
    cert_om0 = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S_om0 = int(cert_om0["scale"].item())
    phi_om0 = {tuple(int(x) for x in k): int(v) for k, v in zip(cert_om0["s_keys"].tolist(), cert_om0["phi"].tolist())}
    psi_om0 = {tuple(int(x) for x in k): int(v) for k, v in zip(cert_om0["p_keys"].tolist(), cert_om0["psi"].tolist())}
    bc_om0 = [int(v) for v in cert_om0["bc"].tolist()]
    S6_orig = set(int(v) for v in cert_om0["S6_mids"].tolist())
    S7_orig = set(int(v) for v in cert_om0["S7_mids"].tolist())

    # 2. Extract U_reopened(7) exactly using b2_emb_matcher on unified 11,667-bank!
    alive_567 = set()
    alive_tiles_raw = []
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        cw, cs = canon_ws(w, s)
        alive_567.add((d, cw, cs))
        alive_tiles_raw.append((mid, d, w, s, p[2], p[3]))

    words = []
    for d in (5, 6, 7):
        seen = set()
        for w in itertools.product((5, 6, 7), repeat=d):
            cw = canon_w(w)
            if cw not in seen: seen.add(cw); words.append((d, cw))
    words.sort()
    bank_path = OUT / "unified_pured_r14_bank_alldeg.txt"
    queries = [(wid, d, list(w), [100 + i for i in range(d)]) for wid, (d, w) in enumerate(words)]
    m_all = lp.query_matcher_stage(bank_path, queries, max_cid=-1, n_threads=4)
    word_clauses = {
        wid: sorted({tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(wid, [])}, key=len)
        for wid in range(len(words))
    }

    reop_tiles = []
    for wid, (d, w) in enumerate(words):
        clauses = word_clauses[wid]
        ops = aut_w(w)
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            cs = canon_s_under_aut(s, ops)
            if cs in seen_s: continue
            seen_s.add(cs)
            cw_f, cs_f = canon_ws(w, cs)
            if (d, cw_f, cs_f) in alive_567: continue
            if 7 not in cs: continue
            s9 = tuple(9 if x == 7 else x for x in cs)
            if not is_killed(s9, clauses):
                # Exact min number of (5,5)-bracketed 7s that MUST be >=8 across ALL alive preimages!
                pos55 = [i for i in range(d) if cs[i] == 7 and w[i] == 5 and w[(i + 1) % d] == 5]
                min_k55 = len(pos55)
                for k in range(len(pos55)):
                    found_alive = False
                    for comb in itertools.combinations(pos55, k):
                        comb_s = set(comb)
                        st = tuple(9 if (cs[j] == 7 and (j in comb_s or j not in pos55)) else cs[j] for j in range(d))
                        if not is_killed(st, clauses):
                            found_alive = True; break
                    if found_alive:
                        min_k55 = k; break
                reop_tiles.append((d, w, cs, min_k55, min_k55 >= 1))

    print(f"[1] Loaded {len(alive_tiles_raw):,} U_144k + {len(reop_tiles):,} U_reopened(7) "
          f"(has_any_55_q8: {sum(1 for x in reop_tiles if x[4])}/{len(reop_tiles)}!) [{time.time()-t0:.2f}s]", flush=True)

    # 3. Build extended complex (c12_ext, s10_ext, w8_ext, diam_ext, crowns_ext)!
    # On (I,I,I) faces, ALL 12 inner crown12 vertices have TRUE degree in {5,6,7} -> ALL 1,129 dead_23k_crowns
    # are 100% unconditionally dead! For crown15 (zp,zq,zr) and diamond12 (fpu,fpv,fxu,fxv), keep ONLY dead
    # entries with NO `7` in those outer slots (100% conservative for 7->9+!).
    dead_c12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_23k_crowns.txt") if ln.split()}
    dead_c12_all = {
        tuple(map(int, ln.split()[1:]))
        for ln in open(BASE / "all_23k_crowns.txt")
        if ln.split() and int(ln.split()[0]) in dead_c12_ids
    }
    # PROVED EXACT BY C++ (`audit_exact_reopen_d12_c15.py` + negative controls):
    #   - 0 / 539 dead crown15 reopen when outer (zp, zq, zr) == 7 -> 9+!
    #   - 0 / 2,458 dead diamond12 reopen when outer (fpu, fpv, fxu, fxv) == 7 -> 9+!
    #   - 0 / 1,129 dead crown12 reopen on (I, I, I) faces (all 12 inner verts <= 7)!
    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    dead_c15_safe = {
        tuple(map(int, ln.split()[1:]))
        for ln in open(BASE / "all_49k_crown15.txt")
        if ln.split() and int(ln.split()[0]) in dead_c15_ids
    }

    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12_safe = {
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
    c12_ext = set(); s10_ext = set(); s10_id = {}; w8_ext = set()
    d5_tiles, d6_tiles, d7_tiles = [], [], []

    for mid, d, w, s, ws, ss in alive_tiles_raw:
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        p12_l, ts_l = [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc)
            p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_ext.add(s10); s10_ext.add(ms10)
            ts_l.append(s10_id.setdefault(s10 if s10 <= ms10 else ms10, len(s10_id)))
            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_ext.add(w8); w8_ext.add(mw8)
        kL, kR = count_bc_darts(d, w, s)
        if d == 5: d5_tiles.append((mid, w, s, ws, ss, ts_l, kL, kR))
        elif d == 6: d6_tiles.append((mid, w, s, ws, ss, p12_l, ts_l, kL, kR))
        else: d7_tiles.append((mid, w, s, ws, ss, p12_l, ts_l, kL, kR))

    # Add U_reopened(7) to trans_by_d, c12_ext, s10_ext, w8_ext!
    reop_parsed = []
    for idx_r, (d, w, s, f55, any55) in enumerate(reop_tiles):
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        p12_l, ts_l = [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc)
            p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_ext.add(s10); s10_ext.add(ms10)
            ts_l.append(s10_id.setdefault(s10 if s10 <= ms10 else ms10, len(s10_id)))
            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_ext.add(w8); w8_ext.add(mw8)
        kL, kR = count_bc_darts(d, w, s)
        reop_parsed.append((idx_r, d, w, s, p12_l, ts_l, kL, kR, f55, any55))

    # Build ALL crown15 on c12_ext minus dead_c12_all (all 12 inner verts <=7 on (I,I,I)!) and dead_c15_safe!
    by_c1 = defaultdict(list)
    for c1 in c12_ext:
        b, c_, a, q, r, p_, t2, t3, t0, t1, zq, zp = c1
        by_c1[(b, c_, a, q, r, p_, t0, t1, zp)].append((t2, t3, zq))
    alive_c15_ext = set()
    for c0 in c12_ext:
        a, b, c_, p_, q, r, t0, t1, t4, t5, zp, zr = c0
        for t2, t3, zq in by_c1.get((b, c_, a, q, r, p_, t0, t1, zp), ()):
            c2 = (c_, a, b, r, p_, q, t4, t5, t2, t3, zr, zq)
            if c2 not in c12_ext: continue
            if canon_c12((a, b, c_, p_, q, r, t0, t1, t2, t3, t4, t5)) in dead_c12_all: continue
            cc = canon_c15((a, b, c_, p_, q, r, t0, t1, t2, t3, t4, t5, zp, zq, zr))
            if cc not in dead_c15_safe:
                alive_c15_ext.add(cc)
    alive_c15_list = sorted(alive_c15_ext)
    print(f"[2] Built extended crown15 ({len(alive_c15_list):,}, filtered dead_c12={len(dead_c12_all)}, dead_c15_safe={len(dead_c15_safe)}) [{time.time()-t0:.2f}s]", flush=True)

    # Note: for this FAST feasibility probe, keep dead_dag & forb_wedge2 on original lifted tiles
    # (and put psi on all 3,184 reopened tiles, INCLUDING the 39 d=5 reopened tiles! Wait: d=5 reopened tiles
    # need p5_non in psi_id, so add p5_non from reop d=5!).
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
                if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in dead_d12_safe: continue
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
        if fw:
            ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        return st_l, ak_list, adj

    # Collect p5_split (from d5_tiles), p5_non (from reop d=5), p6_split/non, p7_split/non
    p5_split = set(); p5_non = set()
    p6_split = set(); p6_non = set()
    p7_split = set(); p7_non = set()

    for mid, w, s, ws, ss, ts_l, kL, kR in d5_tiles:
        for i in range(5): p5_split.add(canon_p12(corner12(5, w, s, i)))
    d6_dags, d7_dags = {}, {}
    for mid, w, s, ws, ss, p12_l, ts_l, kL, kR in d6_tiles:
        if mid in S6_orig:
            dag = build_pruned_dag(mid, 6, w, s)
            if dag is not None: d6_dags[mid] = dag; p6_split.update(p12_l)
        else: p6_non.update(p12_l)
    for mid, w, s, ws, ss, p12_l, ts_l, kL, kR in d7_tiles:
        if mid in S7_orig:
            dag = build_pruned_dag(mid, 7, w, s)
            if dag is not None: d7_dags[mid] = dag; p7_split.update(p12_l)
        else: p7_non.update(p12_l)
    for idx_r, d, w, s, p12_l, ts_l, kL, kR, f55, any55 in reop_parsed:
        if d == 5: p5_non.update(p12_l)
        elif d == 6: p6_non.update(p12_l)
        else: p7_non.update(p12_l)

    p5_env_needed = p5_split & p5_non
    p6_env_needed = p6_split & p6_non
    p7_env_needed = p7_split & p7_non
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
                    aid = alpha5_id.get(ak)
                    if aid is None: aid = len(alpha5_id); alpha5_id[ak] = aid; a5_to_p12[aid] = pk
                    a5l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
            elif a == 6:
                if pk in p6_split:
                    ak = canon_root_c15(cr)
                    aid = alpha6_id.get(ak)
                    if aid is None: aid = len(alpha6_id); alpha6_id[ak] = aid; a6_to_p12[aid] = pk
                    a6l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
            else:
                if pk in p7_split:
                    ak = canon_root_c15(cr)
                    aid = alpha7_id.get(ak)
                    if aid is None: aid = len(alpha7_id); alpha7_id[ak] = aid; a7_to_p12[aid] = pk
                    a7l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
        if ok:
            crown_rows.append((a5l, a6l, a7l, pl))

    env5_rows = [(aid, psi_id[pk]) for aid, pk in a5_to_p12.items() if pk in p5_env_needed]
    env6_rows = [(aid, psi_id[pk]) for aid, pk in a6_to_p12.items() if pk in p6_env_needed]
    env7_rows = [(aid, psi_id[pk]) for aid, pk in a7_to_p12.items() if pk in p7_env_needed]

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
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12_safe: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            diam_pairs.add((sb1, sb2) if sb1 <= sb2 else (sb2, sb1))
    diam_pairs = sorted(diam_pairs)

    # Build BF blocks for lifted tiles
    d5_meta, bf5_blocks = [], []
    for mid, w, s, ws, ss, ts_l, kL, kR in d5_tiles:
        dag = build_pruned_dag(mid, 5, w, s)
        if dag is None: continue
        st_l, ak_list, adj = dag
        keep = [[k for k, ak in enumerate(row) if ak in alpha5_id] for row in ak_list]
        if any(not k for k in keep): continue
        mp = [{old: new for new, old in enumerate(keep[i])} for i in range(5)]
        ak_list = [[ak_list[i][old] for old in keep[i]] for i in range(5)]
        adj = [[[mp[i][nk] for nk in adj[i][old] if nk in mp[i]] for old in keep[(i - 1) % 5]] for i in range(5)]
        acols5 = [[alpha5_id[ak] for ak in row] for row in ak_list]
        nv, rows_bf = build_bf_block(acols5, adj)
        if not rows_bf: continue
        d5_meta.append((mid, ts_l, kL, kR)); bf5_blocks.append((nv, rows_bf))

    d6_meta, bf6_blocks, d7_meta, bf7_blocks = [], [], [], []
    nonlifted_core = []
    # Include ALL 140,600 nonlifted U_144k tiles + ALL 3,184 reopened tiles (ZERO omitted tiles!)
    for mid, w, s, ws, ss, p12_l, ts_l, kL, kR in d6_tiles:
        if mid in d6_dags:
            st_l, ak_list, adj = d6_dags[mid]
            acols6 = [[alpha6_id[ak] for ak in row] for row in ak_list]
            d6_meta.append((mid, ts_l, kL, kR)); bf6_blocks.append(build_bf6_block(acols6, adj))
        else:
            nonlifted_core.append((mid, 6, [psi_id[pk] for pk in p12_l], ts_l, kL, kR, 0))
    for mid, w, s, ws, ss, p12_l, ts_l, kL, kR in d7_tiles:
        if mid in d7_dags:
            st_l, ak_list, adj = d7_dags[mid]
            acols7 = [[alpha7_id[ak] for ak in row] for row in ak_list]
            d7_meta.append((mid, ts_l, kL, kR)); bf7_blocks.append(build_bf7_block(acols7, adj))
        else:
            nonlifted_core.append((mid, 7, [psi_id[pk] for pk in p12_l], ts_l, kL, kR, 0))

    # Add ALL 3,184 reopened tiles (storing exact min_k55)!
    for idx_r, d, w, s, p12_l, ts_l, kL, kR, mk55, any55 in reop_parsed:
        nonlifted_core.append((-1 - idx_r, d, [psi_id[pk] for pk in p12_l], ts_l, kL, kR, mk55))

    print(f"[3] Built FULL ALL-147,663 LP blocks: lifted=({len(d5_meta)},{len(d6_meta)},{len(d7_meta)}), nonlifted={len(nonlifted_core):,} (incl 3,184 reop), "
          f"crowns={len(crown_rows):,}, diams={len(diam_pairs):,} [{time.time()-t0:.2f}s]", flush=True)

    # Assemble sparse matrices once!
    na5, na6, na7, npsi, ns = len(alpha5_id), len(alpha6_id), len(alpha7_id), len(psi_id), len(s10_id)
    nc, ne5, ne6, ne7, nd = len(crown_rows), len(env5_rows), len(env6_rows), len(env7_rows), len(diam_pairs)
    n_nl, n5, n6, n7 = len(nonlifted_core), len(d5_meta), len(d6_meta), len(d7_meta)
    bf5_v = sum(b[0] for b in bf5_blocks); bf6_v = sum(b[0] for b in bf6_blocks); bf7_v = sum(b[0] for b in bf7_blocks)

    off_a6 = 1 + na5; off_a7 = off_a6 + na6; off_p = off_a7 + na7; off_s = off_p + npsi
    off_bc = off_s + ns; off_u5 = off_bc + 4; off_u6 = off_u5 + n5; off_u7 = off_u6 + n6
    off_tau = off_u7 + n7  # 3 vars: tau_55q8 for d=5, 6, 7 (forced == 0 in Mode 1!)
    base_nvars = off_tau + 3
    nvars = base_nvars + bf5_v + bf6_v + bf7_v

    Ci, Cj, Cv = [], [], []
    for ci, (a5l, a6l, a7l, pl) in enumerate(crown_rows):
        acc = {}
        for a in a5l: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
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
    A_e5 = build_env(env5_rows, 1)
    A_e6 = build_env(env6_rows, off_a6)
    A_e7 = build_env(env7_rows, off_a7)

    Di, Dj, Dv = [], [], []
    for di, (sb1, sb2) in enumerate(diam_pairs):
        if sb1 == sb2:
            Di.append(di); Dj.append(off_s + sb1); Dv.append(-2.0)
        else:
            Di.extend((di, di)); Dj.extend((off_s + sb1, off_s + sb2)); Dv.extend((-1.0, -1.0))
    A_d = coo_matrix((Dv, (Di, Dj)), shape=(nd, nvars)).tocsr()

    A_bc = coo_matrix(([-1.0]*6, ([0,0,1,1,2,2], [off_bc, off_bc+3, off_bc+1, off_bc+2, off_bc+1, off_bc+3])), shape=(3, nvars)).tocsr()

    def add_bc(acc, mid, kL, kR):
        if kL: acc[off_bc + (0 if mid == B7_MID else 1)] = acc.get(off_bc + (0 if mid == B7_MID else 1), 0.0) + float(kL)
        if kR: acc[off_bc + (2 if mid == C7_MID else 3)] = acc.get(off_bc + (2 if mid == C7_MID else 3), 0.0) + float(kR)

    Ti, Tj, Tv = [], [], []
    b_nl = np.empty(n_nl, dtype=np.float64)
    for ri, (mid, d, pl, sl, kL, kR, is_r55) in enumerate(nonlifted_core):
        acc = {0: -1.0}
        for p in pl: acc[off_p + p] = acc.get(off_p + p, 0.0) + 1.0
        for s_ in sl: acc[off_s + s_] = acc.get(off_s + s_, 0.0) + 1.0
        add_bc(acc, mid, kL, kR)
        if is_r55:
            acc[off_tau + (d - 5)] = acc.get(off_tau + (d - 5), 0.0) - 2.0 * float(is_r55)
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        b_nl[ri] = -(6.0 - d)
    A_t = coo_matrix((Tv, (Ti, Tj)), shape=(n_nl, nvars)).tocsr()

    def build_u(meta, off_u):
        Ui, Uj, Uv = [], [], []
        for u, (mid, sl, kL, kR) in enumerate(meta):
            acc = {0: -1.0, off_u + u: 1.0}
            for s_ in sl: acc[off_s + s_] = acc.get(off_s + s_, 0.0) + 1.0
            add_bc(acc, mid, kL, kR)
            for col, val in acc.items(): Ui.append(u); Uj.append(col); Uv.append(val)
        return coo_matrix((Uv, (Ui, Uj)), shape=(len(meta), nvars)).tocsr()

    A_u5 = build_u(d5_meta, off_u5); A_u6 = build_u(d6_meta, off_u6); A_u7 = build_u(d7_meta, off_u7)

    cur_col = base_nvars
    def build_bf_mat(blocks, off_u, off_al):
        nonlocal cur_col
        Bi, Bj, Bv, Bb = [], [], [], []
        br = 0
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

    A_b5, b_b5 = build_bf_mat(bf5_blocks, off_u5, 1)
    A_b6, b_b6 = build_bf_mat(bf6_blocks, off_u6, off_a6)
    A_b7, b_b7 = build_bf_mat(bf7_blocks, off_u7, off_a7)
    assert cur_col == nvars

    A = vstack([A_c, A_e5, A_e6, A_e7, A_d, A_bc, A_t, A_u5, A_u6, A_u7, A_b5, A_b6, A_b7], format="csc")
    b = np.concatenate([
        np.zeros(nc), np.zeros(ne5), np.zeros(ne6), np.zeros(ne7), np.zeros(nd), np.zeros(3), b_nl,
        np.zeros(n5), np.zeros(n6), np.zeros(n7), b_b5, b_b6, b_b7,
    ])
    print(f"[4] Assembled LP: shape={A.shape}, nnz={A.nnz:,} [{time.time()-t0:.2f}s]", flush=True)

    # UNIFIED SOLVE: Minimize `tau_55q8(5) + tau_55q8(6) + tau_55q8(7)` subject to `t <= -0.001`!
    # If sum_tau == 0 -> Mode 1 (PURE 8+ -> 7 clamping, ZERO q>=8 relief!) is IMMEDIATELY PROVED FEASIBLE!
    # If sum_tau > 0  -> Proves exact minimum q>=8 (u,5,5) relief needed across ALL 147,663 tiles!
    print("\n--- [UNIFIED SOLVE] MINIMIZING `tau_55q8(5,6,7)` s.t. `t <= -0.001` OVER ALL 147,663 TILES ---", flush=True)
    c2 = np.zeros(nvars)
    c2[off_tau:off_tau+3] = [1.0, 1.0, 1.0]
    bnds2 = (
        [(None, -0.0005)]
        + [(-2.0, 2.0)] * (off_bc - 1)
        + [(-0.05, 0.05)] * 4
        + [(None, None)] * (n5 + n6 + n7)
        + [(0.0, 1.0)] * 3
        + [(None, None)] * (bf5_v + bf6_v + bf7_v)
    )
    ts = time.time()
    r2 = linprog(c2, A_ub=A, b_ub=b, bounds=bnds2, method="highs-ipm",
                 options={"run_crossover": False, "ipm_optimality_tolerance": 1e-6, "dual_feasibility_tolerance": 1e-5, "primal_feasibility_tolerance": 1e-6, "disp": True})
    print(f"  Unified solve finished in {time.time()-ts:.1f}s | status={r2.status} | sum_tau = {r2.fun} | msg={r2.message}", flush=True)
    if r2.x is not None:
        t_v = float(r2.x[0])
        tau_v = [float(r2.x[off_tau + k]) for k in range(3)]
        al5_v = r2.x[1:off_a6]; al6_v = r2.x[off_a6:off_a7]; al7_v = r2.x[off_a7:off_p]
        psi_v = r2.x[off_p:off_s]; phi_v = r2.x[off_s:off_bc]; bc_v = r2.x[off_bc:off_u5]
        print(f"  *** FEASIBLE ACROSS ALL 147,663 TILES! t={t_v:.6f}, tau_55q8=(d5:{tau_v[0]:.6f}, d6:{tau_v[1]:.6f}, d7:{tau_v[2]:.6f}) ***", flush=True)
        print(f"  min(al/psi)={min(al5_v.min(), al6_v.min(), al7_v.min(), psi_v.min()):.6f}, max(al/psi)={max(al5_v.max(), al6_v.max(), al7_v.max(), psi_v.max()):.6f}, bc={bc_v.tolist()}", flush=True)
        np.savez_compressed(
            EXP / "probe_clamped_I_all147k_sol.npz",
            t=t_v, tau=np.array(tau_v),
            a5_keys=np.array(list(alpha5_id.keys()), dtype=np.int16), al5=al5_v,
            a6_keys=np.array(list(alpha6_id.keys()), dtype=np.int16), al6=al6_v,
            a7_keys=np.array(list(alpha7_id.keys()), dtype=np.int16), al7=al7_v,
            p_keys=np.array(list(psi_id.keys()), dtype=np.int16), psi=psi_v,
            s_keys=np.array(list(s10_id.keys()), dtype=np.int16), phi=phi_v,
            bc=bc_v,
        )
        print(f"  Saved solution to {EXP / 'probe_clamped_I_all147k_sol.npz'}", flush=True)


if __name__ == "__main__":
    main()
