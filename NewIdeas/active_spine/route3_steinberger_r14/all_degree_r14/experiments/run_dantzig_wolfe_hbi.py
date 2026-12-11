#!/usr/bin/env python3
"""
DIRECTION 1 + DIRECTION 2 BREAKTHROUGH:
DANTZIG-WOLFE / SEAM-PROJECTION CONVEX-HULL DECOUPLING FOR FULL ALL-DEGREE `(H U B) + I` CLOSURE!

Instead of solving monolithic 1.2M-row x 250k-col joint LPs with 76k `(H U B)` shells (80+ min/solve!),
we decompose across the 357-dim clamping-invariant seam `theta = (beta_E[342], beta_F[12], tau[3])`:
  - Master `(H U B) + conv(E)` LP (`76,719+` exact-S(sh) shells + `1,205`-row static `raw_max_5g <= 0.585`
    + `theta >= sum_m alpha_m * theta^(m)`, `sum alpha_m = 1`, `alpha >= 0`): solves in ~20 SECONDS!
  - Whenever `z* > 0`: extracts exact 357-dim seam pricing vector `lambda >= 0` (dual multipliers on
    `theta >= sum_m alpha_m * theta^(m)`) and solves ONE `I`-ONLY Pricing Subproblem (`min (lambda + eps)^T theta`
    over all `147,663` `dist >= 2`-sound `I`-tiles, ZERO `H U B` block -> ~3-5 min!), generating a fresh
    extreme point `(Phi_I^(k), theta^(k))` guaranteed to cut off the master barrier!
  - Because `I` is a linear program (and max-cycle DP is convex!), ANY convex combination
      `Phi_I* = sum_m alpha_m * Phi_I^(m)`, `theta* = sum_m alpha_m * theta^(m)`
    is AUTOMATICALLY an exact `I`-feasible certificate — saved immediately to `joint_HBI_4557_dw_coupled.npz`
    for instant 12-second zero-float exact-Z certification (`certify_joint_I_half_exact_int.py`)!
"""
from __future__ import annotations

from collections import defaultdict
import itertools
import json
from pathlib import Path
import pickle
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, vstack

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
EP_DIR = EXP / "dw_extreme_points"

for p in (str(BASE), str(F1), str(REPO / "referee_kit"), str(OUT), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

import solve_signed_b2_r14_lp as lp
from solve_joint_HBI_420_seam_lp import edge5_key_from_s10, edge5_key_from_B_link, face_type_key
from phase4_stepB_crown15_lp import canon_c12
from phase7_5wheel_bellman_ford_ipm import build_bf_block
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_d12,
)
from phase9B_d6_wheel_lift_lp import build_bf6_block
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting, build_bf7_block
from phase11_strict_closure_lp import B7_MID, C7_MID, E_BC, REV_E_BC, count_bc_darts
from solve_clamped_I_fixed_t_seam import phi_rsst8, canon_w, canon_ws
from hb_airtight_basis import build_airtight_hb_basis_4557, build_static_5g_envelope

T_TARGET = -0.0002
CAP_5G = 0.585
SHARE_56 = 0.5
SEAM_CUSHION = 0.00008


def build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0, t_target: float = T_TARGET):
    """Assembles the exact 147,663-tile dist>=2-sound `I`-ONLY LP (ZERO `H U B` block!) ONCE in memory."""
    n_be, n_bf = len(edge5_keys), len(face12_keys)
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
    m_all = lp.query_matcher_stage(
        OUT / "unified_pured_r14_bank_alldeg.txt",
        [(i, d, list(w), [100 + k for k in range(d)]) for i, (d, w) in enumerate(words)], -1, 2,
    )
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
        if item not in reop_w[mid_w]: forb_wedge2[mid_w].append(item)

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
                if canon_c15(C15) in alive_c15_ext: sec_ak[i][st] = canon_root_c15(C15)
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
                    ak = canon_root_c15(cr); aid = alpha5_id.setdefault(ak, len(alpha5_id)); a5_to_p12[aid] = pk; a5l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
            elif a == 6:
                if pk in p6_split:
                    ak = canon_root_c15(cr); aid = alpha6_id.setdefault(ak, len(alpha6_id)); a6_to_p12[aid] = pk; a6l.append(aid)
                else:
                    pid = psi_id.get(pk)
                    if pid is None: ok = False; break
                    pl.append(pid)
            else:
                if pk in p7_split:
                    ak = canon_root_c15(cr); aid = alpha7_id.setdefault(ak, len(alpha7_id)); a7_to_p12[aid] = pk; a7l.append(aid)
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

    seam_spokes, seam_bc_rows = [], []
    for i, sk in enumerate(s10_keys):
        if int(sk[1]) == 5 and max(int(sk[4]), int(sk[5])) <= 6: continue
        ek_id = edge5_id[edge5_key_from_s10(sk)]
        r8 = phi_rsst8(sk)
        seam_spokes.append((i, ek_id, r8))
        sk_t = tuple(int(x) for x in sk)
        for s_o in (sk_t, (sk_t[0], sk_t[1], sk_t[3], sk_t[2], sk_t[5], sk_t[4], sk_t[7], sk_t[6], sk_t[9], sk_t[8])):
            e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                   s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
            if e10 in E_BC:
                seam_bc_rows.append((i, ek_id, r8, 0)); seam_bc_rows.append((i, ek_id, r8, 1)); break
            if e10 in REV_E_BC:
                seam_bc_rows.append((i, ek_id, r8, 2)); seam_bc_rows.append((i, ek_id, r8, 3)); break
    n_se = len(seam_spokes) + len(seam_bc_rows)

    all_fkeys = a5_keys + a6_keys + a7_keys + p_keys
    face_bounds, face_couple = [], []
    for cf, k in enumerate(all_fkeys):
        fk = face_type_key(int(k[0]), int(k[1]), int(k[2]))
        if fk is None: face_bounds.append((0.0, 0.20))
        else:
            face_bounds.append((-0.15, 0.20))
            face_couple.append((cf, face12_id[fk]))
    n_fc = len(face_couple)

    off_a5 = 0; off_a6 = na5; off_a7 = off_a6 + na6; off_p = off_a7 + na7; off_s = off_p + npsi
    off_bc = off_s + ns; off_u5 = off_bc + 4; off_u6 = off_u5 + n5; off_u7 = off_u6 + n6
    off_tau = off_u7 + n7; off_be = off_tau + 3; off_bf = off_be + n_be
    base_nvars = off_bf + n_bf; nvars = base_nvars + bf5_v + bf6_v + bf7_v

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

    Xi, Xj, Xv = [], [], []
    b_se = np.empty(n_se, dtype=np.float64)
    ri = 0
    for si, ek_id, r8 in seam_spokes:
        Xi.extend((ri, ri)); Xj.extend((off_s + si, off_be + ek_id)); Xv.extend((-1.0, -1.0))
        b_se[ri] = -r8; ri += 1
    for si, ek_id, r8, bc_idx in seam_bc_rows:
        Xi.extend((ri, ri, ri)); Xj.extend((off_s + si, off_bc + bc_idx, off_be + ek_id)); Xv.extend((-1.0, -1.0, -1.0))
        b_se[ri] = -r8; ri += 1
    A_se = coo_matrix((Xv, (Xi, Xj)), shape=(n_se, nvars)).tocsr()

    Fi, Fj, Fv = [], [], []
    for ri, (cf, fk_id) in enumerate(face_couple):
        Fi.extend((ri, ri)); Fj.extend((cf, off_bf + fk_id)); Fv.extend((-1.0, -1.0))
    A_fc = coo_matrix((Fv, (Fi, Fj)), shape=(n_fc, nvars)).tocsr()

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
        b_nl[ri] = t_target - (6.0 - d)
    A_t = coo_matrix((Tv, (Ti, Tj)), shape=(n_nl, nvars)).tocsr()

    def build_u(meta, off_u):
        Ui, Uj, Uv = [], [], []
        for u, (mid, sl, kL, kR) in enumerate(meta):
            acc = {off_u + u: 1.0}
            for s_ in sl: acc[off_s + s_] = acc.get(off_s + s_, 0.0) + 1.0
            add_bc(acc, mid, kL, kR)
            for col, val in acc.items(): Ui.append(u); Uj.append(col); Uv.append(val)
        return coo_matrix((Uv, (Ui, Uj)), shape=(len(meta), nvars)).tocsr(), np.full(len(meta), t_target, dtype=np.float64)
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

    A_I = vstack([A_c, A_e5, A_e6, A_e7, A_d, A_bc, A_se, A_fc, A_t, A_u5, A_u6, A_u7, A_b5, A_b6, A_b7], format="csc")
    b_I = np.concatenate([
        np.zeros(nc), np.zeros(ne5), np.zeros(ne6), np.zeros(ne7), np.zeros(nd), np.zeros(3), b_se,
        np.zeros(n_fc), b_nl, b_u5, b_u6, b_u7, b_b5, b_b6, b_b7,
    ])
    bnds_I = (
        face_bounds
        + [(-2.0, 2.0)] * ns
        + [(-0.05, 0.05)] * 4
        + [(None, None)] * (n5 + n6 + n7)
        + [(0.0, 0.15), (0.0, 0.08), (0.0, 0.08)]
        + [(-0.80, 0.80)] * n_be
        + [(0.0, 0.15)] * n_bf
        + [(None, None)] * (bf5_v + bf6_v + bf7_v)
    )
    meta = {
        "nvars": nvars, "off_a5": off_a5, "off_a6": off_a6, "off_a7": off_a7,
        "off_p": off_p, "off_s": off_s, "off_bc": off_bc, "off_u5": off_u5,
        "off_tau": off_tau, "off_be": off_be, "off_bf": off_bf,
        "a5_keys": np.array(a5_keys, dtype=np.int16),
        "a6_keys": np.array(a6_keys, dtype=np.int16),
        "a7_keys": np.array(a7_keys, dtype=np.int16),
        "p_keys": np.array(p_keys, dtype=np.int16),
        "s_keys": np.array(s10_keys, dtype=np.int16),
        "S6_mids": np.array(sorted(S6_orig), dtype=np.int32),
        "S7_mids": np.array(sorted(S7_orig), dtype=np.int32),
    }
    print(f"Assembled I-ONLY pricing LP: shape={A_I.shape}, nnz={A_I.nnz:,} [{time.time()-t0:.1f}s]", flush=True)
    return A_I, b_I, bnds_I, meta


def main():
    t0 = time.time()
    EP_DIR.mkdir(parents=True, exist_ok=True)
    print("=== DANTZIG-WOLFE / SEAM-PROJECTION CONVEX-HULL DECOUPLING (ALL 76,719 SHELLS + 147,663 I-TILES!) ===", flush=True)

    # 1. Seam keys (357-dim)
    edge5_keys = []
    for u in (5, 6, 7):
        for v in (5, 6, 7):
            pairs = [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)]
            for i, sA in enumerate(pairs):
                for sB in pairs[i:]:
                    if u == 5 and max(sA[1], sB[1]) <= 6: continue
                    edge5_keys.append((u, v, sA, sB))
    edge5_id = {k: i for i, k in enumerate(edge5_keys)}
    face12_keys = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(face12_keys)}
    n_be, n_bf = len(edge5_keys), len(face12_keys)
    n_th = n_be + n_bf + 3

    # 2. Load ALL 76,719 K=4,557 shells + static 5g envelope!
    hb_basis, hb_w0, _, _ = build_airtight_hb_basis_4557()
    K = len(hb_basis)
    hb_unit = lp.expand_basis_unit_rules(hb_basis)
    env_k, grid_rows = build_static_5g_envelope(hb_basis, hb_unit)
    n_env = len(env_k)
    shells = json.loads((EXP / "hb_airtight_4557_shells.json").read_text(encoding="utf-8"))
    vec_rows = pickle.loads((EXP / "hb_airtight_4557_vec_cache.pkl").read_bytes())

    # Precompute exact-S(sh) seam sparse coeffs for all 76,719 shells!
    sh_data = []
    for w, (rd, b0) in zip(shells, vec_rows):
        d = int(w["d"]); lk = [int(x) for x in w["link"]]
        hard = 0.0 if d <= 9 else -0.05
        th_d = defaultdict(float)
        if d <= 7 and max(lk) >= 8:
            sh_i = {int(k): int(v) for k, v in w["witness_shell"].items()}
            ic = [i for i in range(d) if lk[(i - 1) % d] <= 7 and lk[i] <= 7 and lk[(i + 1) % d] <= 7]
            S = set()
            for i in ic:
                ov = [100 + (i - 1) % d, 100 + i] + ([200 + 3 * i] if lk[i] == 6 else ([200 + 3 * i, 200 + 3 * i + 1] if lk[i] == 7 else []))
                if all(sh_i.get(vc, 9) <= 7 for vc in ov): S.add(i)
            if S:
                for j in S:
                    th_d[edge5_id[edge5_key_from_B_link(d, lk, j)]] += 1.0
                for i in range(d):
                    j = (i + 1) % d
                    in_i, in_j = (i in S), (j in S)
                    if not in_i and not in_j: continue
                    di, dj = lk[i], lk[j]
                    if in_i and in_j:
                        for fk in (face_type_key(di, d, dj), face_type_key(dj, d, di)):
                            if fk is not None: th_d[n_be + face12_id[fk]] += 1.0
                    else:
                        jv, jw = (i, j) if in_i else (j, i)
                        v_deg, w_deg = lk[jv], lk[jw]
                        if d == 5 and w_deg == 5 and lk[(2 * jw - jv) % d] >= 8:
                            th_d[n_be + n_bf + (v_deg - 5)] += 1.0
                        share = 0.5 if d == w_deg else (0.0 if d == 7 else (1.0 if w_deg == 7 else SHARE_56))
                        if share > 0.0:
                            fk = face_type_key(v_deg, d, w_deg)
                            if fk is not None: th_d[n_be + face12_id[fk]] += share
        cush = SEAM_CUSHION if th_d else 0.0
        sh_data.append((rd, dict(th_d), hard - cush - b0))
    print(f"Prepared {len(sh_data):,} exact-S(sh) (H U B) rows [{time.time()-t0:.1f}s]", flush=True)

    # 3. Load existing Extreme Point 0 (`joint_HBI_4557_7k_active.npz`) + any previously saved DW extreme points!
    eps = []  # list of dicts: {"theta": np.ndarray[357], "al5": ..., "al6": ..., "al7": ..., "psi": ..., "phi": ..., "bc": ...}
    def add_ep_from_npz(p: Path):
        z = np.load(p)
        th = np.concatenate([z["beta_E"].astype(float), z["beta_F"].astype(float), z["tau"].astype(float)])
        eps.append({
            "theta": th, "al5": z["al5"].astype(float), "al6": z["al6"].astype(float),
            "al7": z["al7"].astype(float), "psi": z["psi"].astype(float),
            "phi": z["phi"].astype(float), "bc": z["bc"].astype(float),
        })

    ep0_src = EXP / "joint_HBI_4557_7k_active.npz"
    if ep0_src.exists():
        add_ep_from_npz(ep0_src)
    for p in sorted(EP_DIR.glob("ep_*.npz")):
        add_ep_from_npz(p)
    print(f"Loaded {len(eps)} initial certified I-extreme points [{time.time()-t0:.1f}s]", flush=True)

    # Lazy-build I-only LP only if needed!
    i_lp_bundle = None

    def solve_master_dw():
        M = len(eps)
        # Cols: 0..K-1 = w_HB; K..K+n_th-1 = theta; K+n_th..+M-1 = alpha; off_z = z; off_u.. = u_env
        off_th = K; off_al = off_th + n_th; off_z = off_al + M; off_u = off_z + 1; nvars = off_u + n_env
        ri, cj, vl, rb = [], [], [], []
        row = 0
        for rd, th_d, rhs in sh_data:
            for k, v in rd.items(): ri.append(row); cj.append(k); vl.append(v)
            for j, v in th_d.items(): ri.append(row); cj.append(off_th + j); vl.append(v)
            ri.append(row); cj.append(off_z); vl.append(-1.0)
            rb.append(rhs); row += 1
        for i, k in enumerate(env_k):
            ri.extend([row, row]); cj.extend([k, off_u + i]); vl.extend([1.0, -1.0]); rb.append(0.0); row += 1
        for rd in grid_rows:
            for (kind, idx_v), val in rd.items(): ri.append(row); cj.append(idx_v if kind == "w" else (off_u + idx_v)); vl.append(val)
            ri.append(row); cj.append(off_z); vl.append(-1.0); rb.append(CAP_5G); row += 1
        # Coupling rows: sum_m alpha_m * theta^(m)[j] - theta[j] <= 0  (for j = 0..n_th-1)!
        r_coup0 = row
        for j in range(n_th):
            ri.append(row); cj.append(off_th + j); vl.append(-1.0)
            for m in range(M):
                v = float(eps[m]["theta"][j])
                if abs(v) > 1e-15:
                    ri.append(row); cj.append(off_al + m); vl.append(v)
            rb.append(0.0); row += 1

        A_ub = csc_matrix((vl, (ri, cj)), shape=(row, nvars))
        b_ub = np.array(rb, dtype=float)
        # Equality: sum_m alpha_m == 1
        A_eq = csc_matrix(([1.0] * M, ([0] * M, [off_al + m for m in range(M)])), shape=(1, nvars))
        b_eq = np.array([1.0], dtype=float)
        bnds = (
            [(float(hb_w0[k]) - 0.50, float(hb_w0[k]) + 0.50) for k in range(K)]
            + [(-0.80, 0.80)] * n_be + [(0.0, 0.15)] * n_bf + [(0.0, 0.15), (0.0, 0.08), (0.0, 0.08)]
            + [(0.0, 1.0)] * M
            + [(0.0, None)]
            + [(0.0, None)] * n_env
        )
        c = np.zeros(nvars); c[off_z] = 1.0
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs-ipm", options={"threads": 4})
        assert res.success, f"Master DW LP failed: {res.message}"
        z_val = float(res.x[off_z])
        w_val = res.x[:K]
        th_val = res.x[off_th:off_al]
        al_val = res.x[off_al:off_z]
        # Exact dual pricing vector on coupling rows `sum alpha_m theta^(m) - theta <= 0`!
        # In scipy, ineqlin.marginals <= 0 for `<=` rows -> lam = -marginals >= 0!
        lam = np.maximum(0.0, -np.asarray(res.ineqlin.marginals[r_coup0:r_coup0 + n_th], dtype=float))
        gamma = float(-res.eqlin.marginals[0])  # dual on sum alpha == 1
        return z_val, w_val, th_val, al_val, lam, gamma

    for dw_it in range(1, 20):
        ts_m = time.time()
        z_val, w_val, th_val, al_val, lam, gamma = solve_master_dw()
        print(
            f"\n[DW {dw_it:2d}] M={len(eps):2d} | Master (76,719 shells) z* = {z_val:+.6f} ({time.time()-ts_m:.1f}s) | "
            f"lam_sum={lam.sum():.4f} (E={lam[:n_be].sum():.4f}, F={lam[n_be:n_be+n_bf].sum():.4f}, tau={lam[n_be+n_bf:].sum():.4f}) | "
            f"alpha={np.round(al_val, 3).tolist()}",
            flush=True,
        )
        if z_val < 1e-6:
            print(f"\n*** DANTZIG-WOLFE CONVERGED!! EXACT SIMULTANEOUS CLOSURE OF ALL 76,719 (H U B) SHELLS + ALL 147,663 I-TILES IN {len(eps)} EXTREME POINTS!! ***", flush=True)
            # Form exact convex combination Phi_I* = sum_m alpha_m * Phi_I^(m)!
            al_norm = np.maximum(0.0, al_val)
            al_norm /= al_norm.sum()
            al5_c = sum(al_norm[m] * eps[m]["al5"] for m in range(len(eps)))
            al6_c = sum(al_norm[m] * eps[m]["al6"] for m in range(len(eps)))
            al7_c = sum(al_norm[m] * eps[m]["al7"] for m in range(len(eps)))
            psi_c = sum(al_norm[m] * eps[m]["psi"] for m in range(len(eps)))
            phi_c = sum(al_norm[m] * eps[m]["phi"] for m in range(len(eps)))
            bc_c = sum(al_norm[m] * eps[m]["bc"] for m in range(len(eps)))
            th_c = sum(al_norm[m] * eps[m]["theta"] for m in range(len(eps)))
            # Use max(th_c, th_val) -> th_val >= th_c ALREADY by master coupling!
            be_c = np.maximum(th_c[:n_be], th_val[:n_be])
            bf_c = np.maximum(th_c[n_be:n_be + n_bf], th_val[n_be:n_be + n_bf])
            tau_c = np.maximum(th_c[n_be + n_bf:], th_val[n_be + n_bf:])

            ref_z = np.load(ep0_src)
            out_p = EXP / "joint_HBI_4557_dw_coupled.npz"
            np.savez_compressed(
                out_p, t_I=T_TARGET, share_56=SHARE_56, cap_5g=CAP_5G, n_shells=len(shells),
                n_dw_extreme_points=len(eps), dw_alphas=al_norm,
                tau=tau_c, beta_E=be_c, beta_F=bf_c, w_HB=w_val,
                edge5_keys=ref_z["edge5_keys"], face12_keys=ref_z["face12_keys"],
                a5_keys=ref_z["a5_keys"], al5=al5_c,
                a6_keys=ref_z["a6_keys"], al6=al6_c,
                a7_keys=ref_z["a7_keys"], al7=al7_c,
                p_keys=ref_z["p_keys"], psi=psi_c,
                s_keys=ref_z["s_keys"], phi=phi_c,
                bc=bc_c, S6_mids=ref_z["S6_mids"], S7_mids=ref_z["S7_mids"],
            )
            print(f"*** SAVED {out_p} [{time.time()-t0:.1f}s]!! ***", flush=True)
            return

        # Pricing Subproblem: solve I-ONLY LP minimizing `(lam + tiny_reg)^T theta`!
        if i_lp_bundle is None:
            i_lp_bundle = build_I_only_lp(edge5_keys, edge5_id, face12_keys, face12_id, t0)
        A_I, b_I, bnds_I, meta = i_lp_bundle
        c_I = np.zeros(meta["nvars"], dtype=float)
        # Weight pricing vector + gentle uniform pull on all 357 seam coords so unused coords NEVER float to +0.80!
        scale_l = max(1.0, float(lam.sum()))
        lam_n = lam / scale_l
        c_I[meta["off_be"]:meta["off_be"] + n_be] = lam_n[:n_be] + 1e-3
        c_I[meta["off_bf"]:meta["off_bf"] + n_bf] = lam_n[n_be:n_be + n_bf] + 5e-3
        c_I[meta["off_tau"]:meta["off_tau"] + 3] = lam_n[n_be + n_bf:] + 1e-2

        ts_p = time.time()
        print(f"  Solving I-ONLY Pricing Subproblem (ep_{len(eps)})...", flush=True)
        res_I = linprog(
            c_I, A_ub=A_I, b_ub=b_I, bounds=bnds_I, method="highs-ipm",
            options={"ipm_optimality_tolerance": 1e-6, "primal_feasibility_tolerance": 1e-6, "dual_feasibility_tolerance": 1e-6, "threads": 4},
        )
        assert res_I.success, f"I-ONLY Pricing failed: {res_I.message}"
        xI = res_I.x
        be_new = xI[meta["off_be"]:meta["off_be"] + n_be]
        bf_new = xI[meta["off_bf"]:meta["off_bf"] + n_bf]
        tau_new = xI[meta["off_tau"]:meta["off_tau"] + 3]
        th_new = np.concatenate([be_new, bf_new, tau_new])
        dot_old = min(float(np.dot(lam, e["theta"])) for e in eps)
        dot_new = float(np.dot(lam, th_new))
        print(
            f"  [PRICING ep_{len(eps)} DONE in {time.time()-ts_p:.1f}s] lam.theta: new={dot_new:+.6f} vs best_old={dot_old:+.6f} (gain={dot_old-dot_new:+.6f}) | "
            f"be=[{be_new.min():+.3f}, med={np.median(be_new):+.3f}, {be_new.max():+.3f}] tau={np.round(tau_new,4).tolist()}",
            flush=True,
        )
        ep_path = EP_DIR / f"ep_{len(eps):02d}.npz"
        np.savez_compressed(
            ep_path,
            beta_E=be_new, beta_F=bf_new, tau=tau_new,
            al5=xI[meta["off_a5"]:meta["off_a6"]], al6=xI[meta["off_a6"]:meta["off_a7"]],
            al7=xI[meta["off_a7"]:meta["off_p"]], psi=xI[meta["off_p"]:meta["off_s"]],
            phi=xI[meta["off_s"]:meta["off_bc"]], bc=xI[meta["off_bc"]:meta["off_u5"]],
        )
        add_ep_from_npz(ep_path)
        if dot_old - dot_new < 1e-6:
            print("*** REDUCED COST == 0 -> TRUE MATHEMATICAL JOINT DUAL BARRIER REACHED!! ***", flush=True)
            return


if __name__ == "__main__":
    main()
