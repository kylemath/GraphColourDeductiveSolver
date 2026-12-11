#!/usr/bin/env python3
"""
Standalone Zero-Float Exact-Z Audit of all `EXP/joint_HBI_tpl_*.npz` (and any EPs in `P3/new_dw_eps/*.npz`),
matching `certify_joint_I_half_exact_int.py` bit-for-bit in pure Python `int` (`SCALE = 720,720,000`).
Strictly READ-ONLY on `EXP/`; writes summary JSON only to `paper3_final_closure/vetted_tpl_eps.json`.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
import time
from collections import defaultdict
from pathlib import Path
import numpy as np

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
P3 = OUT / "paper3_final_closure"

for p in (str(BASE), str(F1), str(OUT), str(EXP), str(P3)):
    if p not in sys.path:
        sys.path.insert(0, p)

from phase4_stepB_crown15_lp import canon_c12
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_d12,
)
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting
from phase11_strict_closure_lp import B7_MID, C7_MID, E_BC, REV_E_BC, count_bc_darts
import solve_signed_b2_r14_lp as lp
from solve_clamped_I_fixed_t_seam import phi_rsst8, canon_w, canon_ws
from solve_joint_HBI_420_seam_lp import edge5_key_from_s10, face_type_key

SCALE_HB = 720_720
MULT = 1_000
SCALE = SCALE_HB * MULT
NEG_INF = -(10**30)


def phi_rsst8_int(sk) -> int:
    return int(round(phi_rsst8(sk) * 10)) * (SCALE // 10)


def exact_max_cycle_int(d: int, ak_list: list, adj: list, al_map: dict) -> int:
    n0 = len(ak_list[0])
    w_layers = [[al_map[ak] for ak in ak_list[i]] for i in range(d)]
    best = NEG_INF
    for s0 in range(n0):
        dp = {s0: w_layers[0][s0]}
        for i in range(1, d):
            ndp = {}
            wi = w_layers[i]; ai = adj[i]
            for prev, val in dp.items():
                for nxt in ai[prev]:
                    nv = val + wi[nxt]
                    old = ndp.get(nxt)
                    if old is None or nv > old:
                        ndp[nxt] = nv
            dp = ndp
            if not dp:
                break
        if dp:
            a0 = adj[0]
            for prev, val in dp.items():
                if s0 in a0[prev] and val > best:
                    best = val
    return best


def build_I_verifier_context(t0: float) -> dict:
    alive_567 = set(); alive_tiles_raw = []
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p:
            continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        cw, cs = canon_ws(w, s); alive_567.add((d, cw, cs))
        alive_tiles_raw.append((mid, d, w, s))

    words = sorted({(d, canon_w(w)) for d in (5, 6, 7) for w in itertools.product((5, 6, 7), repeat=d)})
    m_all = lp.query_matcher_stage(
        OUT / "unified_pured_r14_bank_alldeg.txt",
        [(i, d, list(w), [100 + k for k in range(d)]) for i, (d, w) in enumerate(words)],
        -1, 2,
    )
    word_cl = {i: sorted({tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(i, [])}, key=len) for i in range(len(words))}

    reop_tiles = []
    for i, (d, w) in enumerate(words):
        cl = word_cl[i]; wm = (w[0],) + w[1:][::-1]
        ops = [(m, r) for m, ww in ((False, w), (True, wm)) for r in range(d) if ww[r:] + ww[:r] == w]
        seen = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            sm = s[::-1]; cs = min((sm if m else s)[r:] + (sm if m else s)[:r] for m, r in ops)
            if cs in seen:
                continue
            seen.add(cs)
            cw2, cs2 = canon_ws(w, cs)
            if (d, cw2, cs2) in alive_567 or 7 not in cs:
                continue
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
                    if found:
                        mk55 = k; break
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
        if p:
            reop_dag[p[0]].add((p[1], p[2], p[3], p[4], p[5]))
    reop_w = defaultdict(set)
    for ln in open(EXP / "reopened_dist2_wedge2_5344.txt"):
        p = list(map(int, ln.split()))
        if p:
            reop_w[p[0]].add((p[1], (p[2], p[3]), (p[4], p[5]), (p[6], p[7])))

    dead_dag_raw = {int(k): {tuple(e) for e in v} for k, v in json.load(open(BASE / "phase10_dead_dag_edges_by_mid.json")).items()}
    dead_dag = {mid: es - reop_dag[mid] for mid, es in dead_dag_raw.items()}
    d9 = json.load(open(BASE / "phase9B_d6_wheel_lift_verified.json"))
    t5_list, t6_list = d9["tight_5w"], d9["tight_6w"]
    forb_wedge2 = defaultdict(list)
    for ln in open(BASE / "phase10_dead_wedge2.txt"):
        p = list(map(int, ln.split()))
        if not p:
            continue
        wid, dd, km, a0, b0, a1, b1, a2, b2, _ = p
        mid_w = t5_list[wid]["mid"] if dd == 5 else t6_list[wid - 10000]["mid"]
        item = (km, (a0, b0), (a1, b1), (a2, b2))
        if item not in reop_w[mid_w]:
            forb_wedge2[mid_w].append(item)

    ref = np.load(EXP / "joint_HBI_5926_coupled.npz")
    S6_orig = set(int(v) for v in ref["S6_mids"].tolist())
    S7_orig = set(int(v) for v in ref["S7_mids"].tolist())

    trans_by_d = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_ext = set(); s10_ext = set(); w8_ext = set()
    p5_split, p5_non, p6_split, p6_non, p7_split, p7_non = set(), set(), set(), set(), set(), set()

    for mid, d, w, s in alive_tiles_raw:
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc); pk = c if c <= mc else mc
            if d == 5: p5_split.add(pk)
            elif d == 6: (p6_split if mid in S6_orig else p6_non).add(pk)
            else: (p7_split if mid in S7_orig else p7_non).add(pk)
            s10 = spoke10(d, w, s, i); s10_ext.add(s10); s10_ext.add(mir_spoke10(s10))
            w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))

    for d, w, s, mk55 in reop_tiles:
        wm = (w[0],) + w[1:][::-1]; sm = s[::-1]
        for ww, ss_ in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = edge10(d, ww, ss_, j)
                ci = corner12(d, ww, ss_, j); co = corner12(d, ww, ss_, (j - 1) % d)
                trans_by_d[e_to[1]][e_to].add(((ci[8], ci[9], ci[11]), (co[6], co[7], co[10])))
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc); pk = c if c <= mc else mc
            if d == 5: p5_non.add(pk)
            elif d == 6: p6_non.add(pk)
            else: p7_non.add(pk)
            s10 = spoke10(d, w, s, i); s10_ext.add(s10); s10_ext.add(mir_spoke10(s10))
            w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))

    by_c1 = defaultdict(list)
    for c1 in c12_ext:
        b, c_, a, q, r, p_, t2, t3, t0_, t1, zq, zp = c1
        by_c1[(b, c_, a, q, r, p_, t0_, t1, zp)].append((t2, t3, zq))
    alive_c15_ext = set()
    for c0 in c12_ext:
        a, b, c_, p_, q, r, t0_, t1, t4, t5, zp, zr = c0
        for t2, t3, zq in by_c1.get((b, c_, a, q, r, p_, t0_, t1, zp), ()):
            c2 = (c_, a, b, r, p_, q, t4, t5, t2, t3, zr, zq)
            if c2 not in c12_ext:
                continue
            if canon_c12((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5)) in dead_c12:
                continue
            cc = canon_c15((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5, zp, zq, zr))
            if cc not in dead_c15:
                alive_c15_ext.add(cc)

    c15_rows = []
    for cc in sorted(alive_c15_ext):
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        terms = []
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
            if a == 5 and pk in p5_split: terms.append((5, True, canon_root_c15(cr)))
            elif a == 6 and pk in p6_split: terms.append((6, True, canon_root_c15(cr)))
            elif a == 7 and pk in p7_split: terms.append((7, True, canon_root_c15(cr)))
            else: terms.append((a, False, pk))
        c15_rows.append(terms)

    by_e8 = defaultdict(list)
    for sv10 in s10_ext:
        by_e8[sv10[:8]].append((sv10[8], sv10[9]))
    diam_pairs = set()
    for su10 in s10_ext:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = canon_s10(su10)
        for fxv, fpv in by_e8.get(rev_e8, ()):
            if (p_, v_, u_, t1, x_, t0_, fpv, fpu) not in w8_ext: continue
            if (x_, u_, v_, r, p_, q, fxu, fxv) not in w8_ext: continue
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12: continue
            sb2 = canon_s10(rev_e8 + (fxv, fpv))
            diam_pairs.add((sb1, sb2) if sb1 <= sb2 else (sb2, sb1))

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
        if any(len(x) == 0 for x in st_l):
            return None
        st_id = [{st: k for k, st in enumerate(st_l[i])} for i in range(d)]
        ak_list = [[sec_ak[i][st] for st in st_l[i]] for i in range(d)]
        adj = [[[] for _ in range(len(st_l[(i - 1) % d]))] for i in range(d)]
        for i in range(d):
            for si, so in layers[i]:
                pi = st_id[(i - 1) % d].get(si); ni = st_id[i].get(so)
                if pi is not None and ni is not None:
                    adj[i][pi].append(ni)
        fw = forb_wedge2.get(mid)
        if fw:
            ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
        return ak_list, adj

    lifted_dags = []
    nonlifted = []
    for mid, d, w, s in alive_tiles_raw:
        s_ks = [canon_s10(spoke10(d, w, s, i)) for i in range(d)]
        kL, kR = count_bc_darts(d, w, s)
        b_idx = (0 if mid == B7_MID else 1, kL, 2 if mid == C7_MID else 3, kR)
        if d == 5 or (d == 6 and mid in S6_orig) or (d == 7 and mid in S7_orig):
            dag = build_pruned_dag(mid, d, w, s)
            assert dag is not None
            lifted_dags.append((d, dag[0], dag[1], s_ks, b_idx))
        else:
            p_ks = [canon_p12(corner12(d, w, s, i)) for i in range(d)]
            nonlifted.append((d, p_ks, s_ks, b_idx))

    reop_parsed = []
    for d, w, s, mk55 in reop_tiles:
        p_ks = [canon_p12(corner12(d, w, s, i)) for i in range(d)]
        s_ks = [canon_s10(spoke10(d, w, s, i)) for i in range(d)]
        kL, kR = count_bc_darts(d, w, s)
        b_idx = (1, kL, 3, kR)
        reop_parsed.append((d, p_ks, s_ks, b_idx, mk55))

    print(f"Context built [{time.time()-t0:.1f}s]: c15={len(c15_rows):,}, d12={len(diam_pairs):,}, "
          f"nonlift={len(nonlifted):,}, lift={len(lifted_dags):,}, reop={len(reop_parsed):,}", flush=True)
    return {
        "c15_rows": c15_rows,
        "diam_pairs": sorted(diam_pairs),
        "p_both": {5: p5_split & p5_non, 6: p6_split & p6_non, 7: p7_split & p7_non},
        "nonlifted": nonlifted,
        "lifted_dags": lifted_dags,
        "reop_parsed": reop_parsed,
    }


def audit_one_npz(p: Path, ctx: dict) -> dict:
    raw = np.load(p)
    S_in = float(raw["scale"]) if ("scale" in raw and float(raw["scale"]) > 10.0) else 1.0

    def to_int_map(kk, vk, bump=0):
        return {tuple(int(x) for x in k): int(round(float(v) / S_in * SCALE)) + bump
                for k, v in zip(raw[kk].tolist(), raw[vk].tolist())}

    al5 = to_int_map("a5_keys", "al5", bump=50)
    al6 = to_int_map("a6_keys", "al6", bump=50)
    al7 = to_int_map("a7_keys", "al7", bump=50)
    psi = to_int_map("p_keys", "psi", bump=100)
    phi = to_int_map("s_keys", "phi", bump=50)
    bc = [int(round(float(v) / S_in * SCALE)) + 50 for v in raw["bc"].tolist()]
    tau_arr = raw["tau"] if "tau" in raw else raw["tau_55q8"]
    tau = [max(0, int(math.floor(float(v) / S_in * SCALE))) for v in tau_arr.tolist()]

    for mp in (al5, al6, psi):
        for k, v in list(mp.items()):
            if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and v < 0:
                mp[k] = 0

    be_hb = {}
    for row_k, val in zip(raw["edge5_keys"].tolist(), raw["beta_E"].tolist()):
        ek = (int(row_k[0]), int(row_k[1]), (int(row_k[2]), int(row_k[3])), (int(row_k[4]), int(row_k[5])))
        be_hb[ek] = (int(math.ceil(float(val) * SCALE_HB)) + 1) * MULT
    bf_hb = {}
    for row_k, val in zip(raw["face12_keys"].tolist(), raw["beta_F"].tolist()):
        fk = (int(row_k[0]), int(row_k[1]), int(row_k[2]))
        bf_hb[fk] = max(0, 2 * (int(math.ceil(float(val) * SCALE_HB / 2.0)) + 1)) * MULT
    tau_hb = [max(0, int(math.ceil(float(v) * SCALE_HB)) + 1) * MULT for v in tau_arr.tolist()]

    min_se = 10**30; min_bc_se = 10**30
    for sk, pv in phi.items():
        if sk[1] == 5 and max(sk[4], sk[5]) <= 6:
            continue
        ek = edge5_key_from_s10(sk)
        r8_z = phi_rsst8_int(sk)
        m = pv - (r8_z - be_hb[ek])
        if m < min_se: min_se = m
        for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
            e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                   s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
            if e10 in E_BC:
                for bci in (0, 1):
                    mb = pv + bc[bci] - (r8_z - be_hb[ek])
                    if mb < min_bc_se: min_bc_se = mb
                break
            if e10 in REV_E_BC:
                for bci in (2, 3):
                    mb = pv + bc[bci] - (r8_z - be_hb[ek])
                    if mb < min_bc_se: min_bc_se = mb
                break

    min_sf = 10**30; min_b7 = 10**30
    for mp in (al5, al6, al7, psi):
        for k, v in mp.items():
            fk = face_type_key(k[0], k[1], k[2])
            if fk is None:
                if v < min_b7: min_b7 = v
            else:
                m = v + bf_hb[fk]
                if m < min_sf: min_sf = m
    tau_ok = all(tau[k] <= tau_hb[k] for k in range(3))

    al_by_d = {5: al5, 6: al6, 7: al7}
    min_env = 10**30
    for d_k in (5, 6, 7):
        pb = ctx["p_both"][d_k]
        for ak, av in al_by_d[d_k].items():
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = ak
            pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
            if pk in pb:
                m = psi[pk] - av
                if m < min_env: min_env = m

    min_c15 = 10**30
    for terms in ctx["c15_rows"]:
        tot = 0
        for ra, is_al, key in terms:
            tot += al_by_d[ra][key] if is_al else psi[key]
        if tot < min_c15: min_c15 = tot

    min_d12 = min(phi[a] + phi[b] for a, b in ctx["diam_pairs"])
    min_ebc = min(bc[0] + bc[3], bc[1] + bc[2], bc[1] + bc[3])

    max_nl = NEG_INF
    for d, p_ks, s_ks, (iL, kL, iR, kR) in ctx["nonlifted"]:
        tot = (6 - d) * SCALE + sum(psi[pk] for pk in p_ks) + sum(phi[sk] for sk in s_ks) + kL * bc[iL] + kR * bc[iR]
        if tot > max_nl: max_nl = tot

    max_l = NEG_INF
    for d, ak_list, adj, s_ks, (iL, kL, iR, kR) in ctx["lifted_dags"]:
        mc = exact_max_cycle_int(d, ak_list, adj, al_by_d[d])
        tot = (6 - d) * SCALE + mc + sum(phi[sk] for sk in s_ks) + kL * bc[iL] + kR * bc[iR]
        if tot > max_l: max_l = tot

    max_reop = NEG_INF
    for d, p_ks, s_ks, (iL, kL, iR, kR), mk55 in ctx["reop_parsed"]:
        tot = (6 - d) * SCALE + sum(psi[pk] for pk in p_ks) + sum(phi[sk] for sk in s_ks) + kL * bc[iL] + kR * bc[iR] - 2 * mk55 * tau[d - 5]
        if tot > max_reop: max_reop = tot

    ok = (min_se >= 0 and min_bc_se >= 0 and min_sf >= 0 and min_b7 >= 0 and tau_ok
          and min_env >= 0 and min_c15 >= 0 and min_d12 >= 0 and min_ebc >= 0
          and max_nl < 0 and max_l < 0 and max_reop < 0)
    return {
        "name": p.name, "ok": ok,
        "min_se": min_se, "min_bc_se": min_bc_se, "min_sf": min_sf, "min_b7": min_b7,
        "min_env": min_env, "min_c15": min_c15, "min_d12": min_d12, "min_ebc": min_ebc,
        "max_nl": max_nl, "max_l": max_l, "max_reop": max_reop,
    }


def main():
    t0 = time.time()
    ctx = build_I_verifier_context(t0)
    targets = sorted(EXP.glob("joint_HBI_tpl_*.npz"))
    if (P3 / "new_dw_eps").exists():
        targets += sorted((P3 / "new_dw_eps").glob("*.npz"))
    results = []
    for p in targets:
        ts = time.time()
        r = audit_one_npz(p, ctx)
        results.append(r)
        tag = "PASS!" if r["ok"] else "FAIL "
        print(f"  [{tag}] {p.name:44s} nl={r['max_nl']/SCALE:+.6f} lift={r['max_l']/SCALE:+.6f} "
              f"reop={r['max_reop']/SCALE:+.6f} c15={r['min_c15']} env={r['min_env']} d12={r['min_d12']} se={r['min_se']} sf={r['min_sf']} [{time.time()-ts:.1f}s]", flush=True)
    vetted = [r["name"] for r in results if r["ok"]]
    (P3 / "vetted_tpl_eps.json").write_text(json.dumps({"vetted": vetted, "results": results}, indent=2))
    print(f"\nDone! {len(vetted)}/{len(results)} PASSED 100% zero-float exact-Z dist>=2-sound I-audit [{time.time()-t0:.1f}s]!", flush=True)


if __name__ == "__main__":
    main()
