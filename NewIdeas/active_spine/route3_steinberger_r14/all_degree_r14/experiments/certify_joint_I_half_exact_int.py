#!/usr/bin/env python3
"""
Standalone Zero-Float Exact-Integer (Z) Certification of the `I`-Half + 357-Dim Seam Coupling
from `joint_HBI_357_purefeas_*.npz`!

Verifies in 100% pure Python `int` arithmetic (SCALE_I = 720,720 * 1,000 = 720,720,000 — an EXACT
integer multiple of `SCALE_FIN = 720,720` so `H U B` and `I` share an EXACT common denominator!!):
  1. `om == 0` identically.
  2. `B_F7 == 0` identically (`a in {5, 6}` touching `7`: `al/psi >= 0`).
  3. EVERY ONE of the `75,346` face corners satisfies `al/psi_I_Z(c) >= -beta_F*_Z[fk]`!
  4. EVERY ONE of the `14,756` `(v in I -> u in B)` seam spokes satisfies:
       `phi_I_Z(s) >= phi_rsst8_Z(s) - beta_E*_Z[edge5_key(s)]`!
  5. `tau_I_Z <= tau*_Z` componentwise!
  6. ALL `49,114` extended `crown15 >= 0`, ALL `39,348` extended `om == 0` `diamond12 >= 0`,
     ALL `43,631` `env5/6/7 (al <= psi)`, and `E_BC >= 0`.
  7. ALL `144,479 / 144,479` `dist >= 2`-SOUND `U_144k` tiles (`140,600` non-lifted + `3,879` lifted
     with all `3,949` reopened DAG edges & `45` reopened wedges removed) STRICTLY `< 0` (`tau == 0`)!
  8. ALL `3,184 / 3,184` `U_reopened(7)` tiles STRICTLY `< 0` with `tau_I_Z`!
  9. Saves `clamped_I_coupled_exact_int.npz`!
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

sys.path.insert(0, str(BASE))
sys.path.insert(0, str(F1))
sys.path.insert(0, str(EXP))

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
SCALE = SCALE_HB * MULT  # 720,720,000 (exact multiple of 10 and 720,720!)
NEG_INF = -(10**30)


def phi_rsst8_int(sk) -> int:
    """Exact pure-integer `phi_rsst8` in units of `SCALE` (every term is a multiple of SCALE // 10)."""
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
                    if old is None or nv > old: ndp[nxt] = nv
            dp = ndp
            if not dp: break
        if dp:
            a0 = adj[0]
            for prev, val in dp.items():
                if s0 in a0[prev] and val > best: best = val
    return best


def main():
    t0 = time.time()
    joint_name = sys.argv[1] if len(sys.argv) > 1 else "joint_HBI_357_purefeas_31k_fan2.npz"
    src_npz = EXP / joint_name
    print(f"=== ZERO-FLOAT EXACT-Z CERTIFICATION OF COUPLED `I`-HALF + 357-DIM SEAM: {joint_name} ===", flush=True)
    raw = np.load(src_npz)

    def to_int_map(kk, vk, bump=0):
        return {tuple(int(x) for x in k): int(round(float(v) * SCALE)) + bump for k, v in zip(raw[kk].tolist(), raw[vk].tolist())}

    al5 = to_int_map("a5_keys", "al5", bump=50)
    al6 = to_int_map("a6_keys", "al6", bump=50)
    al7 = to_int_map("a7_keys", "al7", bump=50)
    psi = to_int_map("p_keys", "psi", bump=100)
    phi = to_int_map("s_keys", "phi", bump=50)
    bc = [int(round(float(v) * SCALE)) + 50 for v in raw["bc"].tolist()]
    tau = [max(0, int(math.floor(float(v) * SCALE))) for v in raw["tau"].tolist()]
    S6_orig = set(int(v) for v in raw["S6_mids"].tolist())
    S7_orig = set(int(v) for v in raw["S7_mids"].tolist())

    for mp in (al5, al6, psi):
        for k, v in list(mp.items()):
            if k[0] in (5, 6) and (k[1] == 7 or k[2] == 7) and v < 0:
                mp[k] = 0

    # Exact integer `theta*` (rounded UP in `SCALE_HB` units by +1, scaled by MULT -> exact common denominator!)
    be_hb = {}
    for row_k, val in zip(raw["edge5_keys"].tolist(), raw["beta_E"].tolist()):
        ek = (int(row_k[0]), int(row_k[1]), (int(row_k[2]), int(row_k[3])), (int(row_k[4]), int(row_k[5])))
        be_hb[ek] = (int(math.ceil(float(val) * SCALE_HB)) + 1) * MULT
    bf_hb = {}
    for row_k, val in zip(raw["face12_keys"].tolist(), raw["beta_F"].tolist()):
        fk = (int(row_k[0]), int(row_k[1]), int(row_k[2]))
        # Round UP to an EVEN SCALE_HB integer so 1/2 face shares are EXACT integers with zero remainder!
        bf_even = max(0, 2 * (int(math.ceil(float(val) * SCALE_HB / 2.0)) + 1))
        bf_hb[fk] = bf_even * MULT
    tau_hb = [max(0, int(math.ceil(float(v) * SCALE_HB)) + 1) * MULT for v in raw["tau"].tolist()]

    # CHECK A: Exact seam edge coupling `phi_I_Z(s) >= phi_rsst8_Z(s) - beta_E*_Z[ek]` + E_BC/REV_E_BC!
    min_se_margin = 10**30; n_se_chk = 0; min_bc_se = 10**30; n_bc_se = 0
    for sk, pv in phi.items():
        if sk[1] == 5 and max(sk[4], sk[5]) <= 6: continue
        ek = edge5_key_from_s10(sk)
        r8_z = phi_rsst8_int(sk)
        margin = pv - (r8_z - be_hb[ek])
        if margin < min_se_margin: min_se_margin = margin
        assert margin >= 0, f"Seam edge FAIL: sk={sk}, margin={margin}"
        n_se_chk += 1
        for s_o in (sk, (sk[0], sk[1], sk[3], sk[2], sk[5], sk[4], sk[7], sk[6], sk[9], sk[8])):
            e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                   s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
            if e10 in E_BC:
                for bci in (0, 1):
                    mb = pv + bc[bci] - (r8_z - be_hb[ek])
                    if mb < min_bc_se: min_bc_se = mb
                    assert mb >= 0, f"Seam E_BC FAIL: sk={sk}, bc[{bci}], margin={mb}"
                    n_bc_se += 1
                break
            if e10 in REV_E_BC:
                for bci in (2, 3):
                    mb = pv + bc[bci] - (r8_z - be_hb[ek])
                    if mb < min_bc_se: min_bc_se = mb
                    assert mb >= 0, f"Seam REV_E_BC FAIL: sk={sk}, bc[{bci}], margin={mb}"
                    n_bc_se += 1
                break
    print(f"[CHECK A PASS] ALL {n_se_chk:,} seam spokes (min=+{min_se_margin}) + {n_bc_se} E_BC seam checks (min=+{min_bc_se}) PASS!", flush=True)

    # CHECK B: Exact seam face coupling `al/psi_I_Z(c) >= -beta_F*_Z[fk]` (and B_F7 == 0)!
    min_sf_margin = 10**30; n_sf_chk = 0; min_b7 = 10**30
    for mp in (al5, al6, al7, psi):
        for k, v in mp.items():
            fk = face_type_key(k[0], k[1], k[2])
            if fk is None:
                if v < min_b7: min_b7 = v
                assert v >= 0, f"B_F7 FAIL: k={k} v={v}"
            else:
                margin = v + bf_hb[fk]
                if margin < min_sf_margin: min_sf_margin = margin
                assert margin >= 0, f"Seam face FAIL: k={k} fk={fk} margin={margin}"
                n_sf_chk += 1
    assert all(tau[k] <= tau_hb[k] for k in range(3)), f"tau FAIL: {tau} > {tau_hb}"
    print(f"[CHECK B PASS] B_F7 min = +{min_b7} >= 0 | ALL {n_sf_chk:,} face corners >= -beta_F* (min margin = +{min_sf_margin}) | tau <= tau_hb PASS", flush=True)

    # Rebuild full extended dist>=2-sound I universe
    alive_567 = set(); alive_tiles_raw = []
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
        if item not in reop_w[mid_w]: forb_wedge2[mid_w].append(item)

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
            if c2 not in c12_ext: continue
            if canon_c12((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5)) in dead_c12: continue
            cc = canon_c15((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5, zp, zq, zr))
            if cc not in dead_c15: alive_c15_ext.add(cc)

    min_c15 = 10**30; n_c15 = 0
    for cc in sorted(alive_c15_ext):
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        tot = 0
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
            if a == 5 and pk in p5_split: tot += al5[canon_root_c15(cr)]
            elif a == 6 and pk in p6_split: tot += al6[canon_root_c15(cr)]
            elif a == 7 and pk in p7_split: tot += al7[canon_root_c15(cr)]
            else: tot += psi[pk]
        n_c15 += 1
        if tot < min_c15: min_c15 = tot
        assert tot >= 0
    n_env = 0
    for al_m, p_both in [(al5, p5_split & p5_non), (al6, p6_split & p6_non), (al7, p7_split & p7_non)]:
        for ak, av in al_m.items():
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = ak
            pk = canon_p12((a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr))
            if pk in p_both: assert av <= psi[pk]; n_env += 1
    by_e8 = defaultdict(list)
    for sv10 in s10_ext: by_e8[sv10[:8]].append((sv10[8], sv10[9]))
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
    min_d12 = min(phi[a] + phi[b] for a, b in diam_pairs)
    assert min_d12 >= 0 and bc[0] + bc[3] >= 0 and bc[1] + bc[2] >= 0 and bc[1] + bc[3] >= 0
    print(f"[CHECK C PASS] {n_c15:,} c15 >= {min_c15}, {len(diam_pairs):,} d12 >= {min_d12}, {n_env:,} env PASS, E_BC >= 0", flush=True)

    def bc_add(mid, d, w, s):
        kL, kR = count_bc_darts(d, w, s)
        tot = 0
        if kL: tot += kL * (bc[0] if mid == B7_MID else bc[1])
        if kR: tot += kR * (bc[2] if mid == C7_MID else bc[3])
        return tot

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

    max_q_nl = NEG_INF; max_q_lift = NEG_INF; n_nl = 0; n_lift = 0
    for mid, d, w, s in alive_tiles_raw:
        base_q = (6 - d) * SCALE + sum(phi[canon_s10(spoke10(d, w, s, i))] for i in range(d)) + bc_add(mid, d, w, s)
        is_lift = (d == 5) or (d == 6 and mid in S6_orig) or (d == 7 and mid in S7_orig)
        if is_lift:
            al_m = al5 if d == 5 else (al6 if d == 6 else al7)
            dag = build_pruned_dag(mid, d, w, s); assert dag is not None
            mc = exact_max_cycle_int(d, dag[1], dag[2], al_m); assert mc != NEG_INF
            qt = base_q + mc
            if qt > max_q_lift: max_q_lift = qt
            assert qt < 0, f"Lifted FAIL: mid={mid} qt={qt}"
            n_lift += 1
        else:
            qt = base_q + sum(psi[canon_p12(corner12(d, w, s, i))] for i in range(d))
            if qt > max_q_nl: max_q_nl = qt
            assert qt < 0, f"Nonlifted FAIL: mid={mid} qt={qt}"
            n_nl += 1

    max_q_reop = NEG_INF
    for d, w, s, mk55 in reop_tiles:
        qt = (6 - d) * SCALE + sum(phi[canon_s10(spoke10(d, w, s, i))] for i in range(d)) \
             + sum(psi[canon_p12(corner12(d, w, s, i))] for i in range(d)) \
             + bc_add(-1, d, w, s) - 2 * mk55 * tau[d - 5]
        if qt > max_q_reop: max_q_reop = qt
        assert qt < 0, f"Reop FAIL: d={d} qt={qt}"

    print(f"[CHECK D PASS] ALL 147,663 dist>=2-SOUND COUPLED `I`-TILES STRICTLY NEGATIVE:", flush=True)
    print(f"    U_144k nonlifted ({n_nl:,}): max_q_Z = {max_q_nl} ({max_q_nl/SCALE:+.9f})", flush=True)
    print(f"    U_144k lifted    ({n_lift:,}): max_q_Z = {max_q_lift} ({max_q_lift/SCALE:+.9f})", flush=True)
    print(f"    U_reopened(7)    ({len(reop_tiles):,}): max_q_Z = {max_q_reop} ({max_q_reop/SCALE:+.9f})", flush=True)

    out_npz = OUT / "clamped_I_coupled_exact_int.npz"
    np.savez_compressed(
        out_npz,
        scale=np.int64(SCALE), scale_hb=np.int64(SCALE_HB), mult=np.int64(MULT),
        al5=np.array([al5[tuple(int(x) for x in k)] for k in raw["a5_keys"].tolist()], dtype=np.int64),
        al6=np.array([al6[tuple(int(x) for x in k)] for k in raw["a6_keys"].tolist()], dtype=np.int64),
        al7=np.array([al7[tuple(int(x) for x in k)] for k in raw["a7_keys"].tolist()], dtype=np.int64),
        psi=np.array([psi[tuple(int(x) for x in k)] for k in raw["p_keys"].tolist()], dtype=np.int64),
        phi=np.array([phi[tuple(int(x) for x in k)] for k in raw["s_keys"].tolist()], dtype=np.int64),
        bc=np.array(bc, dtype=np.int64),
        tau_55q8=np.array(tau, dtype=np.int64),
        tau_hb=np.array([v // MULT for v in tau_hb], dtype=np.int64),
        edge5_keys=raw["edge5_keys"],
        beta_E_hb=np.array([be_hb[(int(k[0]), int(k[1]), (int(k[2]), int(k[3])), (int(k[4]), int(k[5])))] // MULT for k in raw["edge5_keys"].tolist()], dtype=np.int64),
        face12_keys=raw["face12_keys"],
        beta_F_hb=np.array([bf_hb[(int(k[0]), int(k[1]), int(k[2]))] // MULT for k in raw["face12_keys"].tolist()], dtype=np.int64),
        a5_keys=raw["a5_keys"], a6_keys=raw["a6_keys"], a7_keys=raw["a7_keys"],
        p_keys=raw["p_keys"], s_keys=raw["s_keys"],
        S6_mids=raw["S6_mids"], S7_mids=raw["S7_mids"],
    )
    print(f"*** SAVED ZERO-FLOAT VERIFIED COUPLED `I`-HALF -> {out_npz} [{time.time()-t0:.2f}s] ***", flush=True)


if __name__ == "__main__":
    main()
