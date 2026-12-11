#!/usr/bin/env python3
"""
FAST PURE-FEASIBILITY (`c_obj == 0`, ZERO SLACK COLS, ZERO SIMPLEX POLISHING!)
MASTER JOINT `(H U B) + I` COUPLED LP VIA EXACT 357-DIM CLAMPING-INVARIANT 5-GRAM SEAM!

Why `c_obj == 0` is 10x faster than `task-2560`:
  - `task-2560` ALREADY proved an exact `Pr: 0(0)` feasible point exists at `sum(xi) == 0, sum(z_HB) == 0`,
    hitting `Pr: 0(0)` in 58 min, then spending 4 hours polishing the degenerate `1e-4 * sum(tau)` tie-breaker.
  - With `c_obj == 0` identically and ZERO `xi_s` / `z_HB_r` slack columns (-70,000 columns!):
    1. Every primal feasible basis has `Du: 0(0)` AUTOMATICALLY -> HiGHS terminates `Status 7: Optimal`
       IMMEDIATELY upon reaching `Pr: 0(0)` with ZERO degenerate simplex polishing!
    2. Saves the COMPLETE simultaneous `(w_HB, beta_E[342], beta_F[12], tau[3], al5, al6, al7, psi, phi, bc)`
       solution ready for 13-second zero-float exact-Z verification on `I` AND global exact-Z closure on `H U B`!

Usage:
  python3 solve_joint_HBI_pure_feas.py [SHELL_JSON=step2o_shell_cache.json] [T_TARGET=-0.0002] [ADD_FAN2=0] [RAD9_567=0.07] [OUT_TAG=15k]
"""
from __future__ import annotations

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import itertools
import json
from pathlib import Path
import sys
import time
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
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2b_negative_slack_d89_and_lmax8 as s2b
import test_HB_rsst8_bridge as br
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


def _hb_vec_worker(args):
    items, hb_unit, rsst8_by_du, edge5_id, face12_id, share_56 = args
    out = []
    for d, lk, sh_i in items:
        fit = gfp._make_sym_fitter(d, lk)
        tot = 0.0
        if d <= 7:
            for i in range(d):
                for rl in rsst8_by_du.get(d, ()):
                    f = fit(True, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot -= f[0] / 10.0
        for i in range(d):
            L = lk[i]
            if L <= 7:
                for rl in rsst8_by_du.get(L, ()):
                    f = fit(False, i, rl)
                    if f is not None and all(lo <= sh_i.get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                        tot += f[0] / 10.0
        b0 = float(6 - d) + tot
        hard = 0.0 if d <= 9 else -0.05
        vec = lp.eval_basis_on_shell(hb_unit, d, lk, sh_i)
        w_dict = {int(k): float(vec[k]) for k in np.nonzero(vec)[0]}

        if d >= 8 or max(lk) <= 7:
            out.append((w_dict, {}, {}, {}, hard - b0))
            continue
        ic = [i for i in range(d) if lk[(i - 1) % d] <= 7 and lk[i] <= 7 and lk[(i + 1) % d] <= 7]
        if not ic:
            out.append((w_dict, {}, {}, {}, hard - b0))
            continue
        seen_seams = set()
        for mask in range(1 << len(ic)):
            S = {ic[b] for b in range(len(ic)) if (mask >> b) & 1}
            be_d = defaultdict(float); bf_d = defaultdict(float); tau_d = defaultdict(float)
            for j in S:
                be_d[edge5_id[edge5_key_from_B_link(d, lk, j)]] += 1.0
            for i in range(d):
                j = (i + 1) % d
                in_i, in_j = (i in S), (j in S)
                if not in_i and not in_j: continue
                di, dj = lk[i], lk[j]
                if in_i and in_j:
                    for fk in (face_type_key(di, d, dj), face_type_key(dj, d, di)):
                        if fk is not None: bf_d[face12_id[fk]] += 1.0
                else:
                    jv, jw = (i, j) if in_i else (j, i)
                    v_deg, w_deg = lk[jv], lk[jw]
                    if d == 5 and w_deg == 5 and lk[(2 * jw - jv) % d] >= 8:
                        tau_d[v_deg - 5] += 1.0
                    if d == w_deg: share = 0.5
                    elif d == 7: share = 0.0
                    elif w_deg == 7: share = 1.0
                    elif d == 5 and w_deg == 6: share = share_56
                    else: share = 1.0 - share_56
                    if share > 0.0:
                        fk = face_type_key(v_deg, d, w_deg)
                        if fk is not None: bf_d[face12_id[fk]] += share
            sig = (tuple(sorted(be_d.items())), tuple(sorted(bf_d.items())), tuple(sorted(tau_d.items())))
            if sig not in seen_seams:
                seen_seams.add(sig)
                # Tiny -5e-5 rounding cushion on non-empty seam rows (never on S == empty / flat torus!)
                cush = 0.00005 if S else 0.0
                out.append((w_dict, dict(be_d), dict(bf_d), dict(tau_d), hard - cush - b0))
    return out


def build_hb_basis_with_opt_fan(base_sc, open_lmax8, add_fan2=False):
    hb_basis, hb_w0, n_H, _ = br.build_clean_HB_basis(base_sc, open_lmax8, allow_free_phi_BI=False)
    if not add_fan2:
        return hb_basis, hb_w0
    _, basis0, w0_vec0 = s2b.build_compact_dist01_basis(base_sc, open_lmax8)
    seen = {lp.schema_key(sc) for sc in hb_basis}
    b_list = list(hb_basis); w_list = list(hb_w0)
    for sc, w0 in zip(basis0, w0_vec0):
        # Strictly H-touching fan2_to8 (`sp[2] == 8`, ZERO I-coupling!)
        if any(c[0] == ".sp" and c[1][0] == 2 and c[1][1] == 8 for c in sc[3]):
            k = lp.schema_key(sc)
            if k not in seen and lp.check_schema_b2_valid(sc):
                seen.add(k); b_list.append(sc); w_list.append(float(w0))
    return b_list, np.array(w_list, dtype=float)


def main():
    t0 = time.time()
    SHELL_NAME = sys.argv[1] if len(sys.argv) > 1 else "step2o_shell_cache.json"
    T_TARGET = float(sys.argv[2]) if len(sys.argv) > 2 else -0.0002
    ADD_FAN2 = bool(int(sys.argv[3])) if len(sys.argv) > 3 else False
    RAD9_567 = float(sys.argv[4]) if len(sys.argv) > 4 else 0.07
    OUT_TAG = sys.argv[5] if len(sys.argv) > 5 else "15k"
    SHARE_56 = 0.5
    print(f"=== PURE-FEASIBILITY (c==0!) MASTER JOINT (H U B)+I LP: shells={SHELL_NAME}, t_I={T_TARGET}, fan2={ADD_FAN2}, rad9={RAD9_567}, tag={OUT_TAG} ===", flush=True)

    edge5_keys = []
    for u in (5, 6, 7):
        for v in (5, 6, 7):
            pairs = [(p, t) for p in (5, 6, 7) for t in (5, 6, 7)]
            for i, sA in enumerate(pairs):
                for sB in pairs[i:]:
                    if u == 5 and max(sA[1], sB[1]) <= 6: continue
                    edge5_keys.append((u, v, sA, sB))
    edge5_id = {k: i for i, k in enumerate(edge5_keys)}
    n_be = len(edge5_keys)

    face12_keys = sorted({
        face_type_key(a, b, c)
        for a in (5, 6, 7) for b in (5, 6, 7) for c in range(b, 8)
        if face_type_key(a, b, c) is not None
    })
    face12_id = {k: i for i, k in enumerate(face12_keys)}
    n_bf = len(face12_keys)

    f1_res = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json", encoding="utf-8"))
    base_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in f1_res["final_schemas"]]
    shells = json.loads((EXP / SHELL_NAME).read_text(encoding="utf-8"))

    rsst8_rls = ev.expand_signed_schemas(br.build_phi_rsst8_schemas())
    rsst8_by_du = defaultdict(list)
    for rl in rsst8_rls: rsst8_by_du[rl[0]].append(rl)
    rsst8_plain = {k: list(v) for k, v in rsst8_by_du.items()}

    hb_basis, hb_w0 = build_hb_basis_with_opt_fan(base_sc, pump["open_lmax8"], add_fan2=ADD_FAN2)
    # Airtight check: EVERY schema in hb_basis MUST guarantee BOTH endpoints in H U B (ZERO firing on (B,I) or (I,I)!)
    for idx_s, sc in enumerate(hb_basis):
        ach, nU, _, conds = sc
        assert (nU >= 8) or any(k == ".sp" and v[0] in (1, 2, 3) and v[1] >= 8 for k, v in conds), f"Leaky schema {idx_s}: {sc}"
    n_H = len(hb_basis)
    hb_unit = lp.expand_basis_unit_rules(hb_basis)
    hb_is9 = [bool([v for k, v in s[3] if k == ".sp" and v[0] == 2 and v[2] >= 9]) for s in hb_basis]
    print(f"Vectorizing {len(shells):,} H U B shells (K_HB={n_H}, 2 workers)...", flush=True)

    to_eval = [(int(w["d"]), [int(x) for x in w["link"]], {int(k): int(v) for k, v in w["witness_shell"].items()}) for w in shells]
    chunks = [to_eval[i::2] for i in range(2)]
    hb_rows_data = []
    with ProcessPoolExecutor(max_workers=2) as ex:
        for part in ex.map(_hb_vec_worker, [(c, hb_unit, rsst8_plain, edge5_id, face12_id, SHARE_56) for c in chunks if c]):
            hb_rows_data.extend(part)
    n_hb_rows = len(hb_rows_data)
    print(f"Built {n_hb_rows:,} exact (H U B, I-subset) rows [{time.time()-t0:.1f}s]", flush=True)

    # Build dist==2-sound clamped-I block (147,663 tiles)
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
    seam_bc_rows = []  # (s10_idx, ek_id, r8, bc_idx) for E_BC / REV_E_BC darts crossing (I -> B)
    for i, sk in enumerate(s10_keys):
        if int(sk[1]) == 5 and max(int(sk[4]), int(sk[5])) <= 6: continue
        ek_id = edge5_id[edge5_key_from_s10(sk)]
        r8 = phi_rsst8(sk)
        seam_spokes.append((i, ek_id, r8))
        # Check if either orientation of sk matches E_BC or REV_E_BC!
        sk_t = tuple(int(x) for x in sk)
        for s_o in (sk_t, (sk_t[0], sk_t[1], sk_t[3], sk_t[2], sk_t[5], sk_t[4], sk_t[7], sk_t[6], sk_t[9], sk_t[8])):
            e10 = (s_o[0], s_o[1], s_o[2], s_o[3], s_o[4], s_o[5], s_o[6], s_o[7],
                   s_o[8] if s_o[2] == 5 else 0, s_o[9] if s_o[3] == 5 else 0)
            if e10 in E_BC:
                seam_bc_rows.append((i, ek_id, r8, 0))
                seam_bc_rows.append((i, ek_id, r8, 1))
                break
            if e10 in REV_E_BC:
                seam_bc_rows.append((i, ek_id, r8, 2))
                seam_bc_rows.append((i, ek_id, r8, 3))
                break
    n_se = len(seam_spokes) + len(seam_bc_rows)

    all_fkeys = a5_keys + a6_keys + a7_keys + p_keys
    face_bounds = []; face_couple = []
    for cf, k in enumerate(all_fkeys):
        fk = face_type_key(int(k[0]), int(k[1]), int(k[2]))
        if fk is None: face_bounds.append((0.0, 0.20))
        else:
            face_bounds.append((-0.15, 0.20))
            face_couple.append((cf, face12_id[fk]))
    n_fc = len(face_couple)

    # PURE FEASIBILITY LAYOUT (ZERO xi, ZERO z_HB -> 70,000 fewer columns!)
    off_a5 = 0; off_a6 = na5; off_a7 = off_a6 + na6; off_p = off_a7 + na7; off_s = off_p + npsi
    off_bc = off_s + ns; off_u5 = off_bc + 4; off_u6 = off_u5 + n5; off_u7 = off_u6 + n6
    off_tau = off_u7 + n7; off_be = off_tau + 3; off_bf = off_be + n_be; off_hb = off_bf + n_bf
    base_nvars = off_hb + n_H; nvars = base_nvars + bf5_v + bf6_v + bf7_v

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

    # HARD seam edge coupling: -phi[s] - beta_E[ek] <= -phi_rsst8(s), PLUS exact E_BC/REV_E_BC seam rows!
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

    # HARD seam face coupling: -f[cf] - beta_F[fk] <= 0
    Fi, Fj, Fv = [], [], []
    for ri, (cf, fk_id) in enumerate(face_couple):
        Fi.extend((ri, ri)); Fj.extend((cf, off_bf + fk_id)); Fv.extend((-1.0, -1.0))
    A_fc = coo_matrix((Fv, (Fi, Fj)), shape=(n_fc, nvars)).tocsr()

    # HARD H U B rows: row_w . w_HB + seam . theta <= rhs
    Hi, Hj, Hv = [], [], []
    b_hb = np.empty(n_hb_rows, dtype=np.float64)
    for ri, (wd, bed, bfd, taud, rhs) in enumerate(hb_rows_data):
        for k, v in wd.items(): Hi.append(ri); Hj.append(off_hb + k); Hv.append(v)
        for k, v in bed.items(): Hi.append(ri); Hj.append(off_be + k); Hv.append(v)
        for k, v in bfd.items(): Hi.append(ri); Hj.append(off_bf + k); Hv.append(v)
        for k, v in taud.items(): Hi.append(ri); Hj.append(off_tau + k); Hv.append(v)
        b_hb[ri] = rhs
    A_hb = coo_matrix((Hv, (Hi, Hj)), shape=(n_hb_rows, nvars)).tocsr()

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

    A = vstack([A_c, A_e5, A_e6, A_e7, A_d, A_bc, A_se, A_fc, A_hb, A_t, A_u5, A_u6, A_u7, A_b5, A_b6, A_b7], format="csc")
    b = np.concatenate([
        np.zeros(nc), np.zeros(ne5), np.zeros(ne6), np.zeros(ne7), np.zeros(nd), np.zeros(3), b_se,
        np.zeros(n_fc), b_hb, b_nl, b_u5, b_u6, b_u7, b_b5, b_b6, b_b7,
    ])

    hb_bnds = []
    for k in range(n_H):
        nu = hb_basis[k][1]
        rhi = (0.25 if nu == 8 else (RAD9_567 if (nu == 5 or abs(hb_w0[k]) > 1e-9) else 0.12)) if hb_is9[k] else 0.50
        hb_bnds.append((float(hb_w0[k]) - 0.50, float(hb_w0[k]) + rhi))

    bnds = (
        face_bounds
        + [(-2.0, 2.0)] * ns
        + [(-0.05, 0.05)] * 4
        + [(None, None)] * (n5 + n6 + n7)
        + [(0.0, 0.15), (0.0, 0.08), (0.0, 0.08)]
        + [(-0.80, 0.80)] * n_be
        + [(0.0, 0.15)] * n_bf
        + hb_bnds
        + [(None, None)] * (bf5_v + bf6_v + bf7_v)
    )
    # EXACT ZERO OBJECTIVE => Du == 0(0) AUTOMATICALLY upon Pr: 0(0) -> INSTANT TERMINATION!
    c_obj = np.zeros(nvars)

    print(f"Assembled PURE-FEAS JOINT LP: shape={A.shape}, nnz={A.nnz:,} [{time.time()-t0:.1f}s]...", flush=True)
    ts = time.time()
    res = linprog(
        c_obj, A_ub=A, b_ub=b, bounds=bnds, method="highs-ipm",
        options={"ipm_optimality_tolerance": 1e-6, "dual_feasibility_tolerance": 1e-6, "primal_feasibility_tolerance": 1e-6, "disp": True},
    )
    print(f"\nHiGHS finished in {time.time()-ts:.1f}s | status={res.status} | obj={res.fun} | msg={res.message}", flush=True)
    if res.x is not None and res.success:
        be_v = res.x[off_be:off_be + n_be]
        bf_v = res.x[off_bf:off_bf + n_bf]
        tau_v = res.x[off_tau:off_tau + 3].tolist()
        print(f"*** HISTORIC PURE-FEASIBILITY OPTIMAL!! ***", flush=True)
        print(f"  tau_55q8        : {tau_v}", flush=True)
        print(f"  beta_F (12)     : " + ", ".join(f"{face12_keys[i]}={bf_v[i]:.4f}" for i in range(n_bf)), flush=True)
        print(f"  beta_E (342)    : min={be_v.min():+.4f}, median={np.median(be_v):+.4f}, max={be_v.max():+.4f}", flush=True)
        out_p = EXP / f"joint_HBI_357_purefeas_{OUT_TAG}.npz"
        np.savez_compressed(
            out_p, t_I=T_TARGET, share_56=SHARE_56, add_fan2=int(ADD_FAN2), rad9_567=RAD9_567,
            tau=np.array(tau_v), beta_E=be_v, beta_F=bf_v, w_HB=res.x[off_hb:off_hb + n_H],
            edge5_keys=np.array([[k[0], k[1], k[2][0], k[2][1], k[3][0], k[3][1]] for k in edge5_keys], dtype=np.int16),
            face12_keys=np.array(face12_keys, dtype=np.int16),
            a5_keys=np.array(a5_keys, dtype=np.int16), al5=res.x[off_a5:off_a6],
            a6_keys=np.array(a6_keys, dtype=np.int16), al6=res.x[off_a6:off_a7],
            a7_keys=np.array(a7_keys, dtype=np.int16), al7=res.x[off_a7:off_p],
            p_keys=np.array(p_keys, dtype=np.int16), psi=res.x[off_p:off_s],
            s_keys=np.array(s10_keys, dtype=np.int16), phi=res.x[off_s:off_bc],
            bc=res.x[off_bc:off_u5],
            S6_mids=np.array(sorted(S6_orig), dtype=np.int32),
            S7_mids=np.array(sorted(S7_orig), dtype=np.int32),
        )
        print(f"*** SAVED {out_p}!! ***", flush=True)


if __name__ == "__main__":
    main()
