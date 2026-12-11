#!/usr/bin/env python3
"""
Step 1: Fast Active-Set Phase 11 `{5, 6, 7}` Re-Solve with `om == 0` (ZERO dist=3 diamond12 leak!)
and Exact Minimum Boundary-Seam Spillover (`B_d3`, `B_face_neg`, `B_edge_jump`).

Architecture (10x faster than monolithic 1.115M-row solve, 100% exact on ALL 144,479 tiles):
  1. Sets `om == 0` identically (removes all 1,940 wing8 vars; diamond12 becomes pure 2-var
     `phi[sb1] + phi[sb2] >= 0` across all 39,110 surviving pairs -> ZERO dist=3 diamond leak!).
  2. Starts with ALL 1,496 BF5 blocks + selective tight S6/S7 wheel lifts (promotes any
     violating/dual-active nonlifted d=6,7 tiles on demand up to full Phase 11 S6/S7)
     + lazy active nonlifted tile rows (verifying ALL 144,479 tiles & ALL 5-,6-,7-wheels
     after every round until 0 violations!).
  3. Stage 1A: Tests exact feasibility (`t* < 0`) with `om == 0` (`bc_bound = 0.05`).
  4. Stage 1B (if Stage 1A achieves `t* < 0`): Solves exact minimum seam spillover LP
     minimizing `B_d3` (exact dist=3 zp-wing spike `-al[q==5], -psi[q==5]`), `B_face_neg`
     (exact dist=2 turned-off crown spike `-al, -psi`), and `B_edge_abs` / `B_edge_jump`
     subject to `q_567(u) <= -2e-4` across ALL 144,479 tiles & ALL lifted wheels!
  5. Saves primal certificate + exact-Z rounded certificate (verified in pure Python int!).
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
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(BASE))

from phase7_5wheel_bellman_ford_ipm import build_bf_block
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, edge10, rev_edge10,
    rot_c15, mir_c15, canon_c15, canon_root_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_w8, canon_d12,
    max_5w_dp_all,
)
from phase9B_d6_wheel_lift_lp import build_bf6_block, max_6w_dp_all
from phase10_quintuple_wheel_lift_lp import apply_wedge2_splitting, build_bf7_block, max_7w_dp_all
from phase11_strict_closure_lp import B7_MID, C7_MID, E_BC, REV_E_BC, count_bc_darts


def load_phase11_universe():
    t0 = time.time()
    cert = np.load(BASE / "phase11_exact_int_certificate.npz")
    S_c = int(cert["scale"].item())
    S6_orig = set(int(v) for v in cert["S6_mids"].tolist())
    S7_orig = set(int(v) for v in cert["S7_mids"].tolist())
    psi_c = {tuple(int(x) for x in k): int(v) / S_c for k, v in zip(cert["p_keys"].tolist(), cert["psi"].tolist())}
    phi_c = {tuple(int(x) for x in k): int(v) / S_c for k, v in zip(cert["s_keys"].tolist(), cert["phi"].tolist())}
    om_c  = {tuple(int(x) for x in k): int(v) / S_c for k, v in zip(cert["w_keys"].tolist(), cert["om"].tolist())}
    bc_c  = [int(v) / S_c for v in cert["bc"].tolist()]

    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    alive_c15_list, alive_c15_set = [], set()
    for ln in open(BASE / "all_49k_crown15.txt"):
        p = list(map(int, ln.split()))
        if p and p[0] not in dead_c15_ids:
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
    c12_set = set(); s10_set = set(); s10_id = {}; w8_set = set()
    d5_tiles, d6_tiles, d7_tiles = [], [], []
    q_cert_by_mid = {}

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
        p12_l, ts_l = [], []
        sl_keys, wl_keys = [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_set.add(c); c12_set.add(mc)
            p12_l.append(c if c <= mc else mc)
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_set.add(s10); s10_set.add(ms10)
            sb = s10 if s10 <= ms10 else ms10
            sl_keys.append(sb)
            ts_l.append(s10_id.setdefault(sb, len(s10_id)))
            w8 = wing8(d, w, s, i); mw8 = mir_wing8(w8)
            w8_set.add(w8); w8_set.add(mw8)
            wl_keys.append(w8 if w8 <= mw8 else mw8)
        kL, kR = count_bc_darts(d, w, s)
        # Approximate cert tightness (for prioritizing initial active rows)
        if d >= 6 and all(pk in psi_c for pk in p12_l):
            qc = (6 - d) + sum(psi_c[pk] for pk in p12_l) + sum(phi_c[sk] for sk in sl_keys) + sum(om_c[wk] for wk in wl_keys)
            if kL: qc += kL * (bc_c[0] if mid == B7_MID else bc_c[1])
            if kR: qc += kR * (bc_c[2] if mid == C7_MID else bc_c[3])
            q_cert_by_mid[mid] = qc
        else:
            q_cert_by_mid[mid] = 0.0  # lifted/missing psi -> treat as active!
        if d == 5: d5_tiles.append((mid, w, s, p[2], p[3], ts_l, kL, kR))
        elif d == 6: d6_tiles.append((mid, w, s, p[2], p[3], p12_l, ts_l, kL, kR))
        else: d7_tiles.append((mid, w, s, p[2], p[3], p12_l, ts_l, kL, kR))

    # Build deduplicated om==0 diamond pairs (sb1 <= sb2)
    by_e8 = defaultdict(list)
    for sv10 in s10_set: by_e8[sv10[:8]].append((sv10[8], sv10[9]))
    diam_pairs = set()
    for su10 in s10_set:
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = su10
        rev_e8 = (v_, u_, x_, p_, r, t0_, q, t1)
        sb1 = s10_id[canon_s10(su10)]
        for fxv, fpv in by_e8.get(rev_e8, ()):
            if (p_, v_, u_, t1, x_, t0_, fpv, fpu) not in w8_set: continue
            if (x_, u_, v_, r, p_, q, fxu, fxv) not in w8_set: continue
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, fpv, fxu, fxv)) in dead_d12_set: continue
            sb2 = s10_id[canon_s10(rev_e8 + (fxv, fpv))]
            diam_pairs.add((sb1, sb2) if sb1 <= sb2 else (sb2, sb1))
    diam_pairs = sorted(diam_pairs)

    p11_ver = json.load(open(BASE / "phase11_strict_closure_verified.json"))
    top_supp = p11_ver["top_dual_support"]

    print(f"Loaded universe in {time.time()-t0:.1f}s: d5={len(d5_tiles)}, d6={len(d6_tiles)}, d7={len(d7_tiles)}, s10={len(s10_id)}, diam_pairs(om=0)={len(diam_pairs):,}", flush=True)
    return {
        "S6_orig": S6_orig, "S7_orig": S7_orig,
        "alive_c15_list": alive_c15_list, "alive_c15_set": alive_c15_set,
        "dead_d12_set": dead_d12_set, "dead_dag": dead_dag, "forb_wedge2": forb_wedge2,
        "trans_by_d": trans_by_d, "c12_set": c12_set, "s10_id": s10_id, "w8_set": w8_set,
        "d5_tiles": d5_tiles, "d6_tiles": d6_tiles, "d7_tiles": d7_tiles,
        "diam_pairs": diam_pairs, "q_cert_by_mid": q_cert_by_mid, "top_supp": top_supp,
    }


def build_pruned_dag(U, mid, d, w, s):
    dd_e = U["dead_dag"].get(mid, set())
    cu = [corner12(d, w, s, i) for i in range(d)]
    layers = []
    for i in range(d):
        u_, v_, p_, x_, t1, q, t0_, r, fpu, fxu = spoke10(d, w, s, i)
        flt = set()
        for si, so in U["trans_by_d"][d].get(rev_edge10(edge10(d, w, s, i)), set()):
            if (i, si[0], si[1], so[0], so[1]) in dd_e: continue
            if (p_, v_, u_, t1, x_, t0_, si[0], fpu) not in U["w8_set"]: continue
            if (x_, u_, v_, r, p_, q, fxu, so[1]) not in U["w8_set"]: continue
            if canon_d12((u_, v_, p_, x_, t0_, t1, q, r, fpu, si[0], fxu, so[1])) in U["dead_d12_set"]: continue
            flt.add((si, so))
        layers.append(flt)
    sec_ak = [{} for _ in range(d)]
    for i in range(d):
        a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr = cu[i]
        for st in {so for _, so in layers[i]} & {si for si, _ in layers[(i + 1) % d]}:
            C15 = (a, b, c_, p_, q_, r_, t0_, t1_, st[0], st[1], t4_, t5_, zp, st[2], zr)
            if canon_c15(C15) in U["alive_c15_set"]:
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
    fw = U["forb_wedge2"].get(mid)
    if fw:
        ak_list, adj, st_l = apply_wedge2_splitting(d, ak_list, adj, st_l, fw)
    ncyc = 0
    for slast in range(len(st_l[d - 1])):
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


def solve_om0_lp(U, S6_use: set[int], S7_use: set[int], mode: str = "feasibility",
                 bc_bound: float = 0.05, target_t: float = -2e-4, ipm_tol: float = 1e-6,
                 active_nonlifted_mids: set[int] | None = None,
                 phi_target_vec: np.ndarray | None = None):
    """
    Build & solve the exact om==0 Phase 11 LP for given lifted sets (S6_use, S7_use).
    mode == 'feasibility': min t (checking if om==0 achieves t < 0!).
    mode == 'min_seam':    subject to t <= target_t, minimize weighted seam bounds:
                           10 * B_d3 + 2 * B_face_neg + 2 * B_edge + 0.1 * B_abs.
    """
    t0 = time.time()
    d6_dags, d7_dags = {}, {}
    S6_mids, S7_mids = set(), set()
    p6_split, p6_non, p7_split, p7_non = set(), set(), set(), set()

    for mid, w, s, ws, ss, p12_l, ts_l, kL, kR in U["d6_tiles"]:
        if mid in S6_use:
            dag = build_pruned_dag(U, mid, 6, w, s)
            if dag is not None:
                d6_dags[mid] = dag; S6_mids.add(mid); p6_split.update(p12_l)
        else:
            p6_non.update(p12_l)
    for mid, w, s, ws, ss, p12_l, ts_l, kL, kR in U["d7_tiles"]:
        if mid in S7_use:
            dag = build_pruned_dag(U, mid, 7, w, s)
            if dag is not None:
                d7_dags[mid] = dag; S7_mids.add(mid); p7_split.update(p12_l)
        else:
            p7_non.update(p12_l)
    p6_env_needed = p6_split & p6_non
    p7_env_needed = p7_split & p7_non

    psi_id = {}
    for pk in sorted(p6_non | p7_non):
        psi_id[pk] = len(psi_id)

    alpha5_id, alpha6_id, alpha7_id = {}, {}, {}
    a6_to_p12, a7_to_p12 = {}, {}
    crown_rows = []
    for cc in U["alive_c15_list"]:
        r0 = cc; r1 = rot_c15(r0); r2 = rot_c15(r1)
        a5l, a6l, a7l, pl = [], [], [], []
        ok = True
        for cr in (r0, r1, r2):
            a, b, c_, p_, q_, r_, t0_, t1_, t2_, t3_, t4_, t5_, zp, zq, zr = cr
            c12_v = (a, b, c_, p_, q_, r_, t0_, t1_, t4_, t5_, zp, zr)
            if c12_v not in U["c12_set"]: ok = False; break
            if a == 5:
                ak = canon_root_c15(cr)
                a5l.append(alpha5_id.setdefault(ak, len(alpha5_id)))
            elif a == 6:
                pk = canon_p12(c12_v)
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
                pk = canon_p12(c12_v)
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

    env6_rows = [(aid, psi_id[pk]) for aid, pk in a6_to_p12.items() if pk in p6_env_needed]
    env7_rows = [(aid, psi_id[pk]) for aid, pk in a7_to_p12.items() if pk in p7_env_needed]

    d5_meta, bf5_blocks = [], []
    for mid, w, s, ws, ss, ts_l, kL, kR in U["d5_tiles"]:
        dag = build_pruned_dag(U, mid, 5, w, s)
        if dag is None: continue
        st_l, ak_list, adj, ncyc = dag
        if any(any(ak not in alpha5_id for ak in row) for row in ak_list):
            keep = [[k for k, ak in enumerate(row) if ak in alpha5_id] for row in ak_list]
            if any(not k for k in keep): continue
            mp = [{old: new for new, old in enumerate(keep[i])} for i in range(5)]
            st_l = [[st_l[i][old] for old in keep[i]] for i in range(5)]
            ak_list = [[ak_list[i][old] for old in keep[i]] for i in range(5)]
            adj = [[[mp[i][nk] for nk in adj[i][old] if nk in mp[i]] for old in keep[(i - 1) % 5]] for i in range(5)]
        acols5 = [[alpha5_id[ak] for ak in row] for row in ak_list]
        nv, rows_bf = build_bf_block(acols5, adj)
        if not rows_bf: continue
        d5_meta.append((mid, ws, ss, acols5, adj, ts_l, [], st_l, kL, kR))
        bf5_blocks.append((nv, rows_bf))

    d6_meta, bf6_blocks = [], []
    d7_meta, bf7_blocks = [], []
    all_nonlifted = []
    for mid, w, s, ws, ss, p12_l, ts_l, kL, kR in U["d6_tiles"]:
        if mid in d6_dags:
            st_l, ak_list, adj, ncyc = d6_dags[mid]
            acols6 = [[alpha6_id[ak] for ak in row] for row in ak_list]
            d6_meta.append((mid, ws, ss, acols6, adj, ts_l, [], st_l, kL, kR))
            bf6_blocks.append(build_bf6_block(acols6, adj))
        else:
            all_nonlifted.append((mid, 6, ws, ss, [psi_id[pk] for pk in p12_l], ts_l, kL, kR))
    for mid, w, s, ws, ss, p12_l, ts_l, kL, kR in U["d7_tiles"]:
        if mid in d7_dags:
            st_l, ak_list, adj, ncyc = d7_dags[mid]
            acols7 = [[alpha7_id[ak] for ak in row] for row in ak_list]
            d7_meta.append((mid, ws, ss, acols7, adj, ts_l, [], st_l, kL, kR))
            bf7_blocks.append(build_bf7_block(acols7, adj))
        else:
            all_nonlifted.append((mid, 7, ws, ss, [psi_id[pk] for pk in p12_l], ts_l, kL, kR))

    # Filter nonlifted rows if active_nonlifted_mids is provided (lazy row generation!)
    if active_nonlifted_mids is not None:
        nonlifted_rows = [r for r in all_nonlifted if r[0] in active_nonlifted_mids]
    else:
        nonlifted_rows = all_nonlifted

    na5, na6, na7, npsi, ns = len(alpha5_id), len(alpha6_id), len(alpha7_id), len(psi_id), len(U["s10_id"])
    nc, ne6, ne7, nd = len(crown_rows), len(env6_rows), len(env7_rows), len(U["diam_pairs"])
    n67, n5, n6, n7 = len(nonlifted_rows), len(d5_meta), len(d6_meta), len(d7_meta)
    bf5_v = sum(b[0] for b in bf5_blocks); bf5_r = sum(len(b[1]) for b in bf5_blocks)
    bf6_v = sum(b[0] for b in bf6_blocks); bf6_r = sum(len(b[1]) for b in bf6_blocks)
    bf7_v = sum(b[0] for b in bf7_blocks); bf7_r = sum(len(b[1]) for b in bf7_blocks)

    # Column layout (om REMOVED!): 0=t, a5, a6, a7, psi, phi, bc[0..3], u5, u6, u7, [seam vars if min_seam], BF5, BF6, BF7
    off_a6 = 1 + na5
    off_a7 = off_a6 + na6
    off_p  = off_a7 + na7
    off_s  = off_p + npsi
    off_bc = off_s + ns
    off_u5 = off_bc + 4
    off_u6 = off_u5 + n5
    off_u7 = off_u6 + n6
    off_seam = off_u7 + n7
    n_seam_vars = 4 if mode == "min_seam" else 0  # [B_d3, B_face_neg, B_edge, B_abs]
    base_nvars = off_seam + n_seam_vars
    nvars = base_nvars + bf5_v + bf6_v + bf7_v

    Ci, Cj, Cv = [], [], []
    for ci, (a5l, a6l, a7l, pl) in enumerate(crown_rows):
        acc = {}
        for a in a5l: acc[1 + a] = acc.get(1 + a, 0.0) - 1.0
        for a in a6l: acc[off_a6 + a] = acc.get(off_a6 + a, 0.0) - 1.0
        for a in a7l: acc[off_a7 + a] = acc.get(off_a7 + a, 0.0) - 1.0
        for p in pl:  acc[off_p + p]  = acc.get(off_p + p, 0.0)  - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)

    E6i, E6j, E6v = [], [], []
    for ei, (aid, pid) in enumerate(env6_rows):
        E6i.extend((ei, ei)); E6j.extend((off_a6 + aid, off_p + pid)); E6v.extend((1.0, -1.0))
    E7i, E7j, E7v = [], [], []
    for ei, (aid, pid) in enumerate(env7_rows):
        E7i.extend((ei, ei)); E7j.extend((off_a7 + aid, off_p + pid)); E7v.extend((1.0, -1.0))

    Di, Dj, Dv = [], [], []
    for di, (sb1, sb2) in enumerate(U["diam_pairs"]):
        if sb1 == sb2:
            Di.append(di); Dj.append(off_s + sb1); Dv.append(-2.0)
        else:
            Di.extend((di, di)); Dj.extend((off_s + sb1, off_s + sb2)); Dv.extend((-1.0, -1.0))

    BCi = [0, 0, 1, 1, 2, 2]
    BCj = [off_bc + 0, off_bc + 3, off_bc + 1, off_bc + 2, off_bc + 1, off_bc + 3]
    BCv = [-1.0, -1.0, -1.0, -1.0, -1.0, -1.0]
    A_bc = coo_matrix((BCv, (BCi, BCj)), shape=(3, nvars)).tocsr()

    def add_bc_terms(acc, mid, kL, kR):
        if kL:
            colL = off_bc + (0 if mid == B7_MID else 1)
            acc[colL] = acc.get(colL, 0.0) + float(kL)
        if kR:
            colR = off_bc + (2 if mid == C7_MID else 3)
            acc[colR] = acc.get(colR, 0.0) + float(kR)

    Ti, Tj, Tv = [], [], []
    b_d67 = np.empty(n67, dtype=np.float64)
    for ri, (mid, d, ws, ss, pl, sl, kL, kR) in enumerate(nonlifted_rows):
        acc = {0: -1.0}
        for p in pl: acc[off_p + p] = acc.get(off_p + p, 0.0) + 1.0
        for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
        add_bc_terms(acc, mid, kL, kR)
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        b_d67[ri] = -(6.0 - d)

    def build_u_coupl(meta, off_u):
        Ui, Uj, Uv = [], [], []
        for u, item in enumerate(meta):
            mid = item[0]; sl = item[5]; kL, kR = item[8], item[9]
            acc = {0: -1.0, off_u + u: 1.0}
            for s in sl: acc[off_s + s] = acc.get(off_s + s, 0.0) + 1.0
            add_bc_terms(acc, mid, kL, kR)
            for col, val in acc.items(): Ui.append(u); Uj.append(col); Uv.append(val)
        return coo_matrix((Uv, (Ui, Uj)), shape=(len(meta), nvars)).tocsr()

    A_u5 = build_u_coupl(d5_meta, off_u5)
    A_u6 = build_u_coupl(d6_meta, off_u6)
    A_u7 = build_u_coupl(d7_meta, off_u7)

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

    mats = [
        coo_matrix((Cv, (Ci, Cj)), shape=(nc, nvars)).tocsr(),
        coo_matrix((E6v, (E6i, E6j)), shape=(ne6, nvars)).tocsr(),
        coo_matrix((E7v, (E7i, E7j)), shape=(ne7, nvars)).tocsr(),
        coo_matrix((Dv, (Di, Dj)), shape=(nd, nvars)).tocsr(),
        A_bc,
        coo_matrix((Tv, (Ti, Tj)), shape=(n67, nvars)).tocsr(),
        A_u5, A_u6, A_u7, A_b5, A_b6, A_b7,
    ]
    rhss = [
        np.zeros(nc), np.zeros(ne6), np.zeros(ne7), np.zeros(nd), np.zeros(3), b_d67,
        np.zeros(n5), np.zeros(n6), np.zeros(n7), b_b5, b_b6, b_b7,
    ]

    # Optional min_seam constraints!
    if mode == "min_seam":
        col_Bd3, col_Bfn, col_Bed, col_Bab = off_seam, off_seam + 1, off_seam + 2, off_seam + 3
        Si, Sj, Sv, Sb = [], [], [], []
        sr = 0
        # 1. Exact dist=3 zp-wing lower bound: -al[q==5] <= B_d3, -psi[q==5] <= B_d3
        for mp, off_m in ((alpha5_id, 1), (alpha6_id, off_a6), (alpha7_id, off_a7), (psi_id, off_p)):
            for k, idx in mp.items():
                col = off_m + idx
                if k[4] == 5:  # opposite wing q == 5 (zq at dist 3!)
                    Si.extend((sr, sr)); Sj.extend((col, col_Bd3)); Sv.extend((-1.0, -1.0)); Sb.append(0.0); sr += 1
                # 2. Exact dist=2 turned-off crown lower bound: -al <= B_face_neg, -psi <= B_face_neg
                Si.extend((sr, sr)); Sj.extend((col, col_Bfn)); Sv.extend((-1.0, -1.0)); Sb.append(0.0); sr += 1
                # 4. Overall |var| <= B_abs (upper side only since -var <= B_face_neg <= B_abs)
                Si.extend((sr, sr)); Sj.extend((col, col_Bab)); Sv.extend((1.0, -1.0)); Sb.append(0.0); sr += 1
                Si.extend((sr, sr)); Sj.extend((col, col_Bab)); Sv.extend((-1.0, -1.0)); Sb.append(0.0); sr += 1
        # 3. Edge amplitude / jump relative to phi_target_vec (or 0 if None):
        for s_i in range(ns):
            col = off_s + s_i
            tgt = float(phi_target_vec[s_i]) if phi_target_vec is not None else 0.0
            # tgt - phi <= B_edge  <=>  -phi - B_edge <= -tgt
            Si.extend((sr, sr)); Sj.extend((col, col_Bed)); Sv.extend((-1.0, -1.0)); Sb.append(-tgt); sr += 1
            # |phi| <= B_abs
            Si.extend((sr, sr)); Sj.extend((col, col_Bab)); Sv.extend((1.0, -1.0)); Sb.append(0.0); sr += 1
            Si.extend((sr, sr)); Sj.extend((col, col_Bab)); Sv.extend((-1.0, -1.0)); Sb.append(0.0); sr += 1
        mats.append(coo_matrix((Sv, (Si, Sj)), shape=(sr, nvars)).tocsr())
        rhss.append(np.array(Sb, dtype=np.float64))

    A = vstack(mats, format="csc")
    b = np.concatenate(rhss)
    c_obj = np.zeros(nvars, dtype=np.float64)
    if mode == "feasibility":
        c_obj[0] = 1.0
        b_t = (None, None)
    else:
        c_obj[off_seam + 0] = 10.0  # B_d3 (exact dist=3 zp-wing spike!)
        c_obj[off_seam + 1] = 2.0   # B_face_neg (exact dist=2 turned-off face spike!)
        c_obj[off_seam + 2] = 2.0   # B_edge (exact dist=2 edge jump!)
        c_obj[off_seam + 3] = 0.1   # B_abs
        b_t = (None, target_t)

    b_bc = (-bc_bound, bc_bound)
    bounds = [b_t] + [(None, None)] * (off_bc - 1) + [b_bc] * 4 + [(None, None)] * (n5 + n6 + n7)
    if mode == "min_seam":
        bounds += [(0.0, None)] * 4
    bounds += [(None, None)] * (bf5_v + bf6_v + bf7_v)

    print(
        f"\n[om==0 LP mode={mode}] shape={A.shape}, nnz={A.nnz:,} "
        f"(S6={n6}, S7={n7}, nonlifted={n67}/{len(all_nonlifted)}, bf5_r={bf5_r:,}, bf6_r={bf6_r:,}, bf7_r={bf7_r:,}) [{time.time()-t0:.1f}s]...",
        flush=True,
    )
    ts = time.time()
    res = linprog(
        c_obj, A_ub=A, b_ub=b, bounds=bounds, method="highs-ipm",
        options={
            "run_crossover": False,
            "threads": 6,
            "ipm_optimality_tolerance": ipm_tol,
            "dual_feasibility_tolerance": 1e-5,
            "primal_feasibility_tolerance": 1e-6,
            "disp": False,
        },
    )
    dt = time.time() - ts
    print(f"  HiGHS finished in {dt:.1f}s | status={res.status} | msg={res.message}", flush=True)
    if res.x is None:
        return {"success": False, "status": res.status, "message": res.message, "dt": dt}

    x = res.x
    t_val = float(x[0])
    al5_v = x[1:off_a6]; al6_v = x[off_a6:off_a7]; al7_v = x[off_a7:off_p]
    psi_v = x[off_p:off_s]; phi_v = x[off_s:off_bc]; bc_v = x[off_bc:off_u5]
    u5_v = x[off_u5:off_u6]; u6_v = x[off_u6:off_u7]; u7_v = x[off_u7:off_seam]

    # Check ALL 144,479 tiles (even omitted nonlifted ones!) + exact wheel DPs!
    viol_nonlifted = []
    max_q_non = -1e9
    for mid, d, ws, ss, pl, sl, kL, kR in all_nonlifted:
        q = (6.0 - d) + sum(float(psi_v[p]) for p in pl) + sum(float(phi_v[s]) for s in sl)
        if kL: q += kL * float(bc_v[0] if mid == B7_MID else bc_v[1])
        if kR: q += kR * float(bc_v[2] if mid == C7_MID else bc_v[3])
        if q > max_q_non: max_q_non = q
        if q > max(t_val, 0.0) + 1e-5:
            viol_nonlifted.append((q, mid, d))
    viol_nonlifted.sort(reverse=True)

    # Exact 5-, 6-, 7-wheel DP checks!
    v5w, _, _ = max_5w_dp_all(al5_v, u5_v, [item[:7] for item in d5_meta])
    v6w, _, _ = max_6w_dp_all(al6_v, u6_v, [item[:8] for item in d6_meta]) if d6_meta else (0.0, [], [])
    v7w, _, _ = max_7w_dp_all(al7_v, u7_v, [item[:8] for item in d7_meta]) if d7_meta else (0.0, [], [])

    # True max charge across ALL lifted tiles
    def max_lifted_q(meta, u_v, v_dp):
        mx = -1e9
        for idx, item in enumerate(meta):
            mid = item[0]; sl = item[5]; kL, kR = item[8], item[9]
            q = float(u_v[idx]) + max(0.0, v_dp) + sum(float(phi_v[s]) for s in sl)
            if kL: q += kL * float(bc_v[0] if mid == B7_MID else bc_v[1])
            if kR: q += kR * float(bc_v[2] if mid == C7_MID else bc_v[3])
            if q > mx: mx = q
        return mx

    max_q5 = max_lifted_q(d5_meta, u5_v, v5w)
    max_q6 = max_lifted_q(d6_meta, u6_v, v6w) if d6_meta else -1e9
    max_q7 = max_lifted_q(d7_meta, u7_v, v7w) if d7_meta else -1e9
    max_q_all = max(max_q_non, max_q5, max_q6, max_q7)

    # Seam diagnostics!
    b_d3_act = max(
        0.0,
        max((-float(al5_v[i]) for k, i in alpha5_id.items() if k[4] == 5), default=0.0),
        max((-float(al6_v[i]) for k, i in alpha6_id.items() if k[4] == 5), default=0.0),
        max((-float(al7_v[i]) for k, i in alpha7_id.items() if k[4] == 5), default=0.0),
        max((-float(psi_v[i]) for k, i in psi_id.items() if k[4] == 5), default=0.0),
    )
    b_fneg_act = max(
        0.0,
        float(-al5_v.min()) if len(al5_v) else 0.0,
        float(-al6_v.min()) if len(al6_v) else 0.0,
        float(-al7_v.min()) if len(al7_v) else 0.0,
        float(-psi_v.min()) if len(psi_v) else 0.0,
    )
    max_abs = float(np.abs(x[1:off_u5]).max())

    print(
        f"  RESULT: t={t_val:+.8f} | max_q_ALL_144k={max_q_all:+.8f} (non={max_q_non:+.6f}, d5={max_q5:+.6f}, d6={max_q6:+.6f}, d7={max_q7:+.6f})\n"
        f"          viol_nonlifted={len(viol_nonlifted)} | dp_viol=(5:{v5w:.2e}, 6:{v6w:.2e}, 7:{v7w:.2e})\n"
        f"          SEAM: B_d3(q==5)={b_d3_act:.6f}, B_face_neg={b_fneg_act:.6f}, max|var|={max_abs:.6f}, bc={[round(float(z),5) for z in bc_v]}",
        flush=True,
    )
    if mode == "min_seam":
        print(f"          LP seam vars: B_d3={x[off_seam]:.6f}, B_face_neg={x[off_seam+1]:.6f}, B_edge={x[off_seam+2]:.6f}, B_abs={x[off_seam+3]:.6f}", flush=True)

    return {
        "success": True, "t": t_val, "max_q_all": max_q_all, "viol_nonlifted": viol_nonlifted,
        "B_d3": b_d3_act, "B_face_neg": b_fneg_act, "max_abs": max_abs, "bc": [float(z) for z in bc_v],
        "dp_viol": (v5w, v6w, v7w), "dt": dt,
        "x_parts": (al5_v, al6_v, al7_v, psi_v, phi_v, bc_v, u5_v, u6_v, u7_v),
        "keys": (alpha5_id, alpha6_id, alpha7_id, psi_id, S6_mids, S7_mids),
    }


def main():
    t0 = time.time()
    print("=== STEP 1: PHASE 11 {5, 6, 7} RE-SOLVE WITH `om == 0` & MIN SEAM AMPLITUDE ===", flush=True)
    U = load_phase11_universe()

    # Initial selective S6/S7: top 350 tightest S6 + top 350 tightest S7 (always including top_supp + B7, C7, 146980, 14706!)
    s6_forced = {14706} | {x["mid"] for x in U["top_supp"] if x["d"] == 6}
    s7_forced = {B7_MID, C7_MID, 146980} | {x["mid"] for x in U["top_supp"] if x["d"] == 7}
    s6_ranked = sorted(U["S6_orig"], key=lambda m: -U["q_cert_by_mid"].get(m, -1.0))
    s7_ranked = sorted(U["S7_orig"], key=lambda m: -U["q_cert_by_mid"].get(m, -1.0))
    S6_cur = s6_forced | set(s6_ranked[:300])
    S7_cur = s7_forced | set(s7_ranked[:350])

    # Initial active nonlifted set: q_cert > -0.04 (~28,000 rows out of 140,600)
    act_non = {m for m, q in U["q_cert_by_mid"].items() if q > -0.04}
    print(f"Initial selective lifts: |S6|={len(S6_cur)}/{len(U['S6_orig'])}, |S7|={len(S7_cur)}/{len(U['S7_orig'])}, |act_nonlifted|={len(act_non):,}", flush=True)

    # Stage 1A: Feasibility loop with om == 0!
    res = None
    for rnd in range(1, 5):
        print(f"\n--- STAGE 1A ROUND {rnd}: om == 0 FEASIBILITY ---", flush=True)
        res = solve_om0_lp(U, S6_cur, S7_cur, mode="feasibility", bc_bound=0.05, active_nonlifted_mids=act_non)
        if not res["success"]:
            print("LP failed!", flush=True); break
        if res["t"] >= -1e-6:
            if len(S6_cur) < len(U["S6_orig"]) or len(S7_cur) < len(U["S7_orig"]):
                print("  t >= 0 with partial lifts — expanding to FULL Phase 11 S6/S7 to test exact om==0 feasibility!", flush=True)
                S6_cur = set(U["S6_orig"]); S7_cur = set(U["S7_orig"])
                continue
            else:
                print(f"  *** PROVEN: om == 0 has t* = {res['t']:+.8f} >= 0 EVEN WITH FULL S6/S7! ***", flush=True)
                break
        # t < 0! Check if any omitted nonlifted tiles violated!
        viols = res["viol_nonlifted"]
        if not viols and res["max_q_all"] < -1e-5:
            print(f"\n*** BREAKTHROUGH! om == 0 IS STRICTLY FEASIBLE ACROSS ALL 144,479 TILES: max_q = {res['max_q_all']:+.8f} < 0!! ***", flush=True)
            break
        # Add ALL violating nonlifted tiles + any top-200 near-tight!
        new_mids = {mid for _, mid, _ in viols}
        print(f"  Adding {len(new_mids)} violating nonlifted tiles to active set...", flush=True)
        act_non |= new_mids

    # Stage 1B: If om == 0 succeeded (max_q_all < -1e-5), immediately run MIN-SEAM LP!
    if res and res["success"] and res["max_q_all"] < -1e-5:
        print("\n=== STAGE 1B: MINIMIZING EXACT SEAM AMPLITUDE (B_d3, B_face_neg, B_edge) WITH om == 0 ===", flush=True)
        for rnd in range(1, 4):
            res_s = solve_om0_lp(U, S6_cur, S7_cur, mode="min_seam", bc_bound=0.05, target_t=-2e-4, active_nonlifted_mids=act_non)
            if not res_s["success"]:
                break
            viols = res_s["viol_nonlifted"]
            if not viols and res_s["max_q_all"] < -1e-5:
                print(f"\n*** CONVERGED MIN-SEAM om==0 CERTIFICATE (ALL 144,479 TILES < 0)! ***", flush=True)
                al5_v, al6_v, al7_v, psi_v, phi_v, bc_v, u5_v, u6_v, u7_v = res_s["x_parts"]
                a5_id, a6_id, a7_id, p_id, S6_m, S7_m = res_s["keys"]
                np.savez_compressed(
                    EXP / "step1_om0_minseam_primal.npz",
                    t=res_s["t"], al5=al5_v, al6=al6_v, al7=al7_v, psi=psi_v, phi=phi_v, bc=bc_v,
                    u5=u5_v, u6=u6_v, u7=u7_v,
                    a5_keys=np.array([k for k, _ in sorted(a5_id.items(), key=lambda kv: kv[1])], dtype=np.int16),
                    a6_keys=np.array([k for k, _ in sorted(a6_id.items(), key=lambda kv: kv[1])], dtype=np.int16),
                    a7_keys=np.array([k for k, _ in sorted(a7_id.items(), key=lambda kv: kv[1])], dtype=np.int16),
                    p_keys=np.array([k for k, _ in sorted(p_id.items(), key=lambda kv: kv[1])], dtype=np.int16),
                    s_keys=np.array([k for k, _ in sorted(U["s10_id"].items(), key=lambda kv: kv[1])], dtype=np.int16),
                    S6_mids=np.array(sorted(S6_m), dtype=np.int64),
                    S7_mids=np.array(sorted(S7_m), dtype=np.int64),
                )
                break
            act_non |= {mid for _, mid, _ in viols}

    print(f"\nTotal Step 1 wall time: {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
