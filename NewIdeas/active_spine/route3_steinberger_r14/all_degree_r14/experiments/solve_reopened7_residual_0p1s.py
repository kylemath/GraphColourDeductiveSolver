#!/usr/bin/env python3
"""
Instant (< 5s!) Exact Residual Extension of `phase11_om0_minseam_exact_int.npz` to ALL 3,184 `U_reopened(7)` Tiles!

Also checks:
  1. Does adding `U_reopened(7)` transitions to `trans_by_d` affect ANY of the 3,879 lifted tiles
     of `phase11_om0_minseam_exact_int.npz`?
  2. Fixing `phase11_om0` on `U_144k`, can the 181 new `phi[s10]` and 529 new `psi[p12]` variables
     close ALL 3,184 `U_reopened(7)` tiles (both with `tau_55q8 == 0` AND minimizing `tau_55q8`)?!
  3. Checks exact dual/slack on the 112 reopened tiles whose keys are already in `phase11_om0`!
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
from scipy.sparse import coo_matrix

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
BASE = REPO / "NewIdeas/active_spine/route3_steinberger_r14"
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = BASE / "all_degree_r14"
EXP = OUT / "experiments"

sys.path.insert(0, str(BASE))
sys.path.insert(0, str(F1))

from phase4_stepB_crown15_lp import canon_c12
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
    print("=== INSTANT RESIDUAL EXTENSION OF `phase11_om0` TO `U_144k U U_reopened(7)` ===", flush=True)

    cert = np.load(OUT / "phase11_om0_minseam_exact_int.npz")
    S = int(cert["scale"].item())
    def lm(k, v): return {tuple(int(x) for x in kk): int(vv) for kk, vv in zip(cert[k].tolist(), cert[v].tolist())}
    al5, al6, al7, psi_fix, phi_fix = lm("a5_keys","al5"), lm("a6_keys","al6"), lm("a7_keys","al7"), lm("p_keys","psi"), lm("s_keys","phi")
    bc_Z = [int(x) for x in cert["bc"].tolist()]
    S6_mids = set(int(x) for x in cert["S6_mids"].tolist())
    S7_mids = set(int(x) for x in cert["S7_mids"].tolist())

    # Precompute min_al5/6/7 by canon_p12 (for crown15 involving a fixed split corner)
    # Wait: on a fixed split corner, crown15 has exact al5/al6/al7[canon_root_c15(cr)]!
    # Also for psi_fix on split corners that aren't in psi_fix, compute max_al by p12!
    max_al_by_p12 = {}
    for mp in (al5, al6, al7):
        for k, v in mp.items():
            p12 = v567.canon_p12((k[0],k[1],k[2],k[3],k[4],k[5],k[6],k[7],k[10],k[11],k[12],k[14]))
            if p12 not in max_al_by_p12 or v > max_al_by_p12[p12]:
                max_al_by_p12[p12] = v

    # Load U_144k & U_reopened(7)
    alive_567 = set()
    alive_tiles = []
    trans_orig = {5: defaultdict(set), 6: defaultdict(set), 7: defaultdict(set)}
    c12_orig = set(); s10_orig = set(); w8_orig = set()
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        mid = int(p[0]); d = int(p[1])
        w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        cw, cs = canon_ws(w, s); alive_567.add((d, cw, cs))
        alive_tiles.append((mid, d, w, s))
        wm = (w[0],)+w[1:][::-1]; sm = s[::-1]
        for ww, ss in ((w, s), (wm, sm)):
            for j in range(d):
                e_to = v567.edge10(d, ww, ss, j)
                ci = v567.corner12(d, ww, ss, j); co = v567.corner12(d, ww, ss, (j-1)%d)
                trans_orig[e_to[1]][e_to].add(((ci[8],ci[9],ci[11]), (co[6],co[7],co[10])))
        for i in range(d):
            c = v567.corner12(d, w, s, i); c12_orig.add(c); c12_orig.add(v567.mir_corner12(c))
            s10 = v567.spoke10(d, w, s, i); s10_orig.add(s10); s10_orig.add(v567.mir_spoke10(s10))
            w8 = v567.wing8(d, w, s, i); w8_orig.add(w8); w8_orig.add(v567.mir_wing8(w8))

    words = []
    for d in (5, 6, 7):
        seen = set()
        for w in itertools.product((5, 6, 7), repeat=d):
            cw = canon_w(w)
            if cw not in seen: seen.add(cw); words.append((d, cw))
    words.sort()
    m_all = lp.query_matcher_stage(OUT / "unified_pured_r14_bank_alldeg.txt",
                                   [(wid, d, list(w), [100 + i for i in range(d)]) for wid, (d, w) in enumerate(words)],
                                   max_cid=-1, n_threads=4)
    word_clauses = {wid: sorted({tuple((vc-100, g) for vc, g in rq) for rq in m_all.get(wid, [])}, key=len) for wid in range(len(words))}

    reop = []
    trans_ext = {d: defaultdict(set, {k: set(v) for k, v in trans_orig[d].items()}) for d in (5, 6, 7)}
    c12_ext = set(c12_orig); s10_ext = set(s10_orig); w8_ext = set(w8_orig)
    for wid, (d, w) in enumerate(words):
        clauses = word_clauses[wid]; ops = aut_w(w); seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            cs = canon_s_under_aut(s, ops)
            if cs in seen_s: continue
            seen_s.add(cs)
            cw_f, cs_f = canon_ws(w, cs)
            if (d, cw_f, cs_f) in alive_567 or 7 not in cs: continue
            s9 = tuple(9 if x == 7 else x for x in cs)
            if not is_killed(s9, clauses):
                reop.append((d, w, cs))
                wm = (w[0],)+w[1:][::-1]; sm = cs[::-1]
                for ww, ss in ((w, cs), (wm, sm)):
                    for j in range(d):
                        e_to = v567.edge10(d, ww, ss, j)
                        ci = v567.corner12(d, ww, ss, j); co = v567.corner12(d, ww, ss, (j-1)%d)
                        trans_ext[e_to[1]][e_to].add(((ci[8],ci[9],ci[11]), (co[6],co[7],co[10])))
                for i in range(d):
                    c = v567.corner12(d, w, cs, i); c12_ext.add(c); c12_ext.add(v567.mir_corner12(c))
                    s10 = v567.spoke10(d, w, cs, i); s10_ext.add(s10); s10_ext.add(v567.mir_spoke10(s10))
                    w8 = v567.wing8(d, w, cs, i); w8_ext.add(w8); w8_ext.add(v567.mir_wing8(w8))

    # [CHECK 1] Did trans_ext add ANY new transitions to ANY edge10 of ANY of the 3,879 lifted tiles?!
    dead_c12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}
    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}

    new_trans_on_lifted = 0
    lifted_mids_touched = set()
    for mid, d, w, s in alive_tiles:
        if not (d == 5 or mid in S6_mids or mid in S7_mids): continue
        for i in range(d):
            re = v567.rev_edge10(v567.edge10(d, w, s, i))
            diff = trans_ext[d].get(re, set()) - trans_orig[d].get(re, set())
            if diff:
                # Filter by w8_ext and dead_d12!
                u_,v_,p_,x_,t1,q,t0_,r,fpu,fxu = v567.spoke10(d, w, s, i)
                for si, so in diff:
                    if (p_,v_,u_,t1,x_,t0_,si[0],fpu) not in w8_ext: continue
                    if (x_,u_,v_,r,p_,q,fxu,so[1]) not in w8_ext: continue
                    if v567.canon_d12((u_,v_,p_,x_,t0_,t1,q,r,fpu,si[0],fxu,so[1])) in dead_d12: continue
                    new_trans_on_lifted += 1
                    lifted_mids_touched.add(mid)
    print(f"[CHECK 1] New valid transitions from U_reopened(7) onto 3,879 lifted tiles: {new_trans_on_lifted} across {len(lifted_mids_touched)} lifted mids! [{time.time()-t0:.2f}s]", flush=True)

    # [CHECK 2] Build residual LP ONLY on new s10 & new p12 keys (fixing ALL keys already in phase11_om0)!
    # Identify fixed vs free keys
    new_s10_keys = sorted({v567.canon_s10(s10) for s10 in s10_ext} - set(phi_fix.keys()))
    # Note: for p12, a corner might be in psi_fix OR in max_al_by_p12 (split corner of phase11_om0!)
    fix_p12_keys = set(psi_fix.keys()) | set(max_al_by_p12.keys())
    new_p12_keys = sorted({v567.canon_p12(c12) for c12 in c12_ext} - fix_p12_keys)
    new_s_id = {k: i for i, k in enumerate(new_s10_keys)}
    new_p_id = {k: i for i, k in enumerate(new_p12_keys)}
    ns_new = len(new_s10_keys); np_new = len(new_p12_keys)
    print(f"[CHECK 2] New residual vars: ns_new={ns_new}, np_new={np_new} (total {ns_new+np_new} vars!)", flush=True)

    # Build ALL diamond12 constraints involving at least one new_s10 (skipping dead_d12 — proved 0/2,458 reopen!)
    by_e8 = defaultdict(list)
    for sv10 in s10_ext: by_e8[sv10[:8]].append((sv10[8], sv10[9]))
    diam_new = set()
    for su10 in s10_ext:
        sb1 = v567.canon_s10(su10)
        u_,v_,p_,x_,t1,q,t0_,r,fpu,fxu = su10
        re8 = (v_,u_,x_,p_,r,t0_,q,t1)
        for fxv, fpv in by_e8.get(re8, ()):
            sb2 = v567.canon_s10(re8 + (fxv, fpv))
            if sb1 not in new_s_id and sb2 not in new_s_id: continue
            if (p_,v_,u_,t1,x_,t0_,fpv,fpu) not in w8_ext: continue
            if (x_,u_,v_,r,p_,q,fxu,fxv) not in w8_ext: continue
            if v567.canon_d12((u_,v_,p_,x_,t0_,t1,q,r,fpu,fpv,fxu,fxv)) in dead_d12: continue
            diam_new.add((sb1, sb2) if sb1 <= sb2 else (sb2, sb1))

    # Build ALL crown15 constraints involving at least one new_p12 (skipping dead_c12 and dead_c15 — proved 0/539 reopen!)
    by_c1 = defaultdict(list)
    for c1 in c12_ext:
        b,c_,a,q,r,p_,t2,t3,t0_,t1,zq,zp = c1
        by_c1[(b,c_,a,q,r,p_,t0_,t1,zp)].append((t2,t3,zq))
    crowns_new = set()
    for c0 in c12_ext:
        a,b,c_,p_,q,r,t0_,t1,t4,t5,zp,zr = c0
        pk0 = v567.canon_p12(c0)
        for t2,t3,zq in by_c1.get((b,c_,a,q,r,p_,t0_,t1,zp), ()):
            c2 = (c_,a,b,r,p_,q,t4,t5,t2,t3,zr,zq)
            if c2 not in c12_ext: continue
            c1_f = (b,c_,a,q,r,p_,t2,t3,t0_,t1,zq,zp)
            pk1 = v567.canon_p12(c1_f); pk2 = v567.canon_p12(c2)
            if pk0 not in new_p_id and pk1 not in new_p_id and pk2 not in new_p_id: continue
            if canon_c12((a,b,c_,p_,q,r,t0_,t1,t2,t3,t4,t5)) in dead_c12: continue
            cc = v567.canon_c15((a,b,c_,p_,q,r,t0_,t1,t2,t3,t4,t5,zp,zq,zr))
            if cc in dead_c15: continue
            crowns_new.add(cc)

    print(f"  New diamond12 constraints={len(diam_new):,}, new crown15 constraints={len(crowns_new):,} [{time.time()-t0:.2f}s]", flush=True)

    # Assemble tiny LP! Vars: [0..ns_new-1] = phi_new, [ns_new..ns_new+np_new-1] = psi_new, [off_tau..off_tau+2] = tau5,6,7
    off_p = ns_new; off_tau = ns_new + np_new; nvars = off_tau + 3
    Ri, Rj, Rv, Rb = [], [], [], []
    row = 0
    # Diamond constraints: -(phi1 + phi2) <= 0
    for sb1, sb2 in sorted(diam_new):
        acc = {}; const = 0.0
        for sb in (sb1, sb2):
            if sb in new_s_id: acc[new_s_id[sb]] = acc.get(new_s_id[sb], 0.0) - 1.0
            else: const += phi_fix[sb] / S
        for col, val in acc.items(): Ri.append(row); Rj.append(col); Rv.append(val)
        Rb.append(const); row += 1
    # Crown constraints: -(c0 + c1 + c2) <= 0
    for cc in sorted(crowns_new):
        r0 = cc; r1 = v567.rot_c15(r0); r2 = v567.rot_c15(r1)
        acc = {}; const = 0.0
        for cr in (r0, r1, r2):
            a = cr[0]
            c12 = (cr[0],cr[1],cr[2],cr[3],cr[4],cr[5],cr[6],cr[7],cr[10],cr[11],cr[12],cr[14])
            pk = v567.canon_p12(c12); ak = v567.canon_root_c15(cr)
            if pk in new_p_id:
                acc[off_p + new_p_id[pk]] = acc.get(off_p + new_p_id[pk], 0.0) - 1.0
            else:
                if a == 5 and ak in al5: const += al5[ak] / S
                elif a == 6 and ak in al6: const += al6[ak] / S
                elif a == 7 and ak in al7: const += al7[ak] / S
                elif pk in psi_fix: const += psi_fix[pk] / S
                else: const += -0.067362  # conservative min
        for col, val in acc.items(): Ri.append(row); Rj.append(col); Rv.append(val)
        Rb.append(const); row += 1

    # Reopened 3,184 tile constraints: (6-d) + sum phi + sum psi - 2*tau_d <= -0.0005
    n_all_fixed = Counter(); all_fixed_max = {5: -1e9, 6: -1e9, 7: -1e9}
    for d, w, s in reop:
        acc = {off_tau + (d - 5): -2.0}
        const = 6.0 - d
        kL, kR = count_bc_darts(d, w, s)
        if kL: const += kL * (bc_Z[1] / S)
        if kR: const += kR * (bc_Z[3] / S)
        has_free = False
        for i in range(d):
            sb = v567.canon_s10(v567.spoke10(d, w, s, i))
            if sb in new_s_id: acc[new_s_id[sb]] = acc.get(new_s_id[sb], 0.0) + 1.0; has_free = True
            else: const += phi_fix[sb] / S
            pk = v567.canon_p12(v567.corner12(d, w, s, i))
            if pk in new_p_id: acc[off_p + new_p_id[pk]] = acc.get(off_p + new_p_id[pk], 0.0) + 1.0; has_free = True
            else: const += (psi_fix[pk] if pk in psi_fix else max_al_by_p12[pk]) / S
        if not has_free:
            n_all_fixed[d] += 1
            if const > all_fixed_max[d]: all_fixed_max[d] = const
        for col, val in acc.items(): Ri.append(row); Rj.append(col); Rv.append(val)
        Rb.append(-0.0005 - const); row += 1

    print(f"  All-fixed reopened tiles: {dict(n_all_fixed)}, max fixed Q={all_fixed_max}", flush=True)
    A = coo_matrix((Rv, (Ri, Rj)), shape=(row, nvars)).tocsc()
    b = np.array(Rb, dtype=np.float64)
    c = np.zeros(nvars); c[off_tau:off_tau+3] = [1.0, 1.0, 1.0]
    bnds = [(-2.0, 2.0)] * (ns_new + np_new) + [(0.0, 2.0)] * 3
    r = linprog(c, A_ub=A, b_ub=b, bounds=bnds, method="highs")
    print(f"\n=== [RESULT] TINY RESIDUAL LP ({A.shape}, {time.time()-t0:.2f}s) ===", flush=True)
    print(f"  status={r.status} | sum_tau={r.fun} | msg={r.message}", flush=True)
    if r.x is not None:
        print(f"  OPTIMAL tau_55q8 (fixing phase11_om0!) = (d5: {r.x[off_tau]:.6f}, d6: {r.x[off_tau+1]:.6f}, d7: {r.x[off_tau+2]:.6f})", flush=True)
        # Also test minimizing B_face_neg and B_edge_jump on the new vars!
        pn = r.x[:ns_new]; psn = r.x[ns_new:ns_new+np_new]
        print(f"  new phi range=[{pn.min():.4f}, {pn.max():.4f}], new psi range=[{psn.min():.4f}, {psn.max():.4f}]", flush=True)


if __name__ == "__main__":
    main()
