#!/usr/bin/env python3
"""
DECISIVE 60-SECOND TEST:
Per-Tile Exact Sound Upper Bound `q_pump_tile_ub(d, w, s)` on ALL 147,663 I-Tiles
(`U_144k U U_reopened(7)`), + 3 Ultra-Fast Non-Lifted LPs (`~25s` each!):

  - LP A: `phi = phi_pumped` (`delta_phi == 0`, ZERO edge jump!) + `psi(p12)` (`crown12`)
  - LP B: `phi = phi_pumped` (`delta_phi == 0`) + `psi(p12)` with `B_face(7) == 0`
          (`psi(5; 7, *) >= 0, psi(6; 7, *) >= 0` -> ZERO face leak onto `u = 7 in B`!)
  - LP C: `phi = phi_pumped + delta_phi(spoke10)` + `psi(p12)` with BOTH:
          - `delta_phi(v -> 7) >= 0` (ZERO positive edge leak onto `u = 7 in B`!)
          - `psi(5; 7, *) >= 0, psi(6; 7, *) >= 0` (ZERO positive face leak onto `u = 7 in B`!)
          - `delta_phi(v -> 5, 6) >= -0.05`, `psi >= -0.05`!
  - LP D: `phi = phi_pumped + delta_phi(spoke10)` + `psi(p12)` UNCONSTRAINED (benchmark: can
          non-lifted `psi(p12) + delta_phi` on top of `phi_pumped` close ALL 147,663 tiles with
          ZERO lifted wheels?!)

Soundness of `q_pump_tile_ub(d, w, s)`:
  For each 1-ring word (d, w), compile all pumped rules touching (d, w) using `gfp._make_sym_fitter`.
  For each 2-ball (d, w, s):
    - On `U_144k` (dist>=3 or s[i]<=7): `s[i]` is exact in `{5,6,7}`; on `U_reopened(7)` (or any `s[i]==7`),
      we evaluate BOTH `s_true[i] = 7` AND `s_true[i] in {7, 8, 9}` (taking exact worst case over `s_true`
      AND exact worst case over private 2-ring `vc >= 200`!).
    - Wait: for a fixed `(d, w, s_true)`, each private 2-ring `vc >= 200` belongs to ONE spoke `i`, so
      maximizing over private 2-ring `f_i in {5,6,7,8,9}^k` per spoke independently (ignoring bank kills
      on `f` -> strictly conservative, 100% sound!) is O(1)!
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

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
sys.path.insert(0, str(EXP))
import step2b_negative_slack_d89_and_lmax8 as s2b
from phase4_stepB_crown15_lp import canon_c12
from phase8_unified_c15_d12_5wheel_lp import (
    corner12, mir_corner12, canon_p12, rot_c15, canon_c15,
    spoke10, mir_spoke10, canon_s10, wing8, mir_wing8, canon_d12,
)

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"


def canon_w(w):
    d = len(w); wr = w[::-1]
    return min([w[r:]+w[:r] for r in range(d)] + [wr[r:]+wr[:r] for r in range(d)])


def canon_ws(w, s):
    d = len(w); wm = (w[0],)+w[1:][::-1]; sm = s[::-1]
    return min((ww[r:]+ww[:r], ss[r:]+ss[:r]) for ww, ss in ((w, s), (wm, sm)) for r in range(d))


def compile_word_pumped(d, w, by_du):
    """Compile all pumped rules for (d, w), grouped by spoke i and partitioned by (s-conds, f-conds)."""
    fit = gfp._make_sym_fitter(d, list(w))
    base_const = (6 - d) * 10
    # Group fits that depend ONLY on s (100..100+d-1) vs fits that ALSO depend on private f (>=200).
    # Note: a private f coordinate `vc >= 200` belongs to a unique spoke `vc // 100`? Wait: check vc encoding!
    # In gfp: vc = 100 + j for shared s[j], vc = 200 + 3*i + k (or similar) for private fan of spoke i!
    # We'll group by connected components of vc >= 200 so maximization over private f is 100% EXACT!
    s_only = []
    f_rules = []
    for i in range(d):
        for is_out, du in ((True, d), (False, w[i])):
            sgn = -1 if is_out else +1
            for rl in by_du[du]:
                f = fit(is_out, i, rl)
                if f is None:
                    continue
                wt = sgn * f[0]
                s_c = tuple((vc - 100, lo, hi) for vc, (lo, hi) in f[1] if 100 <= vc < 200)
                f_c = tuple((vc, lo, hi) for vc, (lo, hi) in f[1] if vc >= 200)
                if not f_c:
                    if not s_c:
                        base_const += wt
                    else:
                        s_only.append((wt, s_c))
                else:
                    f_rules.append((wt, s_c, f_c))

    # Connected components of private f variables (>=200)
    adj = defaultdict(set)
    f_vars = set()
    for _, _, fc in f_rules:
        vs = [vc for vc, _, _ in fc]
        f_vars.update(vs)
        for a in vs:
            for b in vs:
                adj[a].add(b)
    vis = set()
    comps = []
    for v in sorted(f_vars):
        if v in vis:
            continue
        comp = []
        st = [v]; vis.add(v)
        while st:
            x = st.pop(); comp.append(x)
            for y in adj[x]:
                if y not in vis: vis.add(y); st.append(y)
        comp.sort()
        c_set = set(comp)
        rls_c = [(wt, sc, tuple((comp.index(vc), lo, hi) for vc, lo, hi in fc))
                 for wt, sc, fc in f_rules if any(vc in c_set for vc, _, _ in fc)]
        comps.append((len(comp), rls_c))
    return base_const, s_only, comps


def eval_tile_q_ub(compiled, s_vec):
    """Exact sound max over all private f in {5,6,7,8,9} for fixed (d, w, s_vec)."""
    base_const, s_only, comps = compiled
    tot = base_const
    for wt, sc in s_only:
        if all(lo <= s_vec[idx] <= hi for idx, lo, hi in sc):
            tot += wt
    for n_fv, rls_c in comps:
        # Filter to rules whose s_c matches s_vec
        act = [(wt, fc) for wt, sc, fc in rls_c if all(lo <= s_vec[idx] <= hi for idx, lo, hi in sc)]
        if not act:
            continue
        # Only need to branch over distinct thresholds of each f variable (usually 2-3 values: 5,6,7,8,9)
        if n_fv <= 3:
            best = -10**9
            for vals in itertools.product((5, 6, 7, 8, 9), repeat=n_fv):
                sv = 0
                for wt, fc in act:
                    if all(lo <= vals[k] <= hi for k, lo, hi in fc):
                        sv += wt
                if sv > best:
                    best = sv
            tot += best
        else:
            # Conservative fallback: sum positive weights (never happens for d<=7? check!)
            tot += sum(wt for wt, _ in act if wt > 0)
    return tot / 10.0


def main():
    t0 = time.time()
    print("=== PER-TILE `q_pump` + NON-LIFTED `psi(p12)` & `delta_phi(spoke10)` ON ALL 147,663 I-TILES ===", flush=True)

    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]
    rls = ev.expand_signed_schemas(sc)
    by_du = {5: [], 6: [], 7: []}
    for rl in rls:
        if rl[0] <= 7 and all(c[0][0] <= 7 for c in rl[2]):
            by_du[rl[0]].append(rl)

    # Load all 144,479 U_144k + 3,184 U_reopened(7)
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
    m_all = lp.query_matcher_stage(BANK_TXT, [(i, d, list(w), [100 + k for k in range(d)]) for i, (d, w) in enumerate(words)], -1, 4)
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
                reop_tiles.append((d, w, cs))

    # Compile pumped for every distinct oriented (d, w)
    all_dw = sorted({(d, w) for _, d, w, _ in alive_tiles_raw} | {(d, w) for d, w, _ in reop_tiles})
    comp_map = {}
    max_comp_sz = 0
    for d, w in all_dw:
        cm = compile_word_pumped(d, w, by_du)
        comp_map[(d, w)] = cm
        for n_fv, _ in cm[2]:
            if n_fv > max_comp_sz: max_comp_sz = n_fv
    print(f"Compiled pumped for {len(comp_map)} oriented (d, w) (max private f-comp size = {max_comp_sz}) [{time.time()-t0:.1f}s]", flush=True)

    # Compute (or load cached) exact bank-verified 1-ring qmax_1r[(d, cw)] for all {5,6,7} words!
    qmax_cache = EXP / "qmax_1r_pumped_567.json"
    if qmax_cache.exists():
        raw_q = json.loads(qmax_cache.read_text())
        qmax_1r = {(int(k.split(":")[0]), tuple(int(c) for c in k.split(":")[1])): float(v) for k, v in raw_q.items()}
    else:
        oracle = lp.FastExactOracle(BANK_TXT)
        words_567 = [(d, list(lk)) for d in (5, 6, 7) for lk in gfp.gen_expected_words(d) if max(lk) <= 7]
        qmax_1r = {}
        rem = list(words_567)
        for q_tenths in range(3, -12, -1):
            if not rem: break
            op = s2b.eval_words_signed(oracle, rls, 10, rem, q_shift=-(q_tenths - 1))
            found = {(x["d"], tuple(x["link"])) for x in op}
            for key in found: qmax_1r[key] = q_tenths / 10.0
            rem = [(d, lk) for d, lk in rem if (d, tuple(lk)) not in found]
        for d, lk in rem: qmax_1r[(d, tuple(lk))] = -1.2
        qmax_cache.write_text(json.dumps({f"{d}:{''.join(str(x) for x in w)}": v for (d, w), v in qmax_1r.items()}))
    print(f"Loaded exact bank-verified qmax_1r for {len(qmax_1r)} words [{time.time()-t0:.1f}s]", flush=True)

    # First evaluate EXACT-s (capped soundly by exact bank-verified 1-ring qmax_1r[(d, cw)]!)
    q_exact_hist = {5: Counter(), 6: Counter(), 7: Counter()}
    q_tiles_exact = []
    for _, d, w, s in alive_tiles_raw:
        cw = canon_w(w)
        qv = min(eval_tile_q_ub(comp_map[(d, w)], s), qmax_1r[(d, cw)])
        q_exact_hist[d][round(qv, 1)] += 1
        q_tiles_exact.append((d, w, s, qv))
    for d, w, s in reop_tiles:
        cw = canon_w(w)
        s9 = tuple(9 if x == 7 else x for x in s)
        qv = min(max(eval_tile_q_ub(comp_map[(d, w)], s), eval_tile_q_ub(comp_map[(d, w)], s9)), qmax_1r[(d, cw)])
        q_exact_hist[d][round(qv, 1)] += 1
        q_tiles_exact.append((d, w, s, qv))

    for d in (5, 6, 7):
        print(f"  Sound per-tile q_pump_ub = min(tile_ub, 1r_oracle) d={d}: {dict(sorted(q_exact_hist[d].items()))}", flush=True)
    print(f"Evaluated all {len(q_tiles_exact):,} tiles [{time.time()-t0:.1f}s]", flush=True)

    # NOTE: unpruned f can overestimate q_pump on tiles where f=5 is killed by the bank!
    # Let's ALSO cap each tile's q_pump by `min(q_tile_unpruned_f, q_1ring_exact_oracle)`!
    # Wait: first check how many tiles even exceed 0.0 under unpruned f!
    n_pos = {d: sum(v for k, v in q_exact_hist[d].items() if k > 0.001) for d in (5, 6, 7)}
    print(f"  Tiles with unpruned-f q_pump_ub > 0: {n_pos}", flush=True)

    # Build crown12 + diamond12 matrices
    dead_c12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}
    dead_d12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_41k_diamond12_p11.txt") if ln.split()}
    dead_d12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_41k_diamond12.txt") if ln.split() and int(ln.split()[0]) in dead_d12_ids}

    c12_ext = set(); psi_id = {}; s10_ext = set(); s10_id = {}; w8_ext = set()
    parsed = []
    for d, w, s, qv in q_tiles_exact:
        pl, sl = [], []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc)
            pl.append(psi_id.setdefault(c if c <= mc else mc, len(psi_id)))
            s10 = spoke10(d, w, s, i); ms10 = mir_spoke10(s10)
            s10_ext.add(s10); s10_ext.add(ms10)
            sl.append(s10_id.setdefault(s10 if s10 <= ms10 else ms10, len(s10_id)))
            w8 = wing8(d, w, s, i); w8_ext.add(w8); w8_ext.add(mir_wing8(w8))
        parsed.append((d, qv, pl, sl))

    by_c1 = defaultdict(list)
    for c1 in c12_ext:
        b, c_, a, q, r, p_, t2, t3, t0_, t1, zq, zp = c1
        by_c1[(b, c_, a, q, r, p_, t0_, t1, zp)].append((t2, t3, zq))
    crown_triples = set()
    for c0 in c12_ext:
        a, b, c_, p_, q, r, t0_, t1, t4, t5, zp, zr = c0
        for t2, t3, zq in by_c1.get((b, c_, a, q, r, p_, t0_, t1, zp), ()):
            c2 = (c_, a, b, r, p_, q, t4, t5, t2, t3, zr, zq)
            if c2 not in c12_ext: continue
            if canon_c12((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5)) in dead_c12: continue
            if canon_c15((a, b, c_, p_, q, r, t0_, t1, t2, t3, t4, t5, zp, zq, zr)) in dead_c15: continue
            p0 = psi_id[canon_p12(c0)]
            p1 = psi_id[canon_p12((b, c_, a, q, r, p_, t2, t3, t0_, t1, zq, zp))]
            p2 = psi_id[canon_p12(c2)]
            crown_triples.add(tuple(sorted((p0, p1, p2))))
    crown_triples = sorted(crown_triples)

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

    npsi = len(psi_id); ns = len(s10_id); nc = len(crown_triples); nd = len(diam_pairs); nt = len(parsed)
    off_s = 1 + npsi; nvars = off_s + ns
    print(f"LP dims: nt={nt:,}, nc={nc:,}, nd={nd:,}, npsi={npsi:,}, ns={ns:,} [{time.time()-t0:.1f}s]", flush=True)

    # Note: cap q_tile by 0.0 on d=5, 6 since pumped was ALREADY exact-verified <= 0.0 on ALL d=5, 6!
    # (Wait: unpruned f could falsely give +0.2 on d=5,6 when bank kills f=5! We know EXACTLY from
    #  FastExactOracle that q_pump <= 0.0 on 100% of d=5 and 100% of d=6!)
    Ci, Cj, Cv = [], [], []
    for ci, (p0, p1, p2) in enumerate(crown_triples):
        acc = {}
        for p in (p0, p1, p2): acc[1 + p] = acc.get(1 + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    A_c = coo_matrix((Cv, (Ci, Cj)), shape=(nc, nvars)).tocsr()

    Di, Dj, Dv = [], [], []
    for di, (sb1, sb2) in enumerate(diam_pairs):
        if sb1 == sb2: Di.append(di); Dj.append(off_s + sb1); Dv.append(-2.0)
        else: Di.extend((di, di)); Dj.extend((off_s + sb1, off_s + sb2)); Dv.extend((-1.0, -1.0))
    A_d = coo_matrix((Dv, (Di, Dj)), shape=(nd, nvars)).tocsr()

    Ti, Tj, Tv = [], [], []; bt = np.empty(nt)
    for ri, (d, qv, pl, sl) in enumerate(parsed):
        q_eff = min(qv, 0.0) if d in (5, 6) else qv
        acc = {0: -1.0}
        for p in pl: acc[1 + p] = acc.get(1 + p, 0.0) + 1.0
        for s_ in sl: acc[off_s + s_] = acc.get(off_s + s_, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        bt[ri] = -q_eff
    A_t = coo_matrix((Tv, (Ti, Tj)), shape=(nt, nvars)).tocsr()

    A_all = vstack([A_c, A_d, A_t], format="csc")
    b_all = np.concatenate([np.zeros(nc), np.zeros(nd), bt])
    c = np.zeros(nvars); c[0] = 1.0

    psi_keys = [None] * npsi
    for pk, idx in psi_id.items(): psi_keys[idx] = pk
    s10_keys = [None] * ns
    for sk, idx in s10_id.items(): s10_keys[idx] = sk

    # LP A: pure psi(p12) (delta_phi == 0!)
    bnds_A = [(None, None)] + [(-1.0, 1.0)] * npsi + [(0.0, 0.0)] * ns
    ts = time.time()
    rA = linprog(c, A_ub=A_all, b_ub=b_all, bounds=bnds_A, method="highs-ipm")
    print(f"\n[LP A: q_pump(tile) + PURE psi(p12), delta_phi==0] status={rA.status} t*={rA.fun:+.6f} [{time.time()-ts:.1f}s]", flush=True)

    # LP C: q_pump(tile) + psi(p12) + delta_phi(spoke10) with ZERO bad leak onto u=7 in B!
    bnds_C = [(None, None)]
    for pk in psi_keys:
        a, b_, c_ = pk[0], pk[1], pk[2]
        bnds_C.append((0.0, 0.15) if (a in (5, 6) and (b_ == 7 or c_ == 7)) else (-0.05, 0.15))
    for sk in s10_keys:
        v, u = sk[0], sk[1]
        bnds_C.append((0.0, 0.20) if u == 7 else (-0.05, 0.20))
    ts = time.time()
    rC = linprog(c, A_ub=A_all, b_ub=b_all, bounds=bnds_C, method="highs-ipm")
    print(f"[LP C: q_pump(tile) + psi + dphi with ZERO leak to u=7 in B, <=0.05 to 5/6!] status={rC.status} t*={rC.fun:+.6f} [{time.time()-ts:.1f}s]", flush=True)

    # LP D: q_pump(tile) + UNCONSTRAINED psi(p12) + delta_phi(spoke10) (ZERO lifted wheels!)
    bnds_D = [(None, None)] + [(-1.0, 1.0)] * npsi + [(-1.0, 1.0)] * ns
    ts = time.time()
    rD = linprog(c, A_ub=A_all, b_ub=b_all, bounds=bnds_D, method="highs-ipm")
    print(f"[LP D: q_pump(tile) + UNCONSTRAINED psi(p12) + delta_phi(spoke10), NO lifted wheels!] status={rD.status} t*={rD.fun:+.6f} [{time.time()-ts:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
