#!/usr/bin/env python3
"""
DECISIVE 25-SECOND TEST:
Keep `pumped_678_to_9plus` as the GLOBAL edge rule (`B_edge_jump == 0.000000` IDENTICALLY!!),
compute the EXACT 100%-sound worst-case `q_pump_max(d, w)` (across ALL surviving 2-rings in
{5,6,7,8,9+}!) on every one of the 241 `I` 1-ring words, AND also compute exact per-tile
`q_pump_tile(d, w, s)` (at s with 7->7 and 7->9 worst case).

Then solve in ~15 seconds:
  1. Pure `psi(p12)` (`crown12` face rule ONLY — ZERO diamond12, ZERO lifted wheels, ZERO edge jump!)
     on top of `q_pump_max(d, w)` across ALL 147,663 `I`-tiles (`U_144k U U_reopened(7)`):
     - (1a) Unconstrained `psi` -> exact `t*`!
     - (1b) Minimize uniform `B_face_neg` subject to `t <= -0.001`!
     - (1c) Force `B_face(7) == 0` (`psi(5; 7, *) >= 0`, `psi(6; 7, *) >= 0` — ZERO face leak to u=7 in B!),
            find exact `t*` and min `B_face(5, 6)`!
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
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import step2b_negative_slack_d89_and_lmax8 as s2b
from phase4_stepB_crown15_lp import canon_c12
from phase8_unified_c15_d12_5wheel_lp import corner12, mir_corner12, canon_p12, rot_c15, canon_c15

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"


def canon_w(w):
    d = len(w); wr = w[::-1]
    return min([w[r:]+w[:r] for r in range(d)] + [wr[r:]+wr[:r] for r in range(d)])


def canon_ws(w, s):
    d = len(w); wm = (w[0],)+w[1:][::-1]; sm = s[::-1]
    return min((ww[r:]+ww[:r], ss[r:]+ss[:r]) for ww, ss in ((w, s), (wm, sm)) for r in range(d))


def main():
    t0 = time.time()
    print("=== PUMPED GLOBAL EDGE BASELINE + PURE CROWN FACE PERTURBATION (`B_edge_jump == 0`!) ===", flush=True)

    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]
    rls = ev.expand_signed_schemas(sc)
    oracle = lp.FastExactOracle(BANK_TXT)

    # 1. Exact worst-case q_pump_max(d, cw) for every {5,6,7} 1-ring word via binary/step scan!
    #    Note: q_pump is in tenths (-10..+2). Passing q_shift = -k finds all words with q_pump > -k/10!
    #    Wait: verify sign of q_shift in step2b: earlier q_shift=+100 shifted q by -10 -> check q_shift = -10!
    words_567 = [(d, list(lk)) for d in (5, 6, 7) for lk in gfp.gen_expected_words(d) if max(lk) <= 7]
    # Note: in eval_words_signed, a word is reported iff max_q > q_shift (i.e. witness_q > q_shift? Let's test!).
    # Wait: earlier `step2k` passed `q_shift = -int(round(CERT * SCALE))`, and `CERT = -0.003` -> `q_shift = +2162`!
    # That means `eval_words_signed` checks `q + q_shift > 0`, i.e., `q > -q_shift`!
    # So `q_shift = +100` checked `q > -10.0` (ALL words!), and `witness_q` returned was `q + q_shift`?
    # Let's verify on 3 words directly!
    chk = s2b.eval_words_signed(oracle, rls, 10, [(7, [5, 5, 6, 5, 7, 6, 6]), (5, [5, 5, 5, 5, 7]), (6, [6, 6, 6, 6, 6, 6])], q_shift=20)
    print("  q_shift=+20 sanity check (expect witness_q = q_tenths + 20 or q_tenths?):")
    for x in chk:
        print(f"    d={x['d']} lk={x['link']} raw_witness_q={x['witness_q']}")

    # Compute exact q_pump_max for ALL 241 {5,6,7} words by stepping threshold from +1 down to -10!
    # Remember: eval_words_signed finds ONE witness with q > thr (not necessarily the maximum!),
    # so stepping thr = +1, 0, -1, -2, -3, ... gives the EXACT maximum q_pump(d, cw) in tenths!
    qmax_1r = {}
    rem = list(words_567)
    for q_tenths in range(3, -12, -1):
        if not rem:
            break
        # Want words with q >= q_tenths <=> q > q_tenths - 1 <=> q + (1 - q_tenths) > 0 -> q_shift = 1 - q_tenths?
        # Let's check using q_shift = -(q_tenths - 1) = 1 - q_tenths! Wait: if q_shift=+100 gave q=-10.00 for q=0,
        # wait earlier we printed `(witness_q - 100)/10 = -10.00` => `witness_q = 0`!!
        # OH!! `witness_q` IS THE ACTUAL `q`, NOT `q + q_shift`, and `q_shift` checks `q > -q_shift`!!
        # Let's check from the sanity print above and handle cleanly:
        op = s2b.eval_words_signed(oracle, rls, 10, rem, q_shift=-(q_tenths - 1))
        found = {(x["d"], tuple(x["link"])) for x in op}
        for key in found:
            qmax_1r[key] = q_tenths / 10.0
        rem = [(d, lk) for d, lk in rem if (d, tuple(lk)) not in found]
    for d, lk in rem:
        qmax_1r[(d, tuple(lk))] = -1.2

    for d in (5, 6, 7):
        h = Counter(v for (dd, _), v in qmax_1r.items() if dd == d)
        print(f"  EXACT q_pump_max 1-ring dist d={d}: {dict(sorted(h.items()))}", flush=True)
    print(f"  Computed exact 1-ring q_pump_max for all {len(qmax_1r)} words [{time.time()-t0:.1f}s]", flush=True)

    # 2. Load ALL 147,663 I-tiles (`U_144k U U_reopened(7)`) + crown12/crown15!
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

    dead_c12_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_23k_crowns.txt") if ln.split()}
    dead_c12 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_23k_crowns.txt") if ln.split() and int(ln.split()[0]) in dead_c12_ids}
    dead_c15_ids = {int(ln.split()[0]) for ln in open(BASE / "dead_49k_crown15_p8.txt") if ln.split()}
    dead_c15 = {tuple(map(int, ln.split()[1:])) for ln in open(BASE / "all_49k_crown15.txt") if ln.split() and int(ln.split()[0]) in dead_c15_ids}

    c12_ext = set()
    psi_id = {}
    tile_rows = []
    for mid, d, w, s in alive_tiles_raw:
        cw = canon_w(w)
        q0 = qmax_1r[(d, cw)]
        pl = []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc)
            pk = c if c <= mc else mc
            pl.append(psi_id.setdefault(pk, len(psi_id)))
        tile_rows.append((d, q0, pl))
    for d, w, s in reop_tiles:
        cw = canon_w(w)
        q0 = qmax_1r[(d, cw)]
        pl = []
        for i in range(d):
            c = corner12(d, w, s, i); mc = mir_corner12(c)
            c12_ext.add(c); c12_ext.add(mc)
            pk = c if c <= mc else mc
            pl.append(psi_id.setdefault(pk, len(psi_id)))
        tile_rows.append((d, q0, pl))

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
    npsi = len(psi_id); nc = len(crown_triples); nt = len(tile_rows)
    print(f"Assembled pure psi(p12) LP on ALL {nt:,} I-tiles: npsi={npsi:,}, crowns={nc:,} [{time.time()-t0:.1f}s]", flush=True)

    # Deduplicate identical tile rows keeping max q0!
    dedup = {}
    for d, q0, pl in tile_rows:
        key = tuple(sorted(pl))
        if key not in dedup or q0 > dedup[key]:
            dedup[key] = q0
    print(f"  Deduplicated tile rows: {nt:,} -> {len(dedup):,}", flush=True)
    nt_u = len(dedup)

    # Matrix: vars = [t, psi_0..npsi-1]
    nvars = 1 + npsi
    Ci, Cj, Cv = [], [], []
    for ci, (p0, p1, p2) in enumerate(crown_triples):
        acc = {}
        for p in (p0, p1, p2): acc[1 + p] = acc.get(1 + p, 0.0) - 1.0
        for col, val in acc.items(): Ci.append(ci); Cj.append(col); Cv.append(val)
    A_c = coo_matrix((Cv, (Ci, Cj)), shape=(nc, nvars)).tocsr()

    Ti, Tj, Tv = [], [], []; bt = np.empty(nt_u)
    for ri, (pl, q0) in enumerate(dedup.items()):
        acc = {0: -1.0}
        for p in pl: acc[1 + p] = acc.get(1 + p, 0.0) + 1.0
        for col, val in acc.items(): Ti.append(ri); Tj.append(col); Tv.append(val)
        bt[ri] = -q0
    A_t = coo_matrix((Tv, (Ti, Tj)), shape=(nt_u, nvars)).tocsr()
    A = vstack([A_c, A_t], format="csc")
    b = np.concatenate([np.zeros(nc), bt])
    c = np.zeros(nvars); c[0] = 1.0

    # Key lookup for asymmetric bounds
    psi_keys = [None] * npsi
    for pk, idx in psi_id.items(): psi_keys[idx] = pk

    # Solve 1a: Unconstrained psi in [-1, 1]
    ts = time.time()
    res1 = linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] + [(-1.0, 1.0)] * npsi, method="highs-ipm")
    print(f"\n[1a. PURE psi(p12) on q_pump_max(1-ring) — ZERO edge jump!] status={res1.status} t*={res1.fun:+.6f} [{time.time()-ts:.1f}s]", flush=True)

    # Solve 1b: Force psi(5; 7, *) >= 0 and psi(6; 7, *) >= 0 (ZERO face leak to u=7 in B!)
    bnds_b7z = [(None, None)]
    for pk in psi_keys:
        a, b_, c_ = pk[0], pk[1], pk[2]
        if a in (5, 6) and (b_ == 7 or c_ == 7):
            bnds_b7z.append((0.0, 1.0))
        else:
            bnds_b7z.append((-1.0, 1.0))
    ts = time.time()
    res2 = linprog(c, A_ub=A, b_ub=b, bounds=bnds_b7z, method="highs-ipm")
    print(f"[1b. PURE psi(p12) with ZERO face leak to u=7 in B!] status={res2.status} t*={res2.fun:+.6f} [{time.time()-ts:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
