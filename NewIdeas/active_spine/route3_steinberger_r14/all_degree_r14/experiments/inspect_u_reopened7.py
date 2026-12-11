#!/usr/bin/env python3
"""
5-Second Inspection of `U_reopened(7)` (3,184 I-tiles) + Exact Check of:
  1. All 39 `d=5` reopened I-tiles (what do they look like? Are any killable by mining r<=14 Pure-D with deg=8 or 9+ ring?).
  2. Exact count of `B`-reopened `{5,6,7}` spokes `s10` and corners `p12`!
  3. Exact count of reopened `diamond12` (I,I) and `crown15` (I,I,I) under `7 -> 9+`!
"""
from __future__ import annotations

import itertools
import sys
import time
from collections import Counter, defaultdict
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
    alive_567 = set()
    for ln in open(BASE / "post_phase11_alive.txt"):
        p = ln.split()
        if not p: continue
        d = int(p[1]); w = tuple(int(c) for c in p[2]); s = tuple(int(c) for c in p[3])
        cw, cs = canon_ws(w, s)
        alive_567.add((d, cw, cs))

    words = []
    for d in (5, 6, 7):
        seen = set()
        for w in itertools.product((5, 6, 7), repeat=d):
            cw = canon_w(w)
            if cw not in seen:
                seen.add(cw); words.append((d, cw))
    words.sort()

    bank_path = OUT / "unified_pured_r14_bank_alldeg.txt"
    queries = [(wid, d, list(w), [100 + i for i in range(d)]) for wid, (d, w) in enumerate(words)]
    m_all = lp.query_matcher_stage(bank_path, queries, max_cid=-1, n_threads=4)
    word_clauses = {
        wid: sorted({tuple((vc - 100, g) for vc, g in rq) for rq in m_all.get(wid, [])}, key=len)
        for wid in range(len(words))
    }

    reop = {5: [], 6: [], 7: []}
    for wid, (d, w) in enumerate(words):
        clauses = word_clauses[wid]
        ops = aut_w(w)
        seen_s = set()
        for s in itertools.product((5, 6, 7), repeat=d):
            cs = canon_s_under_aut(s, ops)
            if cs in seen_s: continue
            seen_s.add(cs)
            cw_f, cs_f = canon_ws(w, cs)
            if (d, cw_f, cs_f) in alive_567:
                continue
            if 7 not in cs:
                continue
            s9 = tuple(9 if x == 7 else x for x in cs)
            if not is_killed(s9, clauses):
                # Count how many 7s in cs are ACTUALLY needed to be 9+ to reopen!
                min_k7 = 0
                for k in range(1, cs.count(7) + 1):
                    # check if turning k of the 7s into 9 reopens
                    pos7 = [i for i, x in enumerate(cs) if x == 7]
                    found = False
                    for comb in itertools.combinations(pos7, k):
                        st = list(cs)
                        for idx in comb: st[idx] = 9
                        if not is_killed(tuple(st), clauses):
                            found = True; break
                    if found:
                        min_k7 = k; break
                reop[d].append((w, cs, min_k7))

    print(f"=== U_reopened(7) BREAKDOWN ({time.time()-t0:.2f}s) ===", flush=True)
    for d in (5, 6, 7):
        hist_k = Counter(x[2] for x in reop[d])
        hist_w = Counter(x[0] for x in reop[d])
        print(f"  d={d}: total={len(reop[d]):,}, distinct 1-ring words={len(hist_w)}, min_8plus_s_needed={dict(sorted(hist_k.items()))}")
        if d == 5:
            print("    ALL 39 d=5 reopened tiles (w, s_clamp, min_8plus_needed):")
            for w, s, mk in reop[5]:
                print(f"      w={''.join(map(str,w))}  s={''.join(map(str,s))}  min_k8={mk}")
        else:
            print(f"    Top 8 1-ring words in d={d} reopened: {hist_w.most_common(8)}")

    # Also check: on ANY reopened tile (d, w, s_true), how many 7s in s_clamp are FORCED to be >=8?
    # Note: EVERY reopened tile has >= 1 position i where s_true[i] >= 8 (so w[i], w[i+1] are BOTH in B!).
    # Wait: what is the MAXIMUM `6 - d + sum_ref_map` on reop[5], reop[6], reop[7]?
    ref = {(5, 6): -0.20, (6, 5): +0.20, (5, 7): -0.30, (7, 5): +0.30, (6, 7): -0.10, (7, 6): +0.10}
    for d in (5, 6, 7):
        qrefs = [6 - d + sum(ref.get((d, x), 0.0) for x in w) for w, s, mk in reop[d]]
        print(f"  d={d} ref_map Q on reopened: min={min(qrefs):+.2f}, med={np.median(qrefs):+.2f}, max={max(qrefs):+.2f}, >0: {sum(1 for q in qrefs if q > 1e-9)}/{len(qrefs)}")


if __name__ == "__main__":
    main()
