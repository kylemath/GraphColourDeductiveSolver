#!/usr/bin/env python3
"""
10-Second Exact Diagnostic of `phi_rsst5` + `pumped` 8+-rules on ALL 7,254 Surviving `B`-Words!

Measures:
  1. Using `phi_rsst5` (5 tiny exact symmetric 8-inner-vertex RSST rules, ZERO `.fan`!) on ALL
     `{5, 6, 7}` edges + `pumped_678_to_9plus` on ALL `>= 8` edges (exact 2-ring evaluation via
     `lp.check_word_fast_exact` — NO sloppy 1-ring sum!):
     - How many of the 318 d=5, 1,336 d=6, 5,600 d=7 B-words ALREADY close at `<= 0`?!
     - What is the EXACT distribution of `Q` and the worst open B-words?!
  2. Also checks ALL 49 no-`.fan` `7->7` schemas in `pumped` to see which ones only use `.sp[0..4]`
     and `.hat[1..3]` (8-inner-vertex `spoke10`!) and whether adding them drops `U_144k` & `U_reopened(7)`
     max charge from +0.80 down to ~+0.10!
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np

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
import verify_steinberger_567_r14_exact_int as v567


def canon_w(w):
    d = len(w); wr = w[::-1]
    return min([w[r:] + w[:r] for r in range(d)] + [wr[r:] + wr[:r] for r in range(d)])


def main():
    t0 = time.time()
    print("=== DIAGNOSTIC: `phi_rsst5` + `pumped` (>=8 rules) EXACT EVALUATION ON ALL 7,254 B-WORDS ===", flush=True)

    pump = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    sc_all = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]

    # Partition pumped schemas into:
    #   (A) Pure >=8 edge schemas: nU == 8, OR target .sp[2] lo >= 8!
    #   (B) Pure {5,6,7}->{5,6,7} schemas (split into 5-rule RSST core vs extra)!
    # Notice: schemas with tgt=[6,9] or [7,9] fire on BOTH <=7 AND >=8!
    # If we split every [lo, 9] schema with lo <= 7 into [lo, 7] (on {5,6,7} edges) + [8, 9] (on >=8 edges):
    #   - On >=8 edges: keep 100% of pumped's exact >=8 rules!
    #   - On {5,6,7} edges: keep ONLY the 5 tiny `phi_rsst5` rules (indices 0,1,2,3,5 of nU in 5,6)!
    sc_hybrid = []
    n_ge8 = 0; n_rsst5 = 0; n_77_sp04 = 0
    # Check which 7->7 schemas in pumped have NO .fan and ONLY .sp[0..4] & .hat[1..2]
    for ach, nU, w, conds in sc_all:
        tgt_idx = [i for i, (k, v) in enumerate(conds) if k == ".sp" and v[0] == 2]
        if nU == 8:
            # 8 -> * edge ALWAYS touches deg >= 8! Keep 100%!
            sc_hybrid.append((ach, nU, w, conds))
            n_ge8 += 1
            continue
        assert len(tgt_idx) == 1
        ti = tgt_idx[0]
        lo, hi = conds[ti][1][1], conds[ti][1][2]
        # Part touching >= 8 (always kept!)
        if hi >= 8:
            c8 = list(conds)
            c8[ti] = (".sp", [2, max(lo, 8), hi])
            sc_hybrid.append((ach, nU, w, c8))
            n_ge8 += 1
        # Part touching <= 7: keep ONLY the 5 pure 8-inner-vertex RSST rules!
        if lo <= 7:
            has_fan = any(k == ".fan" for k, _ in conds)
            has_hat = any(k == ".hat" for k, _ in conds)
            sp_is = {v[0] for k, v in conds if k == ".sp"}
            if not has_fan and not has_hat and sp_is.issubset({0, 1, 2, 3, 4}):
                if nU in (5, 6):
                    c7 = list(conds)
                    c7[ti] = (".sp", [2, lo, min(hi, 7)])
                    sc_hybrid.append((ach, nU, w, c7))
                    n_rsst5 += 1
                elif nU == 7:
                    n_77_sp04 += 1

    print(f"[1] Hybrid rule set: {n_ge8} >=8-edge schemas + {n_rsst5} RSST-5 {{5,6,7}}-edge schemas (also found {n_77_sp04} pure sp[0..4] 7->7 schemas)", flush=True)

    # Evaluate EXACT 2-ring charges on ALL d=5, 6, 7 B-words (lmax >= 8) using FastExactOracle!
    rls_10 = ev.expand_signed_schemas(sc_hybrid)
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rls_10:
        by_nu[rl[0]].append(rl)

    b_words = []
    for d in (5, 6, 7):
        seen = set()
        for w in itertools.product((5, 6, 7, 8, 9), repeat=d):
            if max(w) < 8: continue
            cw = canon_w(w)
            if cw not in seen:
                seen.add(cw); b_words.append((d, list(cw)))

    # Compile rules on all 7,448 B-words (4-way parallel!)
    chunk = (len(b_words) + 3) // 4
    with ProcessPoolExecutor(max_workers=4) as ex:
        active = [x for part in ex.map(lp._compile_word_batch, [(b_words[i:i+chunk], by_nu, 10, 0) for i in range(0, len(b_words), chunk)]) for x in part]
    print(f"[2] Compiled 7,448 B-words: {len(active)} need 2-ring/matcher check (rest <= 0 at 1-ring UB!) [{time.time()-t0:.2f}s]", flush=True)

    bank_path = OUT / "unified_pured_r14_bank_alldeg.txt"
    queries = [(idx, d, link, list(key[2])) for idx, (d, link, pl, ml, key) in enumerate(active)]
    m_res = lp.query_matcher_stage(bank_path, queries, max_cid=-1, n_threads=4)

    open_by_d = {5: [], 6: [], 7: []}
    for idx, (d, link, pl, ml, key) in enumerate(active):
        rqs = m_res.get(idx, [])
        if any(len(rq) == 0 for rq in rqs):
            continue
        ok, _, qmax = lp.check_word_fast_exact(10, d, pl, ml, rqs, node_cap=0)
        if not ok:
            open_by_d[d].append((qmax / 10.0, link))

    print(f"\n=== [3] EXACT 2-RING RESULT FOR `phi_rsst5 + pumped(>=8)` ON ALL 7,448 B-WORDS ({time.time()-t0:.2f}s) ===", flush=True)
    for d in (5, 6, 7):
        lst = sorted(open_by_d[d], reverse=True)
        print(f"  d={d}: {len(lst):4d} OPEN B-words (max Q = {lst[0][0] if lst else 0.0:+.2f})")
        for q, w in lst[:8]:
            print(f"    Q={q:+.2f} w={w}")

    # Also test WITH those `n_77_sp04` pure sp[0..4] 7->7 schemas included!
    sc_hybrid2 = list(sc_hybrid)
    for ach, nU, w, conds in sc_all:
        if nU != 7: continue
        tgt_idx = [i for i, (k, v) in enumerate(conds) if k == ".sp" and v[0] == 2]
        ti = tgt_idx[0]; lo, hi = conds[ti][1][1], conds[ti][1][2]
        if lo <= 7 and not any(k in (".fan", ".hat") for k, _ in conds) and {v[0] for k, v in conds if k == ".sp"}.issubset({0, 1, 2, 3, 4}):
            c7 = list(conds); c7[ti] = (".sp", [2, lo, min(hi, 7)])
            sc_hybrid2.append((ach, nU, w, c7))
    rls2 = ev.expand_signed_schemas(sc_hybrid2)
    by_nu2 = {5: [], 6: [], 7: [], 8: []}
    for rl in rls2: by_nu2[rl[0]].append(rl)
    with ProcessPoolExecutor(max_workers=4) as ex:
        act2 = [x for part in ex.map(lp._compile_word_batch, [(b_words[i:i+chunk], by_nu2, 10, 0) for i in range(0, len(b_words), chunk)]) for x in part]
    m2 = lp.query_matcher_stage(bank_path, [(i, d, link, list(key[2])) for i, (d, link, pl, ml, key) in enumerate(act2)], -1, 4)
    op2 = {5: [], 6: [], 7: []}
    for i, (d, link, pl, ml, key) in enumerate(act2):
        rqs = m2.get(i, [])
        if any(len(rq) == 0 for rq in rqs): continue
        ok, _, qmax = lp.check_word_fast_exact(10, d, pl, ml, rqs, node_cap=0)
        if not ok: op2[d].append((qmax / 10.0, link))
    print(f"\n=== [4] WITH {n_77_sp04} PURE sp[0..4] 7->7 SCHEMAS ADDED ({time.time()-t0:.2f}s) ===", flush=True)
    for d in (5, 6, 7):
        lst = sorted(op2[d], reverse=True)
        print(f"  d={d}: {len(lst):4d} OPEN B-words (max Q = {lst[0][0] if lst else 0.0:+.2f})")
        for q, w in lst[:5]:
            print(f"    Q={q:+.2f} w={w}")


if __name__ == "__main__":
    main()
