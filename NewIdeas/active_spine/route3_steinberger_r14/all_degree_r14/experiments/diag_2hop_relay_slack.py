#!/usr/bin/env python3
"""
10-second diagnostic: Check 2-hop relay slack on d=6 and d=7 words (touching 8/9+)
under the 33-open checkpoint `refined_cdcl_checkpoint.json`!
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import sys
import time

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2c_surgical_cdcl_endgame as p2c

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
CKPT_IN = OUT_DIR / "refined_cdcl_checkpoint.json"


def canonicalize_link(lk: list[int]) -> tuple[int, ...]:
    t = tuple(lk)
    d = len(t)
    rots = [t[k:] + t[:k] for k in range(d)]
    rev = t[::-1]
    rots += [rev[k:] + rev[:k] for k in range(d)]
    return min(rots)


def main():
    t0 = time.time()
    oracle = lp.FastExactOracle(BANK_OUT_TXT)
    ckpt = json.load(open(CKPT_IN, encoding="utf-8"))
    ckpt_sc = [
        (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
        for sc in ckpt["final_schemas"]
    ]
    SCALE = 10
    _, base_rls = lp.build_int_rules_from_weights(
        [(ach, nU, 1, conds) for ach, nU, _, conds in ckpt_sc],
        [w / float(SCALE) for _, _, w, _ in ckpt_sc],
        SCALE,
    )

    # Check slack of ALL d=6 and d=7 words with q_shift=5 (i.e. max_q >= -4) and q_shift=10 (max_q >= -9)
    # First inspect the 33 open d=7 words and extract EVERY neighbor v's exact 1-ring in their witness_shell!
    ev_d7 = oracle.evaluate_rules_exact(base_rls, SCALE, degrees=(7,), max_open_store=100, check_567=True)
    open33 = ev_d7["open_words"]
    print(f"Loaded {len(open33)} open d=7 words ({time.time()-t0:.1f}s)", flush=True)

    # Collect all neighbor 1-rings appearing in those 33 witness shells
    nbr_words = set()
    per_w_nbrs = []
    for w in open33:
        d = 7
        lk = w["link"]
        sh = w["witness_shell"]
        nbrs_here = []
        for i in range(d):
            dv = lk[i]
            if dv not in (5, 6, 7, 8):
                continue
            wL = lk[(i - 1) % d]
            wR = lk[(i + 1) % d]
            h2 = sh.get(100 + (i - 1) % d, 9)
            h3 = sh.get(100 + i, 9)
            nf2 = max(0, dv - 5)
            f2 = [sh.get(200 + 3 * i + fi, 9) for fi in range(nf2)]
            # Cyclic 1-ring around v: [u=7, wR, h3, f2_rev?, ..., h2, wL] — check exact order!
            # In sym_fan(False, i, 0, nf, fi): link[(i+3+fi)%d]; hat(False, i, 0)=link[i+2]; hat(False, i, 1)=link[i-2];
            # spoke(False, i, 0)=d, spoke(1)=link[i-1]=wR, spoke(L-1)=link[i+1]=wL
            # So around v in cyclic order: [u=7, wL, h2, f2[0], ..., f2[nf2-1], h3, wR]
            v_lk = [7, wL, h2] + f2 + [h3, wR]
            assert len(v_lk) == dv
            can_v = canonicalize_link(v_lk)
            nbr_words.add((dv, can_v))
            nbrs_here.append((i, dv, can_v))
        per_w_nbrs.append((w, nbrs_here))

    print(f"Distinct neighbor 1-rings across all 33 witness shells: {len(nbr_words)} by_dv={dict(Counter(dv for dv, _ in nbr_words))}", flush=True)

    # Compute exact max_q for each distinct neighbor 1-ring!
    # Check thresholds q_shift = 0, 5, 10, 15, 20, 30
    nbr_list = [(dv, list(can_v)) for dv, can_v in sorted(nbr_words)]
    max_q_bound = { (dv, tuple(lk)): -99 for dv, lk in nbr_list }
    for qs in (30, 20, 15, 10, 5, 2, 1, 0):
        # q_shift=qs reports words with max_q + qs >= 1 => max_q >= 1 - qs
        op = p2a.eval_word_subset_fast(oracle, base_rls, SCALE, nbr_list, q_shift=qs)
        for x in op:
            key = (x["d"], tuple(x["link"]))
            max_q_bound[key] = max(max_q_bound[key], 1 - qs)

    # Report per open word: best (most negative!) neighbor slack available in its witness shell!
    print("\n=== 2-HOP RELAY SLACK ON ALL 33 OPEN d=7 WORDS (SCALE=10) ===", flush=True)
    for w, nbrs_here in per_w_nbrs:
        slacks = [(max_q_bound[(dv, can_v)], dv, list(can_v)) for _, dv, can_v in nbrs_here]
        slacks.sort()
        best_q, best_dv, best_lk = slacks[0]
        sum_neg = sum(max(0, -q) for q, _, _ in slacks if q < 0)
        n_neg = sum(1 for q, _, _ in slacks if q < 0)
        tag = "L8 " if max(w["link"]) == 8 else "567"
        print(
            f"  [{tag}] {w['link']} q={w['witness_q']:+3d} | {n_neg}/7 slack nbrs (sum_slack={sum_neg:3d}) | best: dv={best_dv} q<={best_q:+3d} {best_lk}",
            flush=True,
        )


if __name__ == "__main__":
    main()
