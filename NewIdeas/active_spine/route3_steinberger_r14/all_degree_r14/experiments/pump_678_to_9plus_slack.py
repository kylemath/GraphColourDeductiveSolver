#!/usr/bin/env python3
"""
Phase 12I: Zero-Regression `6/7/8 -> 9+` Slack-Pumper (`SCALE = 10`, `max_5g <= 6/6`, `0` open on d=9..14)!

Discovery from cp5 histogram:
  - 82% of center=6 5-grams send only 0/6..3/6 to 9+!
  - 84% of center=7 5-grams send only 1/6..4/6 to 9+!
  - 96% of center=8 5-grams send only 0/6..1/6 to 9+!
Adding positive `d_u -> 9+` (d_u in {6,7,8}) rules can NEVER hurt d=5,6,7,8 (strictly lowers q(u)!),
and unlocks MASSIVE negative slack across >1,000 currently-tight d=6, d=7, d=8 words touching 9+!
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

import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
CKPT_IN = OUT_DIR / "refined_cdcl_checkpoint.json"
PUMP_OUT_JSON = OUT_DIR / "pumped_678_to_9plus_ckpt.json"


def main():
    t0 = time.time()
    oracle = lp.FastExactOracle(BANK_OUT_TXT)
    ckpt = json.load(open(CKPT_IN, encoding="utf-8"))
    cur_sc = [
        (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
        for sc in ckpt["final_schemas"]
    ]
    SCALE = 10

    def expand_cur(sc_list):
        _, rls = lp.build_int_rules_from_weights(
            [(a, n, 1, c) for a, n, _, c in sc_list],
            [w / float(SCALE) for _, _, w, _ in sc_list],
            SCALE,
        )
        return rls

    cur_rls = expand_cur(cur_sc)
    cp5, m5g, _ = lp.compute_exact_cp5_fast(cur_rls, SCALE)
    print(f"Baseline: {len(cur_sc)} schemas, max_5g={m5g}/6 ({time.time()-t0:.1f}s)", flush=True)

    # Check baseline tight d=6 count (q==0)
    words_all = lp.gen_words_from_cp5(cp5, m5g, SCALE, (6, 7, 8, 9, 10, 11, 12, 13, 14))
    d6_tight0 = p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(6, list(w)) for w in words_all[6]], q_shift=1)
    print(f"Baseline tight d=6 (q>=0): {len(d6_tight0)}/{len(words_all[6])}", flush=True)

    # Generate candidate (du, wL_rng, wR_rng) -> 9+ schemas (sp[2]=(9,9))!
    # Priority: du=6 first (unlocks ALL tight d=6!), then du=7, then du=8!
    # Use clean 5-gram-aligned buckets: (5,5), (6,6), (7,7), (8,8), (9,9) AND (6,9), (7,9), (8,9), (5,9)
    # Wait: test symmetric & asymmetric (wL, wR) pairs over {5, 6, 7, 8, 9} with sp[2]=(9,9)!
    cands = []
    for du in (6, 7, 8):
        # First try broad (wL_rng, wR_rng) pairs, then exact pairs!
        # Wait: exact (a, b) with a <= b in {5, 6, 7, 8, 9} gives only 15 candidates per du -> 45 total!
        # Remember: if a == b, schema is palindromic -> ach=True (1 rule); if a < b, ach=False (2 mirrored rules)!
        for a in (9, 8, 7, 6, 5):
            for b in range(a, 10):
                ach = (a == b)
                conds = [(".sp", [1, a, a]), (".sp", [2, 9, 9]), (".sp", [3, b, b])]
                cands.append((ach, du, 1, conds))

    added_log = []
    # Do 3 greedy passes so combos that have +2 or +3 headroom get pumped multiple times!
    for rnd in range(1, 5):
        n_add_rnd = 0
        for ach, du, _, conds in cands:
            cand_sc = (ach, du, 1, conds)
            if not lp.check_schema_b2_valid(cand_sc):
                continue
            trial_sc = cur_sc + [cand_sc]
            trial_rls = expand_cur(trial_sc)
            # 1. Instant 0.05s cp5 check: MUST keep max_5g <= 6!
            _, m5g_t, _ = lp.compute_exact_cp5_fast(trial_rls, SCALE)
            if m5g_t > 6:
                continue
            # 2. Exact d=9..14 check (ONLY words whose link contains (wL, du, wR) could possibly increase!)
            a_val, b_val = conds[0][1][1], conds[2][1][1]
            aff_high = []
            for d_hi in (9, 10, 11, 12, 13, 14):
                for w in words_all[d_hi]:
                    # Quick prefilter: does w contain consecutive (a_val, du, b_val) or (b_val, du, a_val)?
                    ok_w = False
                    for i in range(d_hi):
                        if w[i] == du:
                            l1, r1 = w[(i - 1) % d_hi], w[(i + 1) % d_hi]
                            if (l1 == a_val and r1 == b_val) or (l1 == b_val and r1 == a_val):
                                ok_w = True
                                break
                    if ok_w:
                        aff_high.append((d_hi, list(w)))
            if aff_high:
                op_hi = p2a.eval_word_subset_fast(oracle, trial_rls, SCALE, aff_high, q_shift=0)
                if op_hi:
                    continue
            # PASSED BOTH max_5g <= 6 AND 0 OPEN ON d=9..14!! ACCEPT!!
            cur_sc = trial_sc
            cur_rls = trial_rls
            n_add_rnd += 1
            added_log.append((rnd, du, a_val, b_val, len(aff_high)))
            print(f"  [Pass {rnd}] ACCEPTED {du} -> 9+ (wL={a_val}, wR={b_val}) | aff_d9..14={len(aff_high)} -> 0 open, max_5g={m5g_t}/6!", flush=True)
        print(f"--- Pass {rnd} done: +{n_add_rnd} pumped schemas (total +{len(added_log)}) ({time.time()-t0:.1f}s) ---", flush=True)
        if n_add_rnd == 0:
            break

    # Verify FULL d=9..14 + measure NEW tight d=6 count + check the 33 open d=7 words!
    ev_hi = oracle.evaluate_rules_exact(cur_rls, SCALE, degrees=(9, 10, 11, 12, 13, 14), max_open_store=50, check_567=True)
    d6_tight1 = p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(6, list(w)) for w in words_all[6]], q_shift=1)
    open33_links = [list(x) for x in ckpt["open_lmax7"]] + [list(x) for x in ckpt["open_lmax8"]]
    open33_after = p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(7, w) for w in open33_links], q_shift=0)
    print(f"\n=== PUMPING SUMMARY ({time.time()-t0:.1f}s) ===", flush=True)
    print(f"  Added schemas: +{len(added_log)} (total {len(cur_sc)})", flush=True)
    print(f"  FULL d=9..14 OPEN: {ev_hi['open_total']} | max_5g={ev_hi['max_5g']}/6", flush=True)
    print(f"  Tight d=6 (q>=0): {len(d6_tight0)} -> {len(d6_tight1)} (UNLOCKED {len(d6_tight0)-len(d6_tight1)} NEW d=6 SLACK SINKS!!)", flush=True)
    print(f"  Open d=7 (out of 33): {len(open33_after)}", flush=True)

    assert ev_hi["open_total"] == 0 and ev_hi["max_5g"] <= 6
    PUMP_OUT_JSON.write_text(json.dumps({
        "scale": SCALE, "bank_size": 11667, "n_pumped": len(added_log),
        "d6_tight_before": len(d6_tight0), "d6_tight_after": len(d6_tight1),
        "open_lmax8": [w["link"] for w in open33_after if max(w["link"]) == 8],
        "open_lmax7": [w["link"] for w in open33_after if max(w["link"]) <= 7],
        "final_schemas": cur_sc,
    }, indent=2), encoding="utf-8")
    print(f"Saved {PUMP_OUT_JSON.name}!", flush=True)


if __name__ == "__main__":
    main()
