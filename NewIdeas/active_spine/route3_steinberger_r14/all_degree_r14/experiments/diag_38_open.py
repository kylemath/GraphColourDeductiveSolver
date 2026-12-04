#!/usr/bin/env python3
"""
Read-only diagnostic of Front 1's 385-schema (762-rule, SCALE=10) ruleset
and its exact 38 open d=7 words (8 lmax8 + 30 pure-{5,6,7})!
"""
import json, sys, time
from collections import Counter
from pathlib import Path

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import prong2c_surgical_cdcl_endgame as p2c

t0 = time.time()
res2c = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
def to_sc(sc):
    return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

schemas = [to_sc(s) for s in res2c["final_schemas"]]
rules = ev.expand_signed_schemas(schemas)
bank_txt = F1 / "unified_pured_r14_bank_v7.txt"
oracle = lp.FastExactOracle(bank_txt)

open_words = [w for w in res2c["final_full_audit"]["open_words"] if w["d"] == 7]
print(f"Loaded {len(schemas)} schemas ({len(rules)} rules), bank={res2c['bank_size']}, open_d7={len(open_words)}")

# Inspect base schema breakdown (by sender degree nU and weight)
sc_by_nu = Counter((s[1], s[2]) for s in schemas)
print("Schemas by (nU, weight):", dict(sorted(sc_by_nu.items())))

by_nu = {5: [], 6: [], 7: [], 8: []}
for idx, rl in enumerate(rules):
    by_nu[rl[0]].append((idx, rl))

def describe_witness(link, sh):
    fit = gfp._make_sym_fitter(7, link)
    in_terms = []
    out_terms = []
    for i in range(7):
        for ridx, rl in by_nu[7]:
            rs = fit(True, i, rl)
            if rs is not None:
                w, cs = rs
                if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                    out_terms.append((i, link[i], w, ridx))
        L = link[i]
        if L <= 8:
            for ridx, rl in by_nu[L]:
                rs = fit(False, i, rl)
                if rs is not None:
                    w, cs = rs
                    if all(lo <= sh.get(vc, 9) <= hi for vc, (lo, hi) in cs):
                        in_terms.append((i, L, w, ridx))
    tot_in = sum(x[2] for x in in_terms)
    tot_out = sum(x[2] for x in out_terms)
    return tot_in, tot_out, in_terms, out_terms

print("\n=== ALL 8 lmax=8 OPEN d=7 WORDS ===")
for w in open_words:
    lk = w["link"]
    if max(lk) != 8:
        continue
    mq, sh = p2c.compute_word_max_q(oracle, rules, 10, 7, lk)
    tin, tout, ins, outs = describe_witness(lk, sh)
    by_in_deg = Counter()
    for _, L, wt, _ in ins:
        by_in_deg[L] += wt
    by_out_deg = Counter()
    for _, L, wt, _ in outs:
        by_out_deg[L] += wt
    print(f"  {lk} max_q={mq} | base=-10 + in={tin} {dict(by_in_deg)} - out={tout} {dict(by_out_deg)} | witness={sh}")

print("\n=== ALL 30 PURE-{5,6,7} OPEN d=7 WORDS ===")
for w in open_words:
    lk = w["link"]
    if max(lk) != 7:
        continue
    mq, sh = p2c.compute_word_max_q(oracle, rules, 10, 7, lk)
    tin, tout, ins, outs = describe_witness(lk, sh)
    by_in_deg = Counter()
    for _, L, wt, _ in ins:
        by_in_deg[L] += wt
    by_out_deg = Counter()
    for _, L, wt, _ in outs:
        by_out_deg[L] += wt
    print(f"  {lk} max_q={mq} | base=-10 + in={tin} {dict(by_in_deg)} - out={tout} {dict(by_out_deg)} | n_in={len(ins)} n_out={len(outs)}")

print(f"\nDone in {time.time()-t0:.1f}s")
