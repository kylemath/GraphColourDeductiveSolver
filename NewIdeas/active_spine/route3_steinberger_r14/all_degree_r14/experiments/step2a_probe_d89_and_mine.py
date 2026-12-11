#!/usr/bin/env python3
"""
Step 2A (15s probe):
  1. Run exact `mine_b2_pured_r14` (max_m=15, 4 threads) on the 3 open lmax=8 d=7 words
     AND their tight d=8 blocker witness shells to see if any new r<=14 Pure-D configs kill them!
  2. Count & inspect ALL tight (q>=0) d=8, d=9 words and ALL surviving d=5 words touching 8/9+
     so we know the exact bottleneck words limiting negative slack on d=8 and d=9!
"""
from __future__ import annotations
import json, subprocess, sys, time
from collections import Counter
from pathlib import Path

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
sys.path.insert(0, str(F1)); sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a


def main():
    t0 = time.time()
    oracle = lp.FastExactOracle(OUT / "unified_pured_r14_bank_alldeg.txt")
    ckpt = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    cur_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in ckpt["final_schemas"]]
    cur_rls = ev.expand_signed_schemas(cur_sc)

    # 1. Inspect ALL surviving d=5 words touching >= 8 (q_shift = +50 -> any surviving shell!)
    all_d5 = [(5, list(w)) for w in gfp.gen_expected_words(5) if max(w) >= 8]
    surv_d5_ge8 = p2a.eval_word_subset_fast(oracle, cur_rls, 10, all_d5, q_shift=50)
    tight_d5_ge8 = p2a.eval_word_subset_fast(oracle, cur_rls, 10, all_d5, q_shift=1)
    print(f"d=5 with lmax>=8: total_canon={len(all_d5)}, surviving={len(surv_d5_ge8)}, tight(q>=0)={len(tight_d5_ge8)} [{time.time()-t0:.1f}s]", flush=True)
    for w in tight_d5_ge8[:20]:
        print(f"  tight d=5: {w['link']} q={w['witness_q']}/10", flush=True)

    # 2. Get exact witness shells of the 3 open lmax=8 d=7 words + sample tight d=8 & d=9 words!
    op_l8 = p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(7, list(lk)) for lk in ckpt["open_lmax8"]], q_shift=0)
    print(f"\nOpen lmax=8 d=7 witnesses: {len(op_l8)}", flush=True)
    for w in op_l8:
        print(f"  d=7 {w['link']} q={w['witness_q']}/10 sh={w['witness_shell']}", flush=True)

    # Check tight d=8 and d=9 words (q >= 0 -> q_shift = 1)
    ev8 = oracle.evaluate_rules_exact(cur_rls, 10, degrees=(8,), q_shift=1, max_open_store=1000)
    ev9 = oracle.evaluate_rules_exact(cur_rls, 10, degrees=(9,), q_shift=1, max_open_store=1000)
    print(f"\nUnder pumped_678_to_9plus (SCALE=10): tight(q>=0) d=8: {ev8['open_total']}, d=9: {ev9['open_total']} [{time.time()-t0:.1f}s]", flush=True)
    # Breakdown of tight d=8 by (n5, n8, n9):
    c8 = Counter((w["link"].count(5), w["link"].count(8), w["link"].count(9)) for w in ev8["open_words"])
    c9 = Counter((w["link"].count(5), w["link"].count(8), w["link"].count(9)) for w in ev9["open_words"])
    print("  Tight d=8 top (n5,n8,n9):", c8.most_common(10), flush=True)
    print("  Tight d=9 top (n5,n8,n9):", c9.most_common(10), flush=True)

    # 3. Mine with `mine_b2_pured_r14` (max_m=15, 4 threads) on the 3 open lmax=8 d=7 witnesses + 40 tightest d=8 (5s>=4)!
    wits = list(op_l8) + [w for w in ev8["open_words"] if w["link"].count(5) >= 4][:40]
    lines = []
    for wid, w in enumerate(wits):
        sh_fin = [(int(vc), int(g)) for vc, g in sorted(w["witness_shell"].items()) if 5 <= int(g) <= 8]
        toks = [str(wid), str(w["d"])] + [str(x) for x in w["link"]] + [str(len(sh_fin))]
        for vc, g in sh_fin:
            toks.extend([str(vc), str(g)])
        lines.append(" ".join(toks))
    print(f"\nMining {len(wits)} witnesses with mine_b2_pured_r14 (max_m=15, 4 threads)...", flush=True)
    tm = time.time()
    res = subprocess.run(
        ["nice", "-n", "5", str(F1 / "mine_b2_pured_r14"), "4", "15", "1"],
        input="\n".join(lines) + "\n",
        capture_output=True, text=True, check=True,
    )
    n_kill = 0; killed_l8 = 0
    for ln in res.stdout.splitlines():
        if ln.startswith("WIT "):
            ps = ln.split()
            if ps[2] == "KILLED":
                n_kill += 1
                wid = int(ps[1])
                if wid < len(op_l8): killed_l8 += 1
                print(f"  MINE HIT: wid={wid} d={wits[wid]['d']} {wits[wid]['link']} -> {ln}", flush=True)
    print(f"Mining finished in {time.time()-tm:.1f}s: killed={n_kill}/{len(wits)} (lmax=8 d=7 killed={killed_l8}/{len(op_l8)})!", flush=True)


if __name__ == "__main__":
    main()
