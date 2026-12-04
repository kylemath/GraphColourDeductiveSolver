#!/usr/bin/env python3
"""
Fast diagnostic on:
1. Why each of the 8 lmax=8 open d=7 words survived Prong 2C (exact open_rec counts & cancels per spoke).
2. Exact slack distribution (q == 0 vs q <= -1) on d=5, 6, 7, 8, 9..14 under Front 1's 385 schemas.
3. Whether the 30 pure-{5,6,7} open d=7 words have ANY deg>=8 hats/fans in their open witnesses or are pure {5,6,7}!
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
import prong2a_crush_70_deg89_d7 as p2a
import prong2b_smash_all_remaining_d7 as p2b
import prong2c_surgical_cdcl_endgame as p2c

def main():
    t0 = time.time()
    res2c = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    schemas = [to_sc(s) for s in res2c["final_schemas"]]
    rules = ev.expand_signed_schemas(schemas)
    bank_txt = F1 / "unified_pured_r14_bank_v7.txt"
    oracle = lp.FastExactOracle(bank_txt)

    open_words = [w for w in res2c["final_full_audit"]["open_words"] if w["d"] == 7]
    l8_links = [w["link"] for w in open_words if max(w["link"]) == 8]
    l7_links = [w["link"] for w in open_words if max(w["link"]) == 7]

    # 1. Check slack (q == 0 tight count) on d=5, 6, 8, 9!
    for d_chk in (5, 6, 8, 9):
        all_w = gfp.gen_expected_words(d_chk)
        tight = p2a.eval_word_subset_fast(oracle, rules, 10, [(d_chk, w) for w in all_w], q_shift=1, stage1_cap=2500)
        if d_chk in (5, 6):
            tight_567 = [x for x in tight if max(x["link"]) <= 7]
            tight_8p = [x for x in tight if max(x["link"]) >= 8]
            print(f"Slack d={d_chk}: total={len(all_w)}, tight(q==0)={len(tight)} (pure_567_link={len(tight_567)}, link_ge8={len(tight_8p)})", flush=True)
        else:
            print(f"Slack d={d_chk}: total={len(all_w)}, tight(q==0)={len(tight)}", flush=True)

    # 2. Diagnose all 8 lmax=8 words on EVERY spoke (d_rec = 8, 7, 6, 5)!
    all_by_d = {d: gfp.gen_expected_words(d) for d in (5, 6, 7, 8)}
    by_3g = {d: p2b.index_words_by_3g(d, all_by_d[d]) for d in (5, 6, 7, 8)}

    print("\n=== DETAILED DIAGNOSTIC OF ALL 8 lmax=8 WORDS ===", flush=True)
    for lk in l8_links:
        print(f"\nWord {lk}:", flush=True)
        for pos, rd in enumerate(lk):
            conds = p2a.build_targeted_7_to_rec_conds(lk, pos)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            ach = p2c.is_pal_conds_nU7(conds)
            s_plus = (ach, 7, 1, conds)
            if not lp.check_schema_b2_valid(s_plus):
                continue
            trial_rls = ev.expand_signed_schemas(schemas + [s_plus])
            aff = by_3g[rd].get(pair, [])
            if rd == 7:
                aff_cl = [(7, x) for _, x in aff if x not in l8_links and x not in l7_links]
            else:
                aff_cl = aff
            op_rec = p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_cl, stage1_cap=2500)
            tups = set()
            for x in op_rec:
                tups |= p2c.extract_cancel_tuples(ach, conds, rd, x["link"])
            sc_try = [s_plus] + [(ach and t == t[::-1], 7, -1, conds + p2c.tuple_to_conds(t)) for t in sorted(tups)]
            tr2 = ev.expand_signed_schemas(schemas + sc_try)
            t_ok, dodge_sh, dodge_q = p2c.check_word_at_threshold(oracle, tr2, 10, 7, lk, q_ge=1)
            print(f"  pos={pos} 7->{rd} pair={pair} | aff={len(aff_cl):4d} open_rec={len(op_rec):3d} tups={len(tups):3d} | after_cancel_tgt_closed={t_ok} (dodge_q={dodge_q})", flush=True)

    print(f"\nDone in {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
