#!/usr/bin/env python3
"""5-second diagnostic: inspect the exact 10, 9, and 44 blocking d=8 receivers of the last 3 lmax=8 d=7 words
under `pumped_678_to_9plus_ckpt.json`, and check how much 8->8 / 8->9+ / 8->7 slack they can get!"""
import json, sys
from pathlib import Path

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(F1)); sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2b_smash_all_remaining_d7 as p2b
import prong2c_surgical_cdcl_endgame as p2c


def main():
    o = lp.FastExactOracle(OUT / "unified_pured_r14_bank_alldeg.txt")
    ckpt = json.load(open(OUT / "pumped_678_to_9plus_ckpt.json"))
    cur_sc = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in ckpt["final_schemas"]]
    all_d8 = gfp.gen_expected_words(8)
    by3_8 = p2b.index_words_by_3g(8, all_d8)

    for lk in ckpt["open_lmax8"]:
        pos = lk.index(8)
        conds = p2a.build_targeted_7_to_rec_conds(lk, pos)
        sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
        pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
        s_plus = (p2c.is_pal_conds_nU7(conds), 7, 1, conds)
        tr_rls = ev.expand_signed_schemas(cur_sc + [s_plus])
        aff = by3_8.get(pair, [])
        op = p2a.eval_word_subset_fast(o, tr_rls, 10, aff, stage1_cap=2500)
        print(f"\n=== [L8] {lk} (pos={pos}, pair={pair}): {len(op)} blocking d=8 words ===", flush=True)
        for x in op:
            n9 = x["link"].count(9); n8 = x["link"].count(8); n7 = x["link"].count(7); n5 = x["link"].count(5)
            print(f"  d=8 {x['link']} q={x['witness_q']} (5s:{n5}, 7s:{n7}, 8s:{n8}, 9s:{n9})", flush=True)


if __name__ == "__main__":
    main()
