#!/usr/bin/env python3
"""Inspect exact violated d=8 receiver words and test hat[1]/hat[4]/fan[1]/fan[3] refined cancels!"""
import json, sys
from pathlib import Path
REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
sys.path.insert(0, str(F1)); sys.path.insert(0, str(REPO / "referee_kit"))
import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2b_smash_all_remaining_d7 as p2b
import prong2c_surgical_cdcl_endgame as p2c

def main():
    res2c = json.load(open(F1 / "prong2c_surgical_cdcl_results.json"))
    to_sc = lambda sc: (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
    cur_sc = [to_sc(s) for s in res2c["final_schemas"]]
    oracle = lp.FastExactOracle(F1 / "unified_pured_r14_bank_v7.txt")
    all_d8 = gfp.gen_expected_words(8)
    by_3g8 = p2b.index_words_by_3g(8, all_d8)

    for lk, pos in [([5,6,6,5,7,8,7], 5), ([5,6,5,6,8,7,7], 4), ([5,6,5,6,5,7,8], 6)]:
        conds = p2a.build_targeted_7_to_rec_conds(lk, pos)
        sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
        pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
        ach = p2c.is_pal_conds_nU7(conds)
        s_plus = (ach, 7, 1, conds)
        rls = ev.expand_signed_schemas(cur_sc + [s_plus])
        op8 = p2a.eval_word_subset_fast(oracle, rls, 10, by_3g8[pair], stage1_cap=2500)
        print(f"\n=== {lk} pos={pos} (pair={pair}): {len(op8)} open d=8 words ===", flush=True)
        for x in op8:
            # Check what happens if we only cancel with hat[1]=5..9 or hat[4]=5..9 individually!
            lk8 = x["link"]
            tups = p2c.extract_cancel_tuples(ach, conds, 8, lk8)
            print(f"  d=8 {lk8} q={x['witness_q']} tups={sorted(tups)} sh={x['witness_shell']}", flush=True)
            # Test each single hat[1]/hat[4] value v in 5..9: does d=8 STILL open if we ONLY cancel hat[1]=v?
            for h_idx in (1, 4):
                need_vals = []
                for v in range(5, 10):
                    # Check if lk8 stays closed when we cancel everything EXCEPT h_idx == v -> i.e. test if h_idx == v violates!
                    c_all_but_v = []
                    for t in sorted(tups):
                        for vv in range(5, 10):
                            if vv != v:
                                c_all_but_v.append((False, 7, -1, conds + p2c.tuple_to_conds(t) + [(".hat", [h_idx, vv, vv])]))
                    rls_t = ev.expand_signed_schemas(cur_sc + [s_plus] + c_all_but_v)
                    ok_v, _, _ = p2c.check_word_at_threshold(oracle, rls_t, 10, 8, lk8, q_ge=1)
                    if not ok_v:
                        need_vals.append(v)
                print(f"     needs cancel on hat[{h_idx}] in {need_vals}", flush=True)

if __name__ == "__main__":
    main()
