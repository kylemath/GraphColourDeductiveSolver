#!/usr/bin/env python3
"""Quick 10s diagnostic: inspect the exact 21 blocking receivers + the single `bad=1` dodge shell
of [5, 5, 6, 5, 7, 6, 6] -> 7, AND test `mine_b2_pured_r14` on the dodge shell!"""
import json, sys
from pathlib import Path

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(OUT))

import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import sweep_33_word_by_word_lp as sw
import multispoke_cdcl_all_deg as ms
import refined_box_cdcl_all_deg as rbc


def main():
    oracle = lp.FastExactOracle(sw.BANK_OUT_TXT)
    ckpt = json.load(open(sw.CKPT_IN))
    ckpt_sc = [(bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]]) for sc in ckpt["final_schemas"]]
    cur_sc = [(a, n, w * 1000, c) for a, n, w, c in ckpt_sc]
    _, cur_rls = lp.build_int_rules_from_weights([(a, n, 1, c) for a, n, _, c in cur_sc], [w / 10000.0 for _, _, w, _ in cur_sc], 10000)
    cp5, m5g, _ = lp.compute_exact_cp5_fast(cur_rls, 10000)
    words = {d: [list(w) for w in lp.gen_words_from_cp5(cp5, m5g, 10000, (5, 6, 7, 8))[d]] for d in (5, 6, 7, 8)}

    lk = [5, 5, 6, 5, 7, 6, 6]
    w1 = p2a.eval_word_subset_fast(oracle, cur_rls, 10000, [(7, lk)], q_shift=0)[0]
    sp_u = [lk[(4 + j - 2) % 7] for j in range(7)]
    sc_send = (False, 7, 1, sw.make_double1ring_conds(7, 7, sp_u, (5, 9), (5, 9), [(5, 9), (5, 9)]))
    _, rls_s = lp.build_int_rules_from_weights([sc_send], [0.1], 10000)
    aff = sw.find_affected_words(words, rls_s, {(7, tuple(lk))})
    bad = p2a.eval_word_subset_fast(oracle, cur_rls + rls_s, 10000, aff, q_shift=0)
    open33_set = {tuple(x) for x in ckpt["open_lmax7"] + ckpt["open_lmax8"]}
    print(f"Unconstrained +0.1 on {lk} -> 7: aff={len(aff)}, bad={len(bad)}:", flush=True)
    cancels = []
    for b in bad:
        tag = "ALREADY_OPEN33" if tuple(b["link"]) in open33_set else "NEW_BLOCKER   "
        print(f"  [{tag}] d={b['d']} {b['link']} q={b['witness_q']} lmax={max(b['link'])}", flush=True)
        # Cancel ALL matching orientations of (b["link"]) as receiver of sc_send!
        bv = b["link"]
        for i in range(7):
            if bv[i] == 7:
                # Check if (ip1, im1) match (wL=5, wR=6) or mirror (wL=6, wR=5)
                ip1, im1 = bv[(i + 1) % 7], bv[(i - 1) % 7]
                if (ip1, im1) == (5, 6):
                    rh2 = (bv[(i + 2) % 7], bv[(i + 2) % 7])
                    rh3 = (bv[(i - 2) % 7], bv[(i - 2) % 7])
                    rf2 = [(bv[(i + 3) % 7], bv[(i + 3) % 7]), (bv[(i + 4) % 7], bv[(i + 4) % 7])]
                    cancels.append((False, 7, 1, sw.make_double1ring_conds(7, 7, sp_u, rh2, rh3, rf2)))
                if (ip1, im1) == (6, 5):
                    # mirror of sp_u matches!
                    rh2 = (bv[(i - 2) % 7], bv[(i - 2) % 7])
                    rh3 = (bv[(i + 2) % 7], bv[(i + 2) % 7])
                    rf2 = [(bv[(i + 4) % 7], bv[(i + 4) % 7]), (bv[(i + 3) % 7], bv[(i + 3) % 7])]
                    cancels.append((False, 7, 1, sw.make_double1ring_conds(7, 7, sp_u, rh2, rh3, rf2)))

    # Deduplicate cancels & apply -0.1 to each cancel!
    uniq_c = {}
    for c in cancels:
        uniq_c[lp.schema_key(c)] = c
    c_list = list(uniq_c.values())
    _, rls_c = lp.build_int_rules_from_weights(c_list, [-0.1] * len(c_list), 10000)
    bad2 = p2a.eval_word_subset_fast(oracle, cur_rls + rls_s + rls_c, 10000, aff, q_shift=0)
    bad2_new = [b for b in bad2 if tuple(b["link"]) not in open33_set or b["link"] == lk]
    print(f"\nAfter cancelling all {len(c_list)} exact blocking receiver 1-rings: remaining bad (excl other open33) = {len(bad2_new)}:", flush=True)
    for b in bad2_new:
        print(f"  d={b['d']} {b['link']} q={b['witness_q']} sh={b['witness_shell']}", flush=True)
    if bad2_new:
        configs, seen_sigs = ms.load_bank_v7()
        alive_cache = set()
        nk, vnew = ms.mine_witnesses_6t(bad2_new, seen_sigs, alive_cache, "DIAG_W1", max_rm=4, max_cands=80000)
        print(f"\nmine_b2_pured_r14 (max_rm=4): killed={nk}/{len(bad2_new)}, new_verified_cfgs={len(vnew)}", flush=True)


if __name__ == "__main__":
    main()
