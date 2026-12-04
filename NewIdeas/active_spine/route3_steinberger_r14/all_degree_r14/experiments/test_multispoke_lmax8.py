#!/usr/bin/env python3
"""
Fast test of Multi-Spoke Simultaneous Surgical CDCL (0 R2 vars, 100% valid_rule_pure, SCALE=10!)
on ALL 8 remaining lmax=8 d=7 words!

Key Idea:
  Instead of firing +1 on ONE spoke (allowing the adversary to dodge via that spoke's cancelled
  1-ring tuples), fire +1 + surgical-cancels SIMULTANEOUSLY on 2, 3, or 4 spokes of the same
  d=7 word `w`!
  - Every closed receiver word stays 100% closed (0 regression!).
  - To survive with `q >= 1`, the adversary on `w` must SIMULTANEOUSLY dodge ALL active spokes,
    locking adjacent overlapping 1-rings (18..22 vertices of `0+w+s+p`!) and collapsing into
    instant closure or tight mineable Pure-D killers!
"""
import json, sys, time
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


def build_spoke_bundle(oracle, cur_sc, all_open_mq, by_3g, link, pos):
    """Build exact zero-regression (+1, -1 cancels) bundle for (link, pos) -> d_rec."""
    lt = tuple(link)
    d_rec = link[pos]
    conds = p2a.build_targeted_7_to_rec_conds(link, pos)
    sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
    pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
    ach = p2c.is_pal_conds_nU7(conds)
    s_plus = (ach, 7, 1, conds)
    if not lp.check_schema_b2_valid(s_plus):
        return None
    trial_plus_rls = ev.expand_signed_schemas(cur_sc + [s_plus])
    aff = by_3g[d_rec].get(pair, [])
    if d_rec == 7:
        aff_cl = [(7, x) for _, x in aff if tuple(x) not in all_open_mq]
        aff_op = [(7, x) for _, x in aff if tuple(x) in all_open_mq and tuple(x) != lt]
    else:
        aff_cl = aff
        aff_op = []
    op_rec = p2a.eval_word_subset_fast(oracle, trial_plus_rls, 10, aff_cl, stage1_cap=2500)
    viol_links = [x["link"] for x in op_rec]
    for _, lk_o in aff_op:
        old_m = all_open_mq[tuple(lk_o)]
        ok_o, _, _ = p2c.check_word_at_threshold(oracle, trial_plus_rls, 10, 7, lk_o, q_ge=old_m + 1)
        if not ok_o:
            viol_links.append(lk_o)
    tups = set()
    for lk_v in viol_links:
        tups |= p2c.extract_cancel_tuples(ach, conds, d_rec, lk_v)
    sc_list = [s_plus] + [
        (ach and t == t[::-1], 7, -1, conds + p2c.tuple_to_conds(t))
        for t in sorted(tups)
    ]
    if any(not lp.check_schema_b2_valid(s) for s in sc_list):
        return None
    return (pos, d_rec, len(op_rec), len(tups), sc_list)


def main():
    t0 = time.time()
    res2c = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    cur_sc = [to_sc(s) for s in res2c["final_schemas"]]
    cur_rls = ev.expand_signed_schemas(cur_sc)
    bank_txt = F1 / "unified_pured_r14_bank_v7.txt"
    oracle = lp.FastExactOracle(bank_txt)

    open_words = [w for w in res2c["final_full_audit"]["open_words"] if w["d"] == 7]
    open_mq = {}
    for w in open_words:
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, w["link"])
        if mq > 0:
            open_mq[tuple(w["link"])] = mq

    all_by_d = {d: gfp.gen_expected_words(d) for d in (5, 6, 7, 8)}
    by_3g = {d: p2b.index_words_by_3g(d, all_by_d[d]) for d in (5, 6, 7, 8)}

    l8_links = [list(lt) for lt in sorted(open_mq.keys()) if max(lt) == 8]
    print(f"Testing multi-spoke simultaneous surgical bundles on ALL {len(l8_links)} lmax=8 words [{time.time()-t0:.1f}s]...", flush=True)

    closed_cnt = 0
    for lk in l8_links:
        # Build zero-regression bundles for all spokes of degree 8 or 7 (and degree 5/6 if <= 30 tups!)
        bundles = []
        for pos, rd in enumerate(lk):
            if rd in (8, 7, 5):
                b = build_spoke_bundle(oracle, cur_sc, open_mq, by_3g, lk, pos)
                if b is not None:
                    bundles.append(b)
        bundles.sort(key=lambda x: x[3])  # fewest cancel tuples first!
        print(f"\nWord {lk}: {len(bundles)} spoke bundles sorted by #tups: {[(b[0], b[1], b[3]) for b in bundles]}", flush=True)

        # Cumulatively add bundles (1, 2, 3, 4, ...) and check target closure immediately!
        comb_sc = []
        used = []
        for pos, rd, n_op, n_t, sc_l in bundles:
            comb_sc.extend(sc_l)
            used.append((pos, rd, n_t))
            tr_rls = ev.expand_signed_schemas(cur_sc + comb_sc)
            t_ok, dsh, dq = p2c.check_word_at_threshold(oracle, tr_rls, 10, 7, lk, q_ge=1)
            print(f"  + spoke {pos}(7->{rd}, {n_t} tups) -> {len(used)} spokes ({len(comb_sc)} sch): closed={t_ok} (q={dq})", flush=True)
            if t_ok:
                closed_cnt += 1
                break
            if len(used) >= 5:
                break
        if not t_ok:
            print(f"  --> Still open after {len(used)} spokes! Dodge shell: {dsh}", flush=True)

    print(f"\n=== SUMMARY: {closed_cnt}/{len(l8_links)} lmax=8 words CLOSED IMMEDIATELY WITH 0 MINING! ({time.time()-t0:.1f}s) ===", flush=True)


if __name__ == "__main__":
    main()
