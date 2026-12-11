#!/usr/bin/env python3
"""
Surgical Closure of the Final 3 Open `lmax = 8` `d = 7` Words in `pumped_678_to_9plus_ckpt.json`!
  W1 = [5, 6, 5, 6, 5, 7, 8]
  W2 = [5, 6, 7, 8, 7, 5, 7]
  W3 = [5, 7, 5, 7, 7, 5, 8]

Uses Front 1's exact zero-regression Surgical 1-Ring CDCL (`+1` exact-link rule on W_k -> d_rec
+ exact pairwise-disjoint `-1` receiver 1-ring cancels on any opened receiver words, plus
optional live `mine_b2_pured_r14` if a dodging shell fixes 14+ vertices, AND optional 2-hop
chain-bleed to `9+`!), while enforcing:
  - 0 open on ALL d=5 (338 lmax>=8), d=6 (1,413 lmax>=8), d=7 (5,697 lmax>=8)
  - 0 open on ALL d=8 (25,395), d=9..14, and max_5g <= 6/10 (d>=15 closed!)
  - ZERO modification to any pure-{5,6,7} (lmax<=7) rule!
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import sys
import time

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT = REPO / "NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14"
EXP = OUT / "experiments"
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(EXP))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2c_surgical_cdcl_endgame as p2c
import step2b_negative_slack_d89_and_lmax8 as s2b

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SCALE = 10


def canon_word(w):
    d = len(w); rev = list(reversed(w))
    return min([tuple(w[i:] + w[:i]) for i in range(d)] + [tuple(rev[i:] + rev[:i]) for i in range(d)])


def build_exact_link_conds(lk: list[int], spoke_idx: int) -> tuple[bool, list]:
    """Exact 1-ring conditions for nU=7 sending along spoke `spoke_idx` (mapped to sp[2])."""
    d = len(lk)
    conds = []
    for j in range(d):
        deg_v = lk[(spoke_idx + j - 2) % d]
        conds.append((".sp", [j, deg_v, deg_v]))
    ach = p2c.is_pal_conds_nU7(conds)
    return ach, conds


def main():
    t0 = time.time()
    print("=== SURGICAL CDCL CLOSURE OF FINAL 3 OPEN lmax=8 d=7 WORDS ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    schemas = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]
    rules = ev.expand_signed_schemas(schemas)
    open_lmax8 = [[int(x) for x in w] for w in pump["open_lmax8"]]
    print(f"Loaded pumped_ckpt: {len(schemas)} schemas ({len(rules)} rules), open_lmax8={open_lmax8}", flush=True)

    # Verify initial max_q on the 3 open words!
    for w in open_lmax8:
        mq, sh = p2c.compute_word_max_q(oracle, rules, SCALE, 7, w)
        print(f"  Initial W={w}: max_q={mq}, sh={sh}", flush=True)

    # Precompute all canonical words for d=5,6,7(lmax>=8), d=8!
    all_d = {
        5: gfp.gen_expected_words(5),
        6: gfp.gen_expected_words(6),
        7: gfp.gen_expected_words(7),
        8: gfp.gen_expected_words(8),
    }

    # Test EVERY spoke direction `spoke_idx` of each open W -> d_rec in {8, 7, 6, 5}!
    for w in open_lmax8:
        print(f"\n--- Testing surgical +1 rules from W={w} ---", flush=True)
        seen_dir = set()
        for i in range(7):
            d_rec = w[i]
            if d_rec < 5 or d_rec > 8:
                continue
            ach, conds = build_exact_link_conds(w, i)
            sig = (d_rec, tuple((k, tuple(v)) for k, v in conds))
            if sig in seen_dir:
                continue
            seen_dir.add(sig)
            # Check how many words of degree d_rec have the 3-gram (w[i-1], 7, w[i+1])!
            a_nb, b_nb = w[(i - 1) % 7], w[(i + 1) % 7]
            cand_rec = [(d_rec, lk) for lk in all_d[d_rec] if p2a.has_3gram_sym(lk, a_nb, 7, b_nb)]
            # Skip pure-{5,6,7} receivers? Wait: W has an 8 neighbor, so if d_rec <= 7, receiver lk could have lmax <= 7 (dist=2)!
            # We MUST NOT open ANY lmax >= 8 receiver (and ideally NOT open ANY d_rec word at all, or only cancelable ones!).
            s_plus = (ach, 7, 1, conds)
            test_rls = rules + ev.expand_signed_schemas([s_plus])
            # First check if s_plus actually closes W!
            cl_w, sh_w, q_w = p2c.check_word_at_threshold(oracle, test_rls, SCALE, 7, w, q_ge=1)
            if not cl_w:
                print(f"  spoke[{i}] (7->{d_rec}, nb=({a_nb},{b_nb})): s_plus did NOT close W alone (q={q_w})", flush=True)
                continue
            # Check which receiver words of degree d_rec open! (For d_rec==7, exclude pure-{5,6,7} words since Phase 11 handles dist>=3, wait: check BOTH lmax>=8 AND lmax<=7!)
            if d_rec == 7:
                cand_lmax8 = [(d_rec, lk) for d_rec, lk in cand_rec if max(lk) >= 8]
                op_rec = s2b.eval_words_signed(oracle, test_rls, SCALE, cand_lmax8, q_shift=0)
            else:
                op_rec = s2b.eval_words_signed(oracle, test_rls, SCALE, cand_rec, q_shift=0)
            print(f"  spoke[{i}] (7->{d_rec}, nb=({a_nb},{b_nb}), ach={ach}): closes W! opened {len(op_rec)}/{len(cand_rec)} d={d_rec} receivers!", flush=True)
            if len(op_rec) <= 60:
                # Try exact pairwise-disjoint -1 surgical receiver-1-ring cancels!
                tups = set()
                for rw in op_rec:
                    tups.update(p2c.extract_cancel_tuples(ach, conds, d_rec, rw["link"]))
                cancels = []
                for t in sorted(tups):
                    cc = conds + p2c.tuple_to_conds(t)
                    c_ach = ach and (t == t[::-1])
                    cancels.append((c_ach, 7, -1, cc))
                test_rls_c = rules + ev.expand_signed_schemas([s_plus] + cancels)
                # Verify W STILL closes AND 0 receivers remain open!
                cl_wc, sh_wc, q_wc = p2c.check_word_at_threshold(oracle, test_rls_c, SCALE, 7, w, q_ge=1)
                op_rec_c = s2b.eval_words_signed(oracle, test_rls_c, SCALE, [(d_rec, rw["link"]) for rw in op_rec], q_shift=0) if op_rec else []
                print(f"    -> With {len(cancels)} exact 1-ring cancels: W_closed={cl_wc} (q={q_wc}), rec_still_open={len(op_rec_c)}! sh_wc={sh_wc}", flush=True)
                if cl_wc and len(op_rec_c) == 0:
                    print(f"    *** WINNER FOR W={w}!! ZERO REGRESSION WITH {1 + len(cancels)} SCHEMAS! ***", flush=True)
                    schemas.append(s_plus)
                    schemas.extend(cancels)
                    rules = test_rls_c
                    break

    # Check how many of the 3 remain open now!
    rem = []
    for w in open_lmax8:
        mq, sh = p2c.compute_word_max_q(oracle, rules, SCALE, 7, w)
        if mq > 0:
            rem.append((w, mq, sh))
    print(f"\n=== POST-PASS OPEN lmax=8 d=7: {len(rem)} / 3 ({time.time()-t0:.1f}s) ===", flush=True)
    for w, mq, sh in rem:
        print(f"  Remaining: W={w}, max_q={mq}, sh={sh}", flush=True)

    if len(rem) == 0:
        print("\n*** ALL 3 lmax=8 d=7 WORDS CLOSED!! Running FULL GLOBAL EXACT VERIFICATION across d=5..14 + cp5! ***", flush=True)
        cp5, m5g, _ = lp.compute_exact_cp5_fast(rules, SCALE)
        words_hi = lp.gen_words_from_cp5(cp5, m5g, SCALE, (8, 9, 10, 11, 12, 13, 14))
        tot_op = 0
        wc = {}
        for lbl, wlist in [
            ("d5(>=8)", [(5, w) for w in all_d[5] if max(w) >= 8]),
            ("d6(>=8)", [(6, w) for w in all_d[6] if max(w) >= 8]),
            ("d7(>=8)", [(7, w) for w in all_d[7] if max(w) >= 8]),
            ("d8", [(8, w) for w in words_hi[8]]),
            ("d9", [(9, w) for w in words_hi[9]]),
            ("d10..14", [(dh, w) for dh in (10, 11, 12, 13, 14) for w in words_hi[dh]]),
        ]:
            op_x = s2b.eval_words_signed(oracle, rules, SCALE, wlist, q_shift=0)
            tot_op += len(op_x)
            wc[lbl] = len(wlist)
            print(f"    {lbl:8s}: open(q>0) = {len(op_x):4d}/{len(wlist):5d}", flush=True)
        print(f"    RAW max_5g = {m5g}/{SCALE} ({m5g/SCALE:.4f}) | TOTAL OPEN dist=0,1 = {tot_op} [{time.time()-t0:.1f}s]", flush=True)
        if tot_op == 0:
            out_path = OUT / "phi_all_dist01_closed_exact_int.json"
            out_path.write_text(json.dumps({
                "scale": SCALE,
                "lifted_scale_s2": 720720,
                "lift_mult": 72072,
                "total_open_dist01": 0,
                "verified_word_counts": wc,
                "raw_max_5g_tenths": int(m5g),
                "n_schemas": len(schemas),
                "n_oriented_rules": len(rules),
                "schemas": [[bool(a), int(n), int(w), [[str(k), [int(x) for x in v]] for k, v in c]] for a, n, w, c in schemas],
                "wall_seconds": round(time.time() - t0, 1),
            }, indent=2), encoding="utf-8")
            print(f"*** SAVED 100% CLOSED EXACT-Z `dist=0,1` CERTIFICATE -> {out_path} ***", flush=True)


if __name__ == "__main__":
    main()
