#!/usr/bin/env python3
"""
Step 2I: Multi-Spoke Simultaneous Surgical 1-Ring CDCL + Chain-Bleed + Dodging-Shell Mining
to Close ALL 3 Final Open `lmax = 8` `d = 7` Words (`W1, W2, W3`) to `0` OPEN (`100.00%` dist=0,1)!

Idea:
  1. For each open word W_k, EVERY spoke direction `s_plus + pairwise-disjoint cancels` with
     `rec_still_open == 0` is monotone (`0` or `+1` outgoing from W_k, `0` net on all opened receivers).
  2. Adding MULTIPLE zero-regression spokes simultaneously forces any dodging shell of W_k to
     match cancel tuples on ALL added spokes simultaneously!
  3. Even stronger: for any opened `d = 8` receiver word `lk_8` that contains a `9+` neighbor,
     we can chain-bleed `+1` from `lk_8 -> 9+` instead of cancelling `W_k -> lk_8`, OR run
     `mine_b2_pured_r14` (`dred_exact64`-verified, `r <= 14`, `0` C-configs!) on the 14-16 vertex
     multi-spoke dodging witness!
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
import harvest_and_verify_r14_bank as hv
import run_targeted_mining_loop as rtm
import prong2a_crush_70_deg89_d7 as p2a
import prong2c_surgical_cdcl_endgame as p2c
import step2b_negative_slack_d89_and_lmax8 as s2b

BANK_TXT = OUT / "unified_pured_r14_bank_alldeg.txt"
PUMP_CKPT = OUT / "pumped_678_to_9plus_ckpt.json"
SCALE = 10


def build_exact_link_conds(lk: list[int], spoke_idx: int) -> tuple[bool, list]:
    d = len(lk)
    conds = [(".sp", [j, lk[(spoke_idx + j - 2) % d], lk[(spoke_idx + j - 2) % d]]) for j in range(d)]
    if d == 7:
        ach = p2c.is_pal_conds_nU7(conds)
    else:
        rls = ev.expand_signed_schemas([(False, d, 1, conds)])
        ach = len(rls) == 2 and rls[0] == rls[1]
    return ach, conds


def main():
    t0 = time.time()
    print("=== STEP 2I: MULTI-SPOKE SURGICAL CDCL + CHAIN-BLEED ON FINAL 3 lmax=8 d=7 WORDS ===", flush=True)
    oracle = lp.FastExactOracle(BANK_TXT)
    pump = json.load(open(PUMP_CKPT, encoding="utf-8"))
    schemas = [(bool(s[0]), int(s[1]), int(s[2]), [(str(k), [int(x) for x in v]) for k, v in s[3]]) for s in pump["final_schemas"]]
    rules = ev.expand_signed_schemas(schemas)
    open_lmax8 = [[int(x) for x in w] for w in pump["open_lmax8"]]

    all_d = {d: gfp.gen_expected_words(d) for d in (5, 6, 7, 8)}

    # Also compute exact 5-grams once for checking d=8 -> 9+ chain-bleeds!
    cp5_base, m5g_base, _ = lp.compute_exact_cp5_fast(rules, SCALE)
    words_hi_base = lp.gen_words_from_cp5(cp5_base, m5g_base, SCALE, (9, 10, 11, 12, 13, 14))
    w_9_14_base = [(dh, w) for dh in (9, 10, 11, 12, 13, 14) for w in words_hi_base[dh]]
    print(f"Base: {len(schemas)} schemas, raw max_5g={m5g_base}/{SCALE}, |w9..14|={len(w_9_14_base)}", flush=True)

    # Strategy 1: For each W, collect ALL zero-regression spoke packages (d_rec in {8, 7, 6, 5})
    # preferring d_rec=8 first (smallest cancels!), and ALSO try chain-bleeding opened d=8 words that have a 9+ neighbor!
    for w in open_lmax8:
        print(f"\n==================== TARGET W = {w} ====================", flush=True)
        # First check d=8 spoke with chain-bleed!
        spoke8_idxs = [i for i in range(7) if w[i] == 8]
        closed_this = False
        for i8 in spoke8_idxs:
            ach, conds = build_exact_link_conds(w, i8)
            a_nb, b_nb = w[(i8 - 1) % 7], w[(i8 + 1) % 7]
            cand8 = [(8, lk) for lk in all_d[8] if p2a.has_3gram_sym(lk, a_nb, 7, b_nb)]
            s_plus = (ach, 7, 1, conds)
            rls_t = rules + ev.expand_signed_schemas([s_plus])
            op8 = s2b.eval_words_signed(oracle, rls_t, SCALE, cand8, q_shift=0)
            print(f"  [d8-bleed] spoke[{i8}] (7->8): opened {len(op8)} d=8 words:", flush=True)
            for rw in op8[:12]:
                print(f"    opened d8: {rw['link']} (max={max(rw['link'])}, q={rw['witness_q']})", flush=True)
            # Separate op8 into: (a) has a 9 neighbor (can try bleeding 8->9+!), (b) lmax <= 8 (cancel or bleed to 8!)
            bleed_schemas = []
            cancel_links = []
            for rw in op8:
                lk8 = rw["link"]
                if 9 in lk8:
                    # Try adding +1 from exact lk8 -> 9!
                    j9 = lk8.index(9)
                    b_ach, b_conds = build_exact_link_conds(lk8, j9)
                    s_b = (b_ach, 8, 1, b_conds)
                    # Check if s_b keeps max_5g <= 6 AND opens 0 words in d=9..14!
                    rls_b = rls_t + ev.expand_signed_schemas(bleed_schemas + [s_b])
                    cp5_b, m5g_b, _ = lp.compute_exact_cp5_fast(rls_b, SCALE)
                    if m5g_b <= 6:
                        # Check affected d9..14 words!
                        nb_a, nb_b = lk8[(j9 - 1) % 8], lk8[(j9 + 1) % 8]
                        aff_9_14 = [(dh, lw) for dh, lw in w_9_14_base if p2a.has_3gram_sym(lw, nb_a, 8, nb_b)]
                        op_hi = s2b.eval_words_signed(oracle, rls_b, SCALE, aff_9_14, q_shift=0)
                        cl_lk8, _, _ = p2c.check_word_at_threshold(oracle, rls_b, SCALE, 8, lk8, q_ge=1)
                        if not op_hi and cl_lk8:
                            bleed_schemas.append(s_b)
                            print(f"      -> BLEED SUCCESS for {lk8} -> 9+ (0 d9..14 open, max_5g={m5g_b})!", flush=True)
                            continue
                cancel_links.append(lk8)
            # Cancel ONLY the non-bled d=8 links!
            tups = set()
            for lk8 in cancel_links:
                tups.update(p2c.extract_cancel_tuples(ach, conds, 8, lk8))
            cancels = [(ach and (t == t[::-1]), 7, -1, conds + p2c.tuple_to_conds(t)) for t in sorted(tups)]
            pkg8 = [s_plus] + cancels + bleed_schemas
            rls_pkg8 = rules + ev.expand_signed_schemas(pkg8)
            cl_w8, sh_w8, q_w8 = p2c.check_word_at_threshold(oracle, rls_pkg8, SCALE, 7, w, q_ge=1)
            op8_chk = s2b.eval_words_signed(oracle, rls_pkg8, SCALE, [(8, rw["link"]) for rw in op8], q_shift=0)
            print(f"  [d8-bleed result] bled={len(bleed_schemas)}, cancels={len(cancels)} -> W_closed={cl_w8} (q={q_w8}), op8_chk={len(op8_chk)}, sh={sh_w8}", flush=True)
            if cl_w8 and len(op8_chk) == 0:
                print(f"  *** CLOSED W={w} PURELY BY 7->8 + CHAIN-BLEED ({len(pkg8)} schemas)!! ***", flush=True)
                schemas.extend(pkg8)
                rules = rls_pkg8
                closed_this = True
                break

        if closed_this:
            continue

        # Strategy 2: Combine ALL zero-regression spoke packages (7->8, 7->5, 7->6, 7->7) simultaneously!
        print(f"  [Multi-Spoke] Combining ALL zero-regression spokes on W={w} simultaneously...", flush=True)
        combo_schemas = []
        combo_rls = list(rules)
        used_spokes = []
        # Order spokes by fewest cancels: 8, 5, 6, 7!
        order = sorted(range(7), key=lambda i: (0 if w[i] == 8 else (1 if w[i] == 5 else (2 if w[i] == 6 else 3)), i))
        for i in order:
            d_rec = w[i]
            ach, conds = build_exact_link_conds(w, i)
            a_nb, b_nb = w[(i - 1) % 7], w[(i + 1) % 7]
            cand_rec = [(d_rec, lk) for lk in all_d[d_rec] if p2a.has_3gram_sym(lk, a_nb, 7, b_nb)]
            if d_rec == 7:
                cand_rec = [(d_rec, lk) for d_rec, lk in cand_rec if max(lk) >= 8]
            s_plus = (ach, 7, 1, conds)
            t_rls = combo_rls + ev.expand_signed_schemas([s_plus])
            op_rec = s2b.eval_words_signed(oracle, t_rls, SCALE, cand_rec, q_shift=0)
            tups = set()
            for rw in op_rec:
                tups.update(p2c.extract_cancel_tuples(ach, conds, d_rec, rw["link"]))
            cancels = [(ach and (t == t[::-1]), 7, -1, conds + p2c.tuple_to_conds(t)) for t in sorted(tups)]
            pkg = [s_plus] + cancels
            t_rls_c = combo_rls + ev.expand_signed_schemas(pkg)
            op_rec_c = s2b.eval_words_signed(oracle, t_rls_c, SCALE, [(d_rec, rw["link"]) for rw in op_rec], q_shift=0) if op_rec else []
            if len(op_rec_c) == 0:
                combo_schemas.extend(pkg)
                combo_rls = t_rls_c
                used_spokes.append((i, d_rec, len(cancels)))
                cl_w, sh_w, q_w = p2c.check_word_at_threshold(oracle, combo_rls, SCALE, 7, w, q_ge=1)
                print(f"    + spoke[{i}] (7->{d_rec}, {len(cancels)} cancels) -> W_closed={cl_w} (q={q_w}), sh={sh_w}", flush=True)
                if cl_w:
                    print(f"    *** MULTI-SPOKE CLOSED W={w} WITH ZERO REGRESSION ({len(combo_schemas)} schemas, spokes={used_spokes})!! ***", flush=True)
                    schemas.extend(combo_schemas)
                    rules = combo_rls
                    closed_this = True
                    break
            else:
                print(f"    (skip spoke[{i}] 7->{d_rec}: rec_still_open={len(op_rec_c)})", flush=True)

        if not closed_this:
            print(f"  [Multi-Spoke incomplete] W={w} STILL survived all {len(used_spokes)} spokes! Final witness sh={sh_w}", flush=True)

    # Check final status of the 3 words!
    rem = []
    for w in open_lmax8:
        mq, sh = p2c.compute_word_max_q(oracle, rules, SCALE, 7, w)
        if mq > 0:
            rem.append((w, mq, sh))
    print(f"\n=== STEP 2I SUMMARY: {3 - len(rem)} / 3 CLOSED ({len(rem)} remaining) [{time.time()-t0:.1f}s] ===", flush=True)
    for w, mq, sh in rem:
        print(f"  Remaining: W={w}, max_q={mq}, sh={sh}", flush=True)

    if len(rem) == 0:
        print("\n*** ALL 3 FINAL lmax=8 d=7 WORDS CLOSED!! Running FULL UN-CACHED GLOBAL VERIFICATION (d=5..14 + cp5)! ***", flush=True)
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
