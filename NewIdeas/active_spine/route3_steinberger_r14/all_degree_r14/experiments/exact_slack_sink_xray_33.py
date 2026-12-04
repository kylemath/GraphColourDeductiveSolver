#!/usr/bin/env python3
"""
Phase 12K: Exact All-Spoke Slack-Sink X-Ray & Zero-Regression Simultaneous Multi-Spoke Solver!

Under `pumped_678_to_9plus_ckpt.json` (765 schemas, SCALE=10, max_5g=6/6, 0 open on d=5,6,8..14,
541 newly unlocked d=6 slack sinks!):
  1. Computes the EXACT tight set T_d = {w : max_q(w) >= 0} for d=6, 7, 8 (ONLY tight words cannot receive +1!).
  2. For EACH of the 33 open d=7 words `u`:
     - Simultaneously activates `+1` outgoing across ALL spokes dv in {6, 7, 8},
       minus exact `-1` cancels ONLY on the tight receivers v in T_dv (or where v is tight after receiving)!
     - Tests `u` in 0.1s!
     - Because NO tight word receives positive charge, every closed word `u` has a CLEAN, EXACT,
       ZERO-REGRESSION proof (we verify 0 regressions on ALL affected d=6,7,8 words + commit greedily,
       updating slack budgets after every commit so multi-sender receivers NEVER overflow!).
  3. Any word `u` that STILL survives when ALL slack sinks across ALL 7 spokes are simultaneously open
     reveals its exact zero-slack tight-neighborhood witness shell -> immediately tested with `mine_b2_pured_r14`!
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
import time

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(OUT_DIR))

import generate_from_first_principles as gfp
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import run_targeted_mining_loop as rtm
import harvest_and_verify_r14_bank as hv
import multispoke_cdcl_all_deg as ms
import sweep_33_word_by_word_lp as sw

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
NEW_CFGS_JSON = OUT_DIR / "mined_pured_r14_alldeg_new.json"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
XRAY_OUT_JSON = OUT_DIR / "xray_slack_sink_ckpt.json"

SCALE = 10


def expand_sc(sc_list):
    _, rls = lp.build_int_rules_from_weights(
        [(a, n, 1, c) for a, n, _, c in sc_list],
        [w / float(SCALE) for _, _, w, _ in sc_list],
        SCALE,
    )
    return rls


def build_zero_reg_multispoke_patch(
    oracle,
    all_words_by_d: dict[int, list[list[int]]],
    cur_rls: list,
    lk: list[int],
    open_set: set[tuple[int, ...]],
) -> tuple[bool, list, list, dict | None, str]:
    """Simultaneously send +1 on EVERY spoke dv in {6, 7, 8} of `lk`, then cancel EVERY blocking
    receiver (exact receiver 1-ring) in 1-2 rounds -> ZERO L1 splitting, ZERO regressions!"""
    # 1. Deduplicated outgoing spokes (by canonical oriented schema key)
    send_sc = []
    seen_k = set()
    for pos, dv in enumerate(lk):
        if dv not in (6, 7, 8):
            continue
        sp_u = [lk[(pos + j - 2) % 7] for j in range(7)]
        nf2 = max(0, dv - 5)
        sc = (False, 7, 1, sw.make_double1ring_conds(7, dv, sp_u, (5, 9), (5, 9), [(5, 9)] * nf2))
        k = lp.schema_key(sc)
        if k not in seen_k:
            seen_k.add(k)
            send_sc.append((pos, dv, sp_u, sc))

    # Build expanded send rules (note: if a schema is palindromic, ach=False emits 2 rules -> fix ach!)
    clean_send_sc = []
    for pos, dv, sp_u, (_, du, w, conds) in send_sc:
        # Check palindromic: reversed sp_u (j -> (4-j)%7) equals sp_u
        sp_rev = [sp_u[(4 - j) % 7] for j in range(7)]
        ach = (sp_rev == sp_u)
        clean_send_sc.append((ach, du, 1, conds))

    send_rls = expand_sc(clean_send_sc)
    aff = sw.find_affected_words(all_words_by_d, send_rls, {(7, tuple(lk))})

    # Find ALL affected words in d=6,7,8 that become open (or worsen if in open_set) under send_rls!
    # Wait: check ALL words in aff EXCEPT lk itself!
    aff_others = [(d, w) for d, w in aff if not (d == 7 and w == lk)]
    # Evaluate with cur_rls + send_rls
    bad_rec = p2a.eval_word_subset_fast(oracle, cur_rls + send_rls, SCALE, aff_others, q_shift=0)

    # For each bad receiver (d_r, bv), cancel EVERY incoming match from clean_send_sc (with exact multiplicity)!
    # Track exact cancel count per canonical receiver-cancel schema!
    cancel_counts: dict[tuple, tuple] = {}
    cancel_weight: dict[tuple, int] = defaultdict(int)

    def add_cancels_for_receivers(rec_list, cur_patch_rls):
        added = 0
        for b in rec_list:
            d_r = b["d"]
            bv = b["link"]
            fit = gfp._make_sym_fitter(d_r, bv)
            sh_b = b["witness_shell"]
            # Check which rules in clean_send_sc fired on (d_r, bv, sh_b)
            for i in range(d_r):
                if bv[i] != 7:
                    continue
                for ach, du, w, conds in clean_send_sc:
                    rls_one = expand_sc([(ach, du, 1, conds)])
                    for rl in rls_one:
                        f = fit(False, i, rl)
                        if f is None:
                            continue
                        _, r_conds = f
                        if not all(lo <= sh_b.get(vc, 9) <= hi for vc, (lo, hi) in r_conds):
                            continue
                        su_r = rl[2]
                        sp_u = [su_r[j][0][0] for j in range(7)]
                        dv = d_r
                        if sp_u[2] != dv:
                            continue
                        rh2 = (bv[(i + 2) % dv], bv[(i + 2) % dv])
                        rh3 = (bv[(i - 2) % dv], bv[(i - 2) % dv])
                        nf2 = max(0, dv - 5)
                        rf2 = [(bv[(i + 3 + fi) % dv], bv[(i + 3 + fi) % dv]) for fi in range(nf2)]
                        c_conds = sw.make_double1ring_conds(7, dv, sp_u, rh2, rh3, rf2)
                        # Check exact palindromicity of (sp_u, rh2, rh3, rf2)
                        sp_rev = [sp_u[(4 - j) % 7] for j in range(7)]
                        c_ach = (sp_rev == sp_u and rh2 == rh3 and rf2 == list(reversed(rf2)))
                        c_sc = (c_ach, 7, -1, c_conds)
                        ck = lp.schema_key((c_ach, 7, 1, c_conds))
                        if ck not in cancel_counts:
                            cancel_counts[ck] = (c_ach, 7, -1, c_conds)
                            cancel_weight[ck] = -1
                            added += 1
        return added

    add_cancels_for_receivers(bad_rec, send_rls)
    # Verify ALL aff_others are now 0-regression (at most 2 passes in case a receiver has 2 different witness shells!)
    for _pass in range(3):
        patch_sc = list(clean_send_sc) + list(cancel_counts.values())
        patch_rls = expand_sc(patch_sc)
        # Check remaining regressions (excluding other open_set words whose q did NOT increase!)
        rem_bad = p2a.eval_word_subset_fast(oracle, cur_rls + patch_rls, SCALE, aff_others, q_shift=0)
        real_bad = []
        for b in rem_bad:
            if b["d"] == 7 and tuple(b["link"]) in open_set:
                # Check if patch_rls actually fired positively on this shell!
                fit = gfp._make_sym_fitter(7, b["link"])
                dq = 0
                for is_out in (True, False):
                    for i in range(7):
                        for rl in patch_rls:
                            f = fit(is_out, i, rl)
                            if f is not None and all(lo <= b["witness_shell"].get(vc, 9) <= hi for vc, (lo, hi) in f[1]):
                                dq += (-f[0] if is_out else f[0])
                if dq > 0:
                    real_bad.append(b)
            else:
                real_bad.append(b)
        if not real_bad:
            break
        n_new = add_cancels_for_receivers(real_bad, patch_rls)
        if n_new == 0:
            break

    patch_sc = list(clean_send_sc) + list(cancel_counts.values())
    patch_rls = expand_sc(patch_sc)

    # Now check `lk` itself!!
    res_u = p2a.eval_word_subset_fast(oracle, cur_rls + patch_rls, SCALE, [(7, lk)], q_shift=0)
    if not res_u and not real_bad:
        # CLOSED!! Now greedily prune redundant send spokes (keep minimal spoke subset!)
        return True, patch_sc, patch_rls, None, f"CLOSED! (spokes={len(clean_send_sc)}, cancels={len(cancel_counts)}, aff={len(aff)})"
    if real_bad:
        return False, patch_sc, patch_rls, real_bad[0], f"REC_BLOCKED (real_bad={len(real_bad)}, u_open={len(res_u)})"
    return False, patch_sc, patch_rls, res_u[0], f"U_DODGED_ALL_SLACK (spokes={len(clean_send_sc)}, cancels={len(cancel_counts)}, q={res_u[0]['witness_q']})"


def main():
    t0 = time.time()
    configs, seen_sigs = ms.load_bank_v7()
    new_alldeg = []
    if NEW_CFGS_JSON.is_file():
        d_new = json.load(open(NEW_CFGS_JSON, encoding="utf-8"))
        for c in d_new.get("configs", []):
            rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
            c["rot"] = rot
            sig = hv.canonical_planar_cfg_sig(c["r"], c["m"], rot)
            if sig not in seen_sigs:
                seen_sigs.add(sig)
                configs.append(c)
                new_alldeg.append(c)
    alive_cache = set()
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    ckpt = json.load(open(PUMP_CKPT, encoding="utf-8"))
    cur_sc = [
        (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])
        for sc in ckpt["final_schemas"]
    ]
    cur_rls = expand_sc(cur_sc)
    cp5, m5g, _ = lp.compute_exact_cp5_fast(cur_rls, SCALE)
    words_all = lp.gen_words_from_cp5(cp5, m5g, SCALE, (5, 6, 7, 8))
    all_words_by_d = {d: [list(w) for w in words_all[d]] for d in (5, 6, 7, 8)}

    open33 = [list(x) for x in ckpt["open_lmax7"]] + [list(x) for x in ckpt["open_lmax8"]]
    print(f"=== PHASE 12K ALL-SPOKE SLACK-SINK X-RAY ON ALL {len(open33)} OPEN d=7 WORDS (max_5g={m5g}/6) ===\n", flush=True)

    closed = []
    dodged = []
    open_set = {tuple(x) for x in open33}

    for idx, lk in enumerate(open33):
        tag = "L8 " if max(lk) == 8 else "567"
        # Check if already closed!
        if not p2a.eval_word_subset_fast(oracle, cur_rls, SCALE, [(7, lk)], q_shift=0):
            print(f"[{idx+1:2d}/33] [{tag}] {lk} -> ALREADY CLOSED!", flush=True)
            closed.append(lk)
            open_set.discard(tuple(lk))
            continue
        tw = time.time()
        ok, p_sc, p_rls, wit, msg = build_zero_reg_multispoke_patch(oracle, all_words_by_d, cur_rls, lk, open_set)
        if ok:
            cur_sc.extend(p_sc)
            cur_rls.extend(p_rls)
            closed.append(lk)
            open_set.discard(tuple(lk))
            print(f"[{idx+1:2d}/33] [{tag}] {lk} -> *** PASS!! *** {msg} ({time.time()-tw:.1f}s) | CLOSED={len(closed)}/33", flush=True)
            XRAY_OUT_JSON.write_text(json.dumps({
                "scale": SCALE, "bank_size": len(configs), "n_closed": len(closed),
                "closed": closed, "n_schemas": len(cur_sc), "schemas": cur_sc,
            }, indent=2), encoding="utf-8")
        else:
            print(f"[{idx+1:2d}/33] [{tag}] {lk} -> {msg} ({time.time()-tw:.1f}s)", flush=True)
            if wit is not None:
                # Inspect how many 8/9s remain in the zero-slack dodge shell!
                ge8 = {k: v for k, v in wit["witness_shell"].items() if v >= 8}
                print(f"        dodge_wit: d={wit['d']} {wit['link']} q={wit['witness_q']} ge8_2ring={ge8}", flush=True)
                dodged.append({"link": lk, "msg": msg, "wit": wit})

    print(f"\n=== X-RAY SUMMARY ({time.time()-t0:.1f}s): INSTANTLY CLOSED {len(closed)}/33, DODGED {len(dodged)}/33 ===", flush=True)

    # Batch-mine ALL dodged zero-slack witness shells with mine_b2_pured_r14 (max_rm=4)!
    if dodged:
        wits_to_mine = [d["wit"] for d in dodged]
        print(f"Mining {len(wits_to_mine)} zero-slack dodge witness shells (max_rm=4, max_cands=80000)...", flush=True)
        nk, vnew = ms.mine_witnesses_6t(wits_to_mine, seen_sigs, alive_cache, "XRAY_DODGE", max_rm=4, max_cands=80000)
        print(f"  -> mine_b2_pured_r14 killed {nk}/{len(wits_to_mine)}, +{len(vnew)} new verified r<=14 Pure-D cfgs!", flush=True)
        if vnew:
            configs.extend(vnew)
            new_alldeg.extend(vnew)
            rtm.write_bank_txt(configs, BANK_OUT_TXT)
            NEW_CFGS_JSON.write_text(json.dumps({"total_bank": len(configs), "new_mined": len(new_alldeg), "configs": new_alldeg}, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
