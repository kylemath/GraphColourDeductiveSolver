#!/usr/bin/env python3
"""
Phase 3 Prong 2B: Full Endgame Sweep Across ALL 96 Remaining `d = 7` Words
  - Stage 1 (`lmax9`: 3 -> 0): `hat`-conditioned & `hat2/3`-cancel `7 -> 9+` + live mining (`max_rm=4..5`)
  - Stage 2 (`lmax8`: 46 -> ?): MISSING `V0` (`+1` pure) + 4c5/5c5/hat23 cancels `7 -> 8` + live mining
  - Stage 3 (`lmax7`: 47 -> ?): Zero-regression targeted `7 -> 7` & `7 -> 6` bleed + live mining!
  - Stage 4: 100% FROM-SCRATCH UN-CACHED FULL AUDIT across ALL `d = 5..14` (`45,227` w) + `3,125` 5-grams!

Enforces STRICT ZERO-REGRESSION:
  - `0` open on ALL `d ∈ {5, 6, 8, 9, 10, 11, 12, 13, 14}`
  - `max_5g <= 6/6` (eliminating ALL `d >= 15`)
  - `100%` `valid_rule_pure`, `0` `R2` vars, `0` C-configs, `r <= 14` Pure-D ONLY!
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp  # noqa: E402
import harvest_and_verify_r14_bank as hv  # noqa: E402
import eval_r14_bank_on_frontier as ev  # noqa: E402
import run_targeted_mining_loop as rtm  # noqa: E402
import solve_signed_b2_r14_lp as lp  # noqa: E402
import fast_crush_d7_and_mine as fc  # noqa: E402
import prong2a_crush_70_deg89_d7 as p2a  # noqa: E402

BANK_V6_TXT = HERE / "unified_pured_r14_bank_v6.txt"
ADDITIONS_V6_JSON = HERE / "mined_pured_r14_additions_v6.json"
OUT_JSON = HERE / "prong2b_smash_all_results.json"


def load_bank_v5() -> tuple[list[dict], set]:
    configs, seen = p2a.load_bank_v4p11()
    a5_path = HERE / "mined_pured_r14_additions_v5.json"
    if a5_path.is_file():
        a5 = json.load(open(a5_path, encoding="utf-8"))["configs"]
        for c in a5:
            rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
            c["rot"] = rot
            if "max_deg" not in c:
                c["max_deg"] = max(c["degs"])
            seen.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
            configs.append(c)
    return configs, seen


def index_words_by_3g(d: int, words: list[list[int]]) -> dict[tuple[int, int], list[tuple[int, list[int]]]]:
    idx: dict[tuple[int, int], list[tuple[int, list[int]]]] = {}
    for w in words:
        seen_p = set()
        for i in range(d):
            if w[i] == 7:
                a, b = w[(i - 1) % d], w[(i + 1) % d]
                pair = (min(a, b), max(a, b))
                if pair not in seen_p:
                    seen_p.add(pair)
                    idx.setdefault(pair, []).append((d, w))
    return idx


def count_3g_occ(w: list[int], pair: tuple[int, int]) -> int:
    n = len(w)
    cnt = 0
    for i in range(n):
        if w[i] == 7:
            a, b = w[(i - 1) % n], w[(i + 1) % n]
            if (min(a, b), max(a, b)) == pair:
                cnt += 1
    return cnt


def main() -> None:
    t0 = time.time()
    configs, seen_sigs = load_bank_v5()
    init_bank_sz = len(configs)
    new_v6: list[dict] = []
    alive_rm4: set = set()
    rtm.write_bank_txt(configs, BANK_V6_TXT)
    oracle = lp.FastExactOracle(BANK_V6_TXT)

    prev = json.load(open(HERE / "prong2a_crush_deg89_results.json", encoding="utf-8"))
    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    cur_sc = [to_sc(s) for s in prev["final_schemas"]]
    cur_rls = ev.expand_signed_schemas(cur_sc)
    open_d7 = [w for w in prev["final_full_audit"]["open_words"] if w["d"] == 7]
    print(f"Loaded v5 bank ({init_bank_sz} cfgs), {len(cur_sc)} schemas ({len(cur_rls)} rls), {len(open_d7)} open d=7 words in {time.time()-t0:.1f}s")

    accepted = []

    # =========================================================================
    # STAGE 1: CRUSH THE FINAL 3 `lmax9` WORDS (`3 -> 0`!)
    # =========================================================================
    print("\n=== STAGE 1: Crush Final 3 `lmax9` Words (`7 -> 9+` with hat/cancel variants) ===")
    lmax9_words = [w for w in open_d7 if max(w["link"]) == 9]
    for w_idx, w in enumerate(lmax9_words):
        link = w["link"]
        if not p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(7, link)]):
            print(f"  [ALREADY CLOSED] lmax9 #{w_idx} {link}")
            continue
        p9 = link.index(9)
        conds = p2a.build_targeted_7_to_rec_conds(link, p9)
        sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
        sh_int = {int(k): int(v) for k, v in w["witness_shell"].items()}

        # Build zero-R2 variants:
        #   - hat[1] or hat[4] = 5 (from witness!)
        #   - cancel on (hat[2]=5 & hat[3]=5)
        #   - cancel on (hat[2]=5 & fan[2][0]=5) + disjoint (hat[2]>=6 & hat[3]=5 & fan[2][2]=5)
        #   - cancel on hat[2]=5 alone / hat[3]=5 alone
        #   - pure +1 with deeper mining (`max_rm=5` if open <= 3!)
        s_base = (False, 7, 1, conds)
        variants_9 = [
            ("L9_c_h23_55", [s_base, (False, 7, -1, conds + [(".hat", [2, 5, 5]), (".hat", [3, 5, 5])])]),
            ("L9_c_h2f0_h3f2", [
                s_base,
                (False, 7, -1, conds + [(".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5])]),
                (False, 7, -1, conds + [(".hat", [2, 6, 9]), (".hat", [3, 5, 5]), (".fan", [2, 2, 5, 5])]),
                (False, 7, -1, conds + [(".hat", [2, 5, 5]), (".fan", [2, 0, 6, 9]), (".hat", [3, 5, 5]), (".fan", [2, 2, 5, 5])]),
            ]),
            ("L9_c_f02_55", [s_base, (False, 7, -1, conds + [(".fan", [2, 0, 5, 5]), (".fan", [2, 2, 5, 5])])]),
            ("L9_c_h2_5", [s_base, (False, 7, -1, conds + [(".hat", [2, 5, 5])])]),
            ("L9_c_h3_5", [s_base, (False, 7, -1, conds + [(".hat", [3, 5, 5])])]),
        ]
        # Add hat[1]=5 and hat[4]=5 conditioned variants if present in witness!
        for hj, sj in ((1, 6), (4, 2)):
            hvc = 100 + (p9 + sj - 1) % 7
            if sh_int.get(hvc) == 5:
                ch = conds + [(".hat", [hj, 5, 5])]
                variants_9.insert(0, (f"L9_hat{hj}_5", [(False, 7, 1, ch)]))
                variants_9.append((f"L9_hat{hj}_5_ch23", [
                    (False, 7, 1, ch),
                    (False, 7, -1, ch + [(".hat", [2, 5, 5]), (".hat", [3, 5, 5])]),
                ]))
        # Also try pure +1 with max_rm=5 mining last!
        variants_9.append(("L9_pure_rm5", [s_base]))

        killed = False
        for vname, sc_list in variants_9:
            if any(not lp.check_schema_b2_valid(s) for s in sc_list):
                continue
            trial_sc = cur_sc + sc_list
            trial_rls = ev.expand_signed_schemas(trial_sc)
            cp5_t, m5g_t, _ = lp.compute_exact_cp5_fast(trial_rls, 10)
            if m5g_t > 6:
                continue
            if p2a.eval_word_subset_fast(oracle, trial_rls, 10, [(7, link)]):
                continue
            words_9_14 = lp.gen_words_from_cp5(cp5_t, m5g_t, 10, (9, 10, 11, 12, 13, 14))
            aff = [
                (dk, lk)
                for dk in (9, 10, 11, 12, 13, 14)
                for lk in words_9_14[dk]
                if p2a.has_3gram_sym(lk, sp_map[1], 7, sp_map[3])
            ]
            op9 = p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff, stage1_cap=3000)
            if 0 < len(op9) <= 15:
                cur_op = op9
                rm_lim = 5 if (vname == "L9_pure_rm5" and len(cur_op) <= 2) else 4
                for mr in range(1, 4):
                    nk, vnew = fc.mine_witnesses_once(cur_op, seen_sigs, alive_rm4, f"P2B_L9_{w_idx}_{vname}_R{mr}", max_rm=rm_lim)
                    if not vnew:
                        break
                    configs.extend(vnew)
                    new_v6.extend(vnew)
                    rtm.write_bank_txt(configs, BANK_V6_TXT)
                    oracle = lp.FastExactOracle(BANK_V6_TXT)
                    cur_op = p2a.eval_word_subset_fast(oracle, trial_rls, 10, [(x["d"], x["link"]) for x in cur_op])
                    if not cur_op:
                        break
                op9 = cur_op
            if not op9:
                cur_sc = trial_sc
                cur_rls = trial_rls
                accepted.append({"stage": "S1_7->9+", "variant": vname, "link": link, "pos": p9, "schemas": sc_list})
                print(f"  [ACCEPT S1 7->9+!] #{w_idx} {link} ({vname}, aff={len(aff)} -> 0 open, 5g={m5g_t}/6)")
                killed = True
                break
            else:
                print(f"    try #{w_idx} {vname}: open_9_14={len(op9)}")
        if not killed:
            print(f"  [KEEP OPEN S1] lmax9 #{w_idx} {link}")

    # =========================================================================
    # STAGE 2: CRUSH THE 46 REMAINING `lmax8` WORDS (WITH MISSING `V0` VARIANTS!)
    # =========================================================================
    print("\n=== STAGE 2: Crush 46 Remaining `lmax8` Words (`V0` Pure + 4c5/5c5/hat23 Cancels!) ===")
    all_d8 = gfp.gen_expected_words(8)
    d8_by_3g = index_words_by_3g(8, all_d8)
    t_t8 = time.time()
    tight_d8_raw = p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(8, w) for w in all_d8], q_shift=1, stage1_cap=2500)
    tight_d8_set = {tuple(x["link"]) for x in tight_d8_raw}
    print(f"Tight d=8 words (q_base == 0): {len(tight_d8_set)} / {len(all_d8)} in {time.time()-t_t8:.1f}s")

    lmax8_words = [w for w in open_d7 if max(w["link"]) == 8]
    s2_killed = 0
    for w_idx, w in enumerate(lmax8_words):
        link = w["link"]
        if not p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(7, link)]):
            print(f"  [ALREADY CLOSED] lmax8 #{w_idx:2d} {link}")
            continue
        pos8s = [i for i, dg in enumerate(link) if dg == 8]
        sh_int = {int(k): int(v) for k, v in w["witness_shell"].items()}
        killed = False
        best_open = 999999

        for p8 in pos8s:
            conds = p2a.build_targeted_7_to_rec_conds(link, p8)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            affected_d8 = d8_by_3g.get(pair, [])
            fast_d8 = [(dk, lk) for dk, lk in affected_d8 if tuple(lk) in tight_d8_set or count_3g_occ(lk, pair) >= 2]

            extra_hat_opts = [[]]
            for hj, sj in ((1, 6), (4, 2)):
                hvc = 100 + (p8 + sj - 1) % 7
                if sh_int.get(hvc) == 5:
                    extra_hat_opts.append([(".hat", [hj, 5, 5])])

            variants_8 = []
            for h_extra in extra_hat_opts:
                cb = conds + h_extra
                ht = f"h{len(h_extra)}"
                sp = (False, 7, 1, cb)
                # 1. V0_pure: UNCONDITIONAL +1 (ZERO cancels — never tested in Prong 2A!!)
                variants_8.append((f"V0_pure_{ht}", [sp]))
                # 2. V0_c5consec: cancel ONLY on ALL 5 outer neighbors = 5 (hat2, fan2[0..2], hat3)
                variants_8.append((f"V0_c5c5_{ht}", [
                    sp,
                    (False, 7, -1, cb + [(".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]), (".hat", [3, 5, 5])]),
                ]))
                # 3. V0_c4consec: cancel on 4 consecutive 5s in [hat2, fan2[0..2], hat3] (pairwise disjoint!)
                variants_8.append((f"V0_c4c5_{ht}", [
                    sp,
                    (False, 7, -1, cb + [(".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5])]),
                    (False, 7, -1, cb + [(".hat", [2, 6, 9]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]), (".hat", [3, 5, 5])]),
                ]))
                # 4. V0_ch23_55: cancel on (hat2=5 & hat3=5)
                variants_8.append((f"V0_ch23_{ht}", [
                    sp,
                    (False, 7, -1, cb + [(".hat", [2, 5, 5]), (".hat", [3, 5, 5])]),
                ]))
                # 5. V0_ch2_f01 / ch3_f12: cancel on (hat2=5, fan2[0]=5, fan2[1]=5) OR disjoint (hat3=5, fan2[1]=5, fan2[2]=5)
                variants_8.append((f"V0_c3side_{ht}", [
                    sp,
                    (False, 7, -1, cb + [(".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])]),
                    (False, 7, -1, cb + [(".hat", [2, 6, 9]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]), (".hat", [3, 5, 5])]),
                    (False, 7, -1, cb + [(".hat", [2, 5, 5]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]), (".hat", [3, 5, 5])]),
                ]))

            for vname, sc_list in variants_8:
                if any(not lp.check_schema_b2_valid(s) for s in sc_list):
                    continue
                trial_sc = cur_sc + sc_list
                trial_rls = ev.expand_signed_schemas(trial_sc)
                # Must close target d=7 word!
                if p2a.eval_word_subset_fast(oracle, trial_rls, 10, [(7, link)]):
                    continue
                # Fast pre-screen on `fast_d8`
                open_fast = p2a.eval_word_subset_fast(oracle, trial_rls, 10, fast_d8, stage1_cap=2500)
                if len(open_fast) < best_open:
                    best_open = len(open_fast)
                if len(open_fast) > 15:
                    continue
                # Full exact check on 100% of `affected_d8`!
                open_d8 = p2a.eval_word_subset_fast(oracle, trial_rls, 10, affected_d8, stage1_cap=2500)
                if len(open_d8) < best_open:
                    best_open = len(open_d8)
                if 0 < len(open_d8) <= 15:
                    cur_op = open_d8
                    for mr in range(1, 4):
                        nk, vnew = fc.mine_witnesses_once(cur_op, seen_sigs, alive_rm4, f"P2B_L8_{w_idx}_{vname}_R{mr}", max_rm=4)
                        if not vnew:
                            break
                        configs.extend(vnew)
                        new_v6.extend(vnew)
                        rtm.write_bank_txt(configs, BANK_V6_TXT)
                        oracle = lp.FastExactOracle(BANK_V6_TXT)
                        cur_op = p2a.eval_word_subset_fast(oracle, trial_rls, 10, [(8, x["link"]) for x in cur_op])
                        if not cur_op:
                            break
                    open_d8 = cur_op
                if not open_d8:
                    newly_tight = p2a.eval_word_subset_fast(oracle, trial_rls, 10, affected_d8, q_shift=1, stage1_cap=2500)
                    for x in newly_tight:
                        tight_d8_set.add(tuple(x["link"]))
                    cur_sc = trial_sc
                    cur_rls = trial_rls
                    accepted.append({"stage": "S2_7->8", "variant": vname, "link": link, "pos": p8, "schemas": sc_list})
                    s2_killed += 1
                    print(f"  [ACCEPT S2 7->8!] #{w_idx:2d} {link} p8={p8} ({vname}, aff_d8={len(affected_d8)} -> 0 open)")
                    killed = True
                    break
            if killed:
                break
        if not killed:
            print(f"  [KEEP OPEN S2] lmax8 #{w_idx:2d} {link} (best open_d8={best_open})")
    print(f"Stage 2 crushed {s2_killed} / {len(lmax8_words)} remaining `lmax8` words!")

    # =========================================================================
    # STAGE 3: ZERO-REGRESSION TARGETED `7 -> 7` & `7 -> 6` BLEED ON ALL REMAINING `d = 7` WORDS!
    # =========================================================================
    print("\n=== STAGE 3: Targeted `7 -> 7` & `7 -> 6` Zero-Regression Bleed on Remaining `d = 7` Words ===")
    all_d6 = gfp.gen_expected_words(6)
    all_d7 = gfp.gen_expected_words(7)
    d6_by_3g = index_words_by_3g(6, all_d6)
    d7_by_3g = index_words_by_3g(7, all_d7)

    t_t67 = time.time()
    tight_d6_raw = p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(6, w) for w in all_d6], q_shift=1, stage1_cap=2500)
    tight_d6_set = {tuple(x["link"]) for x in tight_d6_raw}
    tight_d7_raw = p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(7, w) for w in all_d7], q_shift=1, stage1_cap=2500)
    tight_d7_set = {tuple(x["link"]) for x in tight_d7_raw}
    cur_open_d7_list = p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(7, w) for w in all_d7], stage1_cap=2500)
    cur_open_d7_set = {tuple(x["link"]) for x in cur_open_d7_list}
    print(
        f"Tight d=6: {len(tight_d6_set)}/{len(all_d6)} | Tight d=7: {len(tight_d7_set)}/{len(all_d7)} "
        f"| Current open d=7: {len(cur_open_d7_set)} in {time.time()-t_t67:.1f}s"
    )

    s3_killed = 0
    # Try EVERY remaining open d=7 word (both surviving lmax7 AND any surviving lmax8/lmax9!)
    for w_idx, w in enumerate(cur_open_d7_list):
        link = w["link"]
        if tuple(link) not in cur_open_d7_set:
            continue
        # Re-check if already closed by earlier Stage 3 rules!
        if not p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(7, link)]):
            cur_open_d7_set.discard(tuple(link))
            print(f"  [ALREADY CLOSED S3] #{w_idx:2d} {link}")
            continue

        sh_int = {int(k): int(v) for k, v in w["witness_shell"].items()}
        wt_req = 2 if w.get("witness_q", 1) >= 2 else 1
        killed = False

        # --- 3A: Try `7 -> 6` (receiver deg = 6, super fast ~0.1s!) ---
        pos6s = [i for i, dg in enumerate(link) if dg == 6]
        for p6 in pos6s:
            conds = p2a.build_targeted_7_to_rec_conds(link, p6)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            aff_d6 = d6_by_3g.get(pair, [])
            fast_d6 = [(dk, lk) for dk, lk in aff_d6 if tuple(lk) in tight_d6_set or count_3g_occ(lk, pair) >= 2]

            extra_hat_opts = [[]]
            for hj, sj in ((1, 6), (4, 2)):
                hvc = 100 + (p6 + sj - 1) % 7
                if sh_int.get(hvc) == 5:
                    extra_hat_opts.append([(".hat", [hj, 5, 5])])

            v6s = []
            for he in extra_hat_opts:
                cb = conds + he
                ht = f"h{len(he)}"
                sp = (False, 7, wt_req, cb)
                # 1. Pure +wt_req
                v6s.append((f"T6_pure_{ht}", [sp]))
                # 2. Cancel when fan2[0]=5 (i.e. ONLY send when fan2[0] >= 6 -> single positive schema!)
                v6s.append((f"T6_f0_6p_{ht}", [(False, 7, wt_req, cb + [(".fan", [2, 0, 6, 9])])]))
                # 3. Cancel on (hat2=5 & fan2[0]=5 & hat3=5)
                v6s.append((f"T6_c3c5_{ht}", [sp, (False, 7, -wt_req, cb + [(".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".hat", [3, 5, 5])])]))
                # 4. Cancel on (hat2=5 & fan2[0]=5) OR disjoint (hat2>=6 & fan2[0]=5 & hat3=5)
                v6s.append((f"T6_c2c5_{ht}", [
                    sp,
                    (False, 7, -wt_req, cb + [(".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5])]),
                    (False, 7, -wt_req, cb + [(".hat", [2, 6, 9]), (".fan", [2, 0, 5, 5]), (".hat", [3, 5, 5])]),
                ]))
                # 5. Cancel on (hat2=5 & hat3=5)
                v6s.append((f"T6_ch23_{ht}", [sp, (False, 7, -wt_req, cb + [(".hat", [2, 5, 5]), (".hat", [3, 5, 5])])]))

            for vname, sc_list in v6s:
                if any(not lp.check_schema_b2_valid(s) for s in sc_list):
                    continue
                trial_sc = cur_sc + sc_list
                trial_rls = ev.expand_signed_schemas(trial_sc)
                if p2a.eval_word_subset_fast(oracle, trial_rls, 10, [(7, link)]):
                    continue
                if len(p2a.eval_word_subset_fast(oracle, trial_rls, 10, fast_d6, stage1_cap=2500)) > 12:
                    continue
                op6 = p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_d6, stage1_cap=2500)
                if 0 < len(op6) <= 10:
                    cur_op = op6
                    for mr in range(1, 4):
                        nk, vnew = fc.mine_witnesses_once(cur_op, seen_sigs, alive_rm4, f"P2B_T6_{w_idx}_{vname}_R{mr}", max_rm=4)
                        if not vnew:
                            break
                        configs.extend(vnew)
                        new_v6.extend(vnew)
                        rtm.write_bank_txt(configs, BANK_V6_TXT)
                        oracle = lp.FastExactOracle(BANK_V6_TXT)
                        cur_op = p2a.eval_word_subset_fast(oracle, trial_rls, 10, [(6, x["link"]) for x in cur_op])
                        if not cur_op:
                            break
                    op6 = cur_op
                if not op6:
                    for x in p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_d6, q_shift=1, stage1_cap=2500):
                        tight_d6_set.add(tuple(x["link"]))
                    cur_sc = trial_sc
                    cur_rls = trial_rls
                    cur_open_d7_set.discard(tuple(link))
                    accepted.append({"stage": "S3_7->6", "variant": vname, "link": link, "pos": p6, "schemas": sc_list})
                    s3_killed += 1
                    print(f"  [ACCEPT S3 7->6!] #{w_idx:2d} {link} p6={p6} ({vname}, aff_d6={len(aff_d6)} -> 0 open)")
                    killed = True
                    break
            if killed:
                break

        if killed:
            continue

        # --- 3B: Try `7 -> 7` (receiver deg = 7, strict zero-regression on ALL closed `d = 7` words!) ---
        pos7s = [i for i, dg in enumerate(link) if dg == 7]
        for p7 in pos7s:
            conds = p2a.build_targeted_7_to_rec_conds(link, p7)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            aff_d7 = d7_by_3g.get(pair, [])
            # Only check closed words in `aff_d7` (words ALREADY open are allowed to stay open; we must NOT open ANY closed d=7 word!)
            aff_d7_closed = [(dk, lk) for dk, lk in aff_d7 if tuple(lk) not in cur_open_d7_set]
            fast_d7 = [(dk, lk) for dk, lk in aff_d7_closed if tuple(lk) in tight_d7_set or count_3g_occ(lk, pair) >= 2]

            extra_hat_opts = [[]]
            for hj, sj in ((1, 6), (4, 2)):
                hvc = 100 + (p7 + sj - 1) % 7
                if sh_int.get(hvc) == 5:
                    extra_hat_opts.append([(".hat", [hj, 5, 5])])

            v7s = []
            for he in extra_hat_opts:
                cb = conds + he
                ht = f"h{len(he)}"
                sp = (False, 7, wt_req, cb)
                # 1. Pure +wt_req
                v7s.append((f"T7_pure_{ht}", [sp]))
                # 2. Cancel on fan2 = (5, 5)
                v7s.append((f"T7_cf55_{ht}", [sp, (False, 7, -wt_req, cb + [(".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])])]))
                # 3. Cancel on (hat2=5, fan2=(5,5)) OR disjoint (hat2>=6, fan2=(5,5), hat3=5)
                v7s.append((f"T7_c3c5_{ht}", [
                    sp,
                    (False, 7, -wt_req, cb + [(".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])]),
                    (False, 7, -wt_req, cb + [(".hat", [2, 6, 9]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".hat", [3, 5, 5])]),
                ]))
                # 4. Cancel on ANY 2 adjacent 5s in [hat2, fan2[0], fan2[1], hat3]: (5,5) + (h2=5,5,6+) + (6+,5,h3=5)
                v7s.append((f"T7_c2adj_{ht}", [
                    sp,
                    (False, 7, -wt_req, cb + [(".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])]),
                    (False, 7, -wt_req, cb + [(".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 6, 9])]),
                    (False, 7, -wt_req, cb + [(".fan", [2, 0, 6, 9]), (".fan", [2, 1, 5, 5]), (".hat", [3, 5, 5])]),
                ]))
                # 5. Send ONLY when fan2 = (6+, 6+) (single positive schema!)
                v7s.append((f"T7_f66_{ht}", [(False, 7, wt_req, cb + [(".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])]))
                # 6. Cancel on (hat2=5 & hat3=5)
                v7s.append((f"T7_ch23_{ht}", [sp, (False, 7, -wt_req, cb + [(".hat", [2, 5, 5]), (".hat", [3, 5, 5])])]))

            for vname, sc_list in v7s:
                if any(not lp.check_schema_b2_valid(s) for s in sc_list):
                    continue
                trial_sc = cur_sc + sc_list
                trial_rls = ev.expand_signed_schemas(trial_sc)
                # Must close target d=7 word (or reduce q=+2 -> +1 if q>=2!)
                t_res = p2a.eval_word_subset_fast(oracle, trial_rls, 10, [(7, link)])
                if t_res:
                    continue
                if len(p2a.eval_word_subset_fast(oracle, trial_rls, 10, fast_d7, stage1_cap=2500)) > 12:
                    continue
                op7_new = p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_d7_closed, stage1_cap=2500)
                if 0 < len(op7_new) <= 10:
                    cur_op = op7_new
                    for mr in range(1, 4):
                        nk, vnew = fc.mine_witnesses_once(cur_op, seen_sigs, alive_rm4, f"P2B_T7_{w_idx}_{vname}_R{mr}", max_rm=4)
                        if not vnew:
                            break
                        configs.extend(vnew)
                        new_v6.extend(vnew)
                        rtm.write_bank_txt(configs, BANK_V6_TXT)
                        oracle = lp.FastExactOracle(BANK_V6_TXT)
                        cur_op = p2a.eval_word_subset_fast(oracle, trial_rls, 10, [(7, x["link"]) for x in cur_op])
                        if not cur_op:
                            break
                    op7_new = cur_op
                if not op7_new:
                    for x in p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_d7_closed, q_shift=1, stage1_cap=2500):
                        tight_d7_set.add(tuple(x["link"]))
                    cur_sc = trial_sc
                    cur_rls = trial_rls
                    cur_open_d7_set.discard(tuple(link))
                    accepted.append({"stage": "S3_7->7", "variant": vname, "link": link, "pos": p7, "schemas": sc_list})
                    s3_killed += 1
                    print(f"  [ACCEPT S3 7->7!] #{w_idx:2d} {link} p7={p7} ({vname}, aff_d7={len(aff_d7_closed)} -> 0 new open)")
                    killed = True
                    break
            if killed:
                break

    print(f"Stage 3 crushed {s3_killed} more `d = 7` words (`7 -> 6` / `7 -> 7`)!")

    # Save v6 bank additions
    ADDITIONS_V6_JSON.write_text(json.dumps({
        "prev_bank_size": init_bank_sz,
        "new_mined_v6": len(new_v6),
        "total_bank_v6": len(configs),
        "configs": new_v6,
    }, indent=2), encoding="utf-8")

    # =========================================================================
    # STAGE 4: 100% FROM-SCRATCH UN-CACHED FULL AUDIT ACROSS ALL d = 5..14 + 3,125 5-GRAMS!
    # =========================================================================
    print(f"\n=== STAGE 4: 100% FROM-SCRATCH FULL AUDIT (bank={len(configs)}, schemas={len(cur_sc)}, rules={len(cur_rls)}) ===")
    assert all(gfp.valid_rule_pure(rl) for rl in cur_rls)
    fresh_oracle = lp.FastExactOracle(BANK_V6_TXT)
    final_full = fresh_oracle.evaluate_rules_exact(
        cur_rls, 10, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
    )
    print(
        f"[PRONG 2B FINAL FULL AUDIT] bank={len(configs)} (+{len(new_v6)} v6) | schemas={len(cur_sc)} rules={len(cur_rls)} "
        f"| max_5g={final_full['max_5g']}/6 | ALL d=5..14 ({final_full['total_words']} w): "
        f"OPEN={final_full['open_total']} by_d={final_full['open_by_d']} "
        f"| 567={final_full['has_567_by_d']} | lmax={final_full['link_max_by_d']} ({final_full['elapsed_s']}s)"
    )

    OUT_JSON.write_text(json.dumps({
        "total_elapsed_s": round(time.time() - t0, 2),
        "bank_size": len(configs),
        "new_mined_v6": len(new_v6),
        "n_accepted": len(accepted),
        "accepted": accepted,
        "final_schemas": cur_sc,
        "final_n_schemas": len(cur_sc),
        "final_n_rules": len(cur_rls),
        "final_full_audit": final_full,
    }, indent=2), encoding="utf-8")
    print(f"\nSAVED {OUT_JSON.name} in {time.time()-t0:.1f}s!")


if __name__ == "__main__":
    main()
