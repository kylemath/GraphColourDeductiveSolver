#!/usr/bin/env python3
"""
Phase 3 Prong 2C: Surgical 1-Ring Conflict-Driven Pure-D Learning (CDCL) Endgame
Across ALL 53 Remaining `d = 7` Open Words (`19` `lmax8` + `34` `lmax7` pure `{5,6,7}`)!

Breakthrough Technique (100% Exact, `0` `R2` Vars, `100%` `valid_rule_pure`, `SCALE = 10`):
  1. Tracks exact `max_q(w)` (`1` or `2+`) for every open `d = 7` word, allowing clean two-step
     drops `max_q: 2 -> 1 -> 0` (fixes the `16` `max_q >= 2` words that `+1` couldn't close in 1 shot!).
  2. When a targeted `7 -> d_rec` (`d_rec ∈ {8, 7, 6}`) `+1` rule `s_plus` opens `k` receiver words
     `open_rec`, extracts the EXACT `(d_rec - 3)`-tuple `T = (hat[2], fan[2][0..d_rec-6], hat[3])`
     of EVERY `(lk_rec, i, ori)` firing of `s_plus` on `open_rec`, and emits PAIRWISE-DISJOINT `-1`
     surgical 1-ring cancel schemas `s_cancel(T)` (`+1 - 1 = 0` identically on `open_rec`!).
  3. On the target `d = 7` sender `w`, if the adversary dodges by matching one of the cancelled
     exact 1-ring tuples `T`, that dodging shell fixes `12–14` vertices of the tight `(7, d_rec)`
     double-2-ball! We immediately run live `mine_b2_pured_r14` (`dred_exact64`-verified, `r <= 14`)
     on `w`'s dodging witness to mine the exact `r <= 14` Pure-D killer!
  4. Enforces STRICT MONOTONICITY across ALL `45,227` words:
     - `0` open on ALL `d ∈ {5, 6, 8, 9, 10, 11, 12, 13, 14}`
     - `max_5g <= 6 / 6` (`d >= 15` eliminated!)
     - Strict decrease of `sum(max_q)` on `d = 7` (NO closed `d = 7` opens, NO open `d = 7` increases `max_q`!)
  5. Ends with a 100% FROM-SCRATCH, UN-CACHED FULL AUDIT across ALL `d = 5..14` + `3,125` 5-grams!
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
import prong2b_smash_all_remaining_d7 as p2b  # noqa: E402

BANK_V7_TXT = HERE / "unified_pured_r14_bank_v7.txt"
ADDITIONS_V7_JSON = HERE / "mined_pured_r14_additions_v7.json"
OUT_JSON = HERE / "prong2c_surgical_cdcl_results.json"


def load_bank_v6() -> tuple[list[dict], set]:
    configs, seen = p2b.load_bank_v5()
    a6_path = HERE / "mined_pured_r14_additions_v6.json"
    if a6_path.is_file():
        a6 = json.load(open(a6_path, encoding="utf-8"))["configs"]
        for c in a6:
            rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
            c["rot"] = rot
            if "max_deg" not in c:
                c["max_deg"] = max(c["degs"])
            seen.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
            configs.append(c)
    return configs, seen


def is_pal_conds_nU7(conds: list) -> bool:
    rls = ev.expand_signed_schemas([(False, 7, 1, conds)])
    return len(rls) == 2 and rls[0] == rls[1]


def extract_cancel_tuples(ach: bool, conds: list, d_rec: int, lk_rec: list[int]) -> set[tuple[int, ...]]:
    rls = ev.expand_signed_schemas([(ach, 7, 1, conds)])
    fit = gfp._make_sym_fitter(d_rec, lk_rec)
    tups: set[tuple[int, ...]] = set()
    for i in range(d_rec):
        if lk_rec[i] != 7:
            continue
        for ori, rl in enumerate(rls):
            if fit(False, i, rl) is not None:
                if ori == 0:
                    t = tuple(
                        [lk_rec[(i + 2) % d_rec]]
                        + [lk_rec[(i + 3 + fi) % d_rec] for fi in range(d_rec - 5)]
                        + [lk_rec[(i - 2) % d_rec]]
                    )
                else:
                    t = tuple(
                        [lk_rec[(i - 2) % d_rec]]
                        + [lk_rec[(i - 3 - fi) % d_rec] for fi in range(d_rec - 5)]
                        + [lk_rec[(i + 2) % d_rec]]
                    )
                if ach:
                    t = min(t, t[::-1])
                tups.add(t)
    return tups


def tuple_to_conds(t: tuple[int, ...]) -> list:
    out = [(".hat", [2, t[0], t[0]]), (".hat", [3, t[-1], t[-1]])]
    for fi, fv in enumerate(t[1:-1]):
        out.append((".fan", [2, fi, fv, fv]))
    return out


def check_word_at_threshold(
    oracle: lp.FastExactOracle, rules: list, scale: int, d: int, link: list[int], q_ge: int
) -> tuple[bool, dict[int, int] | None, int]:
    """
    Exact check whether word `(d, link)` has NO surviving shell with `q >= q_ge`.
    Returns `(closed_at_q_ge, witness_shell, actual_q)`.
    `q_ge == 1` is standard closure (`q <= 0`). `q_ge == 2` checks `q <= 1`.
    """
    by_nu = {5: [], 6: [], 7: [], 8: []}
    for rl in rules:
        by_nu[rl[0]].append(rl)
    fit = gfp._make_sym_fitter(d, link)
    pl, ml = [], []
    if d <= 8:
        for i in range(d):
            for rl in by_nu[d]:
                rs = fit(True, i, rl)
                if rs is not None:
                    w, cs = rs
                    (ml if w > 0 else pl).append((abs(w), cs))
    for i in range(d):
        L = link[i]
        if L <= 8:
            for rl in by_nu[L]:
                rs = fit(False, i, rl)
                if rs is not None:
                    w, cs = rs
                    (pl if w > 0 else ml).append((abs(w), cs))
    # Shift by -(q_ge - 1) so `q_eff > 0 <=> q >= q_ge`!
    shift = 1 - q_ge
    if shift > 0:
        pl_s = pl + [(shift, ())]
        ml_s = ml
    elif shift < 0:
        pl_s = pl
        ml_s = ml + [(-shift, ())]
    else:
        pl_s, ml_s = pl, ml

    cshift, pl2, ml2 = ev.aggregate_rules(pl_s, ml_s)
    if scale * (6 - d) + cshift + sum(w for w, _ in pl2) <= 0:
        return True, None, 0

    vs_tup = tuple(sorted({vc for _, cs in (pl2 + ml2) for vc, _ in cs}))
    key = (d, tuple(link), vs_tup)
    if key not in oracle.cache_full:
        mfull = lp.query_matcher_stage(oracle.bank_txt, [(0, d, link, list(vs_tup))], max_cid=-1, n_threads=4)
        oracle.cache_full[key] = mfull.get(0, [])
    closed, sh, qv_s = lp.check_word_fast_exact(scale, d, pl_s, ml_s, oracle.cache_full[key], node_cap=0)
    if closed:
        return True, None, 0
    return False, sh, qv_s - shift


def compute_word_max_q(oracle: lp.FastExactOracle, rules: list, scale: int, d: int, link: list[int]) -> tuple[int, dict[int, int] | None]:
    """Exact max_q >= 0 (returns `(0, None)` if closed, else `(mq, witness_shell)` with `q == mq`)."""
    closed1, sh1, q1 = check_word_at_threshold(oracle, rules, scale, d, link, q_ge=1)
    if closed1:
        return 0, None
    best_q, best_sh = q1, sh1
    while True:
        c_next, sh_next, q_next = check_word_at_threshold(oracle, rules, scale, d, link, q_ge=best_q + 1)
        if c_next:
            return best_q, best_sh
        best_q, best_sh = q_next, sh_next


def main() -> None:
    t0 = time.time()
    configs, seen_sigs = load_bank_v6()
    init_bank_sz = len(configs)
    new_v7: list[dict] = []
    alive_rm4: set = set()
    alive_rm5: set = set()
    rtm.write_bank_txt(configs, BANK_V7_TXT)
    oracle = lp.FastExactOracle(BANK_V7_TXT)

    prev = json.load(open(HERE / "prong2b_smash_all_results.json", encoding="utf-8"))
    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    cur_sc = [to_sc(s) for s in prev["final_schemas"]]
    cur_rls = ev.expand_signed_schemas(cur_sc)
    open_d7_init = [w["link"] for w in prev["final_full_audit"]["open_words"] if w["d"] == 7]
    print(f"Loaded v6 bank ({init_bank_sz} cfgs), {len(cur_sc)} schemas ({len(cur_rls)} rls), {len(open_d7_init)} open d=7 words in {time.time()-t0:.1f}s")

    # Index d=6, 7, 8 words by (L1, 7, L3) 3-gram
    all_d6 = gfp.gen_expected_words(6)
    all_d7 = gfp.gen_expected_words(7)
    all_d8 = gfp.gen_expected_words(8)
    by_3g = {
        6: p2b.index_words_by_3g(6, all_d6),
        7: p2b.index_words_by_3g(7, all_d7),
        8: p2b.index_words_by_3g(8, all_d8),
    }

    # Precompute tight sets (`q_base == 0`) for fast screening
    t_tg = time.time()
    tight_sets = {
        6: {tuple(x["link"]) for x in p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(6, w) for w in all_d6], q_shift=1, stage1_cap=2500)},
        7: {tuple(x["link"]) for x in p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(7, w) for w in all_d7], q_shift=1, stage1_cap=2500)},
        8: {tuple(x["link"]) for x in p2a.eval_word_subset_fast(oracle, cur_rls, 10, [(8, w) for w in all_d8], q_shift=1, stage1_cap=2500)},
    }
    print(f"Tight sets: d6={len(tight_sets[6])}, d7={len(tight_sets[7])}, d8={len(tight_sets[8])} in {time.time()-t_tg:.1f}s")

    # Compute exact max_q for all 53 open d=7 words
    open_mq: dict[tuple[int, ...], int] = {}
    open_sh: dict[tuple[int, ...], dict[int, int]] = {}
    for lk in open_d7_init:
        mq, sh = compute_word_max_q(oracle, cur_rls, 10, 7, lk)
        if mq > 0:
            open_mq[tuple(lk)] = mq
            open_sh[tuple(lk)] = sh
    print(f"Initial open d=7: {len(open_mq)} words | sum(max_q)={sum(open_mq.values())} | max_q dist={dict(Counter(open_mq.values()))}")

    accepted = []

    def try_crush_word_step(link: list[int], allowed_rec_degs: tuple[int, ...], max_cancels: int = 55) -> bool:
        """
        Try to strictly reduce `max_q(link)` by >= 1 using a surgical 1-ring CDCL `7 -> d_rec`
        rule (with ZERO regressions on ALL d=5..14 and NO increase of `max_q` on any open d=7 word!).
        """
        nonlocal cur_sc, cur_rls, oracle
        lt = tuple(link)
        mq, sh = compute_word_max_q(oracle, cur_rls, 10, 7, link)
        if mq == 0:
            open_mq.pop(lt, None)
            return False
        open_mq[lt] = mq
        open_sh[lt] = sh

        # Order candidate spokes by `allowed_rec_degs` priority (e.g. 8 first, then 7, then 6)
        cand_spokes = []
        for rd in allowed_rec_degs:
            for pos, dg in enumerate(link):
                if dg == rd:
                    cand_spokes.append((pos, rd))

        for pos, d_rec in cand_spokes:
            conds = p2a.build_targeted_7_to_rec_conds(link, pos)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))

            # Optional hat[1]=5 / hat[4]=5 zero-R2 specializations if present in witness
            hat_opts = [[]]
            for hj, sj in ((1, 6), (4, 2)):
                hvc = 100 + (pos + sj - 1) % 7
                if sh and sh.get(hvc) == 5:
                    hat_opts.append([(".hat", [hj, 5, 5])])

            for h_extra in hat_opts:
                cb = conds + h_extra
                ach = is_pal_conds_nU7(cb)
                s_plus = (ach, 7, 1, cb)
                if not lp.check_schema_b2_valid(s_plus):
                    continue

                # 1. Quick check (0.01s): does `s_plus` alone reduce `max_q(link)` below `mq`?
                trial_plus_rls = ev.expand_signed_schemas(cur_sc + [s_plus])
                drop_ok, _, _ = check_word_at_threshold(oracle, trial_plus_rls, 10, 7, link, q_ge=mq)
                if not drop_ok:
                    continue

                # 2. Find ALL receiver words in `by_3g[d_rec][pair]` that violate under `s_plus`!
                aff_all = by_3g[d_rec].get(pair, [])
                if d_rec == 7:
                    aff_closed = [(7, lk) for _, lk in aff_all if tuple(lk) not in open_mq]
                    aff_already_open = [(7, lk) for _, lk in aff_all if tuple(lk) in open_mq and tuple(lk) != lt]
                else:
                    aff_closed = aff_all
                    aff_already_open = []

                # Exact check on 100% of `aff_closed` (for fast rejection check `tight_sets` first!)
                fast_rec = [(dk, lk) for dk, lk in aff_closed if tuple(lk) in tight_sets[d_rec] or p2b.count_3g_occ(lk, pair) >= 2]
                op_fast = p2a.eval_word_subset_fast(oracle, trial_plus_rls, 10, fast_rec, stage1_cap=2500)
                if len(op_fast) > 120:
                    continue
                op_rec = p2a.eval_word_subset_fast(oracle, trial_plus_rls, 10, aff_closed, stage1_cap=2500)

                # For d_rec == 7, ALSO collect any already-open word whose `max_q` increased!
                bumped_open_d7 = []
                for _, lk_o in aff_already_open:
                    old_m = open_mq[tuple(lk_o)]
                    ok_o, _, _ = check_word_at_threshold(oracle, trial_plus_rls, 10, 7, lk_o, q_ge=old_m + 1)
                    if not ok_o:
                        bumped_open_d7.append(lk_o)

                # 2b. If tiny `op_rec` (1..6) and 0 bumped, try 1 quick round of receiver-side mining first!
                if 0 < len(op_rec) <= 6 and not bumped_open_d7:
                    nk, vnew = fc.mine_witnesses_once(op_rec, seen_sigs, alive_rm4, f"P2C_REC_d{d_rec}", max_rm=4)
                    if vnew:
                        configs.extend(vnew)
                        new_v7.extend(vnew)
                        rtm.write_bank_txt(configs, BANK_V7_TXT)
                        oracle = lp.FastExactOracle(BANK_V7_TXT)
                        op_rec = p2a.eval_word_subset_fast(oracle, trial_plus_rls, 10, [(d_rec, x["link"]) for x in op_rec])

                # 3. Extract EXACT surgical 1-ring cancel tuples for ALL surviving `op_rec` + `bumped_open_d7`!
                viol_links = [x["link"] for x in op_rec] + bumped_open_d7
                tups: set[tuple[int, ...]] = set()
                for lk_v in viol_links:
                    tups |= extract_cancel_tuples(ach, cb, d_rec, lk_v)
                if len(tups) > max_cancels:
                    continue

                sc_list = [s_plus]
                for t in sorted(tups):
                    c_ach = ach and (t == t[::-1])
                    sc_list.append((c_ach, 7, -1, cb + tuple_to_conds(t)))
                if any(not lp.check_schema_b2_valid(s) for s in sc_list):
                    continue

                trial_sc = cur_sc + sc_list
                trial_rls = ev.expand_signed_schemas(trial_sc)

                # 4. Check target `link` at threshold `mq` — WITH TARGET-SIDE LIVE MINING ON DODGING SHELLS!
                t_ok, dodge_sh, dodge_q = check_word_at_threshold(oracle, trial_rls, 10, 7, link, q_ge=mq)
                mined_target = 0
                if not t_ok and tups:
                    # The adversary dodged by picking one of the cancelled exact 1-ring tuples `T`!
                    # Mine the dodging `(7, d_rec)` witness shell up to 8 rounds!
                    for mr in range(1, 9):
                        wit = {"d": 7, "link": link, "witness_shell": dodge_sh, "witness_q": dodge_q}
                        # Try max_rm=4 first; if that finds 0 on first miss, try max_rm=5 once!
                        nk, vnew = fc.mine_witnesses_once([wit], seen_sigs, alive_rm4, f"P2C_TGT_d{d_rec}_R{mr}", max_rm=4)
                        if not vnew:
                            nk, vnew = fc.mine_witnesses_once([wit], seen_sigs, alive_rm5, f"P2C_TGT5_d{d_rec}_R{mr}", max_rm=5)
                        if not vnew:
                            break
                        configs.extend(vnew)
                        new_v7.extend(vnew)
                        mined_target += len(vnew)
                        rtm.write_bank_txt(configs, BANK_V7_TXT)
                        oracle = lp.FastExactOracle(BANK_V7_TXT)
                        t_ok, dodge_sh, dodge_q = check_word_at_threshold(oracle, trial_rls, 10, 7, link, q_ge=mq)
                        if t_ok:
                            break

                if not t_ok:
                    continue

                # 5. Final 100% exact verification on ALL `aff_closed` + ALL `aff_already_open`!
                verify_rec = p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_closed, stage1_cap=2500)
                if verify_rec:
                    # Should be 0 mathematically; skip if any unexpected edge case!
                    continue
                if d_rec == 7:
                    any_bump = False
                    for _, lk_o in aff_already_open:
                        old_m = open_mq[tuple(lk_o)]
                        ok_o, _, _ = check_word_at_threshold(oracle, trial_rls, 10, 7, lk_o, q_ge=old_m + 1)
                        if not ok_o:
                            any_bump = True
                            break
                    if any_bump:
                        continue

                # 6. ACCEPT!! Update tight_sets and `open_mq`!
                for x in p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_closed, q_shift=1, stage1_cap=2500):
                    tight_sets[d_rec].add(tuple(x["link"]))
                cur_sc = trial_sc
                cur_rls = trial_rls
                new_mq, new_sh = compute_word_max_q(oracle, cur_rls, 10, 7, link)
                if new_mq == 0:
                    open_mq.pop(lt, None)
                    open_sh.pop(lt, None)
                else:
                    open_mq[lt] = new_mq
                    open_sh[lt] = new_sh

                ht = f"h{len(h_extra)}"
                accepted.append({
                    "link": link,
                    "pos": pos,
                    "d_rec": d_rec,
                    "ht": ht,
                    "n_cancels": len(tups),
                    "mined_target": mined_target,
                    "mq_before": mq,
                    "mq_after": new_mq,
                    "schemas": sc_list,
                })
                print(
                    f"  [ACCEPT CDCL 7->{d_rec}!] {link} p={pos} ({ht}, cancels={len(tups)}, "
                    f"tgt_mined=+{mined_target}) max_q: {mq}->{new_mq} | rem_open={len(open_mq)} sum_q={sum(open_mq.values())}"
                )
                return True
        return False

    # =========================================================================
    # PHASE 1: OBLITERATE ALL `19` REMAINING `lmax8` WORDS (`19 -> 0` TARGET!)
    # =========================================================================
    print("\n=== PHASE 1: Surgical CDCL Sweep on ALL Remaining `lmax8` Words ===")
    for rnd in range(1, 5):
        l8_targets = [list(lt) for lt in sorted(open_mq.keys()) if max(lt) == 8]
        if not l8_targets:
            print("  *** ZERO `lmax8` WORDS REMAINING! ***")
            break
        print(f"-- Phase 1 Round {rnd}: {len(l8_targets)} lmax8 targets --")
        prog = 0
        for lk in l8_targets:
            if try_crush_word_step(lk, (8, 7, 6), max_cancels=60):
                prog += 1
        if prog == 0:
            break

    # =========================================================================
    # PHASE 2: SURGICAL CDCL SWEEP ON ALL REMAINING `lmax7` (PURE `{5,6,7}`) WORDS!
    # =========================================================================
    print("\n=== PHASE 2: Surgical CDCL Sweep on ALL Remaining `lmax7` (`7 -> 7` / `7 -> 6`) Words ===")
    for rnd in range(1, 6):
        targets = [list(lt) for lt in sorted(open_mq.keys())]
        if not targets:
            print("  *** ZERO OPEN WORDS REMAINING ACROSS ALL DEGREES!! ***")
            break
        print(f"-- Phase 2 Round {rnd}: {len(targets)} total remaining targets (sum_q={sum(open_mq.values())}) --")
        prog = 0
        for lk in targets:
            rec_order = (8, 7, 6) if max(lk) == 8 else (7, 6)
            if try_crush_word_step(lk, rec_order, max_cancels=60):
                prog += 1
        if prog == 0:
            break

    # Save v7 bank additions
    ADDITIONS_V7_JSON.write_text(json.dumps({
        "prev_bank_size": init_bank_sz,
        "new_mined_v7": len(new_v7),
        "total_bank_v7": len(configs),
        "configs": new_v7,
    }, indent=2), encoding="utf-8")

    # =========================================================================
    # PHASE 3: 100% FROM-SCRATCH, UN-CACHED FULL AUDIT ACROSS ALL d = 5..14 + 3,125 5-GRAMS!
    # =========================================================================
    print(f"\n=== PHASE 3: 100% FROM-SCRATCH FULL AUDIT (bank={len(configs)}, schemas={len(cur_sc)}, rules={len(cur_rls)}) ===")
    assert all(gfp.valid_rule_pure(rl) for rl in cur_rls)
    fresh_oracle = lp.FastExactOracle(BANK_V7_TXT)
    final_full = fresh_oracle.evaluate_rules_exact(
        cur_rls, 10, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
    )
    print(
        f"[PRONG 2C FINAL FULL AUDIT] bank={len(configs)} (+{len(new_v7)} v7) | schemas={len(cur_sc)} rules={len(cur_rls)} "
        f"| max_5g={final_full['max_5g']}/6 | ALL d=5..14 ({final_full['total_words']} w): "
        f"OPEN={final_full['open_total']} by_d={final_full['open_by_d']} "
        f"| 567={final_full['has_567_by_d']} | lmax={final_full['link_max_by_d']} ({final_full['elapsed_s']}s)"
    )

    OUT_JSON.write_text(json.dumps({
        "total_elapsed_s": round(time.time() - t0, 2),
        "bank_size": len(configs),
        "new_mined_v7": len(new_v7),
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
