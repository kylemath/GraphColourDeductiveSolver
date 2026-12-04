#!/usr/bin/env python3
"""
Phase 12B:
  Part 1: 2-Hop `8 -> 9+ / 8` Slack Creation + Refined-Box CDCL to obliterate the LAST 3 `lmax=8` words (3 -> 0!).
  Part 2: Fast Coordinate-Refined Box-Cancel Multi-Spoke CDCL across ALL 30 pure-{5,6,7} words (30 -> 0 target!).

Strictly isolated in `all_degree_r14/` (`0` edits to `front1_pured_zeroloop/` or baseline files).
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import time

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import eval_r14_bank_on_frontier as ev
import run_targeted_mining_loop as rtm
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2b_smash_all_remaining_d7 as p2b
import prong2c_surgical_cdcl_endgame as p2c
import multispoke_cdcl_all_deg as ms
import refined_box_cdcl_all_deg as rbc

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
NEW_CFGS_JSON = OUT_DIR / "mined_pured_r14_alldeg_new.json"
CKPT_JSON = OUT_DIR / "refined_cdcl_checkpoint.json"


def build_targeted_8_to_rec_conds(link8: list[int], pos: int) -> list:
    """Build exact nU=8 schema conditions sending from `link8` across spoke `pos` (mapped to sp[2])."""
    return [(".sp", [k, link8[(pos + k - 2) % 8], link8[(pos + k - 2) % 8]]) for k in range(8)]


def is_pal_conds_nU(nU: int, conds: list) -> bool:
    rls = ev.expand_signed_schemas([(False, nU, 1, conds)])
    return len(rls) == 2 and rls[0] == rls[1]


def main() -> None:
    t0 = time.time()
    configs, seen_sigs, new_alldeg = rbc.load_bank_current()
    alive_cache: set = set()
    rtm.write_bank_txt(configs, BANK_OUT_TXT)
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    src_data = json.load(open(CKPT_JSON, encoding="utf-8"))
    cur_sc = [to_sc(s) for s in src_data["final_schemas"]]
    accepted = list(src_data.get("accepted", []))
    open_d7_init = src_data["open_lmax8"] + src_data["open_lmax7"]
    cur_rls = ev.expand_signed_schemas(cur_sc)

    all_by_d = {d: gfp.gen_expected_words(d) for d in (6, 7, 8, 9, 10, 11, 12, 13, 14)}
    by_3g = {d: p2b.index_words_by_3g(d, all_by_d[d]) for d in (6, 7, 8)}

    open_mq: dict[tuple[int, ...], int] = {}
    for lk in open_d7_init:
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, lk)
        if mq > 0:
            open_mq[tuple(lk)] = mq

    print(
        f"Init Phase 12B: bank={len(configs)}, schemas={len(cur_sc)} ({len(cur_rls)} rls), "
        f"open_d7={len(open_mq)} (lmax8={sum(1 for x in open_mq if max(x)==8)}, "
        f"lmax7={sum(1 for x in open_mq if max(x)==7)}), sum_q={sum(open_mq.values())} [{time.time()-t0:.1f}s]",
        flush=True,
    )

    def save_ckpt():
        NEW_CFGS_JSON.write_text(json.dumps({
            "total_bank": len(configs), "new_mined": len(new_alldeg), "configs": new_alldeg,
        }, indent=2), encoding="utf-8")
        CKPT_JSON.write_text(json.dumps({
            "elapsed_s": round(time.time() - t0, 1),
            "bank_size": len(configs), "new_mined": len(new_alldeg),
            "n_schemas": len(cur_sc), "n_open_d7": len(open_mq),
            "open_lmax8": [list(lt) for lt in sorted(open_mq) if max(lt) == 8],
            "open_lmax7": [list(lt) for lt in sorted(open_mq) if max(lt) == 7],
            "open_mq": {" ".join(map(str, lt)): v for lt, v in sorted(open_mq.items())},
            "accepted": accepted, "final_schemas": cur_sc,
        }, indent=2), encoding="utf-8")

    # =========================================================================
    # PART 1: 2-HOP `8 -> 9+ / 8` SLACK CREATION FOR THE LAST 3 `lmax=8` WORDS!
    # =========================================================================
    print("\n=== PART 1: 2-Hop `8 -> 9+ / 8` Slack Creation for Remaining lmax=8 Words ===", flush=True)
    l8_now = [list(lt) for lt in sorted(open_mq.keys()) if max(lt) == 8]
    for lk in l8_now:
        pos8 = lk.index(8)
        conds7 = p2a.build_targeted_7_to_rec_conds(lk, pos8)
        sp_map = {v[0]: v[1] for k, v in conds7 if k == ".sp"}
        pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
        ach7 = p2c.is_pal_conds_nU7(conds7)
        s_plus7 = (ach7, 7, 1, conds7)
        op8 = p2a.eval_word_subset_fast(oracle, ev.expand_signed_schemas(cur_sc + [s_plus7]), 10, by_3g[8][pair], stage1_cap=2500)
        print(f"\n  Target {lk} pos8={pos8} (pair={pair}): {len(op8)} blocking d=8 words", flush=True)
        # Try giving -1 slack to any blocking d=8 word with a 9+ or 8 neighbor!
        slacked = 0
        for x in op8:
            lk8 = x["link"]
            if max(lk8) < 8:
                continue
            for p8, dg8 in enumerate(lk8):
                if dg8 not in (9, 8):
                    continue
                c8 = build_targeted_8_to_rec_conds(lk8, p8)
                ach8 = is_pal_conds_nU(8, c8)
                s8_plus = (ach8, 8, 1, c8)
                if not lp.check_schema_b2_valid(s8_plus):
                    continue
                tr8 = ev.expand_signed_schemas(cur_sc + [s8_plus])
                if dg8 == 9:
                    _, m5g, _ = lp.compute_exact_cp5_fast(tr8, 10)
                    if m5g > 6:
                        continue
                    # Check ALL d=9..14 words that contain 8!
                    chk_list = [(dd, w) for dd in (9, 10, 11, 12, 13, 14) for w in all_by_d[dd] if 8 in w]
                    op_hi = p2a.eval_word_subset_fast(oracle, tr8, 10, chk_list, stage1_cap=2500)
                    if not op_hi:
                        cur_sc.append(s8_plus)
                        cur_rls = tr8
                        slacked += 1
                        print(f"    [+2-HOP 8->9+!] Gave -1 slack to d=8 {lk8} (pos={p8}, 0 reg on d=9..14, max_5g={m5g}/6!)", flush=True)
                        accepted.append({"kind": "2hop_8_to_9", "for_d7": lk, "d8_link": lk8, "pos": p8})
                        save_ckpt()
                        break
                else:
                    # 8 -> 8 push: check all d=8 words containing (L1, 8, L3)!
                    sp8_m = {v[0]: v[1] for k, v in c8 if k == ".sp"}
                    p8_pair = (min(sp8_m[1], sp8_m[3]), max(sp8_m[1], sp8_m[3]))
                    aff8 = [(8, w) for w in all_by_d[8] if any(w[j] == 8 and (min(w[(j-1)%8], w[(j+1)%8]), max(w[(j-1)%8], w[(j+1)%8])) == p8_pair for j in range(8))]
                    op_8r = p2a.eval_word_subset_fast(oracle, tr8, 10, aff8, stage1_cap=2500)
                    if not op_8r:
                        cur_sc.append(s8_plus)
                        cur_rls = tr8
                        slacked += 1
                        print(f"    [+2-HOP 8->8!] Gave -1 slack to d=8 {lk8} (pos={p8}, 0 reg on d=8!)", flush=True)
                        accepted.append({"kind": "2hop_8_to_8", "for_d7": lk, "d8_link": lk8, "pos": p8})
                        save_ckpt()
                        break
        print(f"  -> Slacked {slacked}/{len(op8)} blocking d=8 words for {lk}!", flush=True)

    # Helper identical to refined_box_cdcl_all_deg.py (using our sound Greedy Sequential Coordinate Shrink!)
    def try_refined_crush(link: list[int], allowed_degs: tuple[int, ...], max_spokes: int = 3, max_open_rec: int = 90, max_mine_rounds: int = 18) -> bool:
        nonlocal cur_sc, cur_rls, oracle
        lt = tuple(link)
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, link)
        if mq == 0:
            open_mq.pop(lt, None)
            return False
        open_mq[lt] = mq

        cand_spokes = []
        for pos, dg in enumerate(link):
            if dg not in allowed_degs:
                continue
            conds = p2a.build_targeted_7_to_rec_conds(link, pos)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            ach = p2c.is_pal_conds_nU7(conds)
            s_plus = (ach, 7, 1, conds)
            if not lp.check_schema_b2_valid(s_plus):
                continue
            tr_p = ev.expand_signed_schemas(cur_sc + [s_plus])
            aff = by_3g[dg].get(pair, [])
            aff_cl = [(7, x) for _, x in aff if tuple(x) not in open_mq] if dg == 7 else aff
            op_r = p2a.eval_word_subset_fast(oracle, tr_p, 10, aff_cl, stage1_cap=2500)
            if len(op_r) <= max_open_rec:
                cand_spokes.append((0 if dg == 8 else (1 if dg == 7 else 2), len(op_r), pos, dg))
        cand_spokes.sort()
        if not cand_spokes:
            return False

        trial_sc = list(cur_sc)
        used_spokes = []
        added_sc = []
        affected_checks = []

        for _, n_raw, pos, dg in cand_spokes[:max_spokes]:
            sc_b, n_viol, n_canc, oracle = rbc.build_refined_spoke_bundle(
                oracle, trial_sc, open_mq, by_3g, link, pos, max_open_rec,
                configs, seen_sigs, alive_cache, new_alldeg,
                mine_rec_cap=10 if (dg == 8 and len(used_spokes) == 0) else 4,
            )
            if sc_b is None:
                continue
            trial_sc = trial_sc + sc_b
            added_sc.extend(sc_b)
            used_spokes.append((pos, dg, n_viol, n_canc))
            conds = p2a.build_targeted_7_to_rec_conds(link, pos)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            affected_checks.append((dg, pair))

            trial_rls = ev.expand_signed_schemas(trial_sc)
            t_ok, dsh, dq = p2c.check_word_at_threshold(oracle, trial_rls, 10, 7, link, q_ge=mq)
            if t_ok:
                print(f"  [REFINED 0-MINE DROP!] {link} spokes={used_spokes}", flush=True)
                break
            mined_here = 0
            for mr in range(1, (6 if len(used_spokes) == 1 else max_mine_rounds) + 1):
                wit = {"d": 7, "link": link, "witness_shell": dsh, "witness_q": dq}
                nk, vnew = ms.mine_witnesses_6t([wit], seen_sigs, alive_cache, f"P12B_d{dg}_R{mr}", max_rm=4)
                if not vnew:
                    nk, vnew = ms.mine_witnesses_6t([wit], seen_sigs, alive_cache, f"P12B5_d{dg}_R{mr}", max_rm=5, max_cands=60000)
                if not vnew:
                    break
                configs.extend(vnew)
                new_alldeg.extend(vnew)
                mined_here += len(vnew)
                rtm.write_bank_txt(configs, BANK_OUT_TXT)
                oracle = lp.FastExactOracle(BANK_OUT_TXT)
                t_ok, dsh, dq = p2c.check_word_at_threshold(oracle, trial_rls, 10, 7, link, q_ge=mq)
                if t_ok:
                    break
            if t_ok:
                print(f"  [REFINED MINED +{mined_here} -> DROP!] {link} spokes={used_spokes}", flush=True)
                break

        if not used_spokes:
            return False

        trial_rls = ev.expand_signed_schemas(trial_sc)
        t_ok, dsh, dq = p2c.check_word_at_threshold(oracle, trial_rls, 10, 7, link, q_ge=mq)
        if not t_ok:
            print(f"  [MISS] {link} spokes={used_spokes} still q={dq}", flush=True)
            return False

        seen_aff = set()
        for dg, pair in affected_checks:
            for _, lk_r in by_3g[dg].get(pair, []):
                seen_aff.add((dg, tuple(lk_r)))
        aff_cl_all = [(dg, list(lk_t)) for dg, lk_t in seen_aff if not (dg == 7 and lk_t in open_mq)]
        aff_op_all = [list(lk_t) for dg, lk_t in seen_aff if dg == 7 and lk_t in open_mq and lk_t != lt]

        ver_cl = p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_cl_all, stage1_cap=2500)
        if ver_cl:
            print(f"  [SAFETY ABORT] {link}: {len(ver_cl)} closed rec violated!", flush=True)
            return False
        for lk_o in aff_op_all:
            ok_o, _, _ = p2c.check_word_at_threshold(oracle, trial_rls, 10, 7, lk_o, q_ge=open_mq[tuple(lk_o)] + 1)
            if not ok_o:
                print(f"  [SAFETY ABORT] {link}: open d=7 {lk_o} bumped!", flush=True)
                return False

        cur_sc = trial_sc
        cur_rls = trial_rls
        new_mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, link)
        if new_mq == 0:
            open_mq.pop(lt, None)
        else:
            open_mq[lt] = new_mq
        bonus = 0
        for other_lt in list(open_mq.keys()):
            omq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, list(other_lt))
            if omq == 0:
                open_mq.pop(other_lt, None)
                bonus += 1
            elif omq < open_mq[other_lt]:
                open_mq[other_lt] = omq

        accepted.append({
            "link": link, "spokes": used_spokes, "mq_before": mq, "mq_after": new_mq,
            "bonus_closed": bonus, "n_added_schemas": len(added_sc), "bank_size_now": len(configs),
        })
        print(
            f"  [ACCEPT!] {link} spokes={used_spokes} (+{len(added_sc)} sch) "
            f"max_q: {mq}->{new_mq} (bonus={bonus}) | "
            f"REM OPEN={len(open_mq)} (lmax8={sum(1 for x in open_mq if max(x)==8)}, lmax7={sum(1 for x in open_mq if max(x)==7)}) "
            f"sum_q={sum(open_mq.values())} bank={len(configs)} [{time.time()-t0:.1f}s]",
            flush=True,
        )
        save_ckpt()
        return True

    # Re-try the 3 lmax=8 words right after 2-hop slack creation!
    print("\n=== PART 1B: Crush Last 3 lmax=8 Words After 2-Hop Slack ===", flush=True)
    for lk in [list(lt) for lt in sorted(open_mq.keys()) if max(lt) == 8]:
        try_refined_crush(lk, (8, 7, 6), max_spokes=4, max_open_rec=110, max_mine_rounds=20)

    # =========================================================================
    # PART 2: STAGE 2 — FAST REFINED-BOX MULTI-SPOKE CDCL ON ALL 30 PURE-{5,6,7} WORDS!
    # =========================================================================
    print("\n=== PART 2: Coordinate-Refined Box-Cancel Multi-Spoke CDCL on ALL Pure-{5,6,7} Words ===", flush=True)
    for rnd in range(1, 5):
        l7 = [list(lt) for lt in sorted(open_mq.keys()) if max(lt) == 7]
        if not l7:
            print("  *** ZERO PURE-{5,6,7} WORDS REMAINING!! ***", flush=True)
            break
        print(f"-- Stage 2 Round {rnd}: {len(l7)} pure-567 targets (sum_q={sum(open_mq.values())}) --", flush=True)
        prog = 0
        for lk in l7:
            if tuple(lk) not in open_mq:
                continue
            if try_refined_crush(lk, (7, 6), max_spokes=3, max_open_rec=75, max_mine_rounds=15):
                prog += 1
        if prog == 0:
            break

    save_ckpt()
    print(f"\nPHASE 12B DONE in {time.time()-t0:.1f}s | REM OPEN={len(open_mq)} (lmax8={sum(1 for x in open_mq if max(x)==8)}, lmax7={sum(1 for x in open_mq if max(x)==7)}) | bank={len(configs)} | schemas={len(cur_sc)}", flush=True)


if __name__ == "__main__":
    main()
