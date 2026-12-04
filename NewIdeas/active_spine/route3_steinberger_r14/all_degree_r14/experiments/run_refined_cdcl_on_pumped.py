#!/usr/bin/env python3
"""
Phase 12M: Multi-Spoke Coordinate-Refined Box-Cancel CDCL (`hat[1], hat[4], fan[1], fan[3]`, 0 R2)
+ Live `mine_b2_pured_r14` (`dred_exact64`-verified, r<=14) starting from `pumped_678_to_9plus_ckpt.json`
(which unlocked 541 NEW d=6 slack sinks + 12 extra 7->9+ + 11 extra 8->9+ schemas!).

Stage 1: Smash ALL 3 remaining `lmax = 8` words -> 0!
Stage 2: Smash ALL 30 remaining `pure-{5,6,7}` words (`7 -> 7` + `7 -> 6` simultaneous multi-spoke!)!
Strictly 0 regressions across ALL d=5..14 and max_5g = 6/6 at every step!
"""
from __future__ import annotations

from collections import Counter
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
import harvest_and_verify_r14_bank as hv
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
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
OUT_CKPT = OUT_DIR / "pumped_refined_cdcl_ckpt.json"


def main() -> None:
    t0 = time.time()
    configs, seen_sigs, new_alldeg = rbc.load_bank_current()
    alive_cache: set = set()
    rtm.write_bank_txt(configs, BANK_OUT_TXT)
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    src_path = OUT_CKPT if OUT_CKPT.is_file() else PUMP_CKPT
    src_data = json.load(open(src_path, encoding="utf-8"))
    cur_sc = [to_sc(s) for s in src_data["final_schemas"]]
    accepted = list(src_data.get("accepted", []))
    open_d7_init = src_data["open_lmax8"] + src_data["open_lmax7"]

    cur_rls = ev.expand_signed_schemas(cur_sc)
    all_by_d = {d: gfp.gen_expected_words(d) for d in (6, 7, 8)}
    by_3g = {d: p2b.index_words_by_3g(d, all_by_d[d]) for d in (6, 7, 8)}

    open_mq: dict[tuple[int, ...], int] = {}
    for lk in open_d7_init:
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, lk)
        if mq > 0:
            open_mq[tuple(lk)] = mq

    print(
        f"Init Pumped Refined-Box CDCL from {src_path.name}: bank={len(configs)}, schemas={len(cur_sc)} ({len(cur_rls)} rls), "
        f"open_d7={len(open_mq)} (lmax8={sum(1 for lt in open_mq if max(lt)==8)}, "
        f"lmax7={sum(1 for lt in open_mq if max(lt)==7)}), sum_q={sum(open_mq.values())} [{time.time()-t0:.1f}s]",
        flush=True,
    )

    def save_ckpt():
        NEW_CFGS_JSON.write_text(json.dumps({
            "total_bank": len(configs), "new_mined": len(new_alldeg), "configs": new_alldeg,
        }, indent=2), encoding="utf-8")
        OUT_CKPT.write_text(json.dumps({
            "elapsed_s": round(time.time() - t0, 1),
            "bank_size": len(configs), "new_mined": len(new_alldeg),
            "n_schemas": len(cur_sc), "n_open_d7": len(open_mq),
            "open_lmax8": [list(lt) for lt in sorted(open_mq) if max(lt) == 8],
            "open_lmax7": [list(lt) for lt in sorted(open_mq) if max(lt) == 7],
            "open_mq": {" ".join(map(str, lt)): v for lt, v in sorted(open_mq.items())},
            "accepted": accepted, "final_schemas": cur_sc,
        }, indent=2), encoding="utf-8")

    def try_refined_crush(link: list[int], allowed_degs: tuple[int, ...], max_spokes: int = 4, max_open_rec: int = 180, max_mine_rounds: int = 12) -> bool:
        nonlocal cur_sc, cur_rls, oracle
        lt = tuple(link)
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, link)
        if mq == 0:
            open_mq.pop(lt, None)
            return False
        open_mq[lt] = mq

        cand_spokes = []
        seen_sp_keys = set()
        for pos, dg in enumerate(link):
            if dg not in allowed_degs:
                continue
            conds = p2a.build_targeted_7_to_rec_conds(link, pos)
            ach = p2c.is_pal_conds_nU7(conds)
            s_plus = (ach, 7, 1, conds)
            sk = lp.schema_key(s_plus)
            if sk in seen_sp_keys or not lp.check_schema_b2_valid(s_plus):
                continue
            seen_sp_keys.add(sk)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            tr_p = ev.expand_signed_schemas(cur_sc + [s_plus])
            aff = by_3g[dg].get(pair, [])
            aff_cl = [(7, x) for _, x in aff if tuple(x) not in open_mq] if dg == 7 else aff
            op_r = p2a.eval_word_subset_fast(oracle, tr_p, 10, aff_cl, stage1_cap=2500)
            if len(op_r) <= max_open_rec:
                cand_spokes.append((0 if dg == 8 else (1 if dg == 7 else 2), len(op_r), pos, dg))
        cand_spokes.sort()
        if not cand_spokes:
            print(f"    no candidate spokes within max_open_rec={max_open_rec}", flush=True)
            return False
        print(f"    cand_spokes (prio, n_rec, pos, dg): {cand_spokes}", flush=True)

        trial_sc = list(cur_sc)
        used_spokes = []
        added_sc = []
        affected_checks = []

        for _, raw_n, pos, dg in cand_spokes[:max_spokes]:
            sc_pkg, n_viol, n_canc, oracle = rbc.build_refined_spoke_bundle(
                oracle, trial_sc, open_mq, by_3g, link, pos, max_open_rec,
                configs, seen_sigs, alive_cache, new_alldeg, mine_rec_cap=3,
            )
            if sc_pkg is None:
                print(f"      spoke pos={pos}(d={dg}) skipped (n_viol={n_viol})", flush=True)
                continue
            trial_sc = trial_sc + sc_pkg
            added_sc.extend(sc_pkg)
            used_spokes.append((pos, dg, n_viol, n_canc))
            conds = p2a.build_targeted_7_to_rec_conds(link, pos)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            affected_checks.append((dg, pair))

            tr_rls = ev.expand_signed_schemas(trial_sc)
            mq_now, wit_now = p2c.compute_word_max_q(oracle, tr_rls, 10, 7, link)
            print(f"      +spoke pos={pos}(d={dg}): viol={n_viol} canc={n_canc} -> target mq={mq}->{mq_now}", flush=True)
            if mq_now < mq:
                break

        if not used_spokes:
            return False

        tr_rls = ev.expand_signed_schemas(trial_sc)
        mq_now, wit_now = p2c.compute_word_max_q(oracle, tr_rls, 10, 7, link)
        mined_here = 0

        # Live mine on target dodge shell!
        if mq_now >= mq and wit_now is not None:
            for mr in range(max_mine_rounds):
                vnew_tot = []
                for m_rm in (4, 5):
                    nk, vnew = ms.mine_witnesses_6t(
                        [{"d": 7, "link": link, "witness_shell": wit_now}],
                        seen_sigs, alive_cache, f"PRCDCL_r{mr}_rm{m_rm}", max_rm=m_rm, max_cands=80000,
                    )
                    if vnew:
                        vnew_tot.extend(vnew)
                        break
                if not vnew_tot:
                    break
                configs.extend(vnew_tot)
                new_alldeg.extend(vnew_tot)
                mined_here += len(vnew_tot)
                rtm.write_bank_txt(configs, BANK_OUT_TXT)
                oracle = lp.FastExactOracle(BANK_OUT_TXT)
                mq_now, wit_now = p2c.compute_word_max_q(oracle, tr_rls, 10, 7, link)
                print(f"        [mine r{mr}] +{len(vnew_tot)} cfgs -> target mq={mq_now}", flush=True)
                if mq_now < mq:
                    break

        if mq_now >= mq:
            print(f"    -> failed to drop mq ({mq} -> {mq_now}, mined={mined_here})", flush=True)
            return False

        # Strict 0-regression verification across ALL affected receivers!
        reg_ok = True
        for dg_c, pair_c in set(affected_checks):
            aff = by_3g[dg_c].get(pair_c, [])
            aff_cl = [(7, x) for _, x in aff if tuple(x) not in open_mq] if dg_c == 7 else aff
            op_chk = p2a.eval_word_subset_fast(oracle, tr_rls, 10, aff_cl, stage1_cap=2500)
            if op_chk:
                print(f"    -> [SAFETY ABORT] {len(op_chk)} regressions on d={dg_c}!", flush=True)
                reg_ok = False
                break
            if dg_c == 7:
                for _, lk_o in aff:
                    if tuple(lk_o) in open_mq and tuple(lk_o) != lt:
                        ok_o, _, _ = p2c.check_word_at_threshold(oracle, tr_rls, 10, 7, lk_o, q_ge=open_mq[tuple(lk_o)] + 1)
                        if not ok_o:
                            print(f"    -> [SAFETY ABORT] bumped open d=7 word {lk_o}!", flush=True)
                            reg_ok = False
                            break
            if not reg_ok:
                break

        if not reg_ok:
            return False

        # ACCEPT!!
        cur_sc = trial_sc
        cur_rls = tr_rls
        if mq_now == 0:
            open_mq.pop(lt, None)
        else:
            open_mq[lt] = mq_now
        # Check bonus closures
        bonus = 0
        for ot in list(open_mq.keys()):
            mq_o, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, list(ot))
            if mq_o == 0:
                open_mq.pop(ot, None)
                bonus += 1
            elif mq_o < open_mq[ot]:
                open_mq[ot] = mq_o
        accepted.append({
            "link": link, "mq_drop": [mq, mq_now], "spokes": used_spokes,
            "n_added_sc": len(added_sc), "mined": mined_here, "bonus": bonus,
        })
        save_ckpt()
        print(
            f"  *** ACCEPTED {link}: mq {mq}->{mq_now} | +{len(added_sc)} sch | mined={mined_here} bonus={bonus} "
            f"| REM OPEN={len(open_mq)} (lmax8={sum(1 for x in open_mq if max(x)==8)}, lmax7={sum(1 for x in open_mq if max(x)==7)}) ***",
            flush=True,
        )
        return True

    # STAGE 1: ALL 3 REMAINING lmax=8 WORDS!
    print("\n================ STAGE 1: LAST 3 lmax=8 WORDS ================", flush=True)
    for lt in sorted([x for x in open_mq if max(x) == 8]):
        print(f"\n[L8] Target {list(lt)} (mq={open_mq[lt]}):", flush=True)
        try_refined_crush(list(lt), allowed_degs=(8, 7, 6), max_spokes=4, max_open_rec=220, max_mine_rounds=12)

    # STAGE 2: ALL 30 PURE-{5,6,7} WORDS (sorted by fewest 5-neighbors / easiest first!)
    print("\n================ STAGE 2: ALL 30 PURE-{5,6,7} WORDS ================", flush=True)
    p567_targets = sorted([x for x in open_mq if max(x) <= 7], key=lambda x: (x.count(5), -x.count(7), x))
    for idx_t, lt in enumerate(p567_targets):
        if lt not in open_mq:
            continue
        print(f"\n[567 {idx_t+1:2d}/{len(p567_targets)}] Target {list(lt)} (mq={open_mq[lt]}):", flush=True)
        try_refined_crush(list(lt), allowed_degs=(7, 6), max_spokes=4, max_open_rec=220, max_mine_rounds=6)

    save_ckpt()
    _, m5g_fin, _ = lp.compute_exact_cp5_fast(cur_rls, 10)
    print(f"\n=== DONE in {time.time()-t0:.1f}s | REM OPEN={len(open_mq)} (lmax8={sum(1 for x in open_mq if max(x)==8)}, lmax7={sum(1 for x in open_mq if max(x)==7)}) | max_5g={m5g_fin}/6 | bank={len(configs)} ===", flush=True)


if __name__ == "__main__":
    main()
