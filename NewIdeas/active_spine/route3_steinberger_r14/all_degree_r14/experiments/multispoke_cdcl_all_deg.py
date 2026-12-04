#!/usr/bin/env python3
"""
All-Degree Steinberger r <= 14 Pure-D Closure Engine (Stage 1: 8 lmax=8 -> 0, Stage 2: 30 pure-{5,6,7} -> 0!)
using Multi-Spoke Simultaneous Zero-Regression Surgical CDCL + Live `mine_b2_pured_r14` (`dred_exact64`-verified!).

Strictly isolated in `route3_steinberger_r14/all_degree_r14/` (READ-ONLY on `front1_pured_zeroloop/`!).
At most 6 threads (`nice -n 5`), `0` C-configs, `0` R2 vars, `100%` `valid_rule_pure`, `SCALE = 10`, `max_5g <= 6/6`.
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import time

REPO = Path("/Users/kylemathewson/GraphColourDeductiveSolver")
F1 = REPO / "NewIdeas/active_spine/front1_pured_zeroloop/r14_full_closure"
OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(F1))
sys.path.insert(0, str(REPO / "referee_kit"))

import generate_from_first_principles as gfp
import harvest_and_verify_r14_bank as hv
import eval_r14_bank_on_frontier as ev
import run_targeted_mining_loop as rtm
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2b_smash_all_remaining_d7 as p2b
import prong2c_surgical_cdcl_endgame as p2c

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
NEW_CFGS_JSON = OUT_DIR / "mined_pured_r14_alldeg_new.json"
CKPT_JSON = OUT_DIR / "multispoke_cdcl_checkpoint.json"


def load_bank_v7() -> tuple[list[dict], set]:
    configs, seen = p2c.load_bank_v6()
    a7_path = F1 / "mined_pured_r14_additions_v7.json"
    if a7_path.is_file():
        a7 = json.load(open(a7_path, encoding="utf-8"))["configs"]
        for c in a7:
            rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
            c["rot"] = rot
            if "max_deg" not in c:
                c["max_deg"] = max(c["degs"])
            seen.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
            configs.append(c)
    return configs, seen


def mine_witnesses_6t(
    open_words: list[dict],
    seen_sigs: set,
    alive_cache: set,
    tag: str,
    max_rm: int = 4,
    max_cands: int = 40000,
) -> tuple[int, list[dict]]:
    wits = []
    wkeys = []
    seen_batch = set()
    for w in open_words:
        fin_sh = tuple(sorted((int(vc), int(g)) for vc, g in w["witness_shell"].items() if 5 <= int(g) <= 8))
        wk = (w["d"], tuple(w["link"]), fin_sh, max_rm)
        if wk in alive_cache or wk in seen_batch:
            continue
        seen_batch.add(wk)
        wid = len(wits)
        toks = [wid, w["d"]] + w["link"] + [len(fin_sh)]
        for vc, g in fin_sh:
            toks.extend([vc, g])
        wits.append(" ".join(map(str, toks)))
        wkeys.append(wk)
    if not wits:
        return 0, []
    res = subprocess.run(
        ["nice", "-n", "5", str(F1 / "mine_b2_pured_r14"), "6", "15", "1", str(max_cands), str(max_rm)],
        input="\n".join(wits) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
    n_kill = 0
    raw_new = []
    for line in res.stdout.splitlines():
        if line.startswith("WIT "):
            toks = line.split()
            if toks[2] == "KILLED":
                n_kill += 1
            else:
                alive_cache.add(wkeys[int(toks[1])])
        elif line.startswith("FOUND "):
            parts = line.strip().split("|")
            hdr = parts[0].split()
            r, m = int(hdr[2]), int(hdr[3])
            degs_c, rot = [], []
            for seg in parts[1:]:
                nums = [int(z) for z in seg.split()]
                g = nums[0]
                degs_c.append(g)
                rot.append([(bool(nums[1 + 2 * j]), nums[2 + 2 * j]) for j in range(g)])
            if not hv.check_rotation_coherence(r, m, degs_c, rot):
                continue
            sig = hv.canonical_planar_cfg_sig(r, m, rot)
            if sig in seen_sigs:
                continue
            seen_sigs.add(sig)
            raw_new.append({"r": r, "m": m, "degs": degs_c, "rot": rot, "source": tag, "max_deg": max(degs_c)})
    ver_new = rtm.verify_configs_dred64(raw_new)
    return n_kill, ver_new


def build_sequential_bundle(
    oracle: lp.FastExactOracle,
    base_sc: list,
    open_mq: dict[tuple[int, ...], int],
    by_3g: dict,
    link: list[int],
    pos: int,
    max_tups: int,
    configs: list,
    seen_sigs: set,
    alive_cache: set,
    new_alldeg: list,
    mine_rec_cap: int = 12,
) -> tuple[list | None, int, lp.FastExactOracle]:
    """
    Build an exact zero-regression (+1, -1 cancels) bundle for (link, pos) ON TOP OF `base_sc`.
    Optionally mines tiny open_rec sets (<= mine_rec_cap) before cancelling!
    """
    lt = tuple(link)
    d_rec = link[pos]
    conds = p2a.build_targeted_7_to_rec_conds(link, pos)
    sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
    pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
    ach = p2c.is_pal_conds_nU7(conds)
    s_plus = (ach, 7, 1, conds)
    if not lp.check_schema_b2_valid(s_plus):
        return None, 0, oracle

    trial_plus_rls = ev.expand_signed_schemas(base_sc + [s_plus])
    aff = by_3g[d_rec].get(pair, [])
    if d_rec == 7:
        aff_cl = [(7, x) for _, x in aff if tuple(x) not in open_mq]
        aff_op = [(7, x) for _, x in aff if tuple(x) in open_mq and tuple(x) != lt]
    else:
        aff_cl = aff
        aff_op = []

    op_rec = p2a.eval_word_subset_fast(oracle, trial_plus_rls, 10, aff_cl, stage1_cap=2500)
    bumped_open = []
    for _, lk_o in aff_op:
        old_m = open_mq[tuple(lk_o)]
        ok_o, _, _ = p2c.check_word_at_threshold(oracle, trial_plus_rls, 10, 7, lk_o, q_ge=old_m + 1)
        if not ok_o:
            bumped_open.append(lk_o)

    # Optional receiver-side mining if open_rec is small!
    if 0 < len(op_rec) <= mine_rec_cap and not bumped_open:
        for mr_rm in (4, 5):
            nk, vnew = mine_witnesses_6t(op_rec, seen_sigs, alive_cache, f"ALLDEG_REC_d{d_rec}_rm{mr_rm}", max_rm=mr_rm)
            if vnew:
                configs.extend(vnew)
                new_alldeg.extend(vnew)
                rtm.write_bank_txt(configs, BANK_OUT_TXT)
                oracle = lp.FastExactOracle(BANK_OUT_TXT)
                op_rec = p2a.eval_word_subset_fast(oracle, trial_plus_rls, 10, [(d_rec, x["link"]) for x in op_rec], stage1_cap=2500)
                if not op_rec:
                    break

    viol_links = [x["link"] for x in op_rec] + bumped_open
    tups: set[tuple[int, ...]] = set()
    for lk_v in viol_links:
        tups |= p2c.extract_cancel_tuples(ach, conds, d_rec, lk_v)

    # Reject completely saturated cancel sets (e.g. 25/25 on d=5 or 125/125 on d=6) or > max_tups
    full_dom = 5 ** (d_rec - 3)
    if len(tups) >= full_dom or len(tups) > max_tups:
        return None, len(tups), oracle

    sc_list = [s_plus] + [
        (ach and t == t[::-1], 7, -1, conds + p2c.tuple_to_conds(t))
        for t in sorted(tups)
    ]
    if any(not lp.check_schema_b2_valid(s) for s in sc_list):
        return None, len(tups), oracle
    return sc_list, len(tups), oracle


def main() -> None:
    t0 = time.time()
    configs, seen_sigs = load_bank_v7()
    init_bank_sz = len(configs)
    new_alldeg: list[dict] = []
    alive_cache: set = set()
    rtm.write_bank_txt(configs, BANK_OUT_TXT)
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    res2c = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    cur_sc = [to_sc(s) for s in res2c["final_schemas"]]
    cur_rls = ev.expand_signed_schemas(cur_sc)
    open_d7_init = [w["link"] for w in res2c["final_full_audit"]["open_words"] if w["d"] == 7]

    all_by_d = {d: gfp.gen_expected_words(d) for d in (6, 7, 8)}
    by_3g = {d: p2b.index_words_by_3g(d, all_by_d[d]) for d in (6, 7, 8)}

    open_mq: dict[tuple[int, ...], int] = {}
    for lk in open_d7_init:
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, lk)
        if mq > 0:
            open_mq[tuple(lk)] = mq

    print(
        f"Init: bank={init_bank_sz}, schemas={len(cur_sc)} ({len(cur_rls)} rls), "
        f"open_d7={len(open_mq)} (lmax8={sum(1 for lt in open_mq if max(lt)==8)}, "
        f"lmax7={sum(1 for lt in open_mq if max(lt)==7)}), sum_q={sum(open_mq.values())} [{time.time()-t0:.1f}s]",
        flush=True,
    )

    accepted = []

    def save_ckpt():
        NEW_CFGS_JSON.write_text(json.dumps({
            "prev_bank_size": init_bank_sz,
            "new_mined": len(new_alldeg),
            "total_bank": len(configs),
            "configs": new_alldeg,
        }, indent=2), encoding="utf-8")
        CKPT_JSON.write_text(json.dumps({
            "elapsed_s": round(time.time() - t0, 1),
            "bank_size": len(configs),
            "new_mined": len(new_alldeg),
            "n_schemas": len(cur_sc),
            "n_open_d7": len(open_mq),
            "open_lmax8": [list(lt) for lt in sorted(open_mq) if max(lt) == 8],
            "open_lmax7": [list(lt) for lt in sorted(open_mq) if max(lt) == 7],
            "open_mq": {" ".join(map(str, lt)): v for lt, v in sorted(open_mq.items())},
            "accepted": accepted,
            "final_schemas": cur_sc,
        }, indent=2), encoding="utf-8")

    def try_multispoke_crush(link: list[int], allowed_degs: tuple[int, ...], max_spokes: int = 3, max_tups_per_spoke: int = 160, max_mine_rounds: int = 25) -> bool:
        nonlocal cur_sc, cur_rls, oracle
        lt = tuple(link)
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, link)
        if mq == 0:
            open_mq.pop(lt, None)
            return False
        open_mq[lt] = mq

        # Score candidate spokes by #cancel tuples first (quick independent screen!)
        cand_spokes = []
        for pos, dg in enumerate(link):
            if dg in allowed_degs:
                sc_b, nt, oracle = build_sequential_bundle(
                    oracle, cur_sc, open_mq, by_3g, link, pos, max_tups_per_spoke,
                    configs, seen_sigs, alive_cache, new_alldeg, mine_rec_cap=12 if dg == 8 else 6
                )
                if sc_b is not None:
                    # Priority: prefer d_rec=8 first, then fewest tups / smallest fraction of domain!
                    frac = nt / (5 ** (dg - 3))
                    cand_spokes.append((0 if dg == 8 else 1, frac, nt, pos, dg))
        cand_spokes.sort()
        if not cand_spokes:
            return False

        # Re-check if receiver mining already closed `link`!
        cur_rls = ev.expand_signed_schemas(cur_sc)
        mq_now, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, link)
        if mq_now < mq:
            if mq_now == 0:
                open_mq.pop(lt, None)
            else:
                open_mq[lt] = mq_now
            print(f"  [CLOSED BY REC MINING!] {link} max_q: {mq}->{mq_now} | rem={len(open_mq)}", flush=True)
            accepted.append({"link": link, "spokes": [], "mq_before": mq, "mq_after": mq_now, "mined_target": 0, "n_added_schemas": 0})
            save_ckpt()
            return True

        # Sequentially stack up to `max_spokes` zero-regression spoke bundles!
        trial_sc = list(cur_sc)
        used_spokes = []
        added_sc = []
        affected_checks = []  # (d_rec, pair) for final exact check!

        for _, _, _, pos, dg in cand_spokes[:max_spokes]:
            sc_b, nt, oracle = build_sequential_bundle(
                oracle, trial_sc, open_mq, by_3g, link, pos, max_tups_per_spoke,
                configs, seen_sigs, alive_cache, new_alldeg, mine_rec_cap=0
            )
            if sc_b is None:
                continue
            trial_sc = trial_sc + sc_b
            added_sc.extend(sc_b)
            used_spokes.append((pos, dg, nt))
            conds = p2a.build_targeted_7_to_rec_conds(link, pos)
            sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
            pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
            affected_checks.append((dg, pair))

            # Check target closure right away (and run live mining once we have >= 2 spokes or <= 15 tups!)
            trial_rls = ev.expand_signed_schemas(trial_sc)
            t_ok, dsh, dq = p2c.check_word_at_threshold(oracle, trial_rls, 10, 7, link, q_ge=mq)
            if t_ok:
                break
            if len(used_spokes) >= 2 or nt <= 15:
                mined_here = 0
                for mr in range(1, max_mine_rounds + 1):
                    wit = {"d": 7, "link": link, "witness_shell": dsh, "witness_q": dq}
                    nk, vnew = mine_witnesses_6t([wit], seen_sigs, alive_cache, f"ALLDEG_MS_d{dg}_R{mr}", max_rm=4)
                    if not vnew:
                        nk, vnew = mine_witnesses_6t([wit], seen_sigs, alive_cache, f"ALLDEG_MS5_d{dg}_R{mr}", max_rm=5, max_cands=60000)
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
                    print(f"  [MINED +{mined_here} -> TARGET DROPPED!] {link} with spokes={used_spokes}", flush=True)
                    break

        if not used_spokes:
            return False

        trial_rls = ev.expand_signed_schemas(trial_sc)
        t_ok, dsh, dq = p2c.check_word_at_threshold(oracle, trial_rls, 10, 7, link, q_ge=mq)
        if not t_ok:
            print(f"  [MISS] {link} spokes={used_spokes} still q={dq} (shell={dsh})", flush=True)
            return False

        # FINAL 100% EXACT VERIFICATION on ALL affected receivers across ALL stacked spokes!
        seen_aff = set()
        for dg, pair in affected_checks:
            for _, lk_r in by_3g[dg].get(pair, []):
                seen_aff.add((dg, tuple(lk_r)))
        aff_cl_all = [(dg, list(lk_t)) for dg, lk_t in seen_aff if not (dg == 7 and lk_t in open_mq)]
        aff_op_all = [list(lk_t) for dg, lk_t in seen_aff if dg == 7 and lk_t in open_mq and lk_t != lt]

        ver_cl = p2a.eval_word_subset_fast(oracle, trial_rls, 10, aff_cl_all, stage1_cap=2500)
        if ver_cl:
            print(f"  [SAFETY ABORT] {link}: {len(ver_cl)} closed rec violated after multi-spoke stack!", flush=True)
            return False
        for lk_o in aff_op_all:
            ok_o, _, _ = p2c.check_word_at_threshold(oracle, trial_rls, 10, 7, lk_o, q_ge=open_mq[tuple(lk_o)] + 1)
            if not ok_o:
                print(f"  [SAFETY ABORT] {link}: open d=7 {lk_o} bumped!", flush=True)
                return False

        # ACCEPT!!
        cur_sc = trial_sc
        cur_rls = trial_rls
        new_mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, link)
        if new_mq == 0:
            open_mq.pop(lt, None)
        else:
            open_mq[lt] = new_mq
        # Check if any OTHER open words also closed as a bonus from our new mined configs!
        bonus_closed = 0
        for other_lt in list(open_mq.keys()):
            omq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, list(other_lt))
            if omq == 0:
                open_mq.pop(other_lt, None)
                bonus_closed += 1
            elif omq < open_mq[other_lt]:
                open_mq[other_lt] = omq

        accepted.append({
            "link": link,
            "spokes": used_spokes,
            "mq_before": mq,
            "mq_after": new_mq,
            "bonus_closed": bonus_closed,
            "n_added_schemas": len(added_sc),
            "bank_size_now": len(configs),
        })
        print(
            f"  [ACCEPT MULTI-SPOKE!] {link} spokes={used_spokes} (+{len(added_sc)} sch) "
            f"max_q: {mq}->{new_mq} (bonus_closed={bonus_closed}) | "
            f"REM OPEN={len(open_mq)} (lmax8={sum(1 for x in open_mq if max(x)==8)}, lmax7={sum(1 for x in open_mq if max(x)==7)}) "
            f"sum_q={sum(open_mq.values())} bank={len(configs)} [{time.time()-t0:.1f}s]",
            flush=True,
        )
        save_ckpt()
        return True

    # === STAGE 1: OBLITERATE ALL 8 REMAINING lmax=8 WORDS (8 -> 0!) ===
    print("\n=== STAGE 1: Multi-Spoke Surgical CDCL + Live Mining on ALL 8 lmax=8 Words ===", flush=True)
    for rnd in range(1, 4):
        l8 = [list(lt) for lt in sorted(open_mq.keys()) if max(lt) == 8]
        if not l8:
            print("  *** STAGE 1 COMPLETE: ZERO lmax=8 WORDS REMAINING!! ***", flush=True)
            break
        print(f"-- Stage 1 Round {rnd}: {len(l8)} lmax=8 targets --", flush=True)
        prog = 0
        for lk in l8:
            if tuple(lk) not in open_mq:
                continue
            if try_multispoke_crush(lk, (8, 7), max_spokes=3 + (rnd > 1), max_tups_per_spoke=160, max_mine_rounds=30):
                prog += 1
        if prog == 0:
            break

    # === STAGE 2: MULTI-SPOKE SURGICAL CDCL ON ALL 30 PURE-{5,6,7} WORDS! ===
    print("\n=== STAGE 2: Multi-Spoke Surgical CDCL + Live Mining on Remaining Pure-{5,6,7} Words ===", flush=True)
    for rnd in range(1, 5):
        rem = [list(lt) for lt in sorted(open_mq.keys())]
        if not rem:
            print("  *** STAGE 2 COMPLETE: ZERO OPEN WORDS REMAINING ACROSS ALL DEGREES!! ***", flush=True)
            break
        print(f"-- Stage 2 Round {rnd}: {len(rem)} total targets (sum_q={sum(open_mq.values())}) --", flush=True)
        prog = 0
        for lk in rem:
            if tuple(lk) not in open_mq:
                continue
            degs_try = (8, 7, 6) if max(lk) == 8 else (7, 6)
            if try_multispoke_crush(lk, degs_try, max_spokes=3, max_tups_per_spoke=130, max_mine_rounds=25):
                prog += 1
        if prog == 0:
            break

    save_ckpt()
    print(f"\nFinished Stages 1-2 in {time.time()-t0:.1f}s | remaining open={len(open_mq)} | bank={len(configs)} (+{len(new_alldeg)} new) | schemas={len(cur_sc)}", flush=True)


if __name__ == "__main__":
    main()
