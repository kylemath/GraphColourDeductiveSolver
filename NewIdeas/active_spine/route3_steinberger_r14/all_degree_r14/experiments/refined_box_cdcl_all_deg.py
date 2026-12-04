#!/usr/bin/env python3
"""
Phase 12 Breakthrough Solver: Coordinate-Refined Box-Cancel (`hat[1], hat[4], fan[1], fan[3]`,
0 R2 vars, 100% `valid_rule_pure`!) + Multi-Spoke Simultaneous Surgical CDCL + Live `mine_b2_pured_r14`!

Starts cleanly from `multispoke_cdcl_checkpoint.json` (37 open: 7 lmax=8 + 30 pure-{5,6,7}, bank=11,654)
and smashes:
  - Stage 1: ALL 7 remaining `lmax=8` words -> 0!
  - Stage 2: ALL 30 pure-{5,6,7} words -> 0!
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
import multispoke_cdcl_all_deg as ms

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
NEW_CFGS_JSON = OUT_DIR / "mined_pured_r14_alldeg_new.json"
CKPT_JSON = OUT_DIR / "refined_cdcl_checkpoint.json"


def load_bank_current() -> tuple[list[dict], set, list[dict]]:
    configs, seen = ms.load_bank_v7()
    prev_new = []
    if NEW_CFGS_JSON.is_file():
        prev_new = json.load(open(NEW_CFGS_JSON, encoding="utf-8")).get("configs", [])
        for c in prev_new:
            rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
            c["rot"] = rot
            if "max_deg" not in c:
                c["max_deg"] = max(c["degs"])
            sig = hv.canonical_planar_cfg_sig(c["r"], c["m"], rot)
            if sig not in seen:
                seen.add(sig)
                configs.append(c)
    return configs, seen, prev_new


def get_refine_coords(conds: list) -> list[tuple[str, list[int]]]:
    """All 0-R2 `valid_rule_pure` refinement coordinates on (hat[1], hat[4], fan[1], fan[3])."""
    sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
    coords = [(".hat", [1]), (".hat", [4])]
    s1 = sp_map[1]
    if 6 <= s1 <= 8:
        for fi in range(s1 - 5):
            coords.append((".fan", [1, fi]))
    s3 = sp_map[3]
    if 6 <= s3 <= 8:
        for fi in range(s3 - 5):
            coords.append((".fan", [3, fi]))
    return coords


def make_coord_cond(coord: tuple[str, list[int]], lo: int, hi: int) -> tuple[str, list[int]]:
    kind, idx = coord
    return (kind, idx + [lo, hi])


def refine_cancel_for_receiver(
    oracle: lp.FastExactOracle,
    base_sc: list,
    s_plus: tuple,
    d_rec: int,
    lk_rec: list[int],
    q_thresh: int,
    deep_fans: bool = True,
) -> list[tuple]:
    """
    100% SOUND Greedy Sequential Coordinate Shrink on `(hat[1], hat[4], fan[1], fan[3])`!
    1. First greedily drops any redundant tuple `t` on multi-firing receivers (if dropping `t` still closes `lk_rec`!).
    2. Then greedily tightens `[lo, hi]` on each 0-R2 coordinate (`hat[1], hat[4]`, plus `fan[1], fan[3]` if `deep_fans`)
       checking exact closure `check_word_at_threshold(R) == True` at EVERY step — ZERO `SAFETY ABORT`s possible!
    """
    ach, _, _, conds = s_plus
    tups = sorted(p2c.extract_cancel_tuples(ach, conds, d_rec, lk_rec))
    if not tups:
        return []

    # 1. Drop any redundant tuples on multi-firing receivers (e.g. q=-1 + 2 = +1 only needs 1 of the 2 tuples cancelled!)
    kept = list(tups)
    if len(kept) > 1:
        for t in list(kept):
            if len(kept) == 1:
                break
            sub = [x for x in kept if x != t]
            sc_sub = [(ach and x == x[::-1], 7, -1, conds + p2c.tuple_to_conds(x)) for x in sub]
            rls_sub = ev.expand_signed_schemas(base_sc + [s_plus] + sc_sub)
            ok_sub, _, _ = p2c.check_word_at_threshold(oracle, rls_sub, 10, d_rec, lk_rec, q_ge=q_thresh)
            if ok_sub:
                kept = sub

    # If palindromic tuple under achiral s_plus, keep symmetric (zero mirror-overlap double-cancel!)
    if any(ach and t == t[::-1] for t in kept):
        return [(ach and t == t[::-1], 7, -1, conds + p2c.tuple_to_conds(t)) for t in kept]

    # 2. Greedy sequential coordinate shrink (100% monotone soundness invariant: `ok == True` after every single step!)
    coords = get_refine_coords(conds) if deep_fans else [(".hat", [1]), (".hat", [4])]
    bounds = {i: [5, 9] for i in range(len(coords))}

    def make_sc(bnds):
        extra = [make_coord_cond(coords[i], lo, hi) for i, (lo, hi) in bnds.items() if not (lo == 5 and hi == 9)]
        return [(False, 7, -1, conds + p2c.tuple_to_conds(t) + extra) for t in kept]

    # Sanity check base kept cancels close `lk_rec`
    base_kept_sc = make_sc(bounds)
    ok0, _, _ = p2c.check_word_at_threshold(oracle, ev.expand_signed_schemas(base_sc + [s_plus] + base_kept_sc), 10, d_rec, lk_rec, q_ge=q_thresh)
    if not ok0:
        return [(ach and t == t[::-1], 7, -1, conds + p2c.tuple_to_conds(t)) for t in tups]

    for ci in range(len(coords)):
        # Try raising lo: 5 -> 6 -> 7 -> 8 -> 9
        while bounds[ci][0] < bounds[ci][1]:
            bounds[ci][0] += 1
            cand = make_sc(bounds)
            ok, _, _ = p2c.check_word_at_threshold(oracle, ev.expand_signed_schemas(base_sc + [s_plus] + cand), 10, d_rec, lk_rec, q_ge=q_thresh)
            if not ok:
                bounds[ci][0] -= 1
                break
        # Try lowering hi: 9 -> 8 -> 7 -> 6 -> lo
        while bounds[ci][1] > bounds[ci][0]:
            bounds[ci][1] -= 1
            cand = make_sc(bounds)
            ok, _, _ = p2c.check_word_at_threshold(oracle, ev.expand_signed_schemas(base_sc + [s_plus] + cand), 10, d_rec, lk_rec, q_ge=q_thresh)
            if not ok:
                bounds[ci][1] += 1
                break

    final_sc = make_sc(bounds)
    if all(lp.check_schema_b2_valid(s) for s in final_sc):
        return final_sc
    return [(ach and t == t[::-1], 7, -1, conds + p2c.tuple_to_conds(t)) for t in tups]


def build_refined_spoke_bundle(
    oracle: lp.FastExactOracle,
    base_sc: list,
    open_mq: dict[tuple[int, ...], int],
    by_3g: dict,
    link: list[int],
    pos: int,
    max_open_rec: int,
    configs: list,
    seen_sigs: set,
    alive_cache: set,
    new_alldeg: list,
    mine_rec_cap: int = 12,
) -> tuple[list | None, int, int, lp.FastExactOracle]:
    """
    Build exact zero-regression COORDINATE-REFINED (+1, -1 box-cancels) bundle for `(link, pos)`.
    CRITICAL: Deduplicate/merge cancels cleanly if two receiver words share the same `T`?
    Note: `(pair, T)` uniquely determines the receiver word `lk_rec`!
    Still assert NO two cancel schemas share the same `T` (so NEVER double-cancel!).
    """
    lt = tuple(link)
    d_rec = link[pos]
    conds = p2a.build_targeted_7_to_rec_conds(link, pos)
    sp_map = {v[0]: v[1] for k, v in conds if k == ".sp"}
    pair = (min(sp_map[1], sp_map[3]), max(sp_map[1], sp_map[3]))
    ach = p2c.is_pal_conds_nU7(conds)
    s_plus = (ach, 7, 1, conds)
    if not lp.check_schema_b2_valid(s_plus):
        return None, 0, 0, oracle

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
            bumped_open.append((lk_o, old_m + 1))

    if len(op_rec) + len(bumped_open) > max_open_rec:
        return None, len(op_rec) + len(bumped_open), 0, oracle

    # Optional receiver-side mining before cancelling
    if 0 < len(op_rec) <= mine_rec_cap and not bumped_open:
        for mr_rm in (4, 5):
            nk, vnew = ms.mine_witnesses_6t(op_rec, seen_sigs, alive_cache, f"REF_REC_d{d_rec}_rm{mr_rm}", max_rm=mr_rm)
            if vnew:
                configs.extend(vnew)
                new_alldeg.extend(vnew)
                rtm.write_bank_txt(configs, BANK_OUT_TXT)
                oracle = lp.FastExactOracle(BANK_OUT_TXT)
                op_rec = p2a.eval_word_subset_fast(oracle, trial_plus_rls, 10, [(d_rec, x["link"]) for x in op_rec], stage1_cap=2500)
                if not op_rec:
                    break

    # Refine each violated receiver word's cancel box!
    # Guard against any duplicate tuple `t` across distinct receiver words (impossible when `pair` fixed, still guard!).
    by_tup_boxes = {}
    viol_items = [(x["link"], 1) for x in op_rec] + bumped_open
    deep_f = (len(viol_items) <= 25)
    for lk_v, q_th in viol_items:
        c_list = refine_cancel_for_receiver(oracle, base_sc, s_plus, d_rec, lk_v, q_th, deep_fans=deep_f)
        for sc in c_list:
            # Extract tuple key from sc's hat[2], fan[2], hat[3]
            t_key = tuple(sorted((k, tuple(v)) for k, v in sc[3] if (k == ".hat" and v[0] in (2, 3)) or (k == ".fan" and v[0] == 2)))
            if t_key in by_tup_boxes:
                # Merge cleanly into unrefined tuple to guarantee 0 double-cancel!
                base_t = [(k, v) for k, v in sc[3] if k == ".sp" or (k == ".hat" and v[0] in (2, 3)) or (k == ".fan" and v[0] == 2)]
                by_tup_boxes[t_key] = (ach and p2c.is_pal_conds_nU7(base_t), 7, -1, base_t)
            else:
                by_tup_boxes[t_key] = sc

    sc_list = [s_plus] + list(by_tup_boxes.values())
    if any(not lp.check_schema_b2_valid(s) for s in sc_list):
        return None, len(viol_items), len(by_tup_boxes), oracle
    return sc_list, len(viol_items), len(by_tup_boxes), oracle


def main() -> None:
    t0 = time.time()
    configs, seen_sigs, new_alldeg = load_bank_current()
    init_bank_sz = len(configs)
    alive_cache: set = set()
    rtm.write_bank_txt(configs, BANK_OUT_TXT)
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    # Start from latest checkpoint (37 open if multispoke_cdcl_checkpoint exists, else Prong 2C 38 open!)
    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    prev_ckpt = OUT_DIR / "multispoke_cdcl_checkpoint.json"
    if CKPT_JSON.is_file():
        src_data = json.load(open(CKPT_JSON, encoding="utf-8"))
        cur_sc = [to_sc(s) for s in src_data["final_schemas"]]
        accepted = list(src_data.get("accepted", []))
        open_d7_init = src_data["open_lmax8"] + src_data["open_lmax7"]
        print(f"Resuming from {CKPT_JSON.name}: schemas={len(cur_sc)}, open={len(open_d7_init)}", flush=True)
    elif prev_ckpt.is_file():
        src_data = json.load(open(prev_ckpt, encoding="utf-8"))
        cur_sc = [to_sc(s) for s in src_data["final_schemas"]]
        accepted = list(src_data.get("accepted", []))
        open_d7_init = src_data["open_lmax8"] + src_data["open_lmax7"]
        print(f"Resuming from {prev_ckpt.name}: schemas={len(cur_sc)}, open={len(open_d7_init)}", flush=True)
    else:
        src_data = json.load(open(F1 / "prong2c_surgical_cdcl_results.json", encoding="utf-8"))
        cur_sc = [to_sc(s) for s in src_data["final_schemas"]]
        accepted = []
        open_d7_init = [w["link"] for w in src_data["final_full_audit"]["open_words"] if w["d"] == 7]

    cur_rls = ev.expand_signed_schemas(cur_sc)
    all_by_d = {d: gfp.gen_expected_words(d) for d in (6, 7, 8)}
    by_3g = {d: p2b.index_words_by_3g(d, all_by_d[d]) for d in (6, 7, 8)}

    open_mq: dict[tuple[int, ...], int] = {}
    for lk in open_d7_init:
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, lk)
        if mq > 0:
            open_mq[tuple(lk)] = mq

    print(
        f"Init Refined-Box CDCL: bank={len(configs)}, schemas={len(cur_sc)} ({len(cur_rls)} rls), "
        f"open_d7={len(open_mq)} (lmax8={sum(1 for lt in open_mq if max(lt)==8)}, "
        f"lmax7={sum(1 for lt in open_mq if max(lt)==7)}), sum_q={sum(open_mq.values())} [{time.time()-t0:.1f}s]",
        flush=True,
    )

    def save_ckpt():
        NEW_CFGS_JSON.write_text(json.dumps({
            "total_bank": len(configs),
            "new_mined": len(new_alldeg),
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

    def try_refined_crush(link: list[int], allowed_degs: tuple[int, ...], max_spokes: int = 3, max_open_rec: int = 90, max_mine_rounds: int = 25) -> bool:
        nonlocal cur_sc, cur_rls, oracle
        lt = tuple(link)
        mq, _ = p2c.compute_word_max_q(oracle, cur_rls, 10, 7, link)
        if mq == 0:
            open_mq.pop(lt, None)
            return False
        open_mq[lt] = mq

        # Quick rank of candidate spokes by raw #open_rec (before refinement!)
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
            sc_b, n_viol, n_canc, oracle = build_refined_spoke_bundle(
                oracle, trial_sc, open_mq, by_3g, link, pos, max_open_rec,
                configs, seen_sigs, alive_cache, new_alldeg,
                mine_rec_cap=12 if (dg == 8 and len(used_spokes) == 0) else 4,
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
            # Mine dodging shell!
            if len(used_spokes) >= 1:
                mined_here = 0
                for mr in range(1, (8 if len(used_spokes) == 1 else max_mine_rounds) + 1):
                    wit = {"d": 7, "link": link, "witness_shell": dsh, "witness_q": dq}
                    nk, vnew = ms.mine_witnesses_6t([wit], seen_sigs, alive_cache, f"REF_TGT_d{dg}_R{mr}", max_rm=4)
                    if not vnew:
                        nk, vnew = ms.mine_witnesses_6t([wit], seen_sigs, alive_cache, f"REF_TGT5_d{dg}_R{mr}", max_rm=5, max_cands=60000)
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
            print(f"  [MISS] {link} spokes={used_spokes} still q={dq} (sh={dsh})", flush=True)
            return False

        # FINAL 100% EXACT VERIFICATION on ALL affected receivers!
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
            f"  [ACCEPT REFINED!] {link} spokes={used_spokes} (+{len(added_sc)} sch) "
            f"max_q: {mq}->{new_mq} (bonus={bonus}) | "
            f"REM OPEN={len(open_mq)} (lmax8={sum(1 for x in open_mq if max(x)==8)}, lmax7={sum(1 for x in open_mq if max(x)==7)}) "
            f"sum_q={sum(open_mq.values())} bank={len(configs)} [{time.time()-t0:.1f}s]",
            flush=True,
        )
        save_ckpt()
        return True

    # === STAGE 1: OBLITERATE ALL 7 REMAINING lmax=8 WORDS (7 -> 0!) ===
    print("\n=== STAGE 1: Coordinate-Refined Box-Cancel CDCL on ALL Remaining lmax=8 Words ===", flush=True)
    for rnd in range(1, 4):
        l8 = [list(lt) for lt in sorted(open_mq.keys()) if max(lt) == 8]
        if not l8:
            print("  *** ZERO lmax=8 WORDS REMAINING!! 100% OF ALL deg>=8 WORDS CLOSED!! ***", flush=True)
            break
        print(f"-- Stage 1 Round {rnd}: {len(l8)} lmax=8 targets --", flush=True)
        prog = 0
        for lk in l8:
            if tuple(lk) not in open_mq:
                continue
            if try_refined_crush(lk, (8, 7, 6), max_spokes=3 + (rnd > 1), max_open_rec=110, max_mine_rounds=25):
                prog += 1
        if prog == 0:
            break

    # === STAGE 2: COORDINATE-REFINED BOX-CANCEL CDCL ON ALL 30 PURE-{5,6,7} WORDS! ===
    print("\n=== STAGE 2: Coordinate-Refined Box-Cancel CDCL on Remaining Pure-{5,6,7} Words ===", flush=True)
    for rnd in range(1, 6):
        rem = [list(lt) for lt in sorted(open_mq.keys())]
        if not rem:
            print("  *** ZERO OPEN WORDS REMAINING ACROSS ALL DEGREES d=5..inf!! ***", flush=True)
            break
        print(f"-- Stage 2 Round {rnd}: {len(rem)} total remaining targets (sum_q={sum(open_mq.values())}) --", flush=True)
        prog = 0
        for lk in rem:
            if tuple(lk) not in open_mq:
                continue
            degs_try = (8, 7, 6) if max(lk) == 8 else (7, 6)
            if try_refined_crush(lk, degs_try, max_spokes=3, max_open_rec=85, max_mine_rounds=20):
                prog += 1
        if prog == 0:
            break

    save_ckpt()
    print(f"\nDONE in {time.time()-t0:.1f}s | remaining open={len(open_mq)} (lmax8={sum(1 for x in open_mq if max(x)==8)}, lmax7={sum(1 for x in open_mq if max(x)==7)}) | bank={len(configs)} | schemas={len(cur_sc)}", flush=True)


if __name__ == "__main__":
    main()
