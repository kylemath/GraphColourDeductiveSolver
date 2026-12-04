#!/usr/bin/env python3
"""
Phase 12N: Surgical 2-Hop `7 -> 8` + `8 -> {9+, 8, 7, 6, 5}` Relay Solver to Close ALL 3 Remaining `lmax = 8` Words!

Strategy (100% exact, 0-R2 valid_rule_pure, SCALE = 10, max_5g <= 6/6, ZERO regressions):
  For each remaining `lmax = 8` open d=7 word `lk` (`pos = lk.index(8)`):
    1. Add `s_plus`: exact-link `7 -> 8` (+1) on `(lk, pos)`.
    2. Find the exact set `B8` of blocking `d = 8` words (`10`, `9`, `44`).
    3. For EACH `b8 in B8`:
       - Search ALL 8 spokes `j` of `b8` (`dv = b8[j]`) for an exact-link `8 -> dv` (+1) relay:
         * Direct 0-regression relay (`0` affected `d = dv` words open, `max_5g <= 6`): ACCEPT immediately!
         * Or if `1..25` affected `d = dv` words open (`dv in {5, 6, 7, 8}`), cancel those exact
           blocking `v`-1-ring tuples on the `8 -> dv` spoke (`0`-R2!), and combine up to 3 such
           spokes of `b8` until `q(b8) <= 0`!
       - If NO relay closes `b8`, fall back to exact `(lk, b8)` double-1-ring `-1` cancel on `s_plus`!
    4. Verify `q(lk) <= 0` (with optional `mine_b2_pured_r14` if any fallback cancel survived on `lk`).
    5. Verify 100% ZERO regressions across ALL affected words in `d = 5..14` and `max_5g <= 6/6`.
    6. Save `lmax8_zero_ckpt.json` (TARGET: 0 open lmax>=8 words across ALL d = 5..infinity!).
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
import eval_r14_bank_on_frontier as ev
import run_targeted_mining_loop as rtm
import solve_signed_b2_r14_lp as lp
import prong2a_crush_70_deg89_d7 as p2a
import prong2b_smash_all_remaining_d7 as p2b
import prong2c_surgical_cdcl_endgame as p2c
import sweep_33_word_by_word_lp as sw
import multispoke_cdcl_all_deg as ms
import refined_box_cdcl_all_deg as rbc

BANK_OUT_TXT = OUT_DIR / "unified_pured_r14_bank_alldeg.txt"
NEW_CFGS_JSON = OUT_DIR / "mined_pured_r14_alldeg_new.json"
PUMP_CKPT = OUT_DIR / "pumped_678_to_9plus_ckpt.json"
OUT_CKPT = OUT_DIR / "lmax8_zero_ckpt.json"
SCALE = 10


def is_pal_sp(sp_u: list[int]) -> bool:
    du = len(sp_u)
    return all(sp_u[(2 - k) % du] == sp_u[(2 + k) % du] for k in range(1, du))


def is_pal_double(sp_u: list[int], h2: int, h3: int, fan2: list[int]) -> bool:
    return is_pal_sp(sp_u) and (h2 == h3) and (fan2 == fan2[::-1])


def extract_v_orientations(du: int, sp_u: list[int], wv: list[int]) -> list[tuple[int, int, list[int]]]:
    """Return all distinct (hat2, hat3, fan2) tuples of receiver link `wv` matching `(sp_u[3], du, sp_u[1])`.
    Geometry: around v, moving CCW from edge (v, u):
      - `sp_u[1]` is the common neighbor on the LEFT of u->v -> around v it is IMMEDIATELY CLOCKWISE of u (or CCW depending on orientation).
      Let's match gfp._make_sym_fitter EXACTLY by checking both orientations of wv!
    """
    dv = len(wv)
    wL, wR = sp_u[1], sp_u[3]
    # Use gfp's exact convention: test fit on a dummy schema with exact (h2, h3, fan2)
    out = set()
    for seq in (wv, wv[::-1]):
        for pos in range(dv):
            if seq[pos] != du:
                continue
            # Around v in seq: prev = seq[pos-1], next = seq[pos+1].
            # In rule coordinates around u->v:
            #   sp[1] = left neighbor of v around u  <=>  next of u around v (CW around u = CCW around v)
            #   sp[3] = right neighbor of v around u <=>  prev of u around v
            #   hat[2] = neighbor of v adjacent to sp[1] (away from u) = seq[(pos + 2) % dv]
            #   hat[3] = neighbor of v adjacent to sp[3] (away from u) = seq[(pos - 2) % dv]
            #   fan[2][0..dv-6] = remaining neighbors of v between hat[2] and hat[3]: seq[(pos + 3 + fi) % dv]
            if seq[(pos + 1) % dv] == wL and seq[(pos - 1) % dv] == wR:
                h2 = seq[(pos + 2) % dv]
                h3 = seq[(pos - 2) % dv]
                f2 = tuple(seq[(pos + 3 + fi) % dv] for fi in range(dv - 5))
                out.add((h2, h3, f2))
    return [(h2, h3, list(f2)) for h2, h3, f2 in sorted(out)]


def build_exact_double_cancel(du: int, sp_u: list[int], wv: list[int]) -> list[tuple]:
    """Build exact -1 cancel schema(s) cancelling the (sp_u -> wv) double-1-ring firing (0-R2!)."""
    dv = sp_u[2]
    assert dv == len(wv)
    orients = extract_v_orientations(du, sp_u, wv)
    # Deduplicate mirror-equivalent schemas via schema_key!
    sc_out = []
    seen_k = set()
    for h2, h3, f2 in orients:
        conds = sw.make_double1ring_conds(du, dv, sp_u, (h2, h2), (h3, h3), [(x, x) for x in f2])
        ach = is_pal_double(sp_u, h2, h3, f2)
        sc = (ach, du, -1, conds)
        if not lp.check_schema_b2_valid(sc):
            continue
        k = lp.schema_key(sc)
        if k not in seen_k:
            seen_k.add(k)
            sc_out.append(sc)
    return sc_out


def verify_double_cancel_unit_test():
    """Verify extract_v_orientations matches gfp._make_sym_fitter with 100% precision on d=5,6,7,8!"""
    for du in (7, 8):
        for dv in (5, 6, 7, 8):
            sp_u = [5, 6, dv, 7] + [6] * (du - 4)
            s_plus = (False, du, 1, [(".sp", [j, sp_u[j], sp_u[j]]) for j in range(du)])
            wv = [7, du, 6, 5, 6, 7, 5, 6][:dv]
            cancs = build_exact_double_cancel(du, sp_u, wv)
            assert len(cancs) >= 1, f"Empty cancel for du={du}, dv={dv}"
            rls_p = ev.expand_signed_schemas([s_plus])
            rls_tot = ev.expand_signed_schemas([s_plus] + cancs)
            # Check on receiver wv: EVERY firing of s_plus on wv must be cancelled identically to 0!
            fit = gfp._make_sym_fitter(dv, wv)
            net = 0
            for i in range(dv):
                if wv[i] != du:
                    continue
                for rl in rls_tot:
                    if rl[0] != du:
                        continue
                    f = fit(False, i, rl)
                    if f is not None:
                        net += f[0]
            assert net == 0, f"UNIT TEST FAIL for du={du}, dv={dv}: net={net} != 0 (orients={extract_v_orientations(du, sp_u, wv)})"
    print("Unit test build_exact_double_cancel (du in {7,8}, dv in {5,6,7,8}): 100% PASS!", flush=True)


def main():
    t0 = time.time()
    # Cap p2a parallel pool to 2 workers so concurrent background run stays <= 6 threads total
    from concurrent.futures import ProcessPoolExecutor as _PPE
    def _run_bb_2w(tasks: list, scale: int, node_cap: int, q_shift: int = 0) -> list:
        if len(tasks) <= 32:
            return p2a._bb_batch_worker((tasks, scale, node_cap, q_shift))
        chunks = [tasks[i::2] for i in range(2)]
        res = []
        with _PPE(max_workers=2) as ex:
            for part in ex.map(p2a._bb_batch_worker, [(c, scale, node_cap, q_shift) for c in chunks if c]):
                res.extend(part)
        res.sort(key=lambda x: x[0])
        return res
    p2a._run_bb_parallel = _run_bb_2w

    verify_double_cancel_unit_test()

    configs, seen_sigs, new_alldeg = rbc.load_bank_current()
    alive_cache: set = set()
    rtm.write_bank_txt(configs, BANK_OUT_TXT)
    oracle = lp.FastExactOracle(BANK_OUT_TXT)

    def to_sc(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    ckpt = json.load(open(PUMP_CKPT, encoding="utf-8"))
    cur_sc = [to_sc(s) for s in ckpt["final_schemas"]]
    cur_rls = ev.expand_signed_schemas(cur_sc)
    open_lmax8 = [list(x) for x in ckpt["open_lmax8"]]
    open_lmax7 = [list(x) for x in ckpt["open_lmax7"]]
    open_d7_set = {tuple(x) for x in open_lmax8 + open_lmax7}

    all_by_d = {d: gfp.gen_expected_words(d) for d in (5, 6, 7, 8, 9, 10, 11, 12, 13, 14)}

    def index_words_by_3g_mid(d: int, words: list[list[int]], mid_v: int) -> dict[tuple[int, int], list[tuple[int, list[int]]]]:
        idx: dict[tuple[int, int], list[tuple[int, list[int]]]] = {}
        for w in words:
            seen_p = set()
            for i in range(d):
                if w[i] == mid_v:
                    a, b = w[(i - 1) % d], w[(i + 1) % d]
                    pair = (min(a, b), max(a, b))
                    if pair not in seen_p:
                        seen_p.add(pair)
                        idx.setdefault(pair, []).append((d, w))
        return idx

    by_3g_mid7 = {d: index_words_by_3g_mid(d, all_by_d[d], 7) for d in (5, 6, 7, 8)}
    by_3g_mid8 = {d: index_words_by_3g_mid(d, all_by_d[d], 8) for d in (5, 6, 7, 8)}

    # Index d=9..14 words by (wL, du=8, wR) 3-gram for fast 8 -> 9+ checking!
    by_3g_hi: dict[tuple[int, int], list[tuple[int, list[int]]]] = {}
    for a in range(5, 10):
        for b in range(a, 10):
            lst = []
            for d_hi in range(9, 15):
                for w in all_by_d[d_hi]:
                    for i in range(d_hi):
                        if w[i] == 8:
                            l1, r1 = w[(i - 1) % d_hi], w[(i + 1) % d_hi]
                            if (l1 == a and r1 == b) or (l1 == b and r1 == a):
                                lst.append((d_hi, list(w)))
                                break
            by_3g_hi[(a, b)] = lst

    print(
        f"Init lmax8 relay solver: bank={len(configs)}, schemas={len(cur_sc)}, "
        f"open_lmax8={len(open_lmax8)}, open_lmax7={len(open_lmax7)} ({time.time()-t0:.1f}s)",
        flush=True,
    )

    def check_8_to_dv_spoke(base_sc: list, b8: list[int], j: int, open_d7_cur: set):
        """Test adding exact-link 8 -> b8[j] (+1) from b8.
        Returns (kind, pkg_schemas, n_blockers, affected_meta) or None.
        """
        dv = b8[j]
        sp_u = [b8[(j + k - 2) % 8] for k in range(8)]
        ach = is_pal_sp(sp_u)
        conds = [(".sp", [k, sp_u[k], sp_u[k]]) for k in range(8)]
        s_rel = (ach, 8, 1, conds)
        if not lp.check_schema_b2_valid(s_rel):
            return None
        pair = (min(sp_u[1], sp_u[3]), max(sp_u[1], sp_u[3]))
        tr_rls = ev.expand_signed_schemas(base_sc + [s_rel])

        if dv == 9:
            _, m5g, _ = lp.compute_exact_cp5_fast(tr_rls, SCALE)
            if m5g > 6:
                return None
            aff = by_3g_hi.get(pair, [])
            op = p2a.eval_word_subset_fast(oracle, tr_rls, SCALE, aff, stage1_cap=2500)
            if not op:
                return ("direct_9+", [s_rel], 0, (9, 8, pair))
            return None

        # dv in {5, 6, 7, 8} — MUST use mid=8 index!
        aff = by_3g_mid8[dv].get(pair, [])
        if dv == 7:
            # Check closed d=7 words AND ensure no already-open d=7 word bumps from +1 -> +2!
            aff_cl = [(7, x) for _, x in aff if tuple(x) not in open_d7_cur]
            op_cl = p2a.eval_word_subset_fast(oracle, tr_rls, SCALE, aff_cl, stage1_cap=2500)
            op_bumped = []
            for _, x in aff:
                if tuple(x) in open_d7_cur:
                    ok_o, _, _ = p2c.check_word_at_threshold(oracle, tr_rls, SCALE, 7, x, q_ge=2)
                    if not ok_o:
                        op_bumped.append({"link": x})
            op = op_cl + op_bumped
        else:
            op = p2a.eval_word_subset_fast(oracle, tr_rls, SCALE, aff, stage1_cap=2500)

        if len(op) == 0:
            return (f"direct_{dv}", [s_rel], 0, (dv, 8, pair))
        if len(op) <= 100:
            # Build exact double-1-ring -1 cancels for ALL blocking v-words!
            cancs = []
            seen_ck = set()
            for bw in op:
                for csc in build_exact_double_cancel(8, sp_u, bw["link"]):
                    ck = lp.schema_key(csc)
                    if ck not in seen_ck:
                        seen_ck.add(ck)
                        cancs.append(csc)
            # Verify 0 regressions on ALL affected dv words!
            pkg = [s_rel] + cancs
            tr2 = ev.expand_signed_schemas(base_sc + pkg)
            if dv == 7:
                op2 = p2a.eval_word_subset_fast(oracle, tr2, SCALE, aff_cl, stage1_cap=2500)
                for _, x in aff:
                    if tuple(x) in open_d7_cur:
                        ok_o, _, _ = p2c.check_word_at_threshold(oracle, tr2, SCALE, 7, x, q_ge=2)
                        if not ok_o:
                            op2.append({"link": x})
            else:
                op2 = p2a.eval_word_subset_fast(oracle, tr2, SCALE, aff, stage1_cap=2500)
            if len(op2) == 0:
                return (f"canc_{dv}({len(op)})", pkg, len(op), (dv, 8, pair))
        return None

    def relay_blocker_b8(trial_sc: list, b8: list[int], open_d7_cur: set):
        """Try to give b8 -1 slack via 1..6 exact 8 -> dv spokes (SLACK-RICH dv first: 9, 7, 6, 8, 5) with 0 regressions!"""
        # d=7 (mid=8) has >91% slack sinks; d=6 has 541 newly pumped slack sinks; d=5 is ~90% tight (last resort!)
        speed_rank = {9: 0, 7: 1, 6: 2, 8: 3, 5: 4}
        spokes = []
        seen_sp = set()
        for j in range(8):
            dv = b8[j]
            sp_u = [b8[(j + k - 2) % 8] for k in range(8)]
            sk_c = min(tuple(sp_u), tuple(sp_u[(4 - k) % 8] for k in range(8)))
            if sk_c in seen_sp:
                continue
            seen_sp.add(sk_c)
            spokes.append((speed_rank[dv], j, dv))
        spokes.sort()

        acc_pkg = []
        acc_kinds = []
        acc_metas = []
        for _, j, dv in spokes:
            res = check_8_to_dv_spoke(trial_sc + acc_pkg, b8, j, open_d7_cur)
            if res is None:
                continue
            kind, pkg, nb, meta = res
            if nb == 0:
                # Instant unconditional -1 on b8 (no need for previous cancelled spokes!)
                return True, pkg, [kind], [meta]
            acc_pkg.extend(pkg)
            acc_kinds.append(kind)
            acc_metas.append(meta)
            tr_rls = ev.expand_signed_schemas(trial_sc + acc_pkg)
            mq_b8, _ = p2c.compute_word_max_q(oracle, tr_rls, SCALE, 8, b8)
            if mq_b8 == 0:
                return True, acc_pkg, acc_kinds, acc_metas
            if len(acc_kinds) >= 6:
                break
        return False, [], [], []

    accepted_log = []
    still_open_l8 = []

    for lk in open_lmax8:
        t_w = time.time()
        pos = lk.index(8)
        conds = p2a.build_targeted_7_to_rec_conds(lk, pos)
        sp_u7 = [lk[(pos + k - 2) % 7] for k in range(7)]
        s_plus = (p2c.is_pal_conds_nU7(conds), 7, 1, conds)
        pair8 = (min(sp_u7[1], sp_u7[3]), max(sp_u7[1], sp_u7[3]))
        aff8 = by_3g_mid7[8].get(pair8, [])

        trial_sc = cur_sc + [s_plus]
        tr_rls = ev.expand_signed_schemas(trial_sc)
        blockers = p2a.eval_word_subset_fast(oracle, tr_rls, SCALE, aff8, stage1_cap=2500)
        print(f"\n=== TARGET lmax=8: {lk} (pos={pos}, pair={pair8}, {len(blockers)} blocking d=8 words) ===", flush=True)

        relayed = 0
        fallback_cancs = 0
        all_metas = [(8, 7, pair8)]
        # CRITICAL: exclude current target `lk` from `open_d7_other` so 8->7 relays NEVER bounce +1 back into `lk`!
        open_d7_other = open_d7_set - {tuple(lk)}

        for idx_b, bw in enumerate(blockers):
            b8 = bw["link"]
            # Check if previous relays ALREADY closed b8!
            tr_now = ev.expand_signed_schemas(trial_sc)
            mq_b8, _ = p2c.compute_word_max_q(oracle, tr_now, SCALE, 8, b8)
            if mq_b8 == 0:
                relayed += 1
                continue
            ok_rel, pkg, kinds, metas = relay_blocker_b8(trial_sc, b8, open_d7_other)
            if ok_rel:
                trial_sc = trial_sc + pkg
                all_metas.extend(metas)
                relayed += 1
                print(f"  [{idx_b+1:2d}/{len(blockers)}] RELAYED {b8} via {kinds} (+{len(pkg)} sch)", flush=True)
            else:
                # Fallback: exact double-1-ring -1 cancel on s_plus for (lk, b8)
                cancs = build_exact_double_cancel(7, sp_u7, b8)
                trial_sc = trial_sc + cancs
                fallback_cancs += 1
                print(f"  [{idx_b+1:2d}/{len(blockers)}] FALLBACK cancel {b8} (+{len(cancs)} sch)", flush=True)

        # Check target lk!
        tr_rls = ev.expand_signed_schemas(trial_sc)
        mq_t, wit_t = p2c.compute_word_max_q(oracle, tr_rls, SCALE, 7, lk)
        print(f"  After relays ({relayed}/{len(blockers)} relayed, {fallback_cancs} fallback): target {lk} mq={mq_t}", flush=True)

        # If target still open because of fallback cancels, try mining on witness!
        mined_here = 0
        if mq_t > 0 and wit_t is not None:
            for mr in range(8):
                vnew_tot = []
                for m_rm in (4, 5):
                    _, vnew = ms.mine_witnesses_6t(
                        [{"d": 7, "link": lk, "witness_shell": wit_t}],
                        seen_sigs, alive_cache, f"L8REL_r{mr}_rm{m_rm}", max_rm=m_rm, max_cands=80000,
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
                mq_t, wit_t = p2c.compute_word_max_q(oracle, tr_rls, SCALE, 7, lk)
                print(f"    [mine r{mr}] +{len(vnew_tot)} cfgs -> target mq={mq_t}", flush=True)
                if mq_t == 0:
                    break

        if mq_t > 0:
            print(f"  >>> FAILED to close {lk} (mq={mq_t})", flush=True)
            still_open_l8.append(lk)
            continue

        # STRICT ZERO-REGRESSION VERIFICATION across ALL touched (dv, pair) + max_5g!
        _, m5g_chk, _ = lp.compute_exact_cp5_fast(tr_rls, SCALE)
        reg_ok = (m5g_chk <= 6)
        if not reg_ok:
            print(f"  >>> [SAFETY ABORT] max_5g={m5g_chk} > 6!", flush=True)
        else:
            for dg_c, mid_c, pair_c in sorted(set(all_metas)):
                if dg_c == 9:
                    aff_c = by_3g_hi.get(pair_c, [])
                    op_c = p2a.eval_word_subset_fast(oracle, tr_rls, SCALE, aff_c, stage1_cap=2500)
                elif dg_c == 7:
                    aff_raw = (by_3g_mid7 if mid_c == 7 else by_3g_mid8)[7].get(pair_c, [])
                    aff_cl = [(7, x) for _, x in aff_raw if tuple(x) not in open_d7_set]
                    op_c = p2a.eval_word_subset_fast(oracle, tr_rls, SCALE, aff_cl, stage1_cap=2500)
                    for _, x in aff_raw:
                        if tuple(x) in open_d7_set and tuple(x) != tuple(lk):
                            ok_o, _, _ = p2c.check_word_at_threshold(oracle, tr_rls, SCALE, 7, x, q_ge=2)
                            if not ok_o:
                                op_c.append({"link": x})
                else:
                    aff_c = (by_3g_mid7 if mid_c == 7 else by_3g_mid8)[dg_c].get(pair_c, [])
                    op_c = p2a.eval_word_subset_fast(oracle, tr_rls, SCALE, aff_c, stage1_cap=2500)
                if op_c:
                    print(f"  >>> [SAFETY ABORT] {len(op_c)} regressions on d={dg_c}, mid={mid_c}, pair={pair_c}!", flush=True)
                    reg_ok = False
                    break

        if not reg_ok:
            still_open_l8.append(lk)
            continue

        # ACCEPT!!
        n_add = len(trial_sc) - len(cur_sc)
        cur_sc = trial_sc
        cur_rls = tr_rls
        open_d7_set.discard(tuple(lk))
        accepted_log.append({
            "link": lk, "n_blockers": len(blockers), "relayed": relayed,
            "fallback": fallback_cancs, "n_added_sc": n_add, "mined": mined_here,
            "dt_s": round(time.time() - t_w, 1),
        })
        print(f"  *** CLOSED {lk}!! (+{n_add} schemas, {relayed}/{len(blockers)} relayed, max_5g={m5g_chk}/6, {time.time()-t_w:.1f}s) ***", flush=True)
        # Incremental checkpoint after EVERY closed lmax=8 word!
        OUT_CKPT.write_text(json.dumps({
            "scale": SCALE, "bank_size": len(configs), "n_schemas": len(cur_sc),
            "max_5g": m5g_chk,
            "open_lmax8": [list(x) for x in sorted(open_d7_set) if max(x) >= 8],
            "open_lmax7": [list(x) for x in sorted(open_d7_set) if max(x) <= 7],
            "accepted": accepted_log, "final_schemas": cur_sc,
        }, indent=2), encoding="utf-8")

    # Full audit across ALL d = 5..14 + max_5g!
    print("\n=== RUNNING FULL ALL-DEGREE AUDIT (d = 5..14 + d >= 15) ===", flush=True)
    ev_all = oracle.evaluate_rules_exact(cur_rls, SCALE, degrees=tuple(range(5, 15)), max_open_store=100, check_567=True)
    open_all_d7 = [w["link"] for w in ev_all["open_words"] if w["d"] == 7]
    open_l8_fin = [x for x in open_all_d7 if max(x) >= 8]
    open_l7_fin = [x for x in open_all_d7 if max(x) <= 7]
    print(
        f"FULL AUDIT DONE ({time.time()-t0:.1f}s): open_total={ev_all['open_total']} "
        f"by_d={ev_all['open_by_d']} | max_5g={ev_all['max_5g']}/6 | "
        f"lmax>=8 OPEN={len(open_l8_fin)} | pure-567 OPEN={len(open_l7_fin)} | schemas={len(cur_sc)}",
        flush=True,
    )

    NEW_CFGS_JSON.write_text(json.dumps({
        "total_bank": len(configs), "new_mined": len(new_alldeg), "configs": new_alldeg,
    }, indent=2), encoding="utf-8")
    OUT_CKPT.write_text(json.dumps({
        "scale": SCALE, "bank_size": len(configs), "n_schemas": len(cur_sc),
        "max_5g": ev_all["max_5g"], "open_by_d": ev_all["open_by_d"],
        "open_lmax8": open_l8_fin, "open_lmax7": open_l7_fin,
        "accepted": accepted_log, "final_schemas": cur_sc,
    }, indent=2), encoding="utf-8")
    print(f"Saved {OUT_CKPT.name}!", flush=True)


if __name__ == "__main__":
    main()
