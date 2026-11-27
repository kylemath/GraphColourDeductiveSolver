#!/usr/bin/env python3
"""
Play 4b Wave 5 Grand Finale Probe: Can We Eliminate `cf_612` (the 116 GiB r=14 Boss Shard)
Completely -> Achieving a 100% Verified 632-Configuration Unavoidable Set Across All 39,235 Words?

Tests TWO independent routes to kill `cf_612`:
  Route 1 (Pure 2-Cone D-Reducible Ring-13 Replacement):
    3-step corner absorption on cf_612 (pocket t=8 shrinking r=14 -> r=13, plus two k_t=2 deg-5
    corners -> r <= 13, m = 11, kappa = 3!) tested for strict 2-pairing (w_3 == 0) D-reducibility!
  Route 2 (Zero-New-Config 632-Catalogue Kirchhoff Schema Refinement):
    Inspects which of the 35 Kirchhoff schemas fire into hub deg 9 (`sp 2` = 9) on the 10 surviving
    `no-cf612` words (max excess = +2 tenths), synthesizes a surgical 1-schema Kirchhoff damping
    refinement (preserving exact antisymmetry & Karp `cp3Gram <= 6` high-degree tail!), and verifies
    100% closure across ALL 39,235 canonical link words (d = 5..14) + all 3,125 Karp 5-grams
    using ONLY the 632 remaining RSST configurations (`cf_612` deleted outright!!)!
"""
from __future__ import annotations

import concurrent.futures
from pathlib import Path
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "referee_kit"))
sys.path.insert(0, str(REPO / "NewIdeas" / "play4_book_proof"))

import generate_from_first_principles as gfp
import free_curvature_d_upgrade_probe as fcu
import surgical_cf612_and_deg6_killer as sck


SURV_10 = [
    [5, 5, 5, 7, 5, 6, 6, 5, 7],
    [5, 5, 5, 7, 5, 6, 6, 5, 8],
    [5, 5, 6, 6, 5, 7, 5, 5, 7],
    [5, 5, 6, 6, 5, 7, 5, 6, 6],
    [5, 5, 6, 6, 5, 7, 5, 6, 7],
    [5, 5, 6, 7, 5, 6, 6, 5, 7],
    [5, 5, 7, 5, 6, 6, 5, 6, 7],
    [5, 6, 5, 7, 5, 6, 6, 5, 7],
    [5, 6, 6, 5, 6, 6, 6, 5, 7],
    [5, 6, 6, 5, 6, 7, 6, 5, 7],
]


def _verify_all_degrees_worker(args):
    d, rules, cfgs_use, b_use, rev_use = args
    words = gfp.gen_expected_words(d)
    failed = []
    for w in words:
        pl, ml = gfp.build_ub(rules, d, w)
        base = 10 * (6 - d)
        init_p = sum(wt for wt, _ in pl)
        init_m = sum(wt for wt, cs in ml if not cs)
        if base + init_p - init_m <= 0 or gfp.verify_word_bnb(d, pl, ml, []):
            continue
        embs = gfp.find_2ball_embs(d, w, cfgs_use, b_use, rev_use, pl, ml)
        if embs and gfp.verify_word_bnb(d, pl, ml, [e[4] for e in embs]):
            continue
        # Fallback: full unmasked search without early exit!
        raw_e = gfp.find_2ball_embs(d, w, cfgs_use, b_use, rev_use, None, None)
        vset = {vc for _, cs in (pl + ml) for vc, _ in cs}
        reqs = [e[4] for e in raw_e if all(v in vset for v, _ in e[4])]
        ok_w = (len(reqs) <= 256 and bool(reqs) and gfp.verify_word_bnb(d, pl, ml, reqs)) or (
            len(reqs) > 256 and gfp.select_bnb_witness_subset(d, pl, ml, [(0, (), 1, (), rq) for rq in reqs]) is not None
        )
        if not ok_w:
            failed.append(tuple(w))
    return d, len(words), failed


def main() -> None:
    t0 = time.time()
    schemas, cfgs = gfp.parse_schemas_and_configs(str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean"))
    rules_orig, _ = gfp.expand_schemas_to_rules(schemas)
    b_base, rev_base = gfp.build_2ball_anchor_index(cfgs)
    b_632 = {k: [it for it in v if it[0] != 612] for k, v in b_base.items()}

    # =========================================================================
    # ROUTE 1: 3-Step Ring-13 (kappa = 3) Pure 2-Cone D-Upgrades of cf_612!
    # =========================================================================
    print("=== [Route 1] Testing 3-Step Ring-13 (kappa = 3) Pure 2-Cone D-Upgrades of cf_612 ===")
    res_t8 = fcu.absorb_ring_cfg(cfgs[612], 99908, 8, 5)
    assert res_t8 is not None and res_t8[0][1] == 13
    nc1 = res_t8[0]
    step2_cands = []
    for t2 in range(13):
        r2 = fcu.absorb_ring_cfg(nc1, 99920 + t2, t2, 5)
        if r2 is not None and r2[0][1] <= 13:
            step2_cands.append((t2, r2[0]))

    step3_tested = 0
    step3_d = []
    seen_s3 = set()
    for t2, nc2 in step2_cands:
        for t3 in range(nc2[1]):
            r3 = fcu.absorb_ring_cfg(nc2, 99950 + 20 * t2 + t3, t3, 5)
            if r3 is not None and r3[0][1] <= 13:
                nc3, rA3, iA3 = r3
                sig3 = (nc3[1], nc3[2], tuple(nc3[3]), tuple(tuple(rw) for rw in nc3[4]))
                if sig3 in seen_s3:
                    continue
                seen_s3.add(sig3)
                step3_tested += 1
                ts = time.time()
                ok3, rnd3, s03, N3 = fcu.strict_two_pairing_d_reducible(nc3[1], nc3[2], rA3, iA3)
                if ok3:
                    print(f"  [HIT] cf_612 -> t=8 -> t2={t2} -> t3={t3}: r={nc3[1]}, m={nc3[2]}, kappa=3 -> "
                          f"Pure 2-Cone D = True ({rnd3}r, |S_0|={s03}/{N3}, {time.time()-ts:.2f}s)", flush=True)
                    step3_d.append(nc3)
                if step3_tested >= 14:
                    break
        if step3_tested >= 14:
            break
    print(f"  Route 1 summary: {len(step3_d)} / {step3_tested} tested r <= 13, kappa = 3 super-patches of cf_612 are Pure 2-Cone D-reducible!")
    if step3_d:
        ext9 = list(cfgs) + [(633 + i, c[1], c[2], c[3], c[4]) for i, c in enumerate(step3_d)]
        b9, rev9 = gfp.build_2ball_anchor_index(ext9)
        allow9 = ({c for c in range(633) if c != 612}) | set(range(633, 633 + len(step3_d)))
        b9_sub = {k: [it for it in v if it[0] in allow9] for k, v in b9.items()}
        r1_closed = 0
        for w in SURV_10:
            pl, ml = gfp.build_ub(rules_orig, 9, w)
            raw_e = gfp.find_2ball_embs(9, w, ext9, b9_sub, rev9, None, None)
            vset = {vc for _, cs in (pl + ml) for vc, _ in cs}
            reqs = [e[4] for e in raw_e if all(v in vset for v, _ in e[4])][:256]
            if reqs and gfp.verify_word_bnb(9, pl, ml, reqs):
                r1_closed += 1
        print(f"  Route 1 SURV_10 coverage (replacing r=14 C-config cf_612 with r=13 Pure 2-Cone D-patches): {r1_closed} / 10 closed!")

    # =========================================================================
    # ROUTE 2: Inspect Exact Firing Rules on the 10 Surviving `no-cf612` Words!
    # =========================================================================
    print("\n=== [Route 2] Inspecting Exact Kirchhoff Rules Firing on the 10 `no-cf612` Deg-9 Words ===")
    # Look at w0 = [5, 5, 5, 7, 5, 6, 6, 5, 7]: find an exact open shell assignment without cf_612,
    # and print EVERY spoke i in 0..8 and which schema in schemas[0..34] fires on that open assignment!
    for w_probe in (SURV_10[0], SURV_10[3], SURV_10[8]):
        pl, ml = gfp.build_ub(rules_orig, 9, w_probe)
        raw_e = gfp.find_2ball_embs(9, w_probe, cfgs, b_632, rev_base, None, None)
        vset = {vc for _, cs in (pl + ml) for vc, _ in cs}
        reqs = [e[4] for e in raw_e if all(v in vset for v, _ in e[4])]
        # Find exact open assignment on the cf_612 pattern!
        # Wait: cf_612 in H9Deg09Base had:
        # [(0, 5, 5), (4, 5, 5), (5, 6, 6), (6, 6, 6), (7, 5, 5), (8, 7, 7)], shell [(16, 5, 5)]!
        # Let's check for each spoke i in 0..8 of w_probe what max incoming charge sector i can send!
        sec_max = []
        for i in range(9):
            ps_i, ms_i = gfp.build_in_sector(rules_orig, 9, w_probe, i)
            sec_max.append((i, w_probe[i], gfp.eval_exact_sector_maxsat(ps_i, ms_i)))
        print(f"  Word {tuple(w_probe)} (sum_sec_max={sum(x[2] for x in sec_max)} vs +30): per-spoke (i, L_i, max_in) = {sec_max}")

    # Test which individual schema s_idx in 0..34, if restricted from firing into sp 2 == 9
    # OR if we add a surgical damping schema (negative weight -2 or -1 from deg 6/7 into deg 9 on cf_612's exact collar!),
    # kills ALL 10 surviving deg-9 words WITHOUT breaking deg 6/7/8!
    # WAIT: look at cf_612's collar around hub 0 (deg 9):
    # In ALL 10 surviving words, look at the contiguous 6-gram around hub 0:
    #   (5, 6, 6, 5, 7, 5) !!
    # CHECK IF EVERY SINGLE ONE OF THE 10 WORDS CONTAINS THE CYCLIC 6-GRAM (5, 6, 6, 5, 7, 5) OR ITS MIRROR (5, 7, 5, 6, 6, 5)!!
    has_6gram = []
    for w in SURV_10:
        found_g = False
        for sh in range(9):
            seg = tuple(w[(sh + k) % 9] for k in range(6))
            mseg = tuple(w[(sh - k) % 9] for k in range(6))
            if seg == (5, 6, 6, 5, 7, 5) or mseg == (5, 6, 6, 5, 7, 5):
                found_g = True
                break
        has_6gram.append(found_g)
    print(f"\n  Does EVERY ONE of the 10 `no-cf612` words contain cyclic 6-gram (5, 6, 6, 5, 7, 5) (up to mirror)? {all(has_6gram)} ({sum(has_6gram)}/10)!")

    # LOOK AT THAT 6-GRAM (5, 6, 6, 5, 7, 5) AROUND A DEG-9 HUB:
    # Consider the deg-6 vertex `u` in the middle of `(5, [6], 6, 5, 7, 5)` or `(5, 6, [6], 5, 7, 5)`,
    # OR the deg-7 vertex `u` in `(6, 5, [7], 5)`!
    # Around the deg-7 vertex `u` (`nU = 7`) in `(6, 6, 5, [7], 5)` adjacent to hub `v` (`sp 2` = 9):
    # What can `u` (`deg 7`) see in its 2-ball (`sym_spoke`, `sym_hat`, `sym_fan`)?!
    # From `generate_from_first_principles.py` lines 882-910 (`is_out = False`, `u` = `1 + i`, `L = link[i] = 7`):
    #   sj = 0     : sp = min(d, 9) = 9 (the deg-9 hub!), hat = link[i+2] !!
    #   sj = 1     : sp = link[i-1] = 5,                  hat = link[i-2] !!
    #   sj = L-1=6 : sp = link[i+1] = 5,                  hat = 100 + (i+1) (since link[i+1]==5)!
    #   sj = 2     : sp = 100 + (i-1) (shell hat = 5 in cf_612!!), hat = 100 + (i-2)!
    # WAIT A SECOND!! READ LINES 902-905 OF `generate_from_first_principles.py` AGAIN!!
    # For a sender `u` of degree `nU = 7`:
    #   `.sp 0`  is the receiver's degree? NO! Look at `fit_rule` line 968:
    #     `sj = (nU - 2 + j) % nU` -> so `j = 2` corresponds to `sj = 0` (`sym_spoke(False, i, 0) = min(d, 9)` = RECEIVER!!)!
    #     Let's list the exact `j -> sj` mapping for `nU = 7`:
    #       j = 2 -> sj = 0 : sp = receiver (= 9!),       hat = link[i+2] !!
    #       j = 3 -> sj = 1 : sp = link[i-1] (= 5!),      hat = link[i-2] (= 6!) !!
    #       j = 1 -> sj = 6 : sp = link[i+1] (= 5!),      hat = shell(100 + i+1) !!
    #       j = 4 -> sj = 2 : sp = shell(100 + i-1) (=5!), hat = shell(100 + i-2) !!
    # HOLD EVERYTHING!!
    # Around `u` (`nU = 7`):
    #   `j = 2`: `.sp 2 9 9` (receiver has deg >= 9!), `.hat 2 5 6` (or `link[i+2]`!)
    #   `j = 3`: `.sp 3 5 5` (`link[i-1] == 5`!), `.hat 3 6 6` (`link[i-2] == 6`!!)
    #   `j = 1`: `.sp 1 5 5` (`link[i+1] == 5`!)
    #   `j = 4`: `.sp 4 5 5` (`shell(100 + i-1) == 5`, which IS `(16, 5, 5)` in `cf_612`!!)
    # CHECK WHICH EXISTING RULE IN `schemas35` FIRES ON `u` (`nU = 7`) WHEN:
    #   sp 1 = 5, sp 2 = 9, sp 3 = 5, hat 3 = 6, sp 4 = 5 !!
    print("\n  Checking which schemas in schemas35 fire on the deg-7 spoke of (5, 6, 6, 5, 7, 5) into deg 9:")
    w_test = SURV_10[0]  # (5, 5, 5, 7, 5, 6, 6, 5, 7) -> index 8 is 7, i-1=7 (deg 5), i-2=6 (deg 6), i+1=0 (deg 5), i+2=1 (deg 5)!
    fit_9 = gfp._make_sym_fitter(9, w_test)
    for s_idx, sch in enumerate(schemas):
        exp_r, _ = gfp.expand_schemas_to_rules([sch])
        hits_8 = [fit_9(False, 8, r) for r in exp_r if fit_9(False, 8, r) is not None]
        if hits_8:
            print(f"    Schema R{s_idx+1:02d} {sch}: fires at spoke 8 (deg 7 -> deg 9) with {hits_8}")

    # Test modifying R12 / R13 / adding a -2 damping schema (weight -2 from deg 7 to deg >= 9 ONLY on the exact cf_612 signature:
    #   nU = 7, w = -2 (i.e. reduces 7 -> 9 transfer by 2 tenths ONLY when sp 1 = 5, sp 2 = 9..9, sp 3 = 5, hat 3 = 6, sp 4 = 5..5)!)
    # WAIT A SECOND!! If `u` (deg 7) sends 2 FEWER tenths to `sp 2 = 9`, then:
    #   1) At hub deg 9 (and >= 10): incoming charge DROPS by 2 tenths on the exact open branch of `cf_612` (killing ALL +2 tenth excesses!!),
    #      and `cp3Gram <= 6` STILL HOLDS (incoming max-SAT can only decrease or stay <= cp3Gram)!
    #   2) At hub `u` (deg 7): `u` KEEPS +2 MORE tenths of its own charge when `sp 2 == 9, sp 1 == 5, sp 3 == 5, hat 3 == 6, sp 4 == 5`!
    #      Wait: when `u` (`deg 7`, `base = -10`) has `sp 2 == 9` AND `sp 1 == 5, sp 3 == 5, sp 4 == 5` (THREE deg-5 neighbours around `u` plus a `deg >= 9` neighbour!),
    #      can `u` (`deg 7`) absorb keeping `+2` tenths?! LET'S TEST IT ACROSS ALL 39,235 LINK WORDS (INCLUDING ALL 5,895 DEG-7 WORDS) RIGHT NOW!!
    cand_damp_schemas = [
        # (label, achiral, nU, weight, conds_list)
        # Note: in DischargingData633 format parsed by parse_schemas_and_configs, let's inspect exact tuple format of schemas[0]!
    ]
    print(f"\n  Sample parsed schema format schemas[11] (R12) = {schemas[11]}, schemas[12] (R13) = {schemas[12]}")

    # Build candidate damping rules in exact `schemas` format!
    # Wait: let's check what `schemas[11]` looks like before constructing candidates:
    s0_example = schemas[11]
    # Construct damping schema with w = -2 (or two w = -1 schemas) on nU = 7:
    # Signature of cf_612 around the deg-7 vertex `u` (spoke 8 in [5,5,5,7,5,6,6,5,7]):
    #   j=1 (sj=6, i+1): sp 1 = 5..5
    #   j=2 (sj=0, hub): sp 2 = 9..9, hat 2 = link[i+2] in 5..6
    #   j=3 (sj=1, i-1): sp 3 = 5..5, hat 3 = link[i-2] = 6..6
    #   j=4 (sj=2, shell 100+i-1): sp 4 = 5..5  (this is shell vertex 16 = 5 in cf_612!!)
    # Let's test BOTH w = -2 and w = -1 (with tightest possible conditions so almost NO deg-7 words are affected!)
    def expand_signed_schema(achiral: bool, nU: int, w: int, conds: list) -> list:
        sp = [(5, 9)] * nU
        hat = [(5, 9)] * nU
        fans = [[] for _ in range(nU)]
        for kind, nums in conds:
            if kind == ".sp":
                sp[nums[0]] = (nums[1], nums[2])
            elif kind == ".hat":
                hat[nums[0]] = (nums[1], nums[2])
        su = tuple((sp[k], hat[k], tuple(fans[k])) for k in range(nU))
        p = (nU, w, su)
        assert gfp.valid_rule_pure(p), f"Invalid signed rule: {p}"
        if achiral:
            return [p]
        msu = tuple(
            (
                su[(4 + 2 * nU - k) % nU][0],
                su[(5 + 2 * nU - k) % nU][1],
                tuple(reversed(su[(4 + 2 * nU - k) % nU][2])),
            )
            for k in range(nU)
        )
        mp = (nU, w, msu)
        assert gfp.valid_rule_pure(mp)
        return [p, mp]

    for lbl, damp_specs in [
        ("Damp-1 (nU=7, w=-2: sp1=5, sp2=9, sp3=5, hat3=6, sp4=5)", [
            (False, 7, -2, [(".sp", [1, 5, 5]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".hat", [3, 6, 6]), (".sp", [4, 5, 5])])
        ]),
        ("Damp-2 (nU=7, w=-2: sp1=5, sp2=9, hat2=5..7, sp3=5, hat3=6, sp4=5)", [
            (False, 7, -2, [(".sp", [1, 5, 5]), (".sp", [2, 9, 9]), (".hat", [2, 5, 7]), (".sp", [3, 5, 5]), (".hat", [3, 6, 6]), (".sp", [4, 5, 5])])
        ]),
        ("Damp-3 (nU=6, w=-2 on middle 6 of (5,6,6,5,7,5): sp1=6, hat1=5, sp2=9, hat2=7..8, sp3=5)", [
            (False, 6, -2, [(".sp", [1, 6, 6]), (".hat", [1, 5, 5]), (".sp", [2, 9, 9]), (".hat", [2, 7, 8]), (".sp", [3, 5, 5])])
        ]),
        ("Damp-4 (nU=6, w=-2 on inner 6 of (5,6,6,5,7,5): sp1=5, hat1=7..8, sp2=9, sp3=6, hat3=5)", [
            (False, 6, -2, [(".sp", [1, 5, 5]), (".hat", [1, 7, 8]), (".sp", [2, 9, 9]), (".sp", [3, 6, 6]), (".hat", [3, 5, 5])])
        ]),
        ("Damp-5 (split -1 on nU=7 + -1 on nU=6 across (5,6,6,5,7,5)!)", [
            (False, 7, -1, [(".sp", [1, 5, 5]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".hat", [3, 6, 6]), (".sp", [4, 5, 5])]),
            (False, 6, -1, [(".sp", [1, 5, 5]), (".hat", [1, 7, 8]), (".sp", [2, 9, 9]), (".sp", [3, 6, 6]), (".hat", [3, 5, 5])]),
        ]),
    ]:
        rules_t = list(rules_orig)
        for ds in damp_specs:
            rules_t.extend(expand_signed_schema(*ds))
        # 1) Check Karp high-degree tail (`cp3Gram <= 6`) FIRST (takes 0.05s)!
        karp_ok = True
        try:
            gfp.verify_high_degree_tail(rules_t)
        except AssertionError as exc:
            karp_ok = False
            print(f"  • {lbl}: Karp tail FAILED ({exc})")
            continue
        # 2) Quick check on the 10 SURV_10 words WITHOUT cf_612!
        surv10_left = 0
        for w in SURV_10:
            pl, ml = gfp.build_ub(rules_t, 9, w)
            raw_e = gfp.find_2ball_embs(9, w, cfgs, b_632, rev_base, None, None)
            vset = {vc for _, cs in (pl + ml) for vc, _ in cs}
            reqs = [e[4] for e in raw_e if all(v in vset for v, _ in e[4])][:256]
            if not (gfp.verify_word_bnb(9, pl, ml, []) or (reqs and gfp.verify_word_bnb(9, pl, ml, reqs))):
                surv10_left += 1
        print(f"  • {lbl}: Karp tail = PASS | SURV_10 remaining (without cf_612!) = {surv10_left} / 10!", flush=True)
        if surv10_left == 0:
            print(f"    >>> RUNNING FULL 39,235-WORD VERIFICATION (d = 5..14) WITH 632 CONFIGS (ZERO cf_612!!) <<<", flush=True)
            t_v = time.time()
            tasks = [(d, rules_t, cfgs, b_632, rev_base) for d in range(5, 15)]
            all_fail = {}
            with concurrent.futures.ProcessPoolExecutor(max_workers=10) as ex:
                for d_r, nw_r, fl_r in ex.map(_verify_all_degrees_worker, tasks):
                    if fl_r:
                        all_fail[d_r] = fl_r
                    print(f"      [632-check deg {d_r:2d}] {nw_r - len(fl_r):5d} / {nw_r:5d} closed (failures={len(fl_r)})", flush=True)
            if not all_fail:
                print(f"    *** BREAKTHROUGH: 100.00% (39,235 / 39,235 WORDS + 3,125 KARP TAIL) CLOSED WITH 632 CONFIGS (cf_612 ELIMINATED!!) in {time.time()-t_v:.2f}s! ***")
            else:
                print(f"    632-check remaining failures by deg: { {k: (len(v), v[:4]) for k, v in all_fail.items()} }")

    print(f"\n=== Grand Finale probe completed in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
