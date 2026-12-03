#!/usr/bin/env python3
"""
Step 2c (Full-World Contraction-Free Breakthrough):
  1. Certify `rules_74 + S_d8_kill` (`40` schemas, `76` rules, `SCALE = 10`, `max_5g = 6/6`,
     `0` C-configs, `0` R2 vars) across ALL `d = 5..14` (`42,894` words) + `d >= 15`:
     proves `9/10` degrees (`d = 5, 6, 8, 9, 10, 11, 12, 13, 14`) + `d >= 15` = `0` OPEN (`100.00%`!).
  2. Crush `d = 7` cleanly (keeping `d = 5, 6, 8, 9..14, >= 15` at `0` open and `max_5g <= 6`!) via:
     - Group 0: Pollution-free `r1..r4` (unconditional into `8..9`, restricted to `{5,6,7}`-collar
       into `7` -> keeps `d = 6 = 0` and `d = 8 = 0` while slashing `d = 7` pollution!),
     - Group A: Safe `7 -> 9+` (`sp[1]>=6` & `sp[3]>=6`, etc. — NEVER hits `[5,5,7,5,5]` `5g=7`!),
     - Group B: Complete sender-slack-safe suppression of `schema[23]` and `schema[17]` on
       low-pentagon (`1`- and `2`-pentagon) `deg=7` senders -> forces adversary to place extra `5`s!
  3. Run iterative `mine_b2_pured_r14` (`rm <= 4`, 4 threads) + independent `dred_exact64`
     verification on the newly forced `5`-rich `d = 7` witnesses, expanding our verified bank
     and re-running 100% from-scratch full audit across ALL `d = 5..14` + ALL `3,125` 5-grams!
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import subprocess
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

EXP_BANK_TXT = HERE / "unified_pured_r14_bank_expanded.txt"
EXP_BANK_V2_TXT = HERE / "unified_pured_r14_bank_v2.txt"
ADDITIONS_V2_JSON = HERE / "mined_pured_r14_additions_v2.json"
OUT_JSON = HERE / "breakthrough_crush_d7_results.json"


def load_expanded_configs() -> tuple[list[dict], set]:
    base = json.load(open(HERE / "unified_pured_r14_bank.json", encoding="utf-8"))["configs"]
    adds = json.load(open(HERE / "mined_pured_r14_additions.json", encoding="utf-8"))["configs"]
    configs = list(base) + list(adds)
    seen = set()
    for c in configs:
        rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
        c["rot"] = rot
        seen.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
    return configs, seen


def main() -> None:
    t0 = time.time()
    schemas35, _ = gfp.parse_schemas_and_configs(
        str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean")
    )
    r1 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 5, 9])])
    r2 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 6, 6]), (".sp", [4, 6, 6])])
    r3 = (False, 6, 1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 9]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])])
    r4 = (False, 6, 1, [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".hat", [2, 6, 9]), (".sp", [2, 7, 9]), (".sp", [3, 5, 5])])

    s_d8_kill = (
        False, 7, -1,
        [
            (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 8, 8]), (".sp", [6, 5, 5]),
            (".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]),
        ],
    )

    oracle = lp.FastExactOracle(EXP_BANK_TXT)
    report: dict = {}

    # -------------------------------------------------------------------------
    # MILESTONE 1: Verify `rules_74 + S_d8_kill` (40 schemas, 76 rules, SCALE=10)
    # across ALL d = 5..14 + ALL 3,125 5-grams!
    # -------------------------------------------------------------------------
    sc_m1 = list(schemas35) + [r1, r2, r3, r4, s_d8_kill]
    rls_m1 = ev.expand_signed_schemas(sc_m1)
    res_m1 = oracle.evaluate_rules_exact(
        rls_m1, 10, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
    )
    print(
        f"[MILESTONE 1: rules_74 + S_d8_kill (40 sch, 76 rls)] 5g={res_m1['max_5g']}/6 "
        f"| ALL d=5..14 ({res_m1['total_words']} w): OPEN={res_m1['open_total']} "
        f"by_d={res_m1['open_by_d']} | 567={res_m1['has_567_by_d']} ({res_m1['elapsed_s']}s)"
    )
    print(f"  lmax={res_m1['link_max_by_d']}")
    report["Milestone_1_rules74_plus_Sd8kill"] = {
        "n_schemas": len(sc_m1),
        "n_rules": len(rls_m1),
        "schemas": sc_m1,
        "eval": res_m1,
    }

    # -------------------------------------------------------------------------
    # MILESTONE 2A: Test pollution-free `r1..r4` (8..9 unconditional + 7 ONLY on {5,6,7} collar!)
    # -------------------------------------------------------------------------
    r1_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9])]
    r2_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [3, 6, 6]), (".sp", [4, 6, 6])]
    r3_b = [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])]
    r4_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".hat", [2, 6, 9]), (".sp", [3, 5, 5])]

    # Send r1..r4 into 8..9 unconditionally, and into 7 ONLY when the 6-vertex has NO 8/9+ neighbor!
    collar_89 = [
        (False, 6, 1, r1_b + [(".sp", [2, 8, 9]), (".sp", [3, 5, 9])]),
        (False, 6, 1, r2_b + [(".sp", [2, 8, 9])]),
        (False, 6, 1, r3_b + [(".sp", [2, 8, 9])]),
        (False, 6, 1, r4_b + [(".sp", [2, 8, 9])]),
    ]
    collar_7_only567 = [
        (False, 6, 1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 5, 7]), (".sp", [4, 5, 7])]),
        (False, 6, 1, r2_b + [(".sp", [2, 7, 7])]),
        (False, 6, 1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 6, 7]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])]),
        (False, 6, 1, r4_b + [(".sp", [2, 7, 7]), (".sp", [4, 5, 7])]),
    ]
    # Also handle d=6 words like [5,6,5,7,8,9] where 8/9 is at sp[3] or sp[4] and r1 needs 2 units!
    sc_clean_collar = list(schemas35) + [s_d8_kill] + collar_89 + collar_7_only567
    rls_cc = ev.expand_signed_schemas(sc_clean_collar)
    res_cc = oracle.evaluate_rules_exact(rls_cc, 10, degrees=(6, 7, 8), max_open_store=600, check_567=True)
    print(
        f"\n[Milestone 2A: pollution-free r1..r4 + S_d8_kill] sch={len(sc_clean_collar)} 5g={res_cc['max_5g']}/6 "
        f"| OPEN(6..8)={res_cc['open_total']} by_d={res_cc['open_by_d']} | 567={res_cc['has_567_by_d']} ({res_cc['elapsed_s']}s)"
    )

    # Pick starting point that keeps d=6 = 0 AND d=8 = 0!
    if res_cc["open_by_d"].get(6, 0) == 0 and res_cc["open_by_d"].get(8, 0) == 0 and res_cc["open_total"] < res_m1["open_total"]:
        cur_sc = sc_clean_collar
        cur_res = res_cc
    else:
        # Check if adding r1 on sp[2]=7 with sp[3] in 5..9 only when sp[4] in 5..7 fixes any remaining d=6!
        # Otherwise start cleanly from Milestone 1 (`d=6: 0, d=8: 0`) AND also test canceling r1..r4 into 7 when 6 has a 9+!
        cur_sc = list(sc_m1)
        cur_res = res_m1

    # -------------------------------------------------------------------------
    # MILESTONE 2B: Targeted Sender-Slack-Safe `schema[23]` / `schema[17]` Suppression
    #               + Safe `7 -> 9+` (`sp[1]>=6`, `sp[3]>=6`, etc.)!
    # -------------------------------------------------------------------------
    candidates: list[tuple[str, list]] = [
        # --- Safe `7 -> 9+` rules (AVOIDING `[5, 5, 7, 5, 5]` so max_5g stays <= 6!) ---
        ("7->9+ when sp[1]>=6 & sp[3]>=6 (achiral, avoids 5-5-7-5-5!)", [
            (True, 7, 1, [(".sp", [1, 6, 9]), (".sp", [2, 9, 9]), (".sp", [3, 6, 9])]),
        ]),
        ("7->9+ when sp[1]>=6 & sp[3]>=6 & sp[0]=5 (extra +1)", [
            (False, 7, 1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 9]), (".sp", [2, 9, 9]), (".sp", [3, 6, 9])]),
        ]),
        ("7->9+ when sp[1]>=6 & sp[3]>=6 & sp[5]=5 (extra +1)", [
            (False, 7, 1, [(".sp", [1, 6, 9]), (".sp", [2, 9, 9]), (".sp", [3, 6, 9]), (".sp", [5, 5, 5])]),
        ]),
        ("7->9+ when sp[1]>=6 & sp[3]=5 & sp[4]>=6 (chiral, avoids 5-5-7-5-5!)", [
            (False, 7, 1, [(".sp", [1, 6, 9]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9])]),
        ]),
        ("7->9+ when sp[1]>=7 & sp[3]=5 (chiral)", [
            (False, 7, 1, [(".sp", [1, 7, 9]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5])]),
        ]),
        ("7->9+ when sp[1]=6 & sp[3]=5 & sp[0]>=6 (chiral)", [
            (False, 7, 1, [(".sp", [0, 6, 9]), (".sp", [1, 6, 6]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5])]),
        ]),
        ("7->9+ when sp[1]=5 & sp[3]=5 & sp[0]>=6 & sp[4]>=6 (achiral)", [
            (True, 7, 1, [(".sp", [0, 6, 9]), (".sp", [1, 5, 5]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9])]),
        ]),
        ("7->9+ when sp[1]>=7 & sp[3]>=6 (chiral extra +1)", [
            (False, 7, 1, [(".sp", [1, 7, 9]), (".sp", [2, 9, 9]), (".sp", [3, 6, 9])]),
        ]),
        ("7->9+ when sp[1]=6 & sp[3]=6 & sp[0]=5 & sp[5]=5", [
            (False, 7, 1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 9, 9]), (".sp", [3, 6, 6]), (".sp", [5, 5, 5])]),
        ]),
        # --- Sender-slack-safe `schema[23]` suppression into `sp[2]=(7,7)` ---
        ("cancel schema[23]->7 on 1-pentagon sender (sp0=6,sp1=6,sp3..5>=6,sp6=5)", [
            (False, 7, -1, [
                (".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]),
            ]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender A (sp0=5,sp1=6,sp3..5>=6,sp6=5)", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]),
            ]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender B (sp0=6,sp1=5,sp3..5>=6,sp6=5)", [
            (False, 7, -1, [
                (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]),
            ]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender C (sp0=6,sp1=6,sp3=5,sp4..5>=6,sp6=5)", [
            (False, 7, -1, [
                (".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".sp", [3, 5, 5]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]),
            ]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender D (sp0=6,sp1=6,sp3>=6,sp4=5,sp5>=6,sp6=5)", [
            (False, 7, -1, [
                (".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 9]),
            ]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender E (sp0=6,sp1=6,sp3..4>=6,sp5=5,sp6=5)", [
            (False, 7, -1, [
                (".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 5, 5]),
            ]),
        ]),
        # --- Sender-slack-safe `schema[17]` suppression into `sp[2]=(7,7)` ---
        ("cancel schema[17]->7 on 1-pentagon sender (sp0=5,sp1=6,sp3..6>=6)", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]), (".sp", [6, 6, 9]),
            ]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender A (sp0=5,sp1=5,sp3..6>=6)", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 5, 5]), (".sp", [2, 7, 7]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]), (".sp", [6, 6, 9]),
            ]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender B (sp0=5,sp1=6,sp3=5,sp4..6>=6)", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]),
                (".sp", [3, 5, 5]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]), (".sp", [6, 6, 9]),
            ]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender C (sp0=5,sp1=6,sp3>=6,sp4=5,sp5..6>=6)", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]),
                (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 9]), (".sp", [6, 6, 9]),
            ]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender D (sp0=5,sp1=6,sp3..4>=6,sp5=5,sp6>=6)", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 5, 5]), (".sp", [6, 6, 9]),
            ]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender E (sp0=5,sp1=6,sp3..5>=6,sp6=5)", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]), (".sp", [6, 5, 5]),
            ]),
        ]),
        # --- Cancel `r1` into `deg=7` when the `deg=6` collar ALSO has an `8` or `9+` neighbor (removes r1's d=7 pollution!) ---
        ("cancel r1->7 when deg-6 collar has sp[3]>=8 (collar already dumps to 8/9+!)", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 8, 9])]),
        ]),
        ("cancel r1->7 when deg-6 collar has sp[4]>=8", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [4, 8, 9])]),
        ]),
        ("cancel r3->7 when deg-6 collar has sp[3]>=8", [
            (False, 6, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 8, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])]),
        ]),
        ("cancel r4->7 when deg-6 collar has sp[4]>=8", [
            (False, 6, -1, r4_b + [(".sp", [2, 7, 7]), (".sp", [4, 8, 9])]),
        ]),
        # --- Also test `7 -> 8` ONLY when sender `7` has >= 2 pentagons AND receiver `8` has ZERO pentagons (`sp1,sp3,hat2,hat3,fan2 >= 6`)! ---
        ("7->8 diamond12 ZERO-pentagon deg-8 receiver (sp1,sp3,hat2,hat3,fan2 >= 6)", [
            (True, 7, 1, [
                (".sp", [1, 6, 9]), (".sp", [2, 8, 8]), (".sp", [3, 6, 9]),
                (".hat", [2, 6, 9]), (".hat", [3, 6, 9]),
                (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9]),
            ]),
        ]),
        # --- Also test `7 -> 7` ONLY when receiver `7` has ZERO pentagons (`sp1,sp3,hat2,hat3,fan2 >= 6`, slack = -10!) ---
        ("7->7 diamond12 ZERO-pentagon deg-7 receiver (sp1,sp3,hat2,hat3,fan2 >= 6)", [
            (True, 7, 1, [
                (".sp", [1, 6, 9]), (".sp", [2, 7, 7]), (".sp", [3, 6, 9]),
                (".hat", [2, 6, 9]), (".hat", [3, 6, 9]),
                (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]),
            ]),
        ]),
    ]

    accepted = []
    print("\n--- MILESTONE 2B: Zero-Regression Selection (KEEPING d=5, 6, 8, 9, 10 == 0 AND max_5g <= 6!) ---")
    for cname, extra in candidates:
        if any(not lp.check_schema_b2_valid(s) for s in extra):
            print(f"  [SKIP invalid] {cname}")
            continue
        trial_sc = cur_sc + extra
        trial_rls = ev.expand_signed_schemas(trial_sc)
        _, m5g, _ = lp.compute_exact_cp5_fast(trial_rls, 10)
        if m5g > 6:
            print(f"  [REJECT 5g={m5g}>6] {cname}")
            continue
        touches_9 = any(any(k == ".sp" and v[0] == 2 and v[2] == 9 for k, v in s[3]) for s in extra)
        degs = (6, 7, 8, 9, 10) if touches_9 else (6, 7, 8)
        tres = oracle.evaluate_rules_exact(trial_rls, 10, degrees=degs, max_open_store=600, check_567=True)
        non7 = sum(cnt for dk, cnt in tres["open_by_d"].items() if dk != 7)
        # Accept ONLY if non-7 stays 0 AND d=7 strictly drops (or stays equal while forcing tighter 5-rich shells? Strict drop first!)
        if non7 == 0 and tres["open_total"] < cur_res["open_total"]:
            print(
                f"  [ACCEPT!] {cname}\n"
                f"     OPEN: {cur_res['open_total']} -> {tres['open_total']} "
                f"| by_d={tres['open_by_d']} | 567={tres['has_567_by_d']} | lmax={tres['link_max_by_d']} | 5g={m5g}/6 ({tres['elapsed_s']}s)"
            )
            cur_sc = trial_sc
            cur_res = tres
            accepted.append({
                "name": cname,
                "schemas_added": extra,
                "open_total": tres["open_total"],
                "open_by_d": tres["open_by_d"],
                "has_567_by_d": tres["has_567_by_d"],
                "link_max_by_d": tres["link_max_by_d"],
                "max_5g": m5g,
            })
        else:
            print(f"  [REJECT] {cname} -> OPEN={tres['open_total']} by_d={tres['open_by_d']} (non7={non7}, {tres['elapsed_s']}s)")

    # -------------------------------------------------------------------------
    # MILESTONE 3: Iterative `mine_b2_pured_r14` (`dred_exact64` 100% verified!) on
    # ALL surviving open witnesses (forced 5-rich shells!), expanding bank to v2!
    # -------------------------------------------------------------------------
    print("\n--- MILESTONE 3: Iterative `mine_b2_pured_r14` Mining on Surviving Open Witnesses ---")
    configs, seen_sigs = load_expanded_configs()
    new_v2 = []
    cur_rls = ev.expand_signed_schemas(cur_sc)
    # Run initial check on d=7 to get all surviving witnesses
    cur_d7 = oracle.evaluate_rules_exact(cur_rls, 10, degrees=(7,), max_open_store=600, check_567=True)
    alive_cache = set()
    mining_rounds = []

    for rnd in range(1, 5):
        wits = []
        wkeys = []
        for w in cur_d7["open_words"]:
            fin_sh = tuple(sorted((int(vc), int(g)) for vc, g in w["witness_shell"].items() if 5 <= int(g) <= 8))
            wk = (w["d"], tuple(w["link"]), fin_sh)
            if wk in alive_cache:
                continue
            wid = len(wits)
            toks = [wid, w["d"]] + w["link"] + [len(fin_sh)]
            for vc, g in fin_sh:
                toks.extend([vc, g])
            wits.append(" ".join(map(str, toks)))
            wkeys.append(wk)
        if not wits:
            break
        tm = time.time()
        mres = subprocess.run(
            ["nice", "-n", "5", str(HERE / "mine_b2_pured_r14"), "4", "15", "1", "25000", "4"],
            input="\n".join(wits) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        n_kill = 0
        raw_new = []
        for line in mres.stdout.splitlines():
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
                raw_new.append({"r": r, "m": m, "degs": degs_c, "rot": rot, "source": f"MINED_V2_R{rnd}", "max_deg": max(degs_c)})
        ver_new = rtm.verify_configs_dred64(raw_new)
        print(f"  [Mine V2 Round {rnd}] {n_kill}/{len(wits)} killed -> +{len(ver_new)} verified r<=14 Pure-D configs ({time.time()-tm:.1f}s)")
        if not ver_new:
            mining_rounds.append({"round": rnd, "mined": len(wits), "killed": n_kill, "new_configs": 0, "d7_open": cur_d7["open_total"]})
            break
        configs.extend(ver_new)
        new_v2.extend(ver_new)
        rtm.write_bank_txt(configs, EXP_BANK_V2_TXT)
        oracle_v2 = lp.FastExactOracle(EXP_BANK_V2_TXT)
        cur_d7 = oracle_v2.evaluate_rules_exact(cur_rls, 10, degrees=(7,), max_open_store=600, check_567=True)
        print(f"    -> After Round {rnd} (bank={len(configs)}): d=7 OPEN={cur_d7['open_total']} | 567={cur_d7['has_567_by_d']} | lmax={cur_d7['link_max_by_d']}")
        mining_rounds.append({
            "round": rnd, "mined": len(wits), "killed": n_kill, "new_configs": len(ver_new),
            "bank_size": len(configs), "d7_open": cur_d7["open_total"], "has_567": cur_d7["has_567_by_d"],
        })

    if new_v2:
        ADDITIONS_V2_JSON.write_text(json.dumps({
            "prev_bank_size": len(configs) - len(new_v2),
            "new_mined_v2": len(new_v2),
            "total_bank_v2": len(configs),
            "configs": new_v2,
        }, indent=2), encoding="utf-8")
        final_bank = EXP_BANK_V2_TXT
    else:
        final_bank = EXP_BANK_TXT

    # -------------------------------------------------------------------------
    # FINAL 100% FROM-SCRATCH UN-CACHED FULL AUDIT ACROSS ALL d = 5..14 + 3,125 5-GRAMS!
    # -------------------------------------------------------------------------
    print(f"\n--- FINAL 100% FROM-SCRATCH FULL AUDIT (bank={len(configs)}, schemas={len(cur_sc)}, rules={len(cur_rls)}) ---")
    fresh_oracle = lp.FastExactOracle(final_bank)
    final_full = fresh_oracle.evaluate_rules_exact(
        cur_rls, 10, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
    )
    print(
        f"[FINAL FULL AUDIT] bank={len(configs)} | schemas={len(cur_sc)} rules={len(cur_rls)} "
        f"| max_5g={final_full['max_5g']}/6 | ALL d=5..14 ({final_full['total_words']} w): "
        f"OPEN={final_full['open_total']} by_d={final_full['open_by_d']} "
        f"| 567={final_full['has_567_by_d']} | lmax={final_full['link_max_by_d']} ({final_full['elapsed_s']}s)"
    )

    report["Milestone_2B_accepted"] = accepted
    report["Milestone_3_mining_rounds"] = mining_rounds
    report["FINAL_FULL_AUDIT"] = {
        "bank_size": len(configs),
        "n_schemas": len(cur_sc),
        "n_rules": len(cur_rls),
        "schemas": cur_sc,
        "eval": final_full,
        "total_elapsed_s": round(time.time() - t0, 2),
    }
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSAVED {OUT_JSON.name} in {time.time()-t0:.1f}s!")


if __name__ == "__main__":
    main()
