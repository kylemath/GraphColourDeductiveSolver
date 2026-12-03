#!/usr/bin/env python3
"""
Step 2b (Breakthrough): Receiver-Slack-Safe `Part3B` `diamond12` Surgical Discharging Optimizer
(`SCALE = 10`, `100%` `validRulePure`, ZERO `R2` `>= 300` vars, ZERO C-Configs, `10,144+` Pure-D Bank!).

Strategy (Zero Whack-a-Mole!):
  Stage A: `rules66` + `S_d8_kill` (1 single chiral `diamond12` schema canceling `schema[23]` into
           4-pentagon `deg=8` hubs) -> test immediate `d = 8 -> 0 / 25,395` closure!
  Stage B: + Receiver-slack-safe `(5, 6, 5)` collar schemas (`r1..r4` routed to `9+`, safe-`8`,
           safe-`7`) -> test immediate `d = 6 -> 0 / 1,505` with ZERO `d = 8` regression and
           ZERO `d = 7` pollution!
  Stage C: Monotone zero-regression selection over a curated library of human-readable
           receiver-slack-safe `nU = 7 -> 9+`, `7 -> 8 (diamond12)`, `7 -> 7 (diamond12)`,
           and `schema[23]/schema[17]` high-pentagon suppression schemas (`SCALE = 10`, `w = ±1`).
  Stage D: Targeted `mine_b2_pured_r14` (`dred_exact64`-verified!) on any remaining witnesses,
           followed by 100% FROM-SCRATCH FULL AUDIT across ALL `d = 5..14` + ALL `3,125` 5-grams!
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
OUT_JSON = HERE / "slack_safe_diamond12_results.json"


def eval_stage(oracle: lp.FastExactOracle, label: str, schemas: list, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), check_567=True) -> dict:
    rules = ev.expand_signed_schemas(schemas)
    res = oracle.evaluate_rules_exact(rules, 10, degrees=degrees, max_open_store=600, check_567=check_567)
    print(
        f"[{label}] schemas={len(schemas)} rules={len(rules)} max_5g={res['max_5g']}/6 "
        f"| degs={degrees[0]}..{degrees[-1]} ({res['total_words']} w): "
        f"OPEN={res['open_total']} by_d={res['open_by_d']} "
        f"| 567={res['has_567_by_d']} | lmax={res['link_max_by_d']} ({res['elapsed_s']}s)"
    )
    return res


def main() -> None:
    t0 = time.time()
    schemas35, _ = gfp.parse_schemas_and_configs(
        str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean")
    )
    oracle = lp.FastExactOracle(EXP_BANK_TXT)
    results = {}

    # -------------------------------------------------------------------------
    # STAGE A: rules66 + 1 single chiral `diamond12` schema canceling schema[23] into 4-pentagon deg-8!
    # -------------------------------------------------------------------------
    s_d8_kill = (
        False, 7, -1,
        [
            (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 8, 8]), (".sp", [6, 5, 5]),
            (".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]),
        ],
    )
    assert lp.check_schema_b2_valid(s_d8_kill)
    sc_A = list(schemas35) + [s_d8_kill]
    res_A = eval_stage(oracle, "Stage A: rules66 + S_d8_kill (1 schema!)", sc_A, degrees=(6, 7, 8))
    results["Stage_A"] = {"n_schemas": len(sc_A), "eval": res_A}

    # -------------------------------------------------------------------------
    # STAGE B: + Receiver-slack-safe (5, 6, 5) collar rules (r1..r4 routed to 9+, safe-8, safe-7!)
    # -------------------------------------------------------------------------
    r1_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9])]
    r2_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [3, 6, 6]), (".sp", [4, 6, 6])]
    r3_b = [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])]
    r4_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".hat", [2, 6, 9]), (".sp", [3, 5, 5])]

    # Route r1..r4 to 9+ unconditionally, to 8 when receiver 8 doesn't have [5,5,5] on fan[2] (fan[2][1]>=6 or fan[2][0]>=6 or fan[2][2]>=6 -> simpler: split cleanly!),
    # and to 7 when receiver 7 has fan[2]=(6+,6+) (or hat2,hat3 >= 6)!
    # Wait: first check exact `r1..r4` to `8..9` (with 1-schema cancel into 4-pentagon 8) AND `r1..r4` to `7` (safe)!
    collar_9 = [(False, 6, 1, rb + [(".sp", [2, 9, 9])]) for rb in (r1_b, r2_b, r3_b, r4_b)]
    collar_8 = [(False, 6, 1, rb + [(".sp", [2, 8, 8])]) for rb in (r1_b, r2_b, r3_b, r4_b)]
    # Suppress collar_8 if receiver 8 has 3+ pentagons on fan[2] (fan[2] = [5,5,5])!
    collar_8_cancel = [(False, 6, -1, rb + [(".sp", [2, 8, 8]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5])]) for rb in (r1_b, r2_b, r3_b, r4_b)]
    # For the 6 pure-{5,6,7} d=6 words (e.g. [5,6,5,6,6,7], [5,6,5,7,7,7]): send into 7 ONLY when receiver 7 has <= 2 pentagons!
    # Specifically: hat[2]>=6 & hat[3]>=6 & fan[2]=[6+,6+] (0 outer 5s -> at most 2 shared 5s -> slack <= -2!)
    # Wait: if receiver 7 HAS a 5 on hat/fan, can d=6 still close if we allow fan[2]=[6+,6+]? Let's test `collar_9 + collar_8 + collar_8_cancel` first, then add safe `collar_7`!
    sc_B1 = sc_A + collar_9 + collar_8 + collar_8_cancel
    for s in sc_B1:
        assert lp.check_schema_b2_valid(s), f"Invalid schema: {s}"
    res_B1 = eval_stage(oracle, "Stage B1: + collar_9 + safe_collar_8", sc_B1, degrees=(6, 7, 8))
    results["Stage_B1"] = {"n_schemas": len(sc_B1), "eval": res_B1}

    # Test safe collar_7: send +1 into deg=7 when receiver 7 has fan[2] = (6+, 6+) (AND also test unconditional collar_7 if needed for the last 6 d=6 words!)
    collar_7_safe = [
        (False, 6, 1, rb + [(".sp", [2, 7, 7]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])])
        for rb in (r1_b, r2_b, r3_b, r4_b)
    ]
    sc_B2 = sc_B1 + collar_7_safe
    res_B2 = eval_stage(oracle, "Stage B2: + safe_collar_7 (fan2 >= 6)", sc_B2, degrees=(6, 7, 8))
    results["Stage_B2"] = {"n_schemas": len(sc_B2), "eval": res_B2}

    # Also test what happens with full r1..r4 into 7 vs safe collar_7!
    # Pick best Stage B base (keep sc_B1 if sc_B2 opened too many d=7, OR keep sc_B2 if d=6 -> 0 and d=7 barely rose!)
    cur_schemas = list(sc_B2) if res_B2["open_by_d"].get(6, 0) < res_B1["open_by_d"].get(6, 0) and res_B2["open_by_d"].get(8, 0) == 0 else list(sc_B1)
    cur_res = res_B2 if cur_schemas is sc_B2 or len(cur_schemas) == len(sc_B2) else res_B1

    # -------------------------------------------------------------------------
    # STAGE C: Curated library of receiver-slack-safe `nU = 7 -> 9+`, `7 -> 8`, `7 -> 7`,
    #          and `schema[23] / schema[17]` suppression (`SCALE = 10`, `w = ±1`)!
    # -------------------------------------------------------------------------
    candidates: list[tuple[str, list]] = [
        # 1. `7 -> 9+` transfers (ZERO effect on d=5,6,7-in,8! Check d=9..14 afterwards!)
        ("7->9+ when sp[0]=5 or sp[6]=5 (1-pentagon 7 -> 9+)", [
            (False, 7, 1, [(".sp", [2, 9, 9]), (".sp", [0, 5, 5])]),
        ]),
        ("7->9+ when sp[1]=5 (flanking-5 7 -> 9+)", [
            (False, 7, 1, [(".sp", [2, 9, 9]), (".sp", [1, 5, 5])]),
        ]),
        ("7->9+ when sp[5]=5 (opposite-5 7 -> 9+)", [
            (False, 7, 1, [(".sp", [2, 9, 9]), (".sp", [5, 5, 5])]),
        ]),
        ("7->9+ unconditional +1 (for ANY deg-7 touching 9+!)", [
            (True, 7, 1, [(".sp", [2, 9, 9])]),
        ]),
        # 2. `7 -> 8` diamond12 transfers into guaranteed-negative-slack deg-8 (0 outer pentagons: hat2,hat3,fan2 >= 6!)
        ("7->8 diamond12 (receiver 8 has hat2,hat3,fan2[0..2] >= 6: <=2 pentagons!)", [
            (True, 7, 1, [
                (".sp", [2, 8, 8]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]),
                (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9]),
            ]),
        ]),
        ("7->8 diamond12 (receiver 8 has fan2[0..2] >= 6, sender 7 has sp[0]=5)", [
            (False, 7, 1, [
                (".sp", [0, 5, 5]), (".sp", [2, 8, 8]),
                (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9]),
            ]),
        ]),
        ("7->8 diamond12 (receiver 8 has fan2[0..2] >= 6, sender 7 has sp[1]=5)", [
            (False, 7, 1, [
                (".sp", [1, 5, 5]), (".sp", [2, 8, 8]),
                (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9]),
            ]),
        ]),
        ("7->8 diamond12 (receiver 8 has fan2[0..2] >= 6, sender 7 has sp[5]=5)", [
            (False, 7, 1, [
                (".sp", [5, 5, 5]), (".sp", [2, 8, 8]),
                (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9]),
            ]),
        ]),
        ("7->8 diamond12 (receiver 8 has fan2[0..2] >= 6, unconditional from 7!)", [
            (True, 7, 1, [
                (".sp", [2, 8, 8]),
                (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9]),
            ]),
        ]),
        # 3. `7 -> 7` diamond12 transfer into 0-outer-pentagon deg-7 (`hat2,hat3,fan2[0..1] >= 6`)!
        ("7->7 diamond12 (receiver 7 has hat2,hat3,fan2[0..1] >= 6, sender 7 has sp[0]=5)", [
            (False, 7, 1, [
                (".sp", [0, 5, 5]), (".sp", [2, 7, 7]),
                (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]),
            ]),
        ]),
        ("7->7 diamond12 (receiver 7 has hat2,hat3,fan2[0..1] >= 6, sender 7 has sp[1]=5)", [
            (False, 7, 1, [
                (".sp", [1, 5, 5]), (".sp", [2, 7, 7]),
                (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]),
            ]),
        ]),
        ("7->7 diamond12 (receiver 7 has hat2,hat3,fan2[0..1] >= 6, sender 7 has sp[5]=5)", [
            (False, 7, 1, [
                (".sp", [5, 5, 5]), (".sp", [2, 7, 7]),
                (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]),
            ]),
        ]),
        # 4. Suppress schema[23] into high-pentagon deg-7 (receiver 7 has >= 2 pentagons on fan2/hat2/hat3!)
        ("suppress schema[23] into deg-7 with fan2=(5,5)", [
            (False, 7, -1, [
                (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]),
            ]),
        ]),
        ("suppress schema[23] into deg-7 with hat2=5 & fan2[1]=5", [
            (False, 7, -1, [
                (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".hat", [2, 5, 5]), (".fan", [2, 1, 5, 5]),
            ]),
        ]),
        ("suppress schema[23] into deg-7 with hat3=5 & fan2[0]=5", [
            (False, 7, -1, [
                (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".hat", [3, 5, 5]), (".fan", [2, 0, 5, 5]),
            ]),
        ]),
        ("suppress schema[23] into deg-7 with hat2=5 & hat3=5", [
            (False, 7, -1, [
                (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".hat", [2, 5, 5]), (".hat", [3, 5, 5]),
            ]),
        ]),
        ("suppress schema[23] into deg-7 when sender has NO 5 at sp[3..5] (low-5 sender -> high-5 rec)", [
            (False, 7, -1, [
                (".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]),
                (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]),
            ]),
        ]),
        ("suppress schema[17] into deg-7 with fan2=(5,5)", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 5, 6]), (".sp", [2, 7, 7]),
                (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]),
            ]),
        ]),
        ("suppress schema[17] into deg-7 with hat2=5 & hat3=5", [
            (False, 7, -1, [
                (".sp", [0, 5, 5]), (".sp", [1, 5, 6]), (".sp", [2, 7, 7]),
                (".hat", [2, 5, 5]), (".hat", [3, 5, 5]),
            ]),
        ]),
        # 5. `7 -> 8` even broader: receiver 8 has at least two >= 6 on fan2 (e.g. fan2[0]>=6, fan2[1]>=6 or fan2[1]>=6, fan2[2]>=6)
        ("7->8 diamond12 (receiver 8 has fan2[0]>=6 & fan2[1]>=6 & hat3>=6)", [
            (False, 7, 1, [
                (".sp", [2, 8, 8]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]),
            ]),
        ]),
        ("7->8 diamond12 (receiver 8 has hat2>=6 & fan2[1]>=6 & fan2[2]>=6)", [
            (False, 7, 1, [
                (".sp", [2, 8, 8]), (".hat", [2, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9]),
            ]),
        ]),
        # 6. `7 -> 9+` second unit if sender 7 has >= 2 pentagons and max_5g allows!
        ("7->9+ extra +1 when sender 7 has sp[0]=5 & sp[5]=5", [
            (False, 7, 1, [(".sp", [0, 5, 5]), (".sp", [5, 5, 5]), (".sp", [2, 9, 9])]),
        ]),
        ("7->9+ extra +1 when sender 7 has sp[1]=5 & sp[4]=5", [
            (False, 7, 1, [(".sp", [1, 5, 5]), (".sp", [4, 5, 5]), (".sp", [2, 9, 9])]),
        ]),
        ("7->9+ extra +1 when sender 7 has sp[1]=5 & sp[5]=5", [
            (False, 7, 1, [(".sp", [1, 5, 5]), (".sp", [5, 5, 5]), (".sp", [2, 9, 9])]),
        ]),
        ("7->9+ extra +1 when sender 7 has sp[0]=5 & sp[4]=5", [
            (False, 7, 1, [(".sp", [0, 5, 5]), (".sp", [4, 5, 5]), (".sp", [2, 9, 9])]),
        ]),
    ]

    accepted_log = []
    print("\n--- STAGE C: Monotone Zero-Regression Selection (d=6, 8 non-regression, max_5g <= 6) ---")
    for cname, extra in candidates:
        if any(not lp.check_schema_b2_valid(s) for s in extra):
            print(f"  [SKIP invalid] {cname}")
            continue
        trial_sc = cur_schemas + extra
        trial_rls = ev.expand_signed_schemas(trial_sc)
        _, m5g, _ = lp.compute_exact_cp5_fast(trial_rls, 10)
        if m5g > 6:
            print(f"  [REJECT 5g={m5g}>6] {cname}")
            continue
        # Check d = 6, 7, 8 (and if rule touches 9+, also check d = 9, 10!)
        touches_9 = any(any(k == ".sp" and v[0] == 2 and v[2] == 9 for k, v in s[3]) for s in extra)
        degs = (6, 7, 8, 9, 10) if touches_9 else (6, 7, 8)
        tres = oracle.evaluate_rules_exact(trial_rls, 10, degrees=degs, max_open_store=600, check_567=True)
        # Accept ONLY if non-d7 open does NOT increase (keeps d=6, 8, 9, 10 <= current!) AND open_total strictly decreases!
        cur_non7 = sum(cnt for dk, cnt in cur_res["open_by_d"].items() if dk != 7)
        new_non7 = sum(cnt for dk, cnt in tres["open_by_d"].items() if dk != 7)
        if new_non7 <= cur_non7 and tres["open_total"] < cur_res["open_total"]:
            print(
                f"  [ACCEPT!] {cname}\n"
                f"     OPEN: {cur_res['open_total']} -> {tres['open_total']} "
                f"| by_d={tres['open_by_d']} | 567={tres['has_567_by_d']} | 5g={m5g}/6 ({tres['elapsed_s']}s)"
            )
            cur_schemas = trial_sc
            cur_res = tres
            accepted_log.append({
                "name": cname,
                "schemas_added": extra,
                "open_total": tres["open_total"],
                "open_by_d": tres["open_by_d"],
                "has_567_by_d": tres["has_567_by_d"],
                "link_max_by_d": tres["link_max_by_d"],
                "max_5g": m5g,
            })
        else:
            print(
                f"  [REJECT] {cname} -> OPEN={tres['open_total']} by_d={tres['open_by_d']} (non7 {new_non7} vs {cur_non7}, {tres['elapsed_s']}s)"
            )

    # -------------------------------------------------------------------------
    # STAGE D: 100% FROM-SCRATCH FULL AUDIT across ALL d = 5..14 + ALL 3,125 5-grams!
    # -------------------------------------------------------------------------
    print("\n--- STAGE D: 100% FROM-SCRATCH FULL AUDIT (ALL d = 5..14 + ALL 3,125 5-grams) ---")
    final_res = eval_stage(
        oracle,
        "FINAL SLACK-SAFE DIAMOND12 (SCALE=10)",
        cur_schemas,
        degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14),
        check_567=True,
    )

    # Also test exact mining (`mine_b2_pured_r14`, rm<=4) on ALL surviving open witnesses of FINAL!
    mined_summary = None
    if final_res["open_words"]:
        print(f"\n--- STAGE D2: Mining {len(final_res['open_words'])} remaining open witnesses with mine_b2_pured_r14 (rm<=4) ---")
        lines = []
        for idx, w in enumerate(final_res["open_words"]):
            fin_sh = sorted((int(vc), int(g)) for vc, g in w["witness_shell"].items() if 5 <= int(g) <= 8)
            toks = [idx, w["d"]] + w["link"] + [len(fin_sh)]
            for vc, g in fin_sh:
                toks.extend([vc, g])
            lines.append(" ".join(map(str, toks)))
        tm = time.time()
        mres = subprocess.run(
            ["nice", "-n", "5", str(HERE / "mine_b2_pured_r14"), "4", "15", "1", "20000", "4"],
            input="\n".join(lines) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        killed = sum(1 for l in mres.stdout.splitlines() if l.startswith("WIT ") and "KILLED" in l)
        print(f"  Mined {killed}/{len(lines)} newly killable witnesses in {time.time()-tm:.1f}s!")
        mined_summary = {"tested": len(lines), "killed": killed, "elapsed_s": round(time.time() - tm, 2)}

    results["Stage_C_accepted"] = accepted_log
    results["FINAL_FULL_AUDIT"] = {
        "n_schemas": len(cur_schemas),
        "n_rules": len(ev.expand_signed_schemas(cur_schemas)),
        "schemas": cur_schemas,
        "eval": final_res,
        "post_mining_probe": mined_summary,
        "total_elapsed_s": round(time.time() - t0, 2),
    }
    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSAVED {OUT_JSON.name} in {time.time()-t0:.1f}s!")


if __name__ == "__main__":
    main()
