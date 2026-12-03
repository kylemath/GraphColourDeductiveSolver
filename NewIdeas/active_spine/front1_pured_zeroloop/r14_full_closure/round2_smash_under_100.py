#!/usr/bin/env python3
"""
Step 2d (Round 2 Surgical Strike): Push Contraction-Free (`0` C-Configs, `SCALE = 10`, `0` R2 vars)
`d = 7` Open Frontier BELOW `100` (from `170`!) While Keeping ALL `9 / 10` Other Degrees
(`d = 5, 6, 8, 9, 10, 11, 12, 13, 14`) + `d >= 15` (`max_5g <= 6/6`) at LITERALLY `0` OPEN WORDS!

Four surgical moves on top of our `[checked]` `46`-schema (`87`-rule) baseline (`10,196` bank):
  1. Exact `r3` redirect pair (`-1` on `r3 -> 7` when `sp[3]>=8` PAIRED with `+1` on rotated `r3 -> 8..9`):
     exact `0` net change on `d = 6`, expected `-30..39` on `d = 7`!
  2. Re-test the two `1`-word-short `7 -> 9+` rules from Phase C with `rm <= 5` on the final `1` `d = 9` word
     (and targeted `[5, 5, 6, 5, *, *, 9]` rules avoiding `5-5-7-5-5`).
  3. Un-dodgeable `7 -> 8` rules (`sp[1]>=6 & sp[3]>=6`, `sp[1]>=7 & sp[3]=5`, `sp[1]=6 & sp[3]=5 & sp[4]>=6`)
     paired with `-1` cancel into `4`-pentagon `8`s + live `mine_b2_pured_r14` on any opened `d = 8` words!
  4. Final iterative `d = 7` mining + 100% FROM-SCRATCH FULL AUDIT across ALL `d = 5..14` + ALL `3,125` 5-grams!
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
import fast_crush_d7_and_mine as fc  # noqa: E402

BANK_V2_TXT = HERE / "unified_pured_r14_bank_v2.txt"
BANK_V3_TXT = HERE / "unified_pured_r14_bank_v3.txt"
ADDITIONS_V3_JSON = HERE / "mined_pured_r14_additions_v3.json"
OUT_JSON = HERE / "round2_smash_under_100_results.json"


def load_bank_v2() -> tuple[list[dict], set]:
    base = json.load(open(HERE / "unified_pured_r14_bank.json", encoding="utf-8"))["configs"]
    a1 = json.load(open(HERE / "mined_pured_r14_additions.json", encoding="utf-8"))["configs"]
    a2 = json.load(open(HERE / "mined_pured_r14_additions_v2.json", encoding="utf-8"))["configs"]
    configs = list(base) + list(a1) + list(a2)
    seen = set()
    for c in configs:
        rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
        c["rot"] = rot
        seen.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
    return configs, seen


def main() -> None:
    t0 = time.time()
    configs, seen_sigs = load_bank_v2()
    new_v3: list[dict] = []
    alive_rm4: set = set()
    alive_rm5: set = set()
    rtm.write_bank_txt(configs, BANK_V3_TXT)
    oracle = lp.FastExactOracle(BANK_V3_TXT)

    prev = json.load(open(HERE / "fast_crush_d7_results.json", encoding="utf-8"))
    # Reconstruct exact tuples for final_schemas (JSON saved lists)
    def to_schema_tuple(sc):
        return (bool(sc[0]), int(sc[1]), int(sc[2]), [(str(k), [int(x) for x in v]) for k, v in sc[3]])

    cur_sc = [to_schema_tuple(s) for s in prev["final_schemas"]]
    cur_rls = ev.expand_signed_schemas(cur_sc)
    cur_d7_cnt = int(prev["final_full_audit"]["open_by_d"]["7"])
    print(f"[START Round 2] bank={len(configs)} schemas={len(cur_sc)} rules={len(cur_rls)} d=7 OPEN={cur_d7_cnt} (all other degs = 0!)")

    accepted = []

    def try_move(cname: str, extra: list, affected_degs: tuple[int, ...], allow_mine_other: int = 25) -> None:
        nonlocal cur_sc, cur_d7_cnt, oracle
        if any(not lp.check_schema_b2_valid(s) for s in extra):
            print(f"  [SKIP invalid] {cname}")
            return
        trial_sc = cur_sc + extra
        trial_rls = ev.expand_signed_schemas(trial_sc)
        _, m5g, _ = lp.compute_exact_cp5_fast(trial_rls, 10)
        if m5g > 6:
            print(f"  [REJECT 5g={m5g}>6] {cname}")
            return
        tres = oracle.evaluate_rules_exact(trial_rls, 10, degrees=affected_degs, max_open_store=600, check_567=True)
        other_open = [w for w in tres["open_words"] if w["d"] != 7]
        n_other = sum(cnt for dk, cnt in tres["open_by_d"].items() if dk != 7)
        new_d7 = tres["open_by_d"].get(7, 0)

        if new_d7 < cur_d7_cnt and 0 < n_other <= allow_mine_other:
            print(f"  [LIVE MINE {n_other} other-deg words { {k:v for k,v in tres['open_by_d'].items() if k!=7} } for '{cname}' (d7: {cur_d7_cnt}->{new_d7})...]")
            other_degs = tuple(sorted({w["d"] for w in other_open}))
            cur_other_words = other_open
            for mr, max_rm in [(1, 4), (2, 4), (3, 4), (4, 5)]:
                ac = alive_rm4 if max_rm == 4 else alive_rm5
                nk, vnew = fc.mine_witnesses_once(cur_other_words, seen_sigs, ac, f"R2_LIVE_{mr}", max_rm=max_rm)
                if not vnew:
                    if max_rm == 4:
                        continue
                    break
                configs.extend(vnew)
                new_v3.extend(vnew)
                rtm.write_bank_txt(configs, BANK_V3_TXT)
                oracle = lp.FastExactOracle(BANK_V3_TXT)
                chk = oracle.evaluate_rules_exact(trial_rls, 10, degrees=other_degs, max_open_store=600)
                n_other = chk["open_total"]
                cur_other_words = chk["open_words"]
                print(f"    mine r{mr} (rm<={max_rm}): +{len(vnew)} cfgs -> other_degs {other_degs} open={n_other}")
                if n_other == 0:
                    break
            if n_other == 0:
                tres = oracle.evaluate_rules_exact(trial_rls, 10, degrees=affected_degs, max_open_store=600, check_567=True)
                new_d7 = tres["open_by_d"].get(7, 0)

        if n_other == 0 and new_d7 < cur_d7_cnt:
            print(
                f"  [ACCEPT!] {cname}\n"
                f"     d=7: {cur_d7_cnt} -> {new_d7} (other=0) | 567={tres['has_567_by_d']} | lmax={tres['link_max_by_d']} | 5g={m5g}/6 ({tres['elapsed_s']}s)"
            )
            cur_sc = trial_sc
            cur_d7_cnt = new_d7
            accepted.append({
                "name": cname, "schemas_added": extra, "d7_open": new_d7,
                "has_567": tres["has_567_by_d"], "lmax": tres["link_max_by_d"], "max_5g": m5g,
            })
        else:
            print(f"  [REJECT] {cname} -> d7={new_d7} (vs {cur_d7_cnt}), other={n_other} by_d={tres['open_by_d']} ({tres['elapsed_s']}s)")

    # -------------------------------------------------------------------------
    # MOVE 1: Exact `r3` Redirect (`-1` on `r3 -> 7` when `sp[3]>=8`, `+1` on rotated `r3 -> 8..9`)!
    # -------------------------------------------------------------------------
    print("\n=== MOVE 1: Exact `r3` Redirect (0 net change on d=6, kills r3 d=7 pollution!) ===")
    r3_cancel_7 = (False, 6, -1, [
        (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]),
        (".sp", [3, 8, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]),
    ])
    # Exact 1-step rotation of r3 sending to sp[3] (now at j=2!)
    r3_redir_89 = (False, 6, 1, [
        (".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 7, 7]),
        (".sp", [2, 8, 9]), (".sp", [3, 5, 5]), (".sp", [4, 6, 6]),
    ])
    # Try redirect to 9+ first (only sp[3]=9!), then full 8..9!
    r3_cancel_7_9 = (False, 6, -1, [
        (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]),
        (".sp", [3, 9, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]),
    ])
    r3_redir_9 = (False, 6, 1, [
        (".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 7, 7]),
        (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 6, 6]),
    ])
    r3_cancel_7_8 = (False, 6, -1, [
        (".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]),
        (".sp", [3, 8, 8]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]),
    ])
    r3_redir_8 = (False, 6, 1, [
        (".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 7, 7]),
        (".sp", [2, 8, 8]), (".sp", [3, 5, 5]), (".sp", [4, 6, 6]),
    ])
    try_move("r3 redirect 7 -> 9+ (when sp[3]=9)", [r3_cancel_7_9, r3_redir_9], (6, 7, 9, 10, 11, 12, 13, 14), allow_mine_other=20)
    try_move("r3 redirect 7 -> 8 (when sp[3]=8)", [r3_cancel_7_8, r3_redir_8], (6, 7, 8), allow_mine_other=20)

    # Also test `r3 -> 8` suppressed on 4-pentagon deg-8 if r3_redir_8 opened any d=8!
    r3_redir_8_safe = [
        r3_cancel_7_8,
        r3_redir_8,
        (False, 6, -1, [
            (".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 7, 7]),
            (".sp", [2, 8, 8]), (".sp", [3, 5, 5]), (".sp", [4, 6, 6]),
            (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]),
        ]),
    ]
    if not any("r3 redirect 7 -> 8" in a["name"] for a in accepted):
        try_move("r3 redirect 7 -> 8 (cancel 4-pentagon 8)", r3_redir_8_safe, (6, 7, 8), allow_mine_other=20)

    # -------------------------------------------------------------------------
    # MOVE 2: Un-dodgeable `7 -> 8` (`sp[1]>=6 & sp[3]>=6`, `sp[1]>=7 & sp[3]=5`, `sp[1]=6 & sp[3]=5`)
    #         paired with high-pentagon deg-8 `-1` suppression + live `d=8` mining!
    # -------------------------------------------------------------------------
    print("\n=== MOVE 2: Un-dodgeable `7 -> 8` (NO fan2>=6 on +1; -1 cancel on 3-fan-5 deg-8!) ===")
    # 2a. `7 -> 8` achiral when sp[1]>=6 & sp[3]>=6 (with -1 cancel on fan2=(5,5,5) or (5,5,*)!)
    s78_a = (True, 7, 1, [(".sp", [1, 6, 9]), (".sp", [2, 8, 8]), (".sp", [3, 6, 9])])
    s78_a_c1 = (True, 7, -1, [(".sp", [1, 6, 9]), (".sp", [2, 8, 8]), (".sp", [3, 6, 9]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5])])
    s78_a_c2 = (False, 7, -1, [(".sp", [1, 6, 9]), (".sp", [2, 8, 8]), (".sp", [3, 6, 9]), (".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])])
    try_move("7->8 achiral (sp1>=6,sp3>=6) + cancel 3-5 fan2", [s78_a, s78_a_c1], (7, 8), allow_mine_other=25)
    if not any("7->8 achiral (sp1>=6,sp3>=6)" in a["name"] for a in accepted):
        try_move("7->8 achiral (sp1>=6,sp3>=6) + cancel 3-5 fan2/hat", [s78_a, s78_a_c1, s78_a_c2], (7, 8), allow_mine_other=25)
    # Stricter sender `7->8` achiral (sender 7 has >= 2 pentagons, e.g., sp[0]=5 or sp[5]=5!)
    if not any("7->8 achiral (sp1>=6,sp3>=6)" in a["name"] for a in accepted):
        s78_a2 = (False, 7, 1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 9]), (".sp", [2, 8, 8]), (".sp", [3, 6, 9]), (".sp", [5, 5, 5])])
        s78_a2_c = (False, 7, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 9]), (".sp", [2, 8, 8]), (".sp", [3, 6, 9]), (".sp", [5, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5])])
        try_move("7->8 chiral (sp0=5,sp5=5,sp1>=6,sp3>=6) + cancel fan2=(5,5,5)", [s78_a2, s78_a2_c], (7, 8), allow_mine_other=25)

    # 2b. `7 -> 8` chiral when sp[1]>=7 & sp[3]=5 + cancel fan2=(5,5,5)
    s78_b = (False, 7, 1, [(".sp", [1, 7, 9]), (".sp", [2, 8, 8]), (".sp", [3, 5, 5])])
    s78_b_c = (False, 7, -1, [(".sp", [1, 7, 9]), (".sp", [2, 8, 8]), (".sp", [3, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5])])
    try_move("7->8 chiral (sp1>=7,sp3=5) + cancel fan2=(5,5,5)", [s78_b, s78_b_c], (7, 8), allow_mine_other=25)

    # 2c. `7 -> 8` chiral when sp[1]=6 & sp[3]=5 & sp[4]=5 & sp[5]=6 & sp[6]=5 (EXACT `[5,5,6,5,6,*,8]` killer!)
    s78_c = (False, 7, 1, [(".sp", [1, 6, 6]), (".sp", [2, 8, 8]), (".sp", [3, 5, 5]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]), (".sp", [6, 5, 5])])
    s78_c_c = (False, 7, -1, [(".sp", [1, 6, 6]), (".sp", [2, 8, 8]), (".sp", [3, 5, 5]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]), (".sp", [6, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5])])
    try_move("7->8 targeted [5,5,6,5,6,6,8] + cancel fan2=(5,5,5)", [s78_c, s78_c_c], (7, 8), allow_mine_other=25)

    s78_d = (False, 7, 1, [(".sp", [0, 6, 7]), (".sp", [1, 6, 6]), (".sp", [2, 8, 8]), (".sp", [3, 5, 5]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]), (".sp", [6, 5, 5])])
    s78_d_c = (False, 7, -1, [(".sp", [0, 6, 7]), (".sp", [1, 6, 6]), (".sp", [2, 8, 8]), (".sp", [3, 5, 5]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]), (".sp", [6, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5])])
    if not any("7->8 targeted [5,5,6,5,6,6,8]" in a["name"] for a in accepted):
        try_move("7->8 targeted [5,5,6,5,6,6..7,8] + cancel fan2=(5,5,5)", [s78_d, s78_d_c], (7, 8), allow_mine_other=25)

    # -------------------------------------------------------------------------
    # MOVE 3: Finish the `1`-word-short `7 -> 9+` rules (now with `rm<=5` + targeted `[5,5,6,5,*,*,9]`!)
    # -------------------------------------------------------------------------
    print("\n=== MOVE 3: Targeted `7 -> 9+` with `rm<=5` Live Mining ===")
    for cname, extra in [
        ("7->9+ targeted [5,5,6,5,*,*,9] (sp1=6,sp3=5,sp4=5,sp5=6,sp6=5)", [
            (False, 7, 1, [(".sp", [1, 6, 6]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]), (".sp", [6, 5, 5])]),
        ]),
        ("7->9+ targeted [5,5,6,5,7..9,5,9] (sp1=5,sp3=5,sp4=5,sp5=6,sp6=5)", [
            (False, 7, 1, [(".sp", [0, 7, 9]), (".sp", [1, 5, 5]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]), (".sp", [6, 5, 5])]),
        ]),
        ("7->9+ chiral when sp[1]=6 & sp[3]=5 & sp[4]>=6 (retry with rm<=5!)", [
            (False, 7, 1, [(".sp", [1, 6, 6]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9])]),
        ]),
        ("7->9+ achiral when sp[1]=5 & sp[3]=5 & sp[0]>=6 & sp[4]>=6 (retry with rm<=5!)", [
            (True, 7, 1, [(".sp", [0, 6, 9]), (".sp", [1, 5, 5]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9])]),
        ]),
    ]:
        try_move(cname, extra, (7, 9, 10, 11, 12, 13, 14), allow_mine_other=20)

    # -------------------------------------------------------------------------
    # MOVE 4: Iterative `d = 7` Mining + Final 100% From-Scratch Full Audit (`d = 5..14` + 3,125 5-grams)!
    # -------------------------------------------------------------------------
    print("\n=== MOVE 4: Iterative Exact Mining on Remaining d = 7 Witnesses ===")
    cur_rls = ev.expand_signed_schemas(cur_sc)
    cur_d7_res = oracle.evaluate_rules_exact(cur_rls, 10, degrees=(7,), max_open_store=600, check_567=True)
    mining_rounds = []
    for rnd in range(1, 4):
        tm = time.time()
        nk, vnew = fc.mine_witnesses_once(cur_d7_res["open_words"], seen_sigs, alive_rm4, f"R2_D7_R{rnd}", max_rm=4)
        print(f"  [Mine d=7 Round {rnd}] killed={nk}/{len(cur_d7_res['open_words'])} -> +{len(vnew)} verified r<=14 Pure-D ({time.time()-tm:.1f}s)")
        if not vnew:
            mining_rounds.append({"round": rnd, "killed": nk, "new_configs": 0, "d7_open": cur_d7_res["open_total"]})
            break
        configs.extend(vnew)
        new_v3.extend(vnew)
        rtm.write_bank_txt(configs, BANK_V3_TXT)
        oracle = lp.FastExactOracle(BANK_V3_TXT)
        cur_d7_res = oracle.evaluate_rules_exact(cur_rls, 10, degrees=(7,), max_open_store=600, check_567=True)
        print(f"    -> After Round {rnd} (bank={len(configs)}): d=7 OPEN={cur_d7_res['open_total']} | 567={cur_d7_res['has_567_by_d']} | lmax={cur_d7_res['link_max_by_d']}")
        mining_rounds.append({
            "round": rnd, "killed": nk, "new_configs": len(vnew), "bank_size": len(configs),
            "d7_open": cur_d7_res["open_total"], "has_567": cur_d7_res["has_567_by_d"], "lmax": cur_d7_res["link_max_by_d"],
        })

    ADDITIONS_V3_JSON.write_text(json.dumps({
        "prev_bank_size": len(configs) - len(new_v3),
        "new_mined_v3": len(new_v3),
        "total_bank_v3": len(configs),
        "configs": new_v3,
    }, indent=2), encoding="utf-8")

    print(f"\n=== FINAL 100% FROM-SCRATCH FULL AUDIT (bank={len(configs)}, schemas={len(cur_sc)}, rules={len(cur_rls)}) ===")
    fresh_oracle = lp.FastExactOracle(BANK_V3_TXT)
    final_full = fresh_oracle.evaluate_rules_exact(
        cur_rls, 10, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
    )
    print(
        f"[ROUND 2 FINAL FULL AUDIT] bank={len(configs)} (+{len(new_v3)} v3) | schemas={len(cur_sc)} rules={len(cur_rls)} "
        f"| max_5g={final_full['max_5g']}/6 | ALL d=5..14 ({final_full['total_words']} w): "
        f"OPEN={final_full['open_total']} by_d={final_full['open_by_d']} "
        f"| 567={final_full['has_567_by_d']} | lmax={final_full['link_max_by_d']} ({final_full['elapsed_s']}s)"
    )

    OUT_JSON.write_text(json.dumps({
        "total_elapsed_s": round(time.time() - t0, 2),
        "bank_size": len(configs),
        "new_mined_v3": len(new_v3),
        "accepted_rules": accepted,
        "mining_rounds": mining_rounds,
        "final_schemas": cur_sc,
        "final_n_schemas": len(cur_sc),
        "final_n_rules": len(cur_rls),
        "final_full_audit": final_full,
    }, indent=2), encoding="utf-8")
    print(f"\nSAVED {OUT_JSON.name} in {time.time()-t0:.1f}s!")


if __name__ == "__main__":
    main()
