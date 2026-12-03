#!/usr/bin/env python3
"""
Step 2c (Fast Degree-Scoped Exact Engine): Crush `d = 7` While Maintaining `100.00%` Closure
Across ALL `9 / 10` Other Degrees (`d = 5, 6, 8, 9, 10, 11, 12, 13, 14` = `0` OPEN) + `d >= 15` (`max_5g <= 6/6`)!

Speed + Rigor Architecture:
  - Starts from `[checked]` Milestone 1 (`rules_74 + S_d8_kill`, `40` schemas, `76` rules, `SCALE = 10`,
    `0` C-configs, `0` R2 vars: ALREADY verified `0` open on `d = 5, 6, 8, 9..14, >= 15`, `266` open on `d = 7`!).
  - Evaluates ONLY the mathematically affected degrees for each rule family:
      * `6 -> 7` rules: `(6, 7)` (~4s!)
      * `7 -> 7` rules: `(7,)` (~3s!)
      * `7 -> 9+` rules: `(7, 9, 10, 11, 12, 13, 14)` (with LIVE `mine_b2_pured_r14` + `dred_exact64` on any
        opened `d >= 9` witnesses — accepts ONLY if ALL `d >= 9` return to `0` open!)
      * `7 -> 8` rules: `(7, 8)` (with LIVE mining if `<= 15` `d = 8` words open — accepts ONLY if `d = 8` returns to `0`!)
  - Runs iterative `mine_b2_pured_r14` (`rm <= 4`, `4` threads, 100% independent `dred_exact64` verification)
    on all remaining `d = 7` witnesses after the rule upgrades.
  - Concludes with a 100% FROM-SCRATCH, UN-CACHED FULL AUDIT across ALL `d = 5..14` + ALL `3,125` 5-grams!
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
BANK_V2_TXT = HERE / "unified_pured_r14_bank_v2.txt"
ADDITIONS_V2_JSON = HERE / "mined_pured_r14_additions_v2.json"
OUT_JSON = HERE / "fast_crush_d7_results.json"


def load_bank_v1() -> tuple[list[dict], set]:
    base = json.load(open(HERE / "unified_pured_r14_bank.json", encoding="utf-8"))["configs"]
    adds = json.load(open(HERE / "mined_pured_r14_additions.json", encoding="utf-8"))["configs"]
    configs = list(base) + list(adds)
    seen = set()
    for c in configs:
        rot = [[(bool(ir), int(v)) for ir, v in row] for row in c["rot"]]
        c["rot"] = rot
        seen.add(hv.canonical_planar_cfg_sig(c["r"], c["m"], rot))
    return configs, seen


def mine_witnesses_once(
    open_words: list[dict],
    seen_sigs: set,
    alive_cache: set,
    tag: str,
    max_rm: int = 4,
) -> tuple[int, list[dict]]:
    wits = []
    wkeys = []
    seen_batch = set()
    for w in open_words:
        fin_sh = tuple(sorted((int(vc), int(g)) for vc, g in w["witness_shell"].items() if 5 <= int(g) <= 8))
        wk = (w["d"], tuple(w["link"]), fin_sh)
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
        ["nice", "-n", "5", str(HERE / "mine_b2_pured_r14"), "4", "15", "1", "25000", str(max_rm)],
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


def main() -> None:
    t0 = time.time()
    configs, seen_sigs = load_bank_v1()
    new_v2: list[dict] = []
    alive_cache: set = set()
    rtm.write_bank_txt(configs, BANK_V2_TXT)
    oracle = lp.FastExactOracle(BANK_V2_TXT)

    schemas35, _ = gfp.parse_schemas_and_configs(
        str(REPO / "FourColor" / "Discharging" / "DischargingData633.lean")
    )
    r1_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9])]
    r2_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".sp", [3, 6, 6]), (".sp", [4, 6, 6])]
    r3_b = [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])]
    r4_b = [(".sp", [5, 5, 5]), (".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".hat", [1, 6, 9]), (".hat", [2, 6, 9]), (".sp", [3, 5, 5])]

    r1 = (False, 6, 1, r1_b + [(".sp", [2, 7, 9]), (".sp", [3, 5, 9])])
    r2 = (False, 6, 1, r2_b + [(".sp", [2, 7, 9])])
    r3 = (False, 6, 1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 9]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])])
    r4 = (False, 6, 1, r4_b + [(".sp", [2, 7, 9])])
    s_d8_kill = (
        False, 7, -1,
        [
            (".sp", [0, 5, 6]), (".sp", [1, 5, 6]), (".sp", [2, 8, 8]), (".sp", [6, 5, 5]),
            (".hat", [2, 5, 5]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5]), (".fan", [2, 2, 5, 5]),
        ],
    )

    cur_sc = list(schemas35) + [r1, r2, r3, r4, s_d8_kill]
    cur_rls = ev.expand_signed_schemas(cur_sc)
    base_d7 = oracle.evaluate_rules_exact(cur_rls, 10, degrees=(6, 7), max_open_store=600, check_567=True)
    cur_d7_cnt = base_d7["open_by_d"].get(7, 0)
    print(f"[START Milestone 1 (40 sch)] d=6,7 OPEN={base_d7['open_by_d']} | 567={base_d7['has_567_by_d']} | lmax={base_d7['link_max_by_d']} ({base_d7['elapsed_s']}s)")
    assert base_d7["open_by_d"].get(6, 0) == 0 and cur_d7_cnt == 266

    accepted = []

    def try_candidate(cname: str, extra: list, affected_degs: tuple[int, ...], allow_mine_other: int = 0) -> None:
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

        # If d=7 improves AND 0 < n_other <= allow_mine_other, try live mining to kill the opened d!=7 words!
        if new_d7 < cur_d7_cnt and 0 < n_other <= allow_mine_other:
            print(f"  [LIVE MINE {n_other} other-deg words for '{cname}' (d7: {cur_d7_cnt}->{new_d7})...]")
            other_degs = tuple(sorted({w["d"] for w in other_open}))
            cur_other_words = other_open
            for mr in range(1, 4):
                nk, vnew = mine_witnesses_once(cur_other_words, seen_sigs, alive_cache, f"LIVE_{mr}", max_rm=4)
                if not vnew:
                    break
                configs.extend(vnew)
                new_v2.extend(vnew)
                rtm.write_bank_txt(configs, BANK_V2_TXT)
                oracle = lp.FastExactOracle(BANK_V2_TXT)
                chk = oracle.evaluate_rules_exact(trial_rls, 10, degrees=other_degs, max_open_store=600)
                n_other = chk["open_total"]
                cur_other_words = chk["open_words"]
                print(f"    mine r{mr}: +{len(vnew)} cfgs -> other_degs {other_degs} open={n_other}")
                if n_other == 0:
                    break
            if n_other == 0:
                # Re-eval d=7 with expanded bank too!
                tres = oracle.evaluate_rules_exact(trial_rls, 10, degrees=affected_degs, max_open_store=600, check_567=True)
                new_d7 = tres["open_by_d"].get(7, 0)

        if n_other == 0 and new_d7 < cur_d7_cnt:
            print(
                f"  [ACCEPT!] {cname}\n"
                f"     d=7: {cur_d7_cnt} -> {new_d7} (other={n_other}) | 567={tres['has_567_by_d']} | lmax={tres['link_max_by_d']} ({tres['elapsed_s']}s)"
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
    # PHASE A: Ultra-fast (4s each!) `6 -> 7` r1..r4 pollution cleanup!
    # -------------------------------------------------------------------------
    print("\n=== PHASE A: Pollution-Free r1..r4 Cleanup (`6 -> 7`, ~4s/cand) ===")
    for cname, extra in [
        ("cancel r1->7 when sp[3]>=8 & sp[4]>=8 (collar has TWO 8/9+ nbrs!)", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 8, 9]), (".sp", [4, 8, 9])]),
        ]),
        ("cancel r1->7 when sp[3]>=8 (collar has 8/9+ at sp[3])", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 8, 9])]),
        ]),
        ("cancel r1->7 when sp[4]>=8 (collar has 8/9+ at sp[4])", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [4, 8, 9])]),
        ]),
        ("cancel r1->7 when sp[3]=6 & sp[4]>=8", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 6, 6]), (".sp", [4, 8, 9])]),
        ]),
        ("cancel r1->7 when sp[3]=7 & sp[4]>=8", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 7, 7]), (".sp", [4, 8, 9])]),
        ]),
        ("cancel r1->7 when sp[3]>=8 & sp[4]=6", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 8, 9]), (".sp", [4, 6, 6])]),
        ]),
        ("cancel r1->7 when sp[3]>=8 & sp[4]=7", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 8, 9]), (".sp", [4, 7, 7])]),
        ]),
        ("cancel r1->7 when sp[3]=5 & sp[4]>=8", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".sp", [3, 5, 5]), (".sp", [4, 8, 9])]),
        ]),
        ("cancel r3->7 when sp[3]>=8", [
            (False, 6, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 8, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6])]),
        ]),
        ("cancel r4->7 when sp[4]>=8", [
            (False, 6, -1, r4_b + [(".sp", [2, 7, 7]), (".sp", [4, 8, 9])]),
        ]),
        ("cancel r1->7 when deg-7 receiver has fan2=(5,5) (diamond12)", [
            (False, 6, -1, r1_b + [(".sp", [2, 7, 7]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])]),
        ]),
        ("cancel r3->7 when deg-7 receiver has fan2=(5,5) (diamond12)", [
            (False, 6, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 6]), (".fan", [2, 0, 5, 5]), (".fan", [2, 1, 5, 5])]),
        ]),
    ]:
        try_candidate(cname, extra, affected_degs=(6, 7))

    # -------------------------------------------------------------------------
    # PHASE B: Ultra-fast (3s each!) Sender-Slack-Safe `7 -> 7` Cancellations!
    # -------------------------------------------------------------------------
    print("\n=== PHASE B: Sender-Slack-Safe `schema[23]`/`schema[17]` `7 -> 7` Cancellations (~3s/cand) ===")
    for cname, extra in [
        ("cancel schema[23]->7 on 1-pentagon sender (sp0=6,sp1=6,sp3..5>=6,sp6=5)", [
            (False, 7, -1, [(".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]), (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9])]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender A (sp0=5,sp1=6,sp3..5>=6,sp6=5)", [
            (False, 7, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]), (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9])]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender B (sp0=6,sp1=5,sp3..5>=6,sp6=5)", [
            (False, 7, -1, [(".sp", [0, 6, 6]), (".sp", [1, 5, 5]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]), (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9])]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender C (sp0=6,sp1=6,sp3=5,sp4..5>=6,sp6=5)", [
            (False, 7, -1, [(".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9])]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender D (sp0=6,sp1=6,sp3>=6,sp4=5,sp5>=6,sp6=5)", [
            (False, 7, -1, [(".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 9])]),
        ]),
        ("cancel schema[23]->7 on 2-pentagon sender E (sp0=6,sp1=6,sp3..4>=6,sp5=5,sp6=5)", [
            (False, 7, -1, [(".sp", [0, 6, 6]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [6, 5, 5]), (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 5, 5])]),
        ]),
        ("cancel schema[17]->7 on 1-pentagon sender (sp0=5,sp1=6,sp3..6>=6)", [
            (False, 7, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]), (".sp", [6, 6, 9])]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender A (sp0=5,sp1=5,sp3..6>=6)", [
            (False, 7, -1, [(".sp", [0, 5, 5]), (".sp", [1, 5, 5]), (".sp", [2, 7, 7]), (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]), (".sp", [6, 6, 9])]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender B (sp0=5,sp1=6,sp3=5,sp4..6>=6)", [
            (False, 7, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]), (".sp", [6, 6, 9])]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender C (sp0=5,sp1=6,sp3>=6,sp4=5,sp5..6>=6)", [
            (False, 7, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 6, 9]), (".sp", [4, 5, 5]), (".sp", [5, 6, 9]), (".sp", [6, 6, 9])]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender D (sp0=5,sp1=6,sp3..4>=6,sp5=5,sp6>=6)", [
            (False, 7, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 5, 5]), (".sp", [6, 6, 9])]),
        ]),
        ("cancel schema[17]->7 on 2-pentagon sender E (sp0=5,sp1=6,sp3..5>=6,sp6=5)", [
            (False, 7, -1, [(".sp", [0, 5, 5]), (".sp", [1, 6, 6]), (".sp", [2, 7, 7]), (".sp", [3, 6, 9]), (".sp", [4, 6, 9]), (".sp", [5, 6, 9]), (".sp", [6, 5, 5])]),
        ]),
        ("7->7 diamond12 ZERO-pentagon deg-7 receiver (sp1,sp3,hat2,hat3,fan2 >= 6)", [
            (True, 7, 1, [(".sp", [1, 6, 9]), (".sp", [2, 7, 7]), (".sp", [3, 6, 9]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9])]),
        ]),
    ]:
        try_candidate(cname, extra, affected_degs=(7,))

    # -------------------------------------------------------------------------
    # PHASE C: Safe `7 -> 9+` WITH Live Mining of Opened `d >= 9` Words!
    # -------------------------------------------------------------------------
    print("\n=== PHASE C: Safe `7 -> 9+` (ONLY checks d=7, 9..14 + live mines any <=20 opened d>=9 words!) ===")
    for cname, extra in [
        ("7->9+ achiral when sp[1]>=6 & sp[3]>=6", [
            (True, 7, 1, [(".sp", [1, 6, 9]), (".sp", [2, 9, 9]), (".sp", [3, 6, 9])]),
        ]),
        ("7->9+ chiral when sp[1]>=7 & sp[3]=5", [
            (False, 7, 1, [(".sp", [1, 7, 9]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5])]),
        ]),
        ("7->9+ chiral when sp[1]=6 & sp[3]=5 & sp[4]>=6", [
            (False, 7, 1, [(".sp", [1, 6, 6]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9])]),
        ]),
        ("7->9+ achiral when sp[1]=5 & sp[3]=5 & sp[0]>=6 & sp[4]>=6", [
            (True, 7, 1, [(".sp", [0, 6, 9]), (".sp", [1, 5, 5]), (".sp", [2, 9, 9]), (".sp", [3, 5, 5]), (".sp", [4, 6, 9])]),
        ]),
        ("7->9+ extra achiral when sp[1]>=7 & sp[3]>=7", [
            (True, 7, 1, [(".sp", [1, 7, 9]), (".sp", [2, 9, 9]), (".sp", [3, 7, 9])]),
        ]),
        ("7->9+ chiral when sp[1]>=6 & sp[3]>=6 & sp[5]=5 & sp[6]=5", [
            (False, 7, 1, [(".sp", [1, 6, 9]), (".sp", [2, 9, 9]), (".sp", [3, 6, 9]), (".sp", [5, 5, 5]), (".sp", [6, 5, 5])]),
        ]),
    ]:
        try_candidate(cname, extra, affected_degs=(7, 9, 10, 11, 12, 13, 14), allow_mine_other=20)

    # -------------------------------------------------------------------------
    # PHASE D: Safe `7 -> 8` diamond12 (ONLY checks d=7, 8 + live mines <=15 opened d=8 words!)
    # -------------------------------------------------------------------------
    print("\n=== PHASE D: Safe `7 -> 8` diamond12 (ONLY checks d=7, 8 + live mines <=15 opened d=8 words!) ===")
    for cname, extra in [
        ("7->8 diamond12 ZERO-pentagon deg-8 receiver (sp1,sp3,hat2,hat3,fan2 >= 6)", [
            (True, 7, 1, [(".sp", [1, 6, 9]), (".sp", [2, 8, 8]), (".sp", [3, 6, 9]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])]),
        ]),
        ("7->8 diamond12 <=2-pentagon deg-8 receiver (hat2,hat3,fan2 >= 6)", [
            (True, 7, 1, [(".sp", [2, 8, 8]), (".hat", [2, 6, 9]), (".hat", [3, 6, 9]), (".fan", [2, 0, 6, 9]), (".fan", [2, 1, 6, 9]), (".fan", [2, 2, 6, 9])]),
        ]),
    ]:
        try_candidate(cname, extra, affected_degs=(7, 8), allow_mine_other=15)

    # -------------------------------------------------------------------------
    # PHASE E: Iterative `mine_b2_pured_r14` (`rm <= 4`, `dred_exact64` 100% verified!) on ALL surviving d=7!
    # -------------------------------------------------------------------------
    print("\n=== PHASE E: Iterative Exact Mining on Surviving d = 7 Witnesses ===")
    cur_rls = ev.expand_signed_schemas(cur_sc)
    cur_d7_res = oracle.evaluate_rules_exact(cur_rls, 10, degrees=(7,), max_open_store=600, check_567=True)
    mining_rounds = []
    for rnd in range(1, 5):
        tm = time.time()
        nk, vnew = mine_witnesses_once(cur_d7_res["open_words"], seen_sigs, alive_cache, f"D7_V2_R{rnd}", max_rm=4)
        print(f"  [Mine d=7 Round {rnd}] killed={nk}/{len(cur_d7_res['open_words'])} -> +{len(vnew)} verified r<=14 Pure-D ({time.time()-tm:.1f}s)")
        if not vnew:
            mining_rounds.append({"round": rnd, "killed": nk, "new_configs": 0, "d7_open": cur_d7_res["open_total"]})
            break
        configs.extend(vnew)
        new_v2.extend(vnew)
        rtm.write_bank_txt(configs, BANK_V2_TXT)
        oracle = lp.FastExactOracle(BANK_V2_TXT)
        cur_d7_res = oracle.evaluate_rules_exact(cur_rls, 10, degrees=(7,), max_open_store=600, check_567=True)
        print(f"    -> After Round {rnd} (bank={len(configs)}): d=7 OPEN={cur_d7_res['open_total']} | 567={cur_d7_res['has_567_by_d']} | lmax={cur_d7_res['link_max_by_d']}")
        mining_rounds.append({
            "round": rnd, "killed": nk, "new_configs": len(vnew), "bank_size": len(configs),
            "d7_open": cur_d7_res["open_total"], "has_567": cur_d7_res["has_567_by_d"], "lmax": cur_d7_res["link_max_by_d"],
        })

    ADDITIONS_V2_JSON.write_text(json.dumps({
        "prev_bank_size": len(configs) - len(new_v2),
        "new_mined_v2": len(new_v2),
        "total_bank_v2": len(configs),
        "configs": new_v2,
    }, indent=2), encoding="utf-8")

    # -------------------------------------------------------------------------
    # FINAL 100% FROM-SCRATCH, UN-CACHED FULL AUDIT ACROSS ALL d = 5..14 + ALL 3,125 5-GRAMS!
    # -------------------------------------------------------------------------
    print(f"\n=== FINAL 100% FROM-SCRATCH FULL AUDIT (bank={len(configs)}, schemas={len(cur_sc)}, rules={len(cur_rls)}) ===")
    fresh_oracle = lp.FastExactOracle(BANK_V2_TXT)
    final_full = fresh_oracle.evaluate_rules_exact(
        cur_rls, 10, degrees=(5, 6, 7, 8, 9, 10, 11, 12, 13, 14), max_open_store=600, check_567=True
    )
    print(
        f"[FINAL FULL AUDIT] bank={len(configs)} (+{len(new_v2)} v2) | schemas={len(cur_sc)} rules={len(cur_rls)} "
        f"| max_5g={final_full['max_5g']}/6 | ALL d=5..14 ({final_full['total_words']} w): "
        f"OPEN={final_full['open_total']} by_d={final_full['open_by_d']} "
        f"| 567={final_full['has_567_by_d']} | lmax={final_full['link_max_by_d']} ({final_full['elapsed_s']}s)"
    )

    OUT_JSON.write_text(json.dumps({
        "total_elapsed_s": round(time.time() - t0, 2),
        "bank_size": len(configs),
        "new_mined_v2": len(new_v2),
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
