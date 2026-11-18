#!/usr/bin/env python3
"""
Negative controls and verification suite for Avenue 4 (Hodge Decomposition &
Chiral Face-Curl / Zero-Open-Slot Discharging).

Computes `open_slot_audit` dynamically from the rule files and runs `NC1..NC4`.
"""

import itertools
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code/fable")
sys.path.insert(
    0,
    "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633",
)
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge")

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import rules_io
import verify_compact_4ct as v4

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/curl"
SYNTH_588_TXT = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
FAST_COMPRESS = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"


def compute_open_slot_audit(parts_list, d7_windows):
    parts_with_outer = 0
    by_n = {5: [], 6: [], 7: [], 8: []}
    for tag, h, w, subs in parts_list:
        by_n[h].append((tag, w, subs))
        has_outer = False
        for j, (sp, hat, fans) in enumerate(subs):
            if j not in (1, 2, 3, 4) and hat != (5, 9):
                has_outer = True
            if j not in (1, 2, 3) and any(f != (5, 9) for f in fans):
                has_outer = True
        if has_outer:
            parts_with_outer += 1
    tot_p = tot_m = open_p = open_m = 0
    for W in d7_windows:
        pt, mt = v4.build_ub_lb_terms(W, by_n)
        tot_p += len(pt)
        tot_m += len(mt)
        open_p += sum(1 for c, is_open, wt, hw in pt if is_open)
        open_m += sum(1 for c, is_open, wt, hw in mt if is_open)
    return {
        "parts_with_outer_open_slots": parts_with_outer,
        "d7_total_plus_terms": tot_p,
        "d7_total_minus_terms": tot_m,
        "d7_open_plus_terms": open_p,
        "d7_open_minus_terms": open_m,
    }


def run_fc_sep_d7(rules_txt):
    cmd = [
        FAST_COMPRESS,
        "--pool",
        POOL_TXT,
        "--rules",
        rules_txt,
        "--active",
        ACTIVE_588,
        "--mode",
        "sep",
        "--degs",
        "7",
        "--threads",
        "4",
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    m = re.search(r"violated=(\d+)", p.stdout)
    violated = int(m.group(1)) if m else -1
    return {
        "rc": p.returncode,
        "violated": violated,
        "stdout": p.stdout.strip(),
    }


def make_wild_subs(h, overrides):
    subs = []
    for j in range(h):
        sp, hat, fans = overrides.get(j, ((5, 9), (5, 9), ()))
        subs.append((sp, hat, fans))
    return rules_io.clean_slots(subs)


def main():
    results = {}

    orig_m, orig_parts = rules_io.load_rules_txt(SYNTH_588_TXT)
    mc431_m, mc431_parts = rules_io.load_rules_txt(
        os.path.join(OUT_DIR, "rules_closed_mc_431.txt")
    )
    b415_m, b415_parts = rules_io.load_rules_txt(
        os.path.join(OUT_DIR, "rules_closed_benders_415.txt")
    )

    d7_windows = [
        v4.Window2Ball(7, list(w))
        for w in itertools.product((5, 6, 7, 8, 9), repeat=7)
        if v4.is_dihedral_canon(w)
    ]

    results["open_slot_audit"] = {
        "orig_604": compute_open_slot_audit(orig_parts, d7_windows),
        "closed_mc_431": compute_open_slot_audit(mc431_parts, d7_windows),
        "closed_benders_415": compute_open_slot_audit(b415_parts, d7_windows),
    }

    # 1. NC1: Drop 1 essential h=7 mirror unit from rules_closed_benders_415.txt
    sp7_indices = [
        i
        for i, p in enumerate(b415_parts)
        if not p[0].startswith("drule") and not p[0].startswith("ST") and p[1] == 7
    ]
    idx0 = sp7_indices[-1]
    tag0, h0, w0, subs0 = b415_parts[idx0]
    msubs0 = rules_io.mirror_slots(subs0)
    drop_set = {idx0}
    for i, (t, h, w, s) in enumerate(b415_parts):
        if i != idx0 and h == h0 and w == w0 and s == msubs0:
            drop_set.add(i)
            break

    nc1_parts = [p for i, p in enumerate(b415_parts) if i not in drop_set]
    nc1_txt = os.path.join(OUT_DIR, "nc1_drop_closed_unit.txt")
    nc1_json = os.path.join(OUT_DIR, "nc1_drop_closed_unit.json")
    rules_io.export_txt(nc1_parts, b415_m, nc1_txt)
    rules_io.export_json(nc1_parts, b415_m, nc1_json)
    _, _ = rules_io.verify_phase1_and_karp_py(nc1_json)
    nc1_sep = run_fc_sep_d7(nc1_txt)
    results["NC1_drop_closed_unit"] = {
        "dropped_rule_ids": [b415_parts[i][0] for i in sorted(drop_set)],
        "remaining_parts": len(nc1_parts),
        "phase1_mirror_closed": True,
        "rc": nc1_sep["rc"],
        "violated_d7": nc1_sep["violated"],
        "passed_negative_control": (nc1_sep["rc"] != 0 and nc1_sep["violated"] > 0),
    }
    print("NC1:", results["NC1_drop_closed_unit"])

    # 2. NC2: Add unpaired chiral 1-ring triangle curl rule (5->7 with j=3.sp == 6)
    chiral_subs = make_wild_subs(5, {2: ((7, 7), (5, 9), ()), 3: ((6, 6), (5, 9), ())})
    chiral_part = ("CHIRAL_1RING_567_CCW", 5, 3, chiral_subs)
    nc2_parts = list(b415_parts) + [chiral_part]
    nc2_txt = os.path.join(OUT_DIR, "nc2_unpaired_chiral_curl.txt")
    nc2_json = os.path.join(OUT_DIR, "nc2_unpaired_chiral_curl.json")
    rules_io.export_txt(nc2_parts, b415_m, nc2_txt)
    rules_io.export_json(nc2_parts, b415_m, nc2_json)
    nc2_error = None
    try:
        rules_io.verify_phase1_and_karp_py(nc2_json)
    except Exception as e:
        nc2_error = repr(e)
    results["NC2_unpaired_chiral_curl"] = {
        "added_rule_id": "CHIRAL_1RING_567_CCW",
        "parts": len(nc2_parts),
        "phase1_error": nc2_error,
        "passed_negative_control": (
            nc2_error is not None and "mirror" in nc2_error.lower()
        ),
    }
    print("NC2:", results["NC2_unpaired_chiral_curl"])

    # 3. NC3: Pure 1-ring rules only on RSST71 (71 drule parts + mirror-closed 1-ring triangle pair = 73 parts)
    drule71_parts = [p for p in orig_parts if p[0].startswith("drule")]
    subs_ccw = make_wild_subs(
        6,
        {
            1: ((5, 5), (5, 9), ()),
            2: ((7, 7), (5, 9), ()),
            3: ((7, 7), (5, 9), ()),
        },
    )
    subs_cw = rules_io.mirror_slots(subs_ccw)
    nc3_parts = list(drule71_parts) + [
        ("DIAMOND_1RING_CCW", 6, 3, subs_ccw),
        ("DIAMOND_1RING_CW", 6, 3, subs_cw),
    ]
    nc3_txt = os.path.join(OUT_DIR, "nc3_1ring_diamond_only_on_rsst71.txt")
    nc3_json = os.path.join(OUT_DIR, "nc3_1ring_diamond_only_on_rsst71.json")
    rules_io.export_txt(nc3_parts, b415_m, nc3_txt)
    rules_io.export_json(nc3_parts, b415_m, nc3_json)
    _, _ = rules_io.verify_phase1_and_karp_py(nc3_json)
    nc3_sep = run_fc_sep_d7(nc3_txt)
    results["NC3_1ring_diamond_only_on_rsst71"] = {
        "parts": len(nc3_parts),
        "phase1_mirror_closed": True,
        "rc": nc3_sep["rc"],
        "violated_d7": nc3_sep["violated"],
        "passed_negative_control": (nc3_sep["rc"] != 0 and nc3_sep["violated"] > 0),
    }
    print("NC3:", results["NC3_1ring_diamond_only_on_rsst71"])

    # 4. NC4: Perturb weight (+6 -> +3) of one mirror-closed pair in rules_closed_benders_415.txt
    nc4_parts = []
    for i, (t, h, w, s) in enumerate(b415_parts):
        if i in drop_set:
            nc4_parts.append((t, h, 3 if w == 6 else w // 2, s))
        else:
            nc4_parts.append((t, h, w, s))
    nc4_txt = os.path.join(OUT_DIR, "nc4_corrupt_closed_weight.txt")
    nc4_json = os.path.join(OUT_DIR, "nc4_corrupt_closed_weight.json")
    rules_io.export_txt(nc4_parts, b415_m, nc4_txt)
    rules_io.export_json(nc4_parts, b415_m, nc4_json)
    _, _ = rules_io.verify_phase1_and_karp_py(nc4_json)
    nc4_sep = run_fc_sep_d7(nc4_txt)
    results["NC4_corrupt_closed_weight"] = {
        "perturbed_rule_ids": [b415_parts[i][0] for i in sorted(drop_set)],
        "parts": len(nc4_parts),
        "phase1_mirror_closed": True,
        "rc": nc4_sep["rc"],
        "violated_d7": nc4_sep["violated"],
        "passed_negative_control": (nc4_sep["rc"] != 0 and nc4_sep["violated"] > 0),
    }
    print("NC4:", results["NC4_corrupt_closed_weight"])

    out_path = os.path.join(OUT_DIR, "negative_controls_results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print("Saved negative controls to", out_path)


if __name__ == "__main__":
    main()
