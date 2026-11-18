#!/usr/bin/env python3
"""
Avenue 4 (Part 1): Projection onto the 22-Position Zero-Open-Slot Overlap
Template T_closed and Exact Rule Compaction / Open-Slot Audit.

In `verify_compact_4ct.py` (`fit_part`) and `fast_compress.cpp` (`fit_part`),
each rule template has up to 41 constrained positions for hub degree n <= 8
(since fan length is capped at deg - 5 <= 3 per spoke):
  - 22 closed positions (`open == false` at both sender h=0 and receiver h=1+i):
      1 hub degree + 8 spoke degrees (j=0..7.sp) + 4 central diamond hats (j=1,2,3,4.hat)
      + 3*3 = 9 triangle-spoke fans (j=1,2,3.fans).
  - 19 outer positions (`open == true` at receiver h=1+i):
      4 outer hats (j=0,5,6,7.hat) + 5*3 = 15 outer fans (j=0,4,5,6,7.fans).

Generates and verifies:
  - `rules_closed_dedup_592.txt` / `.json` (unmerged projection of `synth_rules_588.txt`)
  - `rules_closed_mc_431.txt` / `.json` (mirror-closed adjacent-box merge)
  - Exact stats & composition for `orig_604`, `mc_499`, `closed_dedup_592`,
    `closed_mc_431`, `closed_benders_415`, and `rules_fwd_498_closed_mc.txt`.
"""

import collections
import itertools
import json
import os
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
import step2_mirror_and_caveat as s2
import verify_compact_4ct as v4

HERE = os.path.dirname(os.path.abspath(__file__))
SYNTH_588_TXT = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
MC_499_TXT = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge/rules_mirror_closed_499.txt"


def project_slots_closed(slots):
    out = []
    for j, (sp, hat, fans) in enumerate(slots):
        hat_c = hat if j in (1, 2, 3, 4) else (5, 9)
        fans_c = fans if j in (1, 2, 3) else ()
        out.append((sp, hat_c, fans_c))
    return rules_io.clean_slots(out)


def count_outer_open_parts(parts_list):
    n_outer = 0
    for tag, h, w, subs in parts_list:
        has_outer = False
        for j, (sp, hat, fans) in enumerate(subs):
            if j not in (1, 2, 3, 4) and hat != (5, 9):
                has_outer = True
            if j not in (1, 2, 3) and any(f != (5, 9) for f in fans):
                has_outer = True
        if has_outer:
            n_outer += 1
    return n_outer


def prefix_breakdown(parts_list):
    c = collections.Counter()
    for tag, h, w, subs in parts_list:
        if tag.startswith("drule"):
            c["drule"] += 1
        elif tag.startswith("ST"):
            c["ST"] += 1
        elif tag.startswith("F498"):
            c["F498"] += 1
        else:
            c["SP"] += 1
    return dict(c)


def main():
    scale_M, orig_parts = rules_io.load_rules_txt(SYNTH_588_TXT)
    _, mc499_parts = rules_io.load_rules_txt(MC_499_TXT)

    # Build unmerged deduplicated closed-overlap projection (592 parts: deduplicating
    # the 12 outer-split SP_ parts that were distinct in orig_604 and collide on T_closed)
    seen_projected = {}
    dedup_592 = []
    dropped_duplicates = []
    for tag, h, w, subs in orig_parts:
        ps = project_slots_closed(subs)
        key = (h, w, ps)
        if ps != subs and key in seen_projected and seen_projected[key] != subs:
            dropped_duplicates.append(tag)
            continue
        seen_projected[key] = subs
        dedup_592.append((tag, h, w, ps))

    dedup_txt = os.path.join(HERE, "rules_closed_dedup_592.txt")
    dedup_json = os.path.join(HERE, "rules_closed_dedup_592.json")
    rules_io.export_txt(dedup_592, scale_M, dedup_txt)
    rules_io.export_json(dedup_592, scale_M, dedup_json)
    rules_io.verify_phase1_and_karp_py(dedup_json)

    _, mc431_parts = rules_io.load_rules_txt(
        os.path.join(HERE, "rules_closed_mc_431.txt")
    )
    _, b415_parts = rules_io.load_rules_txt(
        os.path.join(HERE, "rules_closed_benders_415.txt")
    )
    _, fwd_mc_parts = rules_io.load_rules_txt(
        os.path.join(HERE, "rules_fwd_498_closed_mc.txt")
    )

    # Pre-build canonical d=7 windows once
    d7_windows = [
        v4.Window2Ball(7, list(w))
        for w in itertools.product((5, 6, 7, 8, 9), repeat=7)
        if v4.is_dihedral_canon(w)
    ]

    def audit_ruleset(parts_list):
        st = rules_io.rule_stats(parts_list)
        st["prefix_counts"] = prefix_breakdown(parts_list)
        st["parts_with_outer_open_slots"] = count_outer_open_parts(parts_list)
        by_n = {5: [], 6: [], 7: [], 8: []}
        for tag, h, w, subs in parts_list:
            by_n[h].append((tag, w, subs))
        tot_p = tot_m = open_p = open_m = 0
        for W in d7_windows:
            pt, mt = v4.build_ub_lb_terms(W, by_n)
            tot_p += len(pt)
            tot_m += len(mt)
            open_p += sum(1 for c, is_open, wt, hw in pt if is_open)
            open_m += sum(1 for c, is_open, wt, hw in mt if is_open)
        st["d7_total_plus_terms"] = tot_p
        st["d7_total_minus_terms"] = tot_m
        st["d7_open_plus_terms"] = open_p
        st["d7_open_minus_terms"] = open_m
        return st

    summary = {
        "template_positions_max_n8": {
            "closed_positions": 22,
            "closed_breakdown": {
                "hub": 1,
                "sp_all_8": 8,
                "central_diamond_hats_j1234": 4,
                "triangle_spoke_fans_j123_max3": 9,
            },
            "outer_open_positions": 19,
            "outer_breakdown": {
                "outer_hats_j0567": 4,
                "outer_fans_j04567_max3": 15,
            },
            "total_positions": 41,
            "matching_helper": "fit_part",
        },
        "dropped_duplicate_sp_tags_on_projection": dropped_duplicates,
        "rulesets": {
            "orig_604": audit_ruleset(orig_parts),
            "mc_499": audit_ruleset(mc499_parts),
            "closed_dedup_592": audit_ruleset(dedup_592),
            "closed_mc_431": audit_ruleset(mc431_parts),
            "closed_benders_415": audit_ruleset(b415_parts),
            "fwd_498_closed_mc_487": audit_ruleset(fwd_mc_parts),
        },
    }

    out_path = os.path.join(HERE, "closed_overlap_summary.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print("Saved", out_path)
    for k, v in summary["rulesets"].items():
        print(
            k,
            {
                "parts": v["parts"],
                "mirror_classes": v["mirror_classes"],
                "self_mirror": v["self_mirror_parts"],
                "lits": v["non_wildcard_literals"],
                "sp_hat_fan": (v["sp_literals"], v["hat_literals"], v["fan_literals"]),
                "outer_parts": v["parts_with_outer_open_slots"],
                "d7_open_plus": v["d7_open_plus_terms"],
                "prefixes": v["prefix_counts"],
            },
        )


if __name__ == "__main__":
    main()
