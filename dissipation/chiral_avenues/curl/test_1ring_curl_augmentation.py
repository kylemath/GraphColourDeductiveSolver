#!/usr/bin/env python3
"""
Test whether adding pure 1-ring triangle/diamond rules (hub, j=1.sp, j=2.sp, j=3.sp
and diamond hats j=2,3.hat) to RSST71 / Benders pool can replace any 2-ring SP_/ST_
parts on active_588.txt without creating new violations on canonical d=5..8 link words.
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
import verify_compact_4ct as v4

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/curl"
GAP_JSONL = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/gap_588_rsst71.jsonl"


def main():
    # Inspect the 349 non-drule parts in rules_closed_benders_415.txt:
    # How many of them are pure 1-ring (no hat and no fan constraints)?
    # How many are pure diamond (no fan constraints, only sp and central hats)?
    # How many require 2-ring fan constraints (j in {1,2,3}.fans)?
    _, b415 = rules_io.load_rules_txt(
        os.path.join(OUT_DIR, "rules_closed_benders_415.txt")
    )
    _, mc431 = rules_io.load_rules_txt(
        os.path.join(OUT_DIR, "rules_closed_mc_431.txt")
    )
    _, orig604 = rules_io.load_rules_txt(
        "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
    )

    def classify_parts(parts_list):
        c = collections.Counter()
        for tag, h, w, subs in parts_list:
            prefix = "drule" if tag.startswith("drule") else ("ST" if tag.startswith("ST") else "SP")
            has_hat = any(hat != (5, 9) for _, hat, _ in subs)
            has_fan = any(any(f != (5, 9) for f in fans) for _, _, fans in subs)
            has_outer = False
            for j, (sp, hat, fans) in enumerate(subs):
                if j not in (1, 2, 3, 4) and hat != (5, 9):
                    has_outer = True
                if j not in (1, 2, 3) and any(f != (5, 9) for f in fans):
                    has_outer = True
            if has_outer:
                tier = "outer_3ring_open_true"
            elif has_fan:
                tier = "closed_2ball_kite_with_fans"
            elif has_hat:
                tier = "closed_diamond_sp_plus_hats_no_fans"
            else:
                tier = "pure_1ring_sp_only"
            c[f"{prefix}:{tier}"] += 1
            c[f"TOTAL:{tier}"] += 1
        return dict(sorted(c.items()))

    # Also check: in `gap_588_rsst71.jsonl` (120 words, 2,477 violated leaves on d=7),
    # for every link word w in gap_588_rsst71.jsonl, does that exact same 1-ring link word w
    # also have ADMISSIBLE (unforced) 2-ring completions on d=7?
    #Wait: if a link word w in gap_588_rsst71.jsonl has violated leaves (which means at least
    # one 2-ring completion of w is NOT reducible by active_588 and has ub > 0 under RSST71),
    # any pure 1-ring rule depends ONLY on the 1-ring link word (h, w)!
    #Wait: on a sender hub u with link word w_u, a pure 1-ring rule has NO 2-ring conditions
    # (`conds == []`) at either sender (`h=0`) or receiver (`h=1+i`)!
    # Therefore, a pure 1-ring rule changes `ub0(w)` by a constant across ALL 2-ring completions of `w`,
    # and therefore is completely blind to which 2-ring completions of `w` are reducible by `active_588`!
    gap_leaves = [json.loads(line) for line in open(GAP_JSONL) if line.strip()]
    gap_words = sorted({tuple(r["link"]) for r in gap_leaves})

    summary = {
        "tier_breakdown": {
            "orig_604": classify_parts(orig604),
            "closed_mc_431": classify_parts(mc431),
            "closed_benders_415": classify_parts(b415),
        },
        "gap_588_rsst71_stats": {
            "violated_d7_words": len(gap_words),
            "violated_d7_leaves": len(gap_leaves),
            "max_ub_under_rsst71": max(int(r["ub"]) for r in gap_leaves),
            "ub_hist_under_rsst71": dict(
                sorted(collections.Counter(int(r["ub"]) for r in gap_leaves).items())
            ),
        },
    }
    out_path = os.path.join(OUT_DIR, "tier_and_1ring_analysis.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
