#!/usr/bin/env python3
"""Synthesize closed-kite 1-ball rules for C582 violated cuts and test with fast_compress."""
import collections as C
import json
import os
import re
import subprocess
import sys

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"

for p in [FAM_CODE, FABLE_CODE, BEAT_DIR, T1_DIR, "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/work"]:
    sys.path.insert(0, p)

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import rules_io
import stage2_benders_and_hull as s2

FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/evo_578_flow"
SEED_254 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_hull_c587_254.txt"
ACTIVE_582 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_582.txt"


def make_1ball_rule(tag, d, link_str, recv_idx, w):
    # Rotate link_str so recv_idx is at position 0
    rot = link_str[recv_idx:] + link_str[:recv_idx]
    slots = []
    for ch in rot:
        deg = int(ch)
        slots.append(((deg, deg), (5, 17), ()))
    return (tag, d, w, tuple(slots))


def main():
    _, base_parts = rules_io.load_rules_txt(SEED_254)
    cuts = []
    with open(f"{OUT_DIR}/cuts_C582_254.jsonl") as f:
        for ln in f:
            if ln.strip():
                cuts.append(json.loads(ln))

    by_dl = C.defaultdict(int)
    for r in cuts:
        key = (r["d"], r["link"])
        if r["ub"] > by_dl[key]:
            by_dl[key] = r["ub"]

    new_parts = list(base_parts)
    for idx, ((d, link), max_ub) in enumerate(sorted(by_dl.items())):
        # Pick first '5' if present, else first '6'
        degs = [int(c) for c in link]
        if 5 in degs:
            ri = degs.index(5)
        else:
            ri = degs.index(6)
        p = make_1ball_rule(f"NW582_{idx}", d, link, ri, max_ub)
        new_parts.append(p)
        print(f"Added {p[0]}: d={d}, link={link}, recv_deg={degs[ri]}, w={max_ub}")

    cand_path = f"{OUT_DIR}/cand_c582_1ball.txt"
    with open(cand_path, "w") as f:
        f.write(f"SCALE 60\nPARTS {len(new_parts)}\n")
        for tag, hub, w, slots in new_parts:
            f.write(s2.format_part_line(tag, hub, w, slots) + "\n")
    print(f"Wrote {len(new_parts)} parts to {cand_path}")

    cmd = [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", cand_path, "--active", ACTIVE_582,
           "--mode", "sep", "--out", f"{OUT_DIR}/cuts_c582_1ball.jsonl", "--threads", "8", "--no-cache"]
    p = subprocess.run(cmd, capture_output=True, text=True)
    print(p.stdout)


if __name__ == "__main__":
    main()
