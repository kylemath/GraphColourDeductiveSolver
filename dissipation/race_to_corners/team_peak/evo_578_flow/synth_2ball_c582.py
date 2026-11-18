#!/usr/bin/env python3
"""Synthesize 2-ball hat-constrained rules for C582 violated cuts and test with fast_compress."""
import collections as C
import json
import os
import subprocess
import sys

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"
BASECAMP_WORK = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/work"

for p in [FAM_CODE, FABLE_CODE, BEAT_DIR, T1_DIR, BASECAMP_WORK]:
    sys.path.insert(0, p)

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import rules_io
import stage2_benders_and_hull as s2

FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/evo_578_flow"
SEED_254 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_hull_c587_254.txt"
ACTIVE_582 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_582.txt"


def make_2ball_hat_rule(tag, r):
    d = r["d"]
    link = r["link"]
    degs = [int(c) for c in link]
    ri = degs.index(5) if 5 in degs else degs.index(6)
    vmap = {vid: vals for vid, vals in r["vars"]}
    slots = []
    for k in range(d):
        i = (ri + k) % d
        deg = degs[i]
        hat_vals = vmap.get(100 + i)
        hat = (min(hat_vals), max(hat_vals)) if hat_vals else (5, 17)
        slots.append(((deg, deg), hat, ()))
    return (tag, d, r["ub"], tuple(slots))


def main():
    _, base_parts = rules_io.load_rules_txt(SEED_254)
    seen = set()
    new_parts = list(base_parts)
    added = 0
    with open(f"{OUT_DIR}/cuts_C582_254.jsonl") as f:
        for idx, ln in enumerate(f):
            if not ln.strip():
                continue
            r = json.loads(ln)
            p = make_2ball_hat_rule(f"NW582H_{idx}", r)
            key = (p[1], p[2], p[3])
            if key not in seen:
                seen.add(key)
                new_parts.append(p)
                added += 1

    print(f"Added {added} unique 2-ball hat rules (total={len(new_parts)})", flush=True)
    cand_path = f"{OUT_DIR}/cand_c582_2ball.txt"
    with open(cand_path, "w") as f:
        f.write(f"SCALE 60\nPARTS {len(new_parts)}\n")
        for tag, hub, w, slots in new_parts:
            f.write(s2.format_part_line(tag, hub, w, slots) + "\n")

    cmd = [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", cand_path, "--active", ACTIVE_582,
           "--mode", "sep", "--out", f"{OUT_DIR}/cuts_c582_2ball.jsonl", "--threads", "8", "--no-cache"]
    p = subprocess.run(cmd, capture_output=True, text=True)
    print(p.stdout, flush=True)


if __name__ == "__main__":
    main()
