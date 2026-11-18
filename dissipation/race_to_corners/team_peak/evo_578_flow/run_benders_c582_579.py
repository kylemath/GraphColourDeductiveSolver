#!/usr/bin/env python3
"""Benders MILP + Hull-Bridge Collapse for C=582 and C=579 (Full-S2: R and mirror(R))."""
import collections as C
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"
BASECAMP_WORK = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/work"

for p in [FAM_CODE, FABLE_CODE, BEAT_DIR, T1_DIR, BASECAMP_WORK]:
    sys.path.insert(0, p)

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import common, rules_io
import verify_compact_4ct as v4

FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/evo_578_flow"

SEED_254 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_hull_c587_254.txt"
SEED_306 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"
ACTIVE_582 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_582.txt"
ACTIVE_579 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_579_test.txt"


def run_sep(rpath, apath, out_jsonl, degs=None, threads=8):
    if os.path.exists(out_jsonl):
        os.remove(out_jsonl)
    cmd = [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rpath, "--active", apath,
           "--mode", "sep", "--out", out_jsonl, "--threads", str(threads), "--no-cache"]
    if degs:
        cmd.extend(["--degs", degs])
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    done_line = ""
    for ln in p.stdout.splitlines():
        if ln.startswith("[DONE]"):
            done_line = ln.strip()
    md = re.search(r"violated=(\d+)\s+thin=(\d+)", done_line)
    return {
        "rc": p.returncode,
        "elapsed_s": dt,
        "violated": int(md.group(1)) if md else -1,
        "thin": int(md.group(2)) if md else -1,
    }


def mirror_rules_file(in_path, out_path):
    _, pts = rules_io.load_rules_txt(in_path)
    mir_pts = [rules_io.mirror_part(p) for p in pts]
    rules_io.write_rules_txt(out_path, mir_pts)
    return len(mir_pts)


def main():
    os.makedirs(OUT_DIR, exist_ok=True)
    for name, apath in [("C582", ACTIVE_582), ("C579", ACTIVE_579)]:
        print(f"=== Testing {name} with SEED_254 ===", flush=True)
        out_j = f"{OUT_DIR}/cuts_{name}_254.jsonl"
        res_r = run_sep(SEED_254, apath, out_j)
        print(f"  {name} R: {res_r}", flush=True)
        mir_p = f"{OUT_DIR}/tmp_mir_254.txt"
        mirror_rules_file(SEED_254, mir_p)
        out_jm = f"{OUT_DIR}/cuts_{name}_254_mir.jsonl"
        res_m = run_sep(mir_p, apath, out_jm)
        print(f"  {name} mirror(R): {res_m}", flush=True)


if __name__ == "__main__":
    main()
