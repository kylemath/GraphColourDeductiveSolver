#!/usr/bin/env python3
"""Verify the 3 joint tie-break rule sets from test_joint_tiebreak_588.py with fast_compress --mode sep and FABLE box-merge."""
import collections as C
import json
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/families/code/fable")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633")
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge")

from parts import parse
import common, merge, rules_io
import verify_compact_4ct as v4

BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure"
CASES_TXT = f"{OUT_DIR}/joint_test_cases.txt"


def run_sep(rpath, apath, cpath, threads=8):
    t0 = time.time()
    p = subprocess.run(
        [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rpath, "--active", apath, "--mode", "sep", "--out", cpath, "--threads", str(threads)],
        capture_output=True,
        text=True,
    )
    dt = round(time.time() - t0, 2)
    karp_line = [l.strip() for l in p.stdout.splitlines() if l.startswith("[KARP]")]
    done_line = [l.strip() for l in p.stdout.splitlines() if l.startswith("[DONE]")]
    return p.returncode, dt, (karp_line[0] if karp_line else ""), (done_line[0] if done_line else "")


def main():
    raw_lines = [l.strip() for l in open(RULES_588) if l.strip()][2:]
    cases = [l.strip() for l in open(CASES_TXT) if l.strip()]
    idx = 1
    while idx < len(cases):
        hdr = cases[idx].split()
        assert hdr[0] == "CASE"
        label = hdr[1]
        n_drop = int(hdr[3])
        drops = set(int(x) for x in hdr[4 : 4 + n_drop])
        n_add = int(hdr[4 + n_drop])
        adds = cases[idx + 1 : idx + 1 + n_add]
        idx += 1 + n_add

        kept = [l for i, l in enumerate(raw_lines) if i not in drops] + adds
        rpath = f"{OUT_DIR}/{label}_rules.txt"
        with open(rpath, "w") as f:
            f.write(f"SCALE 60\nPARTS {len(kept)}\n" + "\n".join(kept) + "\n")
        cpath = f"{OUT_DIR}/{label}_sep.jsonl"
        rc, dt, karp, done = run_sep(rpath, ACTIVE_588, cpath, threads=8)
        print(f"[{label}] parts={len(kept)} rc={rc} ({dt}s)\n  {karp}\n  {done}", flush=True)


if __name__ == "__main__":
    main()
