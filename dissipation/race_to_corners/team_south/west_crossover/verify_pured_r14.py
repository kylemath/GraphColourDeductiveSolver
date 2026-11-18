#!/usr/bin/env python3
"""Assemble and kc-verify Pure-D (subs == 0) configurations with ring <= 14."""
import json
import os
import subprocess
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

META_PATH = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_southwest/pured_bank/work/megapool_meta.json"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/west_crossover"


def run_kc_batch(lines):
    proc = subprocess.run(
        [KC_BIN],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    res = {}
    for out_line in proc.stdout.splitlines():
        parts = out_line.split()
        if not parts:
            continue
        nm = parts[0]
        is_d = any(p == "D=true" for p in parts)
        res[nm] = is_d
    return res


def main():
    t0 = time.time()
    meta = json.load(open(META_PATH))
    cand_r14 = [c for c in meta if c["kind"] == "D" and c["ring"] <= 14]
    cand_r15_16 = [c for c in meta if c["kind"] == "D" and c["ring"] > 14]
    print(f"Loaded {len(meta)} total configs; D(ring<=14)={len(cand_r14)}, D(ring>14)={len(cand_r15_16)}")
    print("Ring dist (ring<=14):", sorted(Counter(c["ring"] for c in cand_r14).items()))

    # Verify all cand_r14 with kc in parallel batches
    batch_size = 200
    batches = [
        [c["kc_line"] for c in cand_r14[i : i + batch_size]]
        for i in range(0, len(cand_r14), batch_size)
    ]
    kc_status = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        for res in ex.map(run_kc_batch, batches):
            kc_status.update(res)

    verified = [c for c in cand_r14 if kc_status.get(c["name"], False)]
    failed = [c for c in cand_r14 if not kc_status.get(c["name"], False)]
    print(f"kc verified D=true: {len(verified)}/{len(cand_r14)} (failed={len(failed)}) in {time.time()-t0:.1f}s")
    if failed:
        print("Sample failed:", [c["name"] for c in failed[:10]])

    active_path = os.path.join(OUT_DIR, "active_pured_r14_kc.txt")
    with open(active_path, "w") as f:
        for c in verified:
            f.write(f"{c['id']}\n")
    print(f"Wrote {active_path} ({len(verified)} IDs)")


if __name__ == "__main__":
    main()
