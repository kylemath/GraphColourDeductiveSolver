#!/usr/bin/env python3
"""Test Pure-D (3463) and Mixed (588 + ext_D) high-C banks on fast_compress & fast_compress_3b."""
import json
import os
import re
import subprocess
import time

OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/ah_ridge"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
FAST_COMPRESS_3B = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"


def run_sep(binary, rules, active, out_jsonl, threads=8):
    t0 = time.time()
    cmd = [binary, "--pool", POOL_TXT, "--rules", rules, "--active", active, "--mode", "sep", "--out", out_jsonl, "--threads", str(threads)]
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    mk = re.search(r"scale_M=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+max_cp=(\d+)\s+lambda\*=(\S+)\s+tail_d0=(\d+)", p.stdout)
    md = re.search(r"violated=(\d+)\s+thin=(\d+)", p.stdout)
    return {
        "rc": p.returncode,
        "dt": dt,
        "parts": int(mk.group(2)) if mk else None,
        "cfgs": int(mk.group(3)) if mk else None,
        "tail_d0": int(mk.group(6)) if mk else None,
        "violated": int(md.group(1)) if md else None,
        "thin": int(md.group(2)) if md else None,
    }


def main():
    with open(f"{OUT_DIR}/kc_pool_ring14.json") as f:
        kc_data = json.load(f)
    with open(ACTIVE_588) as f:
        a588 = sorted(int(line.strip()) for line in f if line.strip())

    all_d = sorted(r["id"] for r in kc_data["results"] if r["d_reducible"])
    ext_d_recs = sorted([r for r in kc_data["results"] if r["id"] >= 633 and r["d_reducible"]], key=lambda r: (r["ring"], r["classes"], r["id"]))
    ext_d_ids = [r["id"] for r in ext_d_recs]

    pured_path = f"{OUT_DIR}/active_pured_3463.txt"
    with open(pured_path, "w") as f:
        for cid in all_d:
            f.write(f"{cid}\n")

    print("Testing Pure-D 3463 with synth_rules_588 (R=604)...")
    res_pd = run_sep(FAST_COMPRESS, RULES_588, pured_path, f"{OUT_DIR}/sep_pured_3463.jsonl")
    print("  Pure-D 3463:", res_pd)

    for target_c in [1100, 1476, 1936, 2200, 2400]:
        need = target_c - len(a588)
        bank = sorted(set(a588) | set(ext_d_ids[:need]))
        apath = f"{OUT_DIR}/active_c{len(bank)}.txt"
        with open(apath, "w") as f:
            for cid in bank:
                f.write(f"{cid}\n")
        res = run_sep(FAST_COMPRESS, RULES_588, apath, f"{OUT_DIR}/sep_c{len(bank)}.jsonl")
        print(f"  Mixed C={len(bank)} (588 + {need} ext_D):", res)


if __name__ == "__main__":
    main()
