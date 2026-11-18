#!/usr/bin/env python3
"""Clean reproducible verification and negative controls for Window3Ball Pareto frontier."""
import json
import re
import subprocess
import time
from pathlib import Path

FRONTIER_DIR = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier")
BIN_3B = Path("/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine/fast_compress_3b")
POOL_TXT = Path("/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt")
RULES_588 = Path("/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt")


def run_3b(rules_path: Path, active_path: Path, degs: str, out_path: Path, threads: int = 10):
    cmd = [
        str(BIN_3B),
        "--pool", str(POOL_TXT),
        "--rules", str(rules_path),
        "--active", str(active_path),
        "--mode", "sep",
        "--degs", degs,
        "--threads", str(threads),
        "--out", str(out_path),
    ]
    t0 = time.time()
    proc = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    stdout = proc.stdout
    stderr = proc.stderr

    # Parse key fields from fast_compress_3b stdout
    summary = {}
    for pat, key in [
        (r"violated=(\d+)", "violated"),
        (r"thin=(\d+)", "thin"),
        (r"max_cp=(-?\d+)", "max_cp"),
        (r"tail_d0=(\d+)", "tail_d0"),
        (r"chiral=(\d+)", "chiral"),
        (r"active=(\d+)", "active"),
    ]:
        m = re.findall(pat, stdout)
        if m:
            summary[key] = int(m[-1])
    m_lam = re.findall(r"lambda\*=([0-9]+/[0-9]+)", stdout)
    if m_lam:
        summary["lambda_star"] = m_lam[-1]
    out_lines = sum(1 for _ in out_path.open()) if out_path.exists() else 0
    return {
        "cmd": " ".join(cmd),
        "rc": proc.returncode,
        "elapsed_s": dt,
        "summary": summary,
        "out_lines": out_lines,
        "stdout_tail": "\n".join(stdout.strip().splitlines()[-8:]),
        "stderr": stderr.strip(),
    }


def make_drop_sp11508_rules(out_rules: Path):
    lines = RULES_588.read_text().splitlines()
    new_lines = []
    dropped = []
    for ln in lines:
        if ln.startswith("PARTS "):
            n_parts = int(ln.split()[1])
            new_lines.append(f"PARTS {n_parts - 2}")
        elif ln.startswith("SP_11508 ") or ln.startswith("SP_11508m "):
            dropped.append(ln.split()[0])
        else:
            new_lines.append(ln)
    assert len(dropped) == 2, f"Expected 2 dropped rules, got {dropped}"
    out_rules.write_text("\n".join(new_lines) + "\n")
    return dropped


def main():
    results = {}

    print("[1/5] Positive check: (C=587, R=604) on d=5..17...")
    results["pos_587_604"] = run_3b(
        RULES_588,
        FRONTIER_DIR / "active_587_drop619.txt",
        "5,6,7,8,9,10,11,12,13,14,15,16,17",
        FRONTIER_DIR / "sep_587_verified.jsonl",
    )
    print("  ->", results["pos_587_604"]["rc"], results["pos_587_604"]["summary"], f"({results['pos_587_604']['elapsed_s']}s)")

    print("[2/5] NC1: Drop essential config 315 (C=586) on d=7...")
    results["nc1_drop315_d7"] = run_3b(
        RULES_588,
        FRONTIER_DIR / "active_586_drop315.txt",
        "7",
        FRONTIER_DIR / "nc1_drop315_d7.jsonl",
    )
    print("  ->", results["nc1_drop315_d7"]["rc"], results["nc1_drop315_d7"]["summary"], f"({results['nc1_drop315_d7']['elapsed_s']}s)")

    print("[3/5] NC2: Drop SP_11508 / SP_11508m mirror pair (R=602) on C=587, d=7...")
    nc2_rules = FRONTIER_DIR / "rules_588_drop_sp11508.txt"
    dropped = make_drop_sp11508_rules(nc2_rules)
    results["nc2_drop_sp11508_d7"] = run_3b(
        nc2_rules,
        FRONTIER_DIR / "active_587_drop619.txt",
        "7",
        FRONTIER_DIR / "nc2_drop_sp11508_d7.jsonl",
    )
    results["nc2_drop_sp11508_d7"]["dropped_rules"] = dropped
    print("  ->", results["nc2_drop_sp11508_d7"]["rc"], results["nc2_drop_sp11508_d7"]["summary"], f"({results['nc2_drop_sp11508_d7']['elapsed_s']}s)")

    print("[4/5] NC3a: active_pass_swaps (C=573, R=604) on d=5..8...")
    results["nc3a_pass_swaps_d5_8"] = run_3b(
        RULES_588,
        FRONTIER_DIR / "active_pass_swaps.txt",
        "5,6,7,8",
        FRONTIER_DIR / "nc3a_pass_swaps_d5_8.jsonl",
    )
    print("  ->", results["nc3a_pass_swaps_d5_8"]["rc"], results["nc3a_pass_swaps_d5_8"]["summary"], f"({results['nc3a_pass_swaps_d5_8']['elapsed_s']}s)")

    print("[4b/5] NC3b: active_pass_swaps (C=573, R=604) on d=9,10...")
    results["nc3b_pass_swaps_d9_10"] = run_3b(
        RULES_588,
        FRONTIER_DIR / "active_pass_swaps.txt",
        "9,10",
        FRONTIER_DIR / "nc3b_pass_swaps_d9_10.jsonl",
    )
    print("  ->", results["nc3b_pass_swaps_d9_10"]["rc"], results["nc3b_pass_swaps_d9_10"]["summary"], f"({results['nc3b_pass_swaps_d9_10']['elapsed_s']}s)")

    print("[5/5] NC4: active_586_sk2359 (+2359 -[406,490], C=586, R=604) on d=8...")
    results["nc4_sk2359_d8"] = run_3b(
        RULES_588,
        FRONTIER_DIR / "active_586_sk2359.txt",
        "8",
        FRONTIER_DIR / "nc4_sk2359_d8.jsonl",
    )
    print("  ->", results["nc4_sk2359_d8"]["rc"], results["nc4_sk2359_d8"]["summary"], f"({results['nc4_sk2359_d8']['elapsed_s']}s)")

    out_json = FRONTIER_DIR / "frontier_results.json"
    out_json.write_text(json.dumps(results, indent=2) + "\n")
    print(f"Wrote {out_json}")


if __name__ == "__main__":
    main()
