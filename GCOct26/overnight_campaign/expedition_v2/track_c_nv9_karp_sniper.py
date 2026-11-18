#!/usr/bin/env python3
"""Track C — Box-Safe + Kirchhoff Two-Hop + Dual-Simplex Benders Orchestrator (`cp_cap=271`).

Combines:
  1. Box-Safe cuts (`valley_fast_benders_patched.py` with `eval_fitted_terms_on_box` exact `(+1,cs)/(-1,cs)`
     cancellation so wide boxes on intermediate spokes NEVER receive false `-1` penalties!).
  2. Kirchhoff-Conserved Two-Hop (`CRAM+z`) spoke columns (`P_ret + P_push`) at `d >= 9`.
  3. Sparse Dual Simplex (`method="highs-ds"`, NEVER `highs-ipm`) + `flock`-hardened `emb_cache_702.bin`
     + decoupled `cp_cap=271` (`tail_d0 <= 17`).

Directly targets:
  - `c568_box2h_chiral` (reproducing & closing the `viol=1, R=497` trajectory at `C=568`!)
  - `c584_drop3_box2h`  (mirror-closed dihedral `C=584`)
  - `c584_sk2457_box2h` (mirror-closed dihedral `C=584`)
  - `c573_box2h`        (mirror-closed dihedral `C=573`)
"""
import argparse
import os
import subprocess
import sys
import time

from exp_common import PATHS, run_strict_zero_trust_sep


def run_box_job(tag, benders_py, base_rules, active_path, out_rules, work_cuts, extra_args, threads=6):
    cmd = [
        sys.executable, "-u", benders_py,
        "--base-rules", base_rules,
        "--active", active_path,
        "--out-rules", out_rules,
        "--work-cuts", work_cuts,
        "--emb-cache", PATHS["EMB_CACHE"],
        "--cand-pool", PATHS["CAND_POOL"],
        "--threads", str(threads),
    ] + extra_args
    print(f"\n=== [TRACK C BOX-2H: {tag}] CMD: {' '.join(cmd)} ===", flush=True)
    t0 = time.time()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)
    for line in p.stdout:
        print(f"[TC {tag}] {line}", end="", flush=True)
    rc = p.wait()
    dt = round(time.time() - t0, 2)
    if rc == 0 and os.path.exists(out_rules):
        allow_ch = "--allow-chiral" in extra_args
        aud = run_strict_zero_trust_sep(
            out_rules, active_path, work_cuts + ".strict.jsonl", threads=threads, allow_chiral=allow_ch
        )
        if aud["strict_pass"]:
            print(
                f"\n*** [TRACK C STRICT PASS: {tag}] C={aud['active_cfgs']} R={aud['parts']} "
                f"chiral={int(allow_ch)} max_cp={aud['max_cp']} tail_d0={aud['tail_d0']} in {dt}s! ***",
                flush=True,
            )
            return True
    print(f"[TC {tag}] Exited rc={rc} after {dt}s", flush=True)
    return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=8)
    args = parser.parse_args()

    camp_dir = os.path.dirname(PATHS["EXP_DIR"])
    benders_py = os.path.join(camp_dir, "valley_fast_benders_patched.py")
    if not os.path.exists(benders_py):
        benders_py = "/Users/fulkanjou/GCOct26/overnight_campaign/valley_fast_benders_patched.py"

    out_dir = os.path.join(PATHS["EXP_DIR"], "out")
    work_dir = os.path.join(PATHS["EXP_DIR"], "work_c_box")
    os.makedirs(out_dir, exist_ok=True)
    os.makedirs(work_dir, exist_ok=True)

    jobs = [
        (
            "c584_drop3_box2h",
            PATHS["BASE_MC_259"],
            PATHS["ACTIVE_584_DROP3"],
            ["--b2-cap", "128", "--scan-b2-cap", "32", "--cp-cap", "271", "--max-iters", "160"],
        ),
        (
            "c568_box2h_chiral",
            PATHS["BASE_MC_259"],
            PATHS["ACTIVE_568"],
            ["--unlock-base", "--allow-chiral", "--b2-cap", "192", "--scan-b2-cap", "48", "--cp-cap", "271", "--max-iters", "220"],
        ),
        (
            "c584_sk2457_box2h",
            PATHS["BASE_MC_259"],
            PATHS["ACTIVE_584_SK2457"],
            ["--b2-cap", "128", "--scan-b2-cap", "32", "--cp-cap", "271", "--max-iters", "180"],
        ),
        (
            "c573_box2h",
            PATHS["BASE_MC_259"],
            PATHS["ACTIVE_573"],
            ["--unlock-base", "--b2-cap", "160", "--scan-b2-cap", "48", "--cp-cap", "271", "--max-iters", "200"],
        ),
    ]

    for tag, base_r, act_p, extra in jobs:
        out_r = os.path.join(out_dir, f"rules_tc_{tag}.txt")
        w_cuts = os.path.join(work_dir, f"{tag}.cuts.jsonl")
        run_box_job(tag, benders_py, base_r, act_p, out_r, w_cuts, extra, threads=args.threads)


if __name__ == "__main__":
    main()
