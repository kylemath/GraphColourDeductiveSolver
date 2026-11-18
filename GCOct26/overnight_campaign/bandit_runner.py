#!/usr/bin/env python3
"""Parallel Multi-Strategy Bandit Runner (`bandit_runner.py` v2).

Simulates a multi-agent strategy hoard using a single supervisor process:
  - Pre-warms `bandit_runs/spoke_ub_cache_s420.json` and `base_cp_s420_*.json` from parent cache.
  - Runs `N` complementary solver strategies in parallel (`--workers 4`, `--threads-per-worker 2`).
  - Includes:
      1. `c584_sk2457_boxatoms` (fixed base R=259 + v3 box-compatible 3-ball escalation to clear the 5-witness wall)
      2. `c584_r670_compress` (`--unlock-base --compress-base` from `rules_584_s420.txt` to L1-prune R=670 down)
      3. `c584_sk2457_chiral` (`--allow-chiral` from R=259)
      4. `c584_sk2457_unlocked_chiral` (`--unlock-base --allow-chiral` from R=259)
      5. `c584_drop3_boxatoms` (`active_584_drop593_627_604.txt` from R=259 with box-compatible 3-ball escalation)
      6. `c584_drop3_unlocked_chiral` (`active_584_drop593_627_604.txt` with `--unlock-base --allow-chiral`)
      7. `c573_unlocked_chiral` (`active_573_disjoint.txt` with `--unlock-base --allow-chiral`)
      8. `c568_unlocked_chiral` (`active_568_drop5.txt` with `--unlock-base --allow-chiral`)
  - Polls logs every 30s and applies token-free bandit pruning (kills jobs that exceed
    `--max-pairs` or stall without reducing `viol` for `--stall-iters`).
  - Runs an independent strict `fast_compress_3b --mode sep` audit on any `rc=0` finish.
  - Writes a compact `bandit_summary.json` for single-agent inspection.
"""
import argparse
import datetime
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import time

CAMPAIGN_DIR = "/Users/fulkanjou/GCOct26/overnight_campaign"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
PEAK_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"

BENDERS_PY = f"{CAMPAIGN_DIR}/valley_fast_benders_patched.py"
FAST_3B_BIN = f"{ENGINE_DIR}/fast_compress_3b"
POOL_TXT = f"{ENGINE_DIR}/full_pool.txt"

BASE_MC_587_259 = f"{PEAK_DIR}/tier_mc_hull_c587_259.txt"
BASE_584_R670 = f"{SUB_DIR}/rules_584_s420.txt"

ACTIVE_584_SK2457 = f"{SUB_DIR}/active_584_sk2457.txt"
ACTIVE_584_DROP3 = f"{SUB_DIR}/active_584_drop593_627_604.txt"
ACTIVE_573 = f"{SUB_DIR}/active_573_disjoint.txt"
ACTIVE_568 = f"{SUB_DIR}/active_568_drop5.txt"

OUT_DIR = f"{CAMPAIGN_DIR}/bandit_runs"
SUMMARY_JSON = f"{CAMPAIGN_DIR}/bandit_summary.json"
RUNNER_LOG = f"{CAMPAIGN_DIR}/bandit_runner.log"

IT_RE = re.compile(
    r"\[it=(\d+)\s+([^\]]+)\]\s+viol=\s*(\d+).*?pairs=\s*(\d+)\s*\|\s*R=\s*(\d+)"
)


def log_msg(msg):
    ts = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    line = f"[{ts}] {msg}"
    print(line, flush=True)
    with open(RUNNER_LOG, "a") as f:
        f.write(line + "\n")


def prewarm_caches():
    os.makedirs(OUT_DIR, exist_ok=True)
    for pat in ("spoke_ub_cache_s*.json", "base_cp_s*.json"):
        for src in glob.glob(os.path.join(CAMPAIGN_DIR, pat)):
            dst = os.path.join(OUT_DIR, os.path.basename(src))
            if not os.path.exists(dst):
                shutil.copy2(src, dst)


def build_portfolio(threads_per_worker):
    jobs = [
        {
            "name": "c584_sk2457_boxatoms",
            "active": ACTIVE_584_SK2457,
            "base": BASE_MC_587_259,
            "extra": ["--max-rule-weight", "42", "--b2-cap", "128", "--scan-b2-cap", "24"],
        },
        {
            "name": "c584_r670_compress",
            "active": ACTIVE_584_SK2457,
            "base": BASE_584_R670,
            "extra": ["--unlock-base", "--compress-base", "--max-rule-weight", "84", "--b2-cap", "64", "--scan-b2-cap", "16"],
        },
        {
            "name": "c584_sk2457_chiral",
            "active": ACTIVE_584_SK2457,
            "base": BASE_MC_587_259,
            "extra": ["--allow-chiral", "--max-rule-weight", "42", "--b2-cap", "96", "--scan-b2-cap", "24"],
        },
        {
            "name": "c584_sk2457_unlocked_chiral",
            "active": ACTIVE_584_SK2457,
            "base": BASE_MC_587_259,
            "extra": ["--unlock-base", "--allow-chiral", "--max-rule-weight", "42", "--b2-cap", "64", "--scan-b2-cap", "16"],
        },
        {
            "name": "c584_drop3_boxatoms",
            "active": ACTIVE_584_DROP3,
            "base": BASE_MC_587_259,
            "extra": ["--max-rule-weight", "42", "--b2-cap", "96", "--scan-b2-cap", "24"],
        },
        {
            "name": "c584_drop3_unlocked_chiral",
            "active": ACTIVE_584_DROP3,
            "base": BASE_MC_587_259,
            "extra": ["--unlock-base", "--allow-chiral", "--max-rule-weight", "42", "--b2-cap", "64", "--scan-b2-cap", "16"],
        },
        {
            "name": "c573_unlocked_chiral",
            "active": ACTIVE_573,
            "base": BASE_MC_587_259,
            "extra": ["--unlock-base", "--allow-chiral", "--max-rule-weight", "84", "--b2-cap", "64", "--scan-b2-cap", "16"],
        },
        {
            "name": "c568_unlocked_chiral",
            "active": ACTIVE_568,
            "base": BASE_MC_587_259,
            "extra": ["--unlock-base", "--allow-chiral", "--max-rule-weight", "140", "--b2-cap", "64", "--scan-b2-cap", "16"],
        },
    ]
    for j in jobs:
        nm = j["name"]
        j["out_rules"] = f"{OUT_DIR}/rules_{nm}.txt"
        j["work_cuts"] = f"{OUT_DIR}/cuts_{nm}.jsonl"
        j["farkas_out"] = f"{OUT_DIR}/farkas_{nm}.json"
        j["log_path"] = f"{OUT_DIR}/{nm}.log"
        j["cmd"] = [
            sys.executable, BENDERS_PY,
            "--base-rules", j["base"],
            "--target-scale", "420",
            "--active", j["active"],
            "--out-rules", j["out_rules"],
            "--work-cuts", j["work_cuts"],
            "--farkas-out", j["farkas_out"],
            "--max-iters", "100",
            "--max-cuts-per-iter", "2000",
            "--split-batch", "40",
            "--max-split-rounds", "150",
            "--threads", str(threads_per_worker),
            "--tag-prefix", f"BD_{nm[:8].upper()}",
        ] + j["extra"]
    return jobs


def parse_progress(log_path):
    if not os.path.exists(log_path):
        return None
    last = None
    with open(log_path, "r", errors="replace") as f:
        for line in f:
            m = IT_RE.search(line)
            if m:
                last = {
                    "it": int(m.group(1)),
                    "stage": m.group(2).strip(),
                    "viol": int(m.group(3)),
                    "pairs": int(m.group(4)),
                    "R": int(m.group(5)),
                }
    return last


def run_strict_audit(rules_path, active_path, audit_log_path, threads=4):
    cmd = [
        FAST_3B_BIN, "--mode", "sep",
        "--pool", POOL_TXT, "--rules", rules_path, "--active", active_path,
        "--cuts-out", audit_log_path + ".cuts.jsonl", "--threads", str(threads),
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    out = (p.stdout or "") + "\n" + (p.stderr or "")
    with open(audit_log_path, "w") as f:
        f.write(out)
    m = re.search(
        r"SEP3B_RESULT\s+rc=(\d+)\s+scale=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+"
        r"violated=(\d+)\s+thin=(\d+)\s+max_cp=([^\s]+)\s+lambda_star=([^\s]+)\s+tail_d0=(\d+)",
        out,
    )
    if not m:
        return {"rc": p.returncode, "verified_pass": False}
    res = {
        "rc": p.returncode, "sep_rc": int(m.group(1)), "scale": int(m.group(2)),
        "parts": int(m.group(3)), "active_cfgs": int(m.group(4)),
        "violated": int(m.group(5)), "thin": int(m.group(6)),
        "max_cp": float(m.group(7)), "lambda_star": float(m.group(8)),
        "tail_d0": int(m.group(9)),
    }
    res["verified_pass"] = (
        res["rc"] == 0 and res["sep_rc"] == 0 and res["violated"] == 0
        and res["thin"] == 0 and res["tail_d0"] <= 17
    )
    return res


def save_summary(completed, active_jobs, queue):
    data = {
        "updated_at": datetime.datetime.now().isoformat(),
        "running": [
            {"name": j["name"], "pid": j["proc"].pid, "last": j.get("last"), "best_viol": j.get("best_viol")}
            for j in active_jobs
        ],
        "queued": [j["name"] for j in queue],
        "completed": completed,
    }
    tmp = SUMMARY_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(data, f, indent=2)
    os.replace(tmp, SUMMARY_JSON)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--threads-per-worker", type=int, default=2)
    parser.add_argument("--poll-secs", type=int, default=30)
    parser.add_argument("--max-pairs", type=int, default=300000)
    parser.add_argument("--stall-iters", type=int, default=25)
    args = parser.parse_args()

    prewarm_caches()
    queue = build_portfolio(args.threads_per_worker)
    active_jobs = []
    completed = []

    log_msg(f"Bandit Runner v2 initialized: workers={args.workers}, threads/worker={args.threads_per_worker}, jobs={len(queue)}")

    while queue or active_jobs:
        while queue and len(active_jobs) < args.workers:
            j = queue.pop(0)
            flog = open(j["log_path"], "w")
            j["flog"] = flog
            j["t0"] = time.time()
            j["best_viol"] = 10**9
            j["best_it"] = 0
            j["proc"] = subprocess.Popen(j["cmd"], stdout=flog, stderr=subprocess.STDOUT, text=True)
            active_jobs.append(j)
            log_msg(f"STARTED {j['name']} (pid={j['proc'].pid})")

        time.sleep(args.poll_secs)

        still_running = []
        for j in active_jobs:
            rc = j["proc"].poll()
            last = parse_progress(j["log_path"])
            j["last"] = last
            pruned_reason = None

            if rc is None and last is not None:
                if last["viol"] < j["best_viol"]:
                    j["best_viol"] = last["viol"]
                    j["best_it"] = last["it"]
                if last["pairs"] > args.max_pairs:
                    pruned_reason = f"pairs={last['pairs']} > {args.max_pairs}"
                elif last["it"] - j["best_it"] >= args.stall_iters:
                    pruned_reason = f"stalled {args.stall_iters} iters at best_viol={j['best_viol']}"

                if pruned_reason:
                    log_msg(f"PRUNING {j['name']} ({pruned_reason})")
                    j["proc"].terminate()
                    try:
                        j["proc"].wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        j["proc"].kill()
                    rc = -15

            if rc is not None:
                j["flog"].close()
                dt = round(time.time() - j["t0"], 2)
                rec = {
                    "name": j["name"],
                    "rc": rc,
                    "pruned_reason": pruned_reason,
                    "elapsed_s": dt,
                    "last": last,
                }
                if rc == 0 and os.path.exists(j["out_rules"]):
                    audit = run_strict_audit(j["out_rules"], j["active"], j["log_path"] + ".audit.log")
                    rec["audit"] = audit
                    log_msg(f"FINISHED {j['name']} rc=0 ({dt}s) -> verified_pass={audit.get('verified_pass')} C={audit.get('active_cfgs')} R={audit.get('parts')}")
                else:
                    log_msg(f"FINISHED {j['name']} rc={rc} ({dt}s) last={last}")
                completed.append(rec)
            else:
                still_running.append(j)

        active_jobs = still_running
        save_summary(completed, active_jobs, queue)

    log_msg("=== ALL BANDIT PORTFOLIO JOBS COMPLETED ===")


if __name__ == "__main__":
    main()
