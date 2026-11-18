#!/usr/bin/env python3
"""Unsupervised Bottom-Left Campaign Runner (v3 — Patched Benders Solver with Elastic IIS).

Uses `valley_fast_benders_patched.py`:
  1. Preserves the exact trajectory that reached `viol=12 {5: 7, 6: 5}` (`R=603`) at `it=34` on
     `active_584_sk2457.txt`, and only force-keeps `ub_sub <= 0` children when a leaf in `seen_leaves`
     is re-emitted as violated by `cached_sep_3b` (or has `parent_ub_base <= 0`).
  2. Replaces `y_res` with the exact Phase-I Elastic Slack IIS finder on the full `[-A_leaf; A_karp]`
     matrix (`find_infeasible_support_rows`), eliminating `lbs[i] == 0` dual hijacking.
  3. Fixes active-pool paths in `/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586/`.
"""
import datetime
import json
import os
import re
import subprocess
import sys
import time

CAMPAIGN_DIR = "/Users/fulkanjou/GCOct26/overnight_campaign"
PURE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/pure529"
SUB_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_valley/sub586"
PEAK_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules"
ENGINE_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/engine"

BENDERS_PY = f"{CAMPAIGN_DIR}/valley_fast_benders_patched.py"
FAST_3B_BIN = f"{ENGINE_DIR}/fast_compress_3b"
POOL_TXT = f"{ENGINE_DIR}/full_pool.txt"

BASE_MC_587_259 = f"{PEAK_DIR}/tier_mc_hull_c587_259.txt"

ACTIVE_584_DROP3 = f"{SUB_DIR}/active_584_drop593_627_604.txt"
ACTIVE_584_SK2457 = f"{SUB_DIR}/active_584_sk2457.txt"
ACTIVE_573 = f"{SUB_DIR}/active_573_disjoint.txt"
ACTIVE_568 = f"{SUB_DIR}/active_568_drop5.txt"

STATUS_JSON = f"{CAMPAIGN_DIR}/campaign_status.json"
MASTER_LOG = f"{CAMPAIGN_DIR}/campaign_master.log"


def log_msg(msg):
    ts = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    line = f"[{ts}] {msg}"
    print(line, flush=True)
    with open(MASTER_LOG, "a") as f:
        f.write(line + "\n")


def save_status(state):
    tmp = STATUS_JSON + ".tmp"
    with open(tmp, "w") as f:
        json.dump(state, f, indent=2)
    os.replace(tmp, STATUS_JSON)


def run_strict_audit(rules_path, active_path, audit_log_path, threads=8):
    cmd = [
        FAST_3B_BIN,
        "--mode", "sep",
        "--pool", POOL_TXT,
        "--rules", rules_path,
        "--active", active_path,
        "--cuts-out", audit_log_path + ".cuts.jsonl",
        "--threads", str(threads),
    ]
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = round(time.time() - t0, 2)
    out = (p.stdout or "") + "\n" + (p.stderr or "")
    with open(audit_log_path, "w") as f:
        f.write(out)

    m = re.search(
        r"SEP3B_RESULT\s+rc=(\d+)\s+scale=(\d+)\s+parts=(\d+)\s+active_cfgs=(\d+)\s+"
        r"violated=(\d+)\s+thin=(\d+)\s+max_cp=([^\s]+)\s+lambda_star=([^\s]+)\s+tail_d0=(\d+)",
        out,
    )
    info = {"rc": p.returncode, "elapsed_s": dt}
    if m:
        info.update({
            "sep_rc": int(m.group(1)),
            "scale": int(m.group(2)),
            "parts": int(m.group(3)),
            "active_cfgs": int(m.group(4)),
            "violated": int(m.group(5)),
            "thin": int(m.group(6)),
            "max_cp": float(m.group(7)),
            "lambda_star": float(m.group(8)),
            "tail_d0": int(m.group(9)),
        })
    return info


def run_stage(stage_name, cmd, stage_log_path, rules_out, active_path, state):
    log_msg(f"=== STARTING {stage_name} ===")
    log_msg(f"CMD: {' '.join(cmd)}")
    state["current_stage"] = stage_name
    state["updated_at"] = datetime.datetime.now().isoformat()
    save_status(state)

    t0 = time.time()
    with open(stage_log_path, "w") as flog:
        flog.write(f"=== CMD START {datetime.datetime.now().isoformat()} ===\n")
        flog.write(" ".join(cmd) + "\n\n")
        flog.flush()
        proc = subprocess.Popen(cmd, stdout=flog, stderr=subprocess.STDOUT, text=True)
        rc = proc.wait()
    dt = round(time.time() - t0, 2)

    rec = {
        "stage": stage_name,
        "rc": rc,
        "elapsed_s": dt,
        "rules_out": rules_out,
        "active_path": active_path,
        "log_path": stage_log_path,
        "completed_at": datetime.datetime.now().isoformat(),
    }

    if rc == 0 and os.path.exists(rules_out):
        audit_log = stage_log_path + ".strict_audit.log"
        log_msg(f"[{stage_name}] Solver returned rc=0 ({dt}s). Running independent strict fast_compress_3b audit...")
        audit = run_strict_audit(rules_out, active_path, audit_log, threads=8)
        rec["strict_audit"] = audit
        if (
            audit.get("rc") == 0
            and audit.get("sep_rc") == 0
            and audit.get("violated") == 0
            and audit.get("thin") == 0
            and audit.get("tail_d0", 99) <= 17
        ):
            rec["verified_pass"] = True
            c_val = audit["active_cfgs"]
            r_val = audit["parts"]
            log_msg(
                f"*** [{stage_name}] STRICT VERIFIED PASS: C={c_val}, R={r_val}, "
                f"scale={audit['scale']}, max_cp={audit['max_cp']}, tail_d0={audit['tail_d0']} ***"
            )
            best = state.get("best_verified_by_C", {}).get(str(c_val))
            if best is None or r_val < best["R"]:
                state.setdefault("best_verified_by_C", {})[str(c_val)] = {
                    "C": c_val,
                    "R": r_val,
                    "rules_path": rules_out,
                    "active_path": active_path,
                    "stage": stage_name,
                    "audit": audit,
                }
        else:
            rec["verified_pass"] = False
            log_msg(f"[{stage_name}] Audit did not pass strictly: {audit}")
    else:
        rec["verified_pass"] = False
        log_msg(f"[{stage_name}] Finished with rc={rc} in {dt}s.")

    state.setdefault("stages", []).append(rec)
    state["updated_at"] = datetime.datetime.now().isoformat()
    save_status(state)
    return rec


def main():
    os.makedirs(CAMPAIGN_DIR, exist_ok=True)
    for p in (ACTIVE_584_DROP3, ACTIVE_584_SK2457, ACTIVE_573, ACTIVE_568, BASE_MC_587_259):
        assert os.path.exists(p), f"Missing required file: {p}"

    state = {}
    if os.path.exists(STATUS_JSON):
        try:
            state = json.load(open(STATUS_JSON))
        except Exception:
            state = {}
    state.setdefault("campaign_started_at", datetime.datetime.now().isoformat())
    state["patched_v3_relaunch_at"] = datetime.datetime.now().isoformat()
    state.setdefault("best_verified_by_C", {})
    state.setdefault("stages", [])
    save_status(state)

    log_msg("Launching Patched v3 Bottom-Left Campaign (Stage 2C -> Stage 1B -> Stage 4 -> Stage 5)")

    # Stage 2C: C=584 (active_584_sk2457.txt) from mirror-closed R=259 with b2-cap=128 + Elastic IIS + force_keep_le0 on repeat cuts
    s2c_rules = f"{CAMPAIGN_DIR}/rules_stage2c_c584_sk2457_from_mc259.txt"
    s2c_cuts = f"{CAMPAIGN_DIR}/cuts_stage2c_c584_sk2457_from_mc259.jsonl"
    s2c_farkas = f"{CAMPAIGN_DIR}/farkas_stage2c_c584_sk2457_from_mc259.json"
    s2c_log = f"{CAMPAIGN_DIR}/stage2c_c584_sk2457_from_mc259.log"
    cmd_s2c = [
        sys.executable, BENDERS_PY,
        "--base-rules", BASE_MC_587_259,
        "--target-scale", "420",
        "--active", ACTIVE_584_SK2457,
        "--out-rules", s2c_rules,
        "--work-cuts", s2c_cuts,
        "--farkas-out", s2c_farkas,
        "--max-rule-weight", "42",
        "--max-iters", "120",
        "--b2-cap", "128",
        "--scan-b2-cap", "32",
        "--max-cuts-per-iter", "3000",
        "--split-batch", "40",
        "--max-split-rounds", "150",
        "--threads", "8",
        "--tag-prefix", "OV2C_584",
    ]
    run_stage("stage2c_c584_sk2457_from_mc259", cmd_s2c, s2c_log, s2c_rules, ACTIVE_584_SK2457, state)

    # Stage 1B: C=584 (active_584_drop593_627_604.txt) from mirror-closed R=259
    s1b_rules = f"{CAMPAIGN_DIR}/rules_stage1b_c584_drop3_from_mc259.txt"
    s1b_cuts = f"{CAMPAIGN_DIR}/cuts_stage1b_c584_drop3_from_mc259.jsonl"
    s1b_farkas = f"{CAMPAIGN_DIR}/farkas_stage1b_c584_drop3_from_mc259.json"
    s1b_log = f"{CAMPAIGN_DIR}/stage1b_c584_drop3_from_mc259.log"
    cmd_s1b = [
        sys.executable, BENDERS_PY,
        "--base-rules", BASE_MC_587_259,
        "--target-scale", "420",
        "--active", ACTIVE_584_DROP3,
        "--out-rules", s1b_rules,
        "--work-cuts", s1b_cuts,
        "--farkas-out", s1b_farkas,
        "--max-rule-weight", "42",
        "--max-iters", "120",
        "--b2-cap", "128",
        "--scan-b2-cap", "24",
        "--max-cuts-per-iter", "2500",
        "--split-batch", "40",
        "--max-split-rounds", "150",
        "--threads", "8",
        "--tag-prefix", "OV1B_584",
    ]
    run_stage("stage1b_c584_drop3_from_mc259", cmd_s1b, s1b_log, s1b_rules, ACTIVE_584_DROP3, state)

    # Stage 4: Push to C=573 (active_573_disjoint.txt)
    best_584 = state.get("best_verified_by_C", {}).get("584", {}).get("rules_path", BASE_MC_587_259)
    s4_rules = f"{CAMPAIGN_DIR}/rules_stage4_c573.txt"
    s4_cuts = f"{CAMPAIGN_DIR}/cuts_stage4_c573.jsonl"
    s4_farkas = f"{CAMPAIGN_DIR}/farkas_stage4_c573.json"
    s4_log = f"{CAMPAIGN_DIR}/stage4_c573.log"
    cmd_s4 = [
        sys.executable, BENDERS_PY,
        "--base-rules", best_584,
        "--target-scale", "420",
        "--active", ACTIVE_573,
        "--out-rules", s4_rules,
        "--work-cuts", s4_cuts,
        "--farkas-out", s4_farkas,
        "--max-rule-weight", "84",
        "--max-iters", "150",
        "--b2-cap", "128",
        "--scan-b2-cap", "24",
        "--max-cuts-per-iter", "2500",
        "--split-batch", "40",
        "--max-split-rounds", "150",
        "--threads", "8",
        "--tag-prefix", "OV_573",
    ]
    run_stage("stage4_c573", cmd_s4, s4_log, s4_rules, ACTIVE_573, state)

    # Stage 5: Push to C=568 (active_568_drop5.txt)
    best_sub = state.get("best_verified_by_C", {}).get("573", {}).get("rules_path", best_584)
    s5_rules = f"{CAMPAIGN_DIR}/rules_stage5_c568.txt"
    s5_cuts = f"{CAMPAIGN_DIR}/cuts_stage5_c568.jsonl"
    s5_farkas = f"{CAMPAIGN_DIR}/farkas_stage5_c568.json"
    s5_log = f"{CAMPAIGN_DIR}/stage5_c568.log"
    cmd_s5 = [
        sys.executable, BENDERS_PY,
        "--base-rules", best_sub,
        "--target-scale", "420",
        "--active", ACTIVE_568,
        "--out-rules", s5_rules,
        "--work-cuts", s5_cuts,
        "--farkas-out", s5_farkas,
        "--max-rule-weight", "140",
        "--max-iters", "150",
        "--b2-cap", "128",
        "--scan-b2-cap", "24",
        "--max-cuts-per-iter", "2500",
        "--split-batch", "40",
        "--max-split-rounds", "150",
        "--threads", "8",
        "--tag-prefix", "OV_568",
    ]
    run_stage("stage5_c568", cmd_s5, s5_log, s5_rules, ACTIVE_568, state)

    state["current_stage"] = "COMPLETED"
    state["completed_at"] = datetime.datetime.now().isoformat()
    save_status(state)
    log_msg("=== PATCHED V3 BOTTOM-LEFT CAMPAIGN COMPLETED ===")


if __name__ == "__main__":
    main()
