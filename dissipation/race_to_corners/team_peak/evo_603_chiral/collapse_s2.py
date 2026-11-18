#!/usr/bin/env python3
"""S2 chiral/mirror-pair rule collapse around Pareto knee C=602..603."""
import os
import subprocess
import sys
import tempfile
import time

FAST_COMPRESS = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
BASE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/pareto_points"
WORK_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/evo_603_chiral"


def parse_rules(path):
    scale = 60
    rules = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            if s.startswith("SCALE"):
                scale = int(s.split()[1])
                continue
            if s.startswith("PARTS"):
                continue
            toks = s.split()
            name = toks[0]
            deg = int(toks[1])
            w = int(toks[2])
            body = [int(x) for x in toks[3:]]
            blocks = []
            cur = []
            for x in body:
                cur.append(x)
                if x == 0:
                    blocks.append(tuple(cur))
                    cur = []
            assert not cur and len(blocks) == deg, f"Bad blocks for {name}: {len(blocks)} vs {deg}"
            rules.append((name, deg, w, blocks))
    return scale, rules


def mirror_rule(rule):
    name, deg, w, blocks = rule
    return (name + "_m", deg, w, list(reversed(blocks)))


def write_rules(path, scale, rules):
    with open(path, "w") as f:
        f.write(f"SCALE {scale}\n")
        f.write(f"PARTS {len(rules)}\n")
        for name, deg, w, blocks in rules:
            flat = " ".join(str(x) for b in blocks for x in b)
            f.write(f"{name} {deg} {w} {flat}\n")


def run_fc(rules_path, active_path, out_path):
    cmd = [
        FAST_COMPRESS,
        "--mode", "sep",
        "--pool", POOL_TXT,
        "--rules", rules_path,
        "--active", active_path,
        "--out", out_path,
        "--no-cache",
    ]
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    viol = -1
    for line in p.stdout.splitlines():
        if "violated=" in line:
            # parse last violated=
            parts = line.split("violated=")[1].split("|")[0].strip()
            viol = int(parts)
    return p.returncode, viol, dt, p.stdout


def check_both(scale, rules, active_path, tag="tmp"):
    r_path = os.path.join(WORK_DIR, f"_{tag}_R.txt")
    m_path = os.path.join(WORK_DIR, f"_{tag}_M.txt")
    o_r = os.path.join(WORK_DIR, f"_{tag}_R.jsonl")
    o_m = os.path.join(WORK_DIR, f"_{tag}_M.jsonl")
    write_rules(r_path, scale, rules)
    rc1, v1, dt1, _ = run_fc(r_path, active_path, o_r)
    if rc1 != 0 or v1 != 0:
        return False, (rc1, v1, dt1), None
    m_rules = [mirror_rule(r) for r in rules]
    write_rules(m_path, scale, m_rules)
    rc2, v2, dt2, _ = run_fc(m_path, active_path, o_m)
    return (rc2 == 0 and v2 == 0), (rc1, v1, dt1), (rc2, v2, dt2)


if __name__ == "__main__":
    scale, rules = parse_rules(os.path.join(BASE_DIR, "pareto_drop619_k15_s2_fable_u.txt"))
    print(f"Loaded {len(rules)} rules, scale={scale}")
    # Check C=602 first
    active_602 = os.path.join(BASE_DIR, "pareto_drop619_k15_active.txt")
    ok, r1, r2 = check_both(scale, rules, active_602, "k15_base")
    print(f"Base k15 (C=602, R={len(rules)}): ok={ok}, R={r1}, M={r2}")
