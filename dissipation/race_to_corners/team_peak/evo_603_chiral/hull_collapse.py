#!/usr/bin/env python3
"""Greedy hull-collapse of S2 rules around C=602..603, pre-filtered by d=5..6."""
import os
import subprocess
import time

FAST_COMPRESS = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
BASE_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/pareto_points"
WORK_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/evo_603_chiral"


def parse_raw(path):
    rules = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("SCALE") or s.startswith("PARTS") or s.startswith("#"):
                continue
            toks = s.split()
            name = toks[0]
            deg = int(toks[1])
            w = int(toks[2])
            body = [int(x) for x in toks[3:]]
            rules.append((name, deg, w, body))
    return rules


def write_raw(path, rules):
    with open(path, "w") as f:
        f.write("SCALE 60\n")
        f.write(f"PARTS {len(rules)}\n")
        for name, deg, w, body in rules:
            f.write(f"{name} {deg} {w} {' '.join(str(x) for x in body)}\n")


def can_hull(r1, r2):
    _, d1, w1, b1 = r1
    _, d2, w2, b2 = r2
    if d1 != d2 or w1 != w2:
        return None
    if len(b1) != 5 * d1 or len(b2) != 5 * d2:
        return None
    # Check 0s at every 5th position
    if any(b1[5*i+4] != 0 or b2[5*i+4] != 0 for i in range(d1)):
        return None
    # Best cyclic rotation of b2 to minimize hull volume
    best_body = None
    best_cost = 10**9
    for rot in range(d1):
        rb2 = b2[5*rot:] + b2[:5*rot]
        hb = []
        cost = 0
        for i in range(d1):
            for k in (0, 2):
                lo = min(b1[5*i+k], rb2[5*i+k])
                hi = max(b1[5*i+k+1], rb2[5*i+k+1])
                hb.extend([lo, hi])
                cost += (hi - lo) - (b1[5*i+k+1] - b1[5*i+k])
            hb.append(0)
        if cost < best_cost:
            best_cost = cost
            best_body = hb
    return best_cost, (r1[0] + "_m", d1, w1, best_body)


def fast_d6_ok(rules, active_path):
    r_path = os.path.join(WORK_DIR, "_tmp_hull.txt")
    o_path = os.path.join(WORK_DIR, "_tmp_hull.jsonl")
    if os.path.exists(o_path):
        os.remove(o_path)
    write_raw(r_path, rules)
    cmd = [
        FAST_COMPRESS, "--mode", "sep",
        "--pool", POOL_TXT,
        "--rules", r_path,
        "--active", active_path,
        "--out", o_path,
        "--no-cache",
    ]
    out_str = ""
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=2.0)
        out_str = p.stdout or ""
    except subprocess.TimeoutExpired as e:
        out_str = (e.stdout.decode() if isinstance(e.stdout, bytes) else e.stdout) or ""
    d5 = any("d= 5" in l and "violated=     0" in l for l in out_str.splitlines())
    d6 = any("d= 6" in l and "violated=     0" in l for l in out_str.splitlines())
    return d5 and d6


if __name__ == "__main__":
    rules = parse_raw(os.path.join(BASE_DIR, "pareto_drop619_k15_s2_fable_u.txt"))
    active_602 = os.path.join(BASE_DIR, "pareto_drop619_k15_active.txt")
    print(f"Starting with {len(rules)} rules")
    # Try merging mirror pairs first (same prefix[:-1])
    by_pref = {}
    for idx, r in enumerate(rules):
        name = r[0]
        if name.endswith("a") or name.endswith("b"):
            by_pref.setdefault(name[:-1], []).append(idx)
    merged_indices = set()
    new_rules = []
    for pref in list(by_pref.keys()):
        idxs = [i for i, r in enumerate(rules) if r[0][:-1] == pref and (r[0].endswith("a") or r[0].endswith("b"))]
        if len(idxs) == 2:
            res = can_hull(rules[idxs[0]], rules[idxs[1]])
            if res is not None:
                cost, hr = res
                cand = [r for i, r in enumerate(rules) if i not in idxs] + [hr]
                if fast_d6_ok(cand, active_602):
                    rules = cand
                    print(f"Merged pair {pref}: R={len(rules)} (cost={cost})", flush=True)
                    continue
    print(f"After pair pass: R={len(rules)}")
    write_raw(os.path.join(WORK_DIR, "k15_after_pairs.txt"), rules)
