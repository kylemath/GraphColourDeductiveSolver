#!/usr/bin/env python3
"""Benders MILP solver for C=582 and C=579 (Full-S2: R and mirror(R))."""
import collections as C
import json
import os
import re
import subprocess
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

FAM_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code"
FABLE_CODE = "/Users/fulkanjou/GraphColour/dissipation/families/code/fable"
BEAT_DIR = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633"
T1_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge"
BASECAMP_WORK = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/work"

for p in [FAM_CODE, FABLE_CODE, BEAT_DIR, T1_DIR, BASECAMP_WORK]:
    sys.path.insert(0, p)

os.environ["RULES"] = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
import common, rules_io
import stage2_benders_and_hull as s2

FAST_COMPRESS = f"{BEAT_DIR}/bin/fast_compress"
POOL_TXT = f"{BEAT_DIR}/data/pool_input.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/evo_578_flow"

SEED_254 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_hull_c587_254.txt"
SEED_306 = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/rules/tier_s2_c587_306.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"

ACTIVE_582 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_582.txt"
ACTIVE_579 = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/frontier/active_579_test.txt"


def load_unique_parts(paths):
    seen = set()
    parts = []
    for p in paths:
        _, rparts = rules_io.load_rules_txt(p)
        for tag, h, w, s in rparts:
            cs = tuple(rules_io.clean_slots(s))
            key = (h, w, cs)
            if key not in seen:
                seen.add(key)
                parts.append((tag, h, w, cs))
    return parts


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


def load_jsonl(path):
    res = []
    if os.path.exists(path):
        with open(path) as f:
            for ln in f:
                if ln.strip():
                    res.append(json.loads(ln))
    return res


def write_rules(path, parts, scale_M=60):
    with open(path, "w") as f:
        f.write(f"SCALE {scale_M}\nPARTS {len(parts)}\n")
        for tag, hub, w, slots in parts:
            f.write(s2.format_part_line(tag, hub, w, slots) + "\n")


def benders_for_active(name, apath, init_cuts_jsonl, pool_parts, max_iters=10):
    print(f"\n=== Benders for {name} (pool={len(pool_parts)} parts) ===", flush=True)
    mir_pool_parts = [(t + "_mir", h, w, rules_io.mirror_slots(s)) for t, h, w, s in pool_parts]
    unit_lists = [[p] for p in pool_parts]
    mir_unit_lists = [[p] for p in mir_pool_parts]
    U_n = len(pool_parts)
    costs = np.ones(U_n, dtype=float)

    cuts = []
    init_leaves = load_jsonl(init_cuts_jsonl)
    if init_leaves:
        am_r, _, _ = s2.eval_leaves_on_units(init_leaves, unit_lists)
        for li, r in enumerate(init_leaves):
            d = {ui: float(wval) for ui, wval in am_r[li].items() if wval > 0}
            cuts.append((d, float(r["ub"])))
    print(f"  Loaded {len(cuts)} initial cuts", flush=True)

    rpath = f"{OUT_DIR}/{name}_cand.txt"
    mrpath = f"{OUT_DIR}/{name}_mcand.txt"
    cpath = f"{OUT_DIR}/{name}_cuts.jsonl"
    mcpath = f"{OUT_DIR}/{name}_mcuts.jsonl"

    for it in range(1, max_iters + 1):
        rows, cols, vals, lbs = [], [], [], []
        for ri, (d, lbv) in enumerate(cuts):
            for col, val in d.items():
                if val != 0.0:
                    rows.append(ri)
                    cols.append(col)
                    vals.append(float(val))
            lbs.append(lbv)
        A = csc_matrix((vals, (rows, cols)), shape=(len(cuts), U_n))
        res = milp(
            c=costs,
            integrality=np.ones(U_n, dtype=int),
            bounds=Bounds(0, 1),
            constraints=LinearConstraint(A, np.array(lbs), np.full(len(cuts), np.inf)),
            options={"mip_rel_gap": 0.0},
        )
        if not res.success:
            print(f"  [Iter {it}] MILP INFEASIBLE: {res.message}", flush=True)
            return None
        sel = [i for i in range(U_n) if res.x[i] > 0.5]
        sel_parts = [pool_parts[i] for i in sel]
        write_rules(rpath, sel_parts, scale_M=60)
        mir_parts = [(t + "_mir", h, w, rules_io.mirror_slots(s)) for t, h, w, s in sel_parts]
        write_rules(mrpath, mir_parts, scale_M=60)

        res_r = run_sep(rpath, apath, cpath)
        res_m = run_sep(mrpath, apath, mcpath)
        print(f"  [Iter {it}] R={len(sel_parts)} | R_viol={res_r['violated']} ({res_r['elapsed_s']}s) | M_viol={res_m['violated']} ({res_m['elapsed_s']}s)", flush=True)
        if res_r["violated"] == 0 and res_m["violated"] == 0:
            final_path = f"{OUT_DIR}/rules_{name}_s2_{len(sel_parts)}.txt"
            write_rules(final_path, sel_parts, scale_M=60)
            print(f"  SUCCESS! Saved {final_path}", flush=True)
            return final_path

        new_r = load_jsonl(cpath)
        if new_r:
            am_r, _, _ = s2.eval_leaves_on_units(new_r, unit_lists)
            for li, r in enumerate(new_r):
                d = {ui: float(wval) for ui, wval in am_r[li].items() if wval > 0}
                cuts.append((d, float(r["ub"])))
        new_m = load_jsonl(mcpath)
        if new_m:
            am_m, _, _ = s2.eval_leaves_on_units(new_m, mir_unit_lists)
            for li, r in enumerate(new_m):
                d = {ui: float(wval) for ui, wval in am_m[li].items() if wval > 0}
                cuts.append((d, float(r["ub"])))
    return None


if __name__ == "__main__":
    pool = load_unique_parts([SEED_254, SEED_306, f"{OUT_DIR}/cand_c582_1ball.txt"])
    print(f"Total unique pool parts: {len(pool)}", flush=True)
    benders_for_active("C582", ACTIVE_582, f"{OUT_DIR}/cuts_C582_254.jsonl", pool)
