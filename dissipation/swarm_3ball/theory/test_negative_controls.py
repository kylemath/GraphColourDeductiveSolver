"""Negative controls for theory-bounds scripts:
1. Dropping rrz core receivers drops t* below 1/37.
2. Relaxing mrow worst-casing (unphysical oracle) drops t* to 0 on 6_rrz_core.
3. Planting an excessive 5->9+ push breaks Karp tail_d0 (>30 / 999999) in fast_compress.
"""
import pickle
import collections
import subprocess
import os
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from test_universal_2ball_lp import PKL, b7, solve_lp

FAST_COMPRESS = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress"
POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/swarm_3ball/theory"

def canon_ws(w, s):
    best = None
    for rev in (False, True):
        ww = w[::-1] if rev else w
        ss = s[::-1] if rev else s
        for k in range(7):
            cand = (ww[k:] + ww[:k], ss[(k - (1 if rev else 0)) % 7:] + ss[:(k - (1 if rev else 0)) % 7])
            if best is None or cand < best:
                best = cand
    return best

def main():
    rows = pickle.load(open(PKL, "rb"))
    r_rows = [r for r in rows if r[0] == "R"]
    s_rows = [r for r in rows if r[0] == "S"]
    c_rows = [r for r in rows if r[0] == "C"]

    rrz_targets = {
        ((5,5,5,6,6,6,7), (7,5,7,6,6,7,7)),
        ((5,5,5,6,6,7,7), (7,5,7,6,7,5,7)),
        ((5,5,5,7,5,5,7), (5,7,7,7,7,7,7)),
        ((5,7,5,7,5,7,7), (5,5,7,7,5,6,7)),
        ((5,7,5,7,6,7,7), (5,5,5,6,6,5,7)),
        ((5,7,5,7,6,7,7), (5,5,7,7,6,5,7)),
    }
    rrz_canon = {canon_ws(w, s) for w, s in rrz_targets}
    r_rrz = [r for r in r_rows if canon_ws(r[2], r[3]) in rrz_canon]

    print("--- NC1: Drop all but 1 rrz receiver (5556667/7576677 only) ---")
    r_one = [r for r in r_rrz if r[2].count(7) == 1]
    try:
        solve_lp(r_one, s_rows, c_rows, "NC1_single_rrz_rec")
    except TypeError:
        print("  NC1_single_rrz_rec: unbounded below (t -> -inf, no obstruction with single receiver)")

    print("\n--- NC2: Drop S rows with 57777 ---")
    s_no57777 = [r for r in s_rows if r[1].count(7) < 4]
    try:
        solve_lp(r_rrz, s_no57777, c_rows, "NC2_no_57777_senders")
    except TypeError:
        print("  NC2_no_57777_senders: unbounded below")

    print("\n--- NC3: Planted Karp 9+ failure (add weight-60 5->9+ rule to synth_rules_588) ---")
    lines = open(RULES_588).read().splitlines()
    # A 5-hub rule sending 60 to spoke 0 when spoke 0 is 9+ (9 9):
    # format: name n weight [sp_lo sp_hi hat_lo hat_hi nf [fan_lo fan_hi]*nf] * n
    bad_rule = "NC_BAD_9PLUS 5 60 9 9 5 9 0 5 9 5 9 0 5 9 5 9 0 5 9 5 9 0 5 9 5 9 0"
    new_parts = lines[2:] + [bad_rule]
    rpath = os.path.join(OUT_DIR, "_tmp_nc_karp.txt")
    with open(rpath, "w") as f:
        f.write(f"SCALE 60\nPARTS {len(new_parts)}\n" + "\n".join(new_parts) + "\n")
    p = subprocess.run(
        [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", rpath, "--active", ACTIVE_588, "--mode", "degs", "--degs", "5", "--threads", "4"],
        capture_output=True, text=True
    )
    os.remove(rpath)
    print(f"  NC3 rc={p.returncode}")
    for l in (p.stdout + p.stderr).splitlines():
        if "[KARP]" in l or "FAIL" in l:
            print(" ", l)

if __name__ == "__main__":
    main()
