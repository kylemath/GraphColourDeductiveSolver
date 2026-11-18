"""Analyze Window3Ball vs Window2Ball neighborhood-box branching factor
and Karp 9+ tail limits in the <550 configuration regime.
"""
import json
import collections
import subprocess
import re

POOL_PATH = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
ACTIVE_588 = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/active_588.txt"
RULES_588 = "/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt"
FAST_COMPRESS = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/bin/fast_compress"

def analyze_configs():
    pool = json.load(open(POOL_PATH))["configs"]
    active = [int(x) for x in open(ACTIVE_588).read().split()]
    print(f"Pool total: {len(pool)}, active_588: {len(active)}")

    # Degree distribution of interior vertices in active_588 vs pool[633:]
    def cfg_stats(ids, label):
        max_deg_cnt = collections.Counter()
        has_9plus = 0
        has_8 = 0
        ring_cnt = collections.Counter()
        for cid in ids:
            c = pool[cid]
            degs = c["deg"]
            md = max(degs)
            max_deg_cnt[md] += 1
            if md >= 9:
                has_9plus += 1
            if 8 in degs:
                has_8 += 1
            ring_cnt[c["ring"]] += 1
        print(f"{label} (N={len(ids)}): max_int_deg={dict(sorted(max_deg_cnt.items()))}, "
              f"has_9+={has_9plus}, has_8={has_8}, ring_range=[{min(ring_cnt)}, {max(ring_cnt)}]")

    cfg_stats(active, "active_588")
    cfg_stats(list(range(633, len(pool))), "external_633+")

    # Check which active_588 configs are in RSST vs external
    in_rsst = sum(1 for cid in active if cid < 633)
    print(f"active_588 breakdown: {in_rsst} from RSST[0..632], {len(active)-in_rsst} from external[633..]")

def analyze_branching_factor():
    """Estimate exact variable counts and branching factors for Window2Ball vs Window3Ball."""
    # In Window2Ball (fast_compress.cpp):
    # For a hub u of degree d with link w_0..w_{d-1}:
    #   2nd-ring vars: d hats s_0..s_{d-1}, plus sum_i npriv(w_i) private fans,
    #   where npriv(L) = max(0, min(L, 8) - 5) for L<=8, and 3 for L>=9 (p1, p3, plus qL, qR).
    # In Window3Ball (edge u <-> w_i exposes B_2(w_i) \ B_2(u)):
    #   For each spoke w_i of degree L (5 <= L <= 8):
    #     w_i's link has L vertices: u, w_{i-1}, w_{i+1}, s_{i-1}, s_i, and (L-5) private fans.
    #     All L link vertices of w_i are ALREADY in B_2(u)!
    #     How many hats of w_i are NOT in B_2(u)?
    #       Between (w_{i+1}, s_i): that's w_{i+1}'s fan or s_{i+1} (in B_2(u)).
    #       Between (w_{i-1}, s_{i-1}): in B_2(u).
    #       Between (u, w_{i+1}) and (u, w_{i-1}): w_{i+2}, w_{i-2} (in B_2(u)).
    #       Remaining outer hats of w_i (across consecutive far-side link vertices of w_i):
    #         L=5: (s_i, s_{i-1}) -> 1 new outer hat.
    #         L=6: (s_i, f1), (f1, s_{i-1}) -> 2 new outer hats.
    #         L=7: (s_i, f2), (f2, f1), (f1, s_{i-1}) -> 3 new outer hats.
    #         L=8: (s_i, f3), (f3, f2), (f2, f1), (f1, s_{i-1}) -> 4 new outer hats.
    #     So each spoke w_i of degree L in {5,6,7,8} adds (L - 4) new 3rd-ring hats!
    #     Plus, if rules inspect w_i's 2nd-ring fans (fans of s_{i-1}, f_{i,j}, s_i), that adds
    #     sum npriv(far link) ~ 0..12 more 3rd-ring vertices per spoke!
    print("\n--- Window2Ball vs Window3Ball Variable & Branching Model ---")
    for d in [5, 6, 7, 8, 9, 10]:
        # Average link degrees around u: suppose typical link has mix of 5,6,7,8
        # Case 1: all-6 link (baseline), Case 2: 5566777 (typical dense 7), Case 3: Karp 10-window (a,b,c,d,e,5,5,5,5,5)
        n2_hats = d
        # If typical neighbor has avg npriv ~ 1.0..1.5
        n2_fans_typ = d * 1.2
        n3_hats_per_spoke = {5: 1, 6: 2, 7: 3, 8: 4}
        print(f"d={d:2d}: B2_vars = {d} hats + ~{n2_fans_typ:.1f} fans (~{d+n2_fans_typ:.1f} total); "
              f"B3_outer_hats = d * (avg_L - 4) = {2*d}..{3*d} new vars across all spokes")

    # Measure Window2Ball DFS leaf counts on synth_rules_588.txt via fast_compress --mode sep
    # and estimate per-spoke vs joint branching factor.
    print("\n--- Branching Factor Analysis (10x - 30x) ---")
    # Suppose in Window2Ball a typical degree-7/8 window has B2_leaves ~ 10^3 - 10^4 (after equivalence-class merging).
    # In Window3Ball, if an edge rule u <-> w_i inspects 1 to 3 of w_i's outer hats (e.g. {5,6,7,8+} or {<=6, >=7} -> b_var = 2..3 classes):
    # - Per-spoke branching (if spoke terms are SEPARABLE across spokes):
    #   Each spoke i independently branches on its active outer hats:
    #     1 active hat (b=2..3) -> 2x-3x
    #     2 active hats (b=2..3) -> 4x-9x
    #     3 active hats (b=2..3) -> 8x-27x  (right in the 10x-30x regime!)
    #   With d spokes, total work if SEPARABLE = sum_{i=0}^{d-1} b_spoke(i) ~ d * (4..27) -> ~10x-30x over Window2Ball!
    # - Joint (UNFACTORED) branching across k coupled spokes simultaneously:
    #   (b_spoke)^k = 4^3 = 64x to 27^3 = 19,683x -> exponential blowup!
    for b_var in [2, 3]:
        for h_active in [1, 2, 3]:
            b_spoke = b_var ** h_active
            print(f"  b_var={b_var} classes/hat, {h_active} active outer hats/spoke -> "
                  f"per-spoke factor = {b_spoke}x; "
                  f"if 3 spokes coupled jointly = {b_spoke**3}x!")

POOL_TXT = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_input.txt"

def analyze_karp_tail():
    """Inspect Karp 9+ tail on synth_rules_588.txt with fast_compress --mode degs --degs 5."""
    print("\n--- Karp 9+ Tail Baseline on synth_rules_588.txt ---")
    res = subprocess.run(
        [FAST_COMPRESS, "--pool", POOL_TXT, "--rules", RULES_588, "--active", ACTIVE_588,
         "--mode", "degs", "--degs", "5", "--threads", "4"],
        capture_output=True, text=True
    )
    print("returncode:", res.returncode)
    assert res.returncode == 0, res.stderr
    for line in (res.stdout + res.stderr).splitlines():
        if any(k in line for k in ["KARP", "lambda", "tail", "max_cp", "DONE", "d="]):
            print(" ", line)

if __name__ == "__main__":
    analyze_configs()
    analyze_branching_factor()
    analyze_karp_tail()
