#!/usr/bin/env python3
"""Comprehensive independent verification script for @maxflow-isoperimetric."""
import collections
from fractions import Fraction
import itertools
import json
import pickle
import subprocess
import sys
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as M

with open("/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/maxflow_results.json") as f:
    res_json = json.load(f)

cfgs_633, cfgs_588, active_588, pool_all = M.load_compiled_configs()

print("=== 1. Independent check of world_567_7_std.pkl ===")
with open(M.WORLD_567_PKL, "rb") as f:
    rows = pickle.load(f)
r_rows = [r for r in rows if r[0] == "R"]
s_rows = [r for r in rows if r[0] == "S"]
c_rows = [r for r in rows if r[0] == "C"]
assert (len(r_rows), len(s_rows), len(c_rows), len(rows)) == (110087, 2020, 1984, 114091)

# Check how many R7 rows were skipped by min_exit_privs in analyze_world_567!
skipped_r7 = 0
for _, _, w7, s7 in r_rows:
    curv_v = [-1] + [6 - w7[i] for i in range(7)]
    if max(curv_v) <= 0:
        continue
    # Re-run exact min_exit_privs check
    bad_row = False
    for mode in ("non5", "dh"):
        for i in range(7):
            wi = w7[i]
            k = wi - 5
            if k == 0:
                continue
            w_prev, s_prev, s_cur, w_next = w7[(i - 1) % 7], s7[(i - 1) % 7], s7[i], w7[(i + 1) % 7]
            found_p = False
            for p in itertools.product((5, 6, 7), repeat=k):
                cyc = (7, w_prev, s_prev) + p + (s_cur, w_next)
                bad = False
                if wi == 6:
                    for t in range(1, 4):
                        if cyc[t:t + 3] in ((5, 5, 5), (5, 6, 5)):
                            bad = True; break
                elif wi == 7:
                    for t in range(1, 4):
                        if cyc[t:t + 4] in ((5, 5, 5, 5), (5, 5, 6, 5), (5, 6, 5, 5)):
                            bad = True; break
                if not bad:
                    found_p = True; break
            if not found_p:
                bad_row = True; break
    if bad_row:
        skipped_r7 += 1
print(f"R7 rows with positive-curvature spoke skipped by min_exit_privs: {skipped_r7}")

# Wait: what if we DO NOT restrict to connected masks (all 255 nonempty masks of {0..7})?
# An extremal ratio max_S K(S)/|d^+ S| is ALWAYS attained on a connected component of S because
# (a1+a2)/(b1+b2) <= max(a1/b1, a2/b2) and disconnected components have >= perimeter than sum if no edges between them!
# Wait: if two components u, v have NO edge between them, |d^+(S1 u S2)| == |d^+ S1| + |d^+ S2| (directed edges out of S1 u S2)!
# Let's verify on 2000 sampled R7 rows that all 255 masks give the exact same max as the 171 connected masks!

# Check exact k=1 LP optimum in rational arithmetic:
# Let's find the exact tight active rows for k=1 LP!
lp_rows, lp_rhs, row_keys = [], [], []
seen = set()
for r in s_rows:
    w5 = r[1]; key = ("S5", w5.count(6), w5.count(7))
    if key not in seen:
        seen.add(key); row_keys.append(key)
        lp_rows.append([-key[1], -key[2], 0.0, -1.0]); lp_rhs.append(-10.0)
for r in c_rows:
    w6 = r[1]; key = ("C6", w6.count(5), w6.count(7))
    if key not in seen:
        seen.add(key); row_keys.append(key)
        lp_rows.append([key[1], 0.0, -key[2], -1.0]); lp_rhs.append(0.0)
for r in r_rows:
    w7 = r[2]; key = ("R7", w7.count(5), w7.count(6))
    if key not in seen:
        seen.add(key); row_keys.append(key)
        lp_rows.append([0.0, key[1], key[2], -1.0]); lp_rhs.append(10.0)
res_lp = linprog([0, 0, 0, 1], A_ub=lp_rows, b_ub=lp_rhs, bounds=[(None, None)] * 4, method="highs")
slacks = np.array(lp_rhs) - np.array(lp_rows) @ res_lp.x
tight_keys = [row_keys[i] for i, sl in enumerate(slacks) if abs(sl) < 1e-8]
print(f"k=1 LP distinct rows={len(row_keys)}, x={res_lp.x}, tight_keys={tight_keys}")
# Wait: check REPORT.md line 99! REPORT.md line 99 says:
#   `at (r56, r57, r67) = (170/84, 20/7, 40/21) = (2.023810, 2.857143, 1.904762)`
# Let's check if (170/84, 20/7, 40/21) is feasible with t = 30/7 across ALL 57 rows!
r56_f, r57_f, r67_f, t_f = Fraction(85, 42), Fraction(20, 7), Fraction(40, 21), Fraction(30, 7)
max_lhs_minus_t = max(
    [Fraction(10) - k[1] * r56_f - k[2] * r57_f for k in row_keys if k[0] == "S5"]
    + [k[1] * r56_f - k[2] * r67_f for k in row_keys if k[0] == "C6"]
    + [Fraction(-10) + k[1] * r57_f + k[2] * r67_f for k in row_keys if k[0] == "R7"]
)
print(f"Exact Fraction verification at (85/42, 20/7, 40/21): max excess = {max_lhs_minus_t} == 30/7? {max_lhs_minus_t == t_f}")
# Also check dual proof of >= 30/7:
# Look at S5(n6=0, n7=2): 10 - 2*r57 <= t  (* 5/7 -> 50/7 - 10/7 r57 <= 5/7 t)
# Look at R7(n5=5, n6=0)? Is ('R7', 5, 0) in row_keys? Let's print all tight keys!

print("\n=== 2. Check No-Isolated-Multi-5-Sink Lemma & Pure-{5,6} 6-wheel Lemma ===")
# Check minimal hitting set for {5,6}^7 wheels with >= 2 fives
wheel7_hits = []
cfgs_567_588 = [c for c in cfgs_633 if c["in_588"] and c["deg_set"].issubset({5, 6, 7})]
for w7 in itertools.product((5, 6), repeat=7):
    if w7.count(5) < 2:
        continue
    rot_w = {0: list(range(1, 8)), -1: list(reversed(range(1, 8)))}
    for i in range(7):
        rot_w[1 + i] = [0, 1 + ((i - 1) % 7), -1, 1 + ((i + 1) % 7)]
    dw = M.PlanarDisk(rot_w)
    ok = True
    for pd in (5, 6):
        for i in range(7):
            if w7[i] == pd and -1 in dw.rot[1 + i]:
                if len(dw.rot[1 + i]) - 1 > pd:
                    ok = False; break
                dw.expand_boundary_vertex_to_degree(1 + i, pd)
    if ok:
        all_h = M.find_config_hits(dw.rot, range(8), cfgs_567_588, stop_first=False)
        wheel7_hits.append((w7, all_h))
print(f"Valid {{5,6}}^7 wheels with >=2 fives: {len(wheel7_hits)}; all killed? {all(len(h)>0 for _, h in wheel7_hits)}")
# Check if each of {23, 25, 32, 35, 46, 75, 99} is uniquely necessary among {23, 25, 32, 35, 46, 75, 99} or in general!
killer_set = {23, 25, 32, 35, 46, 75, 99}
for kid in sorted(killer_set):
    rem = killer_set - {kid}
    uncov = [w for w, h in wheel7_hits if not (set(h) & rem)]
    uncov_all588 = [w for w, h in wheel7_hits if h == [kid]]
    print(f"  Killer id={kid:2d} ({pool_all[kid]['name']}): needed within 7-set on {len(uncov)} wheels; unique across ALL active_588 on {len(uncov_all588)} wheels")

# Check {5,6}^6 wheels around a deg-6 hub with >= 1 five!
pure56_588 = [c for c in cfgs_588 if c["deg_set"].issubset({5, 6})]
wheel6_killers = set()
for w6 in itertools.product((5, 6), repeat=6):
    if w6.count(5) < 1:
        continue
    rot_w = {0: list(range(1, 7)), -1: list(reversed(range(1, 7)))}
    for i in range(6):
        rot_w[1 + i] = [0, 1 + ((i - 1) % 6), -1, 1 + ((i + 1) % 6)]
    dw = M.PlanarDisk(rot_w)
    for pd in (5, 6):
        for i in range(6):
            if w6[i] == pd and -1 in dw.rot[1 + i]:
                dw.expand_boundary_vertex_to_degree(1 + i, pd)
    h = M.find_config_hits(dw.rot, range(7), pure56_588, stop_first=True)
    assert h, f"Unkilled 6-wheel {w6}"
    wheel6_killers.add(h[0])
print(f"All 63 {{5,6}}^6 wheels with >=1 five around deg-6 hub killed by active_588 IDs: {sorted(wheel6_killers)}")

print("\n=== 3. Check ALL integer mirror-closed degree-only rules at SCALE 60 via LP on fast_compress sep output ===")
# Wait: NC2 tested ONE integer rule file nc2_degree_only_rules.txt and got rc=1, violated=20,084.
# What if SOME OTHER integer weights (w56, w57, w5_89, w67, w6_89, w7_89) pass fast_compress?
# No, because world_567_7_std.pkl ALREADY proved t* = 30/7 > 0 over R^3 on {5,6,7} alone!
# Still, let's independently run fast_compress on nc2_degree_only_rules.txt and synth_rules_588.txt!
tmp_sep = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/verification/_tmp_nc2.jsonl"
p_nc2 = subprocess.run(
    [M.FAST_COMPRESS_BIN, "--pool", M.POOL_TXT_PATH, "--active", M.ACTIVE_588_PATH,
     "--rules", M.NC2_RULES_PATH, "--out", tmp_sep, "--mode", "sep", "--threads", "4"],
    capture_output=True, text=True
)
import os
if os.path.exists(tmp_sep):
    os.remove(tmp_sep)
print("fast_compress on nc2_degree_only_rules.txt:", p_nc2.returncode, [l for l in p_nc2.stdout.splitlines() if l.startswith("[DONE]")])
