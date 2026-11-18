#!/usr/bin/env python3
"""Independent verification probe 1 for @maxflow-isoperimetric."""
import sys
import json
from fractions import Fraction

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as M

cfgs_633, cfgs_588, active_588, pool_all = M.load_compiled_configs()

# 1. List all pure {5, 6} configs in RSST 633 and active_588
pure_56_633 = [c for c in cfgs_633 if c["deg_set"].issubset({5, 6})]
print(f"Pure {{5,6}} configs in RSST 633: {len(pure_56_633)}")
for c in pure_56_633:
    print(f"  id={c['id']:3d} in_588={str(c['in_588']):5s} m={c['m']:2d} r={c['ring']:2d} deg={c['deg']}")

# 2. Check I(S) = K(S)/(K(S) + 2r - 6) on ALL 4095 pool configs and dropped_45 configs!
for label, subset in [("RSST 633", pool_all[:633]), ("dropped_45", [pool_all[i] for i in range(633) if i not in active_588]), ("All 4095", pool_all)]:
    best_567 = (Fraction(0, 1), None)
    best_all = (Fraction(0, 1), None)
    for c in subset:
        k_s = sum(6 - d for d in c["deg"])
        if k_s <= 0:
            continue
        r = c["ring"]
        perim = k_s + 2 * r - 6
        rat = Fraction(k_s, perim)
        if set(c["deg"]).issubset({5, 6, 7}) and rat > best_567[0]:
            best_567 = (rat, (c["id"], c["name"], c["m"], r, k_s, perim, c["deg"]))
        if rat > best_all[0]:
            best_all = (rat, (c["id"], c["name"], c["m"], r, k_s, perim, c["deg"]))
    print(f"[{label}] max I(interior) in {{5,6,7}}: {best_567[0]} -> {best_567[1]}")
    print(f"[{label}] max I(interior) overall  : {best_all[0]} -> {best_all[1]}")

# 3. Check exact_max_isoperimetric_subset on all patches P1..P4 (over region, which is RSST-633-free or active_588-free!)
patches = M.build_stitched_567_benchmark_patches(cfgs_633, cfgs_588, pool_all)
for name, p in patches.items():
    lam_core, s_core = M.exact_max_isoperimetric_subset(p["rot"], p["core"])
    lam_reg, s_reg = M.exact_max_isoperimetric_subset(p["rot"], p["region"])
    degs_reg = sorted(len(p["rot"][u]) for u in s_reg)
    print(f"Patch {name}: max I on core={lam_core}, max I on region={lam_reg} (|S|={len(s_reg)}, degs={degs_reg})")
