#!/usr/bin/env python3
import sys
from collections import Counter
from fractions import Fraction

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as ami

cfgs_633, cfgs_588, active_588, pool_all = ami.load_compiled_configs()

g_567_t1, s_567_t1 = ami.build_tree_of_5_triangles_sphere(1, sea_deg=7)
pole_v = max(g_567_t1.keys())
s_comp = set(g_567_t1.keys()) - {pole_v}
print("s_comp degree histogram:", Counter(len(g_567_t1[u]) for u in s_comp))
for u in sorted(g_567_t1):
    if len(g_567_t1[u]) == 5 and u not in s_567_t1:
        print("  EXTRA deg-5 vertex in g_567_t1:", u, "neighbors degs:", [len(g_567_t1[w]) for w in g_567_t1[u]])

print("id=140 keys:", pool_all[140].keys())
print("id=140:", pool_all[140]["id"], pool_all[140]["name"], "m=", pool_all[140]["m"],
      "in_588=", (140 in active_588),
      "degs=", [len(pool_all[140]["rot"][a]) for a in range(pool_all[140]["m"])])
print("id=140 rot:", pool_all[140]["rot"])

# Check ALL patches and trees across their FULL sphere vs check_verts!
patches = ami.build_stitched_567_benchmark_patches(cfgs_633, cfgs_588, pool_all)
for k, p in patches.items():
    rot = p["rot"]
    h633_full = ami.find_config_hits(rot, rot.keys(), cfgs_633)
    h588_full = ami.find_config_hits(rot, rot.keys(), cfgs_588)
    h633_reg = ami.find_config_hits(rot, p["region"], cfgs_633)
    print(f"{k}: region_hits633={h633_reg}, FULL_sphere_hits633={h633_full}, FULL_sphere_hits588={h588_full}")

for t in (1, 2, 5, 6):
    g_t, s_t = ami.build_tree_of_5_triangles_sphere(t, sea_deg=8)
    print(f"tree_8sea t={t}: FULL_sphere_hits633={ami.find_config_hits(g_t, g_t.keys(), cfgs_633)}")

g_cyc12, s_cyc12 = ami.build_12_hole_cycle_sphere(sea_deg=8)
print(f"g_cyc12: FULL_sphere_hits633={ami.find_config_hits(g_cyc12, g_cyc12.keys(), cfgs_633)}")
