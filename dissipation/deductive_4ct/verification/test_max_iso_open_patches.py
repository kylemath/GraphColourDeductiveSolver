#!/usr/bin/env python3
"""1. Compute exact max single-edge transfer f(u -> w) in synth_rules_588.txt.
2. Search for an explicit active_588-free (or RSST-633-free) open planar patch S with I(S) = K(S)/|d^+ S| > 1/2
   (or > 1/3 in pure {5,6,7})!"""
import sys
from fractions import Fraction

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as ami

cfgs_633, cfgs_588, active_588, pool_all = ami.load_compiled_configs()

# Test 1: Can we take Honeycomb Torus {5, 12} (which has ZERO RSST-633 hits!) or modify S42 / S162?!
# WAIT A SECOND!!
# Look at S42 (`Goldberg S42`: 12 deg-5 vertices, 30 deg-6 vertices; hits ONLY `id=6` in active_588!).
# In our NC1 check (`S42_open_disk_35`), removing ONE deg-6 vertex from S42 gave a 35-vertex `{5,6}` pocket with K=10, |d^+S|=16 (I(S)=5/8).
# Why did `S42_open_disk_35` hit `id=6`? Because the deg-6 vertices had ONLY {5, 6} neighbors!
# NOW WHAT IF WE SUBDIVIDE / EXPAND JUST ENOUGH `deg 6` VERTICES OF S42 (OR S162!) INTO `deg 12` VERTICES (OR INSERT `deg 12` CAPS INTO TRIANGLES OF S162!)
# SO THAT **EVERY** `deg 6` VERTEX TOUCHES AT LEAST ONE `deg 12` VERTEX — KILLING ALL `{1, 3, 6, 18, 20}` HITS AND ALL `RSST 633` HITS!!
# WAIT A SECOND!!
# STOP AND TEST THAT IDEA ON S42 / S162 / ICOSAHEDRON RIGHT NOW!!
# Wait: on a closed sphere S^2, we proved NO delta>=5 triangulation can be RSST-633-free!
# WHY?! Because if you insert a `deg 12` vertex inside a triangle, you add +1 vertex of degree 12 (curvature -6),
# wait: stellating a triangle adds 1 vertex of degree **3** (not 12!). To make it degree 12, you have to put vertices inside — which adds MORE deg-5 vertices by Euler!
# WHAT IF WE DO IT ON AN **OPEN DISK** (where the outer boundary absorbs the negative curvature) OR ON A `{5, 6, 12}` POCKET?!
# Let's check!! Suppose we have a `{5, 6}` pocket with `10` fives and `25` sixes (`K = 10, |d^+ S| = 16`), and we DON'T put `12`s inside `S` — Wait:
# If NO vertex inside `S` has degree >= 7, then ANY interior `deg 6` vertex `w in S` whose ENTIRE 1-ring lies inside `S` is a pure-`{5,6}` wheel!
# If `w` touches a `deg 5` vertex, `{1, 3, 6, 18, 20}` FORBIDS `w` from having a pure-`{5,6}` 1-ring!
# SO EVERY `deg 6` neighbor of a `deg 5` vertex MUST have a neighbor `z` of degree `>= 7`!
# Either `z not in S` (which gives an outgoing boundary edge `(w, z) in d^+ S`!!), OR `z in S` (which Subtracts `deg(z) - 6 >= 1` from `K(S)`!!)!

# WAIT A SECOND!! READ WHAT WE JUST DISCOVERED!!
# Let's test if `z in S` (say `deg(z) = 7` or `8` or `12` inside `S`!) can EVER beat `1/2` (or `1/3` in `{5,6,7}`)!
# Let's check BOTH by testing:
# (a) Exact max single-edge flow in `synth_rules_588.txt`!
#     Wait: if `synth_rules_588.txt` has max net edge flow `f(u -> w) <= C_max` (in unit curvature), then for ANY `active_588`-free pocket `S`,
#     `K(S) <= C_max * |d^+ S|`, so `I(S) <= C_max` IS A MATHEMATICAL THEOREM!!
#     Let's check what `C_max` of `synth_rules_588.txt` actually is on `world_567_7_std.pkl`!

import pickle
world = pickle.load(open("/Users/fulkanjou/GraphColour/dissipation/w16/data/world_567_7_std.pkl", "rb"))
print("world keys:", list(world.keys()) if isinstance(world, dict) else type(world))

# Also let's try random/greedy local search to maximize I(S) = K(S)/|d^+ S| over ALL subsets S of:
# 1) P1, P2, P3, P4 (restricted to the RSST-633-free / active_588-free `region`, NOT the south pole cap!)
patches = ami.build_stitched_567_benchmark_patches(cfgs_633, cfgs_588, pool_all)
for name, p in patches.items():
    rot = p["rot"]
    reg = p["region"]
    iso = ami.exact_max_isoperimetric_subset(rot, reg)
    print(f"{name} (region={len(reg)}): exact max I(S) = {iso['max_ratio_frac']} ({iso['max_ratio_float']:.6f}), |S*|={iso['subset_size']}, K={iso['K']}, perim={iso['perim']}")
    core_iso = ami.exact_max_isoperimetric_subset(rot, p["core"])
    print(f"  core ({len(p['core'])}): exact max I(S) = {core_iso['max_ratio_frac']} ({core_iso['max_ratio_float']:.6f}), |S*|={core_iso['subset_size']}, K={core_iso['K']}, perim={core_iso['perim']}")
