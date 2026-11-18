#!/usr/bin/env python3
"""Check exact max net transfer f(u -> w) across a single edge in RSST's 32 rules AND synth_rules_588.txt,
and ALSO check whether a pure {5,6,7} active_588-free pocket S can exceed 1/3 or 1/2 when S includes deg 6/7!"""
import sys
from fractions import Fraction

# Wait! In RSST's original 32 discharging rules (Robertson-Sanders-Seymour-Thomas 1997, scale 60 or scale 10):
# A vertex u sends charge ONLY if deg(u) in {5, 6, 7, 8}? No, in RSST 1997 ONLY deg 5 vertices send charge?
# No, in RSST 1997 rules send charge between neighbors (and across shared triangles = 2 neighbor edges!).
# In Window2Ball (`synth_rules_588.txt`, SCALE 60, where curvature is 60*(6 - deg v)):
with open("/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt") as f:
    lines = [ln.strip() for ln in f if ln.strip()][2:]

by_hub = {5: [], 6: [], 7: [], 8: []}
for ln in lines:
    toks = ln.split()
    tag, d, w = toks[0], int(toks[1]), int(toks[2])
    by_hub[d].append((tag, w, ln))

for d in (5, 6, 7, 8):
    pos_sum = sum(w for _, w, _ in by_hub[d] if w > 0)
    neg_sum = sum(w for _, w, _ in by_hub[d] if w < 0)
    print(f"hub deg {d}: count={len(by_hub[d])}, sum_pos={pos_sum}, sum_neg={neg_sum}")

# WAIT A SECOND! Look at `Closed_S2_complement_V_minus_pole` vs what happens if `pole` has degree 4 (delta >= 5 in S, deg(pole)=4)!
# Suppose we take Torus_5_12? No, Torus has genus 1.
# What if we build an `RSST-633`-free triangulation of S^2 EXCEPT at ONE vertex `pole`?
# Wait: Earlier we asked: If G is a triangulation of S^2 where ALL vertices EXCEPT `pole` have deg >= 5,
# AND `pole` has degree D >= 12, then EVERY vertex of G has deg >= 5!
# And since `RSST 633` (and `active_588`) is UNAVOIDABLE on closed S^2 with delta(G) >= 5,
# ANY closed S^2 with delta(G) >= 5 MUST have `hits_588 != []` (and since all configs in `active_588` have interior degrees <= 11,
# ALL interior vertices of that unavoidable `active_588` hit lie inside `V(G) \ {pole}` whenever deg(pole) >= 12)!!
# WAIT A SECOND!! READ THAT PROOF AGAIN!!
# Theorem: Let G be ANY closed planar triangulation of S^2 with delta(G) >= 5, and let `pole` be ANY vertex with deg(pole) >= 12.
# Let S = V(G) \ {pole}.
# 1. Because delta(G) >= 5 on S^2, by Unavoidability (`synth_rules_588` / RSST), G MUST contain an isomorphic interior copy M of at least one configuration K in `active_588`.
# 2. Every interior vertex of every configuration K in `RSST 633` (and `active_588`) has degree <= 11!
# 3. Since deg_G(pole) >= 12, `pole` CANNOT be an interior vertex of M!
# 4. Therefore M subseteq V(G) \ {pole} = S!!
# HENCE IT IS **MATHEMATICALLY IMPOSSIBLE** FOR S = V(G) \ {pole} (with deg(pole) >= 12 and delta(G) >= 5) TO BE `RSST-633`-FREE OR `active_588`-FREE!!

# Check max interior degree across ALL 633 RSST configs right now!
import json
pool = json.load(open("/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"))
max_deg_633 = max(d for c in pool[:633] for d in c["deg"])
print("Max interior degree across ALL 633 RSST configs:", max_deg_633)
