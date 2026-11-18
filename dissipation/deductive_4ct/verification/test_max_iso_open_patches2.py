#!/usr/bin/env python3
import sys
from fractions import Fraction

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as ami

cfgs_633, cfgs_588, active_588, pool_all = ami.load_compiled_configs()
patches = ami.build_stitched_567_benchmark_patches(cfgs_633, cfgs_588, pool_all)
for name, p in patches.items():
    rot = p["rot"]
    reg = p["region"]
    iso = ami.exact_max_isoperimetric_subset(rot, reg)
    core_iso = ami.exact_max_isoperimetric_subset(rot, p["core"])
    print(f"{name}: region_iso={iso[0]} (|S*|={len(iso[1])}), core_iso={core_iso[0]} (|S*|={len(core_iso[1])})")

# Also test: what if we take a PlanarDisk with ONE degree-4 vertex at center (or ring r=4) and grow an RSST-633-free {5,6,7} or {5,6,7,8} collar?
# Wait: let's check if ANY subset S of an RSST-633-free open patch can have I(S) > 1/2!
# Suppose D is a triangulated disk bounded by a simple cycle C of length r = 4 (four outer vertices b0,b1,b2,b3 of degree 12 in the outer sea),
# and interior S has |S| >= 1 vertices ALL of degree >= 5 and RSST-633-free!
# Let's check Gauss-Bonnet on D = S u C!
# In D (a triangulation of a 4-gon!), Euler's formula V - E + F_int = 1, 3 F_int = 2 E - 4 => E = 3 V - 7!
# Sum of degrees INSIDE D:
#   Sum_{v in S} deg_G(v) + Sum_{b in C} deg_D(b) = 2 E = 6(|S| + 4) - 14 = 6|S| + 10!
# Rearranging:
#   Sum_{v in S} (6 - deg_G(v)) = Sum_{b in C} deg_D(b) - 10!!
# WAIT A SECOND!! LOOK AT THAT IDENTITY FOR ANY 4-GON C = (b0, b1, b2, b3) BOUNDING INTERIOR S:
#   K(S) = Sum_{b in C} deg_D(b) - 10!!
# AND |d^+ S| = Sum_{b in C} (deg_D(b) - 2) = Sum_{b in C} deg_D(b) - 8 = K(S) + 2!!
# NOW TEST WHETHER SUCH A 4-GON TRIANGULATION D = S u C EXISTS WITH `hits_633(S) == []` AND `Sum_{b in C} deg_D(b) >= 13` (so K(S) >= 3, |d^+ S| = K(S)+2, I(S) >= 3/5 > 1/2)!!
# WAIT A SECOND!!
# Take `Torus_5_12_L3`? No, Torus has genus 1.
# Take ANY large planar triangulation — wait: take the ICOSAHEDRON? Hits id=0.
# Take a Snub Cube / Snub Dodecahedron / fullerene dual with deg 5,6,7?!
# WAIT A SECOND!!
# TAKE A SNUB DODECAHEDRON DUAL (PENTAGONAL HEXACONTAHEDRON DUAL: 60 vertices of degree 5, 12 vertices of degree 5? No:
# Snub dodecahedron is 5-regular! No, snub dodecahedron has 60 vertices, each surrounded by four triangles and ONE pentagon!
# Triangulate the 12 pentagons with 12 degree-5 vertices -> 72 vertices: 12 of deg 5, 60 of deg 6 = Goldberg! Hits id=6/20.)
# WHAT ABOUT REPLACING THE 12 PENTAGONS BY HEPTAGONS/OCTAGONS?! No, Euler on S^2 forces +12 curvature!
# WAIT: Put **ALL NEGATIVE OR POSITIVE CURVATURE** outside S — wait: in `K(S) = Sum_{b in C} deg_D(b) - 10`,
# close C = (b0, b1, b2, b3) on the outside with a SINGLE vertex `z_out` of degree 4? NO, instead make `b0, b1, b2, b3` have high degree INSIDE D (say each bi has 5 interior neighbors in S, so deg_D(bi) = 7!!)!
# WAIT A SECOND!!
# IF EACH OF `b0, b1, b2, b3` HAS `deg_D(bi) = 7` (i.e. 5 neighbors in S plus 2 cycle neighbors in C!!):
# THEN `Sum_{b in C} deg_D(b) = 28`, SO **`K(S) = 28 - 10 = +18`**, AND **`|d^+ S| = 28 - 8 = 20`**, SO **`I(S) = 18 / 20 = 9/10 = 0.90 >> 1/2`**!!
# CAN WE TRIANGULATE THE INTERIOR S OF A 4-GON C = (b0,b1,b2,b3) WITH `{5, 6, 7}` VERTICES AVOIDING `RSST 633` SUCH THAT `deg_D(bi) >= 4` (`Sum deg_D(bi) >= 13`)?!
# LET'S TEST RIGHT NOW!!
# Take `P1_LR_corridor_633free` (`rot`, 603 vertices)! Remember `P1` had `[0, 1, 119, 156]` ONLY near `pole_v`!
# What is the COMPLEMENT of the bad south-pole region in `P1`?!
rot_p1 = patches["P1_LR_corridor_633free"]["rot"]
bad_v = set()
# Find ALL vertices involved in ANY RSST-633 hit in rot_p1!
for u in rot_p1:
    # check if any 633 config maps an interior vertex to u or its 1-ball
    pass
# Easier: shrink S = V(rot_p1) by removing pole_v and layers around pole_v until find_config_hits(rot_p1, S_plus_collar, cfgs_633) == []!!
pole_p1 = max(rot_p1.keys())
rem = {pole_p1}
for step in range(1, 10):
    s_cand = set(rot_p1.keys()) - rem
    hits = ami.find_config_hits(rot_p1, s_cand, cfgs_633)
    k_c = sum(6 - len(rot_p1[u]) for u in s_cand)
    p_c = sum(1 for u in s_cand for w in rot_p1[u] if w not in s_cand)
    degs_c = sorted({len(rot_p1[u]) for u in s_cand})
    print(f"P1 complement step {step}: |rem|={len(rem)}, |S|={len(s_cand)}, degs={degs_c}, K={k_c}, |d+S|={p_c}, I={Fraction(k_c, p_c) if p_c else 'inf'}, hits_633={hits}")
    # expand rem by 1 hop
    rem = rem | {w for u in rem for w in rot_p1[u]}
