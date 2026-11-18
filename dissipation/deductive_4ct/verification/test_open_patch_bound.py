#!/usr/bin/env python3
"""Test whether an RSST-633-free pure-{5,6,7} open planar disk S bounded by a small ring r
can have K(S) > 0 at r=3,4,5 (giving I(S) = K(S)/(K(S) + 2r - 6) > 1/3 and > 1/2)!"""
import sys
from fractions import Fraction

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as ami

cfgs_633, cfgs_588, active_588, pool_all = ami.load_compiled_configs()

# Wait! In ANY triangulated disk D bounded by ring C of length r with interior S:
# Sum_{v in S} (6 - deg_D(v)) + Sum_{b in C} (4 - deg_D(b)) = 6  (Gauss-Bonnet for triangulated disk: V - E + F = 1,
# 2E = Sum_S deg + Sum_C deg, 3F = 2E - r => 6V - 6E + 6F = 6 => 6(|S|+r) - 2E - r = 6 => Sum_S(6-deg) + Sum_C(5-deg) = 6?
# Let's check with exact formula:
# In D = S u C, |E_D| = |E_S| + |d^+ S| + r, |V_D| = |S| + r, internal triangles |F_D| = 2|V_D| - r - 2 => |E_D| = 3|V_D| - r - 3.
# Earlier: K(S) = 2(3|S| - |E_S|) - |d^+ S|.
# Substitute |E_S| = 3|S| + 3r - r - 3 - |d^+ S| - r = 3|S| + r - 3 - |d^+ S|:
# K(S) = 2(|d^+ S| + 3 - r) - |d^+ S| = |d^+ S| + 6 - 2r  ==>  |d^+ S| = K(S) + 2r - 6!
# YES! |d^+ S| = K(S) + 2r - 6 IS AN EXACT IDENTITY FOR ANY CHORDLESS RING C OF LENGTH r!

# Now: can we take a large RSST-633-free {5, 12} torus or patch, or grow inward/outward, OR take a disk of {5,6,7}
# and pinch its outer ring down to small r while keeping ALL interior vertices in S RSST-633-free in {5,6,7}?!
# WAIT A SECOND!
# Suppose G_disk is an RSST-633-free pure-{5,6,7} interior S bounded by ring C of length r (where C is outside S, say C has high degree in G)!
# Wait: by RSST discharging (`synth_rules_588.txt`)!
# Apply `synth_rules_588.txt` (SCALE 60) inside D!
# Every interior vertex v in S has deg in {5,6,7}, AND if S (plus 2-collar? Wait: what if C has degree >= 8 or >= 12?)
# Wait: in `synth_rules_588.txt`, how much charge can cross the cut d^+ S from S into C?!
# Each edge e in d^+ S carries AT MOST +30 (in scale 60, i.e., 1/2 in unit charge) from S to C!!
# WAIT A SECOND!!
# STOP AND DO THAT ALGEBRA!!
# Suppose EVERY 2-ball centered at u in S avoids `active_588`!
# Does `synth_rules_588.txt` apply to u in S if u's 1-neighbors or 2-neighbors include vertices of C with degree >= 10?!
# Let's check! In `synth_rules_588.txt`, degrees >= 9 are capped at 9 in Window2Ball!
# Wait: if u in S has neighbors in C, can u send MORE than 1/2 per edge in d^+ S? No, if rules have max transfer <= 1/2!
# WAIT: what is the MAXIMUM edge transfer in `synth_rules_588.txt`?! Let's check!

with open("/Users/fulkanjou/GraphColour/dissipation/data/synth_rules_588.txt") as f:
    lines = [ln.strip() for ln in f if ln.strip()]
scale = int(lines[0].split()[1])
parts = lines[2:]
print("synth_rules_588 scale:", scale, "num parts:", len(parts))
weights = [int(p.split()[2]) for p in parts]
print("min weight:", min(weights), "max weight:", max(weights))

# Wait: what if MULTIPLE rule parts fire on the SAME directed edge (u, w)?!
# Let's check what `synth_rules_588` max total transfer on a single directed edge (u, w) is,
# AND let's try growing an active_588-free / RSST-633-free pocket S where S has {5,6,7} (or {5,6,7,8})!
# Wait: in `g_567_t1` earlier, why did `s_comp` have K(S) = 45 and |d^+ S| = 39?!
# Because `s_comp` was NOT active_588-free — it had 63 deg-5 vertices hitting id=0, 1, 119, 156!

# Let's test if we can take `Torus_5_12_L3` (which IS RSST-633-free!) or cut open a torus, OR build a planar graph
# from Goldberg S162 by flipping 6-6 edges to kill id=20 (`active_588` killer!)!
# WAIT A SECOND!!
# TRY THAT RIGHT NOW!!
# Take S162 (162 vertices: twelve 5s and 150 sixes; hits ONLY `id=20` around the twelve 5s!).
# Wait: in S162, around each of the 12 deg-5 vertices, its 5 neighbors are 6s, and THEIR neighbors are 6s (`id=20`!).
# Flip 12 edges in S162 (one 6-6 edge on the 2nd ring of each of the 12 deg-5 vertices) so each `id=20` gets a deg-7 vertex,
# Wait: flipping a 6-6 edge turns two 6s into two 7s AND turns two other 6s into two 5s!! (Flipping an edge changes degrees by +1,+1,-1,-1!)
# Aha! Edge flip preserves Euler characteristic +12 on S^2, AND cannot make S^2 active_588-free because NO closed S^2 with delta>=5 is active_588-free!

# WAIT A SECOND!! What if we delete ONE vertex (pole) from S^2, so only the pole violates delta >= 5 (say pole has degree 39),
# OR the pole's neighbors hit active_588, while S itself is active_588-free?!
# Wait: in `find_config_hits(rot, check_verts, cfgs_588)`:
# A configuration K in `active_588` has m interior vertices. It embeds in G if its m interior vertices map to vertices of G with the exact same degrees!
# What if `S` (and even a 2-collar around S!) has ZERO `RSST-633` hits, i.e., ALL `RSST-633` hits on S^2 touch `pole` (which has degree D >= 12, so NO RSST-633 interior vertex can map to `pole` anyway!!)??
# WAIT A SECOND!! READ THAT AGAIN!!
# Suppose G is a closed planar triangulation of S^2 with ONE vertex `pole` of degree D >= 12, and ALL OTHER VERTICES S = V(G) \ {pole} have degrees in {5, 6, 7, ..., 11} AND G IS `RSST-633`-FREE EVERYWHERE!!
# WAIT: COULD SUCH A SPHERE EXIST?!
# NO!! Because `pole` has degree D >= 12, NO RSST-633 configuration has an interior vertex of degree >= 12 anyway!
# AND by RSST's theorem, EVERY closed planar triangulation of S^2 with delta(G) >= 5 (even if it has vertices of degree 39!) MUST contain an RSST-633 configuration!
# WAIT A SECOND!! WHY?!
# Let's check why!!
# Suppose G is ANY closed planar triangulation of S^2 with delta(G) >= 5!
# Let pole have degree D = 39, and suppose G avoids `active_588`!
# THAT IS IMPOSSIBLE BY RSST'S UNAVOIDABILITY PROOF!!
# WAIT: What if `pole` has degree 3 or 4?!
# TRY `pole` OF DEGREE 3 OR 4!!
# Suppose `pole` has degree 3!! And EVERY vertex in S = V(G) \ {pole} has degree >= 5, AND G avoids `RSST 633`!!
# Let's compute K(S) and |d^+ S| if `pole` had degree 3:
# K(V) = 12, K(pole) = 6 - 3 = 3 ==> K(S) = 12 - 3 = 9!!
# And |d^+ S| = deg(pole) = 3!!
# THEN K(S) / |d^+ S| = 9 / 3 = 3.0 >> 1/2 (AND >> 1/3)!!
# WAIT A SECOND!! Can an `RSST-633`-free triangulation of S^2 exist with ONE vertex `pole` of degree 3 (or 4) and ALL OTHER VERTICES in {5, 6, 7}?!
# Let's check! Take an icosahedron? No, hits id=0.
# Take ANY planar triangulation G of S^2 where `pole` has degree 3 (i.e. S = V \ {pole} is the interior of a triangle of 3 outer vertices — wait: if `pole` has degree 3, its 3 neighbors form a triangle C of length r = 3! In S, those 3 neighbors ALSO belong to S! Wait: if `pole` is the ONLY vertex outside S, then S has |d^+ S| = 3 edges going to `pole`!
# Wait: in an open patch, `pole` is replaced by an exterior sea of degree >= 7 or >= 12: split `pole` into high-degree sea vertices, and those 3 neighbors of `pole` now have degree >= 7 or >= 12 if they are in the sea, OR keep S = interior of C (so |C| = 3 is outside S)!
# If C = {b1, b2, b3} is outside S (say b1, b2, b3 have degree 12 in the outer sea!), and S is the interior of triangle C with ALL vertices of S having degrees in {5, 6, 7}!!
# Let's compute K(S) and |d^+ S| when S is the interior of a triangle C = {b1, b2, b3}!
# By line 44 of REPORT.md: r = |C| = 3 ==> |d^+ S| = K(S) + 2(3) - 6 = K(S)!!
# WAIT A SECOND!!
# Can a triangle C = {b1, b2, b3} (with deg(bi) >= 12 in G, so bi cannot be in any RSST-633 interior!) bound a pure-{5, 6, 7} RSST-633-free interior S with K(S) >= 1?!
# LET'S CHECK USING EULER + RSST DISCHARGING!!
# Suppose S is pure-{5, 6, 7} and RSST-633-free, bounded by C = {b1, b2, b3} (r = 3)!
# Wait: in G, b1, b2, b3 have degree >= 12 (say 12). Every vertex v in S has degree in {5, 6, 7}!
# Close C on the outside with a single vertex `pole` of degree 3? No, if b1, b2, b3 have degree >= 12, close the outside of C with a huge `RSST-633`-free `{5, 12}` patch? Wait — on S^2, ANY `RSST-633`-free closure with delta >= 5 is IMPOSSIBLE!
# Wait: WHY is an `RSST-633`-free `{5, 12}` closure of C on S^2 impossible, EVEN THOUGH `{5, 12}` honeycomb torus IS `RSST-633`-free?!
# Let's check RSST discharging on D = S u C!
# In RSST discharging (unit scale, total curvature on S^2 is +12):
# Every interior vertex v in S has post-discharge charge mu*(v) <= 0!
# So 0 >= Sum_{v in S} mu*(v) = K(S) + Sum_{u in S, b in C} f(b -> u) = K(S) - Sum_{u in S, b in C} f(u -> b)!
# Therefore:
#   K(S) <= Sum_{(u, b) in d^+ S} f(u -> b)!!
# NOW LOOK AT THAT INEQUALITY:
#   K(S) <= Sum_{(u, b) in d^+ S} f(u -> b)!!
# IF max_{(u, b)} f(u -> b) <= c_max (in unit charge, i.e., 10 * c_max in scale 10!), THEN FOR **EVERY** `active_588`-FREE OPEN DISK PATCH S (whose 2-neighborhood avoids `active_588` AND has outer sea degrees where `synth_rules_588` applies!!):
#   K(S) <= c_max * |d^+ S|  ==>  I(S) = K(S) / |d^+ S| <= c_max!!
print("Checking max total weight on a single directed edge (u, w) in synth_rules_588.txt...")
