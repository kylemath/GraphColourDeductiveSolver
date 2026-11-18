#!/usr/bin/env python3
"""Test whether an RSST-633-free or active_588-free pocket/torus can exceed I(S) = 1/2!"""
import sys
from fractions import Fraction

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as M

cfgs_633, cfgs_588, active_588, pool_all = M.load_compiled_configs()

# Test A: Build a single deg-18 wheel z=0 with rim pattern (5, 5, 6)*6 surrounded by 2 layers of deg-6!
# If this disk avoids RSST-633 (or active_588), then on a torus S = V \ {z} has K(S)=12, |d^+ S|=18 => I(S) = 2/3 > 1/2!!
def test_sink_wheel_in_6sea(D, rim_degs, n_6_layers=2):
    assert len(rim_degs) == D
    rot = {0: list(range(1, D + 1)), -1: list(reversed(range(1, D + 1)))}
    for i in range(D):
        rot[1 + i] = [0, 1 + ((i - 1) % D), -1, 1 + ((i + 1) % D)]
    d = M.PlanarDisk(rot)
    # Expand 5s first, then 6s
    for target in (5, 6):
        for i in range(D):
            if rim_degs[i] == target and -1 in d.rot[1 + i]:
                d.expand_boundary_vertex_to_degree(1 + i, target)
    for _ in range(n_6_layers):
        for b in list(d.boundary_ccw()):
            if -1 in d.rot[b]:
                dr = len(d.rot[b]) - 1
                if dr <= 6:
                    d.expand_boundary_vertex_to_degree(b, 6)
    d.check_valid()
    int_v = d.interior_verts()
    h633 = M.find_config_hits(d.rot, int_v, cfgs_633)
    h588 = M.find_config_hits(d.rot, int_v, cfgs_588)
    print(f"D={D} rim={rim_degs[:6]}... |int|={len(int_v)} -> hits_633={h633}, hits_588={h588}")

test_sink_wheel_in_6sea(18, [5, 5, 6] * 6, n_6_layers=2)
test_sink_wheel_in_6sea(15, [5, 5, 6] * 5, n_6_layers=2)
test_sink_wheel_in_6sea(14, [5, 6] * 7, n_6_layers=2)

# Wait: what if around z (deg 14), rim is [5, 6]*7 (7 fives on rim, ZERO 5-5 edges, hits=?),
# PLUS more 5s near OTHER 14-sinks on a {5, 6, 14} torus?!
# WAIT A SECOND!! CHECK D=14 WITH RIM [5, 6]*7!!
# In a closed zero-Euler {5, 6, 14} torus:
#   - Each deg-14 sink z needs K = 14 - 6 = 8 fives per sink? Wait: [5, 6]*7 only puts 7 fives on z's rim, unless TWO deg-14 sinks SHARE no fives (7 < 8) OR what if a 5 touches ZERO 14s? No, hits id=20.
#   - WAIT: what if z has degree 14 and rim is [5, 5, 6, 5, 6, 5, 6, 5, 6, 5, 6, 5, 6, 6] (8 fives: ONLY ONE (5,5) pair and six single 5s!)?
test_sink_wheel_in_6sea(14, [5, 5, 6, 5, 6, 5, 6, 5, 6, 5, 6, 5, 6, 6], n_6_layers=3)
# What if z has degree 13 and rim is [5, 5, 6, 5, 6, 5, 6, 5, 6, 5, 6, 6, 6] (7 fives = 13 - 6!!)?
test_sink_wheel_in_6sea(13, [5, 5, 6, 5, 6, 5, 6, 5, 6, 5, 6, 6, 6], n_6_layers=3)

# AND what if on Torus_5_12_L3, we replace ONE 5-12-5 or modify Torus_5_12 locally with 6s/7s/8s/13s?
# Let's check ALL local edge flips and degree-6 subdivisions on Torus_5_12_L3!
t12 = M.build_exact_5_12_honeycomb_torus(L=3)
lam12, s12_cut = M.exact_max_isoperimetric_subset(t12, t12.keys())
print(f"Torus_5_12_L3 exact max I(S) over ALL subsets = {lam12} (|S|={len(s12_cut)})")
