#!/usr/bin/env python3
import sys, os, json
sys.path.insert(0, '/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track1_merge')
import rules_io

RULES_64 = "/Users/fulkanjou/GraphColour/dissipation/chiral_avenues/enantiopure/pareto_points/regC_k45_fable_u.txt"
scale_M, parts = rules_io.load_rules_txt(RULES_64)

def iv_inter(a, b):
    lo = max(a[0], b[0])
    hi = min(a[1], b[1])
    return (lo, hi) if lo <= hi else None

def slots_intersect(s1, s2):
    if len(s1) != len(s2): return False
    for (sp1, h1, f1), (sp2, h2, f2) in zip(s1, s2):
        isp = iv_inter(sp1, sp2)
        if isp is None: return False
        if iv_inter(h1, h2) is None: return False
        if f1 and f2:
            if len(f1) != len(f2): return False
            for a, b in zip(f1, f2):
                if iv_inter(a, b) is None: return False
    return True

for h in (5, 6, 7, 8):
    hp = [(tag, w, s) for tag, hh, w, s in parts if hh == h]
    overlaps = []
    for i in range(len(hp)):
        for j in range(i + 1, len(hp)):
            if slots_intersect(hp[i][2], hp[j][2]):
                overlaps.append((hp[i][0], hp[j][0]))
    print(f"Hub {h}: {len(hp)} parts, {len(overlaps)} overlapping pairs: {overlaps[:12]}{'...' if len(overlaps)>12 else ''}")
