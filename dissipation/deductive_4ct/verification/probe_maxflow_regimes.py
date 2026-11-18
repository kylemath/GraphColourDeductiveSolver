#!/usr/bin/env python3
"""Fast exact test of Regime II (1/3 in {5,6,7}) and Regime IV (1/2 in RSST-633/active_588-free tori/patches)
when S includes degree-6+ vertices!
"""
import sys
import random
from fractions import Fraction
from collections import Counter

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as M

cfgs_633, cfgs_588, active_588, pool_all = M.load_compiled_configs()

# 1. Test local surgeries on Torus_5_12_L3 (which starts right AT the tight boundary I(V_5) = 1/2!)
# If ANY {5, 6, 7..15} modification on Torus_5_12 avoids RSST 633 or active_588 and achieves I(S) > 1/2,
# random/targeted edge flips + Loop/vertex splits around Torus_5_12 will find it immediately!
def flip_edge_general(rot, u, v):
    ru, rv = rot[u], rot[v]
    iu, iv = ru.index(v), rv.index(u)
    a = ru[(iu + 1) % len(ru)]
    b = rv[(iv + 1) % len(rv)]
    if a == b or b in rot[a] or len(ru) <= 5 or len(rv) <= 5:
        return None
    nr = {x: list(rx) for x, rx in rot.items()}
    nr[u].remove(v)
    nr[v].remove(u)
    ia = nr[a].index(u)
    nr[a] = nr[a][:ia + 1] + [b] + nr[a][ia + 1:]
    ib = nr[b].index(v)
    nr[b] = nr[b][:ib + 1] + [a] + nr[b][ib + 1:]
    return nr

# Also test face-split (insert deg-3? No, min deg 5) or edge-split (insert deg-4? Flip one incident edge -> deg 5 or 6!):
# Inserting a vertex on edge (u, v) shared by faces (u, v, a) and (v, u, b) gives new vertex z of deg 4 adjacent to (u, a, v, b),
# increasing deg(a) by +1 and deg(b) by +1 (deg(u), deg(v) unchanged!). If we then flip (z, u)? No, deg(z)=4->3!
# Instead, to get a deg-5 vertex z, split a vertex w into (w1, w2) sharing two neighbors a, b (inverse of edge contraction!):
def split_vertex(rot, w, i1, i2):
    """Inverse edge contraction on vertex w along non-adjacent positions i1 < i2 in rot[w],
    creating two adjacent vertices w ( keeping i1..i2 ) and w_new ( getting i2..i1 ),
    increasing deg(rot[w][i1]) and deg(rot[w][i2]) by +1!
    """
    rw = rot[w]
    d = len(rw)
    if (i2 - i1) % d < 3 or (i1 - i2) % d < 3:
        return None  # keep both degrees >= 5? Wait: len(arc) + 1 = new deg! Need arc_len >= 4 for deg >= 5!
    if (i2 - i1) < 3 or (d - (i2 - i1)) < 3:
        return None
    a, b = rw[i1], rw[i2]
    if b in rot[a]:
        return None
    w_new = max(rot.keys()) + 1
    arc1 = rw[i1:i2 + 1]          # includes a ... b, plus w_new -> deg = len(arc1) + 1 >= 5 when i2-i1 >= 3!
    arc2 = rw[i2:] + rw[:i1 + 1]  # includes b ... a, plus w     -> deg = len(arc2) + 1 >= 5!
    if len(arc1) + 1 < 5 or len(arc2) + 1 < 5:
        return None
    nr = {x: list(rx) for x, rx in rot.items()}
    nr[w] = arc1 + [w_new]
    nr[w_new] = arc2 + [w]
    # Update internal neighbors strictly between b and a in arc2 (replace w -> w_new)
    for x in arc2[1:-1]:
        ix = nr[x].index(w)
        nr[x][ix] = w_new
    # Update a = rw[i1]: in rot[a], w is preceded/followed by rw[i1+1] and rw[i1-1]!
    # Verify orientation: in face (w, rw[i], rw[i+1]), succ(w, rw[i]) = rw[i+1], succ(rw[i], rw[i+1]) = w, succ(rw[i+1], w) = rw[i].
    # At a = rw[i1]: succ(w, a) = rw[i1+1] (in arc1, stays with w) => in rot[a], after rw[i1+1]? Wait: succ(a, rw[i1+1]) = w => in rot[a], w follows rw[i1+1]!
    # And in face (w, rw[i1-1], a): succ(a, w) = rw[i1-1] => in rot[a], rw[i1-1] follows w!
    # Now triangle (w, w_new, a) has succ(w, arc1[-1]=b)=w_new, succ(w, w_new)=a, succ(w_new, a)=w, succ(a, w)=w_new!
    # Wait: in rot[a], before split: ..., rw[i1+1], w, rw[i1-1], ...
    # After split, w stays adjacent to rw[i1+1], w_new stays adjacent to rw[i1-1], and (a, w, w_new) is a triangle with succ(a, w) = w_new!
    # So in rot[a], replace w by [w, w_new]!
    ia = nr[a].index(w)
    nr[a] = nr[a][:ia] + [w, w_new] + nr[a][ia + 1:]
    # At b = rw[i2]: before split: ..., rw[i2+1], w, rw[i2-1], ...
    # w_new has rw[i2+1], w has rw[i2-1], so replace w by [w_new, w]!
    ib = nr[b].index(w)
    nr[b] = nr[b][:ib] + [w_new, w] + nr[b][ib + 1:]
    return nr

t_base = M.build_exact_5_12_honeycomb_torus(L=3)
# Test splitting every vertex w (deg 12 -> e.g. deg 6 + deg 8, pushing two 5-neighbors to 6s!) on Torus_5_12_L3!
best_633_tor = (Fraction(1, 2), None)
best_588_tor = (Fraction(1, 2), None)
tested_valid = 0
for w in list(t_base.keys()):
    d = len(t_base[w])
    if d < 8:
        continue
    for i1 in range(d):
        for i2 in range(i1 + 3, d):
            if d - (i2 - i1) < 3:
                continue
            cand = split_vertex(t_base, w, i1, i2)
            if cand is None:
                continue
            tested_valid += 1
            h588 = M.find_config_hits(cand, cand.keys(), cfgs_588, stop_first=True)
            if not h588:
                lam, s_cut = M.exact_max_isoperimetric_subset(cand, cand.keys())
                h633 = M.find_config_hits(cand, cand.keys(), cfgs_633, stop_first=True)
                if lam > best_588_tor[0]:
                    best_588_tor = (lam, (w, i1, i2, len(s_cut), Counter(len(cand[x]) for x in cand)))
                if not h633 and lam > best_633_tor[0]:
                    best_633_tor = (lam, (w, i1, i2, len(s_cut), Counter(len(cand[x]) for x in cand)))

# Also test edge flips on Torus_5_12_L3!
for u in list(t_base.keys()):
    for v in t_base[u]:
        if u < v:
            cand = flip_edge_general(t_base, u, v)
            if cand is None:
                continue
            tested_valid += 1
            if not M.find_config_hits(cand, cand.keys(), cfgs_588, stop_first=True):
                lam, s_cut = M.exact_max_isoperimetric_subset(cand, cand.keys())
                if lam > best_588_tor[0]:
                    best_588_tor = (lam, ("flip", u, v, len(s_cut)))
                if not M.find_config_hits(cand, cand.keys(), cfgs_633, stop_first=True) and lam > best_633_tor[0]:
                    best_633_tor = (lam, ("flip", u, v, len(s_cut)))

print(f"Tested {tested_valid} surgeries on Torus_5_12_L3: max RSST-633-free I(S)={best_633_tor}, max active_588-free I(S)={best_588_tor}")

# 2. Fast prefiltered check of pure {5,6,7} pockets (only compile degree<=7 configs once; check only newly touched vertices!)
cfgs_567_633 = [c for c in cfgs_633 if c["deg_set"].issubset({5, 6, 7})]
cfgs_567_588 = [c for c in cfgs_588 if c["deg_set"].issubset({5, 6, 7})]

# Test stitching TWO (5,5,5) triangles via a chain/collar of deg-6 and deg-7 vertices in {5,6,7}!
d2 = M.PlanarDisk.from_single_triangle()
for v in (0, 1, 2):
    d2.expand_boundary_vertex_to_degree(v, 5)
# Boundary has 6 vertices: bnd[1], bnd[3], bnd[5] each touch TWO 5s (d_real=3); bnd[0], bnd[2], bnd[4] touch ONE 5 (d_real=2).
# Try expanding bnd[1] to 6 (adds 2 new outer neighbors z0, z1), and attach another (5,5,5) triangle on (z0, z1)!
b_hinge = d2.boundary_ccw()[1]
zs_h = d2.expand_boundary_vertex_to_degree(b_hinge, 6)  # 2 new vertices!
# Make zs_h[0], zs_h[1] into a (5,5,5) triangle!
zs_a = d2.expand_boundary_vertex_to_degree(zs_h[0], 5)
# One of zs_a touches zs_h[1]!
common_z = [z for z in zs_a if z in d2.rot[zs_h[1]]][0]
d2.expand_boundary_vertex_to_degree(zs_h[1], 5)
d2.expand_boundary_vertex_to_degree(common_z, 5)
# Complete remaining boundary to >= 7 so interior is {0,1,2, b_hinge, zs_h[0], zs_h[1], common_z} + 7-sea!
pocket_2tri_6 = {0, 1, 2, b_hinge, zs_h[0], zs_h[1], common_z}
for b in list(d2.boundary_ccw()):
    if -1 in d2.rot[b]:
        dr = len(d2.rot[b]) - 1
        d2.expand_boundary_vertex_to_degree(b, max(7, dr + 1))
reg_2tri = set(d2.interior_verts())
h633_2t = M.find_config_hits(d2.rot, reg_2tri, cfgs_567_633)
h588_2t = M.find_config_hits(d2.rot, reg_2tri, cfgs_567_588)
lam_2t, s_2t = M.exact_max_isoperimetric_subset(d2.rot, pocket_2tri_6)
print(f"2 (5,5,5)-triangles via one deg-6 bridge ({len(pocket_2tri_6)} verts): I(S)={lam_2t}, hits_633={h633_2t}, hits_588={h588_2t}")
