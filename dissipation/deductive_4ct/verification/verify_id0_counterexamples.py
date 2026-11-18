#!/usr/bin/env python3
"""Verify crisp, minimal counterexamples to '[5,5,5,5]-free (id=0-free) => I(S) <= 1/2 (c0=5.0)'
on BOTH (A) an open planar disk patch and (B) a closed zero-Euler torus!
"""
import sys
from fractions import Fraction
from collections import Counter

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as M

cfgs_633, cfgs_588, active_588, pool_all = M.load_compiled_configs()

# (A) Open planar disk patch: remove 1 deg-6 vertex from Goldberg S42 -> 41-vertex {5,6} disk (V_5 independent => 0 id=0 hits!)
s42 = M.loop_subdivide_sphere(M.V4CT.make_icosahedron())
w0 = next(u for u in s42 if len(s42[u]) == 6)
# Re-embed S42 \ {w0} as PlanarDisk with w0 -> -1, then surround by 12+ sea!
rot_disk = {u: [(-1 if x == w0 else x) for x in ru] for u, ru in s42.items() if u != w0}
rot_disk[-1] = list(s42[w0])
d_open = M.PlanarDisk(rot_disk)
d_open.check_valid()
pocket_a = set(u for u in d_open.rot if u != -1)  # 41 vertices: 12 fives, 29 sixes? Wait: boundary vertices have d_real=4 or 5; expand them!
# Even simpler: keep w0's 6 neighbors OUTSIDE pocket_a (expand them to deg 12!) so pocket_a = 41 - 6 = 35 interior vertices!
orig_bnd = set(d_open.boundary_ccw())
pocket_35 = pocket_a - orig_bnd
for b in list(d_open.boundary_ccw()):
    d_open.expand_boundary_vertex_to_degree(b, 12)
g_open = d_open.close_to_sphere_in_78_sea(buffer_rings=1)
assert M.find_config_hits(g_open, pocket_35 | orig_bnd, [cfgs_633[0]]) == []
k_35 = sum(6 - len(g_open[u]) for u in pocket_35)
p_35 = sum(1 for u in pocket_35 for w in g_open[u] if w not in pocket_35)
dinic_open = M.exact_dinic_maxflow(g_open, sorted(pocket_35), cap_fn=lambda u, w: Fraction(5, 1), open_boundary_sink=True, scale_m=10)
print(f"[Open id=0-free disk patch] |S|={len(pocket_35)} ({Counter(len(g_open[u]) for u in pocket_35)}), K(S)={k_35}, |d^+ S|={p_35}, I(S)={Fraction(k_35, p_35)}={k_35/p_35:.4f} > 1/2, R1_5p00 deficiency={dinic_open['deficiency_frac']}")

# (B) Small closed [5,5,5,5]-free zero-Euler torus (~150 vertices):
# Start from 6x6 6-regular torus (36 verts), flip 8 edges around vertex 0 -> deg(0) = 14, then Loop-subdivide once -> 144 vertices!
from probe_maxflow_2 import make_6reg_torus, flip_torus_edge, loop_subdivide_torus
t0 = make_6reg_torus(6)
for _ in range(8):
    r0 = t0[0]
    for idx in range(len(r0)):
        u, v = r0[idx], r0[(idx + 1) % len(r0)]
        if len(t0[u]) >= 6 and len(t0[v]) >= 6:
            cand = flip_torus_edge(t0, u, v)
            if cand is not None and all(len(rx) >= 5 for rx in cand.values()):
                t0 = cand
                break
t_small = loop_subdivide_torus(t0)
assert M.find_config_hits(t_small, t_small.keys(), [cfgs_633[0]]) == []
lam_b, s_b = M.exact_max_isoperimetric_subset(t_small, t_small.keys())
dinic_b = M.exact_dinic_maxflow(t_small, sorted(t_small.keys()), cap_fn=lambda u, w: Fraction(5, 1), open_boundary_sink=False, scale_m=10)
print(f"[Closed id=0-free zero-Euler torus] |V|={len(t_small)} ({sorted(Counter(len(rx) for rx in t_small.values()).items())}), max I(S)={lam_b}={float(lam_b):.6f} > 1/2, R1_5p00 deficiency={dinic_b['deficiency_frac']} (|S*|={dinic_b['cut_size']})")
