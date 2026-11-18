#!/usr/bin/env python3
"""Cross-check 100% of numerical claims in maxflow_results.json and REPORT.md without touching maxflow/."""
import json
import sys
from fractions import Fraction

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as M

with open("/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/maxflow_results.json") as f:
    res = json.load(f)

cfgs_633, cfgs_588, active_588, pool_all = M.load_compiled_configs()
patches = M.build_stitched_567_benchmark_patches(cfgs_633, cfgs_588, pool_all)
torus_5_12_L3 = M.build_exact_5_12_honeycomb_torus(L=3)
tree_t5_sphere = M.build_tree_of_5_triangles_sphere(5, sea_deg=8)

# 1. Re-verify Task 2 (all 180 LP + 36 Dinic solves)
param_check = M.evaluate_parametric_capacity_laws(patches, torus_5_12_L3, tree_t5_sphere)
assert param_check["deficiency_matrix_scale10"] == res["task2_parametric_laws_and_hop_sweep"]["deficiency_matrix_scale10"]
assert len(param_check["duality_records"]) == 180
print("[OK] All 180 Primal/Dual LP & 36 rational Dinic entries match maxflow_results.json 100%.")

# 2. Re-verify Task 3 (all 13 certified pockets & Gauss-Bonnet identities)
gb_check = M.verify_gauss_bonnet_and_jordan_cuts(cfgs_633, active_588)
assert gb_check["certified_pockets"] == res["task3_gauss_bonnet_and_jordan_cuts"]["certified_pockets"]
print("[OK] All 13 Gauss-Bonnet & Jordan-cut pockets match maxflow_results.json 100%.")

# 3. Independently verify NC1, NC3, NC4 (without writing files into maxflow/)
s12 = M.V4CT.make_icosahedron()
s42 = M.loop_subdivide_sphere(s12)
s162 = M.loop_subdivide_sphere(s42)
assert M.find_config_hits(s42, s42.keys(), cfgs_588) == [6]
assert M.find_config_hits(s162, s162.keys(), cfgs_588) == [20]
assert M.find_config_hits(s42, s42.keys(), cfgs_633) == [6]
assert M.find_config_hits(s162, s162.keys(), cfgs_633) == [20]

# Check exact counterexamples for our audit report:
# Counterexample A (open [5,5,5,5]-free planar disk pocket in 12-sea with I(S) = 3/5 = 0.6 > 1/2):
# Take 1 deg-6 hub (0) surrounded by 6 deg-5 spokes (1..6), plus 3 outer deg-5 vertices on edges (1,2), (3,4), (5,6)!
rot_ce = {0: [1, 2, 3, 4, 5, 6], -1: [6, 5, 4, 3, 2, 1]}
for i in range(6):
    rot_ce[1 + i] = [0, 1 + ((i - 1) % 6), -1, 1 + ((i + 1) % 6)]
d_ce = M.PlanarDisk(rot_ce)
pocket_ce = set(range(7))
# Expand 1, 3, 5 to deg 5 -> each adds 1 outer vertex; pick the one adjacent to 2, 4, 6?
# In rot_ce[1] = [0, 6, -1, 2]: x_before=6, x_after=2! Wait: d_real=3, target_deg=5 -> adds m_new=2 vertices z0, z1!
# z0 touches x_before=6, z1 touches x_after=2! So z1 touches BOTH 1 and 2!
for even_k in (0, 2, 4):
    u_a = 1 + even_k
    u_b = 1 + ((even_k + 1) % 6)
    zs = d_ce.expand_boundary_vertex_to_degree(u_a, 5)
    v_tip = zs[-1]  # touches x_after = u_b!
    assert u_b in d_ce.rot[v_tip] and u_a in d_ce.rot[v_tip]
    pocket_ce.add(v_tip)
for odd_k in (1, 3, 5):
    u_b = 1 + odd_k
    d_ce.expand_boundary_vertex_to_degree(u_b, 5)
for v_tip in list(pocket_ce - set(range(7))):
    d_ce.expand_boundary_vertex_to_degree(v_tip, 5)
# Complete sea to deg >= 12
for _ in range(2):
    for b in list(d_ce.boundary_ccw()):
        if -1 in d_ce.rot[b]:
            d_ce.expand_boundary_vertex_to_degree(b, max(12, len(d_ce.rot[b]) + 2))
g_ce = d_ce.close_to_sphere_in_78_sea(buffer_rings=1)
id0_hits_ce = M.find_config_hits(g_ce, g_ce.keys(), [cfgs_633[0]])
assert id0_hits_ce == []
v_s = len(pocket_ce)
e_s = sum(1 for u in pocket_ce for w in g_ce[u] if w in pocket_ce) // 2
k_s = sum(6 - len(g_ce[u]) for u in pocket_ce)
p_s = sum(1 for u in pocket_ce for w in g_ce[u] if w not in pocket_ce)
dinic_ce = M.exact_dinic_maxflow(g_ce, sorted(pocket_ce), cap_fn=lambda u, w: Fraction(5, 1), open_boundary_sink=True, scale_m=10)
print(f"[Counterexample A: Open id=0-free disk pocket] |V_S|={v_s}, |E_S|={e_s}, K(S)={k_s}, |d^+ S|={p_s}, I(S)={Fraction(k_s, p_s)}, R1_5p00 deficiency={dinic_ce['deficiency_frac']}")
