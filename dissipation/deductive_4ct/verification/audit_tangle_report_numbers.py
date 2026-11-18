#!/usr/bin/env python3
"""
Exact cross-check of EVERY number in tangle_induction/REPORT.md tables against
tangle_induction_results.json.
"""

import json

TANGLE_DIR = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction"
RESULTS_JSON = f"{TANGLE_DIR}/tangle_induction_results.json"

res = json.load(open(RESULTS_JSON))

print("=== Checking REPORT.md quantitative claims against tangle_induction_results.json ===")

# 1. Metadata
meta = res["metadata"]
assert meta["omega_valid_states"] == 1776
assert meta["omega_s4_orbits"] == 86
assert len(meta["four_strand_orbits"]) == 5
assert meta["pool_total_configs"] == 4095
assert meta["rsst_configs"] == 633
assert meta["active_588_configs"] == 588
print("[OK] Metadata matches (1776 states, 86 orbits, 5 4-strand orbits, 4095 / 633 / 588).")

# 2. Universal 2-cut nesting (REPORT.md Section 1.1)
u2 = res["universal_2cut_nesting"]
assert u2["undirected_minimal_biconnected_2cuts"] == 17548
assert u2["decomposable_configs_4095"] == 4012
assert u2["comparable_directed_cut_pairs"] == 71652
assert u2["vertex_disjoint_corridor_pairs"] == 30898
assert u2["u_hinge_fan_pairs"] == 20377
assert u2["v_hinge_fan_pairs"] == 20377
assert u2["cross_hinge_pairs"] == 0
assert u2["crossing_cut_exceptions"] == 0
assert u2["lossless_roundtrip_gluing_verified"] == 4012
print("[OK] Section 1.1 Universal 2-cut nesting table matches 100%.")

# 3. Compression census (REPORT.md Section 1.2 lines 73-78)
cc = res["compression_census"]
expected_rows = [
    ("active_588", "full_noncrossing", 588, 569, 518, (6, 6), (36, 29), 1604, (73, 56), (21.973, 28.643), (21, 527), (146, 250)),
    ("active_588", "corridor_disjoint", 588, 569, 441, (7, 7), (111, 84), 535, (174, 141), (3.075, 3.794), (46, 465), (9, 12)),
    ("rsst_633", "full_noncrossing", 633, 614, 561, (6, 6), (40, 31), 1748, (77, 59), (22.701, 29.627), (24, 569), (157, 269)),
    ("rsst_633", "corridor_disjoint", 633, 614, 476, (7, 7), (119, 90), 583, (185, 150), (3.151, 3.887), (47, 501), (10, 13)),
    ("all_4095", "full_noncrossing", 4095, 4012, 3753, (17, 17), (152, 110), 12035, (411, 320), (29.282, 37.609), (124, 3905), (896, 1410)),
    ("all_4095", "corridor_disjoint", 4095, 4012, 3131, (16, 16), (625, 488), 3934, (961, 823), (4.094, 4.78), (256, 3504), (27, 48)),
]
for ds, mode, tot, dec, mk1, ul, ur, inst, um, ratios, slr, mruns in expected_rows:
    d = cc[ds][mode]
    assert d["total_configs"] == tot
    assert d["decomposable_configs"] == dec
    assert d["multi_cut_k_ge_1"] == mk1
    assert (d["unique_left_caps_oriented"], d["unique_left_caps_unoriented"]) == ul
    assert (d["unique_right_caps_oriented"], d["unique_right_caps_unoriented"]) == ur
    assert d["total_bimodule_instances"] == inst
    assert (d["unique_bimodules_oriented"], d["unique_bimodules_tau_unoriented"]) == um
    assert (round(d["bimodule_compression_ratio_oriented"], 2), round(d["bimodule_compression_ratio_tau"], 2)) == (round(ratios[0], 2), round(ratios[1], 2))
    assert (d["shared_LR_schemas_unoriented"], d["shared_LR_covered_configs_unoriented"]) == slr
    sum_ori = sum(d["consecutive_M_power_runs_oriented"].values())
    sum_tau = sum(d["consecutive_M_power_runs_tau_unoriented"].values())
    assert (sum_ori, sum_tau) == mruns, f"{ds} {mode}: {(sum_ori, sum_tau)} != {mruns}"
print("[OK] Section 1.2 Compression census table matches 100%.")

# 4. Ladder coverage (REPORT.md Section 1.3 lines 88-90)
lc = res["parametric_ladder_coverage"]
assert lc["active_588"] == {
    "multi_k_schemas_all": 9413,
    "covered_configs_all": 532,
    "multi_k_schemas_corridor": 4253,
    "covered_configs_corridor": 471,
}
assert lc["rsst_633"] == {
    "multi_k_schemas_all": 10273,
    "covered_configs_all": 571,
    "multi_k_schemas_corridor": 4717,
    "covered_configs_corridor": 507,
}
assert lc["all_4095"] == {
    "multi_k_schemas_all": 59853,
    "covered_configs_all": 3764,
    "multi_k_schemas_corridor": 28575,
    "covered_configs_corridor": 3230,
}
print("[OK] Section 1.3 Parametric ladder coverage table matches 100%.")

# 5. Automaton period census (REPORT.md Section 2.3)
ap = res["automaton_period_census"]
assert ap["evaluated_elementary_rsst_bimodules"] == 178
p86 = ap["period_86_orbit_histogram"]
p172 = ap["period_172_parity_coupled_histogram"]
tot_p86_1 = sum(v for k, v in p86.items() if k.endswith("p=1"))
tot_p86_2 = sum(v for k, v in p86.items() if k.endswith("p=2"))
tot_p172_1 = sum(v for k, v in p172.items() if k.endswith("p_coupled=1"))
tot_p172_2 = sum(v for k, v in p172.items() if k.endswith("p_coupled=2"))
assert (tot_p86_1, tot_p86_2) == (152, 26)
assert (tot_p172_1, tot_p172_2) == (74, 104)
print("[OK] Section 2.3 Automaton period histograms match 100%.")

# 6. Negative controls (REPORT.md Section 4)
nc = res["negative_controls"]
assert nc["NC1_exact_multicut_transfer_agreement"]["total_chains_verified"] == 170
assert nc["NC1_exact_multicut_transfer_agreement"]["mismatches"] == 0
assert nc["NC2_single_bimodule_chiral_flip"]["pairs_tested"] == 36
assert nc["NC2_single_bimodule_chiral_flip"]["d_reducibility_flip_count"] == 14
assert nc["NC3_alignment_ablations"]["NC3a_drop_pole_orientation_failures"] == 36
assert nc["NC3_alignment_ablations"]["NC3b_drop_s4_color_gauge_failures"] == 36
assert nc["NC3_alignment_ablations"]["NC3c_drop_bipartite_burnside_channel_failures"] == 2
print("[OK] Section 4 Negative control summary counts match REPORT.md 100%.")
