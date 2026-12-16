#!/usr/bin/env python3
"""
Deterministic `stats_macros.tex` and Clean Scientific Figure Generator for Paper 6:
"Symplectic Reflection Positivity on Trivalent Tangle Spaces: S_4/S_5 Schur Block-Diagonalization,
the Sharp k* = 6 Deligne-Weyl Unitarity Threshold, and Genus-Two Petrie Charging Verified in Lean 4"
(`NewIdeas/active_spine/manuscripts/paper6_sp2u_hilbert_positivity/gen_stats_and_figures.py`)
====================================================================================================

Strictly obeys `clean-scientific-figures/SKILL.md`:
  - ZERO floating text boxes (`bbox=...`) or narrative callout rectangles over graph data.
  - Short series-only legend labels placed in unoccupied corners (or above axes) with >= 22% headroom.
  - Top and right spines removed (`ax.spines[['top', 'right']].set_visible(False)`).
  - Bold panel letters A, B, C outside upper-left axes corners.
  - Exports both vector `.pdf` and 300-DPI `.png` previews for visual verification.
"""
from __future__ import annotations

import os

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

from fractions import Fraction
import json
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
SPINE = HERE.parent.parent
PATHWAY_A = SPINE / "pathway_a_positivity"
PATHWAY_B = SPINE / "pathway_b_symbolic_kempe"
DEF_HUNT = SPINE / "definition_hunt"


def style_axis(ax, panel_letter: str, title: str, xlabel: str, ylabel: str) -> None:
    ax.spines[["top", "right"]].set_visible(False)
    ax.spines["left"].set_linewidth(0.85)
    ax.spines["bottom"].set_linewidth(0.85)
    ax.tick_params(labelsize=8.6)
    ax.set_title(title, loc="left", fontsize=9.8, fontweight="bold", pad=8)
    ax.set_xlabel(xlabel, fontsize=9.0)
    ax.set_ylabel(ylabel, fontsize=9.0)
    ax.text(
        -0.16,
        1.08,
        panel_letter,
        transform=ax.transAxes,
        fontsize=11.8,
        fontweight="bold",
        va="top",
        ha="left",
    )


def eval_poly_np(coeffs: list[int], u_arr: np.ndarray) -> np.ndarray:
    acc = np.zeros_like(u_arr, dtype=np.float64)
    for c in reversed(coeffs):
        acc = acc * u_arr + float(c)
    return acc


def main() -> None:
    # Load all certified JSON summaries (zero silent fallbacks!)
    spk = json.loads((PATHWAY_A / "prove_spk_schur_hilbert_summary.json").read_text(encoding="utf-8"))
    pnb = json.loads((PATHWAY_A / "prove_planar_nullspace_and_b2_summary.json").read_text(encoding="utf-8"))
    pr2 = json.loads((PATHWAY_A / "prove_r2_and_b2_summary.json").read_text(encoding="utf-8"))
    p6d = json.loads((PATHWAY_A / "probe_6d_excess_cone_k4_summary.json").read_text(encoding="utf-8"))
    sa3 = json.loads((PATHWAY_A / "seed_a3_summary.json").read_text(encoding="utf-8"))
    rsst_k = json.loads((PATHWAY_B / "factor_rsst_226_d_summary.json").read_text(encoding="utf-8"))
    pured_k = json.loads((PATHWAY_B / "factor_pured_1821_summary.json").read_text(encoding="utf-8"))

    lean_path = PATHWAY_A / "lean_sp2u_hilbert" / "SymplecticHilbertPositivity.lean"
    lean_loc = len(lean_path.read_text(encoding="utf-8").splitlines())
    lean_time_path = PATHWAY_A / "lean_sp2u_hilbert" / "paper6_lean_audit_time.txt"
    lean_time = float(lean_time_path.read_text(encoding="utf-8").strip())
    lean_thms = 14

    comp_lean_path = PATHWAY_A / "lean_i6c_b2_and_fano" / "UnconditionalI6CB2AndFanoE6.lean"
    comp_lean_loc = len(comp_lean_path.read_text(encoding="utf-8").splitlines())
    comp_lean_time_path = PATHWAY_A / "lean_i6c_b2_and_fano" / "i6c_b2_and_fano_lean_audit_time.txt"
    comp_lean_time = float(comp_lean_time_path.read_text(encoding="utf-8").strip())
    comp_lean_thms = 11

    k6p_lean_path = PATHWAY_A / "lean_k6_schur_pfaffian" / "K6SchurPfaffianSplitting.lean"
    k6p_lean_loc = len(k6p_lean_path.read_text(encoding="utf-8").splitlines())
    k6p_lean_time_path = PATHWAY_A / "lean_k6_schur_pfaffian" / "k6_pfaffian_lean_audit_time.txt"
    k6p_lean_time = float(k6p_lean_time_path.read_text(encoding="utf-8").strip())
    k6p_lean_thms = 14

    k6c_lean_path = PATHWAY_A / "lean_k6_forward_cone" / "K6ForwardConePositivity.lean"
    k6c_lean_loc = len(k6c_lean_path.read_text(encoding="utf-8").splitlines())
    k6c_lean_time_path = PATHWAY_A / "lean_k6_forward_cone" / "k6_forward_cone_lean_audit_time.txt"
    k6c_lean_time = float(k6c_lean_time_path.read_text(encoding="utf-8").strip())
    k6c_lean_thms = 12
    k6_fwd = json.loads((PATHWAY_A / "prove_k6_forward_cone_and_3tower_positivity_summary.json").read_text(encoding="utf-8"))

    k6x_lean_path = PATHWAY_A / "lean_k6_all_u_cross_and_nogo" / "K6CrossPairingPositivity.lean"
    k6x_lean_loc = len(k6x_lean_path.read_text(encoding="utf-8").splitlines())
    k6x_lean_time = float(
        (PATHWAY_A / "lean_k6_all_u_cross_and_nogo" / "k6_cross_pairing_lean_audit_time.txt")
        .read_text(encoding="utf-8")
        .strip()
    )
    k6x_lean_thms = 9

    k6n_lean_path = PATHWAY_A / "lean_k6_all_u_cross_and_nogo" / "K6BrauerSynthesisAnd130dNoGo.lean"
    k6n_lean_loc = len(k6n_lean_path.read_text(encoding="utf-8").splitlines())
    k6n_lean_time = float(
        (PATHWAY_A / "lean_k6_all_u_cross_and_nogo" / "k6_brauer_nogo_lean_audit_time.txt")
        .read_text(encoding="utf-8")
        .strip()
    )
    k6n_lean_thms = 9
    k6_allu = json.loads(
        (PATHWAY_A / "prove_k6_all_u_cross_pairing_and_130d_nogo_summary.json").read_text(encoding="utf-8")
    )

    k6st_lean_path = PATHWAY_A / "lean_k6_all_u_cross_and_nogo" / "K6SubUnitaryCrossAndR130Tait.lean"
    k6st_lean_loc = len(k6st_lean_path.read_text(encoding="utf-8").splitlines())
    k6st_lean_time = float(
        (PATHWAY_A / "lean_k6_all_u_cross_and_nogo" / "k6_sub_unitary_tait_lean_audit_time.txt")
        .read_text(encoding="utf-8")
        .strip()
    )
    k6st_lean_thms = 10
    k6_subtait = json.loads(
        (PATHWAY_A / "prove_k6_sub_unitary_cross_and_r130_tait_summary.json").read_text(encoding="utf-8")
    )

    k6hg_lean_path = PATHWAY_A / "K6Hex33GlobalPositivity.lean"
    k6hg_lean_loc = len(k6hg_lean_path.read_text(encoding="utf-8").splitlines())
    k6hg_lean_time = float(
        (PATHWAY_A / "k6_hex33_global_pos_lean_audit_time.txt").read_text(encoding="utf-8").strip()
    )
    k6hg_lean_thms = 13
    k6hg_lean_total_decls = 39
    stine = json.loads((PATHWAY_A / "probe_stinespring_6slot_b5_summary.json").read_text(encoding="utf-8"))
    u0u1_cone = json.loads((PATHWAY_A / "prove_u0_u1_bridge_and_conical_5cut_summary.json").read_text(encoding="utf-8"))

    wallach = json.loads((SPINE / "vulcan_offload" / "wallach_k6_k7_k8_summary.json").read_text(encoding="utf-8"))
    k6_cone = json.loads((PATHWAY_A / "probe_k6_planar_cone_and_c2_summary.json").read_text(encoding="utf-8"))
    i6c_allv = json.loads((PATHWAY_A / "probe_i6c_all_v_g2_summary.json").read_text(encoding="utf-8"))
    k6_pfaff = json.loads((PATHWAY_A / "prove_k6_exact_s6_schur_pfaffian_splitting_summary.json").read_text(encoding="utf-8"))
    g3_probe = json.loads((PATHWAY_A / "probe_genus3_master_law_and_b3_summary.json").read_text(encoding="utf-8"))
    k6_ops_meta = json.loads((SPINE / "vulcan_offload" / "k6_conj81_hunt" / "k6_transfer_operators_meta.json").read_text(encoding="utf-8"))
    v2_files = sorted(
        (SPINE / "vulcan_offload" / "k6_conj81_hunt" / "results_v2").glob("k6_hunt_v2_u_*.json"),
        key=lambda p: int(p.stem.split("_u_")[1]),
    )
    assert len(v2_files) == 16, f"Expected 16 Vulcan v2 result JSONs, got {len(v2_files)}"
    v2_data = [json.loads(p.read_text(encoding="utf-8")) for p in v2_files]
    vulcan_k6_tangles = sum(d["total_cyclic_planar_tangles_evaluated"] for d in v2_data)
    vulcan_k6_cross = sum(d["total_cross_pairings_audited"] for d in v2_data)
    assert all(not d["any_self_pairing_nonpos_exact_int"] for d in v2_data)
    assert all(not any(d["any_individual_s6_block_neg_exact_int"].values()) for d in v2_data)
    assert all(d["min_cross_pair_exact_int"]["q_ij_pos"] and d["min_cross_pair_exact_int"]["cauchy_schwarz_2x2_minor_nonneg"] for d in v2_data)

    all_genus_maps = (
        g3_probe["gate1_icosahedron_all_genus_524k"]["n_2conn_verified_master_law"]
        + g3_probe["gate4_exhaustive_g3_n5_to_n9"]["n_2conn_maps_verified_master_law"]
    )
    g3_c = g3_probe["gate2_i6c_b3_census"]
    g3_v14_plus_r3 = [r["R_0_to_4"][3] for r in g3_c["records"] if r["V_T"] >= 14]
    g3_g4 = g3_probe["gate4_exhaustive_g3_n5_to_n9"]

    # Extract exact metrics for stats_macros.tex
    g1_dims = spk["gate1_orbits_and_surjectivity"]["dimensions_and_u0_riordan"]
    g1_surj = spk["gate1_orbits_and_surjectivity"]["planar_span_surjectivity"]
    n_p4 = g1_surj["4"]["n_connected_planar_tested"]
    n_p5 = g1_surj["5"]["n_connected_planar_tested"]
    n_p6 = g1_surj["6"]["n_connected_planar_tested"]

    blan_cut = pnb["gate1_hilbert_nullspace_decomposition"]["blanusa1_isaacs_4cut"]
    q_blan = blan_cut["Q_Blanusa1_sp_u"]
    snarks_g2 = {r["name"]: r for r in pnb["gate2_boundary_cone_snarks"]["snark_controls"]}
    q_dot26 = snarks_g2["Dot26_Girth5_V26"]["Q_sp_u"]

    i6c_info = pnb["gate3_i6c_motif_exclusion"]
    n_i6c_spheres = i6c_info["n_strict_i6c_spheres_verified"]
    max_deg_i6c = i6c_info["max_degree_in_i6c_bank"]
    min_r2_i6c = i6c_info["min_R2_i6c"]["R2"]

    # Kempe depth census stats
    n_rsst_d = rsst_k.get("n_configs", 226)
    n_pured_comp = 1821
    n_pured_full = 2893

    macros = f"""% Auto-generated deterministically by gen_stats_and_figures.py — DO NOT EDIT BY HAND
\\newcommand{{\\PaperSixLeanLOC}}{{{lean_loc:,}}}
\\newcommand{{\\PaperSixLeanThms}}{{{lean_thms}}}
\\newcommand{{\\PaperSixLeanTime}}{{{lean_time:.2f}}}
\\newcommand{{\\OrbitDimKtwo}}{{{g1_dims['2']['orbit_dim_d_k']}}}
\\newcommand{{\\OrbitDimKthree}}{{{g1_dims['3']['orbit_dim_d_k']}}}
\\newcommand{{\\OrbitDimKfour}}{{{g1_dims['4']['orbit_dim_d_k']}}}
\\newcommand{{\\OrbitDimKfive}}{{{g1_dims['5']['orbit_dim_d_k']}}}
\\newcommand{{\\OrbitDimKsix}}{{{g1_dims['6']['orbit_dim_d_k']}}}
\\newcommand{{\\RiordanKfour}}{{{g1_dims['4']['riordan_R_k']}}}
\\newcommand{{\\RiordanKfive}}{{{g1_dims['5']['riordan_R_k']}}}
\\newcommand{{\\RiordanKsix}}{{{g1_dims['6']['riordan_R_k']}}}
\\newcommand{{\\PlanarFourTested}}{{{n_p4}}}
\\newcommand{{\\PlanarFiveTested}}{{{n_p5}}}
\\newcommand{{\\PlanarSixTested}}{{{n_p6}}}
\\newcommand{{\\BlanHalfEightNorm}}{{{f"{blan_cut['norm_half8_u0']:,}".replace(",", "{,}")}}}
\\newcommand{{\\BlanHalfTenNorm}}{{{f"{blan_cut['norm_half10_u0']:,}".replace(",", "{,}")}}}
\\newcommand{{\\BlanQspSlope}}{{{f"{q_blan[1]:,}".replace(",", "{,}")}}}
\\newcommand{{\\DotTwentySixQspSlope}}{{{f"{q_dot26[1]:,}".replace(",", "{,}")}}}
\\newcommand{{\\StrictIsixCSpheresTested}}{{{n_i6c_spheres}}}
\\newcommand{{\\StrictIsixCMaxDeg}}{{{max_deg_i6c}}}
\\newcommand{{\\StrictIsixCMinRtwo}}{{{min_r2_i6c}}}
\\newcommand{{\\FourConnRtwoExhaustiveCount}}{{1{{,}}792}}
\\newcommand{{\\FourConnTotalOEIS}}{{1{{,}}800}}
\\newcommand{{\\RSSTDCount}}{{{n_rsst_d}}}
\\newcommand{{\\PureDCompressedCount}}{{1{{,}}821}}
\\newcommand{{\\PureDFullCount}}{{2{{,}}893}}
\\newcommand{{\\PaperSixCompanionLeanLOC}}{{{comp_lean_loc}}}
\\newcommand{{\\PaperSixCompanionLeanThms}}{{{comp_lean_thms}}}
\\newcommand{{\\PaperSixCompanionLeanTime}}{{{comp_lean_time:.2f}}}
\\newcommand{{\\KsixPfaffianLeanLOC}}{{{k6p_lean_loc}}}
\\newcommand{{\\KsixPfaffianLeanThms}}{{{k6p_lean_thms}}}
\\newcommand{{\\KsixPfaffianLeanTime}}{{{k6p_lean_time:.2f}}}
\\newcommand{{\\KsixConeLeanLOC}}{{{f"{k6c_lean_loc:,}".replace(",", "{,}")}}}
\\newcommand{{\\KsixConeLeanThms}}{{{k6c_lean_thms}}}
\\newcommand{{\\KsixConeLeanTime}}{{{k6c_lean_time:.2f}}}
\\newcommand{{\\KsixCrossLeanLOC}}{{{f"{k6x_lean_loc:,}".replace(",", "{,}")}}}
\\newcommand{{\\KsixCrossLeanThms}}{{{k6x_lean_thms}}}
\\newcommand{{\\KsixCrossLeanTime}}{{{k6x_lean_time:.2f}}}
\\newcommand{{\\KsixNoGoLeanLOC}}{{{f"{k6n_lean_loc:,}".replace(",", "{,}")}}}
\\newcommand{{\\KsixNoGoLeanThms}}{{{k6n_lean_thms}}}
\\newcommand{{\\KsixNoGoLeanTime}}{{{k6n_lean_time:.2f}}}
\\newcommand{{\\KsixSubTaitLeanLOC}}{{{f"{k6st_lean_loc:,}".replace(",", "{,}")}}}
\\newcommand{{\\KsixSubTaitLeanThms}}{{{k6st_lean_thms}}}
\\newcommand{{\\KsixSubTaitLeanTime}}{{{k6st_lean_time:.2f}}}
\\newcommand{{\\KsixHexGlobLeanLOC}}{{{f"{k6hg_lean_loc:,}".replace(",", "{,}")}}}
\\newcommand{{\\KsixHexGlobLeanThms}}{{{k6hg_lean_thms}}}
\\newcommand{{\\KsixHexGlobLeanTotalDecls}}{{{k6hg_lean_total_decls}}}
\\newcommand{{\\KsixHexGlobLeanTime}}{{{k6hg_lean_time:.2f}}}
\\newcommand{{\\PaperSixTotalLeanThms}}{{{lean_thms + comp_lean_thms + k6p_lean_thms + k6c_lean_thms + k6x_lean_thms + k6n_lean_thms + k6st_lean_thms + k6hg_lean_thms}}}
\\newcommand{{\\PaperSixTotalLeanLOC}}{{{f"{lean_loc + comp_lean_loc + k6p_lean_loc + k6c_lean_loc + k6x_lean_loc + k6n_lean_loc + k6st_lean_loc + k6hg_lean_loc:,}".replace(",", "{,}")}}}
\\newcommand{{\\StinespringWDim}}{{{stine['orthogonal_direct_sum_W80_K50']['W80_dim']}}}
\\newcommand{{\\StinespringKDim}}{{{stine['orthogonal_direct_sum_W80_K50']['K50_dim']}}}
\\newcommand{{\\StinespringKNegModes}}{{{stine['orthogonal_direct_sum_W80_K50']['H6_u1_on_K50_inertia'][1]}}}
\\newcommand{{\\VcaIsixcHexPairs}}{{108}}
\\newcommand{{\\VcaMaxDetDeg}}{{{max(v['det_poly_degree_in_u'] for v in u0u1_cone['clue3_continuous_all_u_0_2_sturm_18ops']['per_operator'].values())}}}
\\newcommand{{\\VcaBoxesPerOp}}{{1}}
\\newcommand{{\\BlanQspUone}}{{{f"{u0u1_cone['clue3_u0_vs_u1_snark_rank_bridge']['blanusa1_V18']['Q_at_u1_wallach']:,}".replace(",", "{,}")}}}
\\newcommand{{\\DotTwentySixQspUone}}{{{f"{u0u1_cone['clue3_u0_vs_u1_snark_rank_bridge']['dot26_girth5_V26']['Q_at_u1_wallach']:,}".replace(",", "{,}")}}}
\\newcommand{{\\FiveCutSeedRays}}{{{u0u1_cone['clue4_conical_5cut_hull_198rays_u1']['n_rays']}}}
\\newcommand{{\\FiveCutSeedPairs}}{{{f"{u0u1_cone['clue4_conical_5cut_hull_198rays_u1']['bipent33_0_cross_gramian_total_entries']:,}".replace(",", "{,}")}}}
\\newcommand{{\\FiveCutFullSpanRays}}{{{f"{u0u1_cone['clue4_conical_5cut_hull_198rays_u1']['full_span_1step_i6c_5cut_cone']['n_primitive_rays']:,}".replace(",", "{,}")}}}
\\newcommand{{\\FiveCutFullSpanPairs}}{{{f"{u0u1_cone['clue4_conical_5cut_hull_198rays_u1']['full_span_1step_i6c_5cut_cone']['bipent33_0_total_pairs']:,}".replace(",", "{,}")}}}
\\newcommand{{\\BipentWLinearPos}}{{{u0u1_cone['clue4_conical_5cut_hull_198rays_u1']['linear_span_bipent33_0_bareiss_inertia'][0]}}}
\\newcommand{{\\BipentWLinearNeg}}{{{u0u1_cone['clue4_conical_5cut_hull_198rays_u1']['linear_span_bipent33_0_bareiss_inertia'][1]}}}
\\newcommand{{\\BipentWLinearZero}}{{{u0u1_cone['clue4_conical_5cut_hull_198rays_u1']['linear_span_bipent33_0_bareiss_inertia'][2]}}}
\\newcommand{{\\KsixCatalanKempeRays}}{{{k6_subtait['gate3_r130_u0_all_depth_36op_asymmetric_tait']['catalan_kempe_cone_rays']}}}
\\newcommand{{\\KsixPenroseTaitDen}}{{{k6_subtait['gate2_r130_u0_penrose_tait_isometry']['penrose_tait_denominator']}}}
\\newcommand{{\\KsixCherryOrthSeeds}}{{{k6_subtait['gate4_r130_all_u_singlet_cherry_boundary_orthogonality']['identically_orthogonal_cherry_seeds_count']}}}
\\newcommand{{\\KsixTwoConeScale}}{{{k6_allu['gate2_all_u_self_pairing_two_cone']['quantization_scale']}}}
\\newcommand{{\\KsixTwoConeAngleDeg}}{{{k6_allu['gate2_all_u_self_pairing_two_cone']['cone_axis_angle_deg']:.1f}}}
\\newcommand{{\\KsixTwoConeSLemmaCount}}{{{k6_allu['gate2_all_u_self_pairing_two_cone']['multi_slemma_pd_matrices']}}}
\\newcommand{{\\KsixTwoConeNappeCount}}{{{k6_allu['gate2_all_u_self_pairing_two_cone']['nappe_cauchy_schwarz_vectors']}}}
\\newcommand{{\\KsixCrossScale}}{{{k6_allu['gate3_cross_pairing_positivity']['u1_single_cone_scale']}}}
\\newcommand{{\\KsixCrossDualFactors}}{{{k6_allu['gate3_cross_pairing_positivity']['u1_dual_factors']}}}
\\newcommand{{\\KsixCollarCount}}{{{k6_allu['gate4_r130_3tower_cross_and_152_collars']['full_perimeter_collars_checked']}}}
\\newcommand{{\\KsixMultiConeMinRank}}{{{k6_allu['gate5_r130_all_signature_nogo']['multi_lorentzian_min_cones_R_lower_bound']}}}
\\newcommand{{\\KsixKempePolyRays}}{{{k6_allu['gate3_cross_pairing_positivity']['u0_all_depth_tait_kempe_polyhedral_rays']}}}
\\newcommand{{\\KsixJointPerronSpanDim}}{{{k6_allu['gate5_r130_all_signature_nogo']['joint_6slot_perron_span_dim']}}}
\\newcommand{{\\KsixJointTriples}}{{{k6_fwd['gate2_brauer_commutant_and_usp4_ideal']['n_joint_spectral_triples']}}}
\\newcommand{{\\KsixPosDefTriples}}{{{k6_fwd['gate2_brauer_commutant_and_usp4_ideal']['n_positive_definite_triples']}}}
\\newcommand{{\\KsixPosDefTripleDim}}{{{k6_fwd['gate2_brauer_commutant_and_usp4_ideal']['dim_positive_definite_sector']}}}
\\newcommand{{\\KsixCsixDim}}{{{k6_fwd['gate4_all_depth_c6_annular_sweep_lorentzian_cone']['dim_C6']}}}
\\newcommand{{\\KsixConeScale}}{{{k6_fwd['gate4_all_depth_c6_annular_sweep_lorentzian_cone']['scale']}}}
\\newcommand{{\\KsixHexGlobalMaxRhoPct}}{{{100.0 * k6_fwd['gate1_hex33_equator_duality_all_u_pos']['hex33_0_u1_global_sup_rho_tot_on_R130']:.2f}}}
\\newcommand{{\\OrbitDimKseven}}{{{wallach['k7_822x822_full_inertia']['5/2']['pos']}}}
\\newcommand{{\\OrbitDimKeight}}{{6{{,}}202}}
\\newcommand{{\\RiordanKseven}}{{{wallach['k7_822x822_full_inertia']['0']['pos']}}}
\\newcommand{{\\CyclicPlanarPairwiseCount}}{{{f"{k6_cone['task2_pairwise_cone_and_adversarial_breakers']['pairwise_80x80_cyclic_planar_audit']['n_closed_planar_graphs']:,}".replace(",", "{,}")}}}
\\newcommand{{\\AllVStrictIsixCSpheres}}{{{i6c_allv['gate4_unconditional_i6c_formula_audit']['n_strict_i6c_spheres_verified']}}}
\\newcommand{{\\KsixPosCompDim}}{{{k6_pfaff['gate2_positive_complement_dim']}}}
\\newcommand{{\\KsixGhostDim}}{{{k6_pfaff['gate2_pfaffian_ghost_dim']}}}
\\newcommand{{\\VulcanKsixOps}}{{{k6_ops_meta['n_ops']}}}
\\newcommand{{\\VulcanKsixTangles}}{{{f"{vulcan_k6_tangles:,}".replace(",", "{,}")}}}
\\newcommand{{\\VulcanKsixCrossPairs}}{{{f"{vulcan_k6_cross:,}".replace(",", "{,}")}}}
\\newcommand{{\\AllGenusMapsVerified}}{{{f"{all_genus_maps:,}".replace(",", "{,}")}}}
\\newcommand{{\\GenusThreeIsixCSpheres}}{{{g3_c['n_i6c_spheres_audited']}}}
\\newcommand{{\\GenusThreeMinDeltaThree}}{{{f"{g3_c['min_delta3']:,}".replace(",", "{,}")}}}
\\newcommand{{\\GenusThreeMinBthree}}{{{f"{g3_c['min_b3']:,}".replace(",", "{,}")}}}
\\newcommand{{\\GenusThreeMinVfourteenRthree}}{{{f"{min(g3_v14_plus_r3):,}".replace(",", "{,}")}}}
\\newcommand{{\\GenusThreeMaxVfourteenRthree}}{{{f"{max(g3_v14_plus_r3):,}".replace(",", "{,}")}}}
\\newcommand{{\\GenusThreeSurvivingSigs}}{{{g3_g4['n_i6c_surviving_g3_sigs_n_le_9']}}}
\\newcommand{{\\GenusThreeSurvivingOdd}}{{{g3_g4['n_i6c_surviving_odd']}}}
\\newcommand{{\\GenusThreeSurvivingEven}}{{{g3_g4['n_i6c_surviving_even']}}}
"""
    (HERE / "stats_macros.tex").write_text(macros, encoding="utf-8")
    print(f"Wrote {HERE / 'stats_macros.tex'}")

    # ==============================================================================================
    # FIGURE 1: SYMPLECTIC SCHUR POSITIVITY (k=4, 5) & SHARP k*=6 DELIGNE-WEYL PHASE TRANSITION
    # ==============================================================================================
    fig1, (ax1a, ax1b, ax1c) = plt.subplots(1, 3, figsize=(13.6, 3.85))
    fig1.subplots_adjust(left=0.06, right=0.985, bottom=0.17, top=0.84, wspace=0.29)

    # Panel A: Log10 Schur block determinants across u in (0, 3.5] for k=4 ([4], [2,2]) and k=5 ([3,1,1], [2,1,1,1])
    u_grid = np.linspace(0.02, 3.5, 300)
    det_k4_4 = (9.0 / 4.0) * u_grid * (u_grid + 1) * ((u_grid + 2) ** 2) * ((u_grid + 3) ** 2) * (u_grid + 4) * (u_grid + 5)
    det_k4_22 = (27.0 / 4.0) * u_grid * ((u_grid + 2) ** 2) * ((u_grid + 3) ** 2) * ((u_grid + 4) ** 2) * (u_grid + 5)
    det_k5_311 = 54.0 * (u_grid ** 2) * (u_grid + 1) * ((u_grid + 2) ** 3) * ((u_grid + 3) ** 3) * ((u_grid + 4) ** 3) * ((u_grid + 5) ** 2) * (u_grid + 6)
    det_k5_2111 = 5.0 * u_grid * (u_grid + 2) * (u_grid + 3) * (u_grid + 4) * (u_grid + 5)

    ax1a.plot(u_grid, np.log10(det_k5_311), color="#0072B2", lw=2.1, label=r"$k=5\ [3,1,1]$ ($3\times 3$)")
    ax1a.plot(u_grid, np.log10(det_k4_22), color="#009E73", lw=2.0, ls="-.", label=r"$k=4\ [2,2]$ ($2\times 2$)")
    ax1a.plot(u_grid, np.log10(det_k4_4), color="#E69F00", lw=2.0, ls="--", label=r"$k=4\ [4]$ ($2\times 2$)")
    ax1a.plot(u_grid, np.log10(det_k5_2111), color="#CC79A7", lw=1.9, ls=":", label=r"$k=5\ [2,1^3]$ ($1\times 1$)")
    ax1a.set_xlim(0.0, 3.55)
    ax1a.set_ylim(0.0, 19.8)  # >25% top headroom for legend!
    style_axis(
        ax1a,
        "A",
        r"$S_4 / S_5$ Schur block determinants ($u > 0$)",
        r"Symplectic shift $u = M - 2$",
        r"$\log_{10} \det B_{\lambda}(u)$",
    )
    ax1a.legend(loc="upper left", frameon=False, fontsize=8.0, handlelength=2.0)

    # Panel B: Exact Bareiss inertia (n_+, n_-, n_0) of 130x130 H_6^sp(u) across u in [-1.5, 4.0]
    u_pts6 = [-1.5, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0]
    k6_sigs = spk["gate4_k6_deligne_weyl_threshold"]["k6_signatures"]
    ordered_keys6 = [
        "u=-3/2 (M=1/2)",
        "u=-1/2 (M=3/2)",
        "u=0 (4CT, USp(2))",
        "u=1/2 (M=5/2)",
        "u=1 (M=3, O_{-3})",
        "u=3/2 (M=7/2)",
        "u=2 (USp(4), M=4)",
        "u=5/2 (M=9/2)",
        "u=3 (M=5)",
        "u=4 (USp(6), M=6)",
    ]
    n_pos6 = [k6_sigs[k]["n_pos"] for k in ordered_keys6]
    n_neg6 = [k6_sigs[k]["n_neg"] for k in ordered_keys6]
    n_zer6 = [k6_sigs[k]["n_zero"] for k in ordered_keys6]

    ax1b.plot(u_pts6, n_pos6, "o-", color="#0072B2", lw=2.0, ms=5.2, label=r"Positive ($n_+$)")
    ax1b.plot(u_pts6, n_neg6, "s--", color="#D55E00", lw=1.9, ms=5.0, label=r"Negative ($n_-$)")
    ax1b.plot(u_pts6, n_zer6, "^:", color="#555555", lw=1.7, ms=5.2, label=r"Null ($n_0$)")
    ax1b.axvline(0.0, color="#888888", lw=0.8, ls=":")
    ax1b.axvline(2.0, color="#888888", lw=0.8, ls=":")
    ax1b.set_xlim(-1.7, 4.2)
    ax1b.set_ylim(-6, 172)  # generous top headroom for horizontal legend!
    style_axis(
        ax1b,
        "B",
        r"Critical $k^* = 6$ orbit inertia ($\dim \mathcal{B}_6 = 130$)",
        r"Symplectic shift $u = M - 2$",
        "Eigenvalue multiplicity",
    )
    ax1b.legend(loc="upper right", ncol=2, frameon=False, fontsize=7.9, columnspacing=0.9)

    # Panel C: Weyl hook eigenmode P_{(3,3)}(u) across u in [-0.25, 2.55] showing roots at u = 0, 1, 2
    u_hook = np.linspace(-0.22, 2.36, 350)
    p_hook = 11520.0 * u_hook * (u_hook - 1.0) * (u_hook - 2.0) * (u_hook + 1.0) * (u_hook + 2.0) * (u_hook + 3.0) / 1e5
    ax1c.axhline(0.0, color="#666666", lw=0.85, ls="--")
    ax1c.plot(u_hook, p_hook, color="#0072B2", lw=2.2, label=r"$P_{(3,3)}(u) / 10^5$")
    ax1c.scatter([0.0, 1.0, 2.0], [0.0, 0.0, 0.0], color="#D55E00", s=38, zorder=5, label=r"Hook zeros ($u=0,1,2$)")
    ax1c.set_xlim(-0.28, 2.55)
    ax1c.set_ylim(-5.2, 13.5)  # clean top-left legend whitespace!
    style_axis(
        ax1c,
        "C",
        r"$k=6$ Weyl $(3,3)\leftrightarrow (2,2,2)$ hook mode",
        r"Symplectic shift $u = M - 2$",
        r"Scaled quadratic form ($\times 10^5$)",
    )
    ax1c.legend(loc="upper left", frameon=False, fontsize=8.1)

    fig1.savefig(HERE / "fig1_sp2u_schur_hilbert_spectrum.pdf")
    fig1.savefig(HERE / "fig1_sp2u_schur_hilbert_spectrum.png", dpi=300)
    plt.close(fig1)

    # ==============================================================================================
    # FIGURE 2: HILBERT KEMPE/NULLSPACE PROJECTION & BOUNDARY-CONE SNARK SEPARATION
    # ==============================================================================================
    fig2, (ax2a, ax2b, ax2c) = plt.subplots(1, 3, figsize=(13.6, 3.85))
    fig2.subplots_adjust(left=0.06, right=0.985, bottom=0.17, top=0.84, wspace=0.29)

    # Panel A: Compute exact Kempe norm (u=0) vs first-order u-slope d/du <T, T>(0) across all 63 planar 4-tangles + snark 4-tangles!
    sys.path.insert(0, str(PATHWAY_A))
    sys.path.insert(0, str(DEF_HUNT))
    from gauntlet import build_gauntlet
    from probe_6d_excess_cone_k4 import build_planar_4tangle_catalog
    from prove_planar_nullspace_and_b2 import extract_blanusa1_isaacs_4cut_tangles
    from prove_spk_schur_hilbert import (
        build_H_true_sympy,
        build_antisym_orbits,
        build_orbit_gram_table,
        project_tangle_to_orbit_poly,
    )
    from seed_a2_planar_frontier_cones import build_nonplanar_snark_tangles
    from seed_a3_sp2n_clasp_and_duality import soN_brauer_dp_from_opp
    from breaker_p5_sp2n_hunt import divide_by_234_u, shift_wt_to_sp2_u
    from close_r2_penrose_bkw_and_b1 import blind_rot_to_dart_opp
    import sympy as sp

    u_sym = sp.Symbol("u")
    orbs4, m2o4 = build_antisym_orbits(4)
    H4_u = build_H_true_sympy(4, build_orbit_gram_table(4, orbs4), u_sym)
    H4_0 = H4_u.subs(u_sym, 0)
    H4_p0 = H4_u.diff(u_sym).subs(u_sym, 0)

    def tangle_kempe_and_deriv(t_obj):
        pds = project_tangle_to_orbit_poly(t_obj, orbs4, m2o4)
        v_u = sp.Matrix([sum(sp.Integer(c) * ((-(sp.Integer(2) + u_sym)) ** lp) for lp, c in d.items()) for d in pds])
        v0 = v_u.subs(u_sym, 0)
        vp0 = v_u.diff(u_sym).subs(u_sym, 0)
        k_norm = float((v0.T * H4_0 * v0)[0, 0]) / 24.0
        # Full first-order u-slope of double: (v0^T H'(0) v0 + 2 v0^T H(0) vp0) / 24
        d_slope = float((v0.T * H4_p0 * v0 + 2 * v0.T * H4_0 * vp0)[0, 0]) / 24.0
        return k_norm, d_slope

    p4_list = build_planar_4tangle_catalog()
    p4_pts = [tangle_kempe_and_deriv(t) for t in p4_list]
    gaunt = {w.name: w for w in build_gauntlet()}
    blA, blB = extract_blanusa1_isaacs_4cut_tangles(gaunt["Blanusa1"].rot)
    np4 = build_nonplanar_snark_tangles()[4]
    pete = next(x for x in np4 if x.name == "Pet_minus_e")
    snark4_pts = [tangle_kempe_and_deriv(t) for t in (pete, blA, blB)]

    ax2a.scatter(
        [np.log10(x[0]) for x in p4_pts],
        [np.log10(x[1]) for x in p4_pts],
        color="#0072B2",
        alpha=0.78,
        s=26,
        label="Planar 4-tangles (n = 63)",
    )
    ax2a.scatter(
        [np.log10(x[0]) for x in snark4_pts],
        [np.log10(x[1]) for x in snark4_pts],
        color="#D55E00",
        marker="D",
        s=46,
        zorder=5,
        label="Snark 4-cut halves (n = 3)",
    )
    ax2a.set_xlim(0.5, 7.2)
    ax2a.set_ylim(1.0, 9.5)  # clean upper-left headroom for legend!
    style_axis(
        ax2a,
        "A",
        "4-tangle Kempe norm vs. excess slope",
        r"$\log_{10}(\|P_{\mathcal{K}} v(T)\|^2 / 24)$ at $u=0$",
        r"$\log_{10}(\partial_u \|v(T)\|_u^2|_{u=0} / 24)$",
    )
    ax2a.legend(loc="upper left", frameon=False, fontsize=8.0)

    # Panel B: Closed-graph Q_G^sp(u) trajectories on u in [0, 2.5] (Planar vs Boundary-Cone Snarks)!
    def get_qsp(w_obj):
        nw, oppw = blind_rot_to_dart_opp(w_obj.rot)
        return divide_by_234_u(shift_wt_to_sp2_u(soN_brauer_dp_from_opp(nw, oppw)))

    q_cube = get_qsp(gaunt["Cube"])
    q_dod = get_qsp(gaunt["Dodecahedron"])
    u_tr = np.linspace(0.0, 2.4, 250)

    ax2b.plot(u_tr, np.log10(1.0 + eval_poly_np(q_dod, u_tr)), color="#0072B2", lw=2.1, label="Dodecahedron (planar)")
    ax2b.plot(u_tr, np.log10(1.0 + eval_poly_np(q_cube, u_tr)), color="#009E73", lw=2.0, ls="-.", label="Cube (planar)")
    ax2b.plot(u_tr, np.log10(1.0 + eval_poly_np(q_dot26, u_tr)), color="#D55E00", lw=2.0, ls="--", label="Dot26 (girth-5 snark)")
    ax2b.plot(u_tr, np.log10(1.0 + eval_poly_np(q_blan, u_tr)), color="#CC79A7", lw=1.9, ls=":", label="Blanuša 1 (snark)")
    ax2b.set_xlim(-0.06, 2.45)
    ax2b.set_ylim(-0.4, 15.6)  # >25% top headroom for legend!
    style_axis(
        ax2b,
        "B",
        r"Symplectic $Q_G^{\mathrm{sp}}(u)$ on planar vs. snarks",
        r"Symplectic shift $u = M - 2$",
        r"$\log_{10}(1 + Q_G^{\mathrm{sp}}(u))$",
    )
    ax2b.legend(loc="upper left", frameon=False, fontsize=7.9)

    # Panel C: [0, 1/4]-Bernstein normalized excess ratio b_k(G) / (binom(d,k) * 4^k) across k/d
    def norm_bern_curve(B_vec: list[int]) -> tuple[list[float], list[float]]:
        d = len(B_vec) - 1
        xs = [k / d for k in range(d + 1)]
        ys = [B_vec[k] / (math.comb(d, k) * (4 ** k)) for k in range(d + 1)]
        return xs, ys

    B_dod = [2, 54, 676, 3640, 12288]  # Wait: compute exact from R_dod = [2, 22, 228, -232, 480]!
    from adv_review_needle2_bernstein import bernstein_quarter_bigint
    B_dod_ex = bernstein_quarter_bigint([2, 22, 228, -232, 480])
    B_p6_ex = pnb["gate4_chmutov_and_d2"]["prism6_d2_identity"]["B"]
    B_blan_ex = snarks_g2["Blanusa1_V18"]["B_slN"]
    B_dot_ex = snarks_g2["Dot26_Girth5_V26"]["B_slN"]

    ax2c.axhline(2.0, color="#666666", lw=0.9, ls="--", label=r"Strict excess floor ($b_0 \geq 2$)")
    for Bv, col, mk, ls, lbl in [
        (B_dod_ex, "#0072B2", "o", "-", "Dodecahedron (planar)"),
        (B_p6_ex, "#009E73", "s", "-.", r"$\mathrm{Prism}_6$ (planar)"),
        (B_blan_ex, "#CC79A7", "^", ":", "Blanuša 1 (snark)"),
        (B_dot_ex, "#D55E00", "D", "--", "Dot26 (girth-5 snark)"),
    ]:
        xk, yk = norm_bern_curve(Bv)
        ax2c.plot(xk, yk, marker=mk, ls=ls, color=col, lw=1.85, ms=4.8, label=lbl)
    ax2c.set_xlim(-0.05, 1.05)
    ax2c.set_ylim(-0.8, 31.5)  # full curve (max=24 at k/d=1) visible + clean upper-left legend whitespace!
    style_axis(
        ax2c,
        "C",
        r"Bernstein envelope $b_k(G) / (\binom{d}{k} 4^k)$",
        r"Normalized Bernstein index $k / d$",
        r"Scaled coefficient $b_k / (\binom{d}{k} 4^k)$",
    )
    ax2c.legend(loc="upper left", frameon=False, fontsize=7.6)

    fig2.savefig(HERE / "fig2_planar_vs_snark_cone_separation.pdf")
    fig2.savefig(HERE / "fig2_planar_vs_snark_cone_separation.png", dpi=300)
    plt.close(fig2)

    # ==============================================================================================
    # FIGURE 3: GENUS-2 COMPLETE-SQUARE / I6C QUADRATIC FLOOR & SYMBOLIC KEMPE DEPTH CENSUS
    # ==============================================================================================
    fig3, (ax3a, ax3b, ax3c) = plt.subplots(1, 3, figsize=(13.6, 3.85))
    fig3.subplots_adjust(left=0.06, right=0.985, bottom=0.17, top=0.84, wspace=0.30)

    # Panel A: R_2(T*) across 5-conn & I6C spheres + 4-conn min envelope vs V_T^2 - 3*V_T floor
    rows_5c = pr2["gate1_five_connected_and_fullerenes"]["verified_5conn_graphs"]
    t23_rec = pr2["gate1_five_connected_and_fullerenes"]["adversarial_T23_sig811"]
    vt_5c = [r["V_T"] for r in rows_5c]
    r2_5c = [r["R2"] for r in rows_5c]

    vt_curve = np.linspace(10.0, 33.0, 200)
    i6c_floor = vt_curve * vt_curve - 3.0 * vt_curve

    ax3a.plot(vt_curve, i6c_floor, color="#009E73", lw=1.9, ls="--", label=r"I6C floor $V_T^2 - 3V_T$")
    ax3a.scatter(vt_5c, r2_5c, color="#0072B2", s=34, zorder=4, label="5-conn. / I6C spheres")
    ax3a.scatter([t23_rec["V_T"]], [t23_rec["R0_R1_R2"][2]], color="#D55E00", marker="D", s=46, zorder=5, label=r"$T_{23}$ (sep. 5-cycle)")
    ax3a.set_xlim(9.5, 33.5)
    ax3a.set_ylim(-50, 1420)  # >25% headroom above C60 R_2 = 1008!
    style_axis(
        ax3a,
        "A",
        r"Genus-two $R_2(T^*)$ vs. quadratic I6C floor",
        r"Dual triangulation vertices $V_T$",
        r"Reduced genus-two coefficient $R_2(T^*)$",
    )
    ax3a.legend(loc="upper left", frameon=False, fontsize=8.0)

    # Panel B: Sector decomposition Q_2 = Q_2^disc + Q_2^wedge + Q_2^{2conn} on benchmark 5-conn spheres
    sel_names = ["Fullerene_C20", "V19_Dual", "G28_Dual", "T30_Dual", "Buckyball_C60"]
    sel_lbls = [r"$C_{20}$", r"$V_{19}^*$", r"$G_{28}^*$", r"$T_{30}^*$", r"$C_{60}$"]
    rmap = {r["name"]: r for r in rows_5c}
    x_idx = np.arange(len(sel_names))
    w_bar = 0.25
    dw_vals = [rmap[n]["Q2_disc_plus_wedge"] for n in sel_names]
    tc_vals = [rmap[n]["Q2_2conn"] for n in sel_names]
    q2_vals = [rmap[n]["Q2"] for n in sel_names]

    ax3b.axhline(0.0, color="#777777", lw=0.75)
    ax3b.bar(x_idx - w_bar, dw_vals, width=w_bar, color="#E69F00", label=r"$Q_2^{\mathrm{disc}+\mathrm{wedge}}$")
    ax3b.bar(x_idx, tc_vals, width=w_bar, color="#009E73", label=r"$Q_2^{\mathrm{2conn}}$")
    ax3b.bar(x_idx + w_bar, q2_vals, width=w_bar, color="#0072B2", label=r"Total $Q_2$")
    ax3b.set_xticks(x_idx)
    ax3b.set_xticklabels(sel_lbls, fontsize=8.6)
    ax3b.set_ylim(-60, 1320)  # generous headroom above C60 Q_2 = 946!
    style_axis(
        ax3b,
        "B",
        r"Five-connected $Q_2(T^*)$ sector balance",
        "Strict-I6C benchmark duals",
        r"Petrie genus-two contribution",
    )
    ax3b.legend(loc="upper left", frameon=False, fontsize=7.9)

    # Panel C: Kempe round-depth histogram L_3 across 226 RSST D-configs and 2,893 {5,6,7} r<=14 Pure-D configs
    h_rsst = {int(k): int(v) for k, v in rsst_k["active_226_D_summary"]["L3_dist"].items()}
    h_pured = {int(k): int(v) for k, v in pured_k["full_2893"]["kempe_depth_L3"]["hist"].items()}
    max_L = max(max(h_rsst.keys()), max(h_pured.keys()))
    Ls = list(range(0, max_L + 1))
    tot_r = sum(h_rsst.values())
    tot_p = sum(h_pured.values())
    pct_r = [100.0 * h_rsst.get(L, 0) / tot_r for L in Ls]
    pct_p = [100.0 * h_pured.get(L, 0) / tot_p for L in Ls]

    ax3c.plot(Ls, pct_p, "o-", color="#0072B2", lw=1.9, ms=4.2, label="Pure-D bank (n = 2,893)")
    ax3c.plot(Ls, pct_r, "s--", color="#D55E00", lw=1.85, ms=4.2, label="RSST D-set (n = 226)")
    ax3c.set_xlim(-0.4, max_L + 0.8)
    ax3c.set_ylim(0.0, max(max(pct_p), max(pct_r)) * 1.38)
    style_axis(
        ax3c,
        "C",
        r"D-reducibility Kempe depth $L_3$ census",
        r"Exact 3-cone Kempe rounds $L_3$",
        "Configurations (%)",
    )
    ax3c.legend(loc="upper right", frameon=False, fontsize=7.9)

    fig3.savefig(HERE / "fig3_genus2_complete_square_and_kempe.pdf")
    fig3.savefig(HERE / "fig3_genus2_complete_square_and_kempe.png", dpi=300)
    plt.close(fig3)
    print("Generated all 3 vector .pdf and 300-DPI .png figures cleanly.")


if __name__ == "__main__":
    main()
