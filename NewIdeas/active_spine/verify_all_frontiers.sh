#!/usr/bin/env zsh
set -euo pipefail

# Master Zero-Trust Frontier Verification Harness
# Runs all fast standalone active-spine verifiers:
#   [1/14] Route 2 (`lean584/`): Strictly-584 Pure-RSST Lean 4 kernel proof (`6/6` zero-trust gates)
#   [2/14] Route 2 (`lean585/`): Strictly-585 Pure-RSST Lean 4 kernel proof (`6/6` zero-trust gates)
#   [3/14] Route 1 (`route1_586_kernel/`): Strictly-586 Lean 4 kernel proof (`6/6` zero-trust gates)
#   [4/14] Route 3 (`route3_steinberger_r14/`): Zero-float exact-Z proof of {5,6,7} r<=14 Pure-D
#   [5/14] Route 3 (`all_degree_r14/`): Clamped-I (dist>=2), 23-thm Lean 0-C spine, & r=13/14 transition
#   [6/14] Route 4 (`FourColor/ZeroKempe/` + `higher_fulleroid_probe/`): 51 Lean theorems + IPR 24/24
#   [7/14] Front 3 (`front3_kappa5_moonshot/`): V=19 strict I6C falsification of Law 3C-L1
#   [8/14] Paper 4 (`definition_hunt/`): 18 Pure-Kernel Lean 4 theorems (Dodecahedron + Snark S70)
#   [9/14] Paper 5 (`definition_hunt/`): 10 Pure-Kernel Lean 4 theorems (Bar-Natan sl(N) / so(N) / BKW)
#  [10/14] Pathway A (`pathway_a_positivity/`): Symplectic sp(2+u) Schur Positivity, k*=6 Threshold, & I6C b2
#  [11/14] Paper 6 (`pathway_a_positivity/`): 14 Pure-Kernel Lean 4 theorems (SymplecticHilbertPositivity.lean)
#  [12/14] All-V I6C Genus-2 Closure, k=7/8 Wallach C++17, Fano E6, Parametric 2-Cone, & 11-Thm Pure Lean 4
#  [13/14] Exact k=6 S_6-Schur Pfaffian Splitting (14 Thms), All-Depth k=6 Forward Cones (12 Thms), & All-[0,inf) Cross / R^130 36-Op Tait / 130D No-Go (28 Thms)
#  [14/14] Human-Interpretability & Anti-Bloat Gate (`audit_human_interpretability.py`)

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$REPO_ROOT"

echo "========================================================================"
echo "  [1/14] Route 2: Strictly-584 Lean 4 Kernel Audit (Main584.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/run_584_kernel_audit.py

echo ""
echo "========================================================================"
echo "  [2/14] Route 2: Strictly-585 Lean 4 Kernel Audit (Main585.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/route2_sub586_extremal/lean585/run_585_kernel_audit.py

echo ""
echo "========================================================================"
echo "  [3/14] Route 1: Strictly-586 Lean 4 Kernel Audit (Main586.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/route1_586_kernel/run_586_kernel_audit.py

echo ""
echo "========================================================================"
echo "  [4/14] Route 3: Zero-Float Exact-Z {5,6,7} r<=14 Pure-D Theorem"
echo "========================================================================"
python3 NewIdeas/active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py

echo ""
echo "========================================================================"
echo "  [5/14] Route 3: All-Degree r<=14 Clamped-I (dist>=2/3), Lean 0-C Spine, & r=13/14 Transition"
echo "========================================================================"
python3 NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_clamped_I_dist2sound_exact_int.py
python3 NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_clamped_I_147k_exact_int.py
python3 NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_phase11_om0_exact_int.py
python3 NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_steinberger_all_deg_r14_exact_int.py
python3 NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_lean_steinberger_spine.py
python3 NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_r13_vs_r14_phase_transition.py

echo ""
echo "========================================================================"
echo "  [6/14] Route 4: Promoted FourColor/ZeroKempe (51 Thms) + IPR 24/24"
echo "========================================================================"
python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/verify_route4.py
python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/higher_fulleroid_probe/verify_ipr_and_crown_phase_transitions.py

echo ""
echo "========================================================================"
echo "  [7/14] Front 3 (Retired): V=19 Strict I6C Law 3C-L1 Falsification"
echo "========================================================================"
python3 NewIdeas/active_spine/front3_kappa5_moonshot/verify_law3cl1_v19_counterexample.py

echo ""
echo "========================================================================"
echo "  [8/14] Paper 4: Pure-Kernel Lean 4 Audit (18 Thms: Dodecahedron + S70)"
echo "========================================================================"
python3 NewIdeas/active_spine/definition_hunt/verify_paper4_lean_axioms.py

echo ""
echo "========================================================================"
echo "  [9/14] Paper 5: Pure-Kernel Lean 4 Audit (10 Thms: Bar-Natan sl(N)/so(N)/BKW)"
echo "========================================================================"
python3 NewIdeas/active_spine/definition_hunt/verify_paper5_lean_axioms.py

echo ""
echo "========================================================================"
echo "  [10/14] Pathway A: Symplectic sp(2+u) Schur Positivity, k*=6 Threshold, & I6C b2"
echo "========================================================================"
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/seed_a2_planar_frontier_cones.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/probe_6d_excess_cone_k4.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/prove_spk_schur_hilbert.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/prove_planar_nullspace_and_b2.py

echo ""
echo "========================================================================"
echo "  [11/14] Paper 6: Pure-Kernel Lean 4 Audit (14 Thms: SymplecticHilbertPositivity.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/pathway_a_positivity/verify_lean_sp2u_hilbert.py

echo ""
echo "========================================================================"
echo "  [12/14] All-V I6C Genus-2 Closure, k=7/8 Wallach C++17, Fano E6, 2-Cone, & 11-Thm Lean 4"
echo "========================================================================"
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/vulcan_offload/run_wallach_schur_pipeline.py --mode local-verify
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/probe_i6c_all_v_g2_closure.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/probe_k6_planar_cone_and_c2_spider.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/fano_e6_probe/probe_choi_kim_e6_fano.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_b_symbolic_kempe/probe_parametric_twocone_families.py
python3 NewIdeas/active_spine/pathway_a_positivity/verify_lean_i6c_b2_and_fano.py

echo ""
echo "========================================================================"
echo "  [13/14] Paper 6 k=6 Pfaffian Splitting, All-u Forward Cones, [0,inf) Cross-Pairings, R^130 Tait, & 130D No-Go (54 Thms)"
echo "========================================================================"
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/prove_k6_exact_s6_schur_pfaffian_splitting.py
python3 NewIdeas/active_spine/pathway_a_positivity/verify_lean_k6_schur_pfaffian.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/prove_k6_forward_cone_and_3tower_positivity.py
python3 NewIdeas/active_spine/pathway_a_positivity/verify_lean_k6_forward_cone.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/prove_k6_all_u_cross_pairing_and_130d_nogo.py --no-torch
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 NewIdeas/active_spine/pathway_a_positivity/prove_k6_sub_unitary_cross_and_r130_tait.py --no-torch
python3 NewIdeas/active_spine/pathway_a_positivity/verify_lean_k6_all_u_cross_and_nogo.py

echo ""
echo "========================================================================"
echo "  [14/14] Human-Interpretability & Anti-Bloat Audit Gate"
echo "========================================================================"
python3 NewIdeas/active_spine/audit_human_interpretability.py

echo ""
echo "========================================================================"
echo "  ALL 14/14 FRONTIER ZERO-TRUST VERIFICATION SUITES PASSED (EXIT 0)"
echo "========================================================================"
