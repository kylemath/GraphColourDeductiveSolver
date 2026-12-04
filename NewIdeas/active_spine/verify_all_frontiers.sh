#!/usr/bin/env zsh
set -euo pipefail

# Master Zero-Trust Frontier Verification Harness
# Runs all fast standalone active-spine verifiers:
#   [1/7] Route 2 (`lean584/`): Strictly-584 Pure-RSST Lean 4 kernel proof (`6/6` zero-trust gates)
#   [2/7] Route 2 (`lean585/`): Strictly-585 Pure-RSST Lean 4 kernel proof (`6/6` zero-trust gates)
#   [3/7] Route 1 (`route1_586_kernel/`): Strictly-586 Lean 4 kernel proof (`6/6` zero-trust gates)
#   [4/7] Route 3 (`route3_steinberger_r14/`): Zero-float exact-Z proof of {5,6,7} r<=14 Pure-D
#   [5/7] Route 3 (`all_degree_r14/`): Exact-Z compression, B2 dual barrier, & high-degree reservoirs
#   [6/7] Route 4 (`FourColor/ZeroKempe/` + `higher_fulleroid_probe/`): 51 Lean theorems + IPR 24/24
#   [7/7] Front 3 (`front3_kappa5_moonshot/`): V=19 strict I6C falsification of Law 3C-L1

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$REPO_ROOT"

echo "========================================================================"
echo "  [1/7] Route 2: Strictly-584 Lean 4 Kernel Audit (Main584.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/run_584_kernel_audit.py

echo ""
echo "========================================================================"
echo "  [2/7] Route 2: Strictly-585 Lean 4 Kernel Audit (Main585.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/route2_sub586_extremal/lean585/run_585_kernel_audit.py

echo ""
echo "========================================================================"
echo "  [3/7] Route 1: Strictly-586 Lean 4 Kernel Audit (Main586.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/route1_586_kernel/run_586_kernel_audit.py

echo ""
echo "========================================================================"
echo "  [4/7] Route 3: Zero-Float Exact-Z {5,6,7} r<=14 Pure-D Theorem"
echo "========================================================================"
python3 NewIdeas/active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py

echo ""
echo "========================================================================"
echo "  [5/7] Route 3: All-Degree r<=14 Compression, B2 Barrier & Reservoirs"
echo "========================================================================"
python3 NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/verify_steinberger_all_deg_r14_exact_int.py

echo ""
echo "========================================================================"
echo "  [6/7] Route 4: Promoted FourColor/ZeroKempe (51 Thms) + IPR 24/24"
echo "========================================================================"
python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/verify_route4.py
python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/higher_fulleroid_probe/verify_ipr_and_crown_phase_transitions.py

echo ""
echo "========================================================================"
echo "  [7/7] Front 3 (Retired): V=19 Strict I6C Law 3C-L1 Falsification"
echo "========================================================================"
python3 NewIdeas/active_spine/front3_kappa5_moonshot/verify_law3cl1_v19_counterexample.py

echo ""
echo "========================================================================"
echo "  ALL 7/7 FRONTIER ZERO-TRUST VERIFICATION SUITES PASSED (EXIT 0)"
echo "========================================================================"
