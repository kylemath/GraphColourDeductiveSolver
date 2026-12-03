#!/usr/bin/env zsh
set -euo pipefail

# Master Zero-Trust Frontier Verification Harness
# Runs all 5 fast standalone verifiers (~2.5 minutes total):
#   [1/5] Route 2 (`lean585/`): Strictly-585 Lean 4 kernel proof (`6/6` zero-trust gates)
#   [2/5] Route 1 (`route1_586_kernel/`): Strictly-586 Lean 4 kernel proof (`6/6` zero-trust gates)
#   [3/5] Route 3 (`route3_steinberger_r14/`): Zero-float exact-Z proof of {5,6,7} r<=14 Pure-D
#   [4/5] Route 4 (`route4_zero_kempe_obstruction/`): Interface-free G132 Zero-Kempe wall (`39` theorems)
#   [5/5] Front 3 (`front3_kappa5_moonshot/`): V=19 strict I6C falsification of Law 3C-L1

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$REPO_ROOT"

echo "========================================================================"
echo "  [1/5] Route 2: Strictly-585 Lean 4 Kernel Audit (Main585.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/route2_sub586_extremal/lean585/run_585_kernel_audit.py

echo ""
echo "========================================================================"
echo "  [2/5] Route 1: Strictly-586 Lean 4 Kernel Audit (Main586.lean)"
echo "========================================================================"
python3 NewIdeas/active_spine/route1_586_kernel/run_586_kernel_audit.py

echo ""
echo "========================================================================"
echo "  [3/5] Route 3: Zero-Float Exact-Z {5,6,7} r<=14 Pure-D Theorem"
echo "========================================================================"
python3 NewIdeas/active_spine/route3_steinberger_r14/verify_steinberger_567_r14_exact_int.py

echo ""
echo "========================================================================"
echo "  [4/5] Route 4: Interface-Free G132 Zero-Kempe Wall (Lean 4, 39 Thms)"
echo "========================================================================"
python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/verify_route4.py

echo ""
echo "========================================================================"
echo "  [5/5] Front 3 (Retired): V=19 Strict I6C Law 3C-L1 Falsification"
echo "========================================================================"
python3 NewIdeas/active_spine/front3_kappa5_moonshot/verify_law3cl1_v19_counterexample.py

echo ""
echo "========================================================================"
echo "  ALL 5/5 FRONTIER ZERO-TRUST VERIFICATION SUITES PASSED (EXIT 0)"
echo "========================================================================"
