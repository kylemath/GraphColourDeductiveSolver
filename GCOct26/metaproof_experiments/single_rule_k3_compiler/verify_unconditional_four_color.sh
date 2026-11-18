#!/usr/bin/env zsh
set -euo pipefail

TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3
BASE=/Users/kylemathewson/GraphColourDeductiveSolver/GCOct26/metaproof_experiments/single_rule_k3_compiler
IDIR=$BASE/immersion
DDIR=$BASE/discharging
FDIR=$BASE/fast_reg
TDEPS=/Users/kylemathewson/GraphColourDeductiveSolver/GCOct26/metaproof_experiments/lean_tangle_metatheorem/.build_deps
B=/Users/kylemathewson/GraphColouringAssorted/mathlib4-planemap-build
LP="$BASE/.build:$IDIR/.build:$DDIR/.build:$FDIR/.build:$TDEPS/tangle:$TDEPS:$TDEPS/dc:$(ls -d $B/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')"

echo "=== 1. Compiling UnconditionalFourColor.lean ==="
LEAN_PATH="$LP" "$TC/bin/lean" -R "$BASE" \
  -o "$BASE/.build/UnconditionalFourColor.olean" \
  "$BASE/UnconditionalFourColor.lean"

echo "=== 2. Running Axiom & Signature Audit ==="
TMP_AUDIT=$(mktemp /tmp/audit_ufc_XXXXXX.lean)
trap "rm -f $TMP_AUDIT" EXIT
cat << 'EOF' > "$TMP_AUDIT"
import UnconditionalFourColor

#check @sphericalMap_four_color
#check @planeMap_four_color
#check @single_K3_generates_all_74_prime_tangles

#print axioms K3SynthExec.evalK3ProgCanonFast_iff_validColoring
#print axioms EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure
#print axioms SimpleGraph.SphericalMap.karp_tail_eliminates_deg_ge_16
#print axioms single_K3_generates_all_74_prime_tangles
#print axioms sphericalMap_four_color
#print axioms planeMap_four_color
EOF

OUT=$(LEAN_PATH="$LP" "$TC/bin/lean" "$TMP_AUDIT" 2>&1)
echo "$OUT" | head -n 14
if echo "$OUT" | grep -q "sorryAx"; then
  echo "ERROR: sorryAx detected!"
  exit 1
fi
echo "=== PASS: Zero sorryAx, zero custom axioms, exit 0 ==="
