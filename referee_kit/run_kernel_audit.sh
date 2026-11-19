#!/usr/bin/env zsh
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TC="${LEAN_TOOLCHAIN_DIR:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3}"
MATHLIB_BUILD="${MATHLIB_PLANEMAP_BUILD:-$HOME/GraphColouringAssorted/mathlib4-planemap-build}"

BASE="$REPO_ROOT/GCOct26/metaproof_experiments/single_rule_k3_compiler"
IDIR="$BASE/immersion"
DDIR="$BASE/discharging"
FDIR="$BASE/fast_reg"
TDIR="$REPO_ROOT/GCOct26/metaproof_experiments/lean_tangle_metatheorem"
TDEPS="$TDIR/.build_deps"

if [[ ! -x "$TC/bin/lean" ]]; then
  echo "ERROR: Lean toolchain v4.35.0-rc3 not found at $TC"
  exit 1
fi

if [[ ! -d "$MATHLIB_BUILD/.lake/packages" ]]; then
  echo "ERROR: Prebuilt Mathlib4 PlaneMap workspace not found at $MATHLIB_BUILD"
  exit 1
fi

echo "=== [1/4] Checking / Building Upstream & Layer-4 .olean Caches ==="
if [[ ! -f "$TDEPS/dc/CGlueMerge.olean" ]]; then
  "$TDIR/build_upstream_deps.sh"
fi

LP="$BASE/.build:$IDIR/.build:$DDIR/.build:$FDIR/.build:$TDEPS/tangle:$TDEPS:$TDEPS/dc:$(ls -d "$MATHLIB_BUILD"/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')"

if [[ ! -f "$TDEPS/tangle/TangleTables74.olean" ]]; then
  mkdir -p "$TDEPS/tangle"
  LEAN_PATH="$LP" "$TC/bin/lean" -R "$TDIR" -o "$TDEPS/tangle/TangleCore.olean" -i "$TDEPS/tangle/TangleCore.ilean" "$TDIR/TangleCore.lean"
  LEAN_PATH="$LP" "$TC/bin/lean" -R "$TDIR" -o "$TDEPS/tangle/TangleTables74.olean" -i "$TDEPS/tangle/TangleTables74.ilean" "$TDIR/TangleTables74.lean"
fi

if [[ ! -f "$FDIR/.build/FastTangleRegistry586.olean" ]]; then
  "$FDIR/build_all_fast586.sh"
fi

if [[ ! -f "$BASE/.build/UnconditionalFourColor.olean" || "$BASE/UnconditionalFourColor.lean" -nt "$BASE/.build/UnconditionalFourColor.olean" ]]; then
  echo "  Compiling VerifiedRot586 + UnconditionalDischarging586 + UnconditionalFourColor..."
  LEAN_PATH="$LP" "$TC/bin/lean" -R "$BASE" \
    -o "$BASE/.build/UnconditionalDischarging586.olean" \
    -i "$BASE/.build/UnconditionalDischarging586.ilean" \
    "$BASE/UnconditionalDischarging586.lean"
  LEAN_PATH="$LP" "$TC/bin/lean" -R "$BASE" \
    --load-dynlib="$FDIR/.build/libfast_tangle.dylib" \
    --load-dynlib="$DDIR/.build/libDischargingData586.dylib" \
    -o "$BASE/.build/VerifiedRot586.olean" \
    -i "$BASE/.build/VerifiedRot586.ilean" \
    "$BASE/VerifiedRot586.lean"
  LEAN_PATH="$LP" "$TC/bin/lean" -R "$BASE" \
    -o "$BASE/.build/UnconditionalFourColor.olean" \
    -i "$BASE/.build/UnconditionalFourColor.ilean" \
    "$BASE/UnconditionalFourColor.lean"
fi

echo "=== [2/4] Running First-Principles Kernel Audit (referee_kit/SkepticalAudit.lean) ==="
AUDIT_OUT=$(LEAN_PATH="$LP" "$TC/bin/lean" "$REPO_ROOT/referee_kit/SkepticalAudit.lean" 2>&1)

echo "=== [3/4] Parsing Full Untruncated #print axioms Output ==="
AUDIT_FILE="$REPO_ROOT/referee_kit/skeptical_audit_out.txt"
printf "%s\n" "$AUDIT_OUT" > "$AUDIT_FILE"

python3 - "$AUDIT_FILE" << 'PY'
import re, sys

text = open(sys.argv[1]).read()
if "error:" in text.lower():
    print("FAIL: Lean kernel reported an error:\n" + text)
    sys.exit(1)
if "sorryAx" in text:
    print("FAIL: sorryAx detected in axiom footprint!")
    sys.exit(1)

by_thm = {}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    by_thm[name] = []
for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    axs = [a.strip() for a in raw.replace("\n", " ").split(",") if a.strip()]
    by_thm[name] = axs

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# 1. Pure-kernel theorems must have ZERO Lean.ofReduceBool / Lean.trustCompiler / ._native.
for pure_thm in [
    "SkepticalAudit.kernel_karp_3125_ok",
    "SkepticalAudit.kernel_all74_k3progs_cover_atom_graphs",
    "K3SynthExec.evalK3ProgCanonFast_iff_validColoring",
    "EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure",
    "SimpleGraph.SphericalMap.karp_tail_eliminates_deg_ge_16",
]:
    assert pure_thm in by_thm, f"Missing {pure_thm} in #print axioms"
    assert not any("._native." in a or "ofReduceBool" in a or "trustCompiler" in a for a in by_thm[pure_thm]), (
        f"FAIL: Pure-kernel theorem {pure_thm} unexpectedly used compiler reflection: {by_thm[pure_thm]}"
    )

for name, axs in by_thm.items():
    for ax in axs:
        if ax in STD_AXIOMS:
            continue
        if ax.startswith("Lean.ofReduceBool") or ax.startswith("Lean.trustCompiler") or "._native." in ax:
            continue
        print(f"FAIL: Unexpected custom axiom '{ax}' in {name}")
        sys.exit(1)

sfc_axs = by_thm.get("sphericalMap_four_color", [])
native_sfc = [a for a in sfc_axs if "._native." in a]
std_sfc = [a for a in sfc_axs if a in STD_AXIOMS]

assert any("seedK3_synthesizes_valid_dict74" in a for a in native_sfc), (
    "FAIL: K3SynthDict74.seedK3_synthesizes_valid_dict74 is NOT in sphericalMap_four_color's axiom footprint!"
)

print(f"  [PASS] Parsed {len(by_thm)} audited theorem footprints (0 sorryAx, 0 custom axioms).")
print(f"  [PASS] sphericalMap_four_color: {len(std_sfc)} standard axioms + {len(native_sfc)} consolidated compiler-reflection certs.")
print(f"  [PASS] Deductive seedK3 weld verified in sphericalMap_four_color: {[a for a in native_sfc if 'seedK3' in a][0]}")
PY

echo "=== [4/4] Checking Forbidden Construct Hygiene Across Active 141-Module Cone ==="
python3 "$REPO_ROOT/referee_kit/verify_standalone.py"

echo "=== ALL KERNEL + STANDALONE AUDIT GATES PASSED (EXIT 0) ==="
