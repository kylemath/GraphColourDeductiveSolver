#!/usr/bin/env zsh
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TC_SLUG="$(tr -d '[:space:]' < "$REPO_ROOT/lean-toolchain" | sed -e 's|/|--|g' -e 's|:|---|g')"
TC="${LEAN_TOOLCHAIN_DIR:-$HOME/.elan/toolchains/$TC_SLUG}"

if [[ ! -x "$TC/bin/lean" ]]; then
  echo "ERROR: Lean toolchain not found at $TC"
  exit 1
fi

echo "=== [1/5] Checking / Incrementally Rebuilding Layers 1-4 .olean Caches ==="
python3 "$REPO_ROOT/referee_kit/build_incremental.py"

LP=$(python3 -c 'import sys; sys.path.insert(0, "'"$REPO_ROOT"'/referee_kit"); import build_incremental as bi; print(bi.ensure_dirs_and_mathlib())')

echo "=== [2/5] Running First-Principles Kernel Audit (referee_kit/SkepticalAudit.lean) ==="
AUDIT_OUT=$(LEAN_PATH="$LP" "$TC/bin/lean" "$REPO_ROOT/referee_kit/SkepticalAudit.lean" 2>&1)

echo "=== [3/5] Parsing Full Untruncated #print axioms Output ==="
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

for pure_thm in [
    "SkepticalAudit.kernel_cpVal_le_six",
    "SkepticalAudit.kernel_all79_k3progs_cover_atom_graphs",
    "SkepticalAudit.kernel_synth_dict79_valid_from_seedK3",
    "SkepticalAudit.kernel_rsst633_turn_band_histogram",
    "SkepticalAudit.no_sphericalMap_K33",
    "SkepticalAudit.k5TorusRotation_not_fills",
    "K3SynthExec.evalK3ProgCanonFast_iff_validColoring",
    "EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure",
    "SimpleGraph.SphericalMap.karp_tail_eliminates_deg_ge_15",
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

assert len(native_sfc) == 1 and "FastTangleCerts633" in native_sfc[0], (
    f"FAIL: Expected exactly 1 native_decide cert (FastTangleCerts633.all633_ok), got {len(native_sfc)}: {native_sfc}"
)
assert not any("K3SynthDict79" in a or "VerifiedRot633" in a or "DischargingSoundness" in a for a in native_sfc), (
    f"FAIL: Unexpected native_decide in pure-kernel modules: {native_sfc}"
)

print(f"  [PASS] Parsed {len(by_thm)} audited theorem footprints (0 sorryAx, 0 custom axioms).")
print(f"  [PASS] sphericalMap_four_color: {len(std_sfc)} standard axioms + {len(native_sfc)} consolidated compiler-reflection certs (0 in K3SynthDict79/VerifiedRot633/DischargingSoundness).")
PY

echo "=== [4/5] Running Pure-Kernel TriTrie Benchmark Check (referee_kit/TriTrieBench.lean) ==="
LEAN_PATH="$LP" "$TC/bin/lean" "$REPO_ROOT/referee_kit/TriTrieBench.lean"

echo "=== [5/5] Checking Forbidden Construct Hygiene Across Active Import Cone ==="
python3 "$REPO_ROOT/referee_kit/verify_standalone.py" --cone-only

if command -v lean4checker >/dev/null 2>&1; then
  echo "=== [Optional] Running lean4checker --fresh UnconditionalFourColor ==="
  LEAN_PATH="$LP" lean4checker --fresh UnconditionalFourColor
fi

echo "=== ALL KERNEL + STANDALONE AUDIT GATES PASSED (EXIT 0) ==="
