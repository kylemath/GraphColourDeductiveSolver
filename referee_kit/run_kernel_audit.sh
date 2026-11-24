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
    "SkepticalAudit.kernel_synth_wheel4_valid_from_seedK3",
    "SkepticalAudit.kernel_synth_marked200_valid_from_seedK3",
    "SkepticalAudit.kernel_rsst633_turn_band_histogram",
    "SkepticalAudit.no_sphericalMap_K33",
    "SkepticalAudit.k5TorusRotation_not_fills",
    "FourColor.ConstructiveShowcase.autoFourColor_valid",
    "FourColor.ConstructiveShowcase.computeKempeFiveColoring_valid",
    "FourColor.ConstructiveShowcase.computeFourColoringFromTree_valid",
    "FourColor.SimpleEquivalences.heawood_f3_vertex_sum_eq_zero",
    "FourColor.SimpleEquivalences.colorable_four_iff_heawood_zmod3",
    "FourColor.PlanarSpanFarkas.exteriorCountVec_eq_planarSpan_mul",
    "FourColor.PlanarSpanFarkas.exteriorCountVec_mem_colP",
    "FourColor.PlanarSpanFarkas.exteriorCountVec_eq_properPlanarSpan_mul",
    "FourColor.PlanarSpanFarkas.exists_coloring_in_S0_of_farkas_cert",
    "FourColor.PlanarSpanFarkas.cf7_reducible_zero_kempe",
    "SimpleGraph.IsPlanar.of_embedding",
    "SimpleGraph.IsPlanar.of_isMinorOf",
    "not_isPlanar_of_k5_minor",
    "not_isPlanar_of_k33_minor",
    "planar_four_color_of_fintype",
    "SimpleGraph.IsPlanar.colorable_four",
    "connected_sphericalMap_iff_planeMap_mapIso",
    "kuratowski_K5_not_isPlanar",
    "kuratowski_K33_not_isPlanar",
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
            print(f"FAIL: Compiler-reflection / native_decide axiom '{ax}' detected in {name}!")
            sys.exit(1)
        print(f"FAIL: Unexpected custom axiom '{ax}' in {name}")
        sys.exit(1)

sfc_axs = by_thm.get("sphericalMap_four_color", [])
native_sfc = [a for a in sfc_axs if "._native." in a or "ofReduceBool" in a or "trustCompiler" in a]
std_sfc = [a for a in sfc_axs if a in STD_AXIOMS]

assert len(native_sfc) == 0 and set(sfc_axs) <= STD_AXIOMS, (
    f"FAIL: Expected strictly 0 native_decide axioms in sphericalMap_four_color, got: {sfc_axs}"
)

print(f"  [PASS] Parsed {len(by_thm)} audited theorem footprints (0 sorryAx, 0 custom axioms, 0 native_decide).")
print(f"  [PASS] sphericalMap_four_color: {len(std_sfc)} standard axioms ({sorted(std_sfc)}) + 0 compiler-reflection axioms.")
PY

echo "=== [4/5] Running Pure-Kernel TriTrie Benchmark Check (referee_kit/TriTrieBench.lean) ==="
LEAN_PATH="$LP" "$TC/bin/lean" "$REPO_ROOT/referee_kit/TriTrieBench.lean"

echo "=== [5/5] Checking Forbidden Construct Hygiene Across Active Import Cone ==="
python3 "$REPO_ROOT/referee_kit/verify_standalone.py" --cone-only

if command -v lean4checker >/dev/null 2>&1 && lean4checker --help >/dev/null 2>&1; then
  echo "=== [Optional] Running lean4checker --fresh UnconditionalFourColor ==="
  LEAN_PATH="$LP" lean4checker --fresh UnconditionalFourColor
fi

echo "=== ALL KERNEL + STANDALONE AUDIT GATES PASSED (EXIT 0) ==="
