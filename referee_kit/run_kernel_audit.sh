#!/usr/bin/env zsh
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TC_SLUG="$(tr -d '[:space:]' < "$REPO_ROOT/lean-toolchain" | sed -e 's|/|--|g' -e 's|:|---|g')"
TC="${LEAN_TOOLCHAIN_DIR:-$HOME/.elan/toolchains/$TC_SLUG}"

if [[ ! -x "$TC/bin/lean" ]]; then
  echo "ERROR: Lean toolchain not found at $TC"
  exit 1
fi

echo "=== [1/5] Checking Pure-Mathlib Zero-Trust Gate & Rebuilding .olean Caches ==="
python3 - "$REPO_ROOT/FourColor/Statements.lean" << 'PYGATE'
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
assert "sorry" not in src and "axiom" not in src and "native_decide" not in src
imps = [
    tok
    for m in re.finditer(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", src)
    for tok in m.group(1).split()
]
assert imps, "Statements.lean has no imports!"
for imp in imps:
    assert imp.startswith("Mathlib."), f"Non-Mathlib import in Statements.lean: {imp}"
    assert not imp.startswith("Mathlib.Combinatorics.SimpleGraph.PlaneMap"), f"Local PlaneMap override in Statements.lean: {imp}"
    assert imp != "Mathlib.Combinatorics.SimpleGraph.Coloring.Kempe" and not imp.startswith(
        "Mathlib.Combinatorics.SimpleGraph.Coloring.Kempe."
    ), f"Local Coloring override in Statements.lean: {imp}"
print(f"  [PASS] Statements.lean ({len(src.splitlines())} lines) imports ONLY untouched upstream Mathlib ({len(imps)} modules).")
PYGATE
python3 "$REPO_ROOT/referee_kit/build_incremental.py"

LP=$(python3 -c 'import sys; sys.path.insert(0, "'"$REPO_ROOT"'/referee_kit"); import build_incremental as bi; print(bi.ensure_dirs_and_mathlib())')

python3 - "$REPO_ROOT" "$LP" "$TC" << 'PYCOMP'
import json, os, subprocess, sys, tempfile
repo_root, lp, tc = sys.argv[1], sys.argv[2], sys.argv[3]
cfg = json.load(open(os.path.join(repo_root, "comparator.json"), encoding="utf-8"))
thms_lean = ", ".join("`" + t for t in cfg["theorem_names"])
with tempfile.TemporaryDirectory() as tmpd:
    env = os.environ.copy()
    env["LEAN_PATH"] = tmpd + ":" + lp
    c_olean = os.path.join(tmpd, "ChallengeAuditTmp.olean")
    subprocess.run(
        [os.path.join(tc, "bin/lean"), "-R", repo_root, "-o", c_olean, os.path.join(repo_root, "Challenge.lean")],
        env=env, check=True, capture_output=True, text=True,
    )
    code = f"""
import Lean
open Lean
def inspectModExpr (mod : Name) (decls : List Name) : IO (List (Name × List Name × Expr)) := do
  initSearchPath (← findSysroot) ("{tmpd}:{lp}".splitOn ":" |>.map System.FilePath.mk)
  let env ← importModules #[{{ module := mod }}] {{}}
  let mut out := []
  for t in decls do
    match env.find? t with
    | none => throw <| IO.userError s!"Missing {{t}} in {{mod}}"
    | some ci => out := out ++ [(t, ci.levelParams, ci.type)]
  return out
#eval do
  let thms := [{thms_lean}]
  let c ← inspectModExpr `ChallengeAuditTmp thms
  let s ← inspectModExpr `{cfg["solution_module"]} thms
  for ((tn, clp, ct), (sn, slp, st)) in c.zip s do
    if tn != sn || clp != slp || !(Expr.equal ct st) then
      throw <| IO.userError s!"Comparator Expr.equal mismatch on {{tn}}: {{clp}} vs {{slp}}"
  IO.println s!"  [PASS] Challenge.lean <-> {cfg['solution_module']}.lean: strict {len(cfg['theorem_names'])}/{len(cfg['theorem_names'])} Expr.equal + levelParams match."
"""
    res = subprocess.run([os.path.join(tc, "bin/lean"), "--stdin"], input=code, env=env, text=True, capture_output=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout + "\n" + res.stderr + "\n")
        sys.exit(1)
    print(res.stdout.strip())
PYCOMP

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
    "four_color_euler",
    "four_color_planar",
    "five_color_planar",
    "nonvacuous_K4_spherical",
    "nonvacuous_K5_not_spherical",
    "nonvacuous_K33_not_spherical",
    "FourColor.Main.isEulerSphereMap_iff",
    "SkepticalAudit.kernel_cpVal_le_six",
    "SkepticalAudit.kernel_registry633_two_strata",
    "SkepticalAudit.kernel_rsst633_turn_band_histogram",
    "SkepticalAudit.no_sphericalMap_K33",
    "SkepticalAudit.k5TorusRotation_not_fills",
    "FourColor.ConstructiveShowcase.autoFourColor_valid",
    "FourColor.ConstructiveShowcase.computeKempeFiveColoring_valid",
    "FourColor.ConstructiveShowcase.computeFourColoringFromTree_valid",
    "FourColor.SimpleEquivalences.heawood_f3_vertex_sum_eq_zero",
    "FourColor.SimpleEquivalences.colorable_four_iff_heawood_zmod3",
    "FourColor.SimpleEquivalences.colorable_four_of_heawood_f3_face_signs",
    "FourColor.PlanarSpanFarkas.exteriorCountVec_eq_planarSpan_mul",
    "FourColor.PlanarSpanFarkas.exteriorCountVec_mem_colP",
    "FourColor.PlanarSpanFarkas.exteriorCountVec_eq_properPlanarSpan_mul",
    "FourColor.PlanarSpanFarkas.exists_coloring_in_S0_of_farkas_cert",
    "FourColor.PlanarSpanFarkas.cf7_reducible_zero_kempe",
    "FourColor.PlanarSpanFarkas.w4_reducible_zero_kempe",
    "FourColor.PlanarSpanFarkas.birkhoffCollar55_reducible_zero_kempe",
    "FourColor.PlanarSpanFarkas.birkhoffCollar56_reducible_zero_kempe",
    "FourColor.PlanarSpanFarkas.birkhoffCollar66_reducible_zero_kempe",
    "FourColor.TwoConeFarkas.exteriorCountVec_mem_three_catalan_cones",
    "FourColor.TwoConeFarkas.three_cone_farkas_reducible",
    "FourColor.TwoConeFarkas.reducible_of_three_cone_farkas_cert",
    "FourColor.TwoConeFarkas.birkhoff_reducible_three_cone_farkas",
    "FourColor.TwoConeFarkas.seven_ring_reducible_three_cone_farkas",
    "FourColor.TwoConeFarkas.three_cone_farkas_of_kempe_levels",
    "FourColor.TwoConeFarkas.relative_allowed_farkas_of_basin",
    "FourColor.TwoConeFarkas.colorable_of_allowed_basin",
    "FourColor.TwoConeFarkas.relative_two_cone_farkas_of_basin",
    "FourColor.TwoConeFarkas.colorable_of_two_cone_basin",
    "FourColor.TwoConeFarkas.relative_three_cone_farkas_of_basin",
    "FourColor.TwoConeFarkas.colorable_of_three_cone_basin",
    "H9CircularDP.h9_circularDP_extract",
    "FourColor.ZeroKempeObstruction.g6_mem_planarSpan",
    "FourColor.ZeroKempeObstruction.no_zero_kempe_farkas_cert_T6",
    "FourColor.ZeroKempeObstruction.t6_forced_bridge_color",
    "FourColor.ZeroKempeObstruction.TileTree.gTree_mem_planarSpan",
    "FourColor.ZeroKempeObstruction.TileTree.no_zero_kempe_farkas_cert_TileTree",
    "FourColor.ZeroKempeObstruction.TileTree.deg14_zero_kempe_obstruction",
    "FourColor.ZeroKempeObstruction.t6_deleted_vertex_colorable",
    "FourColor.ZeroKempeObstruction.G132_triangle_count",
    "FourColor.ZeroKempeObstruction.G132_colorable_four",
    "FourColor.ZeroKempe.G132SphericalMap.G132Map_internally6",
    "FourColor.ZeroKempe.G132SphericalMap.G132Map_mirror_internally6",
    "FourColor.ZeroKempe.G132DiskImpossibility.G132_deg14_disk_no_zero_kempe_farkas",
    "FourColor.ZeroKempe.G132DiskImpossibility.G132_deg14_disk_no_zero_kempe_farkas_rat",
    "FourColor.ZeroKempe.G132DiskImpossibility.G132_deg14_disk_no_zero_kempe_farkas_real",
    "FourColor.ZeroKempe.G132DiskImpossibility.zero_kempe_deg14_unavoidability_wall",
    "FourColor.ZeroKempe.Pure5PhaseTransition.s8_reducible_zero_kempe",
    "FourColor.ZeroKempe.Pure5PhaseTransition.h7_reducible_zero_kempe",
    "FourColor.ZeroKempe.G132PinchedRing.compl_connected_of_single_faceWalk",
    "FourColor.ZeroKempe.G132PinchedRing.no_bridge_cycle_of_compl_connected",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.faceWalk_subgraph_rep_nonCrossing",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.faceWalk_exteriorCountVec_mem_colP",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.exists_coloring_in_S0_of_farkas_cert_faceWalk",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.ConfigOccW.colorable_of_zero_kempe_farkas",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.tileTree_faceWalk_subpatch_no_zero_kempe_farkas",
    "SimpleGraph.IsPlanar.of_embedding",
    "SimpleGraph.IsPlanar.of_isMinorOf",
    "not_isPlanar_of_k5_minor",
    "not_isPlanar_of_k33_minor",
    "planar_four_color_of_fintype",
    "SimpleGraph.IsPlanar.colorable_four",
    "connected_sphericalMap_iff_planeMap_mapIso",
    "kuratowski_K5_not_isPlanar",
    "kuratowski_K33_not_isPlanar",
    "PureTangleSoundness.evalK3ProgAux_spec",
    "PureTangleSoundness.checkDProg_sound",
    "PureTangleSoundness.checkCProg_complete",
    "PureTangleSoundness.oneTheta_sound",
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
  echo "=== [Optional] Running lean4checker --fresh Main ==="
  LEAN_PATH="$LP" lean4checker --fresh Main
fi

echo "=== ALL KERNEL + STANDALONE AUDIT GATES PASSED (EXIT 0) ==="
