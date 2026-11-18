#!/bin/zsh
set -e
HERE=/Users/kylemathewson/GraphColourDeductiveSolver/GCOct26/metaproof_experiments/lean_tangle_metatheorem
W=$HERE/.build_deps
B=/Users/kylemathewson/GraphColouringAssorted/mathlib4-planemap-build
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3
H=/Users/kylemathewson/GraphColourDeductiveSolver/backgroundMaterial/planemap-structural/longtable/reducibility/dcheck
SRC=/Users/kylemathewson/GraphColourDeductiveSolver/SolvingFrameworkPlan/docs/working/StudioMathLean
ST123=/Users/kylemathewson/GraphColourDeductiveSolver/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_ST123/lean
P=Mathlib/Combinatorics/SimpleGraph/PlaneMap

mkdir -p $W/dc
if [ ! -d "$W/Mathlib" ]; then
  echo "[deps] Cloning Mathlib oleans copy-on-write..."
  cp -c -R "$B/.lake/build/lib/lean/Mathlib" "$W/Mathlib"
fi

LP=$W:$W/dc:$(ls -d $B/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')

if [ ! -f "$W/$P/SphericalFourContact.olean" ]; then
  echo "== PlaneMap/SphericalFourContact (from mathlib4-planemap)"
  (cd $B && nice -n 15 env LEAN_PATH="$LP" $TC/bin/lean -R "$B" -o "$W/$P/SphericalFourContact.olean" -i "$W/$P/SphericalFourContact.ilean" "$P/SphericalFourContact.lean" > /dev/null)
fi

for f in EulerSharp VacancyIcosahedral RStar SideTriangle RStarCore MinimalFrame RingJordan RingChains RingReduce OccToRing DiamondMCert DiamondMOcc; do
  if [ ! -f "$W/$P/$f.olean" ]; then
    echo "== PlaneMap/$f"
    (cd $SRC && nice -n 15 env LEAN_PATH="$LP" $TC/bin/lean -R "$SRC" -o "$W/$P/$f.olean" -i "$W/$P/$f.ilean" "$P/$f.lean" > /dev/null)
  fi
done

for f in DCheck DCheckSound DCheckRef DCheckS1 DCheckS3 DCheck16 DCheck18 DCheckR1 DCheckT DCheckTEq DCheckSoundT DCheckRefT DCheckS1T DCheckR1T DCheckR2A DCheckR2B DCheckR2C DCheckR2D DCheckR2Diamond DCheckMirror DCheckRingNC DCheckRingKempe DCheckRingMeet DCheckRingBridge SideCycle Sep4 Sep5Fan GrowFills Sep5Star Sep5 SepAll DCheckPinch DCheckPinchGeom DCheckOccWalk ClaimGlue C66666 CContract CGlue CGlueU COccBridge; do
  if [ ! -f "$W/dc/$f.olean" ]; then
    echo "== dcheck/$f"
    (cd $H && nice -n 15 env LEAN_PATH="$LP" $TC/bin/lean -o "$W/dc/$f.olean" -i "$W/dc/$f.ilean" "$f.lean" > "$W/dc/$f.log" 2>&1)
  fi
done

for f in CGlueM CGlueMerge; do
  if [ ! -f "$W/dc/$f.olean" ]; then
    echo "== st123/$f"
    (cd $ST123 && nice -n 15 env LEAN_PATH="$LP" $TC/bin/lean -o "$W/dc/$f.olean" -i "$W/dc/$f.ilean" "$f.lean" > "$W/dc/$f.log" 2>&1)
  fi
done

echo "[deps] ALL UPSTREAM DEPS BUILT SUCCESSFULLY!"
