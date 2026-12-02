#!/bin/bash
# usage: _pinned_run.sh TAG "PLANTRI_OPTS" N...   (bridge-pinned Regime B probe, every bridge of every state)
cd "$(dirname "$0")/.."
P=/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/SolvingFrameworkPlan/docs/working/Census33/bin/plantri
TAG=$1; OPTS=$2; shift 2
for N in "$@"; do
  $P $OPTS -d $N 2>/dev/null | nice -n 10 ./_collab_build/s5local --pinned --no-dump --max-glines 0 --tag ${TAG}_$N | grep -E "^PINNED|^PINHIST|^BRIDGEHIST|^RBTOTHIST|^PINSTATE" | tee -a collab_out/pinned_${TAG}.txt | grep -E "^PINNED|^PINHIST" | cut -c1-330
done
