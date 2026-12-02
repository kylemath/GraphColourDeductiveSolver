#!/bin/bash
# usage: _minrep_any.sh TAG "PLANTRI_OPTS" N...
cd "$(dirname "$0")/.."
P=/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/SolvingFrameworkPlan/docs/working/Census33/bin/plantri
TAG=$1; OPTS=$2; shift 2
for N in "$@"; do
  $P $OPTS -d $N 2>/dev/null | nice -n 10 ./_collab_build/s5engine --minrep --no-dump --max-glines 0 --tag ${TAG}_$N | grep -E "^MINREP " | sed -E 's/hist\(.*\)//; s/ 15:/ >=15:/'
done
