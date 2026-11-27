#!/bin/bash
# collab_census_lane.sh LANE HITCLS "PLANTRI_OPTS" N1 [N2 ...]
# One sequential, single-threaded census lane:  plantri ... -d N | s5engine   (exhaustive over ALL perfect matchings)
# Output: collab_out/census_<LANE>_<N>.txt  (+ .err with progress).  No make / lake / lean involved.
cd "$(dirname "$0")"
PLANTRI=/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/SolvingFrameworkPlan/docs/working/Census33/bin/plantri
LANE=$1; HITCLS=$2; OPTS=$3; shift 3
for N in "$@"; do
  OUT=collab_out/census_${LANE}_${N}.txt
  if [ -s "$OUT" ] && grep -q '^SUMMARY' "$OUT"; then continue; fi
  echo "START lane=$LANE N=$N opts='$OPTS' $(date -u +%FT%TZ)" > collab_out/census_${LANE}_${N}.err
  $PLANTRI $OPTS -d $N 2>>collab_out/census_${LANE}_${N}.err | nice -n 10 ./_collab_build/s5engine --stats \
      --tag ${LANE}_${N} --hit-cls $HITCLS --max-dump 400 --max-glines 400 --progress 50000 \
      > "$OUT.part" 2>>collab_out/census_${LANE}_${N}.err && mv "$OUT.part" "$OUT"
  echo "DONE lane=$LANE N=$N $(date -u +%FT%TZ)" >> collab_out/census_${LANE}_${N}.err
done
echo "LANE_FINISHED $LANE $(date -u +%FT%TZ)" >> collab_out/lanes.log
