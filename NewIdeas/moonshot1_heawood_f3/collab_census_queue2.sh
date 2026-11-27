#!/bin/bash
# Second sequential queue (one engine process at a time). Waits for pid $1 first.
#  1. repair-count census (tight states) for the class, V = 23, 24
#  2. re-run of earlier orders with the upgraded statistics (FAILSLACK / FAILNODD / nonham), overwriting atomically
#  3. repair-count census for V = 25, 26;  4. all simple triangulations with V = 16
cd "$(dirname "$0")"
PLANTRI=/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/SolvingFrameworkPlan/docs/working/Census33/bin/plantri
while kill -0 "$1" 2>/dev/null; do sleep 5; done
minrep() {  # minrep LANE "OPTS" N
  OUT=collab_out/minrep_$1_$3.txt
  [ -s "$OUT" ] && return
  $PLANTRI $2 -d $3 2>/dev/null | nice -n 10 ./_collab_build/s5engine --minrep --no-dump --max-glines 0 --tag minrep_$1_$3 > "$OUT.part" && mv "$OUT.part" "$OUT"
}
rerun() {   # rerun LANE HITCLS "OPTS" N
  OUT=collab_out/census_$1_$4.txt
  grep -q '^FAILSLACK' "$OUT" 2>/dev/null && return
  $PLANTRI $3 -d $4 2>/dev/null | nice -n 10 ./_collab_build/s5engine --stats --tag $1_$4 --hit-cls $2 --max-dump 400 --max-glines 400 > "$OUT.part" && mv "$OUT.part" "$OUT"
}
for N in 12 14 15 16 17 18 19 20 21 22 23 24; do minrep m5c4 "-m5 -c4" $N; done
for N in 4 5 6 7 8 9 10 11 12 13 14 15; do rerun all 3 "" $N; done
for N in 6 7 8 9 10 11 12 13 14 15 16 17 18; do rerun c4 2 "-c4" $N; done
for N in 12 14 15 16 17 18 19 20 21 22 23 24 25 26; do rerun m5c4 2 "-m5 -c4" $N; done
for N in 7 8 9 10 11 12 13 14 15 16; do minrep c4 "-c4" $N; done
for N in 5 6 7 8 9 10 11 12 13 14; do minrep all "" $N; done
minrep m5c4 "-m5 -c4" 25
minrep m5c4 "-m5 -c4" 26
./collab_census_lane.sh all 3 "" 16
echo "QUEUE2_FINISHED $(date -u +%FT%TZ)" >> collab_out/lanes.log
