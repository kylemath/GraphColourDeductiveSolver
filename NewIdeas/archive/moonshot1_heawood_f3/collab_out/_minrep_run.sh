#!/bin/bash
# tight-state repair-count census: for every tight state (every odd cycle adjacent to another) count the
# n_odd-lowering alternating cycles; report the minimum per order.
cd "$(dirname "$0")/.."
P=/Users/kylemathewson/GraphColouringAssorted/GraphColourScratchArchive/SolvingFrameworkPlan/docs/working/Census33/bin/plantri
for N in "$@"; do
  $P -m5 -c4 -d $N 2>/dev/null | nice -n 10 ./_collab_build/s5engine --minrep --no-dump --max-glines 0 --tag minrep_m5c4_$N | grep -E "^MINREP " 
done
