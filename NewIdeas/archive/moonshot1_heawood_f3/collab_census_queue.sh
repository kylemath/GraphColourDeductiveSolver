#!/bin/bash
# Sequential queue of broad-class census lanes; waits for the lane with pid $1 so only 2 engine processes ever run.
cd "$(dirname "$0")"
while kill -0 "$1" 2>/dev/null; do sleep 5; done
./collab_census_lane.sh c4   2 "-c4" 6 7 8 9 10 11 12 13 14 15 16 17 18
./collab_census_lane.sh m4   2 "-m4" 6 7 8 9 10 11 12 13 14 15 16
./collab_census_lane.sh m5c3 2 "-m5" 12 14 15 16 17 18 19 20 21 22 23 24 25 26
./collab_census_lane.sh c4   2 "-c4" 19
./collab_census_lane.sh all  3 ""    16
