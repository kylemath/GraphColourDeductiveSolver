#!/usr/bin/env bash
set -euo pipefail
SOCK="$HOME/.ssh/sockets/kylemath@vulcan.alliancecan.ca-22"
REMOTE="kylemath@vulcan.alliancecan.ca"
DEST="/scratch/kylemath/th3b_nomansland"
SRC="NewIdeas/active_spine/route2_sub586_extremal"

ssh -S "$SOCK" "$REMOTE" "mkdir -p $DEST/route2_sub586_extremal $DEST/logs"

echo "=== Syncing route2_sub586_extremal (excluding binaries/tmp/pycache) to Vulcan ==="
rsync -az --info=progress2 \
  -e "ssh -S $SOCK" \
  --exclude='__pycache__/' \
  --exclude='lean585/' \
  --exclude='*.jsonl' \
  --exclude='*.o' \
  --exclude='bin_sep' \
  --exclude='route2_hitting_281' \
  --exclude='th3b_trie_dp_bench' \
  --exclude='tmp_*' \
  --exclude='*.log' \
  "$SRC/" "$REMOTE:$DEST/route2_sub586_extremal/"

echo "=== Submitting 16-task (256-core) TH3B No Man's Land SLURM array ==="
ssh -S "$SOCK" "$REMOTE" "sbatch $DEST/route2_sub586_extremal/sub579_threehop/run_th3b_nomansland.slurm"
