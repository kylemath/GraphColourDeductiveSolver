#!/usr/bin/env bash
# Turnkey deployment script for All-Degree r_max <= 13 Four-Color Theorem closure on PAICE/Vulcan.
# Prerequisite: run `ssh kylemath@vulcan.alliancecan.ca` once in your terminal to open the 12h ControlMaster socket.
set -euo pipefail

REMOTE="kylemath@vulcan.alliancecan.ca"
DEST="/scratch/kylemath/alldeg_r13_4ct"
REPO_ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"

echo "[1/4] Checking Vulcan ControlMaster socket..."
ssh -O check "$REMOTE"

echo "[2/4] Syncing minimal All-Degree r<=13 source & pools to $REMOTE:$DEST ..."
ssh "$REMOTE" "mkdir -p $DEST/logs $DEST/results"
rsync -avz --exclude='*.dylib' --exclude='*.so' --exclude='__pycache__' \
  "$REPO_ROOT/NewIdeas/active_spine/phase7_frontier_push/vulcan_alldeg_r13_kit/" \
  "$REMOTE:$DEST/"
rsync -avz \
  "$REPO_ROOT/NewIdeas/active_spine/route2_sub586_extremal/route2_hitting_281.cpp" \
  "$REPO_ROOT/NewIdeas/active_spine/route2_sub586_extremal/pure_tangle_kempe_exact.py" \
  "$REPO_ROOT/NewIdeas/active_spine/route2_sub586_extremal/verify_sub586.py" \
  "$REPO_ROOT/NewIdeas/active_spine/route2_sub586_extremal/sub585_surgical_hunt.py" \
  "$REPO_ROOT/NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/bundle_cascade_hunter.py" \
  "$REPO_ROOT/NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/probe_dec_2hop_sub583.py" \
  "$REPO_ROOT/NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/wave2_pool_r14_dc.txt" \
  "$REPO_ROOT/NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/verified_dec2hop_rules_C582_champ_583to582_drop239_fb.txt" \
  "$REPO_ROOT/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/unified_pured_r14_bank_alldeg.txt" \
  "$REPO_ROOT/NewIdeas/active_spine/phase6_overnight_campaign/w7b_checkpoint_rules.txt" \
  "$REMOTE:$DEST/"

echo "[3/4] Compiling native x86-64-v3 C++ referee binary on Vulcan..."
ssh "$REMOTE" "bash -lc 'module load StdEnv/2023 && cd $DEST && g++ -O3 -march=x86-64-v3 -std=c++17 -pthread route2_hitting_281.cpp -o referee_r13_alldeg'"

echo "[4/4] Checking active queue (never touching unrelated jobs) & submitting SLURM job..."
ssh "$REMOTE" "bash -lc 'cd $DEST && sbatch run_alldeg_r13_vulcan.slurm && squeue -u kylemath'"
