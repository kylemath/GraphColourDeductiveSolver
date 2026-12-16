#!/bin/bash -l
#SBATCH --job-name=r2_dec2hop
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:59:00
#SBATCH --array=0-3
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/r2_dec2hop_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/r2_dec2hop_%A_%a.err

# 4-Node Parallel 16-Core DEC Zero-Splash 2-Hop Extremal Cascade
#   Shards 0 & 1: Pure-RSST Track (`0` custom configs) cascading below N = 583 ⊂ 633
#   Shards 2 & 3: Bundled Extremal Track cascading below N = 582 (51 below RSST's 633)

set -euo pipefail
module load StdEnv/2023 gcc/12.3 python/3.12 cuda/12.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
BUNDLE_DIR=NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle

echo "=== ROUTE 2 DEC 2-HOP CASCADE SHARD ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

python3 "$BUNDLE_DIR/vulcan_dec2hop_cascade.py" \
  --shard "${SLURM_ARRAY_TASK_ID}" \
  --threads "${SLURM_CPUS_PER_TASK}" \
  --time-limit-sec 9900

echo "=== ROUTE 2 DEC 2-HOP CASCADE SHARD ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
