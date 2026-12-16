#!/bin/bash -l
#SBATCH --job-name=r2_dec_w2
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:59:00
#SBATCH --array=0-3
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/r2_dec_w2_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/r2_dec_w2_%A_%a.err

# Wave 2 Parallel 16-Core DEC Zero-Splash 2-Hop Extremal Cascade + Unblocked 2-for-1 Super-Swaps
#   Shards 0 & 1: Pure-RSST Track (`0` custom configs) starting at N = 581 ⊂ 633 -> merging 311 (-> 580 ⊂ 633) & deeper drops
#   Shards 2 & 3: Bundled Track starting at N = 580 -> merging 174 (-> 579!) + unblocked 2-for-1 super-swaps (dc31, dc113, dc267, ...)

set -euo pipefail
module load StdEnv/2023 gcc/12.3 python/3.12 cuda/12.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
BUNDLE_DIR=NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle

echo "=== ROUTE 2 DEC 2-HOP WAVE 2 SHARD ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

python3 "$BUNDLE_DIR/vulcan_dec2hop_wave2.py" \
  --shard "${SLURM_ARRAY_TASK_ID}" \
  --threads "${SLURM_CPUS_PER_TASK}" \
  --time-limit-sec 9900

echo "=== ROUTE 2 DEC 2-HOP WAVE 2 SHARD ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
