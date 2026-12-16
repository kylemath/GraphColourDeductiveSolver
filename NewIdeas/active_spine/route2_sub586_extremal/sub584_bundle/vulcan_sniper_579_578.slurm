#!/bin/bash -l
#SBATCH --job-name=r2_snp578
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:59:00
#SBATCH --array=0-1
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/r2_snp578_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/r2_snp578_%A_%a.err

# 2-Node Surgical Low-Leaf-Growth DEC 2-Hop Sniper Below Pure-RSST N = 580 ⊂ 633 & Bundled N = 579
#   Task 0: Pure-RSST N = 580 ⊂ 633 -> drop 500 (-> N = 579 ⊂ 633!) -> 604, 63, 82, 388
#   Task 1: Bundled   N = 579       -> drop 500 (-> N = 578!) -> dc267 (-> N = 577!) -> dc113 -> dc31

set -euo pipefail
module load StdEnv/2023 gcc/12.3 python/3.12 cuda/12.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
BUNDLE_DIR=NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle

echo "=== ROUTE 2 SURGICAL SNIPER TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

python3 "$BUNDLE_DIR/vulcan_sniper_579_578.py" \
  --task "${SLURM_ARRAY_TASK_ID}" \
  --threads "${SLURM_CPUS_PER_TASK}" \
  --time-limit-sec 9900

echo "=== ROUTE 2 SURGICAL SNIPER TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
