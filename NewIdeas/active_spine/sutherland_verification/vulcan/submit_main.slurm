#!/bin/bash -l
#SBATCH --job-name=suth_4ct_kernels
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=12
#SBATCH --mem=120G
#SBATCH --time=24:00:00
#SBATCH --array=0-19
#SBATCH --output=/scratch/kylemath/sutherland_verify/logs/slurm_main_%A_%a.out
#SBATCH --error=/scratch/kylemath/sutherland_verify/logs/slurm_main_%A_%a.err

set -euo pipefail
ulimit -s unlimited

module load StdEnv/2023 python/3.12
export PATH="/scratch/kylemath/sutherland_verify/lean-4.35.0-rc3-linux/bin:$PATH"

cd /scratch/kylemath/sutherland_verify
python3 scripts/vulcan_worker.py \
  --base-dir /scratch/kylemath/sutherland_verify \
  --tc-bin /scratch/kylemath/sutherland_verify/lean-4.35.0-rc3-linux/bin \
  --tasks-json scripts/tasks_main.json \
  --task-id "$SLURM_ARRAY_TASK_ID"
