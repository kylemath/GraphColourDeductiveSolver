#!/bin/bash -l
#SBATCH --job-name=suth_4ct_nanoda
#SBATCH --account=aip-kylemath
#SBATCH --cpus-per-task=2
#SBATCH --mem=300G
#SBATCH --time=24:00:00
#SBATCH --array=0-2
#SBATCH --output=/scratch/kylemath/sutherland_verify/logs/slurm_nanoda_%A_%a.out
#SBATCH --error=/scratch/kylemath/sutherland_verify/logs/slurm_nanoda_%A_%a.err

set -euo pipefail
ulimit -s unlimited

module load StdEnv/2023 python/3.12
export PATH="/scratch/kylemath/sutherland_verify/lean-4.35.0-rc3-linux/bin:$PATH"

cd /scratch/kylemath/sutherland_verify
python3 scripts/vulcan_worker.py \
  --base-dir /scratch/kylemath/sutherland_verify \
  --tc-bin /scratch/kylemath/sutherland_verify/lean-4.35.0-rc3-linux/bin \
  --tasks-json scripts/tasks_nanoda.json \
  --task-id "$SLURM_ARRAY_TASK_ID"
