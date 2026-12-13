#!/bin/bash -l
#SBATCH --job-name=paper3_r14_vulcan
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=12
#SBATCH --mem=48G
#SBATCH --time=01:30:00
#SBATCH --array=0-11
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/paper3_vulcan/logs/p3_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/paper3_vulcan/logs/p3_%A_%a.err

set -euo pipefail

# CRITICAL ordering rule (paice-vulcan-cluster skill): load modules BEFORE activating venv
module load StdEnv/2023 python/3.12 cuda/13.2 scipy-stack
source /scratch/kylemath/venv_pushin/bin/activate

export GRAPHCOLOUR_REPO="/scratch/kylemath/GraphColourVulcan/paper3_repo"
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

cd /scratch/kylemath/GraphColourVulcan/paper3_vulcan

python3 vulcan_paper3_solver.py \
  --task-id "$SLURM_ARRAY_TASK_ID" \
  --out-dir /scratch/kylemath/GraphColourVulcan/paper3_vulcan/results \
  --threads 12 \
  --budget-s 4800 \
  --max-iters 60 \
  --lp-time-limit 240
