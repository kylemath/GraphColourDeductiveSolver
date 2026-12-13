#!/bin/bash -l
#SBATCH --job-name=p3_b1_par
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --time=03:00:00
#SBATCH --cpus-per-task=12
#SBATCH --mem=48G
#SBATCH --array=0,1,2
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/paper3_vulcan/logs/p3b1par_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/paper3_vulcan/logs/p3b1par_%A_%a.err

set -euo pipefail
module load StdEnv/2023 python/3.12 cuda/13.2 scipy-stack
source /scratch/kylemath/venv_pushin/bin/activate

export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo

mkdir -p /scratch/kylemath/GraphColourVulcan/paper3_vulcan/logs
mkdir -p /scratch/kylemath/GraphColourVulcan/paper3_vulcan/results_b1_par

cd /scratch/kylemath/GraphColourVulcan/paper3_vulcan
python3 -u vulcan_paper3_solver_v3.py \
    --task-id "${SLURM_ARRAY_TASK_ID}" \
    --out-dir /scratch/kylemath/GraphColourVulcan/paper3_vulcan/results_b1_par \
    --threads 12 \
    --budget-s 10000 \
    --max-iters 40 \
    --lp-time-limit 480 \
    --max-add 4000 \
    --prune-working-set \
    --prune-keep-sh 10000 \
    --save-best-state
