#!/bin/bash -l
#SBATCH --job-name=k8_z2_4_exact
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=8
#SBATCH --mem=32G
#SBATCH --time=00:45:00
#SBATCH --array=0-15
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/k8_z2_4_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/k8_z2_4_%A_%a.err

set -euo pipefail

# CRITICAL ordering rule (paice-vulcan-cluster skill): load modules BEFORE activating venv
module load StdEnv/2023 python/3.12 cuda/13.2 scipy-stack
source /scratch/kylemath/venv_pushin/bin/activate
cd /scratch/kylemath/GraphColourVulcan

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK

./results/vulcan_k8_z2_4_exact_inertia \
  --chi "$SLURM_ARRAY_TASK_ID" \
  --out "/scratch/kylemath/GraphColourVulcan/results/k8_chi_${SLURM_ARRAY_TASK_ID}.json"
