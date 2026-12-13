#!/bin/bash -l
#SBATCH --job-name=k6_conj81_v2
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=4
#SBATCH --mem=24G
#SBATCH --time=00:25:00
#SBATCH --array=0-15
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/k6_conj81_hunt/logs/k6_v2_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/k6_conj81_hunt/logs/k6_v2_%A_%a.err

set -euo pipefail

# CRITICAL ordering rule (paice-vulcan-cluster skill): load modules BEFORE activating venv
module load StdEnv/2023 python/3.12 cuda/13.2 scipy-stack
source /scratch/kylemath/venv_pushin/bin/activate
cd /scratch/kylemath/GraphColourVulcan/k6_conj81_hunt

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK

python3 vulcan_k6_l40s_ghost_hunter.py \
  --task-id "$SLURM_ARRAY_TASK_ID" \
  --npz k6_transfer_operators.npz \
  --meta k6_transfer_operators_meta.json \
  --steps 160 \
  --beam 2048 \
  --cross-k 4096 \
  --out "/scratch/kylemath/GraphColourVulcan/k6_conj81_hunt/results_v2/k6_hunt_v2_u_${SLURM_ARRAY_TASK_ID}.json"
