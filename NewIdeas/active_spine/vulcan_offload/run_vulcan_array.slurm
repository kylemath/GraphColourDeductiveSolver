#!/bin/bash -l
#SBATCH --job-name=sp_wallach_k8
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=8
#SBATCH --mem=32G
#SBATCH --time=00:45:00
#SBATCH --array=0-15
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/slurm_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/slurm_%A_%a.err

set -euo pipefail

# CRITICAL ordering rule (paice-vulcan-cluster skill): load modules BEFORE activating venv
module load StdEnv/2023 python/3.12 cuda/13.2 scipy-stack
source /scratch/kylemath/venv_pushin/bin/activate
cd /scratch/kylemath/GraphColourVulcan

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK

# Uses pre-compiled binary /scratch/kylemath/GraphColourVulcan/results/vulcan_spk_wallach_omp
./results/vulcan_spk_wallach_omp \
  --k 8 \
  --shard "$SLURM_ARRAY_TASK_ID" \
  --num-shards 16 \
  --out "/scratch/kylemath/GraphColourVulcan/results/k8_full_shard_${SLURM_ARRAY_TASK_ID}.bin"
