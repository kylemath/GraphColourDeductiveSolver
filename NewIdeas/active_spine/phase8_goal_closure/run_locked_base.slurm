#!/bin/bash -l
#SBATCH --job-name=r13_locked_base
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=00:45:00
#SBATCH --output=/scratch/kylemath/alldeg_r13_4ct/logs/slurm_%j.out
#SBATCH --error=/scratch/kylemath/alldeg_r13_4ct/logs/slurm_%j.err

set -euo pipefail
module load StdEnv/2023 python/3.12 cuda/13.2 scipy-stack
source /scratch/kylemath/venv_pushin/bin/activate
cd /scratch/kylemath/alldeg_r13_4ct

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

python3 alldeg_r13_locked_base.py --threads "$SLURM_CPUS_PER_TASK" --max-iters 20 --time-budget 2400
