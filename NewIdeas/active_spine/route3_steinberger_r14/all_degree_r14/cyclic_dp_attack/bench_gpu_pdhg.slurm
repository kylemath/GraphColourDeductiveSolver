#!/bin/bash -l
#SBATCH --job-name=gpu_pdhg_bench
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=32G
#SBATCH --time=00:20:00
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/gpu_pdhg_bench_%j.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/gpu_pdhg_bench_%j.err

set -euo pipefail
module load StdEnv/2023 python/3.12 cuda/13.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"
export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK

ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack

echo "=== GPU PDHG (CuPy 14.1.0 on L40S) vs CPU HiGHS IPX (16 threads) BENCHMARK ==="
nvidia-smi --query-gpu=name,memory.total --format=csv,noheader

for LP_FILE in /scratch/kylemath/GraphColourVulcan/lp_dump_r14.npz /scratch/kylemath/GraphColourVulcan/lp_dump_r14_tr1.npz; do
  if [ -f "$LP_FILE" ]; then
    echo "--- Benchmarking $LP_FILE ---"
    python3 "$ATTACK/bench_gpu_pdhg_cupy.py" --lp "$LP_FILE" --max-iters 50000 --tol 1e-4 --threads "$SLURM_CPUS_PER_TASK"
  fi
done
echo "=== BENCHMARK DONE at $(date) ==="
