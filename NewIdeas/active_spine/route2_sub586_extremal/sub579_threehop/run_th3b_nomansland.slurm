#!/bin/bash -l
#SBATCH --job-name=th3b_nml
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --time=03:00:00
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --array=0-15
#SBATCH --output=/scratch/kylemath/th3b_nomansland/logs/th3b_%A_%a.out
#SBATCH --error=/scratch/kylemath/th3b_nomansland/logs/th3b_%A_%a.err

set -euo pipefail
module load StdEnv/2023 python/3.12 scipy-stack gcc/12.3

export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1

ROOT=/scratch/kylemath/th3b_nomansland
SUB=$ROOT/route2_sub586_extremal/sub579_threehop
mkdir -p "$ROOT/logs"
cd "$SUB"

if [ "${SLURM_ARRAY_TASK_ID}" -eq 0 ]; then
  echo "=== Xeon Gold 6448Y Bitmask-Trie + Hash-DP Benchmark ==="
  g++ -O3 -std=c++17 th3b_trie_dp_bench.cpp -o /tmp/th3b_trie_dp_bench_${SLURM_JOB_ID}
  /tmp/th3b_trie_dp_bench_${SLURM_JOB_ID}
  rm -f /tmp/th3b_trie_dp_bench_${SLURM_JOB_ID}
fi

python3 -u vulcan_th3b_nomansland.py \
  --task-id "${SLURM_ARRAY_TASK_ID}" \
  --threads 16 \
  --max-iters 40 \
  --time-limit-sec 9900
