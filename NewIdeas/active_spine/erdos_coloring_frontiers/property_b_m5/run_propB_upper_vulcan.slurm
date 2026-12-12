#!/bin/bash
#SBATCH --job-name=propB_upper_m5m6
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=8
#SBATCH --mem=16G
#SBATCH --time=00:30:00
#SBATCH --array=0-15
#SBATCH --output=/scratch/kylemath/ErdosVulcan/logs/upper_%A_%a.out
#SBATCH --error=/scratch/kylemath/ErdosVulcan/logs/upper_%A_%a.err

set -euo pipefail
module load StdEnv/2023

WORKDIR=/scratch/kylemath/ErdosVulcan
mkdir -p "$WORKDIR/results_upper" "$WORKDIR/logs"

# 16 parallel search nodes (128 cores) hunting for:
#   Tasks 0-9:  m(5) <= 50 (beat 1969 Abbott-Hanson record 51!) across v=15..20 + Abbott-Hanson seed
#   Tasks 10-15: m(6) <= 146 (beat 1964 Abbott-Moser record 147!) across v=17, 19, 21 + K3[F7] seed
VS=(17 17 17 15 16 18 19 19 20 21  21 21 19 19 17 20)
NS=( 5  5  5  5  5  5  5  5  5  5   6  6  6  6  6  6)
MS=(50 50 50 50 50 50 50 50 50 50 146 146 146 146 146 146)
SD=( 1  1  0  0  0  0  0  0  0  0   2  2  0  0  0  0)

IDX=${SLURM_ARRAY_TASK_ID}
V=${VS[$IDX]}
N=${NS[$IDX]}
M=${MS[$IDX]}
S=${SD[$IDX]}

echo "Host: $(hostname), task=$IDX, v=$V, n=$N, m=$M, seed=$S"
"$WORKDIR/vulcan_propB_v3" -v "$V" -n "$N" -m "$M" --seed-mode "$S" \
    --rng $((100000 + IDX * 7919)) \
    --restarts 64 --threads "${SLURM_CPUS_PER_TASK}" --time 1500 \
    --out "$WORKDIR/results_upper/best_task${IDX}_n${N}_v${V}_m${M}.txt" || true
