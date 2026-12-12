#!/bin/bash
#SBATCH --job-name=propB_lower_gmp
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=8
#SBATCH --mem=16G
#SBATCH --time=00:45:00
#SBATCH --array=0-7
#SBATCH --output=/scratch/kylemath/ErdosVulcan/logs/lower_%A_%a.out
#SBATCH --error=/scratch/kylemath/ErdosVulcan/logs/lower_%A_%a.err

set -euo pipefail
module load StdEnv/2023

WORKDIR=/scratch/kylemath/ErdosVulcan
mkdir -p "$WORKDIR/results_lower" "$WORKDIR/logs"

# Array index maps to (n, m_start, m_end, max_s)
# Current world records (Grill & Linzmayer, arXiv:2403.05674v3, June 2024):
#   m(5)>=32, m(6)>=64, m(7)>=128, m(8)>=263, m(9)>=538
# Plus new exact computations for n=10, 11, 12!
NS=(5 6 7 8 9 10 11 12)
MSTARTS=(31 63 127 262 537 1100 2270 4680)
MENDS=(38 76 155 310 620 1250 2500 5100)
MAXS=(6 6 6 5 5 5 4 4)

IDX=${SLURM_ARRAY_TASK_ID}
N=${NS[$IDX]}
MS=${MSTARTS[$IDX]}
ME=${MENDS[$IDX]}
SX=${MAXS[$IDX]}

echo "Host: $(hostname), n=$N, m=[$MS..$ME], max_s=$SX, threads=${SLURM_CPUS_PER_TASK}"
"$WORKDIR/vulcan_propB_lower_gmp" -n "$N" --m-start "$MS" --m-end "$ME" --max-s "$SX" \
    --threads "${SLURM_CPUS_PER_TASK}" \
    --out "$WORKDIR/results_lower/propB_lower_n${N}.json"
