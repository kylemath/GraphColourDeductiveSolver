#!/bin/bash -l
#SBATCH --job-name=verify_r13_w3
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

RULES=results/checkpoint_alldeg_r13_w3_wild.txt
echo "7 5676776" > /scratch/kylemath/alldeg_r13_4ct/tmp_one_word.txt
echo "=== [1] Single word (7, 5676776) ==="
./referee_r13_alldeg --pool unified_alldeg_r13_pool.txt --rules "$RULES" --active unified_alldeg_r13_active.txt --mode sep --max-emit 200 --threads 16 --no-ext --words-file tmp_one_word.txt --out results/w3_one_cuts.jsonl --summary results/w3_one_sum.json || true
cat results/w3_one_sum.json
echo "=== [2] FULL D5-8 (33,172 words) ==="
./referee_r13_alldeg --pool unified_alldeg_r13_pool.txt --rules "$RULES" --active unified_alldeg_r13_active.txt --mode sep --max-emit 200 --threads 16 --no-ext --degs 5,6,7,8 --out results/w3_d58_cuts.jsonl --summary results/w3_d58_sum.json || true
cat results/w3_d58_sum.json
echo "=== [3] FULL D9-14 (6,457 words) ==="
./referee_r13_alldeg --pool unified_alldeg_r13_pool.txt --rules "$RULES" --active unified_alldeg_r13_active.txt --mode sep --max-emit 200 --threads 16 --no-ext --degs 9,10,11,12,13,14 --out results/w3_d914_cuts.jsonl --summary results/w3_d914_sum.json || true
cat results/w3_d914_sum.json
echo "=== DONE W3 VERIFY ==="
