#!/bin/bash -l
#SBATCH --job-name=verify_r13_w7b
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

RULES=w7b_checkpoint_rules.txt
echo "=== [1] FULL D5-8 (33,172 words) on w7b ==="
./referee_r13_alldeg --pool unified_alldeg_r13_pool.txt --rules "$RULES" --active unified_alldeg_r13_active.txt --mode sep --max-emit 200 --threads 16 --no-ext --degs 5,6,7,8 --out results/w7b_d58_cuts.jsonl --summary results/w7b_d58_sum.json || true
cat results/w7b_d58_sum.json
echo "=== [2] FULL D9-14 (6,457 words) on w7b ==="
./referee_r13_alldeg --pool unified_alldeg_r13_pool.txt --rules "$RULES" --active unified_alldeg_r13_active.txt --mode sep --max-emit 200 --threads 16 --no-ext --degs 9,10,11,12,13,14 --out results/w7b_d914_cuts.jsonl --summary results/w7b_d914_sum.json || true
cat results/w7b_d914_sum.json
echo "=== DONE W7B VERIFY ==="
