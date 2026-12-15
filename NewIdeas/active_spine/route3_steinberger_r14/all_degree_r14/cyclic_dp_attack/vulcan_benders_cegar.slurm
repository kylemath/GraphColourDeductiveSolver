#!/bin/bash -l
#SBATCH --job-name=r14_b_cegar
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:59:00
#SBATCH --array=0-3
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/b_cegar_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/b_cegar_%A_%a.err

# Fast 4-Task Monotone Pruned-Benders Sweep on the New 12,940-Config CEGAR Two-Cone Bank
# (Exact proven 3017324 recipe `--top-jt 0 --promote-step 0` that drove 3,575 -> 1,468,
#  now armed with +1,273 brand-new CEGAR Two-Cone D-configs and isolated per-regime cut windows!)

set -euo pipefail
module load StdEnv/2023 python/3.12 cuda/12.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack
BANK_CEGAR="$GRAPHCOLOUR_REPO/$ATTACK/unified_pured_r14_bank_cegar.txt"
CKPT_DIR="$GRAPHCOLOUR_REPO/$ATTACK/vulcan_results"

echo "=== BENDERS CEGAR TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    # Task 0: full_unbounded monotone Pruned-Benders from scratch on 12,940-config CEGAR bank
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag bcegar0_unbnd \
      --bank-path "$BANK_CEGAR" \
      --clean-flat --proximal-anchor --dp-max-cuts \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 16000 --max-add-flat 4500 --max-wits-b 4 \
      --regime full_unbounded --margin 0.0001 --max-iters 45 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  1)
    # Task 1: full (locked nu=8) monotone Pruned-Benders on 12,940-config CEGAR bank
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag bcegar1_full \
      --bank-path "$BANK_CEGAR" \
      --clean-flat --proximal-anchor --dp-max-cuts \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 16000 --max-add-flat 4500 --max-wits-b 4 \
      --regime full --margin 0.0001 --max-iters 45 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  2)
    # Task 2: bool2ring monotone Pruned-Benders on 12,940-config CEGAR bank
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag bcegar2_bool2r \
      --bank-path "$BANK_CEGAR" \
      --clean-flat --proximal-anchor --dp-max-cuts \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 16000 --max-add-flat 4500 --max-wits-b 4 \
      --regime bool2ring --margin 0.0001 --max-iters 45 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  3)
    # Task 3: full_unbounded warm-started + proximal-anchor (NO tight box!) on 12,940-config CEGAR bank
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag bcegar3_unbnd_warm \
      --bank-path "$BANK_CEGAR" \
      --warm-ckpt "$CKPT_DIR/BEST_CKPT_pb2_unbnd_full_unbounded.npz" \
      --clean-flat --proximal-anchor --dp-max-cuts \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 18000 --max-add-flat 5000 --max-wits-b 4 \
      --regime full_unbounded --margin 0.0001 --max-iters 45 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
esac
