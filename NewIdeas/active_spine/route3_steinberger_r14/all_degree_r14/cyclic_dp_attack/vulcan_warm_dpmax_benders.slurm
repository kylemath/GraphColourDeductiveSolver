#!/bin/bash -l
#SBATCH --job-name=dpmax_r14
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=04:00:00
#SBATCH --array=0-2
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/dpmax_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/dpmax_%A_%a.err

# Warm-Restarted Exact Global-Max DP-Benders + Lossless Active-Set Pruning + Live 54,741-free-al DW!
# Resumes directly from our verified Vulcan checkpoints (open_w = 1,468 / 1,554 / 1,665) and replaces
# weak BnB witnesses on d=5,6,7 with EXACT global-max shells from `cyclic_fan_dp audit` every iteration!

set -euo pipefail
module load StdEnv/2023 python/3.12 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack

echo "=== DP-MAX BENDERS TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag dp0_unbnd \
      --warm-ckpt "$ATTACK/BEST_CKPT_pb2_unbnd_full_unbounded.npz" \
      --dp-max-cuts --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 4500 --max-wits-b 4 \
      --regime full_unbounded --margin 0.0001 --max-iters 50 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  1)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag dp1_full \
      --warm-ckpt "$ATTACK/BEST_CKPT_pb0_full_full.npz" \
      --dp-max-cuts --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 4500 --max-wits-b 4 \
      --regime full --margin 0.0002 --max-iters 50 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  2)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag dp2_bool2r \
      --warm-ckpt "$ATTACK/BEST_CKPT_pb1_bool2r_bool2ring.npz" \
      --dp-max-cuts --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 4500 --max-wits-b 4 \
      --regime bool2ring --margin 0.0002 --max-iters 50 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
esac

echo "=== DP-MAX BENDERS TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
