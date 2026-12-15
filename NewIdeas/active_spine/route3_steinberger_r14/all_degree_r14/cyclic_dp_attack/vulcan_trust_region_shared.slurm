#!/bin/bash -l
#SBATCH --job-name=r14_tr_sh
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:59:00
#SBATCH --array=0-3
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/r14_tr_sh_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/r14_tr_sh_%A_%a.err

# Refactored 4-Task Vulcan Array:
# - Task 0 (CONTROL): Exact 3017324 monotone recipe (3,575 -> 1,468) extended to 4h + LP dump + shared cuts!
# - Tasks 1-3: Hard Box Trust-Region (`--trust-radius 0.12`, shrinking 0.65x on stall, growing 1.5x on improvement)
#   around 1,468 / 1,554 / 1,505 checkpoints + strict `m5g < 0.600` acceptance guard + shared cut pool!

set -euo pipefail
module load StdEnv/2023 python/3.12 cuda/12.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack
SHARED_DIR="/scratch/kylemath/GraphColourVulcan/shared_cuts_${SLURM_ARRAY_JOB_ID}"
mkdir -p "$SHARED_DIR"

echo "=== TRUST-REGION SHARED TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag tr0_ctrl_unbnd \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 12000 --max-add-flat 4500 --max-wits-b 4 \
      --shared-cut-dir "$SHARED_DIR" \
      --dump-lp-path "/scratch/kylemath/GraphColourVulcan/lp_dump_r14.npz" \
      --regime full_unbounded --margin 0.0001 --max-iters 55 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  1)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag tr1_unbnd \
      --warm-ckpt "$ATTACK/BEST_CKPT_pb2_unbnd_full_unbounded.npz" \
      --dp-max-cuts --ratchet-anchor --trust-radius 0.12 --tr-min 0.01 \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 3000 --max-wits-b 4 \
      --shared-cut-dir "$SHARED_DIR" \
      --dump-lp-path "/scratch/kylemath/GraphColourVulcan/lp_dump_r14_tr1.npz" \
      --regime full_unbounded --margin 0.0001 --max-iters 55 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  2)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag tr2_full \
      --warm-ckpt "$ATTACK/BEST_CKPT_pb0_full_full.npz" \
      --dp-max-cuts --ratchet-anchor --trust-radius 0.12 --tr-min 0.01 \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 3000 --max-wits-b 4 \
      --shared-cut-dir "$SHARED_DIR" \
      --regime full --margin 0.0002 --max-iters 55 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  3)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag tr3_bool2r \
      --warm-ckpt "$ATTACK/BEST_CKPT_dp2_bool2r_bool2ring.npz" \
      --dp-max-cuts --ratchet-anchor --trust-radius 0.12 --tr-min 0.01 \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 3000 --max-wits-b 4 \
      --shared-cut-dir "$SHARED_DIR" \
      --regime bool2ring --margin 0.0002 --max-iters 55 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
esac

echo "=== TRUST-REGION SHARED TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
