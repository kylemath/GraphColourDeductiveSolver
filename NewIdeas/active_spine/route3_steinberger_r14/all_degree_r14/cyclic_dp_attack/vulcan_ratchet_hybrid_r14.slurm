#!/bin/bash -l
#SBATCH --job-name=r14_ratchet
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=04:00:00
#SBATCH --array=0-3
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/r14_ratchet_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/r14_ratchet_%A_%a.err

# Non-Evicting Ratchet-Anchored DP-Max Benders + Hybrid 100%-d=5 Exact-JT Array:
# - Retains full 35,640 baseline shell library (NO --clean-flat!) + pre-seeds exact DP-max & BnB
#   cuts at the 1,468 / 1,505 / 1,554 warm checkpoints BEFORE IT 1.
# - Anchors L1 strictly to `w_best` (--ratchet-anchor, updating ONLY when open_w strictly improves)
#   and persists all accumulated shells in BEST_SHELLS_*.pkl.
# - Task 3 pairs 100% Exact Junction-Tree EF on ALL 338 universe d=5 pentagons (--all-d5 -> d5_open=0)
#   with retained DP-max/BnB cuts on d=6..9.

set -euo pipefail
module load StdEnv/2023 python/3.12 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack

echo "=== RATCHET-HYBRID TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag rt0_unbnd \
      --warm-ckpt "$ATTACK/BEST_CKPT_pb2_unbnd_full_unbounded.npz" \
      --dp-max-cuts --ratchet-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 3000 --max-wits-b 4 \
      --regime full_unbounded --margin 0.0001 --max-iters 55 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  1)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag rt1_full \
      --warm-ckpt "$ATTACK/BEST_CKPT_pb0_full_full.npz" \
      --dp-max-cuts --ratchet-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 3000 --max-wits-b 4 \
      --regime full --margin 0.0002 --max-iters 55 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  2)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag rt2_bool2r \
      --warm-ckpt "$ATTACK/BEST_CKPT_dp2_bool2r_bool2ring.npz" \
      --dp-max-cuts --ratchet-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 13000 --max-add-flat 3000 --max-wits-b 4 \
      --regime bool2ring --margin 0.0002 --max-iters 55 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  3)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag rt3_hyb_d5jt \
      --warm-ckpt "$ATTACK/BEST_CKPT_pb2_unbnd_full_unbounded.npz" \
      --all-d5 --dp-max-cuts --ratchet-anchor \
      --top-jt 338 --promote-step 0 --max-jt-total 338 \
      --max-active-flat 3500 --max-add-flat 1800 --max-wits-b 4 \
      --regime full_unbounded --margin 0.0001 --max-iters 30 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 900
    ;;
esac

echo "=== RATCHET-HYBRID TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
