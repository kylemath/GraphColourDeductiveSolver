#!/bin/bash -l
#SBATCH --job-name=r14_cegar_v2
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:59:00
#SBATCH --array=0-3
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/cegar_v2_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/cegar_v2_%A_%a.err

# Clean Monotone Pruned-Benders + Bank-Filtered CEGAR Sweep (v2) on 12,940-Config Two-Cone Bank
# Fixes BOTH root causes discovered in SLURM 3038720 vs 3017324:
#   1. Drops `--dp-max-cuts` (whose `cyclic_fan_dp audit` injected phantom shells already reducible
#      under `unified_pured_r14_bank_cegar.txt`, blowing up d=7 from 502 -> 2,069 on IT 2).
#   2. Adds `--filter-base-shells` (`filter_cegar_shells.cpp`), purging the 543+ newly D-reducible
#      shells from `fresh_hbw0_state.pkl` and `BEST_SHELLS_*.pkl` while retaining all 33,629
#      genuinely irreducible baseline shells for instant 0.3s lazy inner-loop protection.

set -euo pipefail
module load StdEnv/2023 gcc/12.3 python/3.12 cuda/12.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack
BANK_CEGAR="$GRAPHCOLOUR_REPO/$ATTACK/unified_pured_r14_bank_cegar.txt"

if [ -f "$GRAPHCOLOUR_REPO/$ATTACK/BEST_CKPT_pb2_unbnd_full_unbounded.npz" ]; then
  WARM_UNBND="$GRAPHCOLOUR_REPO/$ATTACK/BEST_CKPT_pb2_unbnd_full_unbounded.npz"
else
  WARM_UNBND="$GRAPHCOLOUR_REPO/$ATTACK/vulcan_results/BEST_CKPT_pb2_unbnd_full_unbounded.npz"
fi

echo "=== CEGAR MONOTONE V2 TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    # Task 0: full_unbounded exact 3017324 monotone recipe + bank-filtered 12,940 CEGAR bank (3h = ~22 iters)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag pbcegar_v2_unbnd \
      --bank-path "$BANK_CEGAR" --filter-base-shells \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 12000 --max-add-flat 4500 --max-wits-b 6 \
      --regime full_unbounded --margin 0.0001 --max-iters 45 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  1)
    # Task 1: full (locked nu=8) exact 3017324 monotone recipe + bank-filtered 12,940 CEGAR bank
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag pbcegar_v2_full \
      --bank-path "$BANK_CEGAR" --filter-base-shells \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 12000 --max-add-flat 4500 --max-wits-b 6 \
      --regime full --margin 0.0002 --max-iters 45 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  2)
    # Task 2: bool2ring exact 3017324 monotone recipe + bank-filtered 12,940 CEGAR bank
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag pbcegar_v2_bool2r \
      --bank-path "$BANK_CEGAR" --filter-base-shells \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 12000 --max-add-flat 4500 --max-wits-b 6 \
      --regime bool2ring --margin 0.0002 --max-iters 45 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  3)
    # Task 3: full_unbounded warm ratchet + tight trust box directly from 1,277 record on bank-filtered store
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag pbcegar_v2_unbnd_ratchet \
      --bank-path "$BANK_CEGAR" --filter-base-shells \
      --warm-ckpt "$WARM_UNBND" \
      --ratchet-anchor --trust-radius 0.012 --tr-min 0.0015 --tr-max 0.03 \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 14000 --max-add-flat 3500 --max-wits-b 6 \
      --regime full_unbounded --margin 0.0001 --max-iters 45 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
esac

echo "=== CEGAR MONOTONE V2 TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
