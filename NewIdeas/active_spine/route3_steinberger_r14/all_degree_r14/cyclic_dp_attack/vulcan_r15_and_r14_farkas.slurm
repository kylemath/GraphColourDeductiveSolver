#!/bin/bash -l
#SBATCH --job-name=r3_r15_jt
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:59:00
#SBATCH --array=0-3
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/r3_r15_jt_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/r3_r15_jt_%A_%a.err

# Route 3 Decisive 2-Pronged Campaign:
#   Task 0: 64-bit r=15 Two-Cone (w_3=0) CEGAR Mining on surviving 1,276 words + r<=15 Benders LP
#   Task 1: r<=14 Exact 60-Word Junction-Tree EF + Live 54,741-free-al DW Farkas Probe (full_unbounded)
#   Task 2: r<=14 Exact 60-Word Junction-Tree EF + Live 54,741-free-al DW Farkas Probe (full)
#   Task 3: r<=14 Exact --all-d5 (all 338 d=5 words locked to 0 open!) + 24K working set (full_unbounded)

set -euo pipefail
module load StdEnv/2023 gcc/12.3 python/3.12 cuda/12.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack
BANK_CEGAR="$GRAPHCOLOUR_REPO/$ATTACK/unified_pured_r14_bank_cegar.txt"
BANK_R15="$GRAPHCOLOUR_REPO/$ATTACK/unified_pured_r15_bank_cegar.txt"

if [ -f "$GRAPHCOLOUR_REPO/$ATTACK/BEST_CKPT_pb2_unbnd_full_unbounded.npz" ]; then
  WARM_UNBND="$GRAPHCOLOUR_REPO/$ATTACK/BEST_CKPT_pb2_unbnd_full_unbounded.npz"
else
  WARM_UNBND="$GRAPHCOLOUR_REPO/$ATTACK/vulcan_results/BEST_CKPT_pb2_unbnd_full_unbounded.npz"
fi

echo "=== ROUTE 3 R=15 / JT FARKAS TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    python3 "$ATTACK/cegar_mine_r15_twocone.py" \
      --threads "$SLURM_CPUS_PER_TASK" \
      --max-time-sec 4500

    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag r15_2cone_unbnd \
      --bank-path "$BANK_R15" --filter-base-shells \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 24000 --max-add-flat 4500 --max-wits-b 6 \
      --regime full_unbounded --margin 0.0001 --max-iters 25 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  1)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag jt60_farkas_unbnd \
      --bank-path "$BANK_CEGAR" --filter-base-shells \
      --warm-ckpt "$WARM_UNBND" --proximal-anchor \
      --top-jt 60 --promote-step 20 --max-jt-total 160 --max-word-bags 120000 \
      --max-active-flat 22000 --max-add-flat 3500 --max-wits-b 4 \
      --regime full_unbounded --margin 0.0001 --max-iters 25 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  2)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag jt60_farkas_full \
      --bank-path "$BANK_CEGAR" --filter-base-shells \
      --proximal-anchor \
      --top-jt 60 --promote-step 20 --max-jt-total 160 --max-word-bags 120000 \
      --max-active-flat 22000 --max-add-flat 3500 --max-wits-b 4 \
      --regime full --margin 0.0002 --max-iters 25 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  3)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag alld5_jt_unbnd \
      --bank-path "$BANK_CEGAR" --filter-base-shells \
      --clean-flat --proximal-anchor \
      --all-d5 --top-jt 338 --promote-step 15 --max-jt-total 420 --max-word-bags 120000 \
      --max-active-flat 24000 --max-add-flat 4000 --max-wits-b 6 \
      --regime full_unbounded --margin 0.0001 --max-iters 30 --max-dw 15 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
esac

echo "=== ROUTE 3 R=15 / JT FARKAS TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
