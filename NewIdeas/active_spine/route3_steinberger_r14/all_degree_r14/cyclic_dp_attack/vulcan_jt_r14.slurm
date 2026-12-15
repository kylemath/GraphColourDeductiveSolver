#!/bin/bash -l
#SBATCH --job-name=jt_r14_hyb
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:00:00
#SBATCH --array=0-4
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/jt_hyb_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/jt_hyb_%A_%a.err

# Vulcan HPC Array: Hybrid Exact Benders + Selective Oscillating-Word JT EF + Live 54,741-free-al DW!
# Covers ALL d = 5..14 simultaneously in 15-45s/iter, promoting ONLY repeat-oscillating d<=7 words into JT EF!
#
# Task 0: regime=full           (locked nu=8, Kf=8482) -- Hybrid Benders + up to 250 oscillating JT words + DW
# Task 1: regime=full_free8     (unlocked nu=8, Kf=8987) -- Hybrid Benders + up to 250 oscillating JT words + DW
# Task 2: regime=bool2ring      (pure bool 2-ring, Kf=8332) -- Hybrid Benders + up to 250 oscillating JT words + DW
# Task 3: regime=full_unbounded (ALL 9115 rules, box=2.5!) -- Hybrid Benders + up to 250 oscillating JT words + DW
# Task 4: regime=full           (Pure Benders cutting-plane + live DW, 0 JT words -> 3-10s/iter, 50 iters!)

set -euo pipefail
module load StdEnv/2023 python/3.12 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack

echo "=== TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) with ${SLURM_CPUS_PER_TASK} CPUs at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag t0_hyb_full \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 25 --max-jt-total 250 --min-hits-promote 2 --max-word-bags 2000 \
      --max-add-flat 3500 --max-wits-b 3 \
      --regime full --margin 0.0002 --max-iters 40 --max-dw 10 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 300
    ;;
  1)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag t1_hyb_free8 \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 25 --max-jt-total 250 --min-hits-promote 2 --max-word-bags 2000 \
      --max-add-flat 3500 --max-wits-b 3 \
      --regime full_free8 --margin 0.0002 --max-iters 40 --max-dw 10 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 300
    ;;
  2)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag t2_hyb_bool2r \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 25 --max-jt-total 250 --min-hits-promote 2 --max-word-bags 2000 \
      --max-add-flat 3500 --max-wits-b 3 \
      --regime bool2ring --margin 0.0002 --max-iters 40 --max-dw 10 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 300
    ;;
  3)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag t3_hyb_unbnd \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 25 --max-jt-total 250 --min-hits-promote 2 --max-word-bags 2000 \
      --max-add-flat 3500 --max-wits-b 3 \
      --regime full_unbounded --margin 0.0001 --max-iters 40 --max-dw 10 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 300
    ;;
  4)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag t4_pure_benders_full \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-add-flat 4500 --max-wits-b 4 \
      --regime full --margin 0.0002 --max-iters 50 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 240
    ;;
esac

echo "=== TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
