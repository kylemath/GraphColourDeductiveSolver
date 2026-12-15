#!/bin/bash -l
#SBATCH --job-name=pb_pruned
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=01:30:00
#SBATCH --array=0-2
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/pb_pruned_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/pb_pruned_%A_%a.err

# Lossless Pruned-Working-Set Exact Concrete Benders + Live 54,741-free-al DW Pricing!
# Keeps active IPX working set capped at 12,000 tightest shells (~60-90s/round!) while checking ALL
# accumulated shells lazily (100% lossless!) across 40 global iterations covering ALL d = 5..14!

set -euo pipefail
module load StdEnv/2023 python/3.12 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack

echo "=== PRUNED-BENDERS TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag pb0_full \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 12000 --max-add-flat 4500 --max-wits-b 4 \
      --regime full --margin 0.0002 --max-iters 40 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  1)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag pb1_bool2r \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 12000 --max-add-flat 4500 --max-wits-b 4 \
      --regime bool2ring --margin 0.0002 --max-iters 40 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
  2)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag pb2_unbnd \
      --clean-flat --proximal-anchor \
      --top-jt 0 --promote-step 0 --max-jt-total 0 \
      --max-active-flat 12000 --max-add-flat 4500 --max-wits-b 4 \
      --regime full_unbounded --margin 0.0001 --max-iters 40 --max-dw 12 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 600
    ;;
esac

echo "=== PRUNED-BENDERS TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
