#!/bin/bash -l
#SBATCH --job-name=jt_pure_d56
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=01:30:00
#SBATCH --array=0-3
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/jt_pure_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/jt_pure_%A_%a.err

# Pure-Sparse Junction-Tree Clean-Ladder Array (0 dense flat shells -> pure ~5 nnz/row sparse JT!)
# Tests ALL 338 universe d=5 pentagons + top 200 hardest d=6,7 collars simultaneously (promoting +80/iter to 700!)
# with c_z=100, l1_scale=0.05 (zero spurious L1 trade-off, jt_open=0) and live 54,741-free-al DW pricing!

set -euo pipefail
module load StdEnv/2023 python/3.12 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK=NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack

echo "=== PURE-JT TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag p0_pure_full \
      --all-d5 --clean-flat --proximal-anchor \
      --top-jt 538 --promote-step 80 --max-jt-total 700 --max-word-bags 2000 --max-add-flat 0 \
      --regime full --margin 0.0002 --max-iters 8 --max-dw 10 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 900
    ;;
  1)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag p1_pure_bool2r \
      --all-d5 --clean-flat --proximal-anchor \
      --top-jt 538 --promote-step 80 --max-jt-total 700 --max-word-bags 2000 --max-add-flat 0 \
      --regime bool2ring --margin 0.0002 --max-iters 8 --max-dw 10 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 900
    ;;
  2)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag p2_pure_free8 \
      --all-d5 --clean-flat --proximal-anchor \
      --top-jt 538 --promote-step 80 --max-jt-total 700 --max-word-bags 2000 --max-add-flat 0 \
      --regime full_free8 --margin 0.0002 --max-iters 8 --max-dw 10 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 900
    ;;
  3)
    python3 "$ATTACK/solve_r14_compact_jt_lp.py" --run --tag p3_pure_unbnd \
      --all-d5 --clean-flat --proximal-anchor \
      --top-jt 538 --promote-step 80 --max-jt-total 700 --max-word-bags 2000 --max-add-flat 0 \
      --regime full_unbounded --margin 0.0001 --max-iters 8 --max-dw 10 \
      --threads "$SLURM_CPUS_PER_TASK" --lp-time-limit 900
    ;;
esac

echo "=== PURE-JT TASK ${SLURM_ARRAY_TASK_ID} END at $(date) ==="
