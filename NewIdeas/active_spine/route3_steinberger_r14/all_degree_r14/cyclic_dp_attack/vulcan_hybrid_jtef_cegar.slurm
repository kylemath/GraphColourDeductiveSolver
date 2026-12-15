#!/bin/bash -l
#SBATCH --job-name=r14_hyb_cegar
#SBATCH --account=aip-kylemath
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=02:59:00
#SBATCH --array=0-7
#SBATCH --output=/scratch/kylemath/GraphColourVulcan/logs/hyb_cegar_%A_%a.out
#SBATCH --error=/scratch/kylemath/GraphColourVulcan/logs/hyb_cegar_%A_%a.err

# Wave 2A — Isolated Hybrid Exact EF_V2 Junction-Tree + CEGAR Two-Cone Bank Array
# (`--time=02:59:00` schedules immediately into `gpubase_bygpu_b1*`; `--shared-cut-dir` OMITTED
# so each regime isolates its own 14,000-16,000 shell window without cross-regime eviction!).

set -euo pipefail
module load StdEnv/2023 python/3.12 cuda/12.2 scipy-stack
source /scratch/kylemath/venv_r14_jt/bin/activate
export GRAPHCOLOUR_REPO=/scratch/kylemath/GraphColourVulcan/paper3_repo
cd "$GRAPHCOLOUR_REPO/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack"

export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
ATTACK_DIR="$GRAPHCOLOUR_REPO/NewIdeas/active_spine/route3_steinberger_r14/all_degree_r14/cyclic_dp_attack"
BANK_CEGAR="$ATTACK_DIR/unified_pured_r14_bank_cegar.txt"
CKPT_DIR="$ATTACK_DIR/vulcan_results"
echo "=== WAVE 2A HYBRID JT-EF + CEGAR TASK ${SLURM_ARRAY_TASK_ID} START on $(hostname) at $(date) ==="

case "${SLURM_ARRAY_TASK_ID}" in
  0)
    # Task 0: full_unbounded + ALL d=5 JT EF + lazy d=6,7 JT promotion (<=2,500 bags) + isolated trust-region
    python3 solve_r14_compact_jt_lp.py --run --regime full_unbounded \
      --bank-path "${BANK_CEGAR}" \
      --warm-ckpt ${CKPT_DIR}/BEST_CKPT_pb2_unbnd_full_unbounded.npz \
      --all-d5 --top-jt 420 --promote-step 80 --max-jt-total 900 --max-jt-d 7 --max-word-bags 2500 \
      --clean-flat --max-active-flat 14000 --max-add-flat 3500 --dp-max-cuts \
      --proximal-anchor --trust-radius 0.12 --tr-min 0.015 --tr-max 0.60 \
      --threads 16 --max-iters 14 --tag hyb0_unbnd_jtd567
    ;;
  1)
    # Task 1: full_unbounded monotone Pruned-Benders + DP-max + isolated trust-region on CEGAR bank
    python3 solve_r14_compact_jt_lp.py --run --regime full_unbounded \
      --bank-path "${BANK_CEGAR}" \
      --warm-ckpt ${CKPT_DIR}/BEST_CKPT_pb2_unbnd_full_unbounded.npz \
      --top-jt 0 --promote-step 40 --max-jt-total 400 --min-hits-promote 2 --max-jt-d 7 --max-word-bags 1800 \
      --clean-flat --max-active-flat 16000 --max-add-flat 4500 --dp-max-cuts \
      --proximal-anchor --trust-radius 0.10 --tr-min 0.012 --tr-max 0.50 \
      --threads 16 --max-iters 16 --tag hyb1_unbnd_lazyjt
    ;;
  2)
    # Task 2: full (locked nu=8) + ALL d=5 JT EF + lazy d=6,7 JT promotion (<=2,500 bags)
    python3 solve_r14_compact_jt_lp.py --run --regime full \
      --bank-path "${BANK_CEGAR}" \
      --warm-ckpt ${CKPT_DIR}/BEST_CKPT_pb0_full_full.npz \
      --all-d5 --top-jt 420 --promote-step 80 --max-jt-total 900 --max-jt-d 7 --max-word-bags 2500 \
      --clean-flat --max-active-flat 14000 --max-add-flat 3500 --dp-max-cuts \
      --proximal-anchor --trust-radius 0.12 --tr-min 0.015 --tr-max 0.60 \
      --threads 16 --max-iters 14 --tag hyb2_full_jtd567
    ;;
  3)
    # Task 3: full (locked nu=8) monotone Pruned-Benders + lazy oscillating JT promotion
    python3 solve_r14_compact_jt_lp.py --run --regime full \
      --bank-path "${BANK_CEGAR}" \
      --warm-ckpt ${CKPT_DIR}/BEST_CKPT_pb0_full_full.npz \
      --top-jt 0 --promote-step 40 --max-jt-total 400 --min-hits-promote 2 --max-jt-d 7 --max-word-bags 1800 \
      --clean-flat --max-active-flat 16000 --max-add-flat 4500 --dp-max-cuts \
      --proximal-anchor --trust-radius 0.10 --tr-min 0.012 --tr-max 0.50 \
      --threads 16 --max-iters 16 --tag hyb3_full_lazyjt
    ;;
  4)
    # Task 4: bool2ring + ALL d=5 JT EF + lazy d=6,7 JT promotion (<=3,500 bags)
    python3 solve_r14_compact_jt_lp.py --run --regime bool2ring \
      --bank-path "${BANK_CEGAR}" \
      --warm-ckpt ${CKPT_DIR}/BEST_CKPT_pb1_bool2r_bool2ring.npz \
      --all-d5 --top-jt 450 --promote-step 90 --max-jt-total 1000 --max-jt-d 7 --max-word-bags 3500 \
      --clean-flat --max-active-flat 14000 --max-add-flat 3500 --dp-max-cuts \
      --proximal-anchor --trust-radius 0.12 --tr-min 0.015 --tr-max 0.60 \
      --threads 16 --max-iters 14 --tag hyb4_bool2r_jtd567
    ;;
  5)
    # Task 5: bool2ring tight trust-region + DP-max + lazy oscillating JT
    python3 solve_r14_compact_jt_lp.py --run --regime bool2ring \
      --bank-path "${BANK_CEGAR}" \
      --warm-ckpt ${CKPT_DIR}/BEST_CKPT_pb1_bool2r_bool2ring.npz \
      --top-jt 0 --promote-step 50 --max-jt-total 500 --min-hits-promote 2 --max-jt-d 7 --max-word-bags 2500 \
      --clean-flat --max-active-flat 16000 --max-add-flat 4500 --dp-max-cuts \
      --proximal-anchor --trust-radius 0.08 --tr-min 0.010 --tr-max 0.40 \
      --threads 16 --max-iters 16 --tag hyb5_bool2r_lazyjt
    ;;
  6)
    # Task 6: full_free8 + ALL d=5 JT EF + lazy d=6,7 JT + d=8 DP-max shells
    python3 solve_r14_compact_jt_lp.py --run --regime full_free8 \
      --bank-path "${BANK_CEGAR}" \
      --all-d5 --top-jt 420 --promote-step 80 --max-jt-total 900 --max-jt-d 7 --max-word-bags 2500 \
      --clean-flat --max-active-flat 14000 --max-add-flat 4000 --dp-max-cuts \
      --proximal-anchor --trust-radius 0.15 --tr-min 0.020 --tr-max 0.60 \
      --threads 16 --max-iters 14 --tag hyb6_free8_jtd567
    ;;
  7)
    # Task 7: Deep pure-JT exact dual barrier hunter (up to 1,200 simultaneous JT words <=4,000 bags!)
    python3 solve_r14_compact_jt_lp.py --run --regime full_unbounded \
      --bank-path "${BANK_CEGAR}" \
      --warm-ckpt ${CKPT_DIR}/BEST_CKPT_pb2_unbnd_full_unbounded.npz \
      --all-d5 --top-jt 600 --promote-step 120 --max-jt-total 1200 --max-jt-d 7 --max-word-bags 4000 \
      --clean-flat --max-active-flat 10000 --max-add-flat 2500 --dp-max-cuts \
      --proximal-anchor --trust-radius 0.15 --tr-min 0.015 --tr-max 0.80 \
      --threads 16 --max-iters 12 --tag hyb7_deep_jt1200
    ;;
esac
