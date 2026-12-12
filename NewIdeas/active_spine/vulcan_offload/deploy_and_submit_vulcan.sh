#!/usr/bin/env bash
# Turn-key deployment & SLURM array launcher for PAICE / Alliance Canada `vulcan.alliancecan.ca`
# Follows `/Users/kylemathewson/.gemini/config/skills/paice-vulcan-cluster/SKILL.md`
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
REMOTE_HOST="kylemath@vulcan.alliancecan.ca"
REMOTE_DIR="/scratch/kylemath/GraphColourVulcan"
SOCK="$HOME/.ssh/sockets/kylemath@vulcan.alliancecan.ca-22"

SSH_OPTS=()
if [ -S "$SOCK" ]; then
  SSH_OPTS=(-S "$SOCK")
fi

echo "[1/4] Checking zero-MFA ControlMaster connection to ${REMOTE_HOST}..."
if ! ssh "${SSH_OPTS[@]}" -o BatchMode=yes -o ConnectTimeout=8 "$REMOTE_HOST" "echo VULCAN_AUTH_OK"; then
  echo "ERROR: SSH ControlMaster to ${REMOTE_HOST} is not active."
  echo "Run once in your terminal and approve Duo MFA:"
  echo "  mkdir -p ~/.ssh/sockets && ssh -M -S ~/.ssh/sockets/%r@%h-%p -o ControlPersist=12h kylemath@vulcan.alliancecan.ca"
  exit 1
fi

echo "[2/4] Syncing vulcan_offload/ to ${REMOTE_HOST}:${REMOTE_DIR}/..."
ssh "${SSH_OPTS[@]}" "$REMOTE_HOST" "mkdir -p ${REMOTE_DIR}/logs ${REMOTE_DIR}/results"
rsync -avz -e "ssh ${SSH_OPTS[*]:-}" \
  --exclude='*.dylib' --exclude='*.so' --exclude='*.bin' --exclude='__pycache__' \
  "${HERE}/" "${REMOTE_HOST}:${REMOTE_DIR}/"

echo "[3/4] Pre-compiling C++17 OpenMP + GMP binaries (-O3 -march=x86-64-v3) once before array submission..."
ssh "${SSH_OPTS[@]}" "$REMOTE_HOST" "bash -lc 'module load StdEnv/2023 python/3.12 cuda/13.2 scipy-stack && cd ${REMOTE_DIR} && g++ -O3 -march=x86-64-v3 -std=c++17 -fopenmp vulcan_spk_wallach_k7_k8.cpp -o results/vulcan_spk_wallach_omp && g++ -O3 -march=x86-64-v3 -std=c++17 -fopenmp vulcan_k8_z2_4_exact_inertia.cpp -lgmp -lgmpxx -o results/vulcan_k8_z2_4_exact_inertia'"

echo "[4/4] Submitting 16-task Z_2^4 full k=8 (6,202x6,202) exact GMP Bareiss SLURM array..."
ssh "${SSH_OPTS[@]}" "$REMOTE_HOST" "bash -lc 'cd ${REMOTE_DIR} && sbatch run_k8_z2_4_array.slurm && squeue -u kylemath'"
