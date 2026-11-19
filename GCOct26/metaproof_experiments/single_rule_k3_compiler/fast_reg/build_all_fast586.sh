#!/usr/bin/env zsh
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
exec python3 "$REPO_ROOT/referee_kit/build_incremental.py" "$@"
