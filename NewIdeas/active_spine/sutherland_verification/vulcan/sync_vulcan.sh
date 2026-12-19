#!/usr/bin/env bash
set -euo pipefail
SOCK="$HOME/.ssh/sockets/kylemath@vulcan.alliancecan.ca-22"
SUITE_DIR="$(cd "$(dirname "$0")/.." && pwd)"

echo "=== Syncing completed logs from Vulcan ==="
for thm in FourColor633 FourColor584 FourColor583; do
  mkdir -p "$SUITE_DIR/logs/$thm"
  rsync -av --ignore-existing -e "ssh -S $SOCK" \
    "kylemath@vulcan.alliancecan.ca:/scratch/kylemath/sutherland_verify/logs/$thm/" \
    "$SUITE_DIR/logs/$thm/" 2>/dev/null || true
done

echo "=== Merging into results.json & rebuilding index.html ==="
python3 "$SUITE_DIR/import_vulcan_results.py"
python3 "$SUITE_DIR/build_site.py"
