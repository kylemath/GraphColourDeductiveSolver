#!/bin/zsh
set -euo pipefail

TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3
DDIR=/Users/kylemathewson/GraphColourDeductiveSolver/GCOct26/metaproof_experiments/single_rule_k3_compiler/discharging
mkdir -p "$DDIR/.build/logs"

compile_shard() {
  local d="$1"
  local mod="CertD$d"
  local t0=$(python3 -c 'import time; print(f"{time.time():.2f}")')
  nice -n 15 env LEAN_PATH="$DDIR/.build" "$TC/bin/lean" -R "$DDIR" \
    --load-dynlib="$DDIR/.build/libDischargingCore.dylib" \
    --load-dynlib="$DDIR/.build/libDischargingData586.dylib" \
    -o "$DDIR/.build/$mod.olean" \
    -i "$DDIR/.build/$mod.ilean" \
    "$DDIR/$mod.lean" > "$DDIR/.build/logs/$mod.log" 2>&1
  local t1=$(python3 -c 'import time; print(f"{time.time():.2f}")')
  local dt=$(python3 -c "print(f'{float($t1) - float($t0):.2f}')")
  echo "  [PASS] $mod.olean (${dt}s)"
}

echo "=== Compiling CertD07 .. CertD15 (max 4 concurrent jobs) ==="
t_all0=$(python3 -c 'import time; print(f"{time.time():.2f}")')

# Launch heaviest shards first (10, 09, 11, 08, then 12, 07, 13, 15, 14) so 4 cores stay balanced!
pids=()
for d in 10 09 11 08; do
  compile_shard "$d" &
  pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done

pids=()
for d in 12 07 15 13; do
  compile_shard "$d" &
  pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done

compile_shard "14"

echo "=== Compiling Master DischargingExec586.lean ==="
time env LEAN_PATH="$DDIR/.build" "$TC/bin/lean" -R "$DDIR" \
  --load-dynlib="$DDIR/.build/libDischargingCore.dylib" \
  --load-dynlib="$DDIR/.build/libDischargingData586.dylib" \
  -o "$DDIR/.build/DischargingExec586.olean" \
  -i "$DDIR/.build/DischargingExec586.ilean" \
  "$DDIR/DischargingExec586.lean" | tee "$DDIR/.build/logs/DischargingExec586_axioms.txt"

t_all1=$(python3 -c 'import time; print(f"{time.time():.2f}")')
dt_all=$(python3 -c "print(f'{float($t_all1) - float($t_all0):.2f}')")
echo "=== ALL DISCHARGING SHARDS + DischargingExec586 VERIFIED IN ${dt_all}s ==="
