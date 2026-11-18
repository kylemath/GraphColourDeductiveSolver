#!/bin/zsh
set -euo pipefail

HERE=/Users/kylemathewson/GraphColourDeductiveSolver/GCOct26/metaproof_experiments/lean_tangle_metatheorem
W=$HERE/.build_deps
B=/Users/kylemathewson/GraphColouringAssorted/mathlib4-planemap-build
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3
mkdir -p "$W/tangle" "$W/logs"

LP="$W:$W/dc:$W/tangle:$(ls -d $B/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')"
DYNLIB_ARGS=()
if [ -f "$W/tangle/libtangle_native.dylib" ]; then
  DYNLIB_ARGS=(--load-dynlib="$W/tangle/libtangle_native.dylib")
fi

echo "[1/4] Checking TangleCore.olean..."
if [ ! -f "$W/tangle/TangleCore.olean" ] || [ "$HERE/TangleCore.lean" -nt "$W/tangle/TangleCore.olean" ]; then
  time nice -n 15 env LEAN_PATH="$LP" "$TC/bin/lean" \
    -o "$W/tangle/TangleCore.olean" \
    -i "$W/tangle/TangleCore.ilean" \
    -c "$W/tangle/TangleCore.c" \
    "$HERE/TangleCore.lean"
fi

echo "[2/4] Checking TangleTables74.olean (74 prime tangle tables, 15,567 entries)..."
if [ ! -f "$W/tangle/TangleTables74.olean" ] || [ "$HERE/TangleTables74.lean" -nt "$W/tangle/TangleTables74.olean" ]; then
  time nice -n 15 env LEAN_PATH="$LP" "$TC/bin/lean" "${DYNLIB_ARGS[@]}" \
    -o "$W/tangle/TangleTables74.olean" \
    -i "$W/tangle/TangleTables74.ilean" \
    -c "$W/tangle/TangleTables74.c" \
    "$HERE/TangleTables74.lean"
fi

echo "[3/4] Compiling TangleBatch00 .. TangleBatch11 (max 4 concurrent jobs at nice -n 15)..."
compile_batch() {
  local b="$1"
  if [ -f "$W/tangle/$b.olean" ] && [ ! "$HERE/$b.lean" -nt "$W/tangle/$b.olean" ]; then
    echo "  [cached] $b.olean"
    return 0
  fi
  local t0=$(date +%s)
  nice -n 15 env LEAN_PATH="$LP" "$TC/bin/lean" "${DYNLIB_ARGS[@]}" \
    -o "$W/tangle/$b.olean" \
    -i "$W/tangle/$b.ilean" \
    "$HERE/$b.lean" > "$W/logs/$b.log" 2>&1
  local t1=$(date +%s)
  echo "  [ok] $b.olean ($((t1 - t0))s)"
}

pids=()
for idx in 00 01 02 03 04 05 06 07 08 09 10 11; do
  compile_batch "TangleBatch$idx" &
  pids+=($!)
  if [ "${#pids[@]}" -ge 4 ]; then
    for p in "${pids[@]}"; do
      wait "$p"
    done
    pids=()
  fi
done
for p in "${pids[@]}"; do
  wait "$p"
done

echo "[4/4] Compiling TangleMain586.lean and printing axioms..."
time nice -n 15 env LEAN_PATH="$LP" "$TC/bin/lean" "${DYNLIB_ARGS[@]}" \
  -o "$W/tangle/TangleMain586.olean" \
  -i "$W/tangle/TangleMain586.ilean" \
  "$HERE/TangleMain586.lean" | tee "$W/logs/TangleMain586_axioms.txt"

echo "[DONE] Complete Lean 4 compositional tangle suite verified!"
