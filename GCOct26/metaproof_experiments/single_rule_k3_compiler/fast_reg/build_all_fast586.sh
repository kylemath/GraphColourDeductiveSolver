#!/usr/bin/env zsh
set -euo pipefail

TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3
TDEPS=/Users/kylemathewson/GraphColourDeductiveSolver/GCOct26/metaproof_experiments/lean_tangle_metatheorem/.build_deps
B=/Users/kylemathewson/GraphColouringAssorted/mathlib4-planemap-build
FDIR=/Users/kylemathewson/GraphColourDeductiveSolver/GCOct26/metaproof_experiments/single_rule_k3_compiler/fast_reg
LP="$FDIR/.build:/Users/kylemathewson/GraphColourDeductiveSolver/GCOct26/metaproof_experiments/single_rule_k3_compiler/.build:$TDEPS/tangle:$TDEPS:$TDEPS/dc:$(ls -d $B/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')"

cd "$FDIR"
mkdir -p .build

t0=$(python3 -c 'import time; print(f"{time.time():.3f}")')

echo "=== [1/6] FastTangleExec.lean -> .olean + .o (-O2) ==="
t_s=$(python3 -c 'import time; print(f"{time.time():.3f}")')
LEAN_PATH="$FDIR/.build" "$TC/bin/lean" -R "$FDIR" \
  -o .build/FastTangleExec.olean \
  -i .build/FastTangleExec.ilean \
  -c .build/FastTangleExec.c \
  FastTangleExec.lean
clang -O2 -fPIC -c -I"$TC/include" .build/FastTangleExec.c -o .build/FastTangleExec.o
python3 -c "import time; print(f'  Done in {time.time() - $t_s:.2f}s')"

echo "=== [2/6] FastTangleData586.lean -> .olean + .o (-O0) + libfast_tangle.dylib ==="
t_s=$(python3 -c 'import time; print(f"{time.time():.3f}")')
LEAN_PATH="$FDIR/.build" "$TC/bin/lean" -R "$FDIR" \
  -o .build/FastTangleData586.olean \
  -i .build/FastTangleData586.ilean \
  -c .build/FastTangleData586.c \
  FastTangleData586.lean
clang -O0 -fPIC -c -I"$TC/include" .build/FastTangleData586.c -o .build/FastTangleData586.o
clang -O2 -shared -fPIC -L"$TC/lib/lean" -lleanshared \
  .build/FastTangleExec.o .build/FastTangleData586.o \
  -o .build/libfast_tangle.dylib
python3 -c "import time; print(f'  Done in {time.time() - $t_s:.2f}s')"

echo "=== [3/6] 12 Parallel Shards FastTangleCertShard00..11.lean (--load-dynlib) ==="
t_s=$(python3 -c 'import time; print(f"{time.time():.3f}")')
pids=()
names=()
for f in FastTangleCertShard*.lean; do
  s="${f%.lean}"
  (
    ts_sub=$(python3 -c 'import time; print(f"{time.time():.3f}")')
    LEAN_PATH="$FDIR/.build" "$TC/bin/lean" -R "$FDIR" \
      --load-dynlib=.build/libfast_tangle.dylib \
      -o ".build/${s}.olean" \
      -i ".build/${s}.ilean" \
      "$f"
    python3 -c "import time; print(f'  [${s}] exit 0 in {time.time() - $ts_sub:.2f}s')"
  ) &
  pids+=($!)
  names+=("$s")
done

fail=0
for pid in "${pids[@]}"; do
  if ! wait "$pid"; then
    fail=1
  fi
done
if [[ "$fail" -ne 0 ]]; then
  echo "ERROR: One or more certificate shards failed!"
  exit 1
fi
python3 -c "import time; print(f'  All 12 shards done in {time.time() - $t_s:.2f}s wall-clock')"

echo "=== [4/6] FastTangleCerts586.lean (--load-dynlib, dict74Exec_valid) ==="
t_s=$(python3 -c 'import time; print(f"{time.time():.3f}")')
LEAN_PATH="$FDIR/.build" "$TC/bin/lean" -R "$FDIR" \
  --load-dynlib=.build/libfast_tangle.dylib \
  -o .build/FastTangleCerts586.olean \
  -i .build/FastTangleCerts586.ilean \
  FastTangleCerts586.lean
python3 -c "import time; print(f'  Done in {time.time() - $t_s:.2f}s')"

echo "=== [5/6] FastTangleBridge.lean ==="
t_s=$(python3 -c 'import time; print(f"{time.time():.3f}")')
LEAN_PATH="$LP" "$TC/bin/lean" -R "$FDIR" \
  -o .build/FastTangleBridge.olean \
  -i .build/FastTangleBridge.ilean \
  FastTangleBridge.lean
python3 -c "import time; print(f'  Done in {time.time() - $t_s:.2f}s')"

echo "=== [6/6] FastTangleRegistry586.lean ==="
t_s=$(python3 -c 'import time; print(f"{time.time():.3f}")')
LEAN_PATH="$LP" "$TC/bin/lean" -R "$FDIR" \
  -o .build/FastTangleRegistry586.olean \
  -i .build/FastTangleRegistry586.ilean \
  FastTangleRegistry586.lean
python3 -c "import time; print(f'  Done in {time.time() - $t_s:.2f}s')"

python3 -c "import time; print(f'=== TOTAL CLEAN END-TO-END WALL-CLOCK: {time.time() - $t0:.2f}s ===')"
