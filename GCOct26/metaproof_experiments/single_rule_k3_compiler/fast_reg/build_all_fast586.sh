#!/usr/bin/env zsh
set -euo pipefail

TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc3
REPO_ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
BASE="$REPO_ROOT/GCOct26/metaproof_experiments/single_rule_k3_compiler"
TDEPS="$REPO_ROOT/GCOct26/metaproof_experiments/lean_tangle_metatheorem/.build_deps"
B="$HOME/GraphColouringAssorted/mathlib4-planemap-build"
FDIR="$BASE/fast_reg"
LP="$FDIR/.build:$BASE/.build:$TDEPS/tangle:$TDEPS:$TDEPS/dc:$(ls -d $B/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')"

cd "$FDIR"
mkdir -p .build "$BASE/.build"

t0=$(python3 -c 'import time; print(f"{time.time():.3f}")')

if [[ ! -f "$BASE/.build/SingleRuleK3.o" || "$BASE/SingleRuleK3.lean" -nt "$BASE/.build/SingleRuleK3.o" ]]; then
  echo "=== [0/7] SingleRuleK3.lean -> .olean + .o (-O2) ==="
  LEAN_PATH="$BASE/.build" "$TC/bin/lean" -R "$BASE" \
    -o "$BASE/.build/SingleRuleK3.olean" \
    -i "$BASE/.build/SingleRuleK3.ilean" \
    -c "$BASE/.build/SingleRuleK3.c" \
    "$BASE/SingleRuleK3.lean"
  clang -O2 -fPIC -c -I"$TC/include" "$BASE/.build/SingleRuleK3.c" -o "$BASE/.build/SingleRuleK3.o"
fi

if [[ ! -f .build/FastTangleExec.o || FastTangleExec.lean -nt .build/FastTangleExec.o ]]; then
  echo "=== [1/7] FastTangleExec.lean -> .olean + .o (-O2) ==="
  LEAN_PATH="$FDIR/.build" "$TC/bin/lean" -R "$FDIR" \
    -o .build/FastTangleExec.olean -i .build/FastTangleExec.ilean -c .build/FastTangleExec.c FastTangleExec.lean
  clang -O2 -fPIC -c -I"$TC/include" .build/FastTangleExec.c -o .build/FastTangleExec.o
fi

if [[ ! -f .build/FastTangleData586.o || FastTangleData586.lean -nt .build/FastTangleData586.o ]]; then
  echo "=== [2/7] FastTangleData586.lean -> .olean + .o (-O0) ==="
  LEAN_PATH="$FDIR/.build" "$TC/bin/lean" -R "$FDIR" \
    -o .build/FastTangleData586.olean -i .build/FastTangleData586.ilean -c .build/FastTangleData586.c FastTangleData586.lean
  clang -O0 -fPIC -c -I"$TC/include" .build/FastTangleData586.c -o .build/FastTangleData586.o
fi

clang -O2 -shared -fPIC -L"$TC/lib/lean" -lleanshared \
  .build/FastTangleExec.o .build/FastTangleData586.o \
  -o .build/libfast_tangle.dylib

if [[ ! -f .build/K3SynthDict74.olean || K3SynthExec.lean -nt .build/K3SynthExec.olean || K3SynthDict74.lean -nt .build/K3SynthDict74.olean ]]; then
  echo "=== [3/7] K3SynthExec.lean + K3SynthDict74.lean (seedK3 deductive synthesis) ==="
  LEAN_PATH="$FDIR/.build:$BASE/.build" "$TC/bin/lean" -R "$FDIR" \
    -o .build/K3SynthExec.olean -i .build/K3SynthExec.ilean -c .build/K3SynthExec.c K3SynthExec.lean
  clang -O2 -fPIC -c -I"$TC/include" .build/K3SynthExec.c -o .build/K3SynthExec.o
  clang -O2 -shared -fPIC -L"$TC/lib/lean" -lleanshared \
    "$BASE/.build/SingleRuleK3.o" .build/FastTangleExec.o .build/FastTangleData586.o .build/K3SynthExec.o \
    -o .build/libk3_synth.dylib
  LEAN_PATH="$FDIR/.build:$BASE/.build" "$TC/bin/lean" -R "$FDIR" \
    --load-dynlib=.build/libk3_synth.dylib \
    -o .build/K3SynthDict74.olean -i .build/K3SynthDict74.ilean K3SynthDict74.lean
fi

echo "=== [4/7] 12 Parallel Consolidated Shards FastTangleCertShard00..11.lean ==="
pids=()
for f in FastTangleCertShard*.lean; do
  s="${f%.lean}"
  (
    LEAN_PATH="$FDIR/.build" "$TC/bin/lean" -R "$FDIR" \
      --load-dynlib=.build/libfast_tangle.dylib \
      -o ".build/${s}.olean" -i ".build/${s}.ilean" "$f"
  ) &
  pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done

echo "=== [5/7] FastTangleCerts586.lean ==="
LEAN_PATH="$FDIR/.build" "$TC/bin/lean" -R "$FDIR" \
  --load-dynlib=.build/libfast_tangle.dylib \
  -o .build/FastTangleCerts586.olean -i .build/FastTangleCerts586.ilean FastTangleCerts586.lean

echo "=== [6/7] FastTangleBridge.lean ==="
LEAN_PATH="$LP" "$TC/bin/lean" -R "$FDIR" \
  -o .build/FastTangleBridge.olean -i .build/FastTangleBridge.ilean FastTangleBridge.lean

echo "=== [7/7] FastTangleRegistry586.lean ==="
LEAN_PATH="$LP" "$TC/bin/lean" -R "$FDIR" \
  -o .build/FastTangleRegistry586.olean -i .build/FastTangleRegistry586.ilean FastTangleRegistry586.lean

python3 -c "import time; print(f'=== FAST586 + K3SYNTH COMPLETE IN {time.time() - $t0:.2f}s ===')"
