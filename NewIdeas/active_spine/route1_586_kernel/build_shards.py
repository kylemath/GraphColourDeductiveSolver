#!/usr/bin/env python3
"""Clean parallel shard builder (strictly <= 4 nice workers) for SignedH9Deg{d} certificates."""

from __future__ import annotations
import argparse
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
REPO_ROOT = OUT_DIR.parent.parent.parent
LEAN = "/Users/kylemathewson/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean"
LEAN_PATH = (
    f"{REPO_ROOT}/FourColor/Discharging/.build:"
    f"{REPO_ROOT}/FourColor/Immersion/.build:"
    f"{OUT_DIR}/.build"
)


def build_one(mod_name: str, env: dict) -> tuple[str, float, str]:
    src = OUT_DIR / f"{mod_name}.lean"
    out = OUT_DIR / ".build" / f"{mod_name}.olean"
    t0 = time.time()
    r = subprocess.run(
        ["nice", "-n", "10", LEAN, "-o", str(out), str(src)],
        env=env,
        text=True,
        capture_output=True,
    )
    dt = time.time() - t0
    if r.returncode != 0:
        raise RuntimeError(f"FAILED {mod_name} ({dt:.2f}s):\n{r.stdout}\n{r.stderr}")
    return mod_name, dt, (r.stdout + r.stderr).strip()


def build_degree(d: int, workers: int, skip_base: bool = False) -> None:
    env = os.environ.copy()
    env["LEAN_PATH"] = LEAN_PATH
    t_deg = time.time()

    base = f"SignedH9Deg{d:02d}Base"
    dt_base = 0.0
    if skip_base and (OUT_DIR / ".build" / f"{base}.olean").exists():
        print(f"[d={d:2d}] {base}: SKIPPED (already built)", flush=True)
    else:
        _, dt_base, out_base = build_one(base, env)
        print(f"[d={d:2d}] {base}: OK in {dt_base:.2f}s", flush=True)
        if out_base:
            print(out_base, flush=True)

    # Discover shard files SignedH9Deg{d:02d}_{j}.lean
    shards = sorted(
        [p.stem for p in OUT_DIR.glob(f"SignedH9Deg{d:02d}_*.lean")],
        key=lambda s: int(s.rsplit("_", 1)[1]),
    )
    print(f"[d={d:2d}] Building {len(shards)} shards with {workers} nice workers...", flush=True)
    shard_times = {}
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(build_one, sh, env): sh for sh in shards}
        for fut in as_completed(futs):
            sh, dt, msg = fut.result()
            shard_times[sh] = dt
            print(f"[d={d:2d}]   {sh}: OK in {dt:.2f}s" + (f" | {msg}" if msg else ""), flush=True)

    master = f"SignedH9Deg{d:02d}"
    _, dt_master, out_master = build_one(master, env)
    tot_wall = time.time() - t_deg
    tot_cpu = dt_base + sum(shard_times.values()) + dt_master
    print(
        f"[d={d:2d}] {master}: OK in {dt_master:.2f}s | "
        f"wall={tot_wall:.2f}s sum_shards={sum(shard_times.values()):.2f}s "
        f"max_shard={max(shard_times.values()):.2f}s total_cpu={tot_cpu:.2f}s",
        flush=True,
    )
    if out_master:
        print(out_master, flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("degs", type=int, nargs="+")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--skip-base", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.workers <= 16, "workers must be in 1..16"
    for d in args.degs:
        build_degree(d, args.workers, skip_base=args.skip_base)


if __name__ == "__main__":
    main()
