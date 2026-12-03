#!/usr/bin/env python3
"""
Generate & compile strictly 586-only pure-kernel reducibility certificate shards
(`PureCerts586_00.lean` .. `PureCerts586_31.lean`) inside `route1_586_kernel/`.

Reads `FourColor/Tangles/PureCerts00..31.lean`, filters out the 47 dropped config IDs
(`!Route1Proto586.isActive586 cid`), verifies exact 586-element active coverage, and
optionally compiles all 32 shards in parallel with `nice -n 5` and bounded workers (<= 6).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import subprocess
import sys
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
TANGLES_DIR = REPO_ROOT / "FourColor" / "Tangles"
BUILD_DIR = SCRIPT_DIR / ".build"

DROPPED_47 = frozenset([
    19, 77, 93, 107, 114, 161, 166, 182, 197, 208, 210, 214, 225, 226, 238,
    265, 266, 278, 281, 298, 302, 305, 316, 317, 350, 366, 374, 378, 436, 440,
    471, 485, 487, 505, 513, 515, 516, 530, 534, 545, 547, 552, 593, 608, 619,
    620, 630,
])
ACTIVE_586 = frozenset(range(633)) - DROPPED_47


def extract_batches(src: str) -> list[list[int]]:
    batches: list[list[int]] = []
    for m in re.finditer(r"private\s+theorem\s+sub_\d+_\d+\s*:\s*checkIds\s*\[([^\]]*)\]\s*=\s*true", src):
        raw = m.group(1).strip()
        ids = [int(tok.strip()) for tok in raw.split(",") if tok.strip()]
        batches.append(ids)
    return batches


def fold_check_ids_append(names: list[str]) -> str:
    assert names, "Empty shard not supported"
    if len(names) == 1:
        return names[0]
    expr = f"({names[0]})"
    for nm in names[1:]:
        expr = f"checkIds_append ({expr}) {nm}"
    # Clean outer parens on single-step
    if expr.startswith("checkIds_append ((") and expr.count("checkIds_append") == 1:
        expr = f"checkIds_append {names[0]} {names[1]}"
    return expr


def render_shard(idx: int, batches: list[list[int]]) -> str:
    tag = f"{idx:02d}"
    n_cfgs = sum(len(b) for b in batches)
    list_expr = " ++ ".join("[" + ", ".join(str(x) for x in b) + "]" for b in batches)
    lines = [
        "import FastTangleData633",
        "",
        f"/-! # PureCerts586_{tag} ({n_cfgs} active-586 configs, RAM-isolated `SingleRuleK3.K3Prog` + Kempe) -/",
        "",
        "namespace PureCerts586",
        "open FastTangleData633",
        "",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        f"def shardIds586_{tag} : List Nat := {list_expr}",
        "",
    ]
    sub_names: list[str] = []
    for k, b in enumerate(batches):
        nm = f"sub586_{tag}_{k}"
        sub_names.append(nm)
        b_str = "[" + ", ".join(str(x) for x in b) + "]"
        lines.append(f"private theorem {nm} : checkIds {b_str} = true := by decide +kernel")
    lines.append("")
    if len(sub_names) == 1:
        proof = sub_names[0]
    else:
        expr = sub_names[0]
        for nm in sub_names[1:]:
            expr = f"checkIds_append ({expr}) {nm}"
        proof = expr
    lines.append(f"theorem shard586_{tag}_ok : checkIds shardIds586_{tag} = true :=")
    lines.append(f"  {proof}")
    lines.append("")
    lines.append("end PureCerts586")
    lines.append("")
    return "\n".join(lines)


def generate_all() -> list[Path]:
    assert len(DROPPED_47) == 47
    assert len(ACTIVE_586) == 586
    seen_all: list[int] = []
    dropped_seen: list[int] = []
    paths: list[Path] = []
    for idx in range(32):
        src_path = TANGLES_DIR / f"PureCerts{idx:02d}.lean"
        assert src_path.is_file(), f"Missing {src_path}"
        orig_batches = extract_batches(src_path.read_text(encoding="utf-8"))
        assert orig_batches, f"No batches parsed from {src_path}"
        filt_batches: list[list[int]] = []
        for b in orig_batches:
            kept = [cid for cid in b if cid not in DROPPED_47]
            rem = [cid for cid in b if cid in DROPPED_47]
            dropped_seen.extend(rem)
            if kept:
                filt_batches.append(kept)
                seen_all.extend(kept)
        assert filt_batches, f"Shard {idx:02d} became empty after filtering!"
        out_path = SCRIPT_DIR / f"PureCerts586_{idx:02d}.lean"
        content = render_shard(idx, filt_batches)
        if not out_path.is_file() or out_path.read_text(encoding="utf-8") != content:
            out_path.write_text(content, encoding="utf-8")
        paths.append(out_path)

    assert len(seen_all) == 586, f"Expected 586 kept IDs, got {len(seen_all)}"
    assert len(set(seen_all)) == 586, "Duplicate kept IDs!"
    assert set(seen_all) == ACTIVE_586, f"Mismatch vs ACTIVE_586: {set(seen_all) ^ ACTIVE_586}"
    assert set(dropped_seen) == DROPPED_47 and len(dropped_seen) == 47, "Dropped ID mismatch!"
    print(f"[gen] Generated 32 shards (`PureCerts586_00..31.lean`): 586 active configs kept, 47 dropped configs removed.")
    return paths


def compile_shard(lean_bin: Path, lean_path: str, src_path: Path, force: bool) -> tuple[str, float, bool]:
    mod = src_path.stem
    olean = BUILD_DIR / f"{mod}.olean"
    if not force and olean.is_file() and olean.stat().st_mtime >= src_path.stat().st_mtime:
        return mod, 0.0, True
    t0 = time.monotonic()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    cmd = ["nice", "-n", "5", str(lean_bin), "-R", str(SCRIPT_DIR), "-o", str(olean), str(src_path)]
    res = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    if res.returncode != 0:
        raise RuntimeError(f"Failed compiling {mod} ({dt:.1f}s):\n{res.stdout}\n{res.stderr}")
    return mod, dt, False


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", action="store_true", help="Compile all 32 PureCerts586 shards")
    ap.add_argument("--workers", type=int, default=6, help="Max parallel workers (capped at 6)")
    ap.add_argument("--force", action="store_true", help="Force recompile even if .olean is fresh")
    args = ap.parse_args()

    workers = min(max(1, args.workers), 6)
    paths = generate_all()
    if not args.build:
        return

    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    tc_slug = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---")
    tc = Path(os.environ.get("LEAN_TOOLCHAIN_DIR", str(Path.home() / ".elan" / "toolchains" / tc_slug)))
    lean_bin = tc / "bin" / "lean"
    assert lean_bin.is_file(), f"Missing lean binary: {lean_bin}"

    # Pure Init-only LEAN_PATH for FastTangleData633 (avoids loading Mathlib in each shard!)
    lean_path = ":".join([
        str(BUILD_DIR),
        str(REPO_ROOT / "FourColor" / "Tangles" / ".build"),
        str(REPO_ROOT / "FourColor" / "Discharging" / ".build"),
        str(REPO_ROOT / "FourColor" / ".build"),
    ])

    print(f"[build] Compiling 32 `PureCerts586_*` shards with nice -n 5, max_workers={workers} ...")
    t_wall0 = time.monotonic()
    total_cpu = 0.0
    built = 0
    skipped = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(compile_shard, lean_bin, lean_path, p, args.force) for p in paths]
        for fut in concurrent.futures.as_completed(futs):
            mod, dt, was_skip = fut.result()
            total_cpu += dt
            if was_skip:
                skipped += 1
            else:
                built += 1
                print(f"  [ok] {mod}.olean ({dt:.1f}s) [{built + skipped}/32]", flush=True)
    wall = time.monotonic() - t_wall0
    print(f"[done] 32/32 PureCerts586 shards ready (built={built}, cached={skipped}, wall={wall:.1f}s, sum_time={total_cpu:.1f}s).")


if __name__ == "__main__":
    main()
