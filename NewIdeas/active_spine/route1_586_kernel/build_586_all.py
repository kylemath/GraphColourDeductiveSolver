#!/usr/bin/env python3
"""
One-Command Reproducible Builder for the Strictly 586-Configuration Four-Color Theorem (`Main586.lean`).

Builds all 199 local Lean 4 modules inside `NewIdeas/active_spine/route1_586_kernel/` in exact
topological dependency order (skipping up-to-date `.olean`s by source & dependency mtime unless
`--force` is specified) and finishes by executing `run_586_kernel_audit.py` (all 6/6 zero-trust
kernel gates).

Stages:
  Stage 1: `Rules281Data` -> `SignedH9DP586` -> `KarpPure281` -> `SignedH9CoreSoundness586`
  Stage 2: `PureCerts586_00..31` -> `FastTangleCerts586` -> `FastTangleRegistry586`
           -> `VerifiedRotPure586` -> `VerifiedRot586`
  Stage 3: `SignedH9Deg05..14` (Bases + standalone -> 140 shards -> 6 degree masters)
  Stage 4: `SignedH9DPSoundness586` -> `UnconditionalFourColor586` -> `Main586`
  Stage 5: `run_586_kernel_audit.py` (6/6 zero-trust kernel audit gates)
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
BUILD_DIR = SCRIPT_DIR / ".build"
sys.path.insert(0, str(REPO_ROOT / "referee_kit"))
import build_incremental as bi  # noqa: E402


def find_lean_bin() -> Path:
    tc_slug = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---")
    tc = Path(os.environ.get("LEAN_TOOLCHAIN_DIR", str(Path.home() / ".elan" / "toolchains" / tc_slug)))
    lean = tc / "bin" / "lean"
    if not lean.is_file():
        sys.exit(f"FAIL: Lean binary not found at {lean}")
    return lean


def parse_local_imports(src: Path) -> list[str]:
    text = src.read_text(encoding="utf-8")
    # Strip block and line comments for accurate import parsing
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    imps: list[str] = []
    for m in re.finditer(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", text):
        for tok in m.group(1).split():
            if (SCRIPT_DIR / f"{tok}.lean").is_file():
                imps.append(tok)
    return imps


def is_fresh(mod: str) -> bool:
    src = SCRIPT_DIR / f"{mod}.lean"
    ol = BUILD_DIR / f"{mod}.olean"
    if not src.is_file() or not ol.is_file():
        return False
    ol_m = ol.stat().st_mtime
    if src.stat().st_mtime > ol_m:
        return False
    for dep in parse_local_imports(src):
        dep_ol = BUILD_DIR / f"{dep}.olean"
        if not dep_ol.is_file() or dep_ol.stat().st_mtime > ol_m:
            return False
    return True


def compile_mod(lean_bin: Path, lean_path: str, mod: str, nice_lvl: int, force: bool) -> tuple[str, float, bool]:
    src = SCRIPT_DIR / f"{mod}.lean"
    if not src.is_file():
        raise FileNotFoundError(f"Missing Lean source: {src}")
    if not force and is_fresh(mod):
        return mod, 0.0, True
    ol = BUILD_DIR / f"{mod}.olean"
    t0 = time.monotonic()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    cmd = ["nice", "-n", str(nice_lvl), str(lean_bin), "-R", str(SCRIPT_DIR), "-o", str(ol), str(src)]
    res = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    if res.returncode != 0:
        raise RuntimeError(f"FAIL compiling {mod} ({dt:.2f}s):\n{res.stdout}\n{res.stderr}")
    return mod, dt, False


def run_wave(
    label: str,
    mods: list[str],
    lean_bin: Path,
    lean_path: str,
    workers: int,
    nice_lvl: int,
    force: bool,
) -> tuple[int, int, float]:
    t0 = time.monotonic()
    built = 0
    cached = 0
    if workers <= 1 or len(mods) <= 1:
        for mod in mods:
            _, dt, skip = compile_mod(lean_bin, lean_path, mod, nice_lvl, force)
            if skip:
                cached += 1
            else:
                built += 1
                print(f"  [built] {mod}.olean ({dt:.2f}s)", flush=True)
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(compile_mod, lean_bin, lean_path, m, nice_lvl, force) for m in mods]
            for fut in concurrent.futures.as_completed(futs):
                mod, dt, skip = fut.result()
                if skip:
                    cached += 1
                else:
                    built += 1
                    print(f"  [built] {mod}.olean ({dt:.2f}s) [{built + cached}/{len(mods)}]", flush=True)
    wall = time.monotonic() - t0
    print(f"[{label}] done: {len(mods)} modules (built={built}, cached={cached}, wall={wall:.2f}s)", flush=True)
    return built, cached, wall


def collect_deg_modules() -> tuple[list[str], list[str], list[str]]:
    bases_and_standalone: list[str] = []
    shards: list[str] = []
    masters: list[str] = []
    for d in range(5, 15):
        tag = f"SignedH9Deg{d:02d}"
        base = f"{tag}Base"
        if (SCRIPT_DIR / f"{base}.lean").is_file():
            bases_and_standalone.append(base)
            d_shards = sorted(
                (p.stem for p in SCRIPT_DIR.glob(f"{tag}_*.lean") if re.match(rf"^{tag}_\d+$", p.stem)),
                key=lambda s: int(s.split("_")[1]),
            )
            shards.extend(d_shards)
            masters.append(tag)
        else:
            bases_and_standalone.append(tag)
    return bases_and_standalone, shards, masters


def main() -> None:
    ap = argparse.ArgumentParser(description="Incremental/full builder for the 586-config 4CT Lean 4 proof.")
    ap.add_argument("--workers", type=int, default=min(6, os.cpu_count() or 4), help="Parallel Lean workers (default <= 6)")
    ap.add_argument("--nice", type=int, default=5, help="POSIX nice level for Lean workers (default 5)")
    ap.add_argument("--force", action="store_true", help="Force full recompile of all 199 modules")
    ap.add_argument("--skip-audit", action="store_true", help="Skip Stage 5 (run_586_kernel_audit.py)")
    args = ap.parse_args()

    workers = max(1, args.workers)
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    lean_bin = find_lean_bin()
    lp_base = bi.ensure_dirs_and_mathlib()
    lean_path = f"{BUILD_DIR}:{lp_base}"

    # Verify all 32 PureCerts586 shards exist (generate if absent)
    pure_shards = [f"PureCerts586_{i:02d}" for i in range(32)]
    if any(not (SCRIPT_DIR / f"{m}.lean").is_file() for m in pure_shards):
        subprocess.run([sys.executable, str(SCRIPT_DIR / "gen_pure_certs_586.py")], check=True)

    bases_and_standalone, deg_shards, deg_masters = collect_deg_modules()

    all_planned = (
        ["Rules281Data", "SignedH9DP586", "KarpPure281", "SignedH9CoreSoundness586"]
        + pure_shards
        + ["FastTangleCerts586", "FastTangleRegistry586", "VerifiedRotPure586", "VerifiedRot586"]
        + bases_and_standalone
        + deg_shards
        + deg_masters
        + ["SignedH9DPSoundness586", "UnconditionalFourColor586", "Main586"]
    )
    print(f"=== Building Strictly-586 Four-Color Theorem ({len(all_planned)} local modules, workers={workers}, force={args.force}) ===", flush=True)
    t_total0 = time.monotonic()
    tot_built = 0
    tot_cached = 0

    waves: list[tuple[str, list[str], int]] = [
        # Stage 1: Core signed discharging engine & Init-only soundness
        ("Stage 1a: Rules281Data", ["Rules281Data"], 1),
        ("Stage 1b: SignedH9DP586", ["SignedH9DP586"], 1),
        ("Stage 1c: KarpPure281", ["KarpPure281"], 1),
        ("Stage 1d: SignedH9CoreSoundness586", ["SignedH9CoreSoundness586"], 1),
        # Stage 2: Strictly 586-only reducibility & rotation registry (227 D + 359 C)
        ("Stage 2a: PureCerts586_00..31", pure_shards, workers),
        ("Stage 2b: FastTangleCerts586", ["FastTangleCerts586"], 1),
        ("Stage 2c: FastTangleRegistry586", ["FastTangleRegistry586"], 1),
        ("Stage 2d: VerifiedRotPure586", ["VerifiedRotPure586"], 1),
        ("Stage 2e: VerifiedRot586", ["VerifiedRot586"], 1),
        # Stage 3: All 10/10 signed Circular FST DP degree certificates (d = 5..14)
        ("Stage 3a: Degree Bases + Standalone (d=5,6,13,14)", bases_and_standalone, workers),
        ("Stage 3b: Degree Shards (d=7..12)", deg_shards, workers),
        ("Stage 3c: Degree Masters (d=7..12)", deg_masters, workers),
        # Stage 4: End-to-end 4CT soundness & Euler-gate export
        ("Stage 4a: SignedH9DPSoundness586", ["SignedH9DPSoundness586"], 1),
        ("Stage 4b: UnconditionalFourColor586", ["UnconditionalFourColor586"], 1),
        ("Stage 4c: Main586", ["Main586"], 1),
    ]

    # Static topological order check: every local import must belong to a strictly earlier wave
    built_so_far: set[str] = set()
    for label, mods, _ in waves:
        for mod in mods:
            for dep in parse_local_imports(SCRIPT_DIR / f"{mod}.lean"):
                assert dep in built_so_far, f"Topological ordering error in {label}: {mod} imports {dep}"
        built_so_far.update(mods)

    for label, mods, w in waves:
        b, c, _ = run_wave(label, mods, lean_bin, lean_path, w, args.nice, args.force)
        tot_built += b
        tot_cached += c

    dt_build = time.monotonic() - t_total0
    print(f"\n=== Build Complete: {tot_built + tot_cached} modules (built={tot_built}, cached={tot_cached}, wall={dt_build:.2f}s) ===", flush=True)

    if not args.skip_audit:
        print("\n=== Stage 5: Running 6-Gate Zero-Trust Kernel Audit (`run_586_kernel_audit.py`) ===", flush=True)
        subprocess.run([sys.executable, str(SCRIPT_DIR / "run_586_kernel_audit.py")], check=True)


if __name__ == "__main__":
    main()
