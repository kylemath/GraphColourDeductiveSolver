#!/usr/bin/env python3
"""
One-Command Reproducible Builder for the Strictly 584-Configuration Four-Color Theorem (`Main584.lean`).

Builds all 46 local Lean 4 modules inside
`NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/`
in exact topological dependency order (with `lean585/.build` and `route1_586_kernel/.build`
READ-ONLY behind `lean584/.build` on `LEAN_PATH`, `nice -n 5`, and `<= 6` workers) and finishes
by executing `run_584_kernel_audit.py` (all 6/6 zero-trust kernel audit gates).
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

LEAN584_DIR = Path(__file__).resolve().parent
SUB584_DIR = LEAN584_DIR.parent
ROUTE2_DIR = SUB584_DIR.parent
LEAN585_DIR = ROUTE2_DIR / "lean585"
REPO_ROOT = ROUTE2_DIR.parents[2]
ROUTE1_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route1_586_kernel"
BUILD_DIR = LEAN584_DIR / ".build"
LEAN585_BUILD_DIR = LEAN585_DIR / ".build"
ROUTE1_BUILD_DIR = ROUTE1_DIR / ".build"

sys.path.insert(0, str(REPO_ROOT / "referee_kit"))
import build_incremental as bi  # noqa: E402


def find_lean_bin() -> Path:
    tc_slug = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---")
    tc = Path(os.environ.get("LEAN_TOOLCHAIN_DIR", str(Path.home() / ".elan" / "toolchains" / tc_slug)))
    lean = tc / "bin" / "lean"
    if not lean.is_file():
        sys.exit(f"FAIL: Lean binary not found at {lean}")
    return lean


def parse_local_584_imports(src: Path) -> list[str]:
    text = src.read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    imps: list[str] = []
    for m in re.finditer(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", text):
        for tok in m.group(1).split():
            if (LEAN584_DIR / f"{tok}.lean").is_file():
                imps.append(tok)
    return imps


def is_fresh(mod: str) -> bool:
    src = LEAN584_DIR / f"{mod}.lean"
    ol = BUILD_DIR / f"{mod}.olean"
    if not src.is_file() or not ol.is_file():
        return False
    ol_m = ol.stat().st_mtime
    if src.stat().st_mtime > ol_m:
        return False
    for dep in parse_local_584_imports(src):
        dep_ol = BUILD_DIR / f"{dep}.olean"
        if not dep_ol.is_file() or dep_ol.stat().st_mtime > ol_m:
            return False
    return True


def compile_mod(lean_bin: Path, lean_path: str, mod: str, nice_lvl: int, force: bool) -> tuple[str, float, bool]:
    src = LEAN584_DIR / f"{mod}.lean"
    if not src.is_file():
        raise FileNotFoundError(f"Missing Lean source: {src}")
    if not force and is_fresh(mod):
        return mod, 0.0, True
    ol = BUILD_DIR / f"{mod}.olean"
    t0 = time.monotonic()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    cmd = ["nice", "-n", str(nice_lvl), str(lean_bin), "-R", str(LEAN584_DIR), "-o", str(ol), str(src)]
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


def main() -> None:
    ap = argparse.ArgumentParser(description="Builder for the strictly-584 4CT Lean 4 proof.")
    ap.add_argument("--workers", type=int, default=6, help="Parallel Lean workers (hard-capped at 6)")
    ap.add_argument("--nice", type=int, default=5, help="POSIX nice level (default 5)")
    ap.add_argument("--force", action="store_true", help="Force full recompile of all lean584 modules")
    ap.add_argument("--skip-shards", action="store_true", help="Build spine & soundness up to Stage 3a only (smoke test)")
    ap.add_argument("--skip-audit", action="store_true", help="Skip run_584_kernel_audit.py")
    args = ap.parse_args()

    workers = min(max(1, args.workers), 6)
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    if not (LEAN584_DIR / "Main584.lean").is_file():
        subprocess.run(["nice", "-n", str(args.nice), sys.executable, str(LEAN584_DIR / "gen_lean584.py")], check=True)

    lean_bin = find_lean_bin()
    lp_base = bi.ensure_dirs_and_mathlib()
    lean_path_full = f"{BUILD_DIR}:{LEAN585_BUILD_DIR}:{ROUTE1_BUILD_DIR}:{lp_base}"
    # Fast Init-only LEAN_PATH for PureCerts584_03, Rules293Data, CoreSoundnessDeg7, & SignedH9Deg07_584 shards
    lean_path_init = ":".join([
        str(BUILD_DIR),
        str(LEAN585_BUILD_DIR),
        str(ROUTE1_BUILD_DIR),
        str(REPO_ROOT / "FourColor" / "Tangles" / ".build"),
        str(REPO_ROOT / "FourColor" / "Discharging" / ".build"),
        str(REPO_ROOT / "FourColor" / "Immersion" / ".build"),
        str(REPO_ROOT / "FourColor" / ".build"),
    ])

    d07_shards = [f"SignedH9Deg07_584_{j}" for j in range(32)]

    waves: list[tuple[str, list[str], int, str]] = [
        ("Stage 1: Active584Data + PureCerts584_03 + Rules293Data",
         ["Active584Data", "PureCerts584_03", "Rules293Data"], min(3, workers), lean_path_init),
        ("Stage 2a: FastTangleCerts584 + SignedH9CoreSoundness584Deg7",
         ["FastTangleCerts584", "SignedH9CoreSoundness584Deg7"], min(2, workers), lean_path_init),
        ("Stage 2b: FastTangleRegistry584", ["FastTangleRegistry584"], 1, lean_path_full),
        ("Stage 2c: VerifiedRotPure584", ["VerifiedRotPure584"], 1, lean_path_full),
        ("Stage 2d: VerifiedRot584", ["VerifiedRot584"], 1, lean_path_full),
        ("Stage 3a: SignedH9Deg07_584Base + DegWrappers584 + Soundness584",
         ["SignedH9Deg07_584Base", "SignedH9DegWrappers584", "SignedH9DPSoundness584"], min(3, workers), lean_path_full),
    ]
    if not args.skip_shards:
        waves += [
            ("Stage 3b: SignedH9Deg07_584_0..31 (32 shards)", d07_shards, workers, lean_path_init),
            ("Stage 3c: SignedH9Deg07_584 master", ["SignedH9Deg07_584"], 1, lean_path_init),
            ("Stage 4a: UnconditionalFourColor584", ["UnconditionalFourColor584"], 1, lean_path_full),
            ("Stage 4b: Main584", ["Main584"], 1, lean_path_full),
        ]

    built_so_far: set[str] = set()
    all_mods: list[str] = []
    for label, mods, _, _ in waves:
        for mod in mods:
            all_mods.append(mod)
            for dep in parse_local_584_imports(LEAN584_DIR / f"{mod}.lean"):
                assert dep in built_so_far, f"Topological ordering error in {label}: {mod} imports {dep}"
        built_so_far.update(mods)

    print(f"=== Building Strictly-584 Four-Color Theorem ({len(all_mods)} local modules, workers={workers}, nice={args.nice}, force={args.force}) ===", flush=True)
    t0 = time.monotonic()
    tot_built = 0
    tot_cached = 0
    for label, mods, w, lp in waves:
        b, c, _ = run_wave(label, mods, lean_bin, lp, w, args.nice, args.force)
        tot_built += b
        tot_cached += c

    dt = time.monotonic() - t0
    print(f"\n=== Build Complete: {tot_built + tot_cached} modules (built={tot_built}, cached={tot_cached}, wall={dt:.2f}s) ===", flush=True)

    if not args.skip_shards and not args.skip_audit:
        print("\n=== Stage 5: Running 6-Gate Zero-Trust Kernel Audit (`run_584_kernel_audit.py`) ===", flush=True)
        subprocess.run(["nice", "-n", str(args.nice), sys.executable, str(LEAN584_DIR / "run_584_kernel_audit.py")], check=True)


if __name__ == "__main__":
    main()
