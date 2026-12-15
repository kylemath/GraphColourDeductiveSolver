#!/usr/bin/env python3
"""
One-Command Reproducible Builder for the Strictly 583-Configuration Four-Color Theorem (`Main583.lean`).

Builds all local Lean 4 modules inside
`NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean583/`
in exact topological dependency order (with `lean584/.build`, `lean585/.build`, and
`route1_586_kernel/.build` READ-ONLY behind `lean583/.build` on `LEAN_PATH`, `nice -n 5`,
and `<= 6` workers) and finishes by executing `run_583_kernel_audit.py` (all 6/6 zero-trust
kernel audit gates).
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

LEAN583_DIR = Path(__file__).resolve().parent
SUB584_DIR = LEAN583_DIR.parent
LEAN584_DIR = SUB584_DIR / "lean584"
ROUTE2_DIR = SUB584_DIR.parent
LEAN585_DIR = ROUTE2_DIR / "lean585"
REPO_ROOT = ROUTE2_DIR.parents[2]
ROUTE1_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route1_586_kernel"

BUILD_DIR = LEAN583_DIR / ".build"
LEAN584_BUILD_DIR = LEAN584_DIR / ".build"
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


def parse_local_583_imports(src: Path) -> list[str]:
    text = src.read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    imps: list[str] = []
    for m in re.finditer(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", text):
        for tok in m.group(1).split():
            if (LEAN583_DIR / f"{tok}.lean").is_file():
                imps.append(tok)
    return imps


def is_fresh(mod: str) -> bool:
    src = LEAN583_DIR / f"{mod}.lean"
    ol = BUILD_DIR / f"{mod}.olean"
    if not src.is_file() or not ol.is_file():
        return False
    ol_m = ol.stat().st_mtime
    if src.stat().st_mtime > ol_m:
        return False
    for dep in parse_local_583_imports(src):
        dep_ol = BUILD_DIR / f"{dep}.olean"
        if not dep_ol.is_file() or dep_ol.stat().st_mtime > ol_m:
            return False
    return True


def _get_rss_mb(pid: int) -> float:
    try:
        out = subprocess.check_output(["ps", "-o", "rss=", "-p", str(pid)], text=True).strip()
        return int(out) / 1024.0 if out else 0.0
    except Exception:
        return 0.0


def compile_mod(
    lean_bin: Path,
    lean_path: str,
    mod: str,
    nice_lvl: int,
    force: bool,
    max_rss_mb: float = 18000.0,
    timeout_s: float = 360.0,
) -> tuple[str, float, bool]:
    src = LEAN583_DIR / f"{mod}.lean"
    if not src.is_file():
        raise FileNotFoundError(f"Missing Lean source: {src}")
    if not force and is_fresh(mod):
        return mod, 0.0, True
    ol = BUILD_DIR / f"{mod}.olean"
    t0 = time.monotonic()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    cmd = ["nice", "-n", str(nice_lvl), str(lean_bin), "-R", str(LEAN583_DIR), "-o", str(ol), str(src)]
    proc = subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    peak_rss = 0.0
    try:
        while proc.poll() is None:
            dt_now = time.monotonic() - t0
            rss = _get_rss_mb(proc.pid)
            if rss > peak_rss:
                peak_rss = rss
            if rss > max_rss_mb:
                proc.kill()
                proc.wait()
                raise RuntimeError(f"MEMORY GUARD KILLED {mod} at {rss:.0f} MB RSS > {max_rss_mb:.0f} MB ({dt_now:.1f}s)")
            if dt_now > timeout_s:
                proc.kill()
                proc.wait()
                raise RuntimeError(f"TIMEOUT KILLED {mod} after {dt_now:.1f}s > {timeout_s:.0f}s (peak_rss={peak_rss:.0f} MB)")
            time.sleep(1.0)
        stdout, stderr = proc.communicate()
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
    dt = time.monotonic() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"FAIL compiling {mod} ({dt:.2f}s, peak_rss={peak_rss:.0f} MB):\n{stdout}\n{stderr}")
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
    eff_workers = 1 if (workers <= 1 or len(mods) <= 1) else workers
    per_worker_rss = min(36000.0, 36000.0 / float(eff_workers))
    if eff_workers == 1:
        for mod in mods:
            _, dt, skip = compile_mod(lean_bin, lean_path, mod, nice_lvl, force, max_rss_mb=per_worker_rss)
            if skip:
                cached += 1
            else:
                built += 1
                print(f"  [built] {mod}.olean ({dt:.2f}s)", flush=True)
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=eff_workers) as ex:
            futs = [ex.submit(compile_mod, lean_bin, lean_path, m, nice_lvl, force, per_worker_rss) for m in mods]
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
    ap = argparse.ArgumentParser(description="Builder for the strictly-583 4CT Lean 4 proof.")
    ap.add_argument("--workers", type=int, default=6, help="Parallel Lean workers (hard-capped at 6)")
    ap.add_argument("--nice", type=int, default=5, help="POSIX nice level (default 5)")
    ap.add_argument("--force", action="store_true", help="Force full recompile of all lean583 modules")
    ap.add_argument("--skip-shards", action="store_true", help="Build spine & soundness up to Stage 3a only (smoke test)")
    ap.add_argument("--skip-audit", action="store_true", help="Skip run_583_kernel_audit.py")
    args = ap.parse_args()

    workers = min(max(1, args.workers), 6)
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    if not (LEAN583_DIR / "Main583.lean").is_file():
        subprocess.run(["nice", "-n", str(args.nice), sys.executable, str(LEAN583_DIR / "gen_lean583.py")], check=True)

    lean_bin = find_lean_bin()
    lp_base = bi.ensure_dirs_and_mathlib()
    lean_path_full = f"{BUILD_DIR}:{LEAN584_BUILD_DIR}:{LEAN585_BUILD_DIR}:{ROUTE1_BUILD_DIR}:{lp_base}"
    lean_path_init = ":".join([
        str(BUILD_DIR),
        str(LEAN584_BUILD_DIR),
        str(LEAN585_BUILD_DIR),
        str(ROUTE1_BUILD_DIR),
        str(REPO_ROOT / "FourColor" / "Tangles" / ".build"),
        str(REPO_ROOT / "FourColor" / "Discharging" / ".build"),
        str(REPO_ROOT / "FourColor" / "Immersion" / ".build"),
        str(REPO_ROOT / "FourColor" / ".build"),
    ])

    d07_shards = [f"SignedH9Deg07_583_{j}" for j in range(32)]
    d08_shards = [f"SignedH9Deg08_583_{j}" for j in range(32)]
    d09_shards = [f"SignedH9Deg09_583_{j}" for j in range(16)]
    d10_shards = [f"SignedH9Deg10_583_{j}" for j in range(16)]
    d11_shards = [f"SignedH9Deg11_583_{j}" for j in range(8)]
    d12_shards = [f"SignedH9Deg12_583_{j}" for j in range(4)]

    waves: list[tuple[str, list[str], int, str]] = [
        ("Stage 1a: Active583Data + PureCerts583_09/15 + Rules319Data",
         ["Active583Data", "PureCerts583_09", "PureCerts583_15", "Rules319Data"], min(4, workers), lean_path_init),
        ("Stage 1b: PureCerts583_633 + KarpPure319",
         ["PureCerts583_633", "KarpPure319"], min(2, workers), lean_path_init),
        ("Stage 2a: FastTangleCerts583 + SignedH9CoreSoundness583",
         ["FastTangleCerts583", "SignedH9CoreSoundness583"], min(2, workers), lean_path_init),
        ("Stage 2b: FastTangleRegistry583", ["FastTangleRegistry583"], 1, lean_path_full),
        ("Stage 2c: VerifiedRotPure583", ["VerifiedRotPure583"], 1, lean_path_full),
        ("Stage 2d: VerifiedRot583", ["VerifiedRot583"], 1, lean_path_full),
        ("Stage 3a: Bases (D07..12) + Single-File D13..14 + DegWrappers583 + Soundness583",
         [
             "SignedH9Deg07_583Base",
             "SignedH9Deg08_583Base",
             "SignedH9Deg09_583Base",
             "SignedH9Deg10_583Base",
             "SignedH9Deg11_583Base",
             "SignedH9Deg12_583Base",
             "SignedH9Deg13_583",
             "SignedH9Deg14_583",
             "SignedH9DegWrappers583",
             "SignedH9DPSoundness583",
         ], workers, lean_path_full),
    ]
    if not args.skip_shards:
        waves += [
            ("Stage 3b0: subshards (Deg10_4a..4d + Deg12_0a..0b)",
             ["SignedH9Deg10_583_4a", "SignedH9Deg10_583_4b", "SignedH9Deg10_583_4c", "SignedH9Deg10_583_4d",
              "SignedH9Deg12_583_0a", "SignedH9Deg12_583_0b"],
             min(2, workers), lean_path_init),
            ("Stage 3b: SignedH9Deg07..12_583 shards (108 shards)",
             d07_shards + d08_shards + d09_shards + d10_shards + d11_shards + d12_shards, workers, lean_path_init),
            ("Stage 3c: SignedH9Deg07..12_583 masters",
             ["SignedH9Deg07_583", "SignedH9Deg08_583", "SignedH9Deg09_583",
              "SignedH9Deg10_583", "SignedH9Deg11_583", "SignedH9Deg12_583"],
             min(6, workers), lean_path_init),
            ("Stage 4a: UnconditionalFourColor583", ["UnconditionalFourColor583"], 1, lean_path_full),
            ("Stage 4b: Main583", ["Main583"], 1, lean_path_full),
        ]

    built_so_far: set[str] = set()
    all_mods: list[str] = []
    for label, mods, _, _ in waves:
        for mod in mods:
            all_mods.append(mod)
            for dep in parse_local_583_imports(LEAN583_DIR / f"{mod}.lean"):
                assert dep in built_so_far, f"Topological ordering error in {label}: {mod} imports {dep}"
        built_so_far.update(mods)

    print(f"=== Building Strictly-583 Four-Color Theorem ({len(all_mods)} local modules, workers={workers}, nice={args.nice}, force={args.force}) ===", flush=True)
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
        print("\n=== Stage 5: Running 6-Gate Zero-Trust Kernel Audit (`run_583_kernel_audit.py`) ===", flush=True)
        subprocess.run(["nice", "-n", str(args.nice), sys.executable, str(LEAN583_DIR / "run_583_kernel_audit.py")], check=True)


if __name__ == "__main__":
    main()
