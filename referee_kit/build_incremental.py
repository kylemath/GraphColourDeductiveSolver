#!/usr/bin/env python3
"""
Exact Incremental Lean 4 DAG Builder Across Layers 1–4
======================================================
1. Maps every repository `.lean` module across Layers 1–4 to its exact `.olean` target.
2. Purges stale `.olean`s for any deleted repository `.lean` module (preventing ghost imports).
3. Topologically sorts the live import cone of `UnconditionalFourColor` + `SkepticalAudit`
   and incrementally recompiles any module whose `.lean` source or upstream `.olean` changed,
   automatically rebuilding C objects / shared libraries needed by `native_decide` shards.
"""

from __future__ import annotations

import concurrent.futures
import glob
import os
import re
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TC = Path(os.environ.get("LEAN_TOOLCHAIN_DIR", os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3")))
MATHLIB_BUILD = Path(os.environ.get("MATHLIB_PLANEMAP_BUILD", os.path.expanduser("~/GraphColouringAssorted/mathlib4-planemap-build")))

L1_DIR = REPO_ROOT / "SimpleGraph"
L2_ROOT = REPO_ROOT / "SolvingFrameworkPlan/docs/working/StudioMathLean"
L2_DIR = L2_ROOT / "Mathlib/Combinatorics/SimpleGraph/PlaneMap"
L3_DC = REPO_ROOT / "backgroundMaterial/planemap-structural/longtable/reducibility/dcheck"
L3_ST = REPO_ROOT / "backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_ST123/lean"
L4_TM = REPO_ROOT / "GCOct26/metaproof_experiments/lean_tangle_metatheorem"
L4_SR = REPO_ROOT / "GCOct26/metaproof_experiments/single_rule_k3_compiler"

TDEPS = L4_TM / ".build_deps"
FBUILD = L4_SR / "fast_reg/.build"
DBUILD = L4_SR / "discharging/.build"
IBUILD = L4_SR / "immersion/.build"
BBUILD = L4_SR / ".build"
TBUILD = TDEPS / "tangle"


def strip_comments(src: str) -> str:
    out = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        if depth == 0 and not in_str and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if not in_str and src[i:i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if src[i] == '"' and (i == 0 or src[i - 1] != "\\"):
                in_str = not in_str
            out.append(" " if in_str else src[i])
        i += 1
    return "".join(out)


def ensure_dirs_and_mathlib() -> str:
    for d in [TDEPS / "dc", TBUILD, FBUILD, DBUILD, IBUILD, BBUILD]:
        d.mkdir(parents=True, exist_ok=True)

    if not (TDEPS / "Mathlib").exists():
        print("  [init] Cloning Mathlib oleans copy-on-write...")
        subprocess.run(["cp", "-c", "-R", str(MATHLIB_BUILD / ".lake/build/lib/lean/Mathlib"), str(TDEPS / "Mathlib")], check=True)

    # Mirror SimpleGraph/*.lean into TDEPS/.l1_src/Mathlib/Combinatorics/SimpleGraph when needed
    l1_stage = TDEPS / ".l1_src/Mathlib/Combinatorics/SimpleGraph"
    if l1_stage.is_symlink():
        l1_stage.unlink()
    l1_stage.mkdir(parents=True, exist_ok=True)

    pkgs = sorted(glob.glob(str(MATHLIB_BUILD / ".lake/packages/*/.lake/build/lib/lean")))
    lp_dirs = [str(BBUILD), str(IBUILD), str(DBUILD), str(FBUILD), str(TBUILD), str(TDEPS), str(TDEPS / "dc")] + pkgs
    return ":".join(lp_dirs)


def discover_modules() -> dict[str, tuple[Path, Path, Path]]:
    """Returns mod_name -> (src_path, root_dir, olean_path)."""
    mods: dict[str, tuple[Path, Path, Path]] = {}
    l1_src_root = TDEPS / ".l1_src"

    if L1_DIR.exists():
        for p in L1_DIR.rglob("*.lean"):
            if "MathlibTest" in p.parts:
                continue
            rel = p.relative_to(L1_DIR).with_suffix("")
            mod = "Mathlib.Combinatorics.SimpleGraph." + ".".join(rel.parts)
            olean = TDEPS / "Mathlib/Combinatorics/SimpleGraph" / rel.with_suffix(".olean")
            mods[mod] = (p, l1_src_root, olean)

    if L2_DIR.exists():
        for p in L2_DIR.glob("*.lean"):
            mod = f"Mathlib.Combinatorics.SimpleGraph.PlaneMap.{p.stem}"
            olean = TDEPS / "Mathlib/Combinatorics/SimpleGraph/PlaneMap" / f"{p.stem}.olean"
            mods[mod] = (p, L2_ROOT, olean)

    for d in [L3_DC, L3_ST]:
        if d.exists():
            for p in d.glob("*.lean"):
                mods[p.stem] = (p, d, TDEPS / "dc" / f"{p.stem}.olean")

    if L4_TM.exists():
        for p in L4_TM.glob("*.lean"):
            mods[p.stem] = (p, L4_TM, TBUILD / f"{p.stem}.olean")

    for d, bdir in [
        (L4_SR, BBUILD),
        (L4_SR / "fast_reg", FBUILD),
        (L4_SR / "discharging", DBUILD),
        (L4_SR / "immersion", IBUILD),
    ]:
        if d.exists():
            for p in d.glob("*.lean"):
                mods[p.stem] = (p, d, bdir / f"{p.stem}.olean")

    return mods


def purge_deleted_oleans(mods: dict[str, tuple[Path, Path, Path]]) -> None:
    valid_oleans = {info[2].resolve() for info in mods.values()}
    # Purge stale mirrored sources in TDEPS/.l1_src if deleted from SimpleGraph/
    l1_stage = TDEPS / ".l1_src/Mathlib/Combinatorics/SimpleGraph"
    if l1_stage.exists():
        for p in list(l1_stage.rglob("*.lean")):
            orig = L1_DIR / p.relative_to(l1_stage)
            if not orig.exists():
                p.unlink(missing_ok=True)
    # Purge custom PlaneMap* and Kempe/FiveColor/FiniteReachability oleans in TDEPS/Mathlib if deleted from L1/L2
    sg_olean_dir = TDEPS / "Mathlib/Combinatorics/SimpleGraph"
    if sg_olean_dir.exists():
        for p in list((sg_olean_dir / "PlaneMap").glob("*.olean")) if (sg_olean_dir / "PlaneMap").exists() else []:
            if p.resolve() not in valid_oleans:
                for ext in [".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".trace"]:
                    p.with_suffix(ext).unlink(missing_ok=True)
        col_dir = sg_olean_dir / "Coloring"
        if col_dir.exists():
            for stem in ["Kempe", "KempeBoundary", "KempeMass", "KempeRepartition", "FiveColorExtension", "FiniteReachability"]:
                p = col_dir / f"{stem}.olean"
                if p.exists() and p.resolve() not in valid_oleans:
                    for ext in [".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".trace"]:
                        p.with_suffix(ext).unlink(missing_ok=True)
    for bdir in [TDEPS / "dc", TBUILD, FBUILD, DBUILD, IBUILD, BBUILD]:
        for p in bdir.glob("*.olean"):
            if p.resolve() not in valid_oleans:
                p.unlink(missing_ok=True)
                p.with_suffix(".ilean").unlink(missing_ok=True)


C_OBJ_MODULES: dict[str, tuple[Path, str]] = {
    "SingleRuleK3": (BBUILD / "SingleRuleK3.o", "-O2"),
    "FastTangleExec": (FBUILD / "FastTangleExec.o", "-O2"),
    "FastTangleData586": (FBUILD / "FastTangleData586.o", "-O0"),
    "K3SynthExec": (FBUILD / "K3SynthExec.o", "-O2"),
    "DischargingCore": (DBUILD / "DischargingCore.o", "-O2"),
    "DischargingData586": (DBUILD / "DischargingData586.o", "-O0"),
    "EmbWitnessPure": (IBUILD / "EmbWitnessPure.o", "-O2"),
    "DischargingPure": (DBUILD / "DischargingPure.o", "-O2"),
    **{f"CertD{d:02d}": (DBUILD / f"CertD{d:02d}.o", "-O0") for d in range(5, 15)},
}


def dynlibs_for_module(mod: str) -> list[Path]:
    if mod == "K3SynthDict74":
        return [FBUILD / "libk3_synth.dylib"]
    if mod.startswith("FastTangleCertShard") or mod == "FastTangleCerts586":
        return [FBUILD / "libfast_tangle.dylib"]
    if mod.startswith("CertPure") or mod == "DischargingSoundness":
        return [DBUILD / "libDischargingAll.dylib"]
    if mod == "VerifiedRot586":
        return [FBUILD / "libfast_tangle.dylib", DBUILD / "libDischargingData586.dylib"]
    return []


def ensure_dylib(dylib: Path, objs: list[Path]) -> None:
    existing_objs = [o for o in objs if o.exists()]
    if dylib.exists() and all(dylib.stat().st_mtime >= o.stat().st_mtime for o in existing_objs):
        return
    cmd = ["clang", "-O2", "-shared", "-fPIC", f"-L{TC / 'lib/lean'}", "-lleanshared"] + [str(o) for o in existing_objs] + ["-o", str(dylib)]
    subprocess.run(cmd, check=True)


def build_module(mod: str, info: tuple[Path, Path, Path], lp: str) -> None:
    src, root_dir, olean = info
    olean.parent.mkdir(parents=True, exist_ok=True)
    ilean = olean.with_suffix(".ilean")
    env = os.environ.copy()
    env["LEAN_PATH"] = lp

    compile_src = src
    if root_dir == TDEPS / ".l1_src":
        compile_src = root_dir / "Mathlib/Combinatorics/SimpleGraph" / src.relative_to(L1_DIR)
        compile_src.parent.mkdir(parents=True, exist_ok=True)
        compile_src.write_bytes(src.read_bytes())

    cmd = [str(TC / "bin/lean"), "-R", str(root_dir)]
    for dl in dynlibs_for_module(mod):
        cmd.append(f"--load-dynlib={dl}")
    cmd += ["-o", str(olean), "-i", str(ilean)]

    c_info = C_OBJ_MODULES.get(mod)
    if c_info is not None:
        obj_path, opt_flag = c_info
        c_path = obj_path.with_suffix(".c")
        cmd += ["-c", str(c_path)]
    cmd.append(str(compile_src))

    t0 = time.time()
    res = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"FAIL compiling {mod} ({src}):\n{res.stdout}\n{res.stderr}")

    if c_info is not None:
        obj_path, opt_flag = c_info
        c_path = obj_path.with_suffix(".c")
        subprocess.run(["clang", opt_flag, "-fPIC", "-c", f"-I{TC / 'include'}", str(c_path), "-o", str(obj_path)], check=True)

    dt = time.time() - t0
    print(f"  [built] {mod} ({dt:.2f}s)", flush=True)


def main() -> None:
    lp = ensure_dirs_and_mathlib()
    mods = discover_modules()
    purge_deleted_oleans(mods)

    # Trace import cone from CLI targets or UnconditionalFourColor + SkepticalAudit imports
    if len(sys.argv) > 1:
        roots = [m for m in sys.argv[1:] if m in mods]
    else:
        sa_src = strip_comments((REPO_ROOT / "referee_kit/SkepticalAudit.lean").read_text(encoding="utf-8"))
        roots = ["UnconditionalFourColor"] + [m for m in re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", sa_src, re.M) if m in mods]

    deps: dict[str, list[str]] = {}
    stack = list(roots)
    while stack:
        m = stack.pop()
        if m in deps or m not in mods:
            continue
        code = strip_comments(mods[m][0].read_text(encoding="utf-8"))
        imps = [imp for imp in re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", code, re.M) if imp in mods]
        deps[m] = imps
        for imp in imps:
            if imp not in deps:
                stack.append(imp)

    # Topological levels
    built: set[str] = set()
    rebuilt_count = 0
    while len(built) < len(deps):
        ready = sorted(m for m, imps in deps.items() if m not in built and all(i in built for i in imps))
        if not ready:
            raise RuntimeError("Import cycle detected in Lean modules!")

        to_compile = []
        for m in ready:
            src, _, olean = mods[m]
            c_info = C_OBJ_MODULES.get(m)
            need = not olean.exists() or src.stat().st_mtime > olean.stat().st_mtime
            if not need and c_info is not None and not c_info[0].exists():
                need = True
            if not need:
                omtime = olean.stat().st_mtime
                for imp in deps[m]:
                    if mods[imp][2].stat().st_mtime > omtime:
                        need = True
                        break
            if need:
                to_compile.append(m)

        if to_compile:
            # Refresh shared libraries if any ready target needs them
            needed_dylibs = {dl for m in to_compile for dl in dynlibs_for_module(m)}
            if FBUILD / "libfast_tangle.dylib" in needed_dylibs:
                ensure_dylib(FBUILD / "libfast_tangle.dylib", [FBUILD / "FastTangleExec.o", FBUILD / "FastTangleData586.o"])
            if FBUILD / "libk3_synth.dylib" in needed_dylibs:
                ensure_dylib(FBUILD / "libk3_synth.dylib", [BBUILD / "SingleRuleK3.o", FBUILD / "FastTangleExec.o", FBUILD / "FastTangleData586.o", FBUILD / "K3SynthExec.o"])
            if DBUILD / "libDischargingData586.dylib" in needed_dylibs:
                ensure_dylib(DBUILD / "libDischargingData586.dylib", [DBUILD / "DischargingCore.o", DBUILD / "DischargingData586.o"])
            if DBUILD / "libDischargingAll.dylib" in needed_dylibs:
                cert_objs = [DBUILD / f"CertD{d:02d}.o" for d in range(5, 15) if f"CertD{d:02d}" in deps]
                ensure_dylib(
                    DBUILD / "libDischargingAll.dylib",
                    [DBUILD / "DischargingCore.o", DBUILD / "DischargingData586.o", IBUILD / "EmbWitnessPure.o", DBUILD / "DischargingPure.o"] + cert_objs,
                )

            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
                futs = [ex.submit(build_module, m, mods[m], lp) for m in to_compile]
                for fut in futs:
                    fut.result()
            rebuilt_count += len(to_compile)

        built.update(ready)

    if rebuilt_count == 0:
        print(f"  [up-to-date] All {len(deps)} transitive Lean modules verified current.")
    else:
        print(f"  [done] Incrementally rebuilt {rebuilt_count}/{len(deps)} Lean modules.")


if __name__ == "__main__":
    main()
