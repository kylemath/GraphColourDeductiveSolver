#!/usr/bin/env python3
"""
Cross-Platform Incremental Lean 4 DAG Builder (`SimpleGraph/` + `FourColor/`)
=============================================================================
1. Maps every repository `.lean` module across `SimpleGraph/` and `FourColor/` to its `.olean` target.
2. Purges stale `.olean`s for any deleted or renamed repository `.lean` module.
3. Topologically sorts the live import cone of `UnconditionalFourColor` + `SkepticalAudit`
   and incrementally recompiles any module whose `.lean` source or upstream `.olean` changed
   (100% pure-kernel Lean 4 compilation: `0` `native_decide`, `0` C objects or shared libraries).
"""

from __future__ import annotations

import concurrent.futures
import glob
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def resolve_toolchain() -> Path:
    if "LEAN_TOOLCHAIN_DIR" in os.environ:
        return Path(os.environ["LEAN_TOOLCHAIN_DIR"])
    tc_raw = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    slug = tc_raw.replace("/", "--").replace(":", "---")
    cand = Path.home() / ".elan/toolchains" / slug
    if (cand / "bin/lean").exists():
        return cand
    lean_bin = shutil.which("lean")
    if lean_bin:
        return Path(lean_bin).resolve().parent.parent
    return cand


def resolve_mathlib_root() -> Path:
    candidates = []
    if "MATHLIB_PLANEMAP_BUILD" in os.environ:
        candidates.append(Path(os.environ["MATHLIB_PLANEMAP_BUILD"]))
    candidates.extend([
        REPO_ROOT,
        REPO_ROOT / ".lake/packages/mathlib",
        Path.home() / "mathlib4-planemap",
        Path.home() / "GraphColouringAssorted/mathlib4-planemap-build",
    ])
    for c in candidates:
        if (c / ".lake/packages").is_dir() and any((c / ".lake/packages").glob("*/.lake/build/lib/lean")):
            return c
    for c in candidates:
        if (c / ".lake/packages").is_dir():
            return c
    return REPO_ROOT


TC = resolve_toolchain()
MATHLIB_BUILD = resolve_mathlib_root()

SG_DIR = REPO_ROOT / "SimpleGraph"
FC_DIR = REPO_ROOT / "FourColor"
RED_DIR = FC_DIR / "Reducibility"
TAN_DIR = FC_DIR / "Tangles"
IMM_DIR = FC_DIR / "Immersion"
DIS_DIR = FC_DIR / "Discharging"
ZK_DIR = FC_DIR / "ZeroKempe"

TDEPS = FC_DIR / ".build_deps"
BBUILD = FC_DIR / ".build"
RBUILD = TDEPS / "dc"
TBUILD = TAN_DIR / ".build"
IBUILD = IMM_DIR / ".build"
DBUILD = DIS_DIR / ".build"
ZBUILD = ZK_DIR / ".build"


_CODE_STOP_RE = re.compile(r"/-|--|\"|'")
_BLK_STOP_RE = re.compile(r"/-|-/|\n")
_STR_STOP_RE = re.compile(r'\\|"|\n')


def strip_lean_comments_and_strings(src: str) -> str:
    """Lexically strips Lean line comments, nested block comments, char literals, and string literals."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if depth > 0:
            m = _BLK_STOP_RE.search(src, i)
            if m is None:
                out.append(" " * (n - i))
                break
            pos = m.start()
            if pos > i:
                out.append(" " * (pos - i))
            tok = m.group(0)
            if tok == "/-":
                depth += 1
                out.append("  ")
                i = pos + 2
            elif tok == "-/":
                depth -= 1
                out.append("  ")
                i = pos + 2
            else:
                out.append("\n")
                i = pos + 1
            continue
        if in_str:
            m = _STR_STOP_RE.search(src, i)
            if m is None:
                out.append(" " * (n - i))
                break
            pos = m.start()
            if pos > i:
                out.append(" " * (pos - i))
            tok = m.group(0)
            if tok == "\\":
                if pos + 1 < n:
                    out.append(" \n" if src[pos + 1] == "\n" else "  ")
                    i = pos + 2
                else:
                    out.append(" ")
                    i = pos + 1
            elif tok == '"':
                in_str = False
                out.append(" ")
                i = pos + 1
            else:
                out.append("\n")
                i = pos + 1
            continue
        m = _CODE_STOP_RE.search(src, i)
        if m is None:
            out.append(src[i:])
            break
        pos = m.start()
        if pos > i:
            out.append(src[i:pos])
        i = pos
        tok = m.group(0)
        if tok == "--":
            nl = src.find("\n", i + 2)
            if nl == -1:
                out.append(" " * (n - i))
                break
            out.append(" " * (nl - i))
            i = nl
            continue
        if tok == "/-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if tok == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        if i + 2 < n:
            if src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append("'")
        i += 1
    return "".join(out)


def parse_imports(clean_src: str) -> list[str]:
    imps: list[str] = []
    for m in re.finditer(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", clean_src):
        for tok in m.group(1).split():
            if tok and tok not in ("public", "all"):
                imps.append(tok.strip("«»"))
    return imps


def ensure_dirs_and_mathlib() -> str:
    for d in [RBUILD, TBUILD, IBUILD, DBUILD, ZBUILD, BBUILD, TDEPS / "tangle"]:
        d.mkdir(parents=True, exist_ok=True)

    # Preserve previously built TangleCore.olean if migrated from TDEPS/tangle
    old_tc = TDEPS / "tangle/TangleCore.olean"
    if old_tc.exists() and not (TBUILD / "TangleCore.olean").exists():
        for ext in [".olean", ".ilean"]:
            s = old_tc.with_suffix(ext)
            if s.exists():
                shutil.copy2(s, (TBUILD / "TangleCore").with_suffix(ext))

    if not (TDEPS / "Mathlib").exists():
        candidates = [
            MATHLIB_BUILD / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib",
            MATHLIB_BUILD / ".lake/build/lib/lean/Mathlib",
        ]
        src_ml = next((c for c in candidates if c.is_dir()), None)
        if src_ml is None:
            raise RuntimeError(
                f"Prebuilt Mathlib oleans not found under {MATHLIB_BUILD}. "
                "Run `lake exe cache get` first or set MATHLIB_PLANEMAP_BUILD."
            )
        print(f"  [init] Staging Mathlib oleans from {src_ml}...")
        if sys.platform == "darwin":
            subprocess.run(["cp", "-c", "-R", str(src_ml), str(TDEPS / "Mathlib")], check=True)
        else:
            shutil.copytree(src_ml, TDEPS / "Mathlib", dirs_exist_ok=True)

    l1_stage = TDEPS / ".l1_src/Mathlib/Combinatorics/SimpleGraph"
    if l1_stage.is_symlink():
        l1_stage.unlink()
    l1_stage.mkdir(parents=True, exist_ok=True)

    # Assert zero module-name collisions between local SimpleGraph/ modules and upstream Mathlib
    pristine_pkg_ml = REPO_ROOT / ".lake/packages/mathlib/Mathlib"
    if pristine_pkg_ml.is_dir():
        for sg_file in SG_DIR.rglob("*.lean"):
            rel = sg_file.relative_to(SG_DIR)
            up_cand = pristine_pkg_ml / "Combinatorics/SimpleGraph" / rel
            if up_cand.exists():
                raise RuntimeError(
                    f"Local SimpleGraph module {sg_file} collides with upstream Mathlib module {up_cand}!"
                )
    elif (MATHLIB_BUILD / ".git").exists():
        res_ls = subprocess.run(
            ["git", "-C", str(MATHLIB_BUILD), "ls-tree", "-r", "--name-only", "HEAD", "Mathlib/Combinatorics/SimpleGraph"],
            capture_output=True,
            text=True,
        )
        if res_ls.returncode == 0:
            upstream_tracked = set(res_ls.stdout.splitlines())
            for sg_file in SG_DIR.rglob("*.lean"):
                rel_s = "Mathlib/Combinatorics/SimpleGraph/" + sg_file.relative_to(SG_DIR).as_posix()
                if rel_s in upstream_tracked:
                    raise RuntimeError(
                        f"Local SimpleGraph module {sg_file} collides with tracked upstream Mathlib file {rel_s}!"
                    )

    pkg_roots = [REPO_ROOT / ".lake/packages", MATHLIB_BUILD / ".lake/packages"]
    pkgs: list[str] = []
    seen_pkg_names: set[str] = set()
    for pr in pkg_roots:
        if pr.is_dir():
            for lib in sorted(glob.glob(str(pr / "*/.lake/build/lib/lean"))):
                pname = Path(lib).parents[3].name
                if pname not in seen_pkg_names:
                    seen_pkg_names.add(pname)
                    pkgs.append(lib)

    lp_dirs = [str(BBUILD), str(ZBUILD), str(IBUILD), str(DBUILD), str(TBUILD), str(RBUILD), str(TDEPS)] + pkgs
    return ":".join(lp_dirs)


def discover_modules() -> dict[str, tuple[Path, Path, Path]]:
    """Returns mod_name -> (src_path, root_dir, olean_path)."""
    mods: dict[str, tuple[Path, Path, Path]] = {}
    l1_src_root = TDEPS / ".l1_src"

    if SG_DIR.exists():
        for p in SG_DIR.rglob("*.lean"):
            if "MathlibTest" in p.parts:
                continue
            rel = p.relative_to(SG_DIR).with_suffix("")
            mod = "Mathlib.Combinatorics.SimpleGraph." + ".".join(rel.parts)
            olean = TDEPS / "Mathlib/Combinatorics/SimpleGraph" / rel.with_suffix(".olean")
            mods[mod] = (p, l1_src_root, olean)

    for d, bdir in [
        (RED_DIR, RBUILD),
        (TAN_DIR, TBUILD),
        (IMM_DIR, IBUILD),
        (DIS_DIR, DBUILD),
        (ZK_DIR, ZBUILD),
        (FC_DIR, BBUILD),
    ]:
        if d.exists():
            for p in list(d.glob("*.lean")):
                if p.exists():
                    mods[p.stem] = (p, d, bdir / f"{p.stem}.olean")

    return mods


def purge_deleted_oleans(mods: dict[str, tuple[Path, Path, Path]]) -> None:
    valid_oleans = {info[2].resolve() for info in mods.values()}
    l1_stage = TDEPS / ".l1_src/Mathlib/Combinatorics/SimpleGraph"
    if l1_stage.exists():
        for p in list(l1_stage.rglob("*.lean")):
            orig = SG_DIR / p.relative_to(l1_stage)
            if not orig.exists():
                p.unlink(missing_ok=True)
                # Also purge any corresponding .olean from TDEPS/Mathlib/Combinatorics/SimpleGraph
                rel_o = (TDEPS / "Mathlib/Combinatorics/SimpleGraph" / p.relative_to(l1_stage)).with_suffix(".olean")
                for ext in [".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".trace"]:
                    rel_o.with_suffix(ext).unlink(missing_ok=True)

    sg_olean_dir = TDEPS / "Mathlib/Combinatorics/SimpleGraph"
    if sg_olean_dir.exists():
        for sub in ["PlaneMap", "Coloring"]:
            sdir = sg_olean_dir / sub
            if sdir.exists():
                for p in list(sdir.glob("*.olean")):
                    # Keep upstream Mathlib Coloring.lean / Coloring/*.olean that are not local overrides
                    if sub == "Coloring" and p.stem not in {
                        "Kempe", "KempeBoundary", "KempeMass", "KempeRepartition", "FiveColorExtension", "FiniteReachability"
                    }:
                        continue
                    if p.resolve() not in valid_oleans:
                        for ext in [".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".trace"]:
                            p.with_suffix(ext).unlink(missing_ok=True)

    for bdir in [RBUILD, TBUILD, IBUILD, DBUILD, ZBUILD, BBUILD]:
        for p in list(bdir.glob("*.olean")):
            try:
                if p.resolve() not in valid_oleans:
                    p.unlink(missing_ok=True)
                    p.with_suffix(".ilean").unlink(missing_ok=True)
            except FileNotFoundError:
                pass


def build_module(mod: str, info: tuple[Path, Path, Path], lp: str) -> None:
    src, root_dir, olean = info
    olean.parent.mkdir(parents=True, exist_ok=True)
    ilean = olean.with_suffix(".ilean")
    env = os.environ.copy()
    env["LEAN_PATH"] = lp

    compile_src = src
    if root_dir == TDEPS / ".l1_src":
        compile_src = root_dir / "Mathlib/Combinatorics/SimpleGraph" / src.relative_to(SG_DIR)
        compile_src.parent.mkdir(parents=True, exist_ok=True)
        compile_src.write_bytes(src.read_bytes())

    cmd = [
        str(TC / "bin/lean"),
        "-M", "0", "-s", "65536",
        "-R", str(root_dir),
        "-o", str(olean),
        "-i", str(ilean),
        str(compile_src),
    ]

    t0 = time.time()
    res = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"FAIL compiling {mod} ({src}):\n{res.stdout}\n{res.stderr}")

    dt = time.time() - t0
    print(f"  [built] {mod} ({dt:.2f}s)", flush=True)


def main() -> None:
    lp = ensure_dirs_and_mathlib()
    mods = discover_modules()
    purge_deleted_oleans(mods)

    if len(sys.argv) > 1:
        roots = [m for m in sys.argv[1:] if m in mods]
    else:
        sa_src = strip_lean_comments_and_strings((REPO_ROOT / "referee_kit/SkepticalAudit.lean").read_text(encoding="utf-8"))
        companion_roots = [
            m for m in (
                "Statements",
                "EulerHomology",
                "Main",
                "K3RewriteSystem",
                "BookShowcase",
                "SimpleEquivalences",
                "ConstructiveShowcase",
                "PlanarSpanFarkas",
                "TwoConeFarkas",
                "ZeroKempeObstruction",
                "G132SphericalMap",
                "G132ZeroKempeBridge",
                "TileTreeSphericalMap",
                "G132DiskImpossibility",
                "Pure5PhaseTransition",
                "G132PinchedRing",
                "G132FaceWalkImpossibility",
            )
            if m in mods
        ]
        roots = ["UnconditionalFourColor"] + companion_roots + [m for m in parse_imports(sa_src) if m in mods]

    deps: dict[str, list[str]] = {}
    stack = list(roots)
    while stack:
        m = stack.pop()
        if m in deps or m not in mods:
            continue
        code = strip_lean_comments_and_strings(mods[m][0].read_text(encoding="utf-8"))
        imps = [imp for imp in parse_imports(code) if imp in mods]
        deps[m] = imps
        for imp in imps:
            if imp not in deps:
                stack.append(imp)

    built: set[str] = set()
    rebuilt_count = 0
    while len(built) < len(deps):
        ready = sorted(m for m, imps in deps.items() if m not in built and all(i in built for i in imps))
        if not ready:
            raise RuntimeError("Import cycle detected in Lean modules!")

        to_compile = []
        for m in ready:
            src, _, olean = mods[m]
            need = not olean.exists() or src.stat().st_mtime > olean.stat().st_mtime
            if not need:
                omtime = olean.stat().st_mtime
                for imp in deps[m]:
                    if mods[imp][2].stat().st_mtime > omtime:
                        need = True
                        break
            if need:
                to_compile.append(m)

        if to_compile:
            has_red = any(m.startswith("PureCerts") for m in to_compile)
            has_dis = any(m.startswith("H9Deg") for m in to_compile)
            cpu_cap = os.cpu_count() or 4
            if "LEAN_HEAVY_WORKERS" in os.environ and (has_red or has_dis):
                workers = min(int(os.environ["LEAN_HEAVY_WORKERS"]), cpu_cap)
            elif has_red:
                red_cap = int(os.environ.get("LEAN_REDUCIBILITY_WORKERS", os.environ.get("LEAN_CERT_WORKERS", "1")))
                workers = min(red_cap, cpu_cap)
            elif has_dis:
                dis_cap = int(os.environ.get("LEAN_DISCHARGING_WORKERS", os.environ.get("LEAN_H9_WORKERS", "6")))
                workers = min(dis_cap, cpu_cap)
            else:
                workers = min(8, cpu_cap)
            with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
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
