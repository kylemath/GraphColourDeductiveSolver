#!/usr/bin/env python3
"""Standalone single-core kernel verifier & hygiene audit for the promoted Zero-Kempe suite (`FourColor/ZeroKempe/`).

Builds all seven promoted Zero-Kempe Lean 4 modules (`G132SphericalMap`, `G132ZeroKempeBridge`,
`TileTreeSphericalMap`, `G132DiskImpossibility`, `Pure5PhaseTransition`, `G132PinchedRing`,
`G132FaceWalkImpossibility`) with `lean -j 1`, verifies `#print axioms` on all 51 headline theorems
(strictly subset of `{propext, Classical.choice, Quot.sound}`), scans code for forbidden constructs,
and confirms the locked 4CT baseline (`Statements.lean`, `Challenge.lean`, `SimpleGraph/`, `Papers/`)
was not modified.
"""

from __future__ import annotations

import glob
import os
import re
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
R4_DIR = REPO_ROOT / "FourColor/ZeroKempe"
BUILD_DIR = R4_DIR / ".build"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

HEADLINE_THEOREMS = [
    "FourColor.ZeroKempe.G132SphericalMap.G132_connected",
    "FourColor.ZeroKempe.G132SphericalMap.G132_isEulerSphereMap",
    "FourColor.ZeroKempe.G132SphericalMap.R132_fills",
    "FourColor.ZeroKempe.G132SphericalMap.G132Map_triangulated",
    "FourColor.ZeroKempe.G132SphericalMap.G132Map_noSep",
    "FourColor.ZeroKempe.G132SphericalMap.G132Map_internally6",
    "FourColor.ZeroKempe.G132SphericalMap.G132Map_mirror_internally6",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.no_zero_kempe_farkas_cone_sep_orderedRing",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.no_zero_kempe_farkas_cert_orderedRing",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.no_zero_kempe_farkas_cert_T6_rat",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.no_zero_kempe_farkas_cert_T6_real",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.no_zero_kempe_farkas_cert_TileTree_rat",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.no_zero_kempe_farkas_cert_TileTree_real",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.tileTree_annulus_colorable",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.annulusPushforward_ncBasisVec_mem_colP",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.annulusPushforward_mem_colP",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.tileTree_subpatch_no_zero_kempe_farkas",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.G132_tile_embed",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.G132_dual_cycle_separates_hubs",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.t6Del6_subpatch_no_zero_kempe_farkas",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.T6Graph_interior_deg5",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.G132_degree_dichotomy",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.G132_max_degree_15",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.deg14Tree_boundary_hub0_degree",
    "FourColor.ZeroKempe.G132ZeroKempeBridge.deg14Tree_not_embed_in_G132",
    "FourColor.ZeroKempe.TileTreeSphericalMap.subgraph_closed_tracked",
    "FourColor.ZeroKempe.TileTreeSphericalMap.tracked_next_eq",
    "FourColor.ZeroKempe.TileTreeSphericalMap.tileTreeRot_card_face",
    "FourColor.ZeroKempe.TileTreeSphericalMap.tileTreeSphericalMap",
    "FourColor.ZeroKempe.TileTreeSphericalMap.tileTree_R_out",
    "FourColor.ZeroKempe.G132DiskImpossibility.diskBridgeGraph_connected",
    "FourColor.ZeroKempe.G132DiskImpossibility.diskBridgeGraph_acyclic",
    "FourColor.ZeroKempe.G132DiskImpossibility.G132Deg14Disk.exists_tileTreeSubpatchAnnulus",
    "FourColor.ZeroKempe.G132DiskImpossibility.G132_deg14_disk_no_zero_kempe_farkas",
    "FourColor.ZeroKempe.G132DiskImpossibility.G132_deg14_disk_no_zero_kempe_farkas_rat",
    "FourColor.ZeroKempe.G132DiskImpossibility.G132_deg14_disk_no_zero_kempe_farkas_real",
    "FourColor.ZeroKempe.G132DiskImpossibility.zero_kempe_deg14_unavoidability_wall",
    "FourColor.ZeroKempe.G132DiskImpossibility.g132SingleVertDisk_no_farkas_rat",
    "FourColor.ZeroKempe.G132DiskImpossibility.g132Wrap5TileDisk_no_farkas_rat",
    "FourColor.ZeroKempe.Pure5PhaseTransition.s8_zero_kempe_farkas_cert_ok",
    "FourColor.ZeroKempe.Pure5PhaseTransition.s8_reducible_zero_kempe",
    "FourColor.ZeroKempe.Pure5PhaseTransition.h7_zero_kempe_farkas_cert_ok",
    "FourColor.ZeroKempe.Pure5PhaseTransition.h7_reducible_zero_kempe",
    "FourColor.ZeroKempe.G132PinchedRing.compl_connected_of_single_faceWalk",
    "FourColor.ZeroKempe.G132PinchedRing.no_bridge_cycle_of_compl_connected",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.FaceWalk.subgraphNC",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.faceWalk_exteriorCountVec_mem_colP",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.exists_coloring_in_S0_of_farkas_cert_faceWalk",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.ConfigOccW.colorable_of_zero_kempe_farkas",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.faceWalk_annulusPushforward_mem_colP",
    "FourColor.ZeroKempe.G132FaceWalkImpossibility.tileTree_faceWalk_subpatch_no_zero_kempe_farkas",
]


def setup_lean_env() -> tuple[str, dict[str, str]]:
    sys.path.insert(0, str(REPO_ROOT / "referee_kit"))
    import build_incremental as bi  # type: ignore

    pkg_roots = [bi.REPO_ROOT / ".lake/packages", bi.MATHLIB_BUILD / ".lake/packages"]
    pkgs, seen = [], set()
    for pr in pkg_roots:
        if pr.is_dir():
            for lib in sorted(glob.glob(str(pr / "*/.lake/build/lib/lean"))):
                pname = Path(lib).parents[3].name
                if pname not in seen:
                    seen.add(pname)
                    pkgs.append(lib)
    lp = ":".join(
        [
            str(BUILD_DIR),
            str(bi.BBUILD),
            str(bi.IBUILD),
            str(bi.DBUILD),
            str(bi.TBUILD),
            str(bi.RBUILD),
            str(bi.TDEPS),
        ]
        + pkgs
    )
    env = os.environ.copy()
    env["LEAN_PATH"] = lp
    return str(bi.TC / "bin/lean"), env


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ blocks and -- line comments
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def check_hygiene() -> None:
    forbidden = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
        ("unsafe", re.compile(r"\bunsafe\b")),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ]
    for mod in [
        "G132SphericalMap.lean",
        "G132ZeroKempeBridge.lean",
        "TileTreeSphericalMap.lean",
        "G132DiskImpossibility.lean",
        "Pure5PhaseTransition.lean",
        "G132PinchedRing.lean",
        "G132FaceWalkImpossibility.lean",
    ]:
        path = R4_DIR / mod
        code = strip_lean_comments(path.read_text(encoding="utf-8"))
        for name, pat in forbidden:
            m = pat.search(code)
            if m:
                raise SystemExit(f"HYGIENE FAIL: found `{name}` in {mod}")
        print(f"[checked] Hygiene clean (0 forbidden constructs): {mod} ({len(path.read_text().splitlines())} lines)")


def compile_module(lean_bin: str, env: dict[str, str], mod: str) -> float:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    src = R4_DIR / f"{mod}.lean"
    t0 = time.time()
    res = subprocess.run(
        [
            lean_bin,
            "-j",
            "1",
            "-R",
            str(R4_DIR),
            "-o",
            str(BUILD_DIR / f"{mod}.olean"),
            "-i",
            str(BUILD_DIR / f"{mod}.ilean"),
            str(src),
        ],
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.time() - t0
    if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
        print(f"COMPILE FAIL {mod}: exit={res.returncode} ({dt:.2f}s)")
        print("STDOUT:", res.stdout)
        print("STDERR:", res.stderr)
        raise SystemExit(1)
    print(f"[checked] Compiled {mod}.lean (lean -j 1): EXIT 0 in {dt:.2f}s (0 errors, 0 warnings)")
    return dt


def check_axioms(lean_bin: str, env: dict[str, str]) -> None:
    snippet = (
        "import G132SphericalMap\n"
        "import G132ZeroKempeBridge\n"
        "import TileTreeSphericalMap\n"
        "import G132DiskImpossibility\n"
        "import Pure5PhaseTransition\n"
        "import G132PinchedRing\n"
        "import G132FaceWalkImpossibility\n"
        + "\n".join(f"#print axioms {thm}" for thm in HEADLINE_THEOREMS)
        + "\n"
    )
    t0 = time.time()
    res = subprocess.run(
        [lean_bin, "-j", "1", "-R", str(R4_DIR), "--stdin"],
        input=snippet,
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.time() - t0
    if res.returncode != 0:
        print("AXIOM CHECK FAIL:", res.stdout, res.stderr)
        raise SystemExit(1)
    entries: list[str] = []
    for raw in res.stdout.splitlines():
        s = raw.strip()
        if not s:
            continue
        if s.startswith("'"):
            entries.append(s)
        elif entries:
            entries[-1] = entries[-1] + " " + s
        else:
            raise SystemExit(f"Unexpected #print axioms output: {s}")
    parsed: dict[str, set[str]] = {}
    for l in entries:
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", l)
        if m:
            thm = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            parsed[thm] = axs
        else:
            m0 = re.match(r"^'([^']+)' does not depend on any axioms$", l)
            if m0:
                parsed[m0.group(1)] = set()
            else:
                raise SystemExit(f"Unexpected #print axioms output: {l}")
    for thm in HEADLINE_THEOREMS:
        if thm not in parsed:
            raise SystemExit(f"Missing axiom report for {thm}")
        bad = parsed[thm] - ALLOWED_AXIOMS
        if bad:
            raise SystemExit(f"FORBIDDEN AXIOMS on {thm}: {sorted(bad)}")
        print(f"[checked] {thm}: {sorted(parsed[thm])}")
    print(f"[checked] All {len(HEADLINE_THEOREMS)} headline theorems strictly subset of {sorted(ALLOWED_AXIOMS)} ({dt:.2f}s)")


def check_baseline_clean() -> None:
    res = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "status", "--short"],
        capture_output=True,
        text=True,
        check=True,
    )
    protected = ("FourColor/Statements.lean", "FourColor/UnconditionalFourColor.lean", "SimpleGraph/", "Challenge.lean", "Papers/")
    for line in res.stdout.splitlines():
        if len(line) < 4:
            continue
        path = line[3:].strip()
        if any(path.startswith(p) for p in protected):
            raise SystemExit(f"LOCKED 4CT CORE MODIFIED: {line}")
    print("[checked] Locked 4CT specification/core & Papers untouched (0 modifications)")


def main() -> None:
    check_hygiene()
    lean_bin, env = setup_lean_env()
    t1 = compile_module(lean_bin, env, "G132SphericalMap")
    t2 = compile_module(lean_bin, env, "G132ZeroKempeBridge")
    t3 = compile_module(lean_bin, env, "TileTreeSphericalMap")
    t4 = compile_module(lean_bin, env, "G132DiskImpossibility")
    t5 = compile_module(lean_bin, env, "Pure5PhaseTransition")
    t6 = compile_module(lean_bin, env, "G132PinchedRing")
    t7 = compile_module(lean_bin, env, "G132FaceWalkImpossibility")
    check_axioms(lean_bin, env)
    check_baseline_clean()
    print(f"\nALL ROUTE 4 CHECKS PASSED (compile total: {t1 + t2 + t3 + t4 + t5 + t6 + t7:.2f}s single-core)")


if __name__ == "__main__":
    main()
