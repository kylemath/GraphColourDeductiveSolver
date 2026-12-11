#!/usr/bin/env python3
"""
Standalone Zero-Trust Lean 4 Kernel Verifier for `all_degree_r14/lean_steinberger_r14/SteinbergerAllDegSpine.lean`.

Verifies (strictly isolated, zero modification to locked baseline FourColor/ files):
  1. Static source hygiene scan (`0 sorry`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`).
  2. Clean pure-kernel compilation via `lean -j 1` (producing `SteinbergerAllDegSpine.olean`).
  3. `#print axioms` footprint audit on ALL 23 headline theorems (strictly subset of
     `{propext, Classical.choice, Quot.sound}`).
"""
from __future__ import annotations

import glob
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
OUT_DIR = Path(__file__).resolve().parent
LEAN_DIR = OUT_DIR / "lean_steinberger_r14"
BUILD_DIR = LEAN_DIR / ".build"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

HEADLINE_THEOREMS = [
    "SteinbergerAllDeg.colorable_of_zero_c_pure_d_two_cone",
    "SteinbergerAllDeg.colorable_of_zero_c_pure_d_three_cone",
    "SteinbergerAllDeg.scaleI_eq",
    "SteinbergerAllDeg.scaleHB_div_ten",
    "SteinbergerAllDeg.scaleI_pos",
    "SteinbergerAllDeg.two_mul_ceil_div_two_ge",
    "SteinbergerAllDeg.half_ceil_split_sound",
    "SteinbergerAllDeg.common_denom_seam_edge_sound",
    "SteinbergerAllDeg.common_denom_seam_face_sound",
    "SteinbergerAllDeg.sum_edges_nonneg",
    "SteinbergerAllDeg.sum_faces_nonneg",
    "SteinbergerAllDeg.sum_wings_nonneg",
    "SteinbergerAllDeg.steinberger_hbi_conservation_bound",
    "SteinbergerAllDeg.steinberger_hbi_spherical_contradiction",
    "SteinbergerAllDeg.high_degree_tail_strict_neg",
    "SteinbergerAllDeg.concrete_cap585_closes_all_deg_ge_15",
    "SteinbergerAllDeg.karp_debruijn_cycle_telescope",
    "SteinbergerAllDeg.t6_vertex_ring_m9_forces_r_ge_14",
    "SteinbergerAllDeg.t6_vertex_ring_m11_forces_r_ge_15",
    "SteinbergerAllDeg.even_beta_f_poly_split_exact",
    "SteinbergerAllDeg.mkBBIFaceContribEven",
    "SteinbergerAllDeg.dantzig_wolfe_convex_hull_tile_sound",
    "SteinbergerAllDeg.dantzig_wolfe_convex_hull_seam_sound",
]


def strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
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


def main() -> None:
    t0 = time.time()
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    src_path = LEAN_DIR / "SteinbergerAllDegSpine.lean"
    assert src_path.exists(), f"Missing {src_path}"

    # 1. Forbidden-construct hygiene scan
    code = strip_lean_comments(src_path.read_text(encoding="utf-8"))
    for pat in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bunsafe\b", r"implemented_by"):
        m = re.search(pat, code)
        assert m is None, f"Forbidden construct {pat} found in {src_path.name}"
    print(f"[CHECK 1 PASS] Static hygiene scan: 0 sorry, 0 axiom, 0 native_decide, 0 unsafe", flush=True)

    # 2. Pure-kernel compile
    lean_bin, env = setup_lean_env()
    olean = BUILD_DIR / "SteinbergerAllDegSpine.olean"
    r = subprocess.run(
        ["nice", "-n", "10", lean_bin, "-j", "1", "-o", str(olean), str(src_path)],
        env=env, capture_output=True, text=True,
    )
    if r.returncode != 0 or r.stdout.strip() or r.stderr.strip():
        print("STDOUT:\n" + r.stdout)
        print("STDERR:\n" + r.stderr)
    assert r.returncode == 0, f"Lean compilation failed (exit {r.returncode})"
    assert not r.stdout.strip() and not r.stderr.strip(), "Unexpected warnings/output from Lean compiler!"
    print(f"[CHECK 2 PASS] Pure-kernel compile (`lean -j 1`, 0 errors, 0 warnings) [{time.time()-t0:.2f}s]", flush=True)

    # 3. `#print axioms` audit on all headline theorems
    audit_src = "import SteinbergerAllDegSpine\n" + "\n".join(f"#print axioms {t}" for t in HEADLINE_THEOREMS) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(audit_src)
        tf_path = Path(tf.name)
    try:
        ra = subprocess.run(["nice", "-n", "10", lean_bin, "-j", "1", str(tf_path)], env=env, capture_output=True, text=True)
    finally:
        tf_path.unlink(missing_ok=True)
    assert ra.returncode == 0, f"Axiom audit failed:\n{ra.stdout}\n{ra.stderr}"

    checked = 0
    for ln in ra.stdout.splitlines():
        if "does not depend on any axioms" in ln:
            checked += 1
        elif "depends on axioms:" in ln:
            m = re.search(r"\[([^\]]*)\]", ln)
            assert m is not None, f"Could not parse axiom line: {ln}"
            axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms {bad} in: {ln}"
            checked += 1
    assert checked == len(HEADLINE_THEOREMS), f"Expected {len(HEADLINE_THEOREMS)} axiom reports, got {checked}\n{ra.stdout}"
    print(f"[CHECK 3 PASS] Axiom footprint audit: {checked}/{len(HEADLINE_THEOREMS)} theorems verified <= {sorted(ALLOWED_AXIOMS)} [{time.time()-t0:.2f}s]", flush=True)
    print(f"PASS_LEAN_STEINBERGER_SPINE: ALL {checked} PURE-KERNEL THEOREMS VERIFIED (0 sorry, 0 native_decide, 0 custom axioms)!", flush=True)


if __name__ == "__main__":
    main()
