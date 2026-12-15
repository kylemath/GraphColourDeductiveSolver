#!/usr/bin/env python3
"""
Standalone Zero-Trust Kernel Audit for the 583-Configuration Four-Color Theorem (`Main583.lean`).

Checks six independent gates without relying on cached claims or touching baseline / sibling files:
  [1/6] Pure-Mathlib statement gate (`FourColor/Statements.lean` imports ONLY untouched upstream Mathlib).
  [2/6] Full transitive local import cone resolution + `.olean` freshness check (0 stale `.olean`s)
        + strict isolation check (0 `633` proof modules, AND 0 dropped-config modules for `[167, 295, 299, 315]`:
        `PureCerts586_03`, `PureCerts586_09`, `PureCerts586_15`, `PureCerts586_19`,
        `FastTangleCerts586/585/584`, `VerifiedRot586/585/584`, `SignedH9Deg07*` from 586/585/584).
  [3/6] Strict `Lean.Expr.equal + levelParams` comparator (`Challenge.lean` <-> `Main583.lean`)
        + exact kernel constant-level DFS confirming ZERO references to `633` proof constants AND
        ZERO references to dropped RSST IDs `[167, 295, 299, 315]` (`sub586_09_3`, `shard586_09`,
        `sub586_15_7`, `shard586_15`, `sub586_19_6`, `shard586_19`, `sub586_03_4`, `shard586_03`, etc.).
  [4/6] Untruncated `#print axioms` audit across top-level theorems, `active583_card_eq_583` (`[]` axioms!),
        `unavoidable_active583`, `PureCerts583.dcSuper_ccert_ok`, `Rules319Data`, `KarpPure319.karp319_c2_ok`,
        `dartNet_φ319_eq_φ281_of_deg_lt_7`, `deg_le_14_of_pos_319`, `signedH9_extract_319`, and all `10/10`
        active-`583` degree certificates (`SignedH9D05_583..SignedH9D14_583`).
  [5/6] Comment-stripped forbidden-construct hygiene scan across EVERY `.lean` file in `Main583`'s
        entire transitive local cone (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`,
        `@[extern`, `implemented_by`, `ofReduceBool`, `trustCompiler`, `reduceBool`).
  [6/6] Re-verification that `git status --short` shows 0 modified tracked baseline or sibling proof files
        (`FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`, `Papers/`, `lean584/`, `lean585/`,
        `route1_586_kernel/`).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN583_DIR = Path(__file__).resolve().parent
SUB584_DIR = LEAN583_DIR.parent
LEAN584_DIR = SUB584_DIR / "lean584"
ROUTE2_DIR = SUB584_DIR.parent
LEAN585_DIR = ROUTE2_DIR / "lean585"
REPO_ROOT = ROUTE2_DIR.parents[2]
ROUTE1_DIR = REPO_ROOT / "NewIdeas" / "active_spine" / "route1_586_kernel"

sys.path.insert(0, str(REPO_ROOT / "referee_kit"))
import build_incremental as bi  # noqa: E402

TC_SLUG = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---")
TC = Path(os.environ.get("LEAN_TOOLCHAIN_DIR", str(Path.home() / ".elan" / "toolchains" / TC_SLUG)))
LEAN = TC / "bin" / "lean"

if not LEAN.is_file():
    sys.exit(f"FAIL: Lean binary not found at {LEAN}")

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONSTRUCTIVE_AXIOMS = {"propext", "Quot.sound"}
PURE_PROPEXT = {"propext"}

DISALLOWED_633_586_585_584_DROPPED_MODS = {
    # 633 proof modules
    "Main",
    "UnconditionalFourColor",
    "UnconditionalDischarging633",
    "DischargingSoundness",
    "KarpPure66",
    "VerifiedRot633",
    "VerifiedRotPure633",
    "RotSpecs633",
    "FastTangleRegistry633",
    "FastTangleCerts633",
    # 586 modules that still include 167, 295, 299, or 315
    "PureCerts586_03",
    "PureCerts586_09",
    "PureCerts586_15",
    "PureCerts586_19",
    "FastTangleCerts586",
    "FastTangleRegistry586",
    "VerifiedRotPure586",
    "VerifiedRot586",
    "SignedH9Deg07",
    "SignedH9Deg07Base",
    "SignedH9DPSoundness586",
    "UnconditionalFourColor586",
    "Main586",
    # 585 modules that still include 167, 295, 315
    "FastTangleCerts585",
    "FastTangleRegistry585",
    "VerifiedRotPure585",
    "VerifiedRot585",
    "SignedH9Deg07_585",
    "SignedH9Deg07_585Base",
    "SignedH9DegWrappers585",
    "SignedH9DPSoundness585",
    "UnconditionalFourColor585",
    "Main585",
    # 584 modules that still include 167, 295
    "FastTangleCerts584",
    "FastTangleRegistry584",
    "VerifiedRotPure584",
    "VerifiedRot584",
    "SignedH9Deg07_584",
    "SignedH9Deg07_584Base",
    "SignedH9DegWrappers584",
    "SignedH9DPSoundness584",
    "UnconditionalFourColor584",
    "Main584",
}


def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            elif src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if src[i : i + 2] == "/-":
            depth = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_str = True
            i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def parse_imports(path: Path) -> list[str]:
    cleaned = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    imps = []
    for m in re.finditer(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", cleaned):
        for tok in m.group(1).split():
            if tok.startswith("--"):
                break
            imps.append(tok)
    return imps


def resolve_local_module(mod: str, search_dirs: list[tuple[Path, Path]]) -> tuple[Path, Path] | None:
    rel = Path(*mod.split("."))
    for src_root, olean_root in search_dirs:
        src = src_root / rel.with_suffix(".lean")
        if src.is_file():
            olean = olean_root / rel.with_suffix(".olean")
            return src, olean
    return None


def main() -> None:
    print("=== [1/6] Checking Pure-Mathlib Zero-Trust Statement Gate (`FourColor/Statements.lean`) ===")
    stmt_path = REPO_ROOT / "FourColor" / "Statements.lean"
    stmt_src = stmt_path.read_text(encoding="utf-8")
    stmt_clean = strip_lean_comments_and_strings(stmt_src)
    for bad in ("sorry", "axiom", "native_decide"):
        assert re.search(rf"\b{bad}\b", stmt_clean) is None, f"FAIL: '{bad}' in Statements.lean"
    stmt_imps = parse_imports(stmt_path)
    assert stmt_imps, "FAIL: Statements.lean has no imports"
    for imp in stmt_imps:
        assert imp.startswith("Mathlib."), f"FAIL: non-Mathlib import in Statements.lean: {imp}"
        assert not imp.startswith("Mathlib.Combinatorics.SimpleGraph.PlaneMap"), f"FAIL: local PlaneMap override: {imp}"
        assert imp != "Mathlib.Combinatorics.SimpleGraph.Coloring.Kempe" and not imp.startswith(
            "Mathlib.Combinatorics.SimpleGraph.Coloring.Kempe."
        ), f"FAIL: local Coloring override: {imp}"
    print(f"  [PASS] Statements.lean ({len(stmt_src.splitlines())} lines) imports ONLY untouched upstream Mathlib ({len(stmt_imps)} modules).")

    lp_base = bi.ensure_dirs_and_mathlib()
    build_583 = LEAN583_DIR / ".build"
    build_584 = LEAN584_DIR / ".build"
    build_585 = LEAN585_DIR / ".build"
    build_586 = ROUTE1_DIR / ".build"
    lp = f"{build_583}:{build_584}:{build_585}:{build_586}:{lp_base}"

    print("\n=== [2/6] Resolving Transitive Local Cone, `.olean` Freshness & Strict `633` + `[167, 295, 299, 315]` Isolation ===")
    search_dirs: list[tuple[Path, Path]] = [
        (LEAN583_DIR, build_583),
        (LEAN584_DIR, build_584),
        (LEAN585_DIR, build_585),
        (ROUTE1_DIR, build_586),
        (REPO_ROOT / "FourColor", REPO_ROOT / "FourColor" / ".build"),
        (REPO_ROOT / "FourColor" / "Discharging", REPO_ROOT / "FourColor" / "Discharging" / ".build"),
        (REPO_ROOT / "FourColor" / "Immersion", REPO_ROOT / "FourColor" / "Immersion" / ".build"),
        (REPO_ROOT / "FourColor" / "Tangles", REPO_ROOT / "FourColor" / "Tangles" / ".build"),
        (REPO_ROOT / "SimpleGraph", REPO_ROOT / "FourColor" / ".build_deps" / "Mathlib" / "Combinatorics" / "SimpleGraph"),
        (REPO_ROOT, REPO_ROOT / "FourColor" / ".build_deps"),
    ]

    visited: dict[str, tuple[Path, Path]] = {}
    queue = ["Main583"]
    while queue:
        mod = queue.pop(0)
        if mod in visited:
            continue
        res = resolve_local_module(mod, search_dirs)
        if res is None and mod.startswith("Mathlib.Combinatorics.SimpleGraph."):
            tail = mod[len("Mathlib.Combinatorics.SimpleGraph."):]
            cand_src = REPO_ROOT / "SimpleGraph" / Path(*tail.split(".")).with_suffix(".lean")
            cand_ol = REPO_ROOT / "FourColor" / ".build_deps" / Path(*mod.split(".")).with_suffix(".olean")
            if cand_src.is_file():
                res = (cand_src, cand_ol)
        if res is None:
            continue
        visited[mod] = res
        for imp in parse_imports(res[0]):
            if imp not in visited:
                queue.append(imp)

    stale = []
    missing_olean = []
    bad_mods = []
    buckets = {
        "lean583": 0,
        "lean584_shared_readonly": 0,
        "lean585_shared_readonly": 0,
        "route1_shared_readonly": 0,
        "FourColor_Tangles_and_Data": 0,
        "FourColor_Immersion": 0,
        "FourColor_Discharging_shared": 0,
        "FourColor_core": 0,
        "SimpleGraph_local": 0,
    }
    total_loc = 0

    for mod, (src, olean) in sorted(visited.items()):
        total_loc += len(src.read_text(encoding="utf-8").splitlines())
        if (
            mod in DISALLOWED_633_586_585_584_DROPPED_MODS
            or mod.startswith("H9Deg")
            or (mod.startswith("SignedH9Deg07_") and not mod.startswith("SignedH9Deg07_583"))
            or (
                mod.startswith("PureCerts")
                and not (
                    (mod.startswith("PureCerts586_") and mod not in ("PureCerts586_03", "PureCerts586_09", "PureCerts586_15", "PureCerts586_19"))
                    or mod == "PureCerts585_19"
                    or mod == "PureCerts584_03"
                    or mod in ("PureCerts583_09", "PureCerts583_15", "PureCerts583_633")
                )
            )
        ):
            bad_mods.append(mod)
        if not olean.is_file():
            missing_olean.append((mod, str(olean)))
        elif src.stat().st_mtime > olean.stat().st_mtime + 0.01:
            stale.append((mod, str(src), str(olean)))

        s_str = str(src)
        if str(LEAN583_DIR) in s_str:
            buckets["lean583"] += 1
        elif str(LEAN584_DIR) in s_str:
            buckets["lean584_shared_readonly"] += 1
        elif str(LEAN585_DIR) in s_str:
            buckets["lean585_shared_readonly"] += 1
        elif str(ROUTE1_DIR) in s_str:
            buckets["route1_shared_readonly"] += 1
        elif "FourColor/Tangles" in s_str:
            buckets["FourColor_Tangles_and_Data"] += 1
        elif "FourColor/Immersion" in s_str:
            buckets["FourColor_Immersion"] += 1
        elif "FourColor/Discharging" in s_str:
            buckets["FourColor_Discharging_shared"] += 1
        elif "SimpleGraph/" in s_str:
            buckets["SimpleGraph_local"] += 1
        else:
            buckets["FourColor_core"] += 1

    assert not missing_olean, f"FAIL: Missing .olean files: {missing_olean[:10]}"
    assert not stale, f"FAIL: Stale .olean files (source newer than .olean): {stale[:10]}"
    assert not bad_mods, f"FAIL: Disallowed 633 or dropped-[167,295,299,315] modules in Main583 cone: {bad_mods}"
    print(f"  [PASS] Transitive local cone: {len(visited)} modules ({total_loc:,} LOC), 0 missing `.olean`, 0 stale `.olean`.")
    print("  [PASS] Zero `633` proof modules AND zero `[167, 295, 299, 315]` modules imported: bad_mods = [].")
    print(f"  [INFO] Cone breakdown: {buckets}")

    print("\n=== [3/6] Checking Strict `Lean.Expr.equal + levelParams` (`Challenge.lean` <-> `Main583.lean`) & Kernel Constant DFS ===")
    with tempfile.TemporaryDirectory() as tmpd:
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tmpd}:{lp}"
        c_olean = os.path.join(tmpd, "ChallengeAuditTmp583.olean")
        subprocess.run(
            ["nice", "-n", "5", str(LEAN), "-R", str(REPO_ROOT), "-o", c_olean, str(REPO_ROOT / "Challenge.lean")],
            env=env,
            check=True,
            capture_output=True,
            text=True,
        )
        comp_code = f"""
import Lean
open Lean
def getDecl (mod : Name) (decl : Name) : IO (List Name × Expr) := do
  initSearchPath (← findSysroot) ("{tmpd}:{lp}".splitOn ":" |>.map System.FilePath.mk)
  let env ← importModules #[{{ module := mod }}] {{}}
  match env.find? decl with
  | none => throw <| IO.userError s!"Missing {{decl}} in {{mod}}"
  | some ci => return (ci.levelParams, ci.type)
#eval do
  let pairs : List (Name × Name) := [
    (`four_color_euler, `four_color_euler_583),
    (`four_color_planar, `four_color_planar_583)
  ]
  for (cName, sName) in pairs do
    let (clp, ct) ← getDecl `ChallengeAuditTmp583 cName
    let (slp, st) ← getDecl `Main583 sName
    if clp != slp || !(Expr.equal ct st) then
      throw <| IO.userError s!"Expr.equal mismatch: {{cName}} vs {{sName}}"
    IO.println s!"  [PASS] Challenge.{{cName}} == Main583.{{sName}} (strict Expr.equal + levelParams)"
  initSearchPath (← findSysroot) ("{tmpd}:{lp}".splitOn ":" |>.map System.FilePath.mk)
  let env ← importModules #[{{ module := `Main583 }}] {{}}
  let mut seen : NameSet := {{}}
  let mut stack : List Name := [
    `four_color_euler_583,
    `four_color_planar_583,
    `UnconditionalFourColor583.unavoidable_active583,
    `FastTangleRegistry583.fastTangleRegistry583_strata,
    `FastTangleRegistry583.fastTangleRegistry583_total
  ]
  let mut badConsts : List Name := []
  let badNeedles : List String := [
    "rules66", "schemas35", "cpVal66", "KarpPure66", "H9Deg",
    "UnconditionalDischarging633", "DischargingSoundness",
    "UnconditionalFourColor.", "sphericalMap_four_color", "FourColor.Main.",
    "VerifiedRot633", "VerifiedRotPure633", "RotSpecs633", "rotSpecs633",
    "FastTangleRegistry633", "FastTangleCerts633", "PureCerts633",
    "fastTangleRegistry633", "verifiedRot633", "allSpecs633_ok",
    -- Dropped cid=299 & 586-registry constants:
    "sub586_19_6", "shard586_19", "shardIds586_19", "PureCerts19",
    "FastTangleCerts586", "FastTangleRegistry586", "VerifiedRotPure586", "VerifiedRot586",
    "allSpecs586", "fastTangleRegistry586", "verifiedRot586", "activeCfgs586",
    "SignedH9D07.", "UnconditionalFourColor586", "FourColor.Main586",
    -- Dropped cid=315 & 585-registry constants:
    "sub586_03_4", "shard586_03", "shardIds586_03", "PureCerts03",
    "FastTangleCerts585", "FastTangleRegistry585", "VerifiedRotPure585", "VerifiedRot585",
    "allSpecs585", "fastTangleRegistry585", "verifiedRot585", "activeCfgs585",
    "SignedH9D07_585", "UnconditionalFourColor585", "FourColor.Main585",
    -- Dropped cid=167, cid=295 & 584-registry constants:
    "sub586_09_3", "shard586_09", "shardIds586_09", "PureCerts09",
    "sub586_15_7", "shard586_15", "shardIds586_15", "PureCerts15",
    "FastTangleCerts584", "FastTangleRegistry584", "VerifiedRotPure584", "VerifiedRot584",
    "allSpecs584", "fastTangleRegistry584", "verifiedRot584", "activeCfgs584",
    "SignedH9D07_584", "UnconditionalFourColor584", "FourColor.Main584"
  ]
  while !stack.isEmpty do
    match stack with
    | [] => break
    | nm :: rest =>
      stack := rest
      if !seen.contains nm then
        seen := seen.insert nm
        let s := nm.toString
        if badNeedles.any (fun k => (s.splitOn k).length > 1) then
          badConsts := nm :: badConsts
        match env.find? nm with
        | none => pure ()
        | some ci =>
          for c in ci.type.getUsedConstants do
            if !seen.contains c then stack := c :: stack
          match ci.value? with
          | none => pure ()
          | some v =>
            for c in v.getUsedConstants do
              if !seen.contains c then stack := c :: stack
  if !badConsts.isEmpty then
    throw <| IO.userError s!"Disallowed 633 or dropped-[167,295,299,315] proof constants referenced in kernel proof: {{badConsts}}"
  IO.println s!"  [PASS] Exact kernel constant-level DFS ({{seen.size}} transitive constants): 0 references to 633 proof constants AND 0 references to dropped [167, 295, 299, 315]."
"""
        res = subprocess.run(["nice", "-n", "5", str(LEAN), "--stdin"], input=comp_code, env=env, text=True, capture_output=True)
        if res.returncode != 0:
            sys.stderr.write(res.stdout + "\n" + res.stderr + "\n")
            sys.exit(1)
        print(res.stdout.strip())

    print("\n=== [4/6] Running Untruncated `#print axioms` Audit on `Main583`, `Rules319Data`, `KarpPure319`, & All `10/10` Active-`583` Degree Certs ===")
    ax_lines = [
        "import Main583",
        "import KarpPure319",
        "",
        "#print axioms four_color_euler_583",
        "#print axioms four_color_planar_583",
        "#print axioms Route2Sub583.active583_card_eq_583",
        "#print axioms UnconditionalFourColor583.active583_card_eq_583",
        "#print axioms PureCerts583.dcSuper_ccert_ok",
        "#print axioms VerifiedRot583.dcSuper_verifyEmbPure_25_ok",
        "#print axioms FastTangleRegistry583.fastTangleRegistry583_strata",
        "#print axioms FastTangleRegistry583.fastTangleRegistry583_total",
        "#print axioms UnconditionalFourColor583.fastTangleRegistry583_strata",
        "#print axioms UnconditionalFourColor583.fastTangleRegistry583_total",
        "#print axioms UnconditionalFourColor583.unavoidable_active583",
        "#print axioms UnconditionalFourColor583.four_color_spherical_583",
        "#print axioms UnconditionalFourColor583.four_color_planeMap_583",
        "#print axioms UnconditionalFourColor583.four_color_fintype_583",
        "#print axioms Route2Sub583.rules319_size_ok",
        "#print axioms Route2Sub583.mirrorPerm319_ok",
        "#print axioms Route2Sub583.rules319_valid_ok",
        "#print axioms Route2Sub583.rules319_neg_noR2_ok",
        "#print axioms Route2Sub583.extra38_from7_toGe7_ok",
        "#print axioms Route2Sub583.cp3_deg8_319_table_ok",
        "#print axioms Route2Sub583.signedH9_extract_319",
        "#print axioms SimpleGraph.SphericalMap.dartNet_φ319_eq_φ281_of_deg_lt_7",
        "#print axioms SimpleGraph.SphericalMap.deg_le_14_of_pos_319",
        "#print axioms KarpPure281.karp_c0_ok",
        "#print axioms KarpPure281.karp_c1_ok",
        "#print axioms KarpPure319.karp319_c2_ok",
        "#print axioms KarpPure281.karp_c3_ok",
    ]
    for dd in range(5, 15):
        ax_lines.append(f"#print axioms SignedH9D{dd:02d}_583.ok_embs")
        ax_lines.append(f"#print axioms SignedH9D{dd:02d}_583.ok_dp")
    ax_code = "\n".join(ax_lines) + "\n"

    env = os.environ.copy()
    env["LEAN_PATH"] = lp
    res = subprocess.run(["nice", "-n", "5", str(LEAN), "--stdin"], input=ax_code, env=env, text=True, capture_output=True)
    combined = res.stdout + "\n" + res.stderr
    if res.returncode != 0 or "error:" in combined.lower() or "sorryAx" in combined:
        sys.stderr.write(combined)
        sys.exit("FAIL: Lean kernel error or sorryAx detected in #print axioms audit!")

    by_thm: dict[str, list[str]] = {}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", combined):
        by_thm[name] = []
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", combined, re.S):
        by_thm[name] = [a.strip() for a in raw.replace("\n", " ").split(",") if a.strip()]

    assert by_thm.get("Route2Sub583.active583_card_eq_583") == [], (
        f"FAIL: Expected [] axioms on Route2Sub583.active583_card_eq_583, got {by_thm.get('Route2Sub583.active583_card_eq_583')}"
    )
    assert by_thm.get("UnconditionalFourColor583.active583_card_eq_583") == [], (
        f"FAIL: Expected [] axioms on active583_card_eq_583, got {by_thm.get('UnconditionalFourColor583.active583_card_eq_583')}"
    )

    expected_pure = [
        "Route2Sub583.active583_card_eq_583",
        "UnconditionalFourColor583.active583_card_eq_583",
        "KarpPure281.karp_c0_ok",
        "KarpPure281.karp_c1_ok",
        "KarpPure319.karp319_c2_ok",
        "KarpPure281.karp_c3_ok",
    ] + [f"SignedH9D{d:02d}_583.ok_dp" for d in (5, 6, 7, 8, 9, 10, 11, 13, 14)]

    expected_constructive = [
        "PureCerts583.dcSuper_ccert_ok",
        "Route2Sub583.rules319_size_ok",
        "Route2Sub583.mirrorPerm319_ok",
        "Route2Sub583.rules319_valid_ok",
        "Route2Sub583.rules319_neg_noR2_ok",
        "Route2Sub583.extra38_from7_toGe7_ok",
        "Route2Sub583.cp3_deg8_319_table_ok",
        "SignedH9D12_583.ok_dp",
    ] + [f"SignedH9D{d:02d}_583.ok_embs" for d in range(5, 15)]

    expected_std = [
        "four_color_euler_583",
        "four_color_planar_583",
        "VerifiedRot583.dcSuper_verifyEmbPure_25_ok",
        "FastTangleRegistry583.fastTangleRegistry583_strata",
        "FastTangleRegistry583.fastTangleRegistry583_total",
        "UnconditionalFourColor583.fastTangleRegistry583_strata",
        "UnconditionalFourColor583.fastTangleRegistry583_total",
        "UnconditionalFourColor583.unavoidable_active583",
        "UnconditionalFourColor583.four_color_spherical_583",
        "UnconditionalFourColor583.four_color_planeMap_583",
        "UnconditionalFourColor583.four_color_fintype_583",
        "Route2Sub583.signedH9_extract_319",
        "SimpleGraph.SphericalMap.dartNet_φ319_eq_φ281_of_deg_lt_7",
        "SimpleGraph.SphericalMap.deg_le_14_of_pos_319",
    ]

    for thm in expected_pure:
        assert thm in by_thm, f"FAIL: Missing axiom output for {thm}"
        assert set(by_thm[thm]) <= PURE_PROPEXT, f"FAIL: Pure-kernel theorem {thm} had unexpected axioms {by_thm[thm]}"
    for thm in expected_constructive:
        assert thm in by_thm, f"FAIL: Missing axiom output for {thm}"
        assert set(by_thm[thm]) <= CONSTRUCTIVE_AXIOMS, f"FAIL: Constructive theorem {thm} had unexpected axioms {by_thm[thm]}"
    for thm in expected_std:
        assert thm in by_thm, f"FAIL: Missing axiom output for {thm}"
        assert set(by_thm[thm]) <= STD_AXIOMS, f"FAIL: Standard theorem {thm} had unexpected axioms {by_thm[thm]}"

    print(f"  [PASS] Audited {len(by_thm)} theorem footprints (0 sorryAx, 0 native_decide, 0 ofReduceBool, 0 custom axioms).")
    print(f"  [PASS] `active583_card_eq_583`: {by_thm['UnconditionalFourColor583.active583_card_eq_583']} (0 axioms!)")
    print(f"  [PASS] `PureCerts583.dcSuper_ccert_ok` (cid=633, r=14, m=9): {sorted(by_thm['PureCerts583.dcSuper_ccert_ok'])}")
    print(f"  [PASS] `fastTangleRegistry583_strata` (225 D + 358 C): {sorted(by_thm['FastTangleRegistry583.fastTangleRegistry583_strata'])}")
    print(f"  [PASS] `fastTangleRegistry583_total` (583): {sorted(by_thm['FastTangleRegistry583.fastTangleRegistry583_total'])}")
    print(f"  [PASS] `Rules319Data` + `KarpPure319`: <= {sorted(CONSTRUCTIVE_AXIOMS)}")
    print("  [PASS] All 10/10 active-583 degree certs (`SignedH9D05_583..14_583`): constructive (`<= {propext, Quot.sound}`, 9/10 `ok_dp` `<= {propext}`).")
    print(f"  [PASS] `four_color_euler_583`: {sorted(by_thm['four_color_euler_583'])}")
    print(f"  [PASS] `four_color_planar_583`: {sorted(by_thm['four_color_planar_583'])}")

    print("\n=== [5/6] Scanning All Transitive Local Sources for Forbidden Constructs ===")
    patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
        ("unsafe", re.compile(r"\bunsafe\b")),
        ("@[extern", re.compile(r"@\[[^\]]*\bextern\b")),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
        ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
        ("trustCompiler", re.compile(r"\btrustCompiler\b")),
        ("reduceBool", re.compile(r"\breduceBool\b")),
    ]
    hits = []
    for mod, (src, _) in sorted(visited.items()):
        cleaned = strip_lean_comments_and_strings(src.read_text(encoding="utf-8"))
        for label, pat in patterns:
            if pat.search(cleaned):
                hits.append((mod, str(src), label))
    assert not hits, f"FAIL: Forbidden constructs found in active cone: {hits[:10]}"
    print(f"  [PASS] Scanned {len(visited)} active `.lean` files ({total_loc:,} LOC): 0 forbidden constructs.")

    print("\n=== [6/6] Checking Baseline & Sibling Tree Hygiene (`FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`, `Papers/`, `lean584/`, `lean585/`, `route1_586_kernel/`) ===")
    g_res = subprocess.run(
        [
            "git",
            "status",
            "--short",
            "--",
            "FourColor/",
            "SimpleGraph/",
            "Challenge.lean",
            "referee_kit/",
            "Papers/",
            "NewIdeas/active_spine/route1_586_kernel/",
            "NewIdeas/active_spine/route2_sub586_extremal/lean585/",
            "NewIdeas/active_spine/route2_sub586_extremal/sub584_bundle/lean584/",
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    assert g_res.stdout.strip() == "", f"FAIL: Tracked baseline or sibling files modified:\n{g_res.stdout}"
    print("  [PASS] Zero modifications in tracked baseline, `route1_586_kernel/`, `lean585/`, and `lean584/` directories.")

    summary = {
        "N": 583,
        "D": 225,
        "C": 358,
        "rsst_kept": 582,
        "custom_added": [{"cid": 633, "pid": 5700, "name": "dc_super_270_r14_m9", "ring": 14, "m": 9, "eqI": [[0, 1]]}],
        "dropped_from_586": [167, 295, 299, 315],
        "below_rsst_633": 50,
        "schemas": 163,
        "rules": 319,
        "extra_positive_deg7_rules": 38,
        "reused_degree_certs_without_recompile": [5, 6],
        "recompiled_degree_certs": [7, 8, 9, 10, 11, 12, 13, 14],
        "transitive_local_modules": len(visited),
        "transitive_local_loc": total_loc,
        "cone_buckets": buckets,
        "axioms_euler_583": sorted(by_thm["four_color_euler_583"]),
        "axioms_planar_583": sorted(by_thm["four_color_planar_583"]),
        "axioms_active583_card": by_thm["UnconditionalFourColor583.active583_card_eq_583"],
        "all_6_gates_passed": True,
    }
    (LEAN583_DIR / "audit_583_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("\n=== ALL 6/6 ZERO-TRUST KERNEL AUDIT GATES PASSED FOR 583-CONFIGURATION 4CT (`EXIT 0`) ===")


if __name__ == "__main__":
    main()
