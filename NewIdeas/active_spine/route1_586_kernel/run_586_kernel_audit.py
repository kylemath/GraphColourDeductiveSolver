#!/usr/bin/env python3
"""
Standalone Zero-Trust Kernel Audit for the 586-Configuration Four-Color Theorem (`Main586.lean`).

Checks six independent gates without relying on cached claims or touching baseline files:
  [1/6] Pure-Mathlib statement gate (`FourColor/Statements.lean` imports ONLY untouched upstream Mathlib).
  [2/6] Full transitive local import cone resolution + `.olean` freshness check (0 stale `.olean`s)
        + strict isolation check (0 `633` discharging, reducibility, or main modules imported).
  [3/6] Strict `Lean.Expr.equal + levelParams` comparator (`Challenge.lean` <-> `Main586.lean`).
  [4/6] Untruncated `#print axioms` audit across top-level theorems, `active586_card_eq_586`,
        `unavoidable_active586`, `Rules281Data`, `KarpPure281`, and all `10/10` degree certificates
        (`SignedH9Deg05..14`) — strictly 0 `sorryAx`, 0 `native_decide`, 0 `ofReduceBool`,
        0 `trustCompiler`, 0 custom axioms.
  [5/6] Comment-stripped forbidden-construct hygiene scan across EVERY `.lean` file in `Main586`'s
        entire transitive local cone (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`,
        `@[extern`, `implemented_by`, `ofReduceBool`, `trustCompiler`, `reduceBool`).
  [6/6] Re-verification that `git status --short` shows 0 modified tracked baseline files
        (`FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`, `Papers/`).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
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

DISALLOWED_633_PROOF_MODS = {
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
}


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean line comments, nested block comments, and string literals for accurate keyword scanning."""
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
    """Return (lean_src, olean_path) for a local module name, or None if external (Mathlib/Lean/Init/Std)."""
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
    build_586 = SCRIPT_DIR / ".build"
    lp = f"{build_586}:{lp_base}"

    print("\n=== [2/6] Resolving Transitive Local Cone, `.olean` Freshness & Strict `633` Proof Isolation ===")
    # Order matches LEAN_PATH precedence for local sources
    search_dirs: list[tuple[Path, Path]] = [
        (SCRIPT_DIR, build_586),
        (REPO_ROOT / "FourColor", REPO_ROOT / "FourColor" / ".build"),
        (REPO_ROOT / "FourColor" / "Discharging", REPO_ROOT / "FourColor" / "Discharging" / ".build"),
        (REPO_ROOT / "FourColor" / "Immersion", REPO_ROOT / "FourColor" / "Immersion" / ".build"),
        (REPO_ROOT / "FourColor" / "Tangles", REPO_ROOT / "FourColor" / "Tangles" / ".build"),
        (REPO_ROOT / "SimpleGraph", REPO_ROOT / "FourColor" / ".build_deps" / "Mathlib" / "Combinatorics" / "SimpleGraph"),
        (REPO_ROOT, REPO_ROOT / "FourColor" / ".build_deps"),
    ]

    visited: dict[str, tuple[Path, Path]] = {}
    queue = ["Main586"]
    while queue:
        mod = queue.pop(0)
        if mod in visited:
            continue
        res = resolve_local_module(mod, search_dirs)
        if res is None:
            # Handle Mathlib.Combinatorics.SimpleGraph.PlaneMap.* local overrides in SimpleGraph/
            if mod.startswith("Mathlib.Combinatorics.SimpleGraph."):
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
    bad_633 = []
    buckets = {"route1_586_kernel": 0, "FourColor_Tangles_and_PureCerts": 0, "FourColor_Immersion": 0, "FourColor_Discharging_shared": 0, "FourColor_core": 0, "SimpleGraph_local": 0}
    total_loc = 0

    for mod, (src, olean) in sorted(visited.items()):
        total_loc += len(src.read_text(encoding="utf-8").splitlines())
        if (
            mod in DISALLOWED_633_PROOF_MODS
            or mod.startswith("H9Deg")
            or (mod.startswith("PureCerts") and not mod.startswith("PureCerts586_"))
        ):
            bad_633.append(mod)
        if not olean.is_file():
            missing_olean.append((mod, str(olean)))
        elif src.stat().st_mtime > olean.stat().st_mtime + 0.01:
            stale.append((mod, str(src), str(olean)))

        s_str = str(src)
        if str(SCRIPT_DIR) in s_str:
            buckets["route1_586_kernel"] += 1
        elif "FourColor/Tangles" in s_str:
            buckets["FourColor_Tangles_and_PureCerts"] += 1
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
    assert not bad_633, f"FAIL: Disallowed 633 proof/main imports in Main586 cone: {bad_633}"
    print(f"  [PASS] Transitive local cone: {len(visited)} modules ({total_loc:,} LOC), 0 missing `.olean`, 0 stale `.olean`.")
    print(f"  [PASS] Zero `633` discharging/reducibility/main modules imported: bad_633 = [].")
    print(f"  [INFO] Cone breakdown: {buckets}")

    print("\n=== [3/6] Checking Strict `Lean.Expr.equal + levelParams` (`Challenge.lean` <-> `Main586.lean`) ===")
    with tempfile.TemporaryDirectory() as tmpd:
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tmpd}:{lp}"
        c_olean = os.path.join(tmpd, "ChallengeAuditTmp586.olean")
        subprocess.run(
            [str(LEAN), "-R", str(REPO_ROOT), "-o", c_olean, str(REPO_ROOT / "Challenge.lean")],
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
    (`four_color_euler, `four_color_euler_586),
    (`four_color_planar, `four_color_planar_586)
  ]
  for (cName, sName) in pairs do
    let (clp, ct) ← getDecl `ChallengeAuditTmp586 cName
    let (slp, st) ← getDecl `Main586 sName
    if clp != slp || !(Expr.equal ct st) then
      throw <| IO.userError s!"Expr.equal mismatch: {{cName}} vs {{sName}}"
    IO.println s!"  [PASS] Challenge.{{cName}} == Main586.{{sName}} (strict Expr.equal + levelParams)"
  -- Exact kernel constant-level DFS confirming ZERO dependency on 633 discharging OR reducibility constants
  initSearchPath (← findSysroot) ("{tmpd}:{lp}".splitOn ":" |>.map System.FilePath.mk)
  let env ← importModules #[{{ module := `Main586 }}] {{}}
  let mut seen : NameSet := {{}}
  let mut stack : List Name := [
    `four_color_euler_586,
    `four_color_planar_586,
    `UnconditionalFourColor586.unavoidable_active586,
    `FastTangleRegistry586.fastTangleRegistry586_strata,
    `FastTangleRegistry586.fastTangleRegistry586_total
  ]
  let mut badConsts : List Name := []
  let badNeedles : List String := [
    "rules66", "schemas35", "cpVal66", "KarpPure66", "H9Deg",
    "UnconditionalDischarging633", "DischargingSoundness",
    "UnconditionalFourColor.", "sphericalMap_four_color", "FourColor.Main.",
    "VerifiedRot633", "VerifiedRotPure633", "RotSpecs633", "rotSpecs633",
    "FastTangleRegistry633", "FastTangleCerts633", "PureCerts633",
    "fastTangleRegistry633", "verifiedRot633", "allSpecs633_ok"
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
    throw <| IO.userError s!"Disallowed 633 proof constants referenced in kernel proof: {{badConsts}}"
  IO.println s!"  [PASS] Exact kernel constant-level DFS ({{seen.size}} transitive constants): 0 references to 633 discharging or reducibility proof constants."
"""
        res = subprocess.run([str(LEAN), "--stdin"], input=comp_code, env=env, text=True, capture_output=True)
        if res.returncode != 0:
            sys.stderr.write(res.stdout + "\n" + res.stderr + "\n")
            sys.exit(1)
        print(res.stdout.strip())

    print("\n=== [4/6] Running Untruncated `#print axioms` Audit on `Main586` & All `10/10` Degree Certs ===")
    ax_code = """
import Main586
import KarpPure281

#print axioms four_color_euler_586
#print axioms four_color_planar_586
#print axioms UnconditionalFourColor586.active586_card_eq_586
#print axioms FastTangleRegistry586.fastTangleRegistry586_strata
#print axioms FastTangleRegistry586.fastTangleRegistry586_total
#print axioms UnconditionalFourColor586.fastTangleRegistry586_strata
#print axioms UnconditionalFourColor586.fastTangleRegistry586_total
#print axioms UnconditionalFourColor586.unavoidable_active586
#print axioms UnconditionalFourColor586.four_color_spherical_586
#print axioms UnconditionalFourColor586.four_color_planeMap_586
#print axioms UnconditionalFourColor586.four_color_fintype_586
#print axioms Route1Proto586.rules281_size_ok
#print axioms Route1Proto586.mirrorPerm281_ok
#print axioms Route1Proto586.rules281_valid_ok
#print axioms Route1Proto586.rules281_neg_noR2_ok
#print axioms Route1Proto586.tail_eliminates_deg_ge_15
#print axioms KarpPure281.karp_c0_ok
#print axioms KarpPure281.karp_c1_ok
#print axioms KarpPure281.karp_c2_ok
#print axioms KarpPure281.karp_c3_ok
#print axioms SignedH9D05.ok_embs
#print axioms SignedH9D05.ok_dp
#print axioms SignedH9D06.ok_embs
#print axioms SignedH9D06.ok_dp
#print axioms SignedH9D07.ok_embs
#print axioms SignedH9D07.ok_dp
#print axioms SignedH9D08.ok_embs
#print axioms SignedH9D08.ok_dp
#print axioms SignedH9D09.ok_embs
#print axioms SignedH9D09.ok_dp
#print axioms SignedH9D10.ok_embs
#print axioms SignedH9D10.ok_dp
#print axioms SignedH9D11.ok_embs
#print axioms SignedH9D11.ok_dp
#print axioms SignedH9D12.ok_embs
#print axioms SignedH9D12.ok_dp
#print axioms SignedH9D13.ok_embs
#print axioms SignedH9D13.ok_dp
#print axioms SignedH9D14.ok_embs
#print axioms SignedH9D14.ok_dp
"""
    env = os.environ.copy()
    env["LEAN_PATH"] = lp
    res = subprocess.run([str(LEAN), "--stdin"], input=ax_code, env=env, text=True, capture_output=True)
    combined = res.stdout + "\n" + res.stderr
    if res.returncode != 0 or "error:" in combined.lower() or "sorryAx" in combined:
        sys.stderr.write(combined)
        sys.exit("FAIL: Lean kernel error or sorryAx detected in #print axioms audit!")

    by_thm: dict[str, list[str]] = {}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", combined):
        by_thm[name] = []
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", combined, re.S):
        by_thm[name] = [a.strip() for a in raw.replace("\n", " ").split(",") if a.strip()]

    expected_pure = [
        "UnconditionalFourColor586.active586_card_eq_586",
        "KarpPure281.karp_c0_ok",
        "KarpPure281.karp_c1_ok",
        "KarpPure281.karp_c2_ok",
        "KarpPure281.karp_c3_ok",
    ] + [f"SignedH9D{d:02d}.{k}" for d in range(5, 15) for k in ("ok_embs", "ok_dp")]

    expected_constructive = [
        "Route1Proto586.rules281_size_ok",
        "Route1Proto586.mirrorPerm281_ok",
        "Route1Proto586.rules281_valid_ok",
        "Route1Proto586.rules281_neg_noR2_ok",
        "Route1Proto586.tail_eliminates_deg_ge_15",
    ]

    expected_std = [
        "four_color_euler_586",
        "four_color_planar_586",
        "FastTangleRegistry586.fastTangleRegistry586_strata",
        "FastTangleRegistry586.fastTangleRegistry586_total",
        "UnconditionalFourColor586.fastTangleRegistry586_strata",
        "UnconditionalFourColor586.fastTangleRegistry586_total",
        "UnconditionalFourColor586.unavoidable_active586",
        "UnconditionalFourColor586.four_color_spherical_586",
        "UnconditionalFourColor586.four_color_planeMap_586",
        "UnconditionalFourColor586.four_color_fintype_586",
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
    print(f"  [PASS] `active586_card_eq_586`: {by_thm['UnconditionalFourColor586.active586_card_eq_586']}")
    print(f"  [PASS] `fastTangleRegistry586_strata` (227 D + 359 C): {sorted(by_thm['FastTangleRegistry586.fastTangleRegistry586_strata'])}")
    print(f"  [PASS] `fastTangleRegistry586_total` (586): {sorted(by_thm['FastTangleRegistry586.fastTangleRegistry586_total'])}")
    print(f"  [PASS] All 10/10 degree certs (`SignedH9D05..14`) + `KarpPure281`: strictly <= {{propext}}.")
    print(f"  [PASS] `Rules281Data` structural theorems: strictly <= {{propext, Quot.sound}} (0 Classical.choice).")
    print(f"  [PASS] `four_color_euler_586`: {sorted(by_thm['four_color_euler_586'])}")
    print(f"  [PASS] `four_color_planar_586`: {sorted(by_thm['four_color_planar_586'])}")
    print(f"  [PASS] `unavoidable_active586`: {sorted(by_thm['UnconditionalFourColor586.unavoidable_active586'])}")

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

    print("\n=== [6/6] Checking Baseline Tree Hygiene (`FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`, `Papers/`) ===")
    g_res = subprocess.run(
        ["git", "status", "--short", "--", "FourColor/", "SimpleGraph/", "Challenge.lean", "referee_kit/", "Papers/"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    assert g_res.stdout.strip() == "", f"FAIL: Tracked baseline files modified:\n{g_res.stdout}"
    print("  [PASS] Zero modifications in tracked baseline directories.")

    print("\n=== ALL 6/6 ZERO-TRUST KERNEL AUDIT GATES PASSED FOR 586-CONFIGURATION 4CT ===")


if __name__ == "__main__":
    main()
