#!/usr/bin/env python3
"""
Zero-Trust Axiom Footprint & Pure-Kernel Audit for `UnconditionalI6CB2AndFanoE6.lean`
(`NewIdeas/active_spine/pathway_a_positivity/verify_lean_i6c_b2_and_fano.py`)
=====================================================================================

Three Zero-Trust Gates (`EXIT 0`):
  [GATE 1] Forbidden-token & zero-import source scan: ZERO `import`, ZERO `sorry`,
           ZERO `native_decide`, and ZERO custom `axiom ` declarations.
  [GATE 2] Full Lean 4 pure-kernel typecheck (`lean` single-process) on
           `UnconditionalI6CB2AndFanoE6.lean` + `#print axioms` on all 10 headline theorems.
  [GATE 3] Strict axiom footprint verification: every one of the 10 headline theorems
           depends ONLY on standard foundational axioms (`{}` or subset of
           `{propext, Quot.sound, Classical.choice}`).
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_PATH = HERE / "lean_i6c_b2_and_fano" / "UnconditionalI6CB2AndFanoE6.lean"

HEADLINE_THEOREMS: list[str] = [
    "UnconditionalI6CB2AndFanoE6.genus2_six_unit_master_identity",
    "UnconditionalI6CB2AndFanoE6.i6c_genus2_sharp_universal_ceiling_n_le_13",
    "UnconditionalI6CB2AndFanoE6.bell203_p6_corner_classification",
    "UnconditionalI6CB2AndFanoE6.i6c_genus2_all_odd_templates_n_ge_11_empty",
    "UnconditionalI6CB2AndFanoE6.quad_vt_shift12",
    "UnconditionalI6CB2AndFanoE6.unconditional_i6c_R2_delta2_b2_positivity",
    "UnconditionalI6CB2AndFanoE6.symplectic_wallach_staircase_k8_hook_law",
    "UnconditionalI6CB2AndFanoE6.catTree6_planar_vs_k33_twisted_brauer_sign_flip",
    "UnconditionalI6CB2AndFanoE6.choi_kim_e6_fano_k4_matroid_and_deg3_ghost",
    "UnconditionalI6CB2AndFanoE6.birkhoff_diamond_9orbit_hand_checkable_twocone_farkas",
    "UnconditionalI6CB2AndFanoE6.wheel7_single_orbit_twocone_farkas",
]

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_TOKENS = ["sorry", "native_decide", "axiom ", "import "]


def main() -> None:
    assert LEAN_PATH.exists(), f"Missing Lean module: {LEAN_PATH}"
    src = LEAN_PATH.read_text(encoding="utf-8")
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    no_comm = re.sub(r"--[^\n]*", "", no_block)
    for tok in FORBIDDEN_TOKENS:
        if tok in no_comm:
            raise AssertionError(f"[GATE 1 FAIL] Forbidden token {tok!r} found in {LEAN_PATH.name}!")
    print(f"[GATE 1 PASS] {LEAN_PATH.name} ({len(src.splitlines())} LOC): 0 imports, 0 sorry, 0 native_decide, 0 custom axioms.")

    checks = "\n".join(f"#print axioms {t}" for t in HEADLINE_THEOREMS)
    combined = src + "\n" + checks + "\n"
    t0 = time.perf_counter()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=True, encoding="utf-8") as tmp:
        tmp.write(combined)
        tmp.flush()
        proc = subprocess.run(["lean", tmp.name], capture_output=True, text=True, check=False)
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(f"[GATE 2 FAIL] Lean kernel check failed on {LEAN_PATH.name} (exit {proc.returncode})")

    out = proc.stdout
    print(f"[GATE 2 PASS] Pure Lean 4 kernel typechecked {len(HEADLINE_THEOREMS)} headline theorems in {dt:.2f}s:")
    for t in HEADLINE_THEOREMS:
        m_none = re.search(rf"'{re.escape(t)}' does not depend on any axioms", out)
        m_dep = re.search(rf"'{re.escape(t)}' depends on axioms: \[(.*?)\]", out, flags=re.S)
        if m_none:
            used: set[str] = set()
        elif m_dep:
            used = {a.strip() for a in m_dep.group(1).split(",") if a.strip()}
        else:
            raise AssertionError(f"[GATE 3 FAIL] Missing #print axioms output for {t} in:\n{out}")
        bad = used - ALLOWED_AXIOMS
        if bad:
            raise AssertionError(f"[GATE 3 FAIL] Theorem {t} depends on disallowed axioms: {bad}")
        ax_str = "{}" if not used else "{" + ", ".join(sorted(used)) + "}"
        print(f"  OK {t}  axioms={ax_str}")

    (HERE / "lean_i6c_b2_and_fano" / "i6c_b2_and_fano_lean_audit_time.txt").write_text(f"{dt:.2f}\n", encoding="utf-8")
    print(f"\n[GATE 3 PASS] ALL {len(HEADLINE_THEOREMS)}/{len(HEADLINE_THEOREMS)} HEADLINE THEOREMS IN {LEAN_PATH.name} PASSED (0 sorry, 0 native_decide, {dt:.2f}s)!")


if __name__ == "__main__":
    main()
