#!/usr/bin/env python3
"""
Zero-Trust Axiom Footprint & Pure-Kernel Audit for Paper 6's Lean 4 Module
(`NewIdeas/active_spine/pathway_a_positivity/verify_lean_sp2u_hilbert.py`)
==========================================================================

Three Zero-Trust Gates (`EXIT 0`):
  [GATE 1] Forbidden-token & zero-import source scan: ZERO `import`, ZERO `sorry`,
           ZERO `native_decide`, and ZERO custom `axiom ` declarations.
  [GATE 2] Full Lean 4 pure-kernel typecheck (`lean` single-process) on
           `SymplecticHilbertPositivity.lean` + `#print axioms` on all 14 headline theorems.
  [GATE 3] Strict axiom footprint verification: every one of the 14 headline theorems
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
LEAN_PATH = HERE / "lean_sp2u_hilbert" / "SymplecticHilbertPositivity.lean"

HEADLINE_THEOREMS: list[str] = [
    "SymplecticHilbertPositivity.brauer_orbit_synthesis_k2_k3_k4",
    "SymplecticHilbertPositivity.k4_s4_equivariance_and_schur_diagonalization",
    "SymplecticHilbertPositivity.k4_universal_hilbert_pos_def_all_pos_rat",
    "SymplecticHilbertPositivity.k4_Q6_det_factorization_and_nullspace_deriv_pd",
    "SymplecticHilbertPositivity.k4_sl_lambda_lorentzian_defect",
    "SymplecticHilbertPositivity.k5_s5_gelfand_tsetlin_block_diagonalization",
    "SymplecticHilbertPositivity.k5_universal_gt_blocks_pos_def_all_pos_rat",
    "SymplecticHilbertPositivity.k6_brauer_submatrix_ghost_at_u1_restored_above_u2",
    "SymplecticHilbertPositivity.k6_weyl_hook_eigenmode_roots",
    "SymplecticHilbertPositivity.euler_planar_cubic_cyclic_cut_ceiling",
    "SymplecticHilbertPositivity.blanusa1_4cut_kempe_orthogonality_and_excess",
    "SymplecticHilbertPositivity.boundary_cone_snarks_require_strict_excess",
    "SymplecticHilbertPositivity.chmutov_top2_and_d2_b2_positivity_universal",
    "SymplecticHilbertPositivity.five_connected_complete_square_and_b811_i6c_exclusion",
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

    (HERE / "lean_sp2u_hilbert" / "paper6_lean_audit_time.txt").write_text(f"{dt:.2f}\n", encoding="utf-8")
    print(f"\n[GATE 3 PASS] ALL {len(HEADLINE_THEOREMS)}/14 HEADLINE THEOREMS IN {LEAN_PATH.name} PASSED (0 sorry, 0 native_decide, {dt:.2f}s)!")


if __name__ == "__main__":
    main()
