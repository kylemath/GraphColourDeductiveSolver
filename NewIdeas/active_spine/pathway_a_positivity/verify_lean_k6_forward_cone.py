#!/usr/bin/env python3
"""
Zero-Trust Pure-Kernel Lean 4 Verifier for `K6ForwardConePositivity.lean`
(`NewIdeas/active_spine/pathway_a_positivity/verify_lean_k6_forward_cone.py`)
=============================================================================

Verifies:
  1. Zero `import`, `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by` in source.
  2. Clean standalone `lean` compilation (`EXIT 0`, zero errors).
  3. `#print axioms` audit on all 12 headline theorems (`propext`, `Quot.sound`,
     `Classical.choice` only — zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

os.environ["OMP_NUM_THREADS"] = "1"

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "lean_k6_forward_cone" / "K6ForwardConePositivity.lean"

HEADLINE_THEOREMS = [
    "K6ForwardConePositivity.pent2_hex33_all_six_eigenvalues_pos_all_u_pos",
    "K6ForwardConePositivity.r_and_pent2_phi_channel_dominance_all_u_pos",
    "K6ForwardConePositivity.monotone_fiber_dominance_all_depths",
    "K6ForwardConePositivity.vulcan_extremal_3arc_ratio_exact",
    "K6ForwardConePositivity.quadForm_ge_sumSq_of_borderSymmDiagDom",
    "K6ForwardConePositivity.quadForm_scaled_ge_sumSq_of_checkSosDiagDom",
    "K6ForwardConePositivity.dot_matVec_trans",
    "K6ForwardConePositivity.lorentzian_cone_step_universal",
    "K6ForwardConePositivity.c6_h_dominates_lorentzian_cone",
    "K6ForwardConePositivity.all_33_planar_seeds_in_forward_cone",
    "K6ForwardConePositivity.all_6_sweep_ops_preserve_forward_cone",
    "K6ForwardConePositivity.unconditional_all_depth_c6_annular_sweep_positivity",
]

AUX_NONVACUITY_THEOREMS = [
    "K6ForwardConePositivity.c6_h1_indefinite_adversarial_witness",
]

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if i + 1 < n and src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and i + 1 < n and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def main() -> None:
    t0 = time.perf_counter()
    src = LEAN_FILE.read_text(encoding="utf-8")
    code = strip_comments(src)

    for kw in ("import ", "sorry", "admit", "native_decide", "implemented_by", "extern "):
        assert not re.search(rf"\b{re.escape(kw.strip())}\b", code), f"Forbidden keyword `{kw}` found!"
    assert not re.search(r"^\s*axiom\b", code, flags=re.MULTILINE), "Custom `axiom` found!"

    audited_thms = HEADLINE_THEOREMS + AUX_NONVACUITY_THEOREMS
    audit_src = src + "\n" + "\n".join(f"#print axioms {t}" for t in audited_thms) + "\n"
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(audit_src)
        tmp_path = Path(tf.name)
    try:
        res = subprocess.run(["lean", str(tmp_path)], capture_output=True, text=True, check=False)
        if res.returncode != 0:
            print(res.stdout)
            print(res.stderr)
            raise SystemExit(f"Lean kernel check failed (rc={res.returncode})")
        out_txt = res.stdout + "\n" + res.stderr
    finally:
        tmp_path.unlink(missing_ok=True)

    for thm in audited_thms:
        m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", out_txt)
        m_dep = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out_txt)
        assert m_none or m_dep, f"Missing `#print axioms` output for {thm}!\n{out_txt}"
        if m_dep:
            axs = {a.strip() for a in m_dep.group(1).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms on {thm}: {bad}"

    dt = round(time.perf_counter() - t0, 2)
    (HERE / "lean_k6_forward_cone" / "k6_forward_cone_lean_audit_time.txt").write_text(
        f"{dt:.2f}\n", encoding="utf-8"
    )
    print(
        f"PASS_VERIFY_LEAN_K6_FORWARD_CONE (EXIT 0): {len(HEADLINE_THEOREMS)}/{len(HEADLINE_THEOREMS)} "
        f"headline theorems verified with 0 imports, 0 sorry, 0 native_decide, 0 custom axioms [{dt}s]"
    )


if __name__ == "__main__":
    main()
