#!/usr/bin/env python3
"""
Zero-Trust Pure-Kernel Lean 4 Verifier for:
  1. `K6CrossPairingPositivity.lean` (9 headline theorems)
  2. `K6BrauerSynthesisAnd130dNoGo.lean` (9 headline theorems)
  3. `K6SubUnitaryCrossAndR130Tait.lean` (10 headline theorems)
(`NewIdeas/active_spine/pathway_a_positivity/verify_lean_k6_all_u_cross_and_nogo.py`)
=====================================================================================

Verifies across all three standalone zero-import modules:
  1. Zero `import`, `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by` in source.
  2. Clean standalone `lean` compilation (`EXIT 0`, zero errors).
  3. `#print axioms` audit on all 28 headline theorems (`propext`, `Quot.sound`,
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
LEAN_DIR = HERE / "lean_k6_all_u_cross_and_nogo"

MODULES_AND_THEOREMS: list[tuple[Path, str, list[str]]] = [
    (
        LEAN_DIR / "K6CrossPairingPositivity.lean",
        "k6_cross_pairing_lean_audit_time.txt",
        [
            "K6CrossPairingPositivity.cauchy_schwarz_int_vec",
            "K6CrossPairingPositivity.dual_functional_pos_of_cholesky_witness",
            "K6CrossPairingPositivity.lorentzian_cone_step_cs_universal",
            "K6CrossPairingPositivity.bilinear_pos_of_dual_sos_polarization",
            "K6CrossPairingPositivity.round1_wide_cone_antipodal_cross_pairing_negative",
            "K6CrossPairingPositivity.all_1089_seed_pairs_cross_pos_u1",
            "K6CrossPairingPositivity.all_132_depth1_in_cross_cone_and_33_seed_duals",
            "K6CrossPairingPositivity.all_6_sweep_ops_preserve_cross_cone_and_bilinear_pos",
            "K6CrossPairingPositivity.unconditional_all_depth_c6_noncommuting_cross_pairing_positivity",
        ],
    ),
    (
        LEAN_DIR / "K6BrauerSynthesisAnd130dNoGo.lean",
        "k6_brauer_nogo_lean_audit_time.txt",
        [
            "K6BrauerSynthesisAnd130dNoGo.brauer_12port_c6_synthesis_u1_and_u0",
            "K6BrauerSynthesisAnd130dNoGo.u0_c6_rank5_kempe_factorization",
            "K6BrauerSynthesisAnd130dNoGo.two_cone_multi_slemma_step_universal",
            "K6BrauerSynthesisAnd130dNoGo.two_cone_wide_antipodal_and_90deg_single_cone_obstruction",
            "K6BrauerSynthesisAnd130dNoGo.unconditional_all_depth_c6_u0_tait_cross_pairing_positivity",
            "K6BrauerSynthesisAnd130dNoGo.r130_closed_form_intersection_and_ghost_witnesses_all_u_in_0_2",
            "K6BrauerSynthesisAnd130dNoGo.universal_all_signature_single_lyapunov_nogo",
            "K6BrauerSynthesisAnd130dNoGo.multi_lorentzian_slemma_rank_obstruction",
            "K6BrauerSynthesisAnd130dNoGo.collatz_wielandt_multi_lorentzian_slemma_nogo",
        ],
    ),
    (
        LEAN_DIR / "K6SubUnitaryCrossAndR130Tait.lean",
        "k6_sub_unitary_tait_lean_audit_time.txt",
        [
            "K6SubUnitaryCrossAndR130Tait.quad_nonneg_mat_pos_of_pos_vecs",
            "K6SubUnitaryCrossAndR130Tait.conic_sum_dual_pos_of_split",
            "K6SubUnitaryCrossAndR130Tait.bilinear_pos_of_two_cone_tensor_dual_polarization",
            "K6SubUnitaryCrossAndR130Tait.kempe_deflated_two_cone_bilinear_pos_universal",
            "K6SubUnitaryCrossAndR130Tait.sub_unitary_u0_to_1_6_kempe_5d_tensor_dual_pos",
            "K6SubUnitaryCrossAndR130Tait.r130_u0_penrose_tait_rank15_parseval_isometry",
            "K6SubUnitaryCrossAndR130Tait.all_36_ops_intertwine_tait_and_preserve_k96_cone",
            "K6SubUnitaryCrossAndR130Tait.farkas_dual_planar_kempe_strict_zero_freeness",
            "K6SubUnitaryCrossAndR130Tait.unconditional_all_depth_r130_36op_asymmetric_tait_positivity",
            "K6SubUnitaryCrossAndR130Tait.r130_strict_i6c_hex01_perron_cherry_orthogonality_and_closed_cone_nogo",
        ],
    ),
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


def audit_module(lean_file: Path, time_filename: str, thms: list[str]) -> float:
    t0 = time.perf_counter()
    src = lean_file.read_text(encoding="utf-8")
    code = strip_comments(src)

    for kw in ("import ", "sorry", "admit", "native_decide", "implemented_by", "extern "):
        assert not re.search(rf"\b{re.escape(kw.strip())}\b", code), f"Forbidden keyword `{kw}` in {lean_file.name}!"
    assert not re.search(r"^\s*axiom\b", code, flags=re.MULTILINE), f"Custom `axiom` in {lean_file.name}!"

    audit_src = src + "\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(audit_src)
        tmp_path = Path(tf.name)
    try:
        res = subprocess.run(["lean", str(tmp_path)], capture_output=True, text=True, check=False)
        if res.returncode != 0:
            print(res.stdout)
            print(res.stderr)
            raise SystemExit(f"Lean kernel check failed on {lean_file.name} (rc={res.returncode})")
        out_txt = res.stdout + "\n" + res.stderr
    finally:
        tmp_path.unlink(missing_ok=True)

    for thm in thms:
        m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", out_txt)
        m_dep = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out_txt)
        assert m_none or m_dep, f"Missing `#print axioms` output for {thm}!\n{out_txt}"
        if m_dep:
            axs = {a.strip() for a in m_dep.group(1).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms on {thm}: {bad}"

    dt = round(time.perf_counter() - t0, 2)
    (LEAN_DIR / time_filename).write_text(f"{dt:.2f}\n", encoding="utf-8")
    print(f"  [PASS {lean_file.name}] {len(thms)}/{len(thms)} headline theorems verified [{dt}s]")
    return dt


def main() -> None:
    t_all = 0.0
    n_thms = 0
    for lean_file, t_name, thms in MODULES_AND_THEOREMS:
        t_all += audit_module(lean_file, t_name, thms)
        n_thms += len(thms)
    t_all = round(t_all, 2)
    (LEAN_DIR / "k6_all_u_cross_lean_audit_time.txt").write_text(f"{t_all:.2f}\n", encoding="utf-8")
    print(
        f"PASS_VERIFY_LEAN_K6_ALL_U_CROSS_AND_NOGO (EXIT 0): {n_thms}/{n_thms} "
        f"headline theorems across {len(MODULES_AND_THEOREMS)} zero-import modules verified with 0 sorry, 0 native_decide, 0 custom axioms [{t_all}s]"
    )


if __name__ == "__main__":
    main()
