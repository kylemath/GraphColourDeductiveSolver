#!/usr/bin/env python3
"""
Standalone Pure-Kernel Lean 4 Concrete Certificate Instantiator & Verifier for Paper 3.
Strictly isolated inside `paper3_final_closure/` (imports `SteinbergerAllDegSpine` read-only!).

Reads `paper3_certified_summary.json`, generates `Paper3ConcreteCert.lean` with concrete exact-Z
theorems matching the certified `raw_max_5g_int`, `d15_ub_int < 0`, `3` crown minima `>= 0`,
and exact Dantzig-Wolfe rational weights (`sum == D_A`), compiles via `lean -j 1`, and audits
`#print axioms` <= `{propext, Classical.choice, Quot.sound}` (`0 sorry, 0 native_decide`).
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

P3 = Path(__file__).resolve().parent
ALLDEG = P3.parent
REPO_ROOT = ALLDEG.parents[3]
sys.path.insert(0, str(ALLDEG))
import verify_lean_steinberger_spine as vls

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    t0 = time.time()
    sum_path = P3 / "paper3_certified_summary.json"
    assert sum_path.exists(), f"Missing {sum_path}; run certify_paper3_exact_int.py first!"
    s = json.loads(sum_path.read_text(encoding="utf-8"))

    m5g = int(s["HB_zone"]["raw_max_5g_int"])
    scale_hb = int(s["scale_fin"])
    scale_i = int(s["scale_i"])
    mult = int(s["mult"])
    min8 = int(s["face_crowns"]["min_8BB_Z"])
    min9 = int(s["face_crowns"]["min_9BB_Z"])
    minb = int(s["face_crowns"]["min_BBB_Z"])
    max_q_i = max(
        int(s["I_zone"]["max_q_nonlifted_Z"]),
        int(s["I_zone"]["max_q_lifted_Z"]),
        int(s["I_zone"]["max_q_reopened_Z"]),
    )
    dw_den = int(s["I_zone"]["dw_alpha_den"])
    dw_nums = [int(ai) for _, ai in s["I_zone"]["active_dw_eps"]]
    assert sum(dw_nums) == dw_den and all(v > 0 for v in dw_nums)

    lean_src = f"""import SteinbergerAllDegSpine

namespace Paper3ConcreteCert

open SteinbergerAllDeg

def certRawMax5g : ℤ := {m5g}
def certMin8BB : ℤ := {min8}
def certMin9BB : ℤ := {min9}
def certMinBBB : ℤ := {minb}
def certMaxQI : ℤ := {max_q_i}
def certDwDen : ℤ := {dw_den}
def certDwNums : List ℤ := [{", ".join(str(x) for x in dw_nums)}]

theorem cert_scale_consistent :
    ({scale_hb} : ℤ) = scaleHB ∧ ({mult} : ℤ) = scaleMult ∧ ({scale_i} : ℤ) = scaleI := by
  decide

theorem cert_d15_tail_strict_neg (d : ℤ) (hd : 15 ≤ d) :
    (6 - d) * scaleHB + d * certRawMax5g < 0 :=
  high_degree_tail_strict_neg scaleHB certRawMax5g d (by decide)
    (by unfold scaleHB certRawMax5g; omega) hd

theorem cert_three_crowns_nonneg :
    0 ≤ certMin8BB ∧ 0 ≤ certMin9BB ∧ 0 ≤ certMinBBB := by
  unfold certMin8BB certMin9BB certMinBBB
  omega

theorem cert_I_tiles_strict_neg : certMaxQI < 0 := by
  unfold certMaxQI
  omega

theorem cert_dw_weights_valid :
    certDwNums.sum = certDwDen ∧ ∀ a ∈ certDwNums, 0 ≤ a := by
  decide

end Paper3ConcreteCert
"""
    cert_lean = P3 / "Paper3ConcreteCert.lean"
    cert_lean.write_text(lean_src, encoding="utf-8")

    # Hygiene scan
    code = vls.strip_lean_comments(lean_src)
    for pat in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bunsafe\b", r"implemented_by"):
        assert re.search(pat, code) is None, f"Forbidden construct {pat}"

    # Compile with lean -j 1
    lean_bin, env = vls.setup_lean_env()
    build_p3 = P3 / ".lean_build"
    build_p3.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = f"{build_p3}:{env['LEAN_PATH']}"
    olean = build_p3 / "Paper3ConcreteCert.olean"
    r = subprocess.run(["nice", "-n", "10", lean_bin, "-j", "1", f"--root={P3}", "-o", str(olean), str(cert_lean)],
                       env=env, capture_output=True, text=True)
    assert r.returncode == 0 and not r.stdout.strip() and not r.stderr.strip(), f"Compile failed:\n{r.stdout}\n{r.stderr}"

    thms = [
        "Paper3ConcreteCert.cert_scale_consistent",
        "Paper3ConcreteCert.cert_d15_tail_strict_neg",
        "Paper3ConcreteCert.cert_three_crowns_nonneg",
        "Paper3ConcreteCert.cert_I_tiles_strict_neg",
        "Paper3ConcreteCert.cert_dw_weights_valid",
    ]
    audit_src = "import Paper3ConcreteCert\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(audit_src); tf_path = Path(tf.name)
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
            axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
            assert not (axs - ALLOWED_AXIOMS), f"Disallowed axioms: {axs - ALLOWED_AXIOMS}"
            checked += 1
    assert checked == len(thms)
    print(f"PASS_PAPER3_CONCRETE_LEAN: {checked}/{len(thms)} concrete theorems verified pure-kernel (0 sorry, 0 native_decide) [{time.time()-t0:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
