#!/usr/bin/env python3
"""Zero-trust axiom footprint audit for Paper 4's two standalone pure-kernel Lean 4 modules.

Verifies that every headline theorem in `ZhuangDodecahedronDisproof.lean` and `QuantumSnarkS70.lean`
uses ONLY standard foundational Lean axioms (at most `propext`, `Quot.sound`, `Classical.choice`)
and ZERO `sorryAx`, ZERO `Lean.ofReduceBool` (`native_decide`), and ZERO custom axioms.
"""
from __future__ import annotations

import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent

MODULES_AND_THEOREMS: list[tuple[Path, list[str]]] = [
    (
        HERE / "ZhuangDodecahedronDisproof.lean",
        [
            "ZhuangDodecahedronDisproof.all_unit_norm",
            "ZhuangDodecahedronDisproof.all_vertex_orth",
            "ZhuangDodecahedronDisproof.all_lines_distinct",
            "ZhuangDodecahedronDisproof.trivial_pu3_stabilizer_minors",
            "ZhuangDodecahedronDisproof.chiral_twin_disproof" if False else "ZhuangDodecahedronDisproof.chiral_twin_disjoint_components",
            "ZhuangDodecahedronDisproof.f11_root_valid",
            "ZhuangDodecahedronDisproof.jacR_rank_ge_87_f11",
            "ZhuangDodecahedronDisproof.jacI_rank_ge_85_f11",
            "ZhuangDodecahedronDisproof.case_II_framelock_only_10_tait",
        ],
    ),
    (
        HERE / "QuantumSnarkS70.lean",
        [
            "QuantumSnarkS70.s70_simple_cubic",
            "QuantumSnarkS70.s70_bridgeless",
            "QuantumSnarkS70.s70_girth_eq_5",
            "QuantumSnarkS70.s70_cyclic_5_connected",
            "QuantumSnarkS70.blockB_exhaustive_parity_flip",
            "QuantumSnarkS70.r5_embedding_valid",
            "QuantumSnarkS70.odd_5cycle_bool_contradiction",
            "QuantumSnarkS70.trig_4pi5_interval_certified",
            "QuantumSnarkS70.kantorovich_cert_valid",
        ],
    ),
]

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_TOKENS = ["sorry", "native_decide", "axiom "]


def main() -> None:
    total_thms = 0
    t_all = time.perf_counter()
    for path, thms in MODULES_AND_THEOREMS:
        src = path.read_text(encoding="utf-8")
        # Strip comments before checking forbidden tokens
        no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
        no_comm = re.sub(r"--[^\n]*", "", no_block)
        for tok in FORBIDDEN_TOKENS:
            if tok in no_comm:
                raise AssertionError(f"Forbidden token {tok!r} found in {path.name}!")

        checks = "\n".join(f"#print axioms {t}" for t in thms)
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
            raise SystemExit(f"Lean kernel check failed on {path.name} (exit {proc.returncode})")

        out = proc.stdout
        print(f"[{path.name}] {len(thms)} headline theorems kernel-checked in {dt:.2f}s:")
        for t in thms:
            m_none = re.search(rf"'{re.escape(t)}' does not depend on any axioms", out)
            m_dep = re.search(rf"'{re.escape(t)}' depends on axioms: \[(.*?)\]", out)
            if m_none:
                used: set[str] = set()
            elif m_dep:
                used = {a.strip() for a in m_dep.group(1).split(",") if a.strip()}
            else:
                raise AssertionError(f"Missing #print axioms output for {t} in:\n{out}")
            bad = used - ALLOWED_AXIOMS
            if bad:
                raise AssertionError(f"Theorem {t} depends on disallowed axioms: {bad}")
            ax_str = "{}" if not used else "{" + ", ".join(sorted(used)) + "}"
            print(f"  OK {t}  axioms={ax_str}")
            total_thms += 1

    dt_all = time.perf_counter() - t_all
    print(f"\nALL {total_thms} HEADLINE THEOREMS ACROSS BOTH PAPER 4 LEAN MODULES PASSED (0 sorry, 0 native_decide, {dt_all:.2f}s total)!")


if __name__ == "__main__":
    main()
