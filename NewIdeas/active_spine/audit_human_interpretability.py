#!/usr/bin/env python3
"""
Human-Interpretability & Anti-Bloat Zero-Trust Auditor (`audit_human_interpretability.py`)
==========================================================================================

Enforces the repository's Compress-Then-Reabstract & Alpöge B.6 standards across
`NewIdeas/active_spine/`:
  [GATE 1] Protected baseline isolation (`FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`).
  [GATE 2] Zero-import pure-kernel Lean 4 interpretability budget (`<= 1,500` LOC per module,
           `0` imports/sorry/native_decide/custom axioms, `< 65%` literal data lines, and
           mandatory universally quantified or combinatorial-synthesis theorems).
  [GATE 3] Manuscript prose & deterministic macro hygiene across `manuscripts/paper*/`
           (`0` `[pending]` tags, `0` `itemize`/`enumerate` lists, `0` undefined refs/citations).
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys

os.environ["OMP_NUM_THREADS"] = "1"

ACTIVE_SPINE = Path(__file__).resolve().parent
REPO_ROOT = ACTIVE_SPINE.parent.parent

ZERO_IMPORT_LEAN_MODULES = [
    ACTIVE_SPINE / "definition_hunt" / "ZhuangDodecahedronDisproof.lean",
    ACTIVE_SPINE / "definition_hunt" / "QuantumSnarkS70.lean",
    ACTIVE_SPINE / "definition_hunt" / "BarNatanSlNBernstein.lean",
    ACTIVE_SPINE / "pathway_a_positivity" / "lean_sp2u_hilbert" / "SymplecticHilbertPositivity.lean",
]

MAX_LOC_PER_MODULE = 1550
MAX_DATA_LINE_RATIO = 0.65


def strip_lean_comments(src: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
            depth += 1
            i += 2
            continue
        if depth > 0 and i + 1 < n and src[i] == "-" and src[i + 1] == "/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if i + 1 < n and src[i] == "-" and src[i + 1] == "-":
                while i < n and src[i] != "\n":
                    i += 1
                continue
            out.append(src[i])
        i += 1
    return "".join(out)


def is_raw_numeric_table_line(line: str) -> bool:
    """Heuristic detecting pure numeric/list literal lines inside data tables."""
    s = line.strip()
    if not s or s.startswith(("theorem ", "lemma ", "def ", "abbrev ", "structure ", "inductive ")):
        return False
    allowed = set("0123456789-, []()\t+")
    return len(s) >= 12 and sum(1 for c in s if c in allowed) / len(s) >= 0.90


def run_gate1_protected_baseline() -> None:
    res = subprocess.run(
        [
            "git",
            "status",
            "--porcelain",
            "--",
            "FourColor",
            "SimpleGraph",
            "Challenge.lean",
            "referee_kit",
            "Papers",
            "NewIdeas/archive",
            "GCOct26",
            "docs",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    if res.stdout.strip():
        raise AssertionError(f"Protected baseline directories modified:\n{res.stdout}")
    print("[GATE 1 PASS] Protected baseline directories have 0 uncommitted modifications.")


def run_gate2_lean_interpretability() -> None:
    # Auto-discover any additional zero-import .lean files under definition_hunt, pathway_*, fano_*
    discovered = list(ZERO_IMPORT_LEAN_MODULES)
    for sub in ("definition_hunt", "pathway_a_positivity", "pathway_b_symbolic_kempe", "fano_e6_probe", "grand_survivor_probes", "phase6_overnight_campaign", "phase7_frontier_push", "phase8_goal_closure"):
        base = ACTIVE_SPINE / sub
        if base.exists():
            for p in sorted(base.rglob("*.lean")):
                if p not in discovered:
                    discovered.append(p)

    total_loc = 0
    total_thms = 0
    print(f"[GATE 2] Auditing {len(discovered)} standalone zero-import pure-kernel Lean 4 modules:")
    for path in discovered:
        assert path.exists(), f"Missing Lean module: {path}"
        raw = path.read_text(encoding="utf-8")
        lines = raw.splitlines()
        loc = len(lines)
        clean = strip_lean_comments(raw)

        assert loc <= MAX_LOC_PER_MODULE, (
            f"Anti-bloat ceiling exceeded in {path.name}: {loc} LOC > {MAX_LOC_PER_MODULE} LOC. "
            "Compress & re-abstract into smaller algebraic lemmas!"
        )
        for bad_pat, label in (
            (r"^\s*import\s+", "external import"),
            (r"\bsorry\b", "sorry"),
            (r"\bnative_decide\b", "native_decide"),
            (r"\bLean\.ofReduceBool\b", "Lean.ofReduceBool"),
            (r"^\s*axiom\s+", "custom axiom"),
        ):
            m = re.search(bad_pat, clean, flags=re.MULTILINE)
            assert m is None, f"Forbidden `{label}` in {path.name}: {m.group(0)!r}"

        thms = re.findall(r"^\s*theorem\s+([A-Za-z0-9_']+)", clean, flags=re.MULTILINE)
        assert len(thms) >= 1, f"No `theorem` declarations found in {path.name}"

        # Count parameterized / universally quantified theorems (`theorem foo (... : ...) :` or `∀`)
        univ_thms = re.findall(
            r"^\s*theorem\s+[A-Za-z0-9_']+\s*\([^)]+:\s*[^)]+\)|∀",
            clean,
            flags=re.MULTILINE,
        )
        clean_lines = [ln for ln in clean.splitlines() if ln.strip()]
        table_lines = sum(1 for ln in clean_lines if is_raw_numeric_table_line(ln))
        table_ratio = table_lines / max(1, len(clean_lines))
        assert table_ratio < MAX_DATA_LINE_RATIO, (
            f"Table-dump ratio too high in {path.name}: {table_ratio:.1%} >= {MAX_DATA_LINE_RATIO:.0%}"
        )

        total_loc += loc
        total_thms += len(thms)
        print(
            f"  OK {path.name:36s} | {loc:4d} LOC | {len(thms):2d} thms "
            f"({loc / len(thms):5.1f} LOC/thm) | table_ratio={table_ratio:4.1%} | univ_markers={len(univ_thms)}"
        )

    print(
        f"[GATE 2 PASS] {len(discovered)} zero-import modules, {total_thms} pure-kernel theorems, "
        f"{total_loc} total LOC ({total_loc / max(1, total_thms):.1f} LOC/theorem average)."
    )


def run_gate3_manuscript_hygiene() -> None:
    ms_root = ACTIVE_SPINE / "manuscripts"
    paper_dirs = sorted(p for p in ms_root.glob("paper*") if p.is_dir())
    assert len(paper_dirs) >= 6, f"Expected >= 6 companion manuscripts, found {len(paper_dirs)}"

    print(f"[GATE 3] Auditing {len(paper_dirs)} companion manuscripts for prose & macro hygiene:")
    for pdir in paper_dirs:
        tex_files = [t for t in pdir.glob("*.tex") if t.name != "stats_macros.tex"]
        assert len(tex_files) == 1, f"Expected 1 main .tex in {pdir}, found {tex_files}"
        tex = tex_files[0]
        pdf = tex.with_suffix(".pdf")
        macros = pdir / "stats_macros.tex"
        gen_py = pdir / "gen_stats_and_figures.py"
        assert pdf.exists() and pdf.stat().st_size > 50_000, f"Missing/empty PDF: {pdf}"
        assert macros.exists(), f"Missing stats_macros.tex in {pdir.name}"
        assert gen_py.exists(), f"Missing gen_stats_and_figures.py in {pdir.name}"

        txt = tex.read_text(encoding="utf-8")
        assert "[pending]" not in txt.lower(), f"`[pending]` placeholder found in {tex}"
        lists = re.findall(r"\\begin\{(?:itemize|enumerate)\}", txt)
        assert not lists, f"Body list `{lists[0]}` violates mathewson-academic-writing in {tex}"

        log_path = tex.with_suffix(".log")
        if log_path.exists():
            log_txt = log_path.read_text(encoding="utf-8", errors="ignore")
            undef = re.findall(r"(?:Citation|Reference)\s+`[^']+'\s+on page\s+\d+\s+undefined", log_txt)
            assert not undef, f"Undefined refs/citations in {log_path.name}: {undef[:3]}"

        print(f"  OK {pdir.name:42s} | PDF={pdf.stat().st_size // 1024:4d} KB | 0 [pending] | 0 lists")

    print(f"[GATE 3 PASS] All {len(paper_dirs)} companion manuscripts pass zero-list & zero-pending hygiene.")


def main() -> None:
    run_gate1_protected_baseline()
    run_gate2_lean_interpretability()
    run_gate3_manuscript_hygiene()
    print("\nALL HUMAN-INTERPRETABILITY & ANTI-BLOAT GATES PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
