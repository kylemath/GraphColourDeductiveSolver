# Agent Onboarding & Reading Order (`AGENTS.md`)

This repository contains:
1. A **locked, unconditionally verified Lean 4 proof of the Four-Colour Theorem** (`FourColor/` + `SimpleGraph/`, `633` RSST configs, `175`-module core cone + promoted `FourColor/ZeroKempe/`, `95` audited kernel footprints, `0 sorry`, `0 native_decide`, `0` custom axioms).
2. A **6-paper active research & simplification portfolio** (`NewIdeas/active_spine/`, including `N = 584` pure-kernel Lean 4 proof, `10` standalone zero-import Lean 4 modules totaling `107` headline / `426` total theorems for Papers 4–6, `23`-theorem contraction-free `r ≤ 14` Lean spine, PAICE/Vulcan HPC suites, and an isolated Erdős coloring frontiers package).

---

## Mandatory Reading Funnel (Macro → Narrow, ~10 min)

Always read in this exact order before exploring code or proposing a strategy:

1. **Macro — Verified Baseline (`2 min`):** [`GUIDE.md`](GUIDE.md) (pure-`Mathlib` theorem statement, 4-layer architecture, and symbol-to-Lean dictionary; [`README.md`](README.md) for full baseline overview).
2. **Current Verified State (`2 min`):** [`STATUS.md`](STATUS.md) (everything currently proved in Lean 4 or exact `ℤ`, plus fast verification commands).
3. **Strategic Plan & Open Frontiers (`2 min`):** [`PLAN.md`](PLAN.md) (what is locked vs. the ranked open mathematical frontiers and fast-iteration workflow).
4. **Papers & Lean 4 Index (`1 min`):** [`NewIdeas/active_spine/manuscripts/README.md`](NewIdeas/active_spine/manuscripts/README.md) (6-paper portfolio map: PDFs, Lean modules, verifiers, and submission status).
5. **Proven Dead Ends — Do Not Retry (`2 min`):** [`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md) (mathematically proved walls & falsified conjectures — never re-attempt without breaking their stated hypotheses).
6. **Human-Interpretability Contract (`1 min`):** [`NewIdeas/active_spine/INTERPRETABILITY_CONTRACT.md`](NewIdeas/active_spine/INTERPRETABILITY_CONTRACT.md) (compress-then-reabstract discipline & `audit_human_interpretability.py` gates).
7. **Targeted Code Only:** Open only the relevant subfolder under [`NewIdeas/active_spine/`](NewIdeas/active_spine/) using [`NewIdeas/RESEARCH_MAP.md`](NewIdeas/RESEARCH_MAP.md).

---

## Hard Rules & Context Hygiene

- **Protected Baseline (Never Modify Without Explicit Task):** Do **NOT** modify tracked baseline proof files in `FourColor/`, `SimpleGraph/`, `Challenge.lean`, or `referee_kit/`.
- **Archive & Historical Hygiene:** Do **NOT** read or scan `NewIdeas/archive/`, `GCOct26/`, `Papers/` (old Nov 24 draft), or `docs/` unless the user explicitly asks for historical data or web assets. Active manuscripts live exclusively in `NewIdeas/active_spine/manuscripts/`.
- **Isolate New Research:** Keep all new code, proofs, and artifacts inside the appropriate subfolder of `NewIdeas/active_spine/`.
- **Fast-Iteration Discipline:** Prefer quick, falsifiable iterations (seconds to ~15 minutes locally, or bounded SLURM arrays on `vulcan.alliancecan.ca`). **Never** let a single unmonitored script, solver, or subagent stall for hours without progress; checkpoint early, kill stalled probes quickly, and pivot.
- **PAICE / Vulcan Cluster Safety:** When running SLURM jobs on `vulcan.alliancecan.ca`, check `squeue -u kylemath` carefully and **never** cancel or interfere with unrelated user jobs (e.g., `propB_*`).
- **Human Interpretability & Zero-Trust Verification:**
  - The North Star is **human-interpretable, zero-trust verified mathematics** (not opaque casework bloat). New standalone zero-import Lean 4 modules must stay `<= 1,500` LOC, `< 65%` literal-table ratio, `0` `import`s, `0 sorry`, `0 native_decide`, `0` custom axioms.
  - Run `python3 NewIdeas/active_spine/audit_human_interpretability.py` (`EXIT 0`) before locking any new frontier theorem or manuscript edit.
  - You may run `lean` / `lake env lean <file.lean>` directly to kernel-typecheck Lean 4 modules.
  - **Never** use BFS depth truncation for UNSAT claims.
- **Git Discipline:** Commit cleanly on `main` when ready, keeping binary/scratch files out of git. **Do NOT `git push` to `origin`** unless the user explicitly asks.
