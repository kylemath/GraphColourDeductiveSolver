# Human-Interpretability & Compress-Then-Reabstract Contract (`INTERPRETABILITY_CONTRACT.md`)

> **North Star:** Every AI- and computer-assisted search in `NewIdeas/active_spine/` exists to **discover short, transparent, human-interpretable mathematical proofs** — never to inflate opaque casework tables.

---

## 1. Two-Stage "Compress-Then-Reabstract" Workflow

1. **Stage A — Fast Adversarial Exploration (Local `<= 90s` Single-Thread or `vulcan` C++/L40S Array):**
   - Use bit-parallel Python/C++ or `vulcan.alliancecan.ca` SLURM arrays strictly to **falsify false leads fast** and **locate low-dimensional algebraic/topological structure**.
   - Every probe script must test shared adversarial control objects (`G132`, `Dodecahedron`, `S70`, `J84*`, `Blanusa1`, `Dot26`, `T23_sig811`) and emit a deterministic `*_summary.json` ledger separating:
     1. **Proved Theorems** (exact `int` / `Fraction` / symbolic proofs, zero floating-point trust),
     2. **Falsified Hypotheses** (explicit minimal counterexamples),
     3. **Surviving Conjectures** (stating the **exact first unjustified step**).
2. **Stage B — Mathematical Re-Abstraction Before Formalization:**
   - **Anti-Bloat Gate:** Do **not** export raw multi-hundred-case LP/SAT dumps directly into new Lean 4 modules when symmetry quotienting, Schur/isotypic block-diagonalization, double-counting identities, or generating-function factorizations can reduce the proof to `< 2` pages of blackboard prose.
   - Any new zero-import pure-kernel Lean 4 formalization must stay **`<= 1,500` LOC**, contain **`0` `import`s, `0` `sorry`, `0` `native_decide`, and `0` custom `axiom`s**, keep raw literal table lines **`< 65%`** of total LOC, and include universally quantified or from-scratch combinatorial-synthesis theorems.

---

## 2. Automated Enforcement (`audit_human_interpretability.py`)

Run before locking any new frontier theorem or manuscript revision:

```bash
python3 NewIdeas/active_spine/audit_human_interpretability.py
```

The auditor enforces four zero-trust gates (`EXIT 0`):
- **Gate 1 (Protected Baseline Isolation):** `0` uncommitted modifications in `FourColor/`, `SimpleGraph/`, `Challenge.lean`, or `referee_kit/`.
- **Gate 2 (Zero-Import Pure-Kernel Lean 4 Interpretability Budget):** Audits every standalone zero-import `.lean` proof module (`Papers 4–6` and extensions) for `0` imports/sorry/`native_decide`/axioms, `<= 1,500` LOC ceiling, `< 65%` literal-table ratio, and presence of universally quantified / synthesis theorems.
- **Gate 3 (Manuscript Prose & Macro Hygiene):** Verifies across all `NewIdeas/active_spine/manuscripts/paper*/*.tex` that `0` `[pending]` placeholders, `0` body `itemize`/`enumerate` lists, and `0` undefined LaTeX references/citations remain.
- **Gate 4 (Vulcan Offload Readiness):** Verifies that heavy compute jobs (`k >= 7` Brauer/symplectic matrices, `|V(C)| >= 10` billion-mask Eulerian sweeps) live cleanly in `NewIdeas/active_spine/vulcan_offload/` with native C++17 compilation tests passing locally at small control parameters.
