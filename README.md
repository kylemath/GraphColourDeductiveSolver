# Deductive Lean 4 Proof of the Four-Colour Theorem

<p align="center">
  <img src="screenshot.png" alt="Deductive Lean 4 Proof of the Four-Colour Theorem" width="720" />
</p>

An unconditional, end-to-end Lean 4 formalization of the Four-Colour Theorem on finite combinatorial spherical and planar maps, featuring **single-rule $K_3$ prime-tangle synthesis**, **586 reducible configurations**, **281 mirror-paired discharging rules**, **pure-kernel Karp 5-gram tail elimination**, and an **interactive Proof Blueprint**.

> **Repository Visibility Note:** This repository (`kylemath/GraphColourDeductiveSolver`) is currently **private** during manuscript preparation and submission.

---

## Top-Level Formalized Theorems

In [`UnconditionalFourColor.lean`](GCOct26/metaproof_experiments/single_rule_k3_compiler/UnconditionalFourColor.lean):

```lean
theorem sphericalMap_four_color :
    ∀ {n : ℕ} (M : SimpleGraph.SphericalMap n), M.graph.Colorable 4

theorem planeMap_four_color :
    ∀ {n : ℕ} (M : SimpleGraph.PlaneMap n), M.graph.Colorable 4

theorem spherical_four_color_fintype :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
      (R : SimpleGraph.RotationSystem (G.map (Fintype.equivFin V).toEmbedding)),
      R.Fills → G.Colorable 4

theorem single_K3_generates_all_74_prime_tangles :
    K3SynthExec.checkAll74FromSeedK3 = true
```

Every `74`-atom prime tangle dictionary (`dict74Exec`, `15,567` canonical colorings across `52` spoke gadgets) is deductively welded to `SingleRuleK3.seedK3 = [[0, 1, 2]]` inside `sphericalMap_four_color` (`0` `sorryAx`, `0` custom axioms, `0` `@[extern]`, `0` `@[implemented_by]`).

---

## Two-Command Independent Verification

### Track A: Zero-Dependency Python 3 Certificate Audit (~8 seconds)
Recomputes all `74` $K_3$-synthesized prime tangles, all `281` discharging rules, the `3,125`-edge Karp potential check, all `42,328` canonical link words (`d = 5..15`), and all `586` reducible configurations using only the Python 3 standard library:

```bash
python3 referee_kit/verify_standalone.py
```

### Track B: First-Principles Lean 4 Kernel Audit (`leanprover/lean4:v4.35.0-rc3`)
Compiles [`referee_kit/SkepticalAudit.lean`](referee_kit/SkepticalAudit.lean) and parses the full untruncated `#print axioms` footprint across all layers of the proof:

```bash
zsh referee_kit/run_kernel_audit.sh
```

Or run all verification suites (`verify-python`, `verify-lean`, `verify-navigator`) via `make`:

```bash
make verify
```

---

## Repository Structure

| Path | Role |
| :--- | :--- |
| [`SimpleGraph/`](SimpleGraph/) | Layer 1: Combinatorial `RotationSystem`, Euler characteristic (`Fills`), `SphericalMap`, `PlaneMap`, Kempe chains (`37` modules) |
| [`SolvingFrameworkPlan/docs/working/StudioMathLean/`](SolvingFrameworkPlan/docs/working/StudioMathLean/) | Layer 2: Birkhoff minimal counterexample, $R^*$-admissibility, Jordan ring separation (`12` modules) |
| [`backgroundMaterial/planemap-structural/`](backgroundMaterial/planemap-structural/) | Layer 3: Glued multi-hub / wheel reducibility (`DCheck` / `CGlueMerge`, `41` modules) |
| [`GCOct26/metaproof_experiments/single_rule_k3_compiler/`](GCOct26/metaproof_experiments/single_rule_k3_compiler/) | Layer 4: Single-rule $K_3$ compiler (`seedK3` $\to$ `74` atoms $\to$ `586` configs), `281`-rule discharging, `UnconditionalFourColor.lean` |
| [`referee_kit/`](referee_kit/) | Standalone Python 3 verifier, `SkepticalAudit.lean`, kernel audit runner, and reproducible `Dockerfile` |
| [`Papers/four_colour_formal_2026/`](Papers/four_colour_formal_2026/) | Flagship formalization manuscript and Mathlib upstreaming playbook |
| [`docs/navigator/`](docs/navigator/) | Interactive Proof Blueprint, 74-atom Prime Tangle Atlas, and 3D tree explorer (view locally by serving `docs/`) |
