# Deductive Lean 4 Proof of the Four-Colour Theorem

<p align="center">
  <img src="screenshot.png" alt="Deductive Lean 4 Proof of the Four-Colour Theorem" width="720" />
</p>

An unconditional, forward strong-inductive Lean 4 proof of the Four-Colour Theorem directly over `Mathlib.Combinatorics.SimpleGraph` (`0` `sorry`, `0` `partial`, `0` custom axioms, `0` `MinimalCounterexample`), separating **textbook planar-graph foundations** cleanly from Layer 4's **`7,446`-line top-level proof specification & algebraic core** (`~516`-line novel conceptual core + `977` LOC 2-ball rigidity + `~1,191` LOC `K3Prog` soundness + pure-kernel `seedK3` & `Rot633` bridges; **`0` `native_decide`** across all top-level specs and soundness bridges):

1. **Single-Triangle (`seedK3`) Tangle Algebra (`0` `native_decide` for `1 → 9 → 25 → 79` synthesis):** All `633` RSST reducible configurations (`249 D + 333 CF + 51 CM`) factor over `79` prime 4-strand boundary tangles (`17,620` canonical entries) synthesized and certified deductively inside the pure Lean 4 kernel from a single triangle $K_3$ (`K3SynthPure79` + `K3SynthDict79`).
2. **Human-Readable `35`-Schema Kirchhoff Discharging & 100% Pure-Kernel Wildcard Verification (`0` `native_decide`):** All `66` oriented positive 2-ball rules are generated directly in [`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean) from `35` one-line schemas (`4` achiral + `31` chiral, `w ∈ {1, 2}` at `scale = 10`, zero potential `φ ≡ 0`, zero hex blobs), yielding a pure-kernel 3-gram bound `cpVal ≤ 6` (`KarpPure66`, `0` `native_decide`) that eliminates every degree $d \ge 15$ hub algebraically (`10(6 - d) + 6d = 60 - 4d ≤ 0`) and closes $5 \le d \le 14$ (`39,235` canonical link words) via `6,376` dihedral interval-wildcard hyperbracelets (`4,941` embeddings, `1,670,813` leaves across `121` `Wild*` shards) verified entirely by `by decide +kernel` (`0` `native_decide` in discharging).
3. **2-Ball Pinch-Resolved Immersion Rigidity & Pure-Kernel `Rot633` Alignment:** Proves local 2-ball degree patterns (`walkRightPure`) embed rigidly into global spherical triangulations, with all `633` RSST configurations stored once in readable `I b` / `R t` rotation form and verified in Lean's pure kernel (`VerifiedRotPure633` + `VerifiedRot633`, `0` `native_decide`).
4. **Strict 1-Module Classical Boundary (`ClassicalPlanarInterface.lean`):** Isolates all `61` zero-reflection classical planar-graph modules (`18,129` LOC—Euler 1752, Kempe 1879, Heawood 1890, Birkhoff 1913, Mac Lane 1937, Tutte 1963—present locally only because `Mathlib4` does not yet include planar maps) behind a single verified vertex cut.

> **Repository Visibility Note:** This repository (`kylemath/GraphColourDeductiveSolver`) is currently **private** during manuscript preparation and submission.

---

## Top-Level Formalized Theorems

In [`UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean):

```lean
theorem sphericalMap_four_color :
    ∀ {n : ℕ} (M : SimpleGraph.SphericalMap n), M.graph.Colorable 4

theorem planeMap_four_color :
    ∀ {n : ℕ} (M : SimpleGraph.PlaneMap n), M.graph.Colorable 4

theorem spherical_four_color_fintype :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (R : SimpleGraph.RotationSystem G),
      R.Fills → G.Colorable 4

theorem spherical_four_color_of_iso :
    ∀ {V : Type*} {n : ℕ} (G : SimpleGraph V)
      (M : SimpleGraph.SphericalMap n),
      (G ≃g M.graph) → G.Colorable 4

theorem single_K3_generates_all_79_prime_tangles :
    K3SynthExec.checkAll79FromSeedK3 = true
```

---

## Codebase Decomposition: Novel Mathematics vs. Data vs. Classical Backfill

`referee_kit/verify_standalone.py` enforces that [`ClassicalPlanarInterface.lean`](FourColor/ClassicalPlanarInterface.lean) is a strict 1-module vertex cut in the import DAG and partitions the `213`-module active cone (`80,092` LOC) into four transparent buckets:

| Tier | Modules | LOC | Share | Role |
| :--- | :---: | ---: | :---: | :--- |
| **1. Top-Level Specs & Algebra** | **`9`** | **`7,446`** | **`9.3%`** | `SingleRuleK3`, `K3SynthDict79` (`0` `native_decide` pure-kernel `seedK3` bridge); `SphericalKirchhoffKarp` (Kirchhoff + closed-form 3-gram tail `d ≥ 15`); `EmbWitnessPure`, `Window2BallRigidity`, `Window2BallChords` (2-ball rigidity); `VerifiedRot633` (`0` `native_decide`), `UnconditionalDischarging633`, `UnconditionalFourColor` (`~516`-LOC novel conceptual core) |
| **2. Certificate Data & Pure-Kernel Shards** | `130` | `33,090` | `41.3%` | Explicit `35`-schema rule table + `633` RSST cyclic rotations (`DischargingData633`, `RotSpecs633`), pure-kernel `seedK3` / `Rot633` / `Karp66` verifiers (`K3SynthPure79`, `VerifiedRotPure633`, `KarpPure66`), prime tangle specs (`FastTangleData633`, `K3SynthExec`, `FastTangleCerts633`, `FastTangleRegistry633`), and `121` pure-kernel wildcard discharging shards (`WildRules05..14`, `WildEmb*`, `WildHb*`, `WildDeg05..14`; `0` `native_decide`) |
| **3. Soundness Proofs & Bridges** | `13` | `21,427` | `26.8%` | Zero-reflection soundness & walk-equivalence bridges (`TangleCore`, `FastTangleExec`, `FastTangleBridge`, `GenericRotOccGlue`, `DischargingCore`, `DischargingPure`, `DischargingWalkEval`, `WildcardCore`, `WildcardSoundness`, `DischargingSoundness`, `EmbWitnessB2Geometry`, `EmbWitnessToRotOcc`) + `ClassicalPlanarInterface` (`0` `native_decide`) |
| **4. Classical Planar-Graph Library** | `61` | `18,129` | `22.6%` | Zero-reflection planar map theory not yet in `Mathlib4` (`SimpleGraph/` `31` modules, `8,900` LOC; `FourColor/Reducibility/` `30` modules, `9,229` LOC: Euler's formula, cellular $\mathbb{F}_2$ homology, Kempe chains, Birkhoff 3/4/5-ring separation, Catalan Kempe closure) |
| **Total Active Cone** | **`213`** | **`80,092`** | **`100%`** | **`0` `sorry`, `0` `partial`, `0` custom axioms, `3` standard Lean axioms + `1` consolidated reflection cert (`FastTangleCerts633.all633_ok`; `0` in discharging and Tiers 1, 3, 4; verified by `lean4checker --fresh`)** |

---

## First-Principles Generation & Independent Verification

By default (`--from-scratch`), [`referee_kit/generate_from_first_principles.py`](referee_kit/generate_from_first_principles.py) and [`referee_kit/verify_standalone.py`](referee_kit/verify_standalone.py) regenerate the `66` discharging rules from `schemas35`, compile `K3Prog` triangle programs directly from the `79` prime atom subgraphs via triangle-ear peeling, synthesize all `17,620` canonical tangle entries from `seedK3`, and discover 2-ball configuration witnesses + B&B closures from scratch across all `39,235` link words:

```bash
# Track A: First-principles Python 3 generation & DAG cut audit (default = --from-scratch; pass --use-cached for fast replay)
python3 referee_kit/verify_standalone.py

# Track B: First-principles Lean 4 kernel + #print axioms audit
zsh referee_kit/run_kernel_audit.sh

# Full suite (Track A + Track B + Navigator regression tests; add USE_CACHED=1 for cached replay)
make verify
```
