# Deductive Lean 4 Proof of the Four-Colour Theorem

<p align="center">
  <img src="screenshot.png" alt="Deductive Lean 4 Proof of the Four-Colour Theorem" width="720" />
</p>

An unconditional, forward strong-inductive Lean 4 proof of the Four-Colour Theorem directly over `Mathlib.Combinatorics.SimpleGraph` (**`0` `native_decide`**, `0` `sorry`, `0` `partial`, `0` custom axioms, `0` `MinimalCounterexample`—relying strictly on Lean 4's three standard axioms `[propext, Classical.choice, Quot.sound]`), separating **textbook planar-graph foundations** cleanly from Layer 4's **`7,446`-line top-level proof specification & algebraic core** (`~516`-line novel conceptual core + `977` LOC 2-ball rigidity + `~1,191` LOC `K3Prog` soundness + pure-kernel `seedK3` & `Rot633` bridges):

1. **Single-Triangle (`seedK3`) Tangle Algebra & Pure-Kernel Bit-Parallel Kempe Closure (`0` `native_decide`):** All `633` RSST reducible configurations (`249 D + 333 CF + 51 CM`) factor over `79` prime 4-strand boundary tangles (`17,620` canonical entries) synthesized deductively inside the pure Lean 4 kernel from a single triangle $K_3$ (`K3SynthPure79` + `K3SynthDict79`), with all `633` Catalan Kempe closures verified in-kernel via bit-parallel Pascal/Butterfly chromogram sweeps (`PureTangleKempe`, `PureTangleSoundness`, and `PureCerts00..63`; `by decide +kernel`, `0` `native_decide`).
2. **Human-Readable `35`-Schema Kirchhoff Discharging & 1-Root Mutex-Clique Verification (`0` `native_decide`):** All `66` oriented positive 2-ball rules are generated directly in [`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean) from `35` one-line schemas (`4` achiral + `31` chiral, `w ∈ {1, 2}` at `scale = 10`, zero potential `φ ≡ 0`, zero hex blobs), yielding a pure-kernel 3-gram bound `cpVal ≤ 6` (`KarpPure66`, `0` `native_decide`) that eliminates every degree $d \ge 15$ hub algebraically (`10(6 - d) + 6d = 60 - 4d ≤ 0`) and closes $5 \le d \le 14$ (`39,235` canonical link words) from a single unconstrained `[5..9]^{5d}` root per degree via pairwise mutex-clique envelopes (`DampedB2Core`, `DampedB2Soundness`, and `57` `Damped*` shards: `6,245` shared dihedral gauge checkpoints, `4,941` embeddings, `439,558` leaves; `by decide +kernel`, `0` `native_decide`).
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

### Companion Showcase Modules (Outside the `215`-Module Core Cone)

- **[`BookShowcase.lean`](FourColor/BookShowcase.lean):** Packages the complete, standalone proof of the **Five-Colour Theorem** (`sphericalMap_five_color_direct`, `planeMap_five_color_direct`) in the format of *"Proofs from THE BOOK"* (`Chapter35`) using the exact same `SphericalMap`, $\mathbb{F}_2$ Euler (`exists_pos_degree_le_five`), edge-deletion (`isolate_closed`), discrete Jordan separation (`alternating_walks_intersect`), and `Kempe` tools—side-by-side with the **Four-Colour Theorem** (`sphericalMap_four_color`, `planeMap_four_color`), positive concrete witnesses (`pathMap`, `cycleMap`, `tetrahedron` $= K_4$, and the 12-vertex, 30-edge, 5-regular `Icosahedron`), and Kuratowski non-planarity witnesses ($K_5$ and $K_6$ exclusion).
- **[`K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean):** Formulates the entire Four-Colour reduction as an explicit 3-rule terminating $K_3$-patch graph rewrite system (`K3RingSplice` and `ReducesToTrivialK3`).
- **[`SimpleEquivalences.lean`](FourColor/SimpleEquivalences.lean):** Rests solely on Layer 1 (`SimpleGraph/PlaneMap/`, zero 633-configuration or discharging imports) and proves three whole-theorem reformulations of map colouring from cellular $\mathbb{F}_2$ homology: the two-team bipartite split (`colorable_four_iff_bipartite_teams`), dual country 4-colouring via two even border-loop subgraphs and Tait's three-matching decomposition (`faceColorable_four_iff_two_even_subgraphs`, `faceColorable_four_of_tait_decomposition`), and vertex 4-colouring as covering every edge by two vectors in the $\mathbb{F}_2$-linear face-even edge submodule (`faceEvenSubspace`, `isFaceEvenEdgeSet_iff_vertexCut`, `colorable_two_iff_all_faces_even`, `colorable_four_iff_submodule_cover`).
- **[`ExplainingTheProof.md`](ExplainingTheProof.md):** First-principles visual walkthrough (with 9 dedicated 4-panel SVG slides) explaining both the physical colouring process and the four static Lean proof blocks from scratch.

---

## Codebase Decomposition: Novel Mathematics vs. Data vs. Classical Backfill

`referee_kit/verify_standalone.py` enforces that [`ClassicalPlanarInterface.lean`](FourColor/ClassicalPlanarInterface.lean) is a strict 1-module vertex cut in the import DAG and partitions the `215`-module active cone (`95,085` LOC) into four transparent buckets:

| Tier | Modules | LOC | Share | Role |
| :--- | :---: | ---: | :---: | :--- |
| **1. Top-Level Specs & Algebra** | **`9`** | **`7,446`** | **`7.8%`** | `SingleRuleK3`, `K3SynthDict79` (`0` `native_decide` pure-kernel `seedK3` bridge); `SphericalKirchhoffKarp` (Kirchhoff + closed-form 3-gram tail `d ≥ 15`); `EmbWitnessPure`, `Window2BallRigidity`, `Window2BallChords` (2-ball rigidity); `VerifiedRot633` (`0` `native_decide`), `UnconditionalDischarging633`, `UnconditionalFourColor` (`~516`-LOC novel conceptual core) |
| **2. Certificate Data & Pure-Kernel Shards** | `130` | `34,308` | `36.1%` | Explicit `35`-schema rule table + `633` RSST cyclic rotations (`DischargingData633`, `RotSpecs633`), pure-kernel `seedK3` / `Rot633` / `Karp66` verifiers (`K3SynthPure79`, `VerifiedRotPure633`, `KarpPure66`), prime tangle & registry specs (`FastTangleData633`, `K3SynthExec`, `FastTangleCerts633`, `FastTangleRegistry633`), `64` pure-kernel Kempe closure shards (`PureCerts00..63`, `0` `native_decide`), and `57` pure-kernel 1-root mutex-clique discharging shards (`DampedRules05..14`, `DampedEmb*`, `DampedGauge*`, `DampedDeg05..14`; `0` `native_decide`) |
| **3. Soundness Proofs & Bridges** | `15` | `35,202` | `37.0%` | Zero-reflection soundness & walk-equivalence bridges (`TangleCore`, `FastTangleExec`, `FastTangleBridge`, `PureTangleKempe`, `PureTangleSoundness`, `GenericRotOccGlue`, `DischargingCore`, `DischargingPure`, `DischargingWalkEval`, `DampedB2Core`, `DampedB2Soundness`, `DischargingSoundness`, `EmbWitnessB2Geometry`, `EmbWitnessToRotOcc`) + `ClassicalPlanarInterface` (`0` `native_decide`) |
| **4. Classical Planar-Graph Library** | `61` | `18,129` | `19.1%` | Zero-reflection planar map theory not yet in `Mathlib4` (`SimpleGraph/` `31` modules, `8,900` LOC; `FourColor/Reducibility/` `30` modules, `9,229` LOC: Euler's formula, cellular $\mathbb{F}_2$ homology, Kempe chains, Birkhoff 3/4/5-ring separation, Catalan Kempe closure) |
| **Total Active Cone** | **`215`** | **`95,085`** | **`100%`** | **`0` `native_decide`, `0` `sorry`, `0` `partial`, `0` custom axioms — strictly Lean 4's `3` standard axioms `[propext, Classical.choice, Quot.sound]` across all `215` modules** |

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
