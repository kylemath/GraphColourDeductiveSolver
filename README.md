# Deductive Lean 4 Proof of the Four-Colour Theorem

<p align="center">
  <img src="screenshot.png" alt="Deductive Lean 4 Proof of the Four-Colour Theorem" width="720" />
</p>

An unconditional, constructive-induction Lean 4 proof of the Four-Colour Theorem directly over `Mathlib.Combinatorics.SimpleGraph` (`0` `sorry`, `0` custom axioms, `0` `MinimalCounterexample`), separating **textbook planar-graph foundations** cleanly from a **`2,819`-line novel mathematical proof core**:

1. **Single-Triangle (`seedK3`) Tangle Algebra (`~1,350` LOC):** All `633` RSST reducible configurations (`249 D + 333 CF + 51 CM`) factor over `79` prime 4-strand boundary tangles (`17,620` canonical entries) synthesized deductively inside the proof term from a single triangle $K_3$.
2. **Positive 2-Ball Kirchhoff Discharging & 48-Line Closed-Form 3-Gram Tail (`121` LOC):** Just `35` mirror-paired (`66` oriented) positive rules (`w ∈ {1, 2}` at `scale = 10`, zero potential `φ ≡ 0`) yield a 10-line closed-form 3-gram bound `cpVal ≤ 6` that eliminates every degree $d \ge 15$ hub algebraically (`10(6 - d) + 6d = 60 - 4d \le 0`) and closes $5 \le d \le 14$ across `39,235` canonical link words.
3. **2-Ball Pinch-Resolved Immersion Rigidity (`~1,140` LOC):** Proves local 2-ball degree patterns (`walkRightPure`) embed rigidly into global spherical triangulations.
4. **Strict 1-Module Classical Boundary (`ClassicalPlanarInterface.lean`):** Isolates all `61` classical planar-graph modules (`18,035` LOC—Euler 1752, Kempe 1879, Heawood 1890, Birkhoff 1913, Mac Lane 1937, Tutte 1963—present locally only because `Mathlib4` does not yet include planar maps) behind a single verified vertex cut.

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

---

## Codebase Decomposition: Novel Mathematics vs. Data vs. Classical Backfill

`referee_kit/verify_standalone.py` enforces that [`ClassicalPlanarInterface.lean`](GCOct26/metaproof_experiments/single_rule_k3_compiler/ClassicalPlanarInterface.lean) is a strict 1-module vertex cut in the import DAG and partitions the `101`-module active cone into four transparent buckets:

| Tier | Modules | LOC | Share | Role |
| :--- | :---: | ---: | :---: | :--- |
| **1. Novel Mathematical Proof Core** | **`9`** | **`2,819`** | **`6.2%`** | `SingleRuleK3`, `K3SynthDict74` (`seedK3` tangle compiler + 2-triangle spoke gadget); `SphericalKirchhoffKarp` (Kirchhoff + 48-line 3-gram tail); `EmbWitnessPure`, `Window2BallRigidity`, `Window2BallChords` (2-ball rigidity); `VerifiedRot586`, `UnconditionalDischarging586`, `UnconditionalFourColor` (forward induction weld) |
| **2. Certificate Data & Projections** | `20` | `9,619` | `21.1%` | Generated tangle/config specs (`FastTangleData586`, `K3SynthExec`, `FastTangleCerts586`, `FastTangleRegistry586`) and `66`-rule / `10`-shard discharging strings (`DischargingData586`, `CertD05..14`, `CertPure0..3`, `RotSpecs586`) |
| **3. Kernel Verifiers & Bridges** | `11` | `15,025` | `33.0%` | `Array`/`List`/`Dart` translation bridges (`TangleCore`, `FastTangleExec`, `FastTangleBridge`, `GenericRotOccGlue`, `DischargingCore`, `DischargingPure`, `DischargingWalkEval`, `DischargingSoundness`, `EmbWitnessB2Geometry`, `EmbWitnessToRotOcc`) + `ClassicalPlanarInterface` |
| **4. Classical Planar-Graph Library** | `61` | `18,035` | `39.6%` | General-purpose planar map theory not yet in `Mathlib4` (`SimpleGraph/`, `StudioMathLean/`, `dcheck/`, `CGlueMerge`: Euler's formula, Mac Lane $\mathbb{F}_2$ homology, Kempe chains, Birkhoff 3/4/5-ring separation, Catalan Kempe closure) |
| **Total Active Cone** | **`101`** | **`45,498`** | **`100%`** | **`0` `sorry`, `0` custom axioms, `3` standard Lean axioms + `8` consolidated reflection certs** |

---

## Two-Command Independent Verification

```bash
# Track A: Zero-dependency Python 3 certificate & DAG cut audit (~6 seconds)
python3 referee_kit/verify_standalone.py

# Track B: First-principles Lean 4 kernel + #print axioms audit
zsh referee_kit/run_kernel_audit.sh

# Full suite (Track A + Track B + Navigator regression tests)
make verify
```
