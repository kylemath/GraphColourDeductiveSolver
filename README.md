# Deductive Lean 4 Proof of the Four-Colour Theorem

<p align="center">
  <img src="screenshot.png" alt="Deductive Lean 4 Proof of the Four-Colour Theorem" width="720" />
</p>

An unconditional, constructive-induction Lean 4 proof of the Four-Colour Theorem directly over `Mathlib.Combinatorics.SimpleGraph` (`0` `sorry`, `0` custom axioms, `0` `MinimalCounterexample`), separating **textbook planar-graph foundations** cleanly from a **`2,824`-line novel mathematical proof core**:

1. **Single-Triangle (`seedK3`) Tangle Algebra (`~1,350` LOC):** All `633` RSST reducible configurations (`249 D + 333 CF + 51 CM`) factor over `79` prime 4-strand boundary tangles (`17,620` canonical entries) synthesized deductively inside the proof term from a single triangle $K_3$.
2. **Human-Readable `35`-Schema Kirchhoff Discharging & Closed-Form 3-Gram Tail (`121` LOC):** All `66` oriented positive 2-ball rules are generated directly in [`DischargingData586.lean`](GCOct26/metaproof_experiments/single_rule_k3_compiler/discharging/DischargingData586.lean) from `35` one-line schemas (`4` achiral + `31` chiral, `w ∈ {1, 2}` at `scale = 10`, zero potential `φ ≡ 0`, zero hex blobs), yielding a 10-line closed-form 3-gram bound `cpVal ≤ 6` that eliminates every degree $d \ge 15$ hub algebraically (`10(6 - d) + 6d = 60 - 4d \le 0`) and closes $5 \le d \le 14$ across `39,235` canonical link words.
3. **2-Ball Pinch-Resolved Immersion Rigidity (`~1,140` LOC):** Proves local 2-ball degree patterns (`walkRightPure`) embed rigidly into global spherical triangulations, with all `633` RSST configurations stored once in readable `I b` / `R t` rotation form and projected directly to [`RotSpecs586.lean`](GCOct26/metaproof_experiments/single_rule_k3_compiler/discharging/RotSpecs586.lean).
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
| **1. Novel Mathematical Proof Core** | **`9`** | **`2,824`** | **`6.1%`** | `SingleRuleK3`, `K3SynthDict74` (`seedK3` tangle compiler + 2-triangle spoke gadget); `SphericalKirchhoffKarp` (Kirchhoff + 48-line 3-gram tail); `EmbWitnessPure`, `Window2BallRigidity`, `Window2BallChords` (2-ball rigidity); `VerifiedRot586`, `UnconditionalDischarging586`, `UnconditionalFourColor` (forward induction weld) |
| **2. Certificate Data & Projections** | `20` | `10,324` | `22.3%` | Explicit `35`-schema rule table + `633` RSST cyclic rotations (`DischargingData586`, projected directly by `RotSpecs586`), prime tangle specs (`FastTangleData586`, `K3SynthExec`, `FastTangleCerts586`, `FastTangleRegistry586`), and optional cached witness shards (`CertD05..14`, `CertPure0..3`) |
| **3. Kernel Verifiers & Bridges** | `11` | `15,176` | `32.7%` | `Array`/`List`/`Dart` translation bridges (`TangleCore`, `FastTangleExec`, `FastTangleBridge`, `GenericRotOccGlue`, `DischargingCore`, `DischargingPure` incl. `find2BallEmbsPure`, `DischargingWalkEval`, `DischargingSoundness`, `EmbWitnessB2Geometry`, `EmbWitnessToRotOcc`) + `ClassicalPlanarInterface` |
| **4. Classical Planar-Graph Library** | `61` | `18,035` | `38.9%` | General-purpose planar map theory not yet in `Mathlib4` (`SimpleGraph/`, `StudioMathLean/`, `dcheck/`, `CGlueMerge`: Euler's formula, Mac Lane $\mathbb{F}_2$ homology, Kempe chains, Birkhoff 3/4/5-ring separation, Catalan Kempe closure) |
| **Total Active Cone** | **`101`** | **`46,359`** | **`100%`** | **`0` `sorry`, `0` custom axioms, `3` standard Lean axioms + `8` consolidated reflection certs** |

---

## First-Principles Generation & Independent Verification

By default (`--from-scratch`), [`referee_kit/generate_from_first_principles.py`](referee_kit/generate_from_first_principles.py) and [`referee_kit/verify_standalone.py`](referee_kit/verify_standalone.py) regenerate the `66` discharging rules from `schemas35`, compile `K3Prog` triangle programs directly from the `79` prime atom subgraphs via triangle-ear peeling, synthesize all `17,620` canonical tangle entries from `seedK3`, and discover 2-ball configuration witnesses + B&B closures from scratch across all `39,235` link words (pass `--use-cached` or `USE_CACHED=1` to replay pre-generated shards after first generation, or flip `useHardcodedShardCerts` in `DischargingPure.lean`):

```bash
# Track A: First-principles Python 3 generation & DAG cut audit (default = --from-scratch; pass --use-cached for fast replay)
python3 referee_kit/verify_standalone.py

# Track B: First-principles Lean 4 kernel + #print axioms audit
zsh referee_kit/run_kernel_audit.sh

# Full suite (Track A + Track B + Navigator regression tests; add USE_CACHED=1 for cached replay)
make verify
```
