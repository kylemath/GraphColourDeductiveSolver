# Deductive Lean 4 Proof of the Four-Colour Theorem

<p align="center">
  <img src="screenshot.png" alt="Deductive Lean 4 Proof of the Four-Colour Theorem" width="720" />
</p>

An unconditional, forward strong-inductive Lean 4 proof of the Four-Colour Theorem directly over `Mathlib.Combinatorics.SimpleGraph` (**`0` `native_decide`**, `0` `sorry`, `0` custom macros, `0` `partial`, `0` custom axioms, `0` `MinimalCounterexample`—relying strictly on Lean 4's three standard axioms `[propext, Classical.choice, Quot.sound]`), separating **textbook planar-graph foundations** cleanly from Layer 4's **`7,677`-line top-level proof specification & algebraic core** (`771` LOC top-level specs + `5,630` LOC single-$K_3$ algebra & bridge + `303` LOC 3-gram tail & 2-ball spec + `973` LOC 2-ball immersion rigidity):

1. **Single-Triangle (`seedK3`) Tangle Algebra & Zero-Snapshot Bit-Parallel Kempe Closure (`0` `native_decide`):** All `633` RSST reducible configurations (`249 D + 333 CF + 51 CM`) derive their interior and quotient extendability deductively from a single proper triangle $K_3$ (`seedK3` + 2-triangle `spokeGadget`): all `79` prime 4-strand boundary tangles (`17,620` canonical entries, `K3SynthDict79`), all `4` wheel-sector bimodules (`wheelDict4`, covering the `6` buried wheels via closed cyclic traces), and all `200` marked C-quotient programs (`mdict200` in `K3SynthMarked200`), paired with zero-snapshot stride-operator bit-parallel Kempe closures (`PureTangleKempe`, `PureTangleSoundness`, and `64` shards `PureCerts00..63` totaling `89.0 KB`; `by decide +kernel`, `0` `native_decide`).
2. **Human-Readable `35`-Schema Kirchhoff Discharging & 1-Root Mutex-Clique Verification (`0` `native_decide`):** All `66` oriented positive 2-ball rules are generated directly in [`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean) from `35` one-line schemas (`4` achiral + `31` chiral, `w ∈ {1, 2}` at `scale = 10`, zero potential `Φ ≡ 0`, zero hex blobs), yielding a pure-kernel 3-gram bound `cpVal ≤ 6` (`KarpPure66`, `0` `native_decide`) that eliminates every degree $d \ge 15$ hub algebraically (`10(6 - d) + 6d = 60 - 4d ≤ 0`) and closes $5 \le d \le 14$ (`39,235` canonical link words) from a single unconstrained `[5..9]^{5d}` root per degree via pairwise mutex-clique envelopes (`DampedB2Core`, `DampedB2Soundness`, and `57` `Damped*` shards: `6,245` shared dihedral gauge checkpoints, `4,941` embeddings, `439,558` leaves; `by decide +kernel`, `0` `native_decide`).
3. **2-Ball Pinch-Resolved Immersion Rigidity & Pure-Kernel `Rot633` Alignment:** Proves local 2-ball degree patterns (`walkRightPure`) embed rigidly into global spherical triangulations, with all `633` RSST configurations stored once in readable `I b` / `R t` rotation form and verified in Lean's pure kernel (`VerifiedRotPure633` + `VerifiedRot633`, `0` `native_decide`).
4. **Strict 1-Module Classical Boundary (`ClassicalPlanarInterface.lean`):** Isolates all `62` zero-reflection classical planar-graph modules (`19,485` LOC—Euler 1752, Kempe 1879, Heawood 1890, Birkhoff 1913, Mac Lane 1937, Tutte 1963—present locally only because `Mathlib4` does not yet include planar maps) behind a single verified vertex cut, including two-way map equivalence between connected `SphericalMap`s and inductively generated `PlaneMap`s (`SphericalEquiv.lean`) and full graph-minor closure of `SimpleGraph.IsPlanar`.

> **Repository Visibility Note:** This repository (`kylemath/GraphColourDeductiveSolver`) is currently **private** during manuscript preparation and submission.

---

## Top-Level Formalized Theorems

In [`UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean) and [`SphericalEquiv.lean`](SimpleGraph/PlaneMap/SphericalEquiv.lean):

```lean
theorem SimpleGraph.IsPlanar.colorable_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsPlanar) : G.Colorable 4

theorem planar_four_color_of_fintype {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : @SimpleGraph.IsPlanar V _ (Classical.decEq V) G) : G.Colorable 4

theorem sphericalMap_four_color {n : ℕ} (M : SimpleGraph.SphericalMap n) : M.graph.Colorable 4

theorem planeMap_four_color {n : ℕ} (M : SimpleGraph.PlaneMap n) : M.graph.Colorable 4

theorem connected_sphericalMap_iff_planeMap_mapIso {n : ℕ} (M : SimpleGraph.SphericalMap n) :
    M.graph.Connected ↔ ∃ P : SimpleGraph.PlaneMap n,
      Nonempty (M.MapIso (SimpleGraph.SphericalMap.ofPlaneMap P))

theorem SimpleGraph.IsPlanar.of_isMinorOf {V₀ V : Type*}
    [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} (hm : IsMinorOf G₀ G) (hG : G.IsPlanar) : G₀.IsPlanar

theorem not_isPlanar_of_k5_minor  {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hm : IsMinorOf (⊤ : SimpleGraph (Fin 5)) G) : ¬ G.IsPlanar

theorem not_isPlanar_of_k33_minor {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hm : IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) G) : ¬ G.IsPlanar
```

### Companion Showcase Modules (Outside the `217`-Module Core Cone)

- **[`ConstructiveShowcase.lean`](FourColor/ConstructiveShowcase.lean):** End-to-end **100% `Classical.choice`-free** (`[propext]` only, `#eval`-executable) showcase including both **Half A**—automatic top-down reduction-tree discovery and 4-colouring from raw finite graphs (`buildRawReductionTree`, `autoFourColor`, `autoFourColor_valid`)—and **Half B**—constructive Kempe 5-colouring (`computeKempeFiveColoring_valid`) and certified reduction-tree uncontraction (`computeFourColoringFromTree_valid`), demonstrated on $K_4$, $W_5$, $W_6$, Birkhoff's 10-vertex diamond triangulation, and the 12-vertex 5-regular `Icosahedron`.
- **[`SimpleEquivalences.lean`](FourColor/SimpleEquivalences.lean):** Rests solely on Layer 1 (`SimpleGraph/PlaneMap/`, zero 633-configuration or discharging imports) and proves four whole-theorem $\mathbb{F}_2$ and $\mathbb{F}_3$ reformulations of map colouring united by $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$: the two-team bipartite split (`colorable_four_iff_bipartite_teams`), dual country 4-colouring via two even border-loop subgraphs and Tait's decomposition (`faceColorable_four_iff_two_even_subgraphs`, `faceColorable_four_of_tait_decomposition`), vertex 4-colouring via two vectors in the $\mathbb{F}_2$-linear face-even edge submodule (`colorable_four_iff_two_faceEven_or_cover`), and Heawood's 1898 $\mathbb{F}_3$ face-sign holonomy & edge-state equivalence (`heawood_f3_vertex_sum_eq_zero`, `colorable_four_iff_heawood_zmod3`).
- **[`BookShowcase.lean`](FourColor/BookShowcase.lean):** Packages the standalone proof of the **Five-Colour Theorem** (`sphericalMap_five_color_direct`, `planeMap_five_color_direct`) in the format of *"Proofs from THE BOOK"* (`Chapter35`) side-by-side with the **Four-Colour Theorem** (`sphericalMap_four_color`, `planeMap_four_color`) and positive/negative non-vacuity witnesses.
- **[`K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean):** Formulates the Four-Colour reduction as an explicit 3-rule terminating $K_3$-patch graph rewrite system (`K3RingSplice` and `ReducesToTrivialK3`).
- **[`ExplainingTheProof.md`](ExplainingTheProof.md):** First-principles visual walkthrough explaining both the physical colouring process and the four static Lean proof blocks from scratch.

---

## Codebase Decomposition: Novel Mathematics vs. Data vs. Classical Backfill

`referee_kit/verify_standalone.py` enforces that [`ClassicalPlanarInterface.lean`](FourColor/ClassicalPlanarInterface.lean) is a strict 1-module vertex cut in the import DAG and partitions the `217`-module active cone (`100,593` LOC, `14.52 MB`) into four transparent buckets:

| Tier | Modules | LOC | Share | Role |
| :--- | :---: | :---: | :---: | :--- |
| **1. Top-Level Specs & Algebra** | **`9`** | **`7,677`** | **`7.6%`** | `UnconditionalFourColor` (`320`), `VerifiedRot633` (`423`), `UnconditionalDischarging633` (`28`); `SingleRuleK3` (`1,291`) + `K3SynthDict79` (`4,339`); `SphericalKirchhoffKarp` (`137`) + `EmbWitnessPure` (`166`); `Window2BallRigidity` (`473`) + `Window2BallChords` (`500`) |
| **2. Soundness Proofs & Bridges** | `15` | `37,461` | `37.2%` | Zero-reflection soundness & walk-equivalence bridges (`TangleCore`, `FastTangleExec`, `FastTangleBridge`, `PureTangleKempe`, `PureTangleSoundness`, `GenericRotOccGlue`, `DischargingCore`, `DischargingPure`, `DischargingWalkEval`, `DampedB2Core`, `DampedB2Soundness`, `DischargingSoundness`, `EmbWitnessB2Geometry`, `EmbWitnessToRotOcc`) + `ClassicalPlanarInterface` (`75`) |
| **3. Certificate & Synthesis Data** | `131` | `35,970` | `35.8%` | Explicit `35`-schema rule table + `633` RSST cyclic rotations (`DischargingData633`, `RotSpecs633`), pure-kernel `seedK3` / `Rot633` / `Karp66` verifiers (`K3SynthPure79`, `K3SynthMarked200`, `VerifiedRotPure633`, `KarpPure66`), prime tangle & registry specs (`FastTangleData633`, `K3SynthExec`, `FastTangleCerts633`, `FastTangleRegistry633`), `64` zero-snapshot Kempe closure shards (`PureCerts00..63`, `89.0 KB`), and `57` pure-kernel 1-root mutex-clique discharging shards (`Damped*`) |
| **4. Classical Planar-Graph Library** | `62` | `19,485` | `19.4%` | Zero-reflection planar map theory not yet in `Mathlib4` (`SimpleGraph/` `32` modules, `10,567` LOC including `SphericalEquiv`; `FourColor/Reducibility/` `30` modules, `8,918` LOC: Euler's formula, cellular $\mathbb{F}_2$ homology, Kempe chains, Birkhoff 3/4/5-ring separation, Catalan Kempe closure, triangulation-free contraction) |
| **Total Active Cone** | **`217`** | **`100,593`** | **`100%`** | **`0` `native_decide`, `0` `sorry`, `0` custom macros, `0` `partial`, `0` custom axioms — strictly Lean 4's `3` standard axioms `[propext, Classical.choice, Quot.sound]` across all `217` modules** |

---

## First-Principles Generation & Independent Verification

By default (`--from-scratch`), [`referee_kit/generate_from_first_principles.py`](referee_kit/generate_from_first_principles.py) and [`referee_kit/verify_standalone.py`](referee_kit/verify_standalone.py) regenerate the `66` discharging rules from `schemas35`, compile `K3Prog` triangle programs directly from the `79` prime atom subgraphs via triangle-ear peeling, synthesize all `17,620` canonical tangle entries + `4` wheel-sector bimodules + `200` marked C-quotients from `seedK3`, and discover 2-ball configuration witnesses + B&B closures from scratch across all `39,235` link words:

```bash
# Track A: First-principles Python 3 generation & DAG cut audit (default = --from-scratch; pass --use-cached for fast replay)
python3 referee_kit/verify_standalone.py

# Track B: First-principles Lean 4 kernel + #print axioms audit
zsh referee_kit/run_kernel_audit.sh

# Full suite (Track A + Track B + Navigator regression tests; add USE_CACHED=1 for cached replay)
make verify
```
