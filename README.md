# Deductive Lean 4 Proof of the Four-Colour Theorem

> **Navigation Funnel (Macro → Narrow):** Start here or in **[`GUIDE.md`](GUIDE.md)** for the locked `633`-config Lean 4 proof baseline (`FourColor/` + `SimpleGraph/`) → **[`STATUS.md`](STATUS.md)** & **[`PLAN.md`](PLAN.md)** for the verified 6-paper research portfolio (`N = 584` Lean 4 proof, `10` zero-import Lean 4 modules / `426` theorems, and active open frontiers) → **[`NewIdeas/active_spine/manuscripts/README.md`](NewIdeas/active_spine/manuscripts/README.md)** for all `6` companion PDFs → **[`NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md`](NewIdeas/barriers_and_dead_ends/BARRIERS_CATALOG.md)** for proven dead ends. Agents: start with **[`AGENTS.md`](AGENTS.md)**.

<p align="center">
  <img src="screenshot.png" alt="Deductive Lean 4 Proof of the Four-Colour Theorem" width="720" />
</p>

An unconditional, forward strong-inductive Lean 4 proof of the Four-Colour Theorem directly over `Mathlib.Combinatorics.SimpleGraph` (**`0` `native_decide`**, `0` `sorry`, `0` custom macros, `0` `partial`, `0` custom axioms, `0` `MinimalCounterexample`—relying strictly on Lean 4's three standard axioms `[propext, Classical.choice, Quot.sound]`), paired with a **60-line pure-`Mathlib` zero-trust specification gate** ([`FourColor/Statements.lean`](FourColor/Statements.lean) + [`FourColor/Main.lean`](FourColor/Main.lean) + [`Challenge.lean`](Challenge.lean) + [`comparator.json`](comparator.json); see **[`GUIDE.md`](GUIDE.md)** for a concise audit & reading guide).

The proof separates **textbook planar-graph foundations** behind a strict 1-module vertex cut from Layer 4's **`7,910`-line top-level proof specification & algebraic core**:

1. **Pure-`Mathlib` Euler Zero-Trust Gate (`V + F = E + 2 → G.Colorable 4`):** [`FourColor/Statements.lean`](FourColor/Statements.lean) (`60` lines) imports **only untouched upstream `Mathlib`** (`0` local files), defining finite spherical graphs via Euler's polyhedral formula $V + F = E + 2$ (`IsEulerSphereMap` and disconnected `IsPlanarEuler`). [`FourColor/Main.lean`](FourColor/Main.lean) proves exact two-way equivalence with vanishing cellular $\mathbb{F}_2$ homology (`isEulerSphereMap_iff : IsEulerSphereMap G ↔ G.IsPlanar ∧ G.Connected`), discharges all six `Challenge.lean` targets (`four_color_euler`, `four_color_planar`, `five_color_planar`, and $K_4$ / $K_5$ / $K_{3,3}$ non-vacuity), and exports the 3-part Farkas Duality Trilogy.
2. **In-Kernel Single-Rule $K_3$ Ear-Peeler & Unified Allowed-Pairing Farkas Reducibility (`0` `native_decide`, `0` Hardcoded `K3Prog`s):** All `633` RSST reducible configurations (`249 D + 384 C`) derive their graph specifications directly from [`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean) (`rsst633Configs`) + [`FastTangleData633.lean`](FourColor/Tangles/FastTangleData633.lean) (`493` LOC, `384` C-contraction edge sets) and synthesize their `SingleRuleK3.K3Prog` (`seedK3` / `glueK3` / `forgetVertex`) programs **inside Lean's kernel** via `synthMinFillOps` / `synthDProg` / `synthCProg` in [`PureTangleKempe.lean`](FourColor/Tangles/PureTangleKempe.lean). Final reducibility is closed uniformly across all `249 D` and `384 C` entries by `relative_allowed_farkas_of_basin` at `hi = 2` ([`TwoConeFarkas.lean`](FourColor/TwoConeFarkas.lean), `3,002` LOC: radix $B = (hi + 1) \cdot 4^r = 3 \cdot 4^r$, winning weight $-(hi - 1) B^{k-\ell} - 1 = -B^{k-\ell} - 1$, $w_3 \equiv 0$, $\theta \in \{1, 2\}$), compiling every bit-parallel 2-cone Catalan Kempe basin (`PureCerts00..31`, `128 KB`) in closed form into two Catalan-cone weights satisfying $w_1 + w_2 = -1$ outside extendable colourings—paired with [`PlanarSpanFarkas.lean`](FourColor/PlanarSpanFarkas.lean) (1-cone zero-Kempe sufficiency) and [`ZeroKempeObstruction.lean`](FourColor/ZeroKempeObstruction.lean) (proving 1-cone linearity provably fails below degree 15).
3. **Human-Readable `35`-Schema Kirchhoff Discharging & 10/10 Witness-Free Circular DP (`0` Trees, `0` Gauges, `0` `native_decide`):** All `66` oriented positive 2-ball rules are generated directly in [`DischargingData633.lean`](FourColor/Discharging/DischargingData633.lean) from `35` one-line schemas (`4` achiral + `31` chiral, `w ∈ {1, 2}` at `scale = 10`, zero potential `Φ ≡ 0`, zero hex blobs), yielding a pure-kernel 3-gram bound `cpVal ≤ 6` (`KarpPure66`, `0` `native_decide`) that eliminates every degree $d \ge 15$ hub algebraically (`10(6 - d) + 6d = 60 - 4d ≤ 0`) and closes **all `10/10` degrees** $5 \le d \le 14$ (`39,235` canonical link words) **witness-free** in-kernel via [`H9CircularDP.lean`](FourColor/Discharging/H9CircularDP.lean) + [`H9CircularDPSoundness.lean`](FourColor/Discharging/H9CircularDPSoundness.lean) (`5`-bit domain masks, mutex cliques, exact `in - out` cancellation, charge-first branching, `0` `B2Node` trees, `0` gauges) over just **`811` decoupled topological fan patterns** (`topoEmbs` expanded in-kernel via `expandTopoEmbs` $\to$ `1,194` concrete across `49` `H9Deg05..14` shards, `3,235` LOC; `by decide +kernel`).
4. **2-Ball Pinch-Resolved Immersion Rigidity & Strict 1-Module Classical Boundary:** Proves local 2-ball degree patterns (`walkRightPure`) embed rigidly into global spherical triangulations (`Window2BallRigidity`, `Window2BallChords`, `VerifiedRot633`), while [`ClassicalPlanarInterface.lean`](FourColor/ClassicalPlanarInterface.lean) isolates all `62` zero-reflection classical planar-graph modules (`19,515` LOC—Euler 1752, Kempe 1879, Heawood 1890, Birkhoff 1913, Mac Lane 1937, Tutte 1963) behind a single verified vertex cut.

> **Repository Visibility Note:** This repository (`kylemath/GraphColourDeductiveSolver`) is currently **private** during manuscript preparation and submission.

---

## Top-Level Formalized Theorems

In [`FourColor/Statements.lean`](FourColor/Statements.lean) + [`FourColor/Main.lean`](FourColor/Main.lean) (zero-trust Euler gate) and [`FourColor/UnconditionalFourColor.lean`](FourColor/UnconditionalFourColor.lean) + [`SphericalEquiv.lean`](SimpleGraph/PlaneMap/SphericalEquiv.lean):

```lean
-- Pure-Mathlib Euler statements (FourColor/Statements.lean, proved in FourColor/Main.lean):
theorem four_color_euler  : ∀ {V : Type*} [Finite V] (G : SimpleGraph V), IsEulerSphereMap G → G.Colorable 4
theorem four_color_planar : ∀ {V : Type*} [Finite V] (G : SimpleGraph V), IsPlanarEuler G → G.Colorable 4
theorem five_color_planar : ∀ {V : Type*} [Finite V] (G : SimpleGraph V), IsPlanarEuler G → G.Colorable 5

-- Homological & combinatorial map formulations (UnconditionalFourColor.lean & SphericalEquiv.lean):
theorem SimpleGraph.IsPlanar.colorable_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsPlanar) : G.Colorable 4

theorem sphericalMap_four_color {n : ℕ} (M : SimpleGraph.SphericalMap n) : M.graph.Colorable 4

theorem planeMap_four_color {n : ℕ} (M : SimpleGraph.PlaneMap n) : M.graph.Colorable 4

theorem SimpleGraph.IsPlanar.of_isMinorOf {V₀ V : Type*}
    [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} (hm : IsMinorOf G₀ G) (hG : G.IsPlanar) : G₀.IsPlanar

theorem not_isPlanar_of_k5_minor  {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hm : IsMinorOf (⊤ : SimpleGraph (Fin 5)) G) : ¬ G.IsPlanar

theorem not_isPlanar_of_k33_minor {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hm : IsMinorOf (completeBipartiteGraph (Fin 3) (Fin 3)) G) : ¬ G.IsPlanar
```

### Companion & Structural Modules (Outside the `175`-Module Core Cone)

- **[`GUIDE.md`](GUIDE.md) + [`Statements.lean`](FourColor/Statements.lean) + [`Main.lean`](FourColor/Main.lean) + [`Challenge.lean`](Challenge.lean):** Zero-trust pure-`Mathlib` Euler trust gate, `comparator.json` configuration for `leanprover/comparator` (`nanoda`), unified proof spine, and symbol-to-Lean dictionary.
- **[`ZeroKempeObstruction.lean`](FourColor/ZeroKempeObstruction.lean) & [`docs/farkas/`](docs/farkas/README.md):** Completes the 3-part Farkas Duality Trilogy (`PlanarSpanFarkas` $\to$ `ZeroKempeObstruction` $\to$ `TwoConeFarkas`) by constructing an inductive $T_6$ `TileTree` planar ghost $g_T \in \operatorname{Col}_{\mathbb{Z}}(P_{2K+4})$ and the 132-vertex internally 6-connected triangulation `G132`, proving 1-cone zero-Kempe Farkas certificates cannot eliminate degree $\le 14$ (with full history, cone geometry, SOTA comparison, and applications in [`docs/farkas/README.md`](docs/farkas/README.md) & [`docs/farkas/index.html`](docs/farkas/index.html)).
- **[`ConstructiveShowcase.lean`](FourColor/ConstructiveShowcase.lean):** End-to-end **100% `Classical.choice`-free** (`[propext]` only, `#eval`-executable) showcase including automatic top-down reduction-tree discovery and 4-colouring (`autoFourColor_valid`), constructive Kempe 5-colouring (`computeKempeFiveColoring_valid`), and certified reduction-tree uncontraction (`computeFourColoringFromTree_valid`).
- **[`SimpleEquivalences.lean`](FourColor/SimpleEquivalences.lean):** Rests solely on Layer 1 (`SimpleGraph/PlaneMap/`) and proves four whole-theorem $\mathbb{F}_2$ and $\mathbb{F}_3$ reformulations of map colouring united by $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ (bipartite teams, Tait border-loop decomposition, $\mathbb{F}_2$-linear face-even edge submodule, and Heawood's $\mathbb{F}_3$ face-sign holonomy).
- **[`BookShowcase.lean`](FourColor/BookShowcase.lean) & [`K3RewriteSystem.lean`](FourColor/K3RewriteSystem.lean):** Standalone *"Proofs from THE BOOK"* Five-Colour Theorem side-by-side with the Four-Colour Theorem, and explicit 3-rule terminating $K_3$-patch graph rewrite system (`ReducesToTrivialK3`).
- **[`ExplainingTheProof.md`](ExplainingTheProof.md):** First-principles visual walkthrough explaining both the physical colouring process and the static Lean proof architecture from scratch.

---

## Codebase Decomposition: Novel Mathematics vs. Data vs. Classical Backfill

`referee_kit/verify_standalone.py` enforces that [`ClassicalPlanarInterface.lean`](FourColor/ClassicalPlanarInterface.lean) is a strict 1-module vertex cut in the import DAG and partitions the `175`-module active cone (`65,924` LOC) into four transparent buckets:

| Tier | Modules | LOC | Share | Role |
| :--- | :---: | :---: | :---: | :--- |
| **1. Top-Level Specs & Algebra** | **`10`** | **`7,910`** | **`12.0%`** | `UnconditionalFourColor` (`285`), `VerifiedRot633` (`370`), `UnconditionalDischarging633` (`28`); `SingleRuleK3` (`1,291`), `PlanarSpanFarkas` (`1,658`), `TwoConeFarkas` (`3,002`, unified `InAllowedBasin` / `relative_allowed_farkas_of_basin`); `SphericalKirchhoffKarp` (`137`) + `EmbWitnessPure` (`166`); `Window2BallRigidity` (`473`) + `Window2BallChords` (`500`) |
| **2. Soundness Proofs & Bridges** | `15` | `32,534` | `49.4%` | Zero-reflection soundness, in-kernel ear-peeler & witness-free DP verifiers (`TangleCore`, `PureTangleKempe`, `PureTangleSoundness`, `GenericRotOccGlue`, `DischargingCore`, `DischargingPure`, `DischargingWalkEval`, `DampedB2Core`, `DampedB2Soundness`, `H9CircularDP`, `H9CircularDPSoundness`, `DischargingSoundness`, `EmbWitnessB2Geometry`, `EmbWitnessToRotOcc`) + `ClassicalPlanarInterface` (`75`) |
| **3. Certificate & Synthesis Data** | `88` | `5,965` | `9.0%` | Explicit `35`-schema rule table + `633` RSST cyclic rotations (`DischargingData633`, `RotSpecs633`), pure-kernel `Rot633` / `Karp66` verifiers (`VerifiedRotPure633`, `KarpPure66`), single-source-of-truth C-specs & unified 2-stratum registry (`FastTangleData633` `493` LOC, `FastTangleCerts633`, `FastTangleRegistry633`), `32` zero-snapshot 2-cone Kempe shards (`PureCerts00..31`, `128 KB`), and `49` witness-free `H9Deg*` shards (`811` decoupled `topoEmbs` $\to$ `1,194` concrete, `0` `B2Node` trees, `0` gauges) |
| **4. Classical Planar-Graph Library** | `62` | `19,515` | `29.6%` | Zero-reflection planar map theory not yet in `Mathlib4` (`SimpleGraph/` `32` modules, `10,597` LOC including `SphericalEquiv`; `FourColor/Reducibility/` `30` modules, `8,918` LOC: Euler's formula, cellular $\mathbb{F}_2$ homology, Kempe chains, Birkhoff 3/4/5-ring separation, Catalan Kempe closure, triangulation-free contraction) |
| **Total Active Cone** | **`175`** | **`65,924`** | **`100%`** | **`0` `native_decide`, `0` `sorry`, `0` custom macros, `0` `partial`, `0` custom axioms — strictly Lean 4's `3` standard axioms `[propext, Classical.choice, Quot.sound]` across all `175` modules** |

---

## First-Principles Generation & Independent Verification

By default (`--from-scratch`), [`referee_kit/generate_from_first_principles.py`](referee_kit/generate_from_first_principles.py) and [`referee_kit/verify_standalone.py`](referee_kit/verify_standalone.py) regenerate the `66` discharging rules from `schemas35`, compile all `1,017` `SingleRuleK3.K3Prog` programs (`633` D-programs + `384` C-quotient programs) directly from raw configuration graphs via triangle-ear peeling, synthesize every boundary extendability mask directly from `seedK3`, verify strict Two-Pairing (`θ ∈ {1, 2}`, `w_3 ≡ 0`) Farkas closure across all `633` configurations (`249 D + 384 C`) plus explicit unquotiented `cubeCorner` and $B = 3 \cdot 4^r$ weight checks, and discover 2-ball configuration witnesses + B&B closures from scratch across all `39,235` link words:

```bash
# Track A: First-principles Python 3 generation & DAG cut audit (default = --from-scratch; pass --use-cached for fast replay)
python3 referee_kit/verify_standalone.py

# Track B: Pure-Mathlib Statements.lean + strict Expr.equal gate + Lean 4 kernel + #print axioms audit
zsh referee_kit/run_kernel_audit.sh

# Full suite (Track A + Track B + Navigator regression tests; add USE_CACHED=1 for cached replay)
make verify
```

### Build & Memory Profile (`referee_kit/build_incremental.py`)

Because `SimpleGraph/` uses `Mathlib.Combinatorics.SimpleGraph.*` module prefixes alongside an external prebuilt `Mathlib` tree, compilation is driven by [`referee_kit/build_incremental.py`](referee_kit/build_incremental.py) (which verifies upfront that zero local `SimpleGraph/` modules collide with tracked upstream `Mathlib` files). Every $r \ge 13$ reducibility configuration in `PureCerts00..31` is isolated in its own `decide +kernel` theorem so Lean's kernel reclaims WHNF expression-cache pages between configurations (reducing single-worker peak RSS on $r = 14$ shards from `~116 GiB` on multi-configuration blocks to `~15–25 GiB`). Parallelism is split by memory class via `LEAN_DISCHARGING_WORKERS` (default `6`, `< 2 GiB`/worker) and `LEAN_REDUCIBILITY_WORKERS` (default `1` for 32–48 GB machines; raise to `2–4` on $\ge 128$ GB hosts).
