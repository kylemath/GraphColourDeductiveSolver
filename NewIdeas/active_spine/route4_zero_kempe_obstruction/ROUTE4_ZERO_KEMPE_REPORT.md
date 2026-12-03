# Route 4 Report: Unconditional Sharp Degree-14 Zero-Kempe Unavoidability Wall on `G132`

**Date:** 2026-12-03  
**Location:** `NewIdeas/active_spine/route4_zero_kempe_obstruction/`  
**Baseline Status:** `0` modifications to tracked baseline proof files (`FourColor/`, `SimpleGraph/`, `Challenge.lean`, `referee_kit/`, `Papers/`).  
**Verification Command:** `python3 NewIdeas/active_spine/route4_zero_kempe_obstruction/verify_route4.py` (`lean -j 1`, single-core).

---

## Executive Summary

All four referee gaps previously identified in `FourColor/ZeroKempeObstruction.lean` **and** the final discrete Jordan-disk annulus compiler gap have been completely closed in four standalone, pure-kernel Lean 4 modules with **zero `sorry`**, **zero `native_decide`**, **zero custom axioms**, **zero `set_option maxHeartbeats`**, and **zero compiler warnings**:

| Module | Lines | Single-Core Compile (`lean -j 1`) | Errors / Warnings | Forbidden Constructs |
| :--- | ---: | ---: | :---: | :---: |
| [`G132SphericalMap.lean`](G132SphericalMap.lean) | 1,512 | `17.51s` `[checked]` | `0 / 0` `[checked]` | `0` `[checked]` |
| [`G132ZeroKempeBridge.lean`](G132ZeroKempeBridge.lean) | 2,352 | `12.97s` `[checked]` | `0 / 0` `[checked]` | `0` `[checked]` |
| [`TileTreeSphericalMap.lean`](TileTreeSphericalMap.lean) | 3,223 | `19.65s` `[checked]` | `0 / 0` `[checked]` | `0` `[checked]` |
| [`G132DiskImpossibility.lean`](G132DiskImpossibility.lean) | 3,521 | `51.09s` `[checked]` | `0 / 0` `[checked]` | `0` `[checked]` |
| **Total** | **10,608** | **`101.22s`** `[checked]` | **`0 / 0`** `[checked]` | **`0`** `[checked]` |

All **39** headline theorems were audited via `#print axioms` (`verify_route4.py`, `3.82s`): every theorem depends strictly on Lean's three standard axioms `['Classical.choice', 'Quot.sound', 'propext']` (`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms) `[checked]`.

### Headline Unconditional Theorem (`zero_kempe_deg14_unavoidability_wall`)

In [`G132DiskImpossibility.lean`](G132DiskImpossibility.lean) (`L3339`), with **zero `TileTree` or annulus interface hypotheses** exposed to the caller:

```lean
theorem zero_kempe_deg14_unavoidability_wall :
    SimpleGraph.SphericalMap.ClaimGlue.Internally6 G132Map ∧
    G132Map.Triangulated ∧
    (∀ v : Fin 132, G132.degree v = 5 ∨ G132.degree v = 15) ∧
    (∀ (r : ℕ) (D : G132Deg14Disk r),
      ¬ ∃ w : (Fin r → Fin 4) → ℚ,
        (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
        (∀ π : NCPartition r, π.Proper →
          ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : ℚ) = 0) ∧
        (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk D.I r D.ρ κ → 0 < w κ)) ∧
    (∀ (r : ℕ) (D : G132Deg14Disk r),
      ¬ ∃ w : (Fin r → Fin 4) → ℝ,
        (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
        (∀ π : NCPartition r, π.Proper →
          ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : ℝ) = 0) ∧
        (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0_disk D.I r D.ρ κ → 0 < w κ))
```

More generally, `G132_deg14_disk_no_zero_kempe_farkas` (`L3293`) proves the exact same obstruction over **every strictly ordered commutative ring `R`** (`ℤ`, `ℚ`, `ℝ`, …) for every ring size `r ≥ 3` and every `D : G132Deg14Disk r`, together with an explicit non-negative integer planar-span ghost `g_D ∈ Col_ℤ(P_r)` vanishing on `S0_disk D.I r D.ρ` and strictly positive at a proper non-extendable ring colouring `κ₀`.

---

## Module-by-Module Verification Summary

### 1. Planarity, Triangulation, & Internal 6-Connectivity of `G132` (Gap #2) — **CLOSED `[checked]`**

**File:** [`G132SphericalMap.lean`](G132SphericalMap.lean) (namespace `Route4.G132SphericalMap`, `1,512` lines, `17.51s`)

- **Explicit Rotation System & Spherical Embedding:**
  - `R132 : RotationSystem G132` (`L327`): explicit 132-vertex cyclic neighbor table (`g132CyclicNbrs`), dart-to-face labeling (`g132CyclicFaces`, 260 faces), and face representatives (`g132FaceReps`), all kernel-verified via `decide +kernel`.
  - `G132_connected : G132.Connected` (`L399`), `R132_card_face : Nat.card R132.Face = 260` (`L539`), `G132_natCard_edgeSet : Nat.card G132.edgeSet = 390` (`L566`).
  - `G132_isEulerSphereMap : FourColor.Statements.IsEulerSphereMap G132` (`L572`, $132 + 260 = 390 + 2$) and `R132_fills : R132.Fills` (`L577`).
  - `G132Map : SimpleGraph.SphericalMap 132` (`L582`, with `G132Map.graph = G132`) and `G132Map_triangulated : G132Map.Triangulated` (`L652`).
- **Internal 6-Connectivity (`ClaimGlue.Internally6`):**
  - `G132Map_noSep : NoSep G132Map` (`L709`), `G132Map_mirror_noSep` (`L722`), `G132_hubs_indep` (`L731`), `G132_no_chordless_C4` (`L740`), `G132_chordless_C5_center` (`L801`, proving every chordless 5-cycle is the 5-star link of a unique degree-5 vertex).
  - **`G132Map_internally6 : ClaimGlue.Internally6 G132Map`** (`L1487`) and **`G132Map_mirror_internally6 : ClaimGlue.Internally6 G132Map.mirror`** (`L1500`).

---

### 2. `ℤ`/`ℚ`/`ℝ` Farkas Obstruction, Annulus Pushforward, & Degree/Ring Clarifications (Gaps #1, #3, #4) — **CLOSED `[checked]`**

**File:** [`G132ZeroKempeBridge.lean`](G132ZeroKempeBridge.lean) (namespace `Route4.G132ZeroKempeBridge`, `2,352` lines, `12.97s`)

- **Ordered-Ring Farkas Impossibility (Gap #4):**
  - `no_zero_kempe_farkas_cone_sep_orderedRing` (`L113`) & `no_zero_kempe_farkas_cert_orderedRing` (`L143`): rules out Zero-Kempe Farkas certificates over **any strictly ordered commutative ring `R`** (`ℤ`, `ℚ`, `ℝ`, …).
  - Concrete `ℚ` and `ℝ` corollaries for `T_6` and arbitrary `TileTree K` (`L160–L205`).
- **Deletion Lemma & Planar Annulus Pushforward (Gap #1):**
  - `tileTree_annulus_colorable` (`L234`): structural induction on `T : TileTree K` using `FourColor.ZeroKempeObstruction.t6_deleted_vertex_colorable` proving `TileTree.graph T \ I` extends `TileTree.altBoundary` for every `I` hitting every tile of `T`.
  - `annulusPushforward_ncBasisVec_mem_colP` (`L1196`) & **`annulusPushforward_mem_colP`** (`L1391`): proves via Whitney's cluster expansion and recursive non-crossing forest insertion (`PlaneMapConstruction.split` + `RotationSystem.split_fills`) that pushing any $g_{\mathrm{out}} \in \mathrm{Col}_{\mathbb{Z}}(P_{r_{\mathrm{out}}})$ inward across any planar annulus $H \le M.\mathrm{graph}$ between distinct `RingFace`s `R_out`, `R_in` lands in $\mathrm{Col}_{\mathbb{Z}}(P_{r_{\mathrm{in}}})$.
  - **`tileTree_subpatch_no_zero_kempe_farkas`** (`L1481`): end-to-end sub-patch obstruction for any `TileTreeSubpatchAnnulus`.
  - `G132_tile_embed` (`L1587`): injective graph embeddings of all 20 `T_6` tiles into `G132`.
  - **`G132_dual_cycle_separates_hubs`** (`L1863`): exact $\mathbb{F}_2$ coboundary/homology proof on `SimpleGraph.Icosahedron` showing every nonempty even edge set in the 20-tile dual dodecahedron separates the 12 degree-15 hubs into two nonempty parts.
  - Concrete witness `t6Del6Annulus` (`L2212`) & `t6Del6_subpatch_no_zero_kempe_farkas` (`L2295`).
- **Exact Degree/Ring Clarifications (Gap #3):**
  - `T6Graph_interior_deg5` (`L2308`): `T_6` is `[5^6]` on a `6`-ring (distinct from RSST `cf_2`, which is `[6, 5^6]` on an `8`-ring).
  - `G132_degree_dichotomy` (`L2312`, `deg ∈ {5, 15}`), `G132_max_degree_15` (`L2318`), `deg14Tree_boundary_hub0_degree` (`L2327`, `degree (.inl 0) = 17`), and **`deg14Tree_not_embed_in_G132`** (`L2336`), clarifying that `deg14Tree` is named for its 14-vertex outer ring and serves as a non-injective *immersed* covering tree around a degree-15 hub rather than a simple subgraph.

---

### 3. General `TileTree` Spherical Map & Tracked Subgraph Deletion — **CLOSED `[checked]`**

**File:** [`TileTreeSphericalMap.lean`](TileTreeSphericalMap.lean) (namespace `Route4.TileTreeSphericalMap`, `3,223` lines, `19.65s`)

- **Tracked Subgraph Deletion (`L83–L228`):**
  - **`subgraph_closed_tracked`** (`L83`): refines `SphericalMap.subgraph_closed` by induction on deleted edges, producing for any `H ≤ M.graph` a spherical map `N` with `N.graph = H` whose rotation successor `N.rotation.next d` is explicitly tracked as the first `H`-dart in the `M.rotation.next` orbit of `d`!
  - **`tracked_next_eq`** (`L201`): deterministic orbit-hitting uniqueness lemma enabling direct `RingFace.step` proofs for arbitrary deleted-interior annuli.
- **Explicit Planar Spherical Map of Every `TileTree K` (`L230–L3223`):**
  - `tileTreeRot : (T : TileTree K) → TileTreeRot T` (`L2903`): structural induction over `TileTree.base` and `TileTree.addLeaf`, explicitly splicing cyclic neighbor permutations at the three attachment vertices `(L0, L1, L2)` while preserving all triangular interior faces and the outer `2*(K+2)`-ring face.
  - **`tileTreeRot_card_face`** (`L2971`): proves exact Euler face count `Nat.card (tileTreeRot T).rot.Face = 16 * K + 1` (`|V| = 8K + 4`, `|E| = 24K + 3`, satisfying $V - E + F = 2$).
  - **`tileTreeSphericalMap`** (`L3154`): packages every `T : TileTree K` as a genuine `SimpleGraph.SphericalMap (8 * K + 4)` (via `fills_of_euler_fin`).
  - **`tileTree_R_out`** (`L3179`): certifies the canonical outer `2*(K+2)`-ring as a `RingFace` of `tileTreeSphericalMap T`.

---

### 4. Discrete Jordan-Disk Compiler & Unconditional Wall on `G132` — **CLOSED `[checked]`**

**File:** [`G132DiskImpossibility.lean`](G132DiskImpossibility.lean) (namespace `Route4.G132DiskImpossibility`, `3,521` lines, `51.09s`)

- **§1 Interface-Free Disk Patch Specification (`L43–L385`):**
  - `S0_disk I r ρ` (`L48`): exact 4-colouring extendability of ring `ρ` across interior `I ⊆ Fin 132`.
  - `G132Deg14Disk r` (`L64`): any nonempty interior `I ⊆ Fin 132` with `∀ v ∈ I, G132.degree v ≤ 14` bounded by a simple cyclic ring `ρ` of length `r ≥ 3` whose cyclic sectors around every ring vertex `ρ(t+1)` sweep strictly inside `I` from `ρ(t)` to `ρ(t+2)` (`ring_sector`). Zero `TileTree` or annulus assumptions!
  - Derives `hub_avoid` (`L84`), `outside_connected` (`L134`), `interior_connected` (`L209`), and `no_local_pinch` (`L333`).
- **§2 Tile-Bridge Tree Theorem (`L386–L1440`):**
  - `t6_slice_connected` (`L428`) & `t6_slice_separates_hub` (`L480`): kernel-verified local `T_6` topology lemmas showing every non-pinching interior slice of a `T_6` tile is connected and separates any two of its 3 hubs across bridge corridors.
  - `diskBridgeGraph D` (`L666`): the bridge-adjacency graph on `diskTiles D` (the `T_6` tiles hit by `D.I`).
  - **`diskBridgeGraph_connected`** (`L720`) & **`diskBridgeGraph_acyclic`** (`L1333`): proves `diskBridgeGraph D` is a **finite tree**! Uses `disk_tileSlice_connected` (`L848`) and `diskBridgeGraph_no_dual_cycle` (`L995`, reducing any dual cycle in `diskBridgeGraph D` to a hub separation via `G132_dual_cycle_separates_hubs`, contradicting `outside_connected`).
- **§3 Leaf Peeling & `ImmersedTileTree` Compiler (`L1441–L2655`):**
  - `ImmersedTileTree K S G` (`L1707`): a `T : TileTree K` paired with a graph homomorphism `π : TileTree.Vert K → Fin 132` that is an exact local rotation isomorphism at every interior vertex `.inr (t, j)` (explicitly allowing non-injective immersion on outer boundary vertices when a disk wraps around a degree-15 hub!).
  - `immersedTileTreeOfTree` (`L2494`) & `G132Deg14Disk.immersedTree` (`L2648`): peels leaves of `diskBridgeGraph D` via `finset_tree_has_leaf` (`L1601`) and glues each `T_6` leaf via `g132_leaf_glue_exists` (`L1514`, using the `S_3` orientation-reversing/preserving symmetries of `T_6`).
- **§4 Discrete Jordan-Disk Annulus Compiler (`L2657–L3285`):**
  - `g132_disk_ring_lift` (`L2657`): lifts `D.ρ` and its cyclic interior sectors step-by-step around triangles into `TileTree.Vert K` along `D.immersedTree`, identifying every exterior boundary neighbor of `I_T` with a lifted ring vertex `u_T t`.
  - **`G132Deg14Disk.exists_tileTreeSubpatchAnnulus`** (`L2959`): deletes `I_T` from `tileTreeSphericalMap T` using `subgraph_closed_tracked`, builds `R_out` and `R_in` as distinct `RingFace`s of `M_ann`, proves `paste_sound` (handling non-injective `π` on the outer boundary cleanly via `hboundary_on_uT`) and `pushforward_witness`, compiling **any** `D : G132Deg14Disk r` into a complete `TileTreeSubpatchAnnulus` with `A.S0_patch = S0_disk D.I r D.ρ`.
- **§5 Unconditional Conceptual Wall & Concrete Non-Vacuity Witnesses (`L3287–L3521`):**
  - **`G132_deg14_disk_no_zero_kempe_farkas`** (`L3293`, arbitrary strictly ordered ring `R`), `_rat` (`L3312`), `_real` (`L3321`), and **`zero_kempe_deg14_unavoidability_wall`** (`L3339`).
  - **Non-Vacuity Witness 1 (`r = 5`, single degree-5 vertex):** `g132SingleVertDisk` (`L3488`, `I = {12}`, `ρ = [0, 17, 14, 13, 15]`) and **`g132SingleVertDisk_no_farkas_rat`** (`L3492`).
  - **Non-Vacuity Witness 2 (`r = 13`, 5-tile wrap-around disk with non-injective immersion!):** `g132Wrap5TileDisk` (`L3504`, `I = {12..35} ∪ {39}`, `25` interior vertices hitting all 5 `T_6` tiles around hub `0`, `ρ = [0, 40, 8, 47, 1, 57, 5, 100, 11, 131, 7, 36, 37]`) and **`g132Wrap5TileDisk_no_farkas_rat`** (`L3512`).

---

## Honest Scope Boundaries (For Manuscript Presentation)

To maintain 100% transparency with referees:

1. **Static Zero-Kempe D-reducibility only:** The obstruction applies strictly to the static non-crossing planar-span LP / Farkas relaxation (`PlanarSpanFarkas`, i.e., proving $S_0^c \cap \mathrm{Col}_{\mathbb{Z}}(P_r) = \emptyset$ over `ℤ`/`ℚ`/`ℝ` without Kempe-chain closure or C-reducer contractions). It does **not** rule out Kempe-chain D-reducibility (e.g., Steinberger 2010's `2,822`-configuration D-only unavoidable set at $r \le 16$) or C-reducibility (indeed `G132` itself is 4-colourable and contains standard Birkhoff-diamond / RSST Kempe-reducible patches).
2. **Sharpness at degree 14 vs. 15:** Every vertex of `G132` has degree `5` or `15`. Because `zero_kempe_deg14_unavoidability_wall` obstructs every degree-$\le 14$ simple-ring disk patch `D : G132Deg14Disk r` of *any* ring size `r ≥ 3` in the internally 6-connected triangulation `G132Map`, any Zero-Kempe D-reducible unavoidable set for internally 6-connected triangulations must contain a configuration with a vertex of degree at least `15` (or use Kempe chains / C-reductions).
3. **Complete interface-free closure:** Unlike the earlier two-module checkpoint, no topological lifting step remains outside Lean — the discrete Jordan-disk compiler (`G132Deg14Disk.exists_tileTreeSubpatchAnnulus`), the general `TileTree` spherical map (`tileTreeSphericalMap`), and both non-vacuity witnesses (`r = 5` and non-injective `r = 13` wrap-around) are all 100% kernel-verified inside Lean 4.
