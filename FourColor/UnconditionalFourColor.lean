import VerifiedRot633
import UnconditionalDischarging633
import K3SynthMarked200

/-!
# UnconditionalFourColor: Forward-Inductive Lean 4 Proof of the Four-Color Theorem

Eliminates all unproved module parameters and `MinimalCounterexample` assumptions from the
`seedK3` tangle + 2-ball Kirchhoff–Karp discharging formalization over
`Mathlib.Combinatorics.SimpleGraph`:
1. **Unembedded Planarity & Specification Triangle (`SphericalEquiv`)**:
   - `SimpleGraph.IsPlanar.colorable_four`: Every finite planar simple graph `G : SimpleGraph V`
     (`G.IsPlanar`, closed under isomorphism and subgraphs, with non-planar `K₅` and `K₃,₃`) is
     properly 4-colorable (`G.Colorable 4`).
   - `connected_sphericalMap_iff_planeMap_mapIso` & `isPlanar_and_connected_iff_planeMap_iso`:
     Two-way combinatorial map isomorphism between connected homological `SphericalMap`s (`R.Fills`)
     and inductively generated `PlaneMap`s (`vertex` / `grow` / `split`).
2. **Forward Strong Induction (`ClaimGlue` + `GenericRotOccGlue`)**:
   Every spherical map splits by strong induction on active support into either a proper
   4-coloring lifted from strictly smaller spherical maps (`noSep_or_colorable`,
   `noShortSep_or_colorable`, `internally6_or_colorable`, and
   `VerifiedRotRegistry.colorable_of_hasRotOcc`) or an `Internally6` triangulation in both
   orientations.
3. **100% Load-Bearing `seedK3` Synthesis Across All 633 RSST Configurations
   (`VerifiedRot633` + `K3SynthDict79` + `K3SynthMarked200`)**:
   All `633` RSST reducible configurations (`249 D + 333 CF + 51 CM`) derive their validity
   deductively from `SingleRuleK3.K3Prog.seedK3` with zero uncertified DFS fallback and zero
   certificate snapshots:
   - `79` prime boundary tangles (`17,620` canonical balanced partitions, `K3SynthDict79`),
   - `4` wheel-sector bimodules powering closed cyclic 2-pole traces on all `6` buried wheels,
   - `200` marked C-quotient atoms across all `384` C-reducible configurations (`K3SynthMarked200`).
4. **`UnconditionalDischarging633.embWitnessUnavoidable633` (`DischargingSoundness`)**:
   Global Gauss–Bonnet (`∑ (6 - deg) ≥ +12`), positive 2-ball skew-symmetric Kirchhoff discharging
   (`R = 66` oriented / `35` mirror-paired rules at `scale = 10`), closed-form 3-gram tail
   elimination (`d ≥ 15`), and verified 2-ball immersion rigidity (`5 ≤ d ≤ 14`).

Exports unembedded `IsPlanar`, `Fin n`, and universe-polymorphic `[Fintype V]` theorems with zero
unproved assumptions, zero `sorry`, zero `native_decide`, and zero custom `axiom` declarations.
-/

/-- **Unconditional Four-Color Theorem for Homological `SphericalMap`s (`Fin n`)**. -/
theorem sphericalMap_four_color {n : ℕ} (M : SimpleGraph.SphericalMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot633.four_color_spherical_of_embWitness633
    UnconditionalDischarging633.embWitnessUnavoidable633 M

/-- **Unconditional Four-Color Theorem for Inductively Generated `PlaneMap`s (`Fin n`)**. -/
theorem planeMap_four_color {n : ℕ} (M : SimpleGraph.PlaneMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot633.four_color_planeMap_of_embWitness633
    UnconditionalDischarging633.embWitnessUnavoidable633 M

/-- **Universe-Polymorphic Four-Color Theorem via Graph Isomorphism to a `SphericalMap`**. -/
theorem spherical_four_color_of_iso {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (M : SimpleGraph.SphericalMap n) (iso : G ≃g M.graph) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := sphericalMap_four_color M
  exact ⟨c.comp iso.toHom⟩

/-- **Universe-Polymorphic Four-Color Theorem via Graph Isomorphism to a `PlaneMap`**. -/
theorem plane_four_color_of_iso {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (M : SimpleGraph.PlaneMap n) (iso : G ≃g M.graph) :
    G.Colorable 4 := by
  obtain ⟨c⟩ := planeMap_four_color M
  exact ⟨c.comp iso.toHom⟩

/-- **Universe-Polymorphic `[Fintype V]` Four-Color Theorem**:
Any finite simple graph `G : SimpleGraph V` equipped directly with a face-filling rotation system
`(R : SimpleGraph.RotationSystem G)` (`hFills : R.Fills`) is properly 4-colorable. -/
theorem spherical_four_color_fintype {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (R : SimpleGraph.RotationSystem G)
    (hFills : R.Fills) :
    G.Colorable 4 :=
  let e := Fintype.equivFin V
  spherical_four_color_of_iso G
    (SimpleGraph.SphericalMap.ofEquiv G e R hFills)
    (SimpleGraph.SphericalMap.equivGraphIso G e)

/-- **Unconditional Four-Color Theorem for Unembedded Finite Planar Graphs (`SimpleGraph.IsPlanar`)**:
Every finite planar simple graph `G : SimpleGraph V` is properly 4-colorable. -/
theorem SimpleGraph.IsPlanar.colorable_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsPlanar) :
    G.Colorable 4 :=
  let ⟨R, hFills⟩ := hG
  spherical_four_color_fintype G R hFills

/-- **Top-Level `[Fintype V]` Unembedded Planar Four-Color Theorem**. -/
theorem planar_four_color_fintype {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsPlanar) :
    G.Colorable 4 :=
  hG.colorable_four

/-- **Specification Equivalence 1 (`Connected SphericalMap ↔ PlaneMap`)**:
A homological `SphericalMap n` has a connected underlying graph if and only if it is map-isomorphic
to `SphericalMap.ofPlaneMap P` for an inductively generated `P : PlaneMap n`. -/
theorem connected_sphericalMap_iff_planeMap_mapIso {n : ℕ} (M : SimpleGraph.SphericalMap n) :
    M.graph.Connected ↔
      ∃ P : SimpleGraph.PlaneMap n, Nonempty (M.MapIso (SimpleGraph.SphericalMap.ofPlaneMap P)) :=
  M.connected_iff_exists_planeMap_mapIso

/-- **Specification Equivalence 2 (`IsPlanar ∧ Connected ↔ PlaneMap` Isomorphism)**:
A finite simple graph `G` is planar and connected if and only if it is graph-isomorphic to an
inductively generated `P : PlaneMap n` for some `n : ℕ`. -/
theorem isPlanar_and_connected_iff_planeMap_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.IsPlanar ∧ G.Connected ↔
      ∃ (n : ℕ) (P : SimpleGraph.PlaneMap n), Nonempty (G ≃g P.graph) :=
  SimpleGraph.isPlanar_and_connected_iff_exists_planeMap_iso G

/-- **Kuratowski Non-Planarity Witness 1 (`K₅`)**: `K₅` is not planar. -/
theorem kuratowski_K5_not_isPlanar : ¬ (⊤ : SimpleGraph (Fin 5)).IsPlanar :=
  SimpleGraph.not_isPlanar_completeGraph_five

/-- **Kuratowski Non-Planarity Witness 2 (`K₃,₃`)**: `K₃,₃` is not planar. -/
theorem kuratowski_K33_not_isPlanar :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsPlanar :=
  SimpleGraph.not_isPlanar_k33

/-- **Companion Certificate 1**: All `79` prime tangle tables (`17,620` canonical entries) are
synthesized bit-for-bit identically from `SingleRuleK3.K3Prog.seedK3`. -/
theorem single_K3_generates_all_79_prime_tangles :
    K3SynthExec.checkAll79FromSeedK3 = true :=
  K3SynthDict79.dict79Exec_all79_synthesized_from_seedK3

/-- **Companion Certificate 2 (`0` reflection axioms)**: Pure-kernel proof that all `79` `K3Prog`
programs start at `seedK3` and match every interior, spoke, and boundary-arc edge of their prime atoms. -/
theorem all_79_k3progs_cover_atom_graphs :
    K3SynthExec.checkAll79ProgCover = true :=
  K3SynthDict79.all79_progs_cover_atom_graphs

/-- **Companion Certificate 3 (`0` reflection axioms)**: Pure deductive proof that the `seedK3`-synthesized
`79`-table prime dictionary `synthDict79FromSeedK3` satisfies `checkPrimeDictValid = true` without
invoking `checkPrimeDictValid` inside `native_decide`. -/
theorem synth_dict79_valid_from_seedK3 :
    FastTangleExec.checkPrimeDictValid K3SynthExec.synthDict79FromSeedK3 = true :=
  K3SynthDict79.synthDict79_valid_from_seedK3

/-- **Companion Certificate 4 (`0` reflection axioms)**: Pure deductive proof from `seedK3` that all
`4` single-triangle 4-strand wheel-sector bimodules (`W_piv0, W_fan1, W_fan2, W_fan3`) satisfy
`checkBimodAtomValid = true`. -/
theorem synth_wheel4_valid_from_seedK3 :
    K3SynthMarked200.wheelDict4.all FastTangleExec.checkBimodAtomValid = true :=
  K3SynthMarked200.wheelDict4_valid_from_seedK3

/-- **Companion Certificate 5 (`0` reflection axioms)**: Pure-kernel proof that all `200` marked
C-quotient `K3Prog` programs (`17 L + 144 M + 39 R`) start at `seedK3` and match their exact
quotient equality & inequality graphs. -/
theorem synth_marked200_valid_from_seedK3 :
    K3SynthMarked200.checkMarkedK3Dict FastTangleData633.dict79Exec K3SynthMarked200.mdict200 = true :=
  K3SynthMarked200.mdict200_valid_from_seedK3
