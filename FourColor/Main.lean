import Statements
import EulerHomology
import UnconditionalFourColor
import BookShowcase
import PlanarSpanFarkas
import TwoConeFarkas
import ZeroKempeObstruction
import G132DiskImpossibility
import Pure5PhaseTransition
import G132PinchedRing
import G132FaceWalkImpossibility
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.RotationBoundary

/-!
# Main: Zero-Trust Euler Proof Spine & Farkas Duality Trilogy

This module proves every theorem stated in the pure-`Mathlib` specification
[`FourColor/Statements.lean`](FourColor/Statements.lean) (matching [`Challenge.lean`](../Challenge.lean)
and [`comparator.json`](../comparator.json) for external verification via `leanprover/comparator`)
and exports the unified mathematical spine of the repository:

```text
  Euler Formula (V + F = E + 2)
       │  (`isEulerSphereMap_iff`: F₂ rank-nullity on ∂₂ : C₂ → C₁ → C₀)
       ▼
  Vanishing Cellular Homology (ker ∂₁ = im ∂₂, `RotationSystem.Fills`)
       ├──► Pass 1 (Primal Curvature):  ∑ 10(6 - deg v) = +120, 35 Kirchhoff schemas (`cpVal ≤ 6`)
       │      ⟹ embeds 1 of 633 RSST patches (`UnconditionalDischarging633.embWitnessUnavoidable633`)
       └──► Pass 2 (Dual Catalan Cones + `SingleRuleK3.K3Prog`):
              • 1-Cone (`PlanarSpanFarkas`): `exists_coloring_in_S0_of_farkas_cert` (0 Kempe chains)
              • 1-Cone Barrier (`ZeroKempeObstruction`): `deg14_zero_kempe_obstruction` (fails ≤ deg 14)
              • Sharp 2-Cone Collapse (`TwoConeFarkas`): `relative_two_cone_farkas_of_basin` (`w₃ ≡ 0`, closes all 633)
```

Zero `sorry`, zero `native_decide`, zero custom axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace FourColor.Main

open SimpleGraph FourColor.Statements
open scoped BigOperators

/-! ## 1. Homological Bridge: Euler's Formula $V + F = E + 2 \iff \ker \partial_1 = \operatorname{im} \partial_2$ -/

private theorem faceRelation_iff_eqvGen {V : Type*} {G : SimpleGraph V}
    (R : RotationSystem G) (d e : G.Dart) :
    R.FaceRelation d e ↔ Relation.EqvGen (fun a b : G.Dart => b = R.next a.symm) d e := by
  constructor
  · intro h
    induction h with
    | refl a => exact .refl a
    | step a => exact .rel a (R.faceNext a) rfl
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel a b hab => rw [hab]; exact .step a
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private def faceStmtEquiv {V : Type*} {G : SimpleGraph V} (R : RotationSystem G) :
    R.Face ≃
      (Quotient (Relation.EqvGen.setoid fun a b : G.Dart => b = R.next a.symm) ⊕
        { _u : Unit // IsEmpty G.Dart }) :=
  Equiv.sumCongr
    (Quotient.congr (Equiv.refl G.Dart) (faceRelation_iff_eqvGen R))
    (Equiv.refl _)

private def mapIsoFaceEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂} (φ : R₁.MapIso R₂) :
    R₁.Face ≃ R₂.Face where
  toFun := φ.mapFace
  invFun := φ.symm.mapFace
  left_inv f := by
    rcases f with q | ⟨⟨⟩, _⟩
    · refine Quotient.inductionOn q fun d => ?_
      change R₁.faceOf (φ.iso.symm.mapDart (φ.iso.mapDart d)) = R₁.faceOf d
      simp
    · rfl
  right_inv f := by
    rcases f with q | ⟨⟨⟩, _⟩
    · refine Quotient.inductionOn q fun d => ?_
      change R₂.faceOf (φ.iso.mapDart (φ.iso.symm.mapDart d)) = R₂.faceOf d
      simp
    · rfl

/-- **Exact Two-Way Bridge (`IsEulerSphereMap ↔ IsPlanar ∧ Connected`)**:
A finite graph satisfies the pure-`Mathlib` Euler condition `V + F = E + 2` (`IsEulerSphereMap`)
if and only if it is connected and homologically planar (`SimpleGraph.IsPlanar`). -/
theorem isEulerSphereMap_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsEulerSphereMap G ↔ G.IsPlanar ∧ G.Connected := by
  classical
  constructor
  · rintro ⟨hconn, next, hfst, hcyc, heuler⟩
    let R : RotationSystem G := ⟨next, hfst, hcyc⟩
    let e := Fintype.equivFin V
    let iso : G ≃g SphericalMap.equivGraph G e := SphericalMap.equivGraphIso G e
    let R₁ : RotationSystem (SphericalMap.equivGraph G e) :=
      RotationSystem.MapIso.pullback iso.symm R
    let φ : R₁.MapIso R := RotationSystem.MapIso.pullbackMapIso iso.symm R
    have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    have hE : Nat.card G.edgeSet = Nat.card (SphericalMap.equivGraph G e).edgeSet :=
      Nat.card_congr iso.mapEdgeSet
    have hF : Nat.card (Quotient (Relation.EqvGen.setoid fun a b : G.Dart => b = R.next a.symm) ⊕
        { _u : Unit // IsEmpty G.Dart }) = Nat.card R₁.Face := by
      rw [← Nat.card_congr (faceStmtEquiv R), ← Nat.card_congr (mapIsoFaceEquiv φ)]
    rw [hV, hF, hE] at heuler
    have hFills₁ : R₁.Fills := fills_of_euler_fin R₁ (iso.connected_iff.mp hconn) heuler
    exact ⟨⟨R, φ.fills hFills₁⟩, hconn⟩
  · rintro ⟨hPlanar, hconn⟩
    obtain ⟨n, P, ⟨iso⟩⟩ := (isPlanar_and_connected_iff_exists_planeMap_iso G).mp ⟨hPlanar, hconn⟩
    let R : RotationSystem G := RotationSystem.MapIso.pullback iso P.rotation
    let φ : R.MapIso P.rotation := RotationSystem.MapIso.pullbackMapIso iso P.rotation
    refine ⟨hconn, R.next, R.next_fst, R.cyclic, ?_⟩
    have heP := SimpleGraph.euler_sphere P
    rw [PlaneMap.vertex_count] at heP
    change n + Fintype.card P.rotation.Face = P.graph.edgeFinset.card + 2 at heP
    rw [edgeFinset_card] at heP
    have hV : Nat.card V = n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr iso.toEquiv, Fintype.card_fin]
    have hE : Nat.card G.edgeSet = Fintype.card P.graph.edgeSet := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr iso.mapEdgeSet
    have hF : Nat.card (Quotient (Relation.EqvGen.setoid fun a b : G.Dart => b = R.next a.symm) ⊕
        { _u : Unit // IsEmpty G.Dart }) = Fintype.card P.rotation.Face := by
      rw [← Nat.card_congr (faceStmtEquiv R), Nat.card_congr (mapIsoFaceEquiv φ),
          Nat.card_eq_fintype_card]
    rw [hV, hF, hE]
    exact heP

/-! ## 2. Universe-Polymorphic Euler Coloring Theorems & Direct Five-Color Proof -/

/-- Universe-polymorphic connected Euler Four-Color Theorem (`Type*`). -/
theorem four_color_of_isEulerSphereMap {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : IsEulerSphereMap G) : G.Colorable 4 := by
  cases nonempty_fintype V
  classical
  exact ((isEulerSphereMap_iff G).mp h).1.colorable_four

/-- Universe-polymorphic component-wise Euler Four-Color Theorem (`Type*`). -/
theorem four_color_of_isPlanarEuler {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : IsPlanarEuler G) : G.Colorable 4 := by
  cases nonempty_fintype V
  classical
  have hcomp : ∀ C : G.ConnectedComponent, (G.induce C.supp).Colorable 4 :=
    fun C => four_color_of_isEulerSphereMap (G.induce C.supp) (h C)
  let colC : ∀ C : G.ConnectedComponent, (G.induce C.supp).Coloring (Fin 4) :=
    fun C => Classical.choice (hcomp C)
  refine ⟨Coloring.mk (fun v => colC (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
  intro u v huv
  have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.eq.mpr huv.reachable
  have hcongr : ∀ {C₁ C₂ : G.ConnectedComponent} (_ : C₁ = C₂)
      (hv₁ : v ∈ C₁.supp) (hv₂ : v ∈ C₂.supp),
      colC C₁ ⟨v, hv₁⟩ = colC C₂ ⟨v, hv₂⟩ := by
    rintro _ _ rfl _ _; rfl
  rw [← hcongr hC hC.symm rfl]
  exact (colC (G.connectedComponentMk u)).valid huv

/-- Universe-polymorphic Euler Five-Color Theorem proved directly via `BookShowcase` (without 4CT). -/
theorem five_color_of_isPlanarEuler_direct {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : IsPlanarEuler G) : G.Colorable 5 := by
  cases nonempty_fintype V
  classical
  have hcomp : ∀ C : G.ConnectedComponent, (G.induce C.supp).Colorable 5 := by
    intro C
    obtain ⟨⟨R, hFills⟩, _⟩ := (isEulerSphereMap_iff (G.induce C.supp)).mp (h C)
    exact FourColor.BookShowcase.spherical_five_color_fintype (G.induce C.supp) R hFills
  let colC : ∀ C : G.ConnectedComponent, (G.induce C.supp).Coloring (Fin 5) :=
    fun C => Classical.choice (hcomp C)
  refine ⟨Coloring.mk (fun v => colC (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
  intro u v huv
  have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.eq.mpr huv.reachable
  have hcongr : ∀ {C₁ C₂ : G.ConnectedComponent} (_ : C₁ = C₂)
      (hv₁ : v ∈ C₁.supp) (hv₂ : v ∈ C₂.supp),
      colC C₁ ⟨v, hv₁⟩ = colC C₂ ⟨v, hv₂⟩ := by
    rintro _ _ rfl _ _; rfl
  rw [← hcongr hC hC.symm rfl]
  exact (colC (G.connectedComponentMk u)).valid huv

/-! ## 3. The Farkas Duality Trilogy (Why Kempe Chains Are Necessary and Sufficient) -/

/-- **Trilogy Part I — 1-Cone Zero-Kempe Sufficiency (`PlanarSpanFarkas`)**:
A single integer vector `w` orthogonal to the non-crossing partition matrix `P_r` (`wᵀ P_r = 0`)
and non-positive on extendable colourings `S₀` forces `N_{G_ext}` to hit `S₀` with zero Kempe swaps. -/
abbrev one_cone_farkas_sufficient :=
  @FourColor.PlanarSpanFarkas.exists_coloring_in_S0_of_farkas_cert

/-- **Trilogy Part I (Pinched/Folded `FaceWalk` Upgrade)**:
Upgrades 1-cone Zero-Kempe Farkas soundness from embedded `RingFace`s to arbitrary pinched/folded
`FaceWalk`s and `ConfigOccW` occurrences (`FourColor/ZeroKempe/G132FaceWalkImpossibility.lean`). -/
abbrev one_cone_farkas_faceWalk_sufficient :=
  @FourColor.ZeroKempe.G132FaceWalkImpossibility.ConfigOccW.colorable_of_zero_kempe_farkas

/-- **Trilogy Part I (Positive-Curvature Phase Transition — `S_8 = [5^8]` & `H_7 = [6; 5^6]`)**:
Explicit static 1-cone Zero-Kempe Farkas reducers on `6`-rings (`max|w| = 5`, `0` Kempe swaps). -/
abbrev one_cone_farkas_phase_transition_s8 :=
  @FourColor.ZeroKempe.Pure5PhaseTransition.s8_reducible_zero_kempe

abbrev one_cone_farkas_phase_transition_h7 :=
  @FourColor.ZeroKempe.Pure5PhaseTransition.h7_reducible_zero_kempe

/-- **Trilogy Part II — 1-Cone Degree-14 Obstruction (`ZeroKempeObstruction`)**:
Arbitrary trees of degree-5 `T_6` tiles (`TileTree K`) carry a non-negative `{0,1}` planar ghost
`gTree ∈ Col_ℤ(P_{2K+4})` vanishing on `S₀`, blocking 1-cone Farkas reducibility below degree 15. -/
abbrev one_cone_farkas_fails_deg14 :=
  @FourColor.ZeroKempeObstruction.TileTree.deg14_zero_kempe_obstruction

/-- **Trilogy Part II (Interface-Free Arbitrary-Disk Upgrade on `G132`)**:
Every simple boundary disk of interior degree `≤ 14` in the verified I6C spherical triangulation
`G132Map` (`V = 132`, `15¹² 5¹²⁰`) blocks 1-cone Zero-Kempe Farkas reducibility over `ℤ`, `ℚ`, `ℝ`. -/
abbrev one_cone_farkas_fails_deg14_arbitrary_disk :=
  @FourColor.ZeroKempe.G132DiskImpossibility.zero_kempe_deg14_unavoidability_wall

/-- **Trilogy Part II (Pinched/Folded `FaceWalk` Obstruction Upgrade)**:
Extends the `G132` 1-cone Zero-Kempe obstruction to arbitrary pinched/folded inner `FaceWalk`s
(`TileTreeFaceWalkAnnulus`). -/
abbrev one_cone_farkas_fails_deg14_faceWalk :=
  @FourColor.ZeroKempe.G132FaceWalkImpossibility.tileTree_faceWalk_subpatch_no_zero_kempe_farkas

/-- **Trilogy Part III — Sharp 2-Cone Static Farkas Completeness (`TwoConeFarkas`, `w₃ ≡ 0`)**:
Every finite-fuel 2-cone Kempe basin `InTwoConeBasin r S₀ fuel` (using strictly `θ ∈ {1, 2}` and
covering all `249 D + 384 C = 633` RSST configurations in `UnconditionalFourColor`) compiles in
closed form via `twoConeBasinFarkasWeight` into a static zero-round Two-Cone Farkas certificate
`(w₁, w₂)` (`w₃ ≡ 0`, `w₁ + w₂ = -1` outside `S₀`). -/
abbrev two_cone_farkas_of_basin :=
  @FourColor.TwoConeFarkas.relative_two_cone_farkas_of_basin

/-- **3-Cone Static Farkas Completeness (`TwoConeFarkas`)**:
Symmetric 3-cone generalization (`w₁ + w₂ + w₃ = -1` outside `S₀`). -/
abbrev three_cone_farkas_of_basin :=
  @FourColor.TwoConeFarkas.relative_three_cone_farkas_of_basin

end FourColor.Main

/-! ## 4. Top-Level Exports Matching `Challenge.lean` & `comparator.json` 1-for-1 -/

theorem four_color_euler.{u} : FourColor.Statements.FourColorEulerStmt.{u} :=
  fun G h => FourColor.Main.four_color_of_isEulerSphereMap G h

theorem four_color_planar.{u} : FourColor.Statements.FourColorPlanarStmt.{u} :=
  fun G h => FourColor.Main.four_color_of_isPlanarEuler G h

theorem five_color_planar.{u} : FourColor.Statements.FiveColorPlanarStmt.{u} :=
  fun G h => FourColor.Main.five_color_of_isPlanarEuler_direct G h

theorem nonvacuous_K4_spherical : FourColor.Statements.NonvacuousK4Stmt := by
  have hG : SimpleGraph.PlaneMap.tetrahedron.graph = (⊤ : SimpleGraph (Fin 4)) :=
    SimpleGraph.PlaneMap.tetrahedron_graph
  have hP : (⊤ : SimpleGraph (Fin 4)).IsPlanar := hG ▸ SimpleGraph.PlaneMap.tetrahedron.isPlanar
  have hC : (⊤ : SimpleGraph (Fin 4)).Connected := hG ▸ SimpleGraph.PlaneMap.tetrahedron.connected
  exact (FourColor.Main.isEulerSphereMap_iff (⊤ : SimpleGraph (Fin 4))).mpr ⟨hP, hC⟩

theorem nonvacuous_K5_not_spherical : FourColor.Statements.NonvacuousK5Stmt :=
  fun h => kuratowski_K5_not_isPlanar ((FourColor.Main.isEulerSphereMap_iff _).mp h).1

theorem nonvacuous_K33_not_spherical : FourColor.Statements.NonvacuousK33Stmt :=
  fun h => kuratowski_K33_not_isPlanar ((FourColor.Main.isEulerSphereMap_iff _).mp h).1
