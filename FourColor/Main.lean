import Statements
import UnconditionalFourColor
import BookShowcase
import PlanarSpanFarkas
import TwoConeFarkas
import ZeroKempeObstruction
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

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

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

/-- **Converse Euler Homology Theorem (`Fin n`)**:
On any finite connected graph `G : SimpleGraph (Fin n)`, if a rotation system `R` satisfies
Euler's polyhedral formula `n + |Face| = |E| + 2`, then its cellular chain complex over `𝔽₂`
is exact at `C₁` (`R.Fills`: every even edge subgraph bounds a sum of faces). -/
theorem fills_of_euler_fin {n : ℕ} {G : SimpleGraph (Fin n)} (R : RotationSystem G)
    (hconn : G.Connected)
    (heuler : n + Nat.card R.Face = Nat.card G.edgeSet + 2) :
    R.Fills := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at heuler
  by_cases hne : Nonempty G.Dart
  · obtain ⟨d₀⟩ := hne
    let B : (R.Face → ZMod 2) →ₗ[ZMod 2] (G.edgeSet → ZMod 2) :=
      { toFun := RotationSystem.faceSum R
        map_add' := fun c₁ c₂ => by
          ext e
          simp only [RotationSystem.faceSum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          ext e
          simp only [RotationSystem.faceSum, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
            Finset.mul_sum, mul_assoc] }
    let I : (G.edgeSet → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun φ x => edgeIncidence G φ x
        map_add' := fun φ ψ => by
          ext x
          simp only [Pi.add_apply]
          unfold edgeIncidence
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
        map_smul' := fun a φ => by
          ext x
          simp only [Pi.smul_apply, RingHom.id_apply]
          unfold edgeIncidence
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp }
    -- (1) ∂₁ ∘ ∂₂ = 0: every sum of face boundaries has even degree at every vertex
    have hsub : LinearMap.range B ≤ LinearMap.ker I := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      exact RotationSystem.faceSum_even R c v
    -- (2) dim(ker B) ≤ 1 on connected G (only the two constant face potentials bound 0)
    let oneF : R.Face → ZMod 2 := fun _ => 1
    have hker_span : LinearMap.ker B ≤ Submodule.span (ZMod 2) {oneF} := by
      intro c hc
      have hBc : B c = 0 := LinearMap.mem_ker.mp hc
      have hc_symm : ∀ d : G.Dart, c (R.faceOf d) = c (R.faceOf d.symm) := by
        intro d
        apply zmod2_eq_of_add_eq_zero
        have h0 := congrFun hBc (RotationSystem.edgeOfDart d)
        exact (RotationSystem.faceSum_edgeOfDart R c d).symm.trans h0
      have hc_next : ∀ d : G.Dart, c (R.faceOf (R.next d)) = c (R.faceOf d) := by
        intro d
        have hfn : R.next d = R.faceNext d.symm := by simp [RotationSystem.face_next_apply]
        rw [hfn, R.face_of_face_next, ← hc_symm d]
      have hc_iter : ∀ (d : G.Dart) (k : ℕ), c (R.faceOf ((R.next^[k]) d)) = c (R.faceOf d) := by
        intro d k
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', hc_next, ih]
      have hc_fst : ∀ {d e : G.Dart}, d.fst = e.fst → c (R.faceOf d) = c (R.faceOf e) := by
        intro d e hfst
        obtain ⟨k, rfl⟩ := R.cyclic d e hfst
        exact (hc_iter d k).symm
      have hc_walk : ∀ {u v : Fin n} (p : G.Walk u v) (du dv : G.Dart),
          du.fst = u → dv.fst = v → c (R.faceOf du) = c (R.faceOf dv) := by
        intro u v p
        induction p with
        | nil =>
            intro du dv hu hv
            exact hc_fst (hu.trans hv.symm)
        | @cons a b w hab p ih =>
            intro du dv hu hv
            let dab : G.Dart := ⟨(a, b), hab⟩
            exact (hc_fst hu).trans ((hc_symm dab).trans (ih dab.symm dv rfl hv))
      have hc_const : ∀ f : R.Face, c f = c (R.faceOf d₀) := by
        intro f
        rcases f with q | iso
        · refine Quotient.inductionOn q fun d => ?_
          obtain ⟨p⟩ := hconn.preconnected d.fst d₀.fst
          exact hc_walk p d d₀ rfl rfl
        · exact (iso.property.false d₀).elim
      rw [Submodule.mem_span_singleton]
      refine ⟨c (R.faceOf d₀), ?_⟩
      ext f
      simp [oneF, hc_const f]
    have hkerB : Module.finrank (ZMod 2) (LinearMap.ker B) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.ker B)
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {oneF}) := Submodule.finrank_mono hker_span
        _ ≤ ({oneF} : Set (R.Face → ZMod 2)).toFinset.card := finrank_span_le_card _
        _ = 1 := by simp
    -- (3) n ≤ rank(I) + 1 via walk telescoping on connected G
    let δ : Fin n → (Fin n → ZMod 2) := fun v => Pi.single (M := fun _ => ZMod 2) v 1
    have hI_edge : ∀ {u w : Fin n} (hab : G.Adj u w),
        I (Pi.single (M := fun _ => ZMod 2) ⟨s(u, w), hab⟩ 1) = δ u + δ w := by
      intro u w hab
      ext x
      change edgeIncidence G (Pi.single (M := fun _ => ZMod 2) ⟨s(u, w), hab⟩ 1) x =
        δ u x + δ w x
      unfold edgeIncidence
      rw [Finset.sum_eq_single (⟨s(u, w), hab⟩ : G.edgeSet)]
      · simp only [δ, Pi.single_eq_same, Sym2.mem_iff]
        have hne_uw : u ≠ w := hab.ne
        by_cases hxu : x = u
        · subst hxu; simp [hne_uw]
        · by_cases hxw : x = w
          · subst hxw; simp [hxu]
          · simp [hxu, hxw]
      · intro e _ he
        simp [Pi.single_eq_of_ne he]
      · intro hm
        exact (hm (Finset.mem_univ _)).elim
    have hwalk_mem : ∀ {u v : Fin n}, G.Walk u v →
        δ u + δ v ∈ LinearMap.range I := by
      intro u v p
      induction p with
      | @nil u' =>
          have hz : δ u' + δ u' = 0 := by
            ext x
            by_cases hx : x = u'
            · subst hx; simp [δ]; rfl
            · simp [δ, hx]
          rw [hz]
          exact (LinearMap.range I).zero_mem
      | @cons a b w hab p ih =>
          have h1 : δ a + δ b ∈ LinearMap.range I :=
            ⟨Pi.single (M := fun _ => ZMod 2) ⟨s(a, b), hab⟩ 1, hI_edge hab⟩
          have hadd := (LinearMap.range I).add_mem h1 ih
          have htel : (δ a + δ b) + (δ b + δ w) = δ a + δ w := by
            ext x
            simp only [Pi.add_apply]
            have hcancel : ∀ za zb zw : ZMod 2, (za + zb) + (zb + zw) = za + zw := by decide
            exact hcancel (δ a x) (δ b x) (δ w x)
          rwa [htel] at hadd
    let v₀ : Fin n := d₀.fst
    have htop_le : (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ≤
        Submodule.span (ZMod 2) {δ v₀} ⊔ LinearMap.range I := by
      intro f _
      let g₁ : Fin n → ZMod 2 := (∑ v : Fin n, f v) • δ v₀
      let g₂ : Fin n → ZMod 2 := ∑ v : Fin n, f v • (δ v₀ + δ v)
      have hg₁ : g₁ ∈ Submodule.span (ZMod 2) {δ v₀} :=
        Submodule.mem_span_singleton.mpr ⟨∑ v : Fin n, f v, rfl⟩
      have hg₂ : g₂ ∈ LinearMap.range I := by
        refine Submodule.sum_mem (LinearMap.range I) fun v _ => ?_
        obtain ⟨p⟩ := hconn.preconnected v₀ v
        exact Submodule.smul_mem (LinearMap.range I) (f v) (hwalk_mem p)
      have hfg : g₁ + g₂ = f := by
        ext x
        simp only [g₁, g₂, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have h2 : (∑ i : Fin n, f i) * δ v₀ x + (∑ i : Fin n, f i) * δ v₀ x = 0 := by
          have hzz : ∀ z : ZMod 2, z + z = 0 := by decide
          exact hzz _
        have hfx : (∑ v : Fin n, f v * δ v x) = f x := by
          rw [Finset.sum_eq_single x]
          · simp [δ]
          · intro v _ hvx
            simp only [δ]
            rw [Pi.single_eq_of_ne (Ne.symm hvx), mul_zero]
          · intro hx
            exact (hx (Finset.mem_univ x)).elim
        rw [← add_assoc, h2, zero_add, hfx]
      rw [← hfg]
      exact Submodule.add_mem_sup hg₁ hg₂
    have hrangeI : n ≤ Module.finrank (ZMod 2) (LinearMap.range I) + 1 := by
      have htop_dim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = n := by
        simp [Module.finrank_fintype_fun_eq_card]
      have hle_sup := Submodule.finrank_mono htop_le
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod 2) {δ v₀}) (LinearMap.range I)
      have hsp1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {δ v₀}) ≤ 1 := by
        calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {δ v₀})
            ≤ ({δ v₀} : Set (Fin n → ZMod 2)).toFinset.card := finrank_span_le_card _
          _ = 1 := by simp
      omega
    -- (4) Combine rank-nullity + Euler's formula n + F = E + 2 to force range B = ker I
    have hi := I.finrank_range_add_finrank_ker
    have hb := B.finrank_range_add_finrank_ker
    simp only [Module.finrank_fintype_fun_eq_card] at hi hb
    have hle_rb := Submodule.finrank_mono hsub
    have hfin_eq : Module.finrank (ZMod 2) (LinearMap.range B) =
        Module.finrank (ZMod 2) (LinearMap.ker I) := by omega
    have heq_sub : LinearMap.range B = LinearMap.ker I :=
      Submodule.eq_of_le_of_finrank_eq hsub hfin_eq
    intro φ hφ
    have hmem : φ ∈ LinearMap.ker I := LinearMap.mem_ker.mpr (funext hφ)
    rw [← heq_sub] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, fun d => ?_⟩
    have hd := congrFun hc (RotationSystem.edgeOfDart d)
    exact hd.symm.trans (RotationSystem.faceSum_edgeOfDart R c d)
  · have : IsEmpty G.Dart := not_nonempty_iff.mp hne
    exact fun _ _ => ⟨fun _ => 0, fun d => isEmptyElim d⟩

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

/-- **Trilogy Part II — 1-Cone Degree-14 Obstruction (`ZeroKempeObstruction`)**:
Arbitrary trees of degree-5 `T_6` tiles (`TileTree K`) carry a non-negative `{0,1}` planar ghost
`gTree ∈ Col_ℤ(P_{2K+4})` vanishing on `S₀`, blocking 1-cone Farkas reducibility below degree 15. -/
abbrev one_cone_farkas_fails_deg14 :=
  @FourColor.ZeroKempeObstruction.TileTree.deg14_zero_kempe_obstruction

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
