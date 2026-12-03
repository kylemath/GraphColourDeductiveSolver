import Statements
import UnconditionalFourColor586
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.RotationBoundary

/-!
# Main586: Pure-`Mathlib` Euler-Gate Export of the `586`-Configuration Four-Color Theorem

Proves the exact 60-line pure-`Mathlib` specifications `FourColor.Statements.FourColorEulerStmt`
and `FourColor.Statements.FourColorPlanarStmt` directly from `UnconditionalFourColor586`
(`586` active configurations, `47` below RSST's `633`, `0 sorry`, `0 native_decide`, `0` custom
axioms, ZERO dependency on `633`'s discharging proof).
-/

namespace FourColor.Main586

open SimpleGraph FourColor.Statements
open scoped BigOperators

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

/-- Converse Euler homology theorem (`V + F = E + 2 ⟹ R.Fills`) on connected `SimpleGraph (Fin n)`. -/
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
    have hsub : LinearMap.range B ≤ LinearMap.ker I := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      exact RotationSystem.faceSum_even R c v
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

/-- Universe-polymorphic connected Euler Four-Color Theorem via `586` active configurations. -/
theorem four_color_of_isEulerSphereMap_586 {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : IsEulerSphereMap G) : G.Colorable 4 := by
  cases nonempty_fintype V
  classical
  rcases h with ⟨hconn, next, hfst, hcyc, heuler⟩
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
  obtain ⟨c⟩ := UnconditionalFourColor586.four_color_spherical_586 ⟨SphericalMap.equivGraph G e, R₁, hFills₁⟩
  exact ⟨c.comp iso.toHom⟩

/-- Universe-polymorphic general finite planar Four-Color Theorem via `586` active configurations. -/
theorem four_color_of_isPlanarEuler_586 {V : Type*} [Finite V] (G : SimpleGraph V)
    (h : IsPlanarEuler G) : G.Colorable 4 := by
  cases nonempty_fintype V
  classical
  have hcomp : ∀ C : G.ConnectedComponent, (G.induce C.supp).Colorable 4 :=
    fun C => four_color_of_isEulerSphereMap_586 (G.induce C.supp) (h C)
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

end FourColor.Main586

/-- Top-level `586`-config proof matching `FourColor.Statements.FourColorEulerStmt` 1-for-1. -/
theorem four_color_euler_586.{u} : FourColor.Statements.FourColorEulerStmt.{u} :=
  fun G h => FourColor.Main586.four_color_of_isEulerSphereMap_586 G h

/-- Top-level `586`-config proof matching `FourColor.Statements.FourColorPlanarStmt` 1-for-1. -/
theorem four_color_planar_586.{u} : FourColor.Statements.FourColorPlanarStmt.{u} :=
  fun G h => FourColor.Main586.four_color_of_isPlanarEuler_586 G h

#print axioms four_color_euler_586
#print axioms four_color_planar_586
