import Mathlib.Combinatorics.SimpleGraph.PlaneMap.RotationBoundary
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalFiveColor
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.Examples
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi

/-!
# SimpleEquivalences: Whole-Theorem `𝔽₂` & Bipartite Reductions of the Four-Colour Problem

This standalone, pure-kernel companion module sits outside the 217-module active proof cone of
`UnconditionalFourColor.lean` and imports **zero** 633-configuration, discharging, or tangle files
(resting solely on `SimpleGraph/PlaneMap/`).

It formalizes and proves from first principles the simplest human-comprehensible whole-theorem
reformulations of map colouring — eliminating 4-colour Kempe-chain casework in favor of two-bit
(`ZMod 2 × ZMod 2`) light-switch algebra and `SphericalMap.fills` (`H₁(Σ; 𝔽₂) = 0`):

1. **Whole-Theorem Reduction #1 — The Two-Team Bipartite Split (`colorable_four_iff_bipartite_teams`)**:
   Every graph `G` is 4-colourable if and only if its vertices split into two teams (`Land` and
   `Water`, `team : V → Bool`) such that neither team's induced subgraph contains an odd cycle
   (each team is 2-colourable: `(G.induce {team = false}).Colorable 2 ∧ (G.induce {team = true}).Colorable 2`).

2. **Whole-Theorem Reduction #2A — Country 4-Colouring as Two Even Border-Loop Covers
   (`faceColorable_four_iff_two_even_subgraphs`) & Tait's Even-Loop Theorem**:
   Directly from `SphericalMap.fills`, the countries (`M.Face`) of any bridgeless spherical map are
   4-colourable if and only if all borders (`M.graph.edgeSet`) are covered by two even subgraphs
   `φ₁, φ₂ : E → ZMod 2`. As an immediate corollary (`faceColorable_four_of_tait_decomposition`),
   decomposing borders into disjoint even-length loops (`μ₁, μ₂`) plus complementary chords (`μ₃`)
   yields an instant zero-Kempe 4-colouring.

3. **Whole-Theorem Reduction #2B — Vertex 4-Colouring as a 2-Vector `𝔽₂` Subspace OR-Cover
   (`isFaceEvenEdgeSet_iff_vertexCut`, `colorable_four_iff_two_faceEven_or_cover`)**:
   Defines the `𝔽₂`-linear subspace `IsFaceEvenEdgeSet M ψ` of edge sets meeting every face boundary
   an even number of times, proves via closed-walk `𝔽₂` duality that `IsFaceEvenEdgeSet M ψ` holds
   if and only if `ψ` is a vertex cut (`ψ(u,w) = b(u) + b(w)`), and deduces:
   - **2-Colouring (`colorable_two_iff_all_faces_even`)**: `M.graph.Colorable 2` iff the all-ones
     edge vector lies in the face-even subspace (`IsFaceEvenEdgeSet M 1`, i.e. all faces are even).
   - **4-Colouring (`colorable_four_iff_two_faceEven_or_cover`)**: `M.graph.Colorable 4` iff there
     exist **two** face-even edge vectors `ψ₁, ψ₂` whose support covers every edge.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace FourColor.SimpleEquivalences

open SimpleGraph SimpleGraph.SphericalMap
open scoped BigOperators

/-! ## 1. Whole-Theorem Reduction #1: The Two-Team (`Land / Water`) Bipartite Split -/

/-- Explicit two-bit (`ZMod 2 × ZMod 2`) coordinates on `Fin 4`:
`0 ↔ (0,0)`, `1 ↔ (0,1)`, `2 ↔ (1,0)`, `3 ↔ (1,1)`. -/
def fin4EquivZMod2Prod : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun c := ((c.val / 2 : ℕ), (c.val % 2 : ℕ))
  invFun p := ⟨2 * p.1.val + p.2.val, by
    have h1 : p.1.val < 2 := ZMod.val_lt p.1
    have h2 : p.2.val < 2 := ZMod.val_lt p.2
    omega⟩
  left_inv c := by
    rcases c with ⟨v, hv⟩
    ext
    dsimp
    have hdiv : ((v / 2 : ℕ) : ZMod 2).val = v / 2 := by
      apply ZMod.val_natCast_of_lt
      omega
    have hmod : ((v % 2 : ℕ) : ZMod 2).val = v % 2 := by
      apply ZMod.val_natCast_of_lt
      omega
    rw [hdiv, hmod]
    omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    have ha : a.val < 2 := ZMod.val_lt a
    have hb : b.val < 2 := ZMod.val_lt b
    ext <;> dsimp
    · have hd : (2 * a.val + b.val) / 2 = a.val := by omega
      rw [hd, ZMod.natCast_zmod_val]
    · have hm : (2 * a.val + b.val) % 2 = b.val := by omega
      rw [hm, ZMod.natCast_zmod_val]

/-- Every 2-colourable graph has no odd-length closed walks. -/
theorem no_odd_closed_walk_of_colorable_two {V : Type*} {G : SimpleGraph V}
    (hCol : G.Colorable 2) (u : V) (p : G.Walk u u) : ¬ Odd p.length := by
  obtain ⟨C⟩ := hCol
  have hwalk : ∀ {x y : V} (q : G.Walk x y),
      (C y).val % 2 = ((C x).val + q.length) % 2 := by
    intro x y q
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      simp only [Walk.length_cons]
      rw [ih]
      have hne : C a ≠ C b := C.valid hab
      have ha : (C a).val < 2 := (C a).isLt
      have hb : (C b).val < 2 := (C b).isLt
      have hval : (C a).val ≠ (C b).val := fun h => hne (Fin.ext h)
      omega
  intro ⟨k, hk⟩
  have h := hwalk p
  rw [hk] at h
  omega

/-- **Whole-Theorem Reduction #1 (`colorable_four_iff_bipartite_teams`)**:
Any graph `G` is 4-colourable if and only if its vertices can be partitioned into two teams
(`Land` = `false`, `Water` = `true`) whose induced subgraphs are both 2-colourable (and hence
contain no odd-length closed walks by `no_odd_closed_walk_of_colorable_two`). -/
theorem colorable_four_iff_bipartite_teams {V : Type*} (G : SimpleGraph V) :
    G.Colorable 4 ↔
      ∃ team : V → Bool,
        (G.induce {v : V | team v = false}).Colorable 2 ∧
        (G.induce {v : V | team v = true}).Colorable 2 := by
  constructor
  · rintro ⟨C⟩
    refine ⟨fun v => decide (2 ≤ (C v).val), ?_, ?_⟩
    · refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(C v.val).val % 2, by omega⟩) ?_⟩
      intro u w huw heq
      change G.Adj u.val w.val at huw
      have hu0 : decide (2 ≤ (C u.val).val) = false := u.property
      have hw0 : decide (2 ≤ (C w.val).val) = false := w.property
      have hu : (C u.val).val < 2 := by
        have := decide_eq_false_iff_not.mp hu0; omega
      have hw : (C w.val).val < 2 := by
        have := decide_eq_false_iff_not.mp hw0; omega
      have hval : (C u.val).val % 2 = (C w.val).val % 2 := congrArg Fin.val heq
      have heq_c : (C u.val).val = (C w.val).val := by omega
      exact C.valid huw (Fin.ext heq_c)
    · refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(C v.val).val % 2, by omega⟩) ?_⟩
      intro u w huw heq
      change G.Adj u.val w.val at huw
      have hu1 : decide (2 ≤ (C u.val).val) = true := u.property
      have hw1 : decide (2 ≤ (C w.val).val) = true := w.property
      have hu : 2 ≤ (C u.val).val ∧ (C u.val).val < 4 :=
        ⟨of_decide_eq_true hu1, (C u.val).isLt⟩
      have hw : 2 ≤ (C w.val).val ∧ (C w.val).val < 4 :=
        ⟨of_decide_eq_true hw1, (C w.val).isLt⟩
      have hval : (C u.val).val % 2 = (C w.val).val % 2 := congrArg Fin.val heq
      have heq_c : (C u.val).val = (C w.val).val := by omega
      exact C.valid huw (Fin.ext heq_c)
  · rintro ⟨team, ⟨C₀⟩, ⟨C₁⟩⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun v =>
        if h : team v = true then
          ⟨2 + (C₁ ⟨v, h⟩).val, by have := (C₁ ⟨v, h⟩).isLt; omega⟩
        else
          ⟨(C₀ ⟨v, Bool.eq_false_iff.mpr h⟩).val, by
            have := (C₀ ⟨v, Bool.eq_false_iff.mpr h⟩).isLt; omega⟩) ?_⟩
    intro u w huw heq
    by_cases hu : team u = true <;> by_cases hw : team w = true
    · rw [dite_eq_left hu, dite_eq_left hw] at heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      have hadj1 : (G.induce {v : V | team v = true}).Adj ⟨u, hu⟩ ⟨w, hw⟩ := huw
      exact C₁.valid hadj1 (Fin.ext (by omega))
    · rw [dite_eq_left hu, dite_eq_right hw] at heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      have := (C₀ ⟨w, Bool.eq_false_iff.mpr hw⟩).isLt
      omega
    · rw [dite_eq_right hu, dite_eq_left hw] at heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      have := (C₀ ⟨u, Bool.eq_false_iff.mpr hu⟩).isLt
      omega
    · rw [dite_eq_right hu, dite_eq_right hw] at heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      have hadj0 : (G.induce {v : V | team v = false}).Adj
          ⟨u, Bool.eq_false_iff.mpr hu⟩ ⟨w, Bool.eq_false_iff.mpr hw⟩ := huw
      exact C₀.valid hadj0 (Fin.ext hval)

/-! ## 2. Whole-Theorem Reduction #2A: Dual Country 4-Colouring & Tait's Even-Loop Cover -/

section DualFaceColoring

variable {n : ℕ}

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc, zmod2_add_self] using this

/-- Bridge between `SphericalMap.faceSum` and `RotationSystem.faceSum`. -/
lemma spherical_faceSum_eq_rotation_faceSum (M : SphericalMap n)
    (c : M.Face → ZMod 2) (e : M.graph.edgeSet) :
    SphericalMap.faceSum M c e = RotationSystem.faceSum M.rotation c e := by
  have hd := RotationSystem.faceSum_edgeOfDart M.rotation c (edgeDart M.graph e)
  rw [edgeDart_spec] at hd
  exact hd.symm

/-- Proper `k`-colouring of the faces (countries) of `M` across every non-bridge border dart. -/
def FaceColorable (M : SphericalMap n) (k : ℕ) : Prop :=
  ∃ c : M.Face → Fin k, ∀ d : M.Dart, M.faceOf d ≠ M.faceOf d.symm →
    c (M.faceOf d) ≠ c (M.faceOf d.symm)

/-- **Dual 2-Colouring Theorem**: On a bridgeless spherical map, the countries are 2-colourable
if and only if every vertex has even degree (`M.IsEven (fun _ => 1)`). -/
theorem faceColorable_two_iff_even_degrees (M : SphericalMap n)
    (hBridgeless : ∀ d : M.Dart, M.faceOf d ≠ M.faceOf d.symm) :
    FaceColorable M 2 ↔ M.IsEven (fun _ => 1) := by
  constructor
  · rintro ⟨c, hc⟩
    let c₂ : M.Face → ZMod 2 := fun f => (c f).val
    have hall : (fun _ : M.graph.edgeSet => (1 : ZMod 2)) =
        RotationSystem.faceSum M.rotation c₂ := by
      ext e
      let d := edgeDart M.graph e
      have hed : RotationSystem.edgeOfDart d = e := edgeDart_spec M.graph e
      rw [← hed, RotationSystem.faceSum_edgeOfDart]
      have hne : c (M.faceOf d) ≠ c (M.faceOf d.symm) := hc d (hBridgeless d)
      have ha : (c (M.faceOf d)).val < 2 := (c (M.faceOf d)).isLt
      have hb : (c (M.faceOf d.symm)).val < 2 := (c (M.faceOf d.symm)).isLt
      have hv : (c (M.faceOf d)).val ≠ (c (M.faceOf d.symm)).val := fun h => hne (Fin.ext h)
      match h1 : (c (M.faceOf d)).val, h2 : (c (M.faceOf d.symm)).val with
      | 0, 0 => exfalso; omega
      | 0, 1 => simp [c₂, h1, h2]
      | 1, 0 => simp [c₂, h1, h2]
      | 1, 1 => exfalso; omega
      | m + 2, _ => exfalso; omega
      | _, m + 2 => exfalso; omega
    rw [hall]
    exact RotationSystem.faceSum_even M.rotation c₂
  · intro hEven
    obtain ⟨c, hc⟩ := M.fills (fun _ => 1) hEven
    refine ⟨fun f => ⟨(c f).val, ZMod.val_lt (c f)⟩, fun d _ heq => ?_⟩
    have hcf : c (M.faceOf d) = c (M.faceOf d.symm) :=
      ZMod.val_injective 2 (congrArg Fin.val heq)
    have h1 := hc d
    rw [hcf, zmod2_add_self] at h1
    exact one_ne_zero h1

/-- **Whole-Theorem Reduction #2A (`faceColorable_four_iff_two_even_subgraphs`)**:
On any bridgeless spherical map, the countries (`M.Face`) are properly 4-colourable if and only if
the borders (`M.graph.edgeSet`) can be covered by **two even subgraphs** `φ₁, φ₂`. -/
theorem faceColorable_four_iff_two_even_subgraphs (M : SphericalMap n)
    (hBridgeless : ∀ d : M.Dart, M.faceOf d ≠ M.faceOf d.symm) :
    FaceColorable M 4 ↔
      ∃ φ₁ φ₂ : M.graph.edgeSet → ZMod 2,
        M.IsEven φ₁ ∧ M.IsEven φ₂ ∧
        ∀ e : M.graph.edgeSet, φ₁ e ≠ 0 ∨ φ₂ e ≠ 0 := by
  constructor
  · rintro ⟨c, hc⟩
    let c₁ : M.Face → ZMod 2 := fun f => (fin4EquivZMod2Prod (c f)).1
    let c₂ : M.Face → ZMod 2 := fun f => (fin4EquivZMod2Prod (c f)).2
    refine ⟨RotationSystem.faceSum M.rotation c₁, RotationSystem.faceSum M.rotation c₂,
      RotationSystem.faceSum_even M.rotation c₁, RotationSystem.faceSum_even M.rotation c₂, ?_⟩
    intro e
    by_cases h1 : RotationSystem.faceSum M.rotation c₁ e = 0
    · by_cases h2 : RotationSystem.faceSum M.rotation c₂ e = 0
      · exfalso
        let d := edgeDart M.graph e
        have hed : RotationSystem.edgeOfDart d = e := edgeDart_spec M.graph e
        rw [← hed, RotationSystem.faceSum_edgeOfDart] at h1 h2
        have hc1 : c₁ (M.faceOf d) = c₁ (M.faceOf d.symm) := zmod2_eq_of_add_eq_zero h1
        have hc2 : c₂ (M.faceOf d) = c₂ (M.faceOf d.symm) := zmod2_eq_of_add_eq_zero h2
        have hpair : fin4EquivZMod2Prod (c (M.faceOf d)) =
            fin4EquivZMod2Prod (c (M.faceOf d.symm)) := Prod.ext hc1 hc2
        exact hc d (hBridgeless d) (fin4EquivZMod2Prod.injective hpair)
      · exact Or.inr h2
    · exact Or.inl h1
  · rintro ⟨φ₁, φ₂, hE₁, hE₂, hCov⟩
    obtain ⟨c₁, hc₁⟩ := M.fills φ₁ hE₁
    obtain ⟨c₂, hc₂⟩ := M.fills φ₂ hE₂
    refine ⟨fun f => fin4EquivZMod2Prod.symm (c₁ f, c₂ f), fun d _ heq => ?_⟩
    have hpair : (c₁ (M.faceOf d), c₂ (M.faceOf d)) =
        (c₁ (M.faceOf d.symm), c₂ (M.faceOf d.symm)) := by
      simpa using congrArg fin4EquivZMod2Prod heq
    have h1 : φ₁ (RotationSystem.edgeOfDart d) = 0 := by
      rw [hc₁ d, (Prod.mk.inj hpair).1, zmod2_add_self]
    have h2 : φ₂ (RotationSystem.edgeOfDart d) = 0 := by
      rw [hc₂ d, (Prod.mk.inj hpair).2, zmod2_add_self]
    rcases hCov (RotationSystem.edgeOfDart d) with hn1 | hn2
    · exact hn1 h1
    · exact hn2 h2

/-- **Tait's Zero-Kempe Even-Loop Decomposition Corollary**:
If the borders decompose into three edge-sets `μ₁, μ₂, μ₃` having identical vertex-incidence parity
at every corner (e.g., alternating `Red` / `Blue` matchings around disjoint even-length border loops
plus complementary `Green` chords at trivalent corners) such that `μ₁ + μ₂` and `μ₁ + μ₃` cover
all borders, then the countries are immediately 4-colourable with zero Kempe swaps. -/
theorem faceColorable_four_of_tait_decomposition (M : SphericalMap n)
    (hBridgeless : ∀ d : M.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (μ₁ μ₂ μ₃ : M.graph.edgeSet → ZMod 2)
    (hpar₁₂ : ∀ v, M.incidentSum μ₁ v = M.incidentSum μ₂ v)
    (hpar₁₃ : ∀ v, M.incidentSum μ₁ v = M.incidentSum μ₃ v)
    (hcov : ∀ e : M.graph.edgeSet, μ₁ e + μ₂ e ≠ 0 ∨ μ₁ e + μ₃ e ≠ 0) :
    FaceColorable M 4 := by
  have hadd : ∀ (a b : M.graph.edgeSet → ZMod 2) (v : Fin n),
      M.incidentSum (fun e => a e + b e) v = M.incidentSum a v + M.incidentSum b v := by
    intro a b v
    unfold incidentSum edgeIncidence
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hv : v ∈ e.val <;> simp [hv]
  refine (faceColorable_four_iff_two_even_subgraphs M hBridgeless).2
    ⟨fun e => μ₁ e + μ₂ e, fun e => μ₁ e + μ₃ e, ?_, ?_, hcov⟩
  · intro v
    rw [hadd, hpar₁₂ v, zmod2_add_self]
  · intro v
    rw [hadd, hpar₁₃ v, zmod2_add_self]

end DualFaceColoring

/-! ## 3. Whole-Theorem Reduction #2B: Primal Vertex 4-Colouring as a 2-Vector `𝔽₂` Subspace Cover -/

section PrimalFaceEvenSubspace

open Classical

variable {n : ℕ}

/-- The mod-2 vertex coboundary (`vertexCut G b e = b u + b w` on edge `e = s(u, w)`). -/
noncomputable def vertexCut (G : SimpleGraph (Fin n)) (b : Fin n → ZMod 2)
    (e : G.edgeSet) : ZMod 2 := by
  letI : DecidableEq (Fin n) := inferInstance
  exact ∑ v : Fin n, if v ∈ e.val then b v else 0

/-- On any edge `h : G.Adj u w`, `vertexCut G b` evaluates to `b u + b w`. -/
theorem vertexCut_adj {G : SimpleGraph (Fin n)} (b : Fin n → ZMod 2)
    {u w : Fin n} (h : G.Adj u w) :
    vertexCut G b (RotationSystem.edgeOfDart (⟨(u, w), h⟩ : G.Dart)) = b u + b w := by
  unfold vertexCut
  have hmem : ∀ v : Fin n,
      (if v ∈ (RotationSystem.edgeOfDart (⟨(u, w), h⟩ : G.Dart)).val then b v else 0) =
        (if v = u then b u else 0) + (if v = w then b w else 0) := by
    intro v
    change (if v ∈ s(u, w) then b v else 0) = _
    simp only [Sym2.mem_iff]
    by_cases hu : v = u <;> by_cases hw : v = w <;> simp_all [h.ne]
  simp_rw [hmem]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Adjointness of `edgeIncidence` (`∂₁`) and `vertexCut` (`∂₁ᵀ`) over `ZMod 2`. -/
theorem sum_mul_vertexCut (G : SimpleGraph (Fin n))
    (φ : G.edgeSet → ZMod 2) (b : Fin n → ZMod 2) :
    (∑ e : G.edgeSet, φ e * vertexCut G b e) =
      ∑ v : Fin n, b v * edgeIncidence G φ v := by
  unfold vertexCut edgeIncidence
  have h1 : ∀ e : G.edgeSet,
      φ e * (∑ v : Fin n, if v ∈ e.val then b v else 0) =
        ∑ v : Fin n, b v * (if v ∈ e.val then φ e else 0) := by
    intro e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ e.val <;> simp [hv, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]

/-- The `𝔽₂`-linear subspace `W ⊆ (E → ZMod 2)` of edge sets having even intersection with every
face boundary of `M`. -/
noncomputable def IsFaceEvenEdgeSet (M : SphericalMap n)
    (ψ : M.graph.edgeSet → ZMod 2) : Prop :=
  ∀ f : M.Face,
    ∑ e : M.graph.edgeSet, RotationSystem.faceBoundary M.rotation f e * ψ e = 0

/-- `IsFaceEvenEdgeSet M` packaged as an explicit Mathlib `ZMod 2`-submodule of `E → ZMod 2`. -/
noncomputable def faceEvenSubspace (M : SphericalMap n) :
    Submodule (ZMod 2) (M.graph.edgeSet → ZMod 2) where
  carrier := {ψ | IsFaceEvenEdgeSet M ψ}
  zero_mem' f := by simp
  add_mem' {ψ₁ ψ₂} h₁ h₂ f := by
    change ∑ e : M.graph.edgeSet, RotationSystem.faceBoundary M.rotation f e * (ψ₁ e + ψ₂ e) = 0
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, h₁ f, h₂ f, add_zero]
  smul_mem' c {ψ} hψ f := by
    change ∑ e : M.graph.edgeSet, RotationSystem.faceBoundary M.rotation f e * (c * ψ e) = 0
    have hmul : ∀ e : M.graph.edgeSet,
        RotationSystem.faceBoundary M.rotation f e * (c * ψ e) =
          c * (RotationSystem.faceBoundary M.rotation f e * ψ e) := fun e => by
      rw [← mul_assoc, mul_comm (RotationSystem.faceBoundary M.rotation f e) c, mul_assoc]
    simp_rw [hmul, ← Finset.mul_sum, hψ f, mul_zero]

/-- Every vertex cut lies in the face-even subspace `IsFaceEvenEdgeSet M`. -/
theorem vertexCut_isFaceEvenEdgeSet (M : SphericalMap n) (b : Fin n → ZMod 2) :
    IsFaceEvenEdgeSet M (vertexCut M.graph b) := by
  intro f
  rw [sum_mul_vertexCut]
  apply Finset.sum_eq_zero
  intro v _
  have hz : edgeIncidence M.graph (RotationSystem.faceBoundary M.rotation f) v = 0 := by
    convert RotationSystem.incident_sum_boundary M.rotation f v
  rw [hz, mul_zero]

/-- Any `ψ` in `IsFaceEvenEdgeSet M` pairs to `0` with every even edge combination `φ`. -/
theorem sum_even_mul_eq_zero_of_isFaceEvenEdgeSet (M : SphericalMap n)
    {ψ : M.graph.edgeSet → ZMod 2} (hψ : IsFaceEvenEdgeSet M ψ)
    {φ : M.graph.edgeSet → ZMod 2} (hφ : M.IsEven φ) :
    ∑ e : M.graph.edgeSet, φ e * ψ e = 0 := by
  obtain ⟨c, hc⟩ := M.even_is_face_sum φ hφ
  have hrew : ∀ e : M.graph.edgeSet,
      φ e * ψ e = ∑ f : M.Face, c f * (RotationSystem.faceBoundary M.rotation f e * ψ e) := by
    intro e
    rw [hc e, spherical_faceSum_eq_rotation_faceSum]
    unfold RotationSystem.faceSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => mul_assoc _ _ _
  simp_rw [hrew]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  rw [← Finset.mul_sum, hψ f, mul_zero]

/-- Mod-2 sum of `ψ` along the edges of a walk `p`, defined directly via `walkEdgeCoeff`. -/
noncomputable def walkWeight {M : SphericalMap n} (ψ : M.graph.edgeSet → ZMod 2)
    {u v : Fin n} (p : M.graph.Walk u v) : ZMod 2 :=
  ∑ e : M.graph.edgeSet, walkEdgeCoeff (M := M) p e * ψ e

lemma walkWeight_nil {M : SphericalMap n} (ψ : M.graph.edgeSet → ZMod 2) (u : Fin n) :
    walkWeight (M := M) ψ (.nil (u := u)) = 0 := by
  simp [walkWeight]

lemma walkWeight_cons {M : SphericalMap n} (ψ : M.graph.edgeSet → ZMod 2)
    {u v w : Fin n} (h : M.Adj u v) (p : M.graph.Walk v w) :
    walkWeight (M := M) ψ (.cons h p) =
      ψ (RotationSystem.edgeOfDart (⟨(u, v), h⟩ : M.Dart)) + walkWeight (M := M) ψ p := by
  unfold walkWeight
  have hstep : ∀ e : M.graph.edgeSet,
      walkEdgeCoeff (M := M) (.cons h p) e * ψ e =
        (if RotationSystem.edgeOfDart (⟨(u, v), h⟩ : M.Dart) = e then ψ e else 0) +
          walkEdgeCoeff (M := M) p e * ψ e := by
    intro e
    rw [walkEdgeCoeff_cons]
    by_cases he : RotationSystem.edgeOfDart (⟨(u, v), h⟩ : M.Dart) = e <;> simp [he, add_mul]
  simp_rw [hstep]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

lemma walkWeight_append {M : SphericalMap n} (ψ : M.graph.edgeSet → ZMod 2)
    {u v w : Fin n} (p : M.graph.Walk u v) (q : M.graph.Walk v w) :
    walkWeight (M := M) ψ (p.append q) =
      walkWeight (M := M) ψ p + walkWeight (M := M) ψ q := by
  unfold walkWeight
  simp_rw [walkEdgeCoeff_append, add_mul]
  exact Finset.sum_add_distrib

lemma walkEdgeCoeff_reverse {M : SphericalMap n} {u v : Fin n}
    (p : M.graph.Walk u v) (e : M.graph.edgeSet) :
    walkEdgeCoeff (M := M) p.reverse e = walkEdgeCoeff (M := M) p e := by
  simp [walkEdgeCoeff, Walk.edges_reverse]

lemma walkWeight_reverse {M : SphericalMap n} (ψ : M.graph.edgeSet → ZMod 2)
    {u v : Fin n} (p : M.graph.Walk u v) :
    walkWeight (M := M) ψ p.reverse = walkWeight (M := M) ψ p := by
  simp [walkWeight, walkEdgeCoeff_reverse]

private def walkCopy {M : SphericalMap n} {u u' w : Fin n}
    (hu : u = u') (p : M.graph.Walk u w) : M.graph.Walk u' w := by
  cases hu
  exact p

private lemma walkWeight_copy {M : SphericalMap n} (ψ : M.graph.edgeSet → ZMod 2)
    {u u' w : Fin n} (hu : u = u') (p : M.graph.Walk u w) :
    walkWeight (M := M) ψ (walkCopy hu p) = walkWeight (M := M) ψ p := by
  cases hu
  rfl

private noncomputable def compSet (M : SphericalMap n) (v : Fin n) : Set (Fin n) :=
  {x : Fin n | M.graph.Reachable x v}

private lemma compSet_nonempty (M : SphericalMap n) (v : Fin n) : (compSet M v).Nonempty :=
  ⟨v, SimpleGraph.Reachable.refl v⟩

private noncomputable def compRoot (M : SphericalMap n) (v : Fin n) : Fin n :=
  Classical.choose (compSet_nonempty M v)

private lemma compRoot_reachable (M : SphericalMap n) (v : Fin n) :
    M.graph.Reachable (compRoot M v) v :=
  Classical.choose_spec (compSet_nonempty M v)

private lemma compRoot_eq_of_adj (M : SphericalMap n) {u w : Fin n} (h : M.Adj u w) :
    compRoot M u = compRoot M w := by
  have hS : compSet M u = compSet M w := by
    ext x
    change M.graph.Reachable x u ↔ M.graph.Reachable x w
    exact ⟨fun hxu => hxu.trans h.reachable, fun hxw => hxw.trans h.symm.reachable⟩
  have hchoose : ∀ (S₁ S₂ : Set (Fin n)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      S₁ = S₂ → Classical.choose h₁ = Classical.choose h₂ := by
    rintro S _ h₁ h₂ rfl; rfl
  exact hchoose _ _ _ _ hS

/-- **Fundamental `𝔽₂` Duality on the Sphere (`isFaceEvenEdgeSet_iff_vertexCut`)**:
An edge set `ψ : E → ZMod 2` has even intersection with every face boundary of `M` if and only if
`ψ` is the vertex cut (`ψ(u, w) = b u + b w`) of a vertex `Land / Water` assignment `b : Fin n → ZMod 2`. -/
theorem isFaceEvenEdgeSet_iff_vertexCut (M : SphericalMap n)
    (ψ : M.graph.edgeSet → ZMod 2) :
    IsFaceEvenEdgeSet M ψ ↔ ∃ b : Fin n → ZMod 2, ψ = vertexCut M.graph b := by
  constructor
  · intro hψ
    have hclosed : ∀ {r : Fin n} (W : M.graph.Walk r r), walkWeight (M := M) ψ W = 0 := by
      intro r W
      exact sum_even_mul_eq_zero_of_isFaceEvenEdgeSet M hψ (walkEdgeCoeff_even W)
    let b : Fin n → ZMod 2 := fun v => walkWeight (M := M) ψ (compRoot_reachable M v).some
    refine ⟨b, ?_⟩
    ext e
    rcases hd : edgeDart M.graph e with ⟨⟨u, w⟩, h⟩
    have hed : RotationSystem.edgeOfDart (⟨(u, w), h⟩ : M.Dart) = e := by
      rw [← hd]
      exact edgeDart_spec M.graph e
    rw [← hed, vertexCut_adj b h]
    have hroot : compRoot M w = compRoot M u := (compRoot_eq_of_adj M h).symm
    let pu : M.graph.Walk (compRoot M u) u := (compRoot_reachable M u).some
    let pw : M.graph.Walk (compRoot M w) w := (compRoot_reachable M w).some
    let pw' : M.graph.Walk (compRoot M u) w := walkCopy hroot pw
    have hpw_eq : walkWeight (M := M) ψ pw' = walkWeight (M := M) ψ pw :=
      walkWeight_copy ψ hroot pw
    let loop : M.graph.Walk (compRoot M u) (compRoot M u) :=
      pu.append ((Walk.cons h Walk.nil).append pw'.reverse)
    have h0 := hclosed loop
    rw [walkWeight_append, walkWeight_append, walkWeight_cons, walkWeight_nil,
      add_zero, walkWeight_reverse, hpw_eq] at h0
    have hmid : ∀ {x y z : ZMod 2}, x + (y + z) = 0 → y = x + z := by
      intro x y z hxyz
      have hx : x = y + z := zmod2_eq_of_add_eq_zero hxyz
      rw [hx, add_assoc, zmod2_add_self, add_zero]
    exact hmid h0
  · rintro ⟨b, rfl⟩
    exact vertexCut_isFaceEvenEdgeSet M b

/-- **Whole-Theorem Reduction #2C (`colorable_two_iff_all_faces_even`)**:
A spherical map `M` is 2-colourable (bipartite) if and only if the all-ones vector lies in the
face-even subspace (`IsFaceEvenEdgeSet M (fun _ => 1)`, i.e. every face has even boundary length). -/
theorem colorable_two_iff_all_faces_even (M : SphericalMap n) :
    M.graph.Colorable 2 ↔ IsFaceEvenEdgeSet M (fun _ => 1) := by
  rw [isFaceEvenEdgeSet_iff_vertexCut]
  constructor
  · rintro ⟨C⟩
    refine ⟨fun v => (C v).val, ?_⟩
    ext e
    rcases hd : edgeDart M.graph e with ⟨⟨u, w⟩, h⟩
    have hed : RotationSystem.edgeOfDart (⟨(u, w), h⟩ : M.Dart) = e := by
      rw [← hd]
      exact edgeDart_spec M.graph e
    rw [← hed, vertexCut_adj _ h]
    have hne : C u ≠ C w := C.valid h
    have hu : (C u).val < 2 := (C u).isLt
    have hw : (C w).val < 2 := (C w).isLt
    have hv : (C u).val ≠ (C w).val := fun hh => hne (Fin.ext hh)
    match h1 : (C u).val, h2 : (C w).val with
    | 0, 0 => exfalso; omega
    | 0, 1 => simp
    | 1, 0 => simp
    | 1, 1 => exfalso; omega
    | m + 2, _ => exfalso; omega
    | _, m + 2 => exfalso; omega
  · rintro ⟨b, hb⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(b v).val, ZMod.val_lt (b v)⟩) ?_⟩
    intro u w h heq
    have hbuw : b u = b w := ZMod.val_injective 2 (congrArg Fin.val heq)
    have hedge := congrFun hb (RotationSystem.edgeOfDart (⟨(u, w), h⟩ : M.Dart))
    rw [vertexCut_adj b h, hbuw, zmod2_add_self] at hedge
    exact one_ne_zero hedge

/-- **Whole-Theorem Reduction #2B (`colorable_four_iff_two_faceEven_or_cover`)**:
Every spherical map `M` is vertex 4-colourable if and only if the `𝔽₂`-linear subspace
`IsFaceEvenEdgeSet M` contains **two** vectors `ψ₁, ψ₂` whose support covers all edges. -/
theorem colorable_four_iff_two_faceEven_or_cover (M : SphericalMap n) :
    M.graph.Colorable 4 ↔
      ∃ ψ₁ ψ₂ : M.graph.edgeSet → ZMod 2,
        IsFaceEvenEdgeSet M ψ₁ ∧
        IsFaceEvenEdgeSet M ψ₂ ∧
        ∀ e : M.graph.edgeSet, ψ₁ e ≠ 0 ∨ ψ₂ e ≠ 0 := by
  constructor
  · rintro ⟨C⟩
    let b₁ : Fin n → ZMod 2 := fun v => (fin4EquivZMod2Prod (C v)).1
    let b₂ : Fin n → ZMod 2 := fun v => (fin4EquivZMod2Prod (C v)).2
    refine ⟨vertexCut M.graph b₁, vertexCut M.graph b₂,
      vertexCut_isFaceEvenEdgeSet M b₁, vertexCut_isFaceEvenEdgeSet M b₂, ?_⟩
    intro e
    by_cases h1 : vertexCut M.graph b₁ e = 0
    · by_cases h2 : vertexCut M.graph b₂ e = 0
      · exfalso
        rcases hd : edgeDart M.graph e with ⟨⟨u, w⟩, h⟩
        have hed : RotationSystem.edgeOfDart (⟨(u, w), h⟩ : M.Dart) = e := by
          rw [← hd]
          exact edgeDart_spec M.graph e
        rw [← hed, vertexCut_adj b₁ h] at h1
        rw [← hed, vertexCut_adj b₂ h] at h2
        have hb1 : b₁ u = b₁ w := zmod2_eq_of_add_eq_zero h1
        have hb2 : b₂ u = b₂ w := zmod2_eq_of_add_eq_zero h2
        exact C.valid h (fin4EquivZMod2Prod.injective (Prod.ext hb1 hb2))
      · exact Or.inr h2
    · exact Or.inl h1
  · rintro ⟨ψ₁, ψ₂, h₁, h₂, hcov⟩
    obtain ⟨b₁, rfl⟩ := (isFaceEvenEdgeSet_iff_vertexCut M ψ₁).1 h₁
    obtain ⟨b₂, rfl⟩ := (isFaceEvenEdgeSet_iff_vertexCut M ψ₂).1 h₂
    refine ⟨SimpleGraph.Coloring.mk (fun v => fin4EquivZMod2Prod.symm (b₁ v, b₂ v)) ?_⟩
    intro u w h heq
    have hpair : (b₁ u, b₂ u) = (b₁ w, b₂ w) := by
      simpa using congrArg fin4EquivZMod2Prod heq
    let e := RotationSystem.edgeOfDart (⟨(u, w), h⟩ : M.Dart)
    have hz₁ : vertexCut M.graph b₁ e = 0 := by
      rw [vertexCut_adj b₁ h, (Prod.mk.inj hpair).1, zmod2_add_self]
    have hz₂ : vertexCut M.graph b₂ e = 0 := by
      rw [vertexCut_adj b₂ h, (Prod.mk.inj hpair).2, zmod2_add_self]
    rcases hcov e with hn1 | hn2
    · exact hn1 hz₁
    · exact hn2 hz₂

/-- Equivalent `Submodule (ZMod 2)` phrasing of `colorable_four_iff_two_faceEven_or_cover`:
`M` is 4-colourable iff two vectors in `faceEvenSubspace M` cover every edge. -/
theorem colorable_four_iff_submodule_cover (M : SphericalMap n) :
    M.graph.Colorable 4 ↔
      ∃ ψ₁ ∈ faceEvenSubspace M, ∃ ψ₂ ∈ faceEvenSubspace M,
        ∀ e : M.graph.edgeSet, ψ₁ e ≠ 0 ∨ ψ₂ e ≠ 0 := by
  rw [colorable_four_iff_two_faceEven_or_cover]
  constructor
  · rintro ⟨ψ₁, ψ₂, h₁, h₂, hcov⟩
    exact ⟨ψ₁, h₁, ψ₂, h₂, hcov⟩
  · rintro ⟨ψ₁, h₁, ψ₂, h₂, hcov⟩
    exact ⟨ψ₁, ψ₂, h₁, h₂, hcov⟩

end PrimalFaceEvenSubspace

/-! ## 4. Concrete Zero-Kempe Non-Vacuity Witnesses (`pathMap` & `tetrahedron`) -/

/-- Every `pathMap m` (`m + 1` vertices, single even boundary walk of length `2m`) is 2-colourable,
hence immediately satisfies `IsFaceEvenEdgeSet _ (fun _ => 1)` with zero Kempe chains. -/
theorem pathMap_faces_even (m : ℕ) :
    IsFaceEvenEdgeSet (SphericalMap.ofPlaneMap (PlaneMap.pathMap m)) (fun _ => 1) := by
  rw [← colorable_two_iff_all_faces_even]
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, by omega⟩) ?_⟩
  intro u w h heq
  have hval : u.val % 2 = w.val % 2 := congrArg Fin.val heq
  change (PlaneMap.pathMap m).graph.Adj u w at h
  rw [PlaneMap.pathMap_graph, pathGraph_adj] at h
  rcases h with h1 | h2 <;> omega

/-- Explicit `2`-vector face-even `𝔽₂` cover witnessing `K₄` (`PlaneMap.tetrahedron`) via
`colorable_four_iff_two_faceEven_or_cover` without touching 633 configurations or Kempe chains. -/
theorem tetrahedron_has_two_faceEven_cover :
    ∃ ψ₁ ψ₂ : (SphericalMap.ofPlaneMap PlaneMap.tetrahedron).graph.edgeSet → ZMod 2,
      IsFaceEvenEdgeSet (SphericalMap.ofPlaneMap PlaneMap.tetrahedron) ψ₁ ∧
      IsFaceEvenEdgeSet (SphericalMap.ofPlaneMap PlaneMap.tetrahedron) ψ₂ ∧
      ∀ e, ψ₁ e ≠ 0 ∨ ψ₂ e ≠ 0 := by
  rw [← colorable_four_iff_two_faceEven_or_cover]
  have htop : (SphericalMap.ofPlaneMap PlaneMap.tetrahedron).graph ≤ ⊤ := le_top
  exact SimpleGraph.Colorable.mono_left htop
    ⟨SimpleGraph.Coloring.mk id (fun {u v} huv heq => huv heq)⟩

end FourColor.SimpleEquivalences
