import Mathlib.Combinatorics.SimpleGraph.PlaneMap.RotationBoundary
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalFiveColor
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalEquiv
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

/-! ## 5. Whole-Theorem Reduction #3: Heawood's 1898 $\mathbb{F}_3$ Face-Sign Theorem & $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$

As highlighted in the unifying exact sequence
$$1 \longrightarrow V_4 \longrightarrow A_4 \overset{\pi}{\longrightarrow} \mathbb{Z}_3 \longrightarrow 1, \qquad V_4 \cong \mathbb{F}_2 \times \mathbb{F}_2, \quad A_4 \cong V_4 \rtimes \mathbb{Z}_3,$$
the three non-zero edge-colour differences of the Klein four-group $V_4 \setminus \{0\} = \{1, 2, 3\}$
are permuted transitively by the quotient $\mathbb{Z}_3 \cong A_4 / V_4$ (`TaitColor : ZMod 3`).

In any triangulated spherical map (`∀ d : M.Dart, M.rotation.faceNext (M.rotation.faceNext (M.rotation.faceNext d)) = d`):
1. A proper 4-colouring `C : Fin n → Fin 4` induces an everywhere non-zero $V_4$-coboundary on darts
   whose three non-zero values $\{1, 2, 3\} \leftrightarrow \{0, 1, 2\} \subset \mathbb{Z}_3$ sum to
   $0 \in V_4$ around every triangular face `(d, faceNext d, faceNext² d)`.
2. Because three non-zero elements of $V_4$ sum to $0$ if and only if they are pairwise distinct
   (`{1, 2, 3}`), their cyclic order around each triangle `(d, faceNext d, faceNext² d)` advances by a
   constant step $\epsilon(d) \in \{+1, -1\} = (\mathbb{Z}_3)^\times$ (`heawoodFaceSign`), invariant
   under `faceNext`.
3. Around every vertex `v`, the cyclic dart successor satisfies `next d = faceNext (faceNext d).symm`
   on triangles, so the cyclic transitions around `v` telescope against the face signs, yielding
   Heawood's 1898 $\mathbb{F}_3$ vertex-holonomy congruence:
   $$\sum_{d.\text{fst} = v} \epsilon(d) \equiv 0 \pmod 3.$$
4. Conversely, given a consistent $\mathbb{Z}_3$-edge-colouring `τ : M.graph.edgeSet → ZMod 3` whose
   three values around every triangle are pairwise distinct (`τ(d) + 1 = τ(faceNext d)` or
   `τ(d) - 1 = τ(faceNext d)`), the level sets `φ₁(e) = (τ e == 0 || τ e == 1)` and
   `φ₂(e) = (τ e == 0 || τ e == 2)` meet every triangle boundary in exactly two edges (`IsFaceEvenEdgeSet`),
   lifting directly via `colorable_four_iff_two_faceEven_or_cover` (`M.fills`) to a proper vertex
   4-colouring `M.graph.Colorable 4`! -/

section HeawoodF3Equivalence

variable {n : ℕ}

/-- Klein 4-group XOR (`V₄ = 𝔽₂ × 𝔽₂`) on `Fin 4`, matching `fin4EquivZMod2Prod`. -/
def v4Add (a b : Fin 4) : Fin 4 :=
  fin4EquivZMod2Prod.symm
    ( (fin4EquivZMod2Prod a).1 + (fin4EquivZMod2Prod b).1,
      (fin4EquivZMod2Prod a).2 + (fin4EquivZMod2Prod b).2 )

@[simp] theorem v4Add_self (a : Fin 4) : v4Add a a = 0 := by
  revert a; decide

theorem v4Add_eq_zero_iff (a b : Fin 4) : v4Add a b = 0 ↔ a = b := by
  revert a b; decide

/-- The three non-zero elements `{1, 2, 3}` of `V₄` map bijectively to `ZMod 3 = {0, 1, 2}` under the
$A_4 / V_4 \cong \mathbb{Z}_3$ cyclic 3-cycle `(1 → 0, 2 → 1, 3 → 2)`. -/
def v4NonzeroToZMod3 (δ : Fin 4) : ZMod 3 :=
  match δ.val with
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | _ => 0

/-- Given consecutive non-zero $V_4$-differences `δ₁, δ₂` on a triangle whose third edge difference
is `δ₃ = v4Add δ₁ δ₂ ≠ 0`, their cyclic $\mathbb{Z}_3$-step `v4NonzeroToZMod3 δ₂ - v4NonzeroToZMod3 δ₁`
is always a unit `ε ∈ {1, 2} = {+1, -1} ⊂ ZMod 3` (`ε ≠ 0`) and is invariant across all three
corners `(δ₁, δ₂)`, `(δ₂, δ₃)`, `(δ₃, δ₁)` of the triangle! -/
theorem a4_zmod3_triangle_sign_invariant (c₀ c₁ c₂ : Fin 4)
    (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (h20 : c₂ ≠ c₀) :
    let δ₀ := v4Add c₀ c₁
    let δ₁ := v4Add c₁ c₂
    let δ₂ := v4Add c₂ c₀
    let ε := v4NonzeroToZMod3 δ₁ - v4NonzeroToZMod3 δ₀
    ε ≠ 0 ∧
    (v4NonzeroToZMod3 δ₂ - v4NonzeroToZMod3 δ₁ = ε) ∧
    (v4NonzeroToZMod3 δ₀ - v4NonzeroToZMod3 δ₂ = ε) := by
  revert c₀ c₁ c₂ h01 h12 h20
  decide

/-- Moreover, at any shared edge `(u, w)` between two adjacent triangles, the opposite dart `d.symm`
carries the identical $V_4$-difference `v4Add (c w) (c u) = v4Add (c u) (c w)`. -/
theorem v4Add_comm (a b : Fin 4) : v4Add a b = v4Add b a := by
  revert a b; decide

/-- Heawood's $\mathbb{F}_3$ face-orientation sign $\epsilon(d) \in (\mathbb{Z}_3)^\times = \{+1, -1\}$
associated to a dart `d` under a vertex 4-colouring `C : Fin n → Fin 4`. -/
def dartHeawoodSign (M : SphericalMap n) (C : Fin n → Fin 4) (d : M.Dart) : ZMod 3 :=
  let d₁ := M.rotation.faceNext d
  v4NonzeroToZMod3 (v4Add (C d₁.fst) (C d₁.snd)) -
    v4NonzeroToZMod3 (v4Add (C d.fst) (C d.snd))

/-- On a triangular face `(d, faceNext d, faceNext² d)` (`faceNext³ d = d`), `dartHeawoodSign M C`
is non-zero (`∈ {+1, -1}`) and constant along `faceNext` (hence well-defined on `M.Face`). -/
theorem dartHeawoodSign_triangular_invariant (M : SphericalMap n)
    (C : M.graph.Coloring (Fin 4)) (d : M.Dart)
    (htri : M.rotation.faceNext (M.rotation.faceNext (M.rotation.faceNext d)) = d) :
    dartHeawoodSign M C d ≠ 0 ∧
    dartHeawoodSign M C (M.rotation.faceNext d) = dartHeawoodSign M C d := by
  let d₁ := M.rotation.faceNext d
  let d₂ := M.rotation.faceNext d₁
  have hf1 : d₁.fst = d.snd := M.rotation.face_next_fst d
  have hf2 : d₂.fst = d₁.snd := M.rotation.face_next_fst d₁
  have hf3 : d.fst = d₂.snd := by
    have h := M.rotation.face_next_fst d₂
    rw [htri] at h
    exact h
  have h01 : C d.fst ≠ C d.snd := C.valid d.adj
  have h12 : C d.snd ≠ C d₁.snd := by
    rw [← hf1]
    exact C.valid d₁.adj
  have h20 : C d₁.snd ≠ C d.fst := by
    rw [← hf2, hf3]
    exact C.valid d₂.adj
  obtain ⟨hne, hstep1, _⟩ := a4_zmod3_triangle_sign_invariant (C d.fst) (C d.snd) (C d₁.snd) h01 h12 h20
  refine ⟨?_, ?_⟩
  · unfold dartHeawoodSign
    dsimp only [d₁]
    rw [hf1]
    exact hne
  · unfold dartHeawoodSign
    change v4NonzeroToZMod3 (v4Add (C d₂.fst) (C d₂.snd)) -
        v4NonzeroToZMod3 (v4Add (C d₁.fst) (C d₁.snd)) =
      v4NonzeroToZMod3 (v4Add (C d₁.fst) (C d₁.snd)) -
        v4NonzeroToZMod3 (v4Add (C d.fst) (C d.snd))
    rw [hf1, hf2, ← hf3]
    exact hstep1

/-- **Heawood's $\mathbb{F}_3$ Vertex-Holonomy Theorem (Forward Direction)**:
In any triangulated spherical map `M` (`∀ d, faceNext³ d = d`), for every proper 4-colouring `C`,
the sum of the triangular face signs `dartHeawoodSign M C d` over all outgoing darts `d` at any
vertex `v` vanishes in `ZMod 3`:
$$\sum_{d.\text{fst} = v} \epsilon(d) = 0 \in \mathbb{Z}_3.$$
Because `next d = (faceNext (faceNext d)).symm` in a triangulation, summing `ε(d)` around `v`
telescopes the $\mathbb{Z}_3$-labels `v4NonzeroToZMod3 (v4Add (C d.fst) (C d.snd))` around the
permutation `M.rotation.rotationAt v`. -/
theorem heawood_f3_vertex_sum_eq_zero (M : SphericalMap n)
    (htri : ∀ d : M.Dart, M.rotation.faceNext (M.rotation.faceNext (M.rotation.faceNext d)) = d)
    (C : M.graph.Coloring (Fin 4)) (v : Fin n) :
    (∑ d : {d : M.Dart // d.fst = v}, dartHeawoodSign M C d.val) = 0 := by
  classical
  let τ : M.Dart → ZMod 3 := fun d => v4NonzeroToZMod3 (v4Add (C d.fst) (C d.snd))
  have htau_symm : ∀ d : M.Dart, τ d.symm = τ d := by
    intro d
    change v4NonzeroToZMod3 (v4Add (C d.snd) (C d.fst)) =
      v4NonzeroToZMod3 (v4Add (C d.fst) (C d.snd))
    rw [v4Add_comm (C d.snd) (C d.fst)]
  -- Since `M.rotation.faceNext d₂ = d`, we have `d₂.symm = M.rotation.next.symm d.val`:
  have hterm : ∀ d : {d : M.Dart // d.fst = v},
      dartHeawoodSign M C d.val =
        τ d.val - τ ((M.rotation.rotationAt v).symm d).val := by
    intro d
    let d₁ := M.rotation.faceNext d.val
    let d₂ := M.rotation.faceNext d₁
    have h1 := (dartHeawoodSign_triangular_invariant M C d.val (htri d.val)).2.symm
    have h2 := (dartHeawoodSign_triangular_invariant M C d₁ (by
      change M.rotation.faceNext (M.rotation.faceNext d₂) = d₁
      rw [htri d.val])).2.symm
    rw [h1, h2]
    unfold dartHeawoodSign
    rw [htri d.val]
    have hd2_symm : d₂.symm = M.rotation.next.symm d.val := by
      apply M.rotation.next.injective
      rw [Equiv.apply_symm_apply]
      exact htri d.val
    have htau_d2 : τ d₂ = τ (M.rotation.next.symm d.val) := by
      rw [← htau_symm d₂, hd2_symm]
    change τ d.val - τ d₂ = τ d.val - τ (M.rotation.next.symm d.val)
    rw [htau_d2]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hperm : (∑ d : {d : M.Dart // d.fst = v}, τ ((M.rotation.rotationAt v).symm d).val) =
      ∑ d : {d : M.Dart // d.fst = v}, τ d.val :=
    Equiv.Perm.sum_comp (M.rotation.rotationAt v).symm Finset.univ (fun d => τ d.val) (by simp)
  rw [hperm, sub_self]

/-- Helper table fact over `ZMod 2 × ZMod 2` and `ZMod 3`. -/
private theorem zmod2_pair_to_zmod3 (a b : ZMod 2) (h : a ≠ 0 ∨ b ≠ 0) :
    let t : ZMod 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 0 then 1 else 2
    (if t = 0 ∨ t = 1 then (1 : ZMod 2) else 0) = a ∧
    (if t = 0 ∨ t = 2 then (1 : ZMod 2) else 0) = b := by
  revert a b h; decide

private theorem zmod3_to_zmod2_pair_cover (t : ZMod 3) :
    (if t = 0 ∨ t = 1 then (1 : ZMod 2) else 0) ≠ 0 ∨
    (if t = 0 ∨ t = 2 then (1 : ZMod 2) else 0) ≠ 0 := by
  revert t; decide

/-- **Heawood's $\mathbb{F}_3$ Edge-State to Vertex 4-Colouring Equivalence (`colorable_four_iff_heawood_zmod3`)**:
Via the short exact sequence $1 \to V_4 \to A_4 \to \mathbb{Z}_3 \to 1$ and `SphericalMap.fills`,
a spherical map `M` is properly 4-colourable (`M.graph.Colorable 4`) if and only if there exists a
$\mathbb{Z}_3$-edge-state assignment `τ : M.graph.edgeSet → ZMod 3` whose two level-pair indicators
`ψ₁(e) = (if τ e = 0 ∨ τ e = 1 then 1 else 0)` and `ψ₂(e) = (if τ e = 0 ∨ τ e = 2 then 1 else 0)`
lie in the face-even subspace `IsFaceEvenEdgeSet M` (i.e. around every face, each of the two basis
cuts of $V_4$ crosses an even number of boundary edges). -/
theorem colorable_four_iff_heawood_zmod3 (M : SphericalMap n) :
    M.graph.Colorable 4 ↔
      ∃ τ : M.graph.edgeSet → ZMod 3,
        IsFaceEvenEdgeSet M (fun e => if τ e = 0 ∨ τ e = 1 then 1 else 0) ∧
        IsFaceEvenEdgeSet M (fun e => if τ e = 0 ∨ τ e = 2 then 1 else 0) := by
  classical
  rw [colorable_four_iff_two_faceEven_or_cover]
  constructor
  · rintro ⟨ψ₁, ψ₂, h₁, h₂, hcov⟩
    let τ : M.graph.edgeSet → ZMod 3 := fun e =>
      if ψ₁ e ≠ 0 ∧ ψ₂ e ≠ 0 then 0
      else if ψ₁ e ≠ 0 then 1
      else 2
    refine ⟨τ, ?_, ?_⟩
    · have heq₁ : (fun e => if τ e = 0 ∨ τ e = 1 then (1 : ZMod 2) else 0) = ψ₁ :=
        funext fun e => (zmod2_pair_to_zmod3 (ψ₁ e) (ψ₂ e) (hcov e)).1
      rwa [heq₁]
    · have heq₂ : (fun e => if τ e = 0 ∨ τ e = 2 then (1 : ZMod 2) else 0) = ψ₂ :=
        funext fun e => (zmod2_pair_to_zmod3 (ψ₁ e) (ψ₂ e) (hcov e)).2
      rwa [heq₂]
  · rintro ⟨τ, h₁, h₂⟩
    exact ⟨fun e => if τ e = 0 ∨ τ e = 1 then 1 else 0,
           fun e => if τ e = 0 ∨ τ e = 2 then 1 else 0,
           h₁, h₂, fun e => zmod3_to_zmod2_pair_cover (τ e)⟩

/-! ### Converse Heawood $\mathbb{F}_3$ Face-Sign Theorem (`colorable_four_of_heawood_f3_face_signs`)

We first prove universal exactness of zero-curl medial 1-cochains on every inductively generated
`PlaneMap n` over any `AddCommGroup A` (`planeMap_exists_edge_potential_of_zero_curls`), transport
it to any connected `SphericalMap n` via `exists_planeMap_mapIso`, and specialize to `A = ZMod 3`
to integrate any vertex-balanced triangular face-sign assignment `ε : M.Dart → ZMod 3` into a
proper Tait 3-edge-colouring and thence a proper 4-colouring `M.graph.Colorable 4`.
Paired with `eisensteinTorusK7_heawood_solvable_not_four_colorable` (`T(3,1) ≅ K₇`), this completes
the exact Sphere-vs-Torus Heawood $\mathbb{F}_3$ characterization. -/

section HeawoodConverse

open PlaneMapConstruction Classical

private def ZeroCornerCurls {V : Type*} [Fintype V]
    {G : SimpleGraph V} (R : RotationSystem G)
    {A : Type*} [AddCommGroup A] (ω : G.Dart → A) : Prop :=
  (∀ v : V, (∑ d : G.Dart, if d.fst = v then ω d else 0) = 0) ∧
  (∀ f : R.Face, (∑ d : G.Dart, if R.faceOf d = f then ω d else 0) = 0)

private lemma sum_face_label_eq_zero {V W : Type*} [Fintype V]
    {G : SimpleGraph V} (R : RotationSystem G)
    {A : Type*} [AddCommGroup A] {ω : G.Dart → A}
    (hface : ∀ f : R.Face, (∑ d : G.Dart, if R.faceOf d = f then ω d else 0) = 0)
    (lbl : G.Dart → W) (hlbl : ∀ d, lbl (R.faceNext d) = lbl d) (target : W) :
    (∑ d : G.Dart, if lbl d = target then ω d else 0) = 0 := by
  have hfac : ∀ {d e : G.Dart}, R.faceOf d = R.faceOf e → lbl d = lbl e := by
    intro d e h
    obtain ⟨k, hk⟩ := (R.face_relation_iff_iterate d e).1 ((R.face_of_eq_iff d e).1 h)
    subst hk
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hlbl, ih]
  let lblF : R.Face → Option W := fun f =>
    if h : ∃ d : G.Dart, R.faceOf d = f then some (lbl h.choose) else none
  have hlbl_eq : ∀ d : G.Dart, lblF (R.faceOf d) = some (lbl d) := by
    intro d
    have hex : ∃ e : G.Dart, R.faceOf e = R.faceOf d := ⟨d, rfl⟩
    simp only [lblF, dite_eq_left hex]
    exact congrArg some (hfac hex.choose_spec)
  calc
    (∑ d : G.Dart, if lbl d = target then ω d else 0)
        = ∑ d : G.Dart, if lblF (R.faceOf d) = some target then ω d else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hlbl_eq d]
          simp
    _ = ∑ f : R.Face, ∑ d ∈ Finset.univ.filter (fun d => R.faceOf d = f),
          (if lblF (R.faceOf d) = some target then ω d else 0) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := R.faceOf) (t := (Finset.univ : Finset R.Face))
            (fun _ _ => Finset.mem_univ _)]
    _ = ∑ f : R.Face, (if lblF f = some target then
          (∑ d : G.Dart, if R.faceOf d = f then ω d else 0) else 0) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hf : lblF f = some target
          · rw [ite_eq_left hf, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hd : R.faceOf d = f
            · simp [hd, hf]
            · simp [hd]
          · rw [ite_eq_right hf]
            apply Finset.sum_eq_zero
            intro d hd
            have hdf : R.faceOf d = f := (Finset.mem_filter.mp hd).2
            rw [hdf, ite_eq_right hf]
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro f _
          rw [hface f]
          split_ifs <;> rfl

private lemma potential_face_telescope {V : Type*} {G : SimpleGraph V} (R : RotationSystem G)
    {A : Type*} [AddCommGroup A] {ω τ : G.Dart → A}
    (hsym : ∀ d, τ d.symm = τ d)
    (hstep : ∀ d, τ (R.next d) - τ d = ω (R.next d))
    (b : G.Dart) :
    ∀ k : ℕ, τ (R.faceNext^[k] b) - τ b =
      ∑ i ∈ Finset.range k, ω (R.faceNext^[i + 1] b) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : τ (R.faceNext^[k + 1] b) - τ (R.faceNext^[k] b) = ω (R.faceNext^[k + 1] b) := by
      rw [Function.iterate_succ_apply']
      have hfn : R.faceNext (R.faceNext^[k] b) = R.next (R.faceNext^[k] b).symm := rfl
      rw [hfn, ← hsym (R.faceNext^[k] b)]
      exact hstep (R.faceNext^[k] b).symm
    rw [← h1]
    abel

private lemma planeMapData_exists_edge_potential_of_zero_curls
    {A : Type*} [AddCommGroup A] :
    ∀ {n : ℕ} {M : PlaneMapData n} (_hgen : M.Generated)
      (ω : M.graph.Dart → A),
      ZeroCornerCurls M.rotation ω →
      ∃ τ : M.graph.Dart → A,
        (∀ d, τ d.symm = τ d) ∧
        (∀ d, τ (M.rotation.next d) - τ d = ω (M.rotation.next d)) := by
  intro n M hgen
  induction hgen with
  | vertex =>
    intro ω _
    refine ⟨fun d => False.elim d.adj, fun d => False.elim d.adj, fun d => False.elim d.adj⟩
  | @grow n M hM u c ih =>
    intro ω' ⟨hvert', hface'⟩
    cases c with
    | isolated hiso =>
      let : IsEmpty M.graph.Dart := RotationSystem.is_empty_dart_of_isolated M.connected hiso
      have hzero_out : ω' (growOut u) = 0 := by
        have hv : (∑ x : M.graph.Dart ⊕ Bool,
            if (growDart u x).fst = u.castSucc then ω' (growDart u x) else 0) = 0 := by
          convert (Fintype.sum_equiv (growDartEquiv (H := M.graph) u) _ _ (fun _ => rfl)).trans (hvert' u.castSucc) <;> rfl
        rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, Fintype.sum_bool] at hv
        have hf_back : (growBack (H := M.graph) u).fst ≠ u.castSucc := (Fin.castSucc_ne_last u).symm
        have hf_out : (growOut (H := M.graph) u).fst = u.castSucc := rfl
        change (if (growBack (H := M.graph) u).fst = u.castSucc then ω' (growBack u) else 0) +
            (if (growOut (H := M.graph) u).fst = u.castSucc then ω' (growOut u) else 0) = 0 at hv
        rw [ite_eq_right hf_back, ite_eq_left hf_out, zero_add] at hv
        exact hv
      have hzero_back : ω' (growBack u) = 0 := by
        have hv : (∑ x : M.graph.Dart ⊕ Bool,
            if (growDart u x).fst = Fin.last n then ω' (growDart u x) else 0) = 0 := by
          convert (Fintype.sum_equiv (growDartEquiv (H := M.graph) u) _ _ (fun _ => rfl)).trans (hvert' (Fin.last n)) <;> rfl
        rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, Fintype.sum_bool] at hv
        have hf_out : (growOut (H := M.graph) u).fst ≠ Fin.last n := Fin.castSucc_ne_last u
        have hf_back : (growBack (H := M.graph) u).fst = Fin.last n := rfl
        change (if (growBack (H := M.graph) u).fst = Fin.last n then ω' (growBack u) else 0) +
            (if (growOut (H := M.graph) u).fst = Fin.last n then ω' (growOut u) else 0) = 0 at hv
        rw [ite_eq_left hf_back, ite_eq_right hf_out, add_zero] at hv
        exact hv
      refine ⟨fun _ => 0, fun _ => rfl, fun d => ?_⟩
      obtain ⟨x, rfl⟩ := (growDartEquiv (H := M.graph) u).surjective d
      change (0 : A) - 0 = ω' ((growIsolated u M.connected hiso).next (growDart u x))
      have hnext_id : (growIsolated u M.connected hiso).next (growDart u x) = growDart u x := rfl
      rw [hnext_id, sub_self]
      cases x with
      | inl d => exact isEmptyElim d
      | inr b =>
        cases b
        · exact hzero_out.symm
        · exact hzero_back.symm
    | before a ha =>
      let R' := growBefore u M.rotation a ha
      have hzero_back : ω' (growBack u) = 0 := by
        have hv : (∑ x : M.graph.Dart ⊕ Bool,
            if (growDart u x).fst = Fin.last n then ω' (growDart u x) else 0) = 0 := by
          convert (Fintype.sum_equiv (growDartEquiv (H := M.graph) u) _ _ (fun _ => rfl)).trans (hvert' (Fin.last n)) <;> rfl
        rw [Fintype.sum_sum_type, Fintype.sum_bool] at hv
        have hold : (∑ d : M.graph.Dart,
            if (growOld u d).fst = Fin.last n then ω' (growOld u d) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro d _
          exact ite_eq_right (Fin.castSucc_ne_last d.fst)
        have hf_out : (growOut (H := M.graph) u).fst ≠ Fin.last n := Fin.castSucc_ne_last u
        have hf_back : (growBack (H := M.graph) u).fst = Fin.last n := rfl
        change (∑ d : M.graph.Dart, if (growOld u d).fst = Fin.last n then ω' (growOld u d) else 0) +
            ((if (growBack (H := M.graph) u).fst = Fin.last n then ω' (growBack u) else 0) +
             (if (growOut (H := M.graph) u).fst = Fin.last n then ω' (growOut u) else 0)) = 0 at hv
        rw [hold, zero_add, ite_eq_left hf_back, ite_eq_right hf_out, add_zero] at hv
        exact hv
      let ω : M.graph.Dart → A := fun d =>
        (if d = a then ω' (growOut u) else 0) + ω' (growOld u d)
      have hvert : ∀ v : Fin n, (∑ d : M.graph.Dart, if d.fst = v then ω d else 0) = 0 := by
        intro v
        have hv : (∑ x : M.graph.Dart ⊕ Bool,
            if (growDart u x).fst = v.castSucc then ω' (growDart u x) else 0) = 0 := by
          convert (Fintype.sum_equiv (growDartEquiv (H := M.graph) u) _ _ (fun _ => rfl)).trans (hvert' v.castSucc) <;> rfl
        rw [Fintype.sum_sum_type, Fintype.sum_bool] at hv
        have hf_back : (growBack (H := M.graph) u).fst ≠ v.castSucc := (Fin.castSucc_ne_last v).symm
        change (∑ d : M.graph.Dart, if (growOld u d).fst = v.castSucc then ω' (growOld u d) else 0) +
            ((if (growBack (H := M.graph) u).fst = v.castSucc then ω' (growBack u) else 0) +
             (if (growOut (H := M.graph) u).fst = v.castSucc then ω' (growOut u) else 0)) = 0 at hv
        rw [ite_eq_right hf_back, zero_add] at hv
        have hsum_split : (∑ d : M.graph.Dart, if d.fst = v then ω d else 0) =
            (∑ d : M.graph.Dart, if d.fst = v then (if d = a then ω' (growOut u) else 0) else 0) +
            (∑ d : M.graph.Dart, if d.fst = v then ω' (growOld u d) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hdv : d.fst = v <;> simp [ω, hdv]
        rw [hsum_split]
        have h1 : (∑ d : M.graph.Dart, if d.fst = v then (if d = a then ω' (growOut u) else 0) else 0) =
            if u = v then ω' (growOut u) else 0 := by
          trans (∑ d : M.graph.Dart, if d = a then (if u = v then ω' (growOut u) else 0) else 0)
          · refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hda : d = a
            · subst hda; simp [ha]
            · simp [hda]
          · simp
        have h2 : (∑ d : M.graph.Dart, if d.fst = v then ω' (growOld u d) else 0) =
            ∑ d : M.graph.Dart, if (growOld u d).fst = v.castSucc then ω' (growOld u d) else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have heq : ((growOld u d).fst = v.castSucc) ↔ d.fst = v := Fin.castSucc_inj
          simp [heq]
        have h3 : (if u = v then ω' (growOut u) else 0) =
            if (growOut (H := M.graph) u).fst = v.castSucc then ω' (growOut u) else 0 := by
          have heq : ((growOut (H := M.graph) u).fst = v.castSucc) ↔ u = v := Fin.castSucc_inj
          simp [heq]
        rw [h1, h2, h3, add_comm]
        exact hv
      have hface : ∀ f : M.rotation.Face,
          (∑ d : M.graph.Dart, if M.rotation.faceOf d = f then ω d else 0) = 0 := by
        intro f
        have hlbl : ∀ d : (growGraph M.graph u).Dart,
            M.rotation.faceOf (growForget u a (R'.faceNext d)) =
              M.rotation.faceOf (growForget u a d) := by
          intro d
          exact (M.rotation.face_of_eq_iff _ _).2
            (grow_forget_relation u M.rotation a ha (.symm (.step d)))
        have hf0 := sum_face_label_eq_zero R' hface'
          (fun d => M.rotation.faceOf (growForget u a d)) hlbl f
        have hf' : (∑ x : M.graph.Dart ⊕ Bool,
            if M.rotation.faceOf (growForget u a (growDart u x)) = f
            then ω' (growDart u x) else 0) = 0 :=
          (Fintype.sum_equiv (growDartEquiv (H := M.graph) u) _ _ (fun _ => rfl)).trans hf0
        rw [Fintype.sum_sum_type, Fintype.sum_bool] at hf'
        change (∑ d : M.graph.Dart, if M.rotation.faceOf (growForget u a (growOld u d)) = f then ω' (growOld u d) else 0) +
            ((if M.rotation.faceOf (growForget u a (growBack u)) = f then ω' (growBack u) else 0) +
             (if M.rotation.faceOf (growForget u a (growOut u)) = f then ω' (growOut u) else 0)) = 0 at hf'
        simp only [grow_forget_old, grow_forget_back, grow_forget_out, hzero_back, ite_self, zero_add] at hf'
        have hsum_split : (∑ d : M.graph.Dart, if M.rotation.faceOf d = f then ω d else 0) =
            (∑ d : M.graph.Dart, if M.rotation.faceOf d = f then (if d = a then ω' (growOut u) else 0) else 0) +
            (∑ d : M.graph.Dart, if M.rotation.faceOf d = f then ω' (growOld u d) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hdf : M.rotation.faceOf d = f <;> simp [ω, hdf]
        rw [hsum_split]
        have h1 : (∑ d : M.graph.Dart, if M.rotation.faceOf d = f then (if d = a then ω' (growOut u) else 0) else 0) =
            if M.rotation.faceOf a = f then ω' (growOut u) else 0 := by
          trans (∑ d : M.graph.Dart, if d = a then (if M.rotation.faceOf a = f then ω' (growOut u) else 0) else 0)
          · refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hda : d = a
            · subst hda; simp
            · simp [hda]
          · simp
        rw [h1, add_comm]
        exact hf'
      obtain ⟨τ, hτ_sym, hτ_step⟩ := ih ω ⟨by convert hvert, by convert hface⟩
      let τ' : (growGraph M.graph u).Dart → A := fun d =>
        match (growDartEquiv (H := M.graph) u).symm d with
        | .inl e => τ e
        | .inr _ => τ a - ω' (growOld u a)
      have hτ'_old : ∀ d : M.graph.Dart, τ' (growOld u d) = τ d := by
        intro d
        change (match (growDartEquiv u).symm (growDartEquiv u (.inl d)) with
          | .inl e => τ e | .inr _ => _) = τ d
        rw [Equiv.symm_apply_apply]
      have hτ'_out : τ' (growOut u) = τ a - ω' (growOld u a) := by
        change (match (growDartEquiv u).symm (growDartEquiv u (.inr false)) with
          | .inl e => τ e | .inr _ => _) = _
        rw [Equiv.symm_apply_apply]
      have hτ'_back : τ' (growBack u) = τ a - ω' (growOld u a) := by
        change (match (growDartEquiv u).symm (growDartEquiv u (.inr true)) with
          | .inl e => τ e | .inr _ => _) = _
        rw [Equiv.symm_apply_apply]
      refine ⟨τ', ?_, ?_⟩
      · intro d
        obtain ⟨x, rfl⟩ := (growDartEquiv (H := M.graph) u).surjective d
        cases x with
        | inl e =>
          change τ' (growOld u e).symm = τ' (growOld u e)
          rw [grow_old_symm, hτ'_old, hτ'_old, hτ_sym]
        | inr b =>
          cases b
          · change τ' (growBack u) = τ' (growOut u)
            rw [hτ'_back, hτ'_out]
          · change τ' (growBack u).symm = τ' (growBack u)
            have hsb : (growBack (H := M.graph) u).symm = growOut (H := M.graph) u :=
              Dart.symm_symm (growOut (H := M.graph) u)
            rw [hsb, hτ'_out, hτ'_back]
      · intro d
        obtain ⟨x, rfl⟩ := (growDartEquiv (H := M.graph) u).surjective d
        change τ' (R'.next (growDartEquiv u x)) - τ' (growDartEquiv u x) =
          ω' (R'.next (growDartEquiv u x))
        rw [grow_before_next_apply]
        cases x with
        | inl e =>
          rw [grow_before_next_old]
          by_cases hne : M.rotation.next e = a
          · rw [ite_eq_left hne]
            change τ' (growOut u) - τ' (growOld u e) = ω' (growOut u)
            rw [hτ'_out, hτ'_old]
            have hs := hτ_step e
            rw [hne] at hs
            simp only [ω, ↓reduceIte] at hs
            rw [sub_right_comm, hs]
            abel
          · rw [ite_eq_right hne]
            change τ' (growOld u (M.rotation.next e)) - τ' (growOld u e) =
              ω' (growOld u (M.rotation.next e))
            rw [hτ'_old, hτ'_old]
            have hs := hτ_step e
            simp only [ω, ite_eq_right hne, zero_add] at hs
            exact hs
        | inr b =>
          cases b
          · rw [grow_before_next_out]
            change τ' (growOld u a) - τ' (growOut u) = ω' (growOld u a)
            rw [hτ'_old, hτ'_out]
            abel
          · rw [grow_before_next_back]
            change τ' (growBack u) - τ' (growBack u) = ω' (growBack u)
            rw [sub_self, hzero_back]
  | @split n M hM a b hface_ab hfst hadj ih =>
    intro ω' ⟨hvert', hface'⟩
    let R' := PlaneMapConstruction.split M.rotation a b hfst hadj
    have hab_ne : a ≠ b := fun h => hfst (congrArg (fun d : M.graph.Dart => d.fst) h)
    let ω : M.graph.Dart → A := fun d =>
      (if d = a then ω' (splitOut a.fst b.fst hfst) else 0) +
      (if d = b then ω' (splitBack a.fst b.fst hfst) else 0) +
      ω' (splitOld a.fst b.fst hfst d)
    have hvert : ∀ v : Fin n, (∑ d : M.graph.Dart, if d.fst = v then ω d else 0) = 0 := by
      intro v
      have hv : (∑ x : M.graph.Dart ⊕ Bool,
          if (splitDart a.fst b.fst hfst x).fst = v
          then ω' (splitDart a.fst b.fst hfst x) else 0) = 0 := by
        convert (Fintype.sum_equiv (splitDartEquiv a.fst b.fst hfst hadj) _ _ (fun _ => rfl)).trans (hvert' v) <;> rfl
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at hv
      have hsum_split : (∑ d : M.graph.Dart, if d.fst = v then ω d else 0) =
          (∑ d : M.graph.Dart, if d.fst = v then (if d = a then ω' (splitOut a.fst b.fst hfst) else 0) else 0) +
          (∑ d : M.graph.Dart, if d.fst = v then (if d = b then ω' (splitBack a.fst b.fst hfst) else 0) else 0) +
          (∑ d : M.graph.Dart, if d.fst = v then ω' (splitOld a.fst b.fst hfst d) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hdv : d.fst = v <;> simp [ω, hdv]
      rw [hsum_split]
      have h1 : (∑ d : M.graph.Dart, if d.fst = v then (if d = a then ω' (splitOut a.fst b.fst hfst) else 0) else 0) =
          if a.fst = v then ω' (splitOut a.fst b.fst hfst) else 0 := by
        trans (∑ d : M.graph.Dart, if d = a then (if a.fst = v then ω' (splitOut a.fst b.fst hfst) else 0) else 0)
        · refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hda : d = a
          · subst hda; simp
          · simp [hda]
        · simp
      have h2 : (∑ d : M.graph.Dart, if d.fst = v then (if d = b then ω' (splitBack a.fst b.fst hfst) else 0) else 0) =
          if b.fst = v then ω' (splitBack a.fst b.fst hfst) else 0 := by
        trans (∑ d : M.graph.Dart, if d = b then (if b.fst = v then ω' (splitBack a.fst b.fst hfst) else 0) else 0)
        · refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hdb : d = b
          · subst hdb; simp
          · simp [hdb]
        · simp
      rw [h1, h2]
      change (∑ d : M.graph.Dart, if d.fst = v then ω' (splitOld a.fst b.fst hfst d) else 0) +
          ((if b.fst = v then ω' (splitBack a.fst b.fst hfst) else 0) +
           (if a.fst = v then ω' (splitOut a.fst b.fst hfst) else 0)) = 0 at hv
      have hre : (if a.fst = v then ω' (splitOut a.fst b.fst hfst) else 0) +
          (if b.fst = v then ω' (splitBack a.fst b.fst hfst) else 0) +
          (∑ d : M.graph.Dart, if d.fst = v then ω' (splitOld a.fst b.fst hfst d) else 0) =
          (∑ d : M.graph.Dart, if d.fst = v then ω' (splitOld a.fst b.fst hfst d) else 0) +
          ((if b.fst = v then ω' (splitBack a.fst b.fst hfst) else 0) +
           (if a.fst = v then ω' (splitOut a.fst b.fst hfst) else 0)) := by abel
      exact hre.trans hv
    have hlbl_sum : ∀ L : M.rotation.Face ⊕ Unit,
        (∑ d : M.graph.Dart, if splitOldLabel M.rotation a b d = L then ω' (splitOld a.fst b.fst hfst d) else 0) +
        ((if (.inl (M.rotation.faceOf a) : M.rotation.Face ⊕ Unit) = L then ω' (splitBack a.fst b.fst hfst) else 0) +
         (if (.inr () : M.rotation.Face ⊕ Unit) = L then ω' (splitOut a.fst b.fst hfst) else 0)) = 0 := by
      intro L
      have h0 := sum_face_label_eq_zero R' hface'
        (splitFaceLabel M.rotation a b hfst hadj)
        (split_label_next M.rotation a b hfst hadj hface_ab) L
      have h1 : (∑ x : M.graph.Dart ⊕ Bool,
          if splitFaceLabel M.rotation a b hfst hadj (splitDart a.fst b.fst hfst x) = L
          then ω' (splitDart a.fst b.fst hfst x) else 0) = 0 := by
        convert (Fintype.sum_equiv (splitDartEquiv a.fst b.fst hfst hadj) _ _ (fun _ => rfl)).trans h0 <;> rfl
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at h1
      change (∑ d : M.graph.Dart,
          if splitFaceLabel M.rotation a b hfst hadj (splitOld a.fst b.fst hfst d) = L
          then ω' (splitOld a.fst b.fst hfst d) else 0) +
        ((if splitFaceLabel M.rotation a b hfst hadj (splitBack a.fst b.fst hfst) = L
          then ω' (splitBack a.fst b.fst hfst) else 0) +
         (if splitFaceLabel M.rotation a b hfst hadj (splitOut a.fst b.fst hfst) = L
          then ω' (splitOut a.fst b.fst hfst) else 0)) = 0 at h1
      simp only [split_label_old, split_label_back, split_label_out] at h1
      exact h1
    have hface : ∀ f : M.rotation.Face,
        (∑ d : M.graph.Dart, if M.rotation.faceOf d = f then ω d else 0) = 0 := by
      intro f
      have hL_inl := hlbl_sum (.inl f)
      simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero] at hL_inl
      by_cases hfa : f = M.rotation.faceOf a
      · subst hfa
        simp only [↓reduceIte] at hL_inl
        have hL_inr := hlbl_sum (.inr ())
        simp only [reduceCtorEq, ↓reduceIte, zero_add] at hL_inr
        have hsum_comb :
            (∑ d : M.graph.Dart, if M.rotation.faceOf d = M.rotation.faceOf a then ω d else 0) =
            (∑ d : M.graph.Dart, if M.rotation.faceOf d = M.rotation.faceOf a then
              (if d = a then ω' (splitOut a.fst b.fst hfst) else 0) else 0) +
            (∑ d : M.graph.Dart, if M.rotation.faceOf d = M.rotation.faceOf a then
              (if d = b then ω' (splitBack a.fst b.fst hfst) else 0) else 0) +
            (∑ d : M.graph.Dart, if M.rotation.faceOf d = M.rotation.faceOf a then
              ω' (splitOld a.fst b.fst hfst d) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hdf : M.rotation.faceOf d = M.rotation.faceOf a <;> simp [ω, hdf]
        rw [hsum_comb]
        have ha_term : (∑ d : M.graph.Dart, if M.rotation.faceOf d = M.rotation.faceOf a then
            (if d = a then ω' (splitOut a.fst b.fst hfst) else 0) else 0) =
            ω' (splitOut a.fst b.fst hfst) := by
          trans (∑ d : M.graph.Dart, if d = a then ω' (splitOut a.fst b.fst hfst) else 0)
          · refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hda : d = a
            · subst hda; simp
            · simp [hda]
          · simp
        have hb_term : (∑ d : M.graph.Dart, if M.rotation.faceOf d = M.rotation.faceOf a then
            (if d = b then ω' (splitBack a.fst b.fst hfst) else 0) else 0) =
            ω' (splitBack a.fst b.fst hfst) := by
          trans (∑ d : M.graph.Dart, if d = b then ω' (splitBack a.fst b.fst hfst) else 0)
          · refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hdb : d = b
            · subst hdb; simp [hface_ab]
            · simp [hdb]
          · simp
        have hold_split : (∑ d : M.graph.Dart, if M.rotation.faceOf d = M.rotation.faceOf a then
            ω' (splitOld a.fst b.fst hfst d) else 0) =
            (∑ d : M.graph.Dart, if splitOldLabel M.rotation a b d = .inl (M.rotation.faceOf a) then
              ω' (splitOld a.fst b.fst hfst d) else 0) +
            (∑ d : M.graph.Dart, if splitOldLabel M.rotation a b d = .inr () then
              ω' (splitOld a.fst b.fst hfst d) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold splitOldLabel
          by_cases hdf : M.rotation.faceOf d = M.rotation.faceOf a
          · by_cases hpos : M.rotation.facePosition a b ≤ M.rotation.facePosition a d
            · simp [hdf, hpos]
            · simp [hdf, hpos]
          · simp [hdf]
        rw [ha_term, hb_term, hold_split]
        have hadd := congrArg₂ (· + ·) hL_inl hL_inr
        rw [add_zero] at hadd
        have hre : ω' (splitOut a.fst b.fst hfst) + ω' (splitBack a.fst b.fst hfst) +
            ((∑ d : M.graph.Dart, if splitOldLabel M.rotation a b d = .inl (M.rotation.faceOf a) then
                ω' (splitOld a.fst b.fst hfst d) else 0) +
             (∑ d : M.graph.Dart, if splitOldLabel M.rotation a b d = .inr () then
                ω' (splitOld a.fst b.fst hfst d) else 0)) =
            ((∑ d : M.graph.Dart, if splitOldLabel M.rotation a b d = .inl (M.rotation.faceOf a) then
                ω' (splitOld a.fst b.fst hfst d) else 0) + ω' (splitBack a.fst b.fst hfst)) +
            ((∑ d : M.graph.Dart, if splitOldLabel M.rotation a b d = .inr () then
                ω' (splitOld a.fst b.fst hfst d) else 0) + ω' (splitOut a.fst b.fst hfst)) := by abel
        exact hre.trans hadd
      · have hf_ne : M.rotation.faceOf a ≠ f := Ne.symm hfa
        rw [ite_eq_right hf_ne, add_zero] at hL_inl
        have heq_s : (∑ d : M.graph.Dart, if M.rotation.faceOf d = f then ω d else 0) =
            ∑ d : M.graph.Dart, if splitOldLabel M.rotation a b d = .inl f then
              ω' (splitOld a.fst b.fst hfst d) else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have hda : d = a → M.rotation.faceOf d ≠ f := by rintro rfl; exact hf_ne
          have hdb : d = b → M.rotation.faceOf d ≠ f := by rintro rfl; rw [← hface_ab]; exact hf_ne
          by_cases hdf : M.rotation.faceOf d = f
          · have hne_a : d ≠ a := fun h => hda h hdf
            have hne_b : d ≠ b := fun h => hdb h hdf
            have hlbl_d : splitOldLabel M.rotation a b d = .inl f := by
              unfold splitOldLabel
              have hdf_a : M.rotation.faceOf d ≠ M.rotation.faceOf a := by rw [hdf]; exact hfa
              rw [ite_eq_right (fun h => hdf_a h.1), hdf]
            simp [ω, hdf, hne_a, hne_b, hlbl_d]
          · have hlbl_ne : splitOldLabel M.rotation a b d ≠ .inl f := by
              unfold splitOldLabel
              split_ifs with h
              · simp
              · simp [hdf]
            simp [hdf, hlbl_ne]
        exact heq_s.trans hL_inl
    obtain ⟨τ, hτ_sym, hτ_step⟩ := ih ω ⟨by convert hvert, by convert hface⟩
    have hmatch : τ a - ω' (splitOld a.fst b.fst hfst a) = τ b - ω' (splitOld a.fst b.fst hfst b) := by
      let P := M.rotation.facePeriod a
      let posB := M.rotation.facePosition a b
      have hposB_pos : 0 < posB :=
        Nat.pos_of_ne_zero (fun h => hab_ne.symm ((M.rotation.face_position_eq_zero a b).1 h))
      have hposB_lt : posB < P := (M.rotation.face_position_lt a b).2 hface_ab.symm
      let K := P - posB
      have hK_pos : 0 < K := by omega
      have htele := potential_face_telescope M.rotation hτ_sym hτ_step b K
      have hb_spec : M.rotation.faceNext^[posB] a = b :=
        M.rotation.face_position_spec a b hface_ab.symm
      have hiter_a : M.rotation.faceNext^[K] b = a := by
        rw [← hb_spec, ← Function.iterate_add_apply, show K + posB = P by omega]
        have hlen := M.rotation.face_next_iterate_length a
        rwa [M.rotation.face_length_eq_period a] at hlen
      rw [hiter_a] at htele
      have hK_eq : K = (K - 1) + 1 := by omega
      have hsum_tail : (∑ i ∈ Finset.range K, ω (M.rotation.faceNext^[i + 1] b)) =
          ω a + ∑ i ∈ Finset.range (K - 1), ω' (splitOld a.fst b.fst hfst (M.rotation.faceNext^[posB + i + 1] a)) := by
        conv_lhs => rw [hK_eq, Finset.sum_range_succ]
        rw [show (K - 1) + 1 = K by omega, hiter_a, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < K - 1 := Finset.mem_range.mp hi
        have heq_d : M.rotation.faceNext^[i + 1] b = M.rotation.faceNext^[posB + i + 1] a := by
          rw [← hb_spec, ← Function.iterate_add_apply, show i + 1 + posB = posB + i + 1 by omega]
        rw [heq_d]
        have hpos_lt : posB + i + 1 < P := by omega
        have hpos_val : M.rotation.facePosition a (M.rotation.faceNext^[posB + i + 1] a) = posB + i + 1 :=
          M.rotation.face_position_iterate a hpos_lt
        have hne_a : M.rotation.faceNext^[posB + i + 1] a ≠ a := by
          intro h; rw [h, M.rotation.face_position_self] at hpos_val; omega
        have hne_b : M.rotation.faceNext^[posB + i + 1] a ≠ b := by
          intro h; rw [h] at hpos_val; change posB = posB + i + 1 at hpos_val; omega
        dsimp only [ω]
        rw [ite_eq_right hne_a, ite_eq_right hne_b, add_zero, zero_add]
      have hinr_sum : (∑ d : M.graph.Dart,
          if splitOldLabel M.rotation a b d = .inr () then ω' (splitOld a.fst b.fst hfst d) else 0) =
          ω' (splitOld a.fst b.fst hfst b) +
            ∑ i ∈ Finset.range (K - 1), ω' (splitOld a.fst b.fst hfst (M.rotation.faceNext^[posB + i + 1] a)) := by
        let f_map : ℕ → M.graph.Dart := fun j => M.rotation.faceNext^[posB + j] a
        have hinj : Set.InjOn f_map (Finset.range K : Set ℕ) := by
          intro j₁ hj₁ j₂ hj₂ heq
          have hj₁' : posB + j₁ < P := by have := Finset.mem_range.mp hj₁; omega
          have hj₂' : posB + j₂ < P := by have := Finset.mem_range.mp hj₂; omega
          have h1 := M.rotation.face_position_iterate a hj₁'
          have h2 := M.rotation.face_position_iterate a hj₂'
          change M.rotation.faceNext^[posB + j₁] a = M.rotation.faceNext^[posB + j₂] a at heq
          rw [heq] at h1
          omega
        have hmem_iff : ∀ d : M.graph.Dart,
            splitOldLabel M.rotation a b d = .inr () ↔ d ∈ (Finset.range K).image f_map := by
          intro d
          constructor
          · intro hl
            unfold splitOldLabel at hl
            split_ifs at hl with h
            have hlt_d : M.rotation.facePosition a d < P := (M.rotation.face_position_lt a d).2 h.1
            refine Finset.mem_image.mpr ⟨M.rotation.facePosition a d - posB, Finset.mem_range.mpr (by omega), ?_⟩
            change M.rotation.faceNext^[posB + (M.rotation.facePosition a d - posB)] a = d
            rw [show posB + (M.rotation.facePosition a d - posB) = M.rotation.facePosition a d by omega]
            exact M.rotation.face_position_spec a d h.1
          · intro hm
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
            have hj_lt : posB + j < P := by have := Finset.mem_range.mp hj; omega
            unfold splitOldLabel
            have hf_eq : M.rotation.faceOf (f_map j) = M.rotation.faceOf a :=
              M.rotation.face_of_iterate a (posB + j)
            have hpos_j : M.rotation.facePosition a (f_map j) = posB + j :=
              M.rotation.face_position_iterate a hj_lt
            rw [ite_eq_left ⟨hf_eq, by change posB ≤ _; omega⟩]
        calc
          (∑ d : M.graph.Dart,
              if splitOldLabel M.rotation a b d = .inr () then ω' (splitOld a.fst b.fst hfst d) else 0)
              = ∑ d ∈ (Finset.range K).image f_map, ω' (splitOld a.fst b.fst hfst d) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext d; simp [hmem_iff d]
          _ = ∑ j ∈ Finset.range K, ω' (splitOld a.fst b.fst hfst (f_map j)) :=
                Finset.sum_image (fun x hx y hy h => hinj hx hy h)
          _ = ω' (splitOld a.fst b.fst hfst (f_map 0)) +
              ∑ i ∈ Finset.range (K - 1), ω' (splitOld a.fst b.fst hfst (f_map (i + 1))) := by
                conv_lhs => rw [show K = (K - 1) + 1 by omega, Finset.sum_range_succ']
                exact add_comm _ _
          _ = ω' (splitOld a.fst b.fst hfst b) +
              ∑ i ∈ Finset.range (K - 1), ω' (splitOld a.fst b.fst hfst (M.rotation.faceNext^[posB + i + 1] a)) := by
                have hf0 : f_map 0 = b := by simp [f_map, hb_spec]
                rw [hf0]
                rfl
      have hL_inr := hlbl_sum (.inr ())
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hL_inr
      rw [hinr_sum] at hL_inr
      rw [hsum_tail] at htele
      have hwa : ω a = ω' (splitOut a.fst b.fst hfst) + ω' (splitOld a.fst b.fst hfst a) := by
        simp [ω, hab_ne]
      rw [hwa] at htele
      apply sub_eq_zero.mp
      have : (τ a - ω' (splitOld a.fst b.fst hfst a)) - (τ b - ω' (splitOld a.fst b.fst hfst b)) =
          (τ a - τ b) - ω' (splitOld a.fst b.fst hfst a) + ω' (splitOld a.fst b.fst hfst b) := by abel
      rw [this, htele]
      have : (ω' (splitOut a.fst b.fst hfst) + ω' (splitOld a.fst b.fst hfst a) +
            ∑ i ∈ Finset.range (K - 1), ω' (splitOld a.fst b.fst hfst (M.rotation.faceNext^[posB + i + 1] a))) -
            ω' (splitOld a.fst b.fst hfst a) + ω' (splitOld a.fst b.fst hfst b) =
          (ω' (splitOld a.fst b.fst hfst b) +
            ∑ i ∈ Finset.range (K - 1), ω' (splitOld a.fst b.fst hfst (M.rotation.faceNext^[posB + i + 1] a))) +
            ω' (splitOut a.fst b.fst hfst) := by abel
      rw [this, hL_inr]
    let τ' : (splitGraph M.graph a.fst b.fst hfst).Dart → A := fun d =>
      match (splitDartEquiv a.fst b.fst hfst hadj).symm d with
      | .inl e => τ e
      | .inr false => τ a - ω' (splitOld a.fst b.fst hfst a)
      | .inr true => τ b - ω' (splitOld a.fst b.fst hfst b)
    have hτ'_old : ∀ d : M.graph.Dart, τ' (splitOld a.fst b.fst hfst d) = τ d := by
      intro d
      change (match (splitDartEquiv a.fst b.fst hfst hadj).symm
        (splitDartEquiv a.fst b.fst hfst hadj (.inl d)) with
        | .inl e => τ e | .inr false => _ | .inr true => _) = τ d
      rw [Equiv.symm_apply_apply]
    have hτ'_out : τ' (splitOut a.fst b.fst hfst) = τ a - ω' (splitOld a.fst b.fst hfst a) := by
      change (match (splitDartEquiv a.fst b.fst hfst hadj).symm
        (splitDartEquiv a.fst b.fst hfst hadj (.inr false)) with
        | .inl e => τ e | .inr false => _ | .inr true => _) = _
      rw [Equiv.symm_apply_apply]
    have hτ'_back : τ' (splitBack a.fst b.fst hfst) = τ b - ω' (splitOld a.fst b.fst hfst b) := by
      change (match (splitDartEquiv a.fst b.fst hfst hadj).symm
        (splitDartEquiv a.fst b.fst hfst hadj (.inr true)) with
        | .inl e => τ e | .inr false => _ | .inr true => _) = _
      rw [Equiv.symm_apply_apply]
    refine ⟨τ', ?_, ?_⟩
    · intro d
      obtain ⟨x, rfl⟩ := (splitDartEquiv a.fst b.fst hfst hadj).surjective d
      cases x with
      | inl e =>
        change τ' (splitOld a.fst b.fst hfst e).symm = τ' (splitOld a.fst b.fst hfst e)
        rw [split_old_symm, hτ'_old, hτ'_old, hτ_sym]
      | inr t =>
        cases t
        · change τ' (splitBack a.fst b.fst hfst) = τ' (splitOut a.fst b.fst hfst)
          rw [hτ'_back, hτ'_out, hmatch]
        · change τ' (splitBack a.fst b.fst hfst).symm = τ' (splitBack a.fst b.fst hfst)
          have hsb : (splitBack (G := M.graph) a.fst b.fst hfst).symm = splitOut a.fst b.fst hfst :=
            Dart.symm_symm _
          rw [hsb, hτ'_out, hτ'_back, hmatch]
    · intro d
      obtain ⟨x, rfl⟩ := (splitDartEquiv a.fst b.fst hfst hadj).surjective d
      change τ' (R'.next (splitDartEquiv a.fst b.fst hfst hadj x)) -
          τ' (splitDartEquiv a.fst b.fst hfst hadj x) =
        ω' (R'.next (splitDartEquiv a.fst b.fst hfst hadj x))
      rw [split_next_apply]
      cases x with
      | inl e =>
        rw [split_next_old]
        by_cases hna : M.rotation.next e = a
        · rw [ite_eq_left hna]
          change τ' (splitOut a.fst b.fst hfst) - τ' (splitOld a.fst b.fst hfst e) =
            ω' (splitOut a.fst b.fst hfst)
          rw [hτ'_out, hτ'_old]
          have hs := hτ_step e
          rw [hna] at hs
          simp only [ω, ↓reduceIte, hab_ne, add_zero] at hs
          rw [sub_right_comm, hs]
          abel
        · rw [ite_eq_right hna]
          by_cases hnb : M.rotation.next e = b
          · rw [ite_eq_left hnb]
            change τ' (splitBack a.fst b.fst hfst) - τ' (splitOld a.fst b.fst hfst e) =
              ω' (splitBack a.fst b.fst hfst)
            rw [hτ'_back, hτ'_old]
            have hs := hτ_step e
            rw [hnb] at hs
            simp only [ω, ite_eq_right hab_ne.symm, ↓reduceIte, zero_add] at hs
            rw [sub_right_comm, hs]
            abel
          · rw [ite_eq_right hnb]
            change τ' (splitOld a.fst b.fst hfst (M.rotation.next e)) -
                τ' (splitOld a.fst b.fst hfst e) =
              ω' (splitOld a.fst b.fst hfst (M.rotation.next e))
            rw [hτ'_old, hτ'_old]
            have hs := hτ_step e
            simp only [ω, ite_eq_right hna, ite_eq_right hnb, zero_add] at hs
            exact hs
      | inr t =>
        cases t
        · rw [split_next_out M.rotation a b hfst]
          change τ' (splitOld a.fst b.fst hfst a) - τ' (splitOut a.fst b.fst hfst) =
            ω' (splitOld a.fst b.fst hfst a)
          rw [hτ'_old, hτ'_out]
          abel
        · rw [split_next_back]
          change τ' (splitOld a.fst b.fst hfst b) - τ' (splitBack a.fst b.fst hfst) =
            ω' (splitOld a.fst b.fst hfst b)
          rw [hτ'_old, hτ'_back]
          abel

private lemma sum_faceBoundary_mul (M : SphericalMap n) (f : M.Face) (ψ : M.graph.edgeSet → ZMod 2) :
    (∑ e : M.graph.edgeSet, RotationSystem.faceBoundary M.rotation f e * ψ e) =
      ∑ d ∈ Finset.univ.filter (fun d : M.Dart => M.rotation.faceOf d = f),
        ψ (RotationSystem.edgeOfDart d) := by
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := RotationSystem.edgeOfDart)
    (t := (Finset.univ : Finset M.graph.edgeSet)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun e _ => ?_
  calc
    (∑ d ∈ (Finset.univ.filter (fun d : M.Dart => M.rotation.faceOf d = f)).filter
        (fun d => RotationSystem.edgeOfDart d = e), ψ (RotationSystem.edgeOfDart d))
        = ∑ _d ∈ Finset.univ.filter (fun d : M.Dart => M.rotation.faceOf d = f ∧ RotationSystem.edgeOfDart d = e), ψ e := by
          rw [Finset.filter_filter]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [(Finset.mem_filter.mp hd).2.2]
    _ = ((Finset.univ.filter (fun d : M.Dart => M.rotation.faceOf d = f ∧ RotationSystem.edgeOfDart d = e)).card : ZMod 2) * ψ e := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = RotationSystem.faceBoundary M.rotation f e * ψ e := by
          rw [RotationSystem.faceBoundary_eq, Fintype.card_subtype]

private theorem zmod3_tri_faceEven (t e : ZMod 3) (he : e ≠ 0) :
    ((if t = 0 ∨ t = 1 then (1 : ZMod 2) else 0) +
     (if t + e = 0 ∨ t + e = 1 then (1 : ZMod 2) else 0) +
     (if t + (e + e) = 0 ∨ t + (e + e) = 1 then (1 : ZMod 2) else 0) = 0) ∧
    ((if t = 0 ∨ t = 2 then (1 : ZMod 2) else 0) +
     (if t + e = 0 ∨ t + e = 2 then (1 : ZMod 2) else 0) +
     (if t + (e + e) = 0 ∨ t + (e + e) = 2 then (1 : ZMod 2) else 0) = 0) := by
  revert t e he; decide

/-- **Converse Heawood $\mathbb{F}_3$ Face-Sign Theorem (`colorable_four_of_heawood_f3_face_signs`)**:
In any connected triangulated spherical map `M : SphericalMap n` (`∀ d, faceNext³ d = d`), any
non-zero face-sign assignment `ε : M.Dart → ZMod 3` (constant along every face boundary) whose
vertex sums vanish in `ZMod 3` (`∀ v, ∑_{d.fst = v} ε d = 0`) integrates via spherical exactness
(`exists_planeMap_mapIso`) to a Tait 3-edge-colouring `τ : E → ZMod 3`, yielding `M.graph.Colorable 4`.
Paired with `eisensteinTorusK7_heawood_solvable_not_four_colorable` on the flat torus `T(3,1) ≅ K₇`,
this establishes that spherical topology (`H₁ = 0`) is the exact obstruction separating Heawood's
`𝔽₃` vertex equations from proper 4-colourability. -/
theorem colorable_four_of_heawood_f3_face_signs (M : SphericalMap n)
    (hconn : M.graph.Connected)
    (htri : ∀ d : M.Dart, M.rotation.faceNext (M.rotation.faceNext (M.rotation.faceNext d)) = d)
    (ε : M.Dart → ZMod 3)
    (hface_const : ∀ d : M.Dart, ε (M.rotation.faceNext d) = ε d)
    (hne : ∀ d : M.Dart, ε d ≠ 0)
    (hsum : ∀ v : Fin n, (∑ d : {d : M.Dart // d.fst = v}, ε d.val) = 0) :
    M.graph.Colorable 4 := by
  obtain ⟨P, ⟨φ⟩⟩ := exists_planeMap_mapIso M hconn
  let εP : P.data.graph.Dart → ZMod 3 := fun d => ε (φ.iso.symm.mapDart d)
  have hcurlsP : ZeroCornerCurls P.data.rotation εP := by
    constructor
    · intro v
      have hv := hsum (φ.iso.symm v)
      have hv_all : (∑ d : M.Dart, if d.fst = φ.iso.symm v then ε d else 0) = 0 := by
        rw [← Finset.sum_filter]
        have hsub : (∑ d ∈ Finset.univ.filter (fun d : M.Dart => d.fst = φ.iso.symm v), ε d) =
            ∑ d : {d : M.Dart // d.fst = φ.iso.symm v}, ε d.val :=
          (Finset.sum_subtype (Finset.univ.filter (fun d : M.Dart => d.fst = φ.iso.symm v))
            (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) ε)
        exact hsub.trans hv
      refine (Fintype.sum_equiv (φ.iso.symm.mapDart) _ _ fun d => ?_).trans hv_all
      have hfst : (φ.iso.symm.mapDart d).fst = φ.iso.symm v ↔ d.fst = v := by
        change φ.iso.symm d.fst = φ.iso.symm v ↔ d.fst = v
        exact φ.iso.symm.injective.eq_iff
      simp only [εP, hfst]
    · intro f
      by_cases hex : ∃ d₀ : P.data.graph.Dart, P.data.rotation.faceOf d₀ = f
      · obtain ⟨d₀, rfl⟩ := hex
        have htriP : ∀ d : P.data.graph.Dart,
            P.data.rotation.faceNext (P.data.rotation.faceNext (P.data.rotation.faceNext d)) = d := by
          intro d
          have hstep : ∀ x : P.data.graph.Dart,
              φ.iso.symm.mapDart (P.data.rotation.faceNext x) =
                M.rotation.faceNext (φ.iso.symm.mapDart x) := fun x =>
            (φ.symm.map_faceNext x).symm
          apply φ.iso.symm.mapDart.injective
          rw [hstep, hstep, hstep, htri]
        have hconstP : ∀ d : P.data.graph.Dart, εP (P.data.rotation.faceNext d) = εP d := by
          intro d
          change ε (φ.iso.symm.mapDart (P.data.rotation.faceNext d)) = ε (φ.iso.symm.mapDart d)
          have hstep : φ.iso.symm.mapDart (P.data.rotation.faceNext d) =
              M.rotation.faceNext (φ.iso.symm.mapDart d) := (φ.symm.map_faceNext d).symm
          rw [hstep, hface_const]
        let d₁ := P.data.rotation.faceNext d₀
        let d₂ := P.data.rotation.faceNext d₁
        have hne01 : d₀ ≠ d₁ := by
          intro h
          exact d₀.fst_ne_snd ((congrArg (·.fst) h).trans (P.data.rotation.face_next_fst d₀))
        have hne12 : d₁ ≠ d₂ := by
          intro h
          exact d₁.fst_ne_snd ((congrArg (·.fst) h).trans (P.data.rotation.face_next_fst d₁))
        have hne02 : d₀ ≠ d₂ := by
          intro h
          have h3 := htriP d₀
          change P.data.rotation.faceNext d₂ = d₀ at h3
          rw [← h] at h3
          exact hne01 h3.symm
        have hmem_iff : ∀ d : P.data.graph.Dart,
            P.data.rotation.faceOf d = P.data.rotation.faceOf d₀ ↔ d ∈ ({d₀, d₁, d₂} : Finset P.data.graph.Dart) := by
          intro d
          constructor
          · intro h
            obtain ⟨k, rfl⟩ := (P.data.rotation.face_relation_iff_iterate d₀ d).1
              ((P.data.rotation.face_of_eq_iff _ _).1 h.symm)
            have hmod : P.data.rotation.faceNext^[k] d₀ = P.data.rotation.faceNext^[k % 3] d₀ := by
              have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
              conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
              have h3q : ∀ q, P.data.rotation.faceNext^[3 * q] d₀ = d₀ := by
                intro q
                induction q with
                | zero => rfl
                | succ q ih =>
                  rw [show 3 * (q + 1) = 3 + 3 * q by omega, Function.iterate_add_apply, ih]
                  exact htriP d₀
              rw [h3q]
            rw [hmod]
            have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
            interval_cases (k % 3) <;> simp [d₁, d₂]
          · intro hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · rfl
            · exact P.data.rotation.face_of_face_next d₀
            · exact (P.data.rotation.face_of_face_next d₁).trans (P.data.rotation.face_of_face_next d₀)
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun d : P.data.graph.Dart => P.data.rotation.faceOf d = P.data.rotation.faceOf d₀) =
            {d₀, d₁, d₂} := by
          ext d; simp [hmem_iff d]
        rw [hfilt, Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton,
          hconstP d₁, hconstP d₀]
        have h3z : εP d₀ + (εP d₀ + εP d₀) = (3 : ZMod 3) * εP d₀ := by ring
        rw [h3z]
        have h30 : (3 : ZMod 3) = 0 := by decide
        rw [h30, zero_mul]
      · apply Finset.sum_eq_zero
        intro d _
        have hne_f : P.data.rotation.faceOf d ≠ f := fun h => hex ⟨d, h⟩
        rw [ite_eq_right hne_f]
  obtain ⟨τP, hτP_sym, hτP_step⟩ := planeMapData_exists_edge_potential_of_zero_curls P.generated εP hcurlsP
  let mapD : M.Dart → P.data.graph.Dart := fun d => φ.iso.mapDart d
  let τ : M.Dart → ZMod 3 := fun d => τP (mapD d)
  have hτ_sym : ∀ d : M.Dart, τ d.symm = τ d := by
    intro d
    change τP (φ.iso.mapDart d.symm) = τP (φ.iso.mapDart d)
    have hs : mapD d.symm = (mapD d).symm := φ.iso.mapDart_symm_dart d
    exact (congrArg τP hs).trans (hτP_sym (mapD d))
  have hτ_face : ∀ d : M.Dart, τ (M.rotation.faceNext d) = τ d + ε d := by
    intro d
    have hstep_P := hτP_step (mapD d).symm
    have h1 : P.data.rotation.next (mapD d).symm = mapD (M.rotation.faceNext d) := by
      change P.data.rotation.faceNext (mapD d) = mapD (M.rotation.faceNext d)
      exact φ.map_faceNext d
    rw [h1, hτP_sym (mapD d)] at hstep_P
    have hε : εP (mapD (M.rotation.faceNext d)) = ε d := by
      change ε (φ.iso.symm.mapDart (φ.iso.mapDart (M.rotation.faceNext d))) = ε d
      rw [φ.iso.symm_mapDart, Equiv.symm_apply_apply, hface_const]
    rw [hε] at hstep_P
    exact eq_add_of_sub_eq' hstep_P
  let τE : M.graph.edgeSet → ZMod 3 := fun e => τ (edgeDart M.graph e)
  have hτE_dart : ∀ d : M.Dart, τE (RotationSystem.edgeOfDart d) = τ d := by
    intro d
    dsimp [τE]
    have hed : RotationSystem.edgeOfDart (edgeDart M.graph (RotationSystem.edgeOfDart d)) =
        RotationSystem.edgeOfDart d := edgeDart_spec M.graph _
    have hval := congrArg Subtype.val hed
    change s((edgeDart M.graph (RotationSystem.edgeOfDart d)).fst,
      (edgeDart M.graph (RotationSystem.edgeOfDart d)).snd) = s(d.fst, d.snd) at hval
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd_eq : edgeDart M.graph (RotationSystem.edgeOfDart d) = d := by
        ext
        · exact congrArg Fin.val h1
        · exact congrArg Fin.val h2
      rw [hd_eq]
    · have hd_eq : edgeDart M.graph (RotationSystem.edgeOfDart d) = d.symm := by
        ext
        · exact congrArg Fin.val h1
        · exact congrArg Fin.val h2
      rw [hd_eq, hτ_sym]
  have hface_even_aux : ∀ (p : ZMod 3 → Bool),
      (∀ t e : ZMod 3, e ≠ 0 →
        (if p t then (1 : ZMod 2) else 0) +
        (if p (t + e) then (1 : ZMod 2) else 0) +
        (if p (t + (e + e)) then (1 : ZMod 2) else 0) = 0) →
      IsFaceEvenEdgeSet M (fun e => if p (τE e) then 1 else 0) := by
    intro p hp f
    rw [sum_faceBoundary_mul]
    by_cases hex : ∃ d₀ : M.Dart, M.rotation.faceOf d₀ = f
    · obtain ⟨d₀, rfl⟩ := hex
      let d₁ := M.rotation.faceNext d₀
      let d₂ := M.rotation.faceNext d₁
      have hne01 : d₀ ≠ d₁ := fun h => d₀.fst_ne_snd ((congrArg (·.fst) h).trans (M.rotation.face_next_fst d₀))
      have hne12 : d₁ ≠ d₂ := fun h => d₁.fst_ne_snd ((congrArg (·.fst) h).trans (M.rotation.face_next_fst d₁))
      have hne02 : d₀ ≠ d₂ := by
        intro h; have h3 := htri d₀; change M.rotation.faceNext d₂ = d₀ at h3; rw [← h] at h3; exact hne01 h3.symm
      have hmem_iff : ∀ d : M.Dart, M.rotation.faceOf d = M.rotation.faceOf d₀ ↔ d ∈ ({d₀, d₁, d₂} : Finset M.Dart) := by
        intro d
        constructor
        · intro h
          obtain ⟨k, rfl⟩ := (M.rotation.face_relation_iff_iterate d₀ d).1 ((M.rotation.face_of_eq_iff _ _).1 h.symm)
          have hmod : M.rotation.faceNext^[k] d₀ = M.rotation.faceNext^[k % 3] d₀ := by
            have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
            conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
            have h3q : ∀ q, M.rotation.faceNext^[3 * q] d₀ = d₀ := by
              intro q; induction q with
              | zero => rfl
              | succ q ih => rw [show 3 * (q + 1) = 3 + 3 * q by omega, Function.iterate_add_apply, ih]; exact htri d₀
            rw [h3q]
          rw [hmod]
          have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
          interval_cases (k % 3) <;> simp [d₁, d₂]
        · intro hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rfl
          · exact M.rotation.face_of_face_next d₀
          · exact (M.rotation.face_of_face_next d₁).trans (M.rotation.face_of_face_next d₀)
      have hfilt : Finset.univ.filter (fun d : M.Dart => M.rotation.faceOf d = M.rotation.faceOf d₀) = {d₀, d₁, d₂} := by
        ext d; simp [hmem_iff d]
      rw [hfilt, Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton,
        hτE_dart d₀, hτE_dart d₁, hτE_dart d₂]
      have hd1 : τ d₁ = τ d₀ + ε d₀ := hτ_face d₀
      have hd2 : τ d₂ = τ d₀ + (ε d₀ + ε d₀) := by
        rw [hτ_face d₁, hd1, hface_const d₀, add_assoc]
      rw [hd1, hd2, ← add_assoc]
      exact hp (τ d₀) (ε d₀) (hne d₀)
    · apply Finset.sum_eq_zero; intro d hd; exact (hex ⟨d, (Finset.mem_filter.mp hd).2⟩).elim
  refine (colorable_four_iff_heawood_zmod3 M).2 ⟨τE, ?_, ?_⟩
  · have h1 := hface_even_aux (fun x => decide (x = 0 ∨ x = 1)) (fun t e he => by
      simpa using (zmod3_tri_faceEven t e he).1)
    simpa using h1
  · have h2 := hface_even_aux (fun x => decide (x = 0 ∨ x = 2)) (fun t e he => by
      simpa using (zmod3_tri_faceEven t e he).2)
    simpa using h2

end HeawoodConverse

end HeawoodF3Equivalence

end FourColor.SimpleEquivalences
