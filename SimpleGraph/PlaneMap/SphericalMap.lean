/-
Copyright (c) 2026 Kyle Mathewson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Mathewson
-/
module

public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.JordanEven

/-!
# An algebraic spherical-map carrier

A finite rotation system is spherical when every even edge combination is a sum
of face boundaries over `ZMod 2`. Generated plane maps satisfy this property by
`PlaneMap.even_is_face_sum`.
-/

@[expose] public section
namespace SimpleGraph

open scoped BigOperators

theorem PlaneMap.mem_edgeOfDart_iff {n : ℕ} {G : SimpleGraph (Fin n)} (d : G.Dart) (x : Fin n) :
    x ∈ (RotationSystem.edgeOfDart d).val ↔ d.fst = x ∨ d.snd = x := by
  change x ∈ d.edge ↔ d.fst = x ∨ d.snd = x
  simp [Dart.edge, Sym2.mem_iff, eq_comm]

theorem PlaneMap.cycle_faceSum_edgeOfDart {n : ℕ} (M : PlaneMap n)
    (c : M.Face → ZMod 2) (d : M.Dart) :
    PlaneMap.faceSum M c (RotationSystem.edgeOfDart d) =
      c (M.faceOf d) + c (M.faceOf d.symm) := by
  rw [PlaneMap.faceSum_eq_dart_sum]
  let E := RotationSystem.edgeFiberBoolEquiv (RotationSystem.edgeOfDart d) d rfl
  rw [Fintype.sum_equiv E (fun x => c (M.faceOf x.val)) (fun b => c (M.faceOf (E.symm b).val))
    (fun x => congrArg (fun y => c (M.faceOf y.val)) (E.symm_apply_apply x).symm)]
  change (∑ b : Bool, c (M.faceOf ((if b = true then
    (⟨d, rfl⟩ : {x : M.Dart // RotationSystem.edgeOfDart x = RotationSystem.edgeOfDart d})
    else ⟨d.symm, RotationSystem.edge_of_dart_symm d⟩)).val)) =
    c (M.faceOf d) + c (M.faceOf d.symm)
  simp

/-- The mod-two incidence boundary of an edge combination on any finite vertex type. -/
noncomputable def edgeIncidence {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (φ : G.edgeSet → ZMod 2) (x : V) : ZMod 2 := by
  letI : DecidableRel G.Adj := Classical.decRel _
  exact ∑ e : G.edgeSet, if x ∈ e.val then φ e else 0

/-- Every even edge combination has a face potential (vanishing cellular `H₁(Σ(G, R); ZMod 2)`). -/
def RotationSystem.Fills {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (R : RotationSystem G) : Prop :=
  ∀ φ : G.edgeSet → ZMod 2, (∀ x, edgeIncidence G φ x = 0) →
    ∃ c : R.Face → ZMod 2, ∀ d : G.Dart,
      φ (RotationSystem.edgeOfDart d) = c (R.faceOf d) + c (R.faceOf d.symm)

/-- A finite rotation system whose even edge combinations bound face sums. -/
structure SphericalMap (n : ℕ) where
  graph : SimpleGraph (Fin n)
  rotation : RotationSystem graph
  fills : rotation.Fills

namespace SphericalMap

variable {n : ℕ}

abbrev Adj (M : SphericalMap n) := M.graph.Adj
abbrev Dart (M : SphericalMap n) := M.graph.Dart
abbrev Face (M : SphericalMap n) := M.rotation.Face
abbrev faceOf (M : SphericalMap n) := M.rotation.faceOf
noncomputable instance (M : SphericalMap n) : DecidableRel M.graph.Adj := Classical.decRel _

noncomputable def edgeDart (G : SimpleGraph (Fin n)) (e : G.edgeSet) : G.Dart :=
  Classical.choose (RotationSystem.edge_of_dart_surjective e)

theorem edgeDart_spec (G : SimpleGraph (Fin n)) (e : G.edgeSet) :
    RotationSystem.edgeOfDart (edgeDart G e) = e :=
  Classical.choose_spec (RotationSystem.edge_of_dart_surjective e)

noncomputable def faceSum (M : SphericalMap n) (c : M.Face → ZMod 2)
    (e : M.graph.edgeSet) : ZMod 2 :=
  c (M.faceOf (edgeDart M.graph e)) + c (M.faceOf (edgeDart M.graph e).symm)

noncomputable abbrev incidentSum (M : SphericalMap n) := edgeIncidence M.graph

def IsEven (M : SphericalMap n) (φ : M.graph.edgeSet → ZMod 2) : Prop :=
  ∀ x, incidentSum M φ x = 0

theorem cycle_faceSum_edgeOfDart (M : SphericalMap n)
    (c : M.Face → ZMod 2) (d : M.Dart) :
    faceSum M c (RotationSystem.edgeOfDart d) = c (M.faceOf d) + c (M.faceOf d.symm) := by
  obtain h | h := (RotationSystem.edge_of_dart_eq_iff
    (edgeDart M.graph (RotationSystem.edgeOfDart d)) d).mp (edgeDart_spec _ _)
  · simp [faceSum, h]
  · simp [faceSum, h, add_comm]

theorem even_is_face_sum (M : SphericalMap n) (φ : M.graph.edgeSet → ZMod 2)
    (hφ : IsEven M φ) : ∃ c : M.Face → ZMod 2, ∀ e, φ e = faceSum M c e := by
  obtain ⟨c, hc⟩ := M.fills φ hφ
  exact ⟨c, fun e => by simpa only [edgeDart_spec, faceSum] using hc (edgeDart M.graph e)⟩

alias mem_edgeOfDart_iff := PlaneMap.mem_edgeOfDart_iff

/-- The PlaneMap theory supplies the algebraic carrier. -/
def ofPlaneMap (M : PlaneMap n) : SphericalMap n where
  graph := M.graph
  rotation := M.rotation
  fills := by
    intro φ hφ
    have hφ' : PlaneMap.IsEven M φ := by
      intro x
      have hx := hφ x
      unfold PlaneMap.incidentSum edgeIncidence at *
      convert hx
    obtain ⟨c, hc⟩ := PlaneMap.even_is_face_sum M φ hφ'
    exact ⟨c, fun d => (hc _).trans (PlaneMap.cycle_faceSum_edgeOfDart M c d)⟩

section EquivTransport

variable {V : Type*} (G : SimpleGraph V) (e : V ≃ Fin n)

/-- Push a `SimpleGraph V` forward to `SimpleGraph (Fin n)` via `comap e.symm`. -/
def equivGraph : SimpleGraph (Fin n) := G.comap e.symm

/-- Graph isomorphism between `G` and `equivGraph G e`. -/
def equivGraphIso : G ≃g equivGraph G e where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    change G.Adj (e.symm (e u)) (e.symm (e v)) ↔ G.Adj u v
    simp

/-- Dart equivalence between `equivGraph G e` and `G`. -/
def equivDartEquiv : (equivGraph G e).Dart ≃ G.Dart where
  toFun d := ⟨(e.symm d.fst, e.symm d.snd), d.adj⟩
  invFun d := ⟨(e d.fst, e d.snd), by change G.Adj (e.symm (e d.fst)) (e.symm (e d.snd)); simp [d.adj]⟩
  left_inv d := by apply Dart.ext; simp
  right_inv d := by apply Dart.ext; simp

/-- Conjugate a rotation system across `e : V ≃ Fin n`. -/
def equivRotation (R : RotationSystem G) : RotationSystem (equivGraph G e) where
  next := (equivDartEquiv G e).trans (R.next.trans (equivDartEquiv G e).symm)
  next_fst d := by
    change e (R.next (equivDartEquiv G e d)).fst = d.fst
    rw [R.next_fst]
    simp [equivDartEquiv]
  cyclic d₁ d₂ h := by
    have hfst : (equivDartEquiv G e d₁).fst = (equivDartEquiv G e d₂).fst :=
      congrArg e.symm h
    obtain ⟨k, hk⟩ := R.cyclic _ _ hfst
    refine ⟨k, (equivDartEquiv G e).injective ?_⟩
    have hc : Function.Semiconj (equivDartEquiv G e)
        ((equivDartEquiv G e).trans (R.next.trans (equivDartEquiv G e).symm))
        R.next := by intro a; simp
    exact (hc.iterate_right k d₁).trans hk

@[simp] theorem equivRotation_faceNext (R : RotationSystem G) (d : (equivGraph G e).Dart) :
    equivDartEquiv G e ((equivRotation G e R).faceNext d) =
      R.faceNext (equivDartEquiv G e d) := by
  apply Dart.ext
  simp [equivRotation, equivDartEquiv, RotationSystem.face_next_apply, Dart.symm]

/-- Face map induced by `e : V ≃ Fin n`. -/
def equivFaceMap (R : RotationSystem G) : (equivRotation G e R).Face → R.Face
  | .inl q => .inl (Quotient.map (equivDartEquiv G e) (by
      intro d₁ d₂ h
      exact RotationSystem.FaceRelation.map _ (by
        intro a
        rw [equivRotation_faceNext]
        exact .step _) h) q)
  | .inr h => .inr ⟨(), ⟨fun d => h.property.false ((equivDartEquiv G e).symm d)⟩⟩

@[simp] theorem equivFaceMap_faceOf (R : RotationSystem G) (d : (equivGraph G e).Dart) :
    equivFaceMap G e R ((equivRotation G e R).faceOf d) =
      R.faceOf (equivDartEquiv G e d) := rfl

/-- Edge-set equivalence induced by `e : V ≃ Fin n`. -/
def equivEdgeEquiv : (equivGraph G e).edgeSet ≃ G.edgeSet where
  toFun s := ⟨Sym2.map e.symm s.val, by
    rcases s with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => exact hs⟩
  invFun s := ⟨Sym2.map e s.val, by
    rcases s with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => change G.Adj (e.symm (e u)) (e.symm (e v)); simpa using hs⟩
  left_inv s := by apply Subtype.ext; simp [Sym2.map_map]
  right_inv s := by apply Subtype.ext; simp [Sym2.map_map]

@[simp] theorem equivEdgeEquiv_edgeOfDart (d : (equivGraph G e).Dart) :
    equivEdgeEquiv G e (RotationSystem.edgeOfDart d) =
      RotationSystem.edgeOfDart (equivDartEquiv G e d) := rfl

set_option linter.style.haveILetI false in
theorem equiv_incidence [Fintype V] [DecidableEq V] (φ : (equivGraph G e).edgeSet → ZMod 2) (x : V) :
    edgeIncidence G (fun s => φ ((equivEdgeEquiv G e).symm s)) x =
      edgeIncidence (equivGraph G e) φ (e x) := by
  unfold edgeIncidence
  letI : DecidableRel G.Adj := Classical.decRel _
  letI : DecidableRel (equivGraph G e).Adj := Classical.decRel _
  refine Fintype.sum_equiv (equivEdgeEquiv G e).symm
    (fun s : G.edgeSet => if x ∈ s.val then φ ((equivEdgeEquiv G e).symm s) else 0)
    (fun t : (equivGraph G e).edgeSet => if e x ∈ t.val then φ t else 0)
    fun s => ?_
  have hm : x ∈ s.val ↔ e x ∈ ((equivEdgeEquiv G e).symm s).val := by
    rcases s with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      change x ∈ s(u, v) ↔ e x ∈ s(e u, e v)
      simp [Sym2.mem_iff]
  by_cases hx : x ∈ s.val
  · rw [if_pos hx, if_pos (hm.mp hx)]
  · rw [if_neg hx, if_neg (mt hm.mpr hx)]

/-- Transport any face-filling rotation system on `G : SimpleGraph V` to a `SphericalMap n`. -/
def ofEquiv [Fintype V] [DecidableEq V] (R : RotationSystem G) (hFills : R.Fills) : SphericalMap n where
  graph := equivGraph G e
  rotation := equivRotation G e R
  fills := by
    classical
    intro φ hφ
    let ψ : G.edgeSet → ZMod 2 := fun s => φ ((equivEdgeEquiv G e).symm s)
    have hψ : ∀ x, edgeIncidence G ψ x = 0 := fun x =>
      (equiv_incidence G e φ x).trans (hφ (e x))
    obtain ⟨c, hc⟩ := hFills ψ hψ
    refine ⟨fun f => c (equivFaceMap G e R f), fun d => ?_⟩
    have h := hc (equivDartEquiv G e d)
    dsimp only [ψ] at h
    rw [← equivEdgeEquiv_edgeOfDart, Equiv.symm_apply_apply] at h
    exact h

end EquivTransport

end SphericalMap
end SimpleGraph
