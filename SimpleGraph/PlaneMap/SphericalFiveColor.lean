/-
Copyright (c) 2026 Kyle Mathewson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Mathewson
-/
module

public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalMap
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Kempe

/-!
# Five-colour extension for algebraic spherical maps

The closed-walk separation and Kempe extension proofs only use rotation and
face-sum filling. They therefore apply to the deletion-stable carrier, with
no connectedness or construction-history hypotheses.
-/

@[expose] public section

namespace SimpleGraph.SphericalMap

open scoped BigOperators

variable {n : ℕ} {M : SphericalMap n}

/-- Edge multiplicities of a walk, reduced modulo two. -/
noncomputable def walkEdgeCoeff {u v : Fin n} (p : M.graph.Walk u v)
    (e : M.graph.edgeSet) : ZMod 2 := by
  classical
  exact (p.edges.count e.val : ZMod 2)

@[simp] theorem walkEdgeCoeff_nil (u : Fin n) (e : M.graph.edgeSet) :
    walkEdgeCoeff (M := M) (.nil (u := u)) e = 0 := by
  simp [walkEdgeCoeff]

@[simp] theorem walkEdgeCoeff_cons {u v w : Fin n} (h : M.Adj u v)
    (p : M.graph.Walk v w) (e : M.graph.edgeSet) :
    walkEdgeCoeff (.cons h p) e =
      (if RotationSystem.edgeOfDart (⟨(u, v), h⟩ : M.Dart) = e then 1 else 0) +
        walkEdgeCoeff p e := by
  classical
  change ((s(u, v) :: p.edges).count e.val : ZMod 2) = _
  by_cases he : RotationSystem.edgeOfDart (⟨(u, v), h⟩ : M.Dart) = e
  · have hv : s(u, v) = e.val := congrArg Subtype.val he
    simp [hv, he, walkEdgeCoeff, add_comm]
  · have hv : s(u, v) ≠ e.val := fun hh => he (Subtype.ext hh)
    simp [hv, he, walkEdgeCoeff]

private theorem double_eq_zero (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]

/-- The incidence boundary of a walk is its pair of endpoints, modulo two. -/
theorem incidentSum_walkEdgeCoeff {u v : Fin n} (p : M.graph.Walk u v)
    (x : Fin n) :
    incidentSum M (walkEdgeCoeff p) x =
      (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  classical
  induction p with
  | nil => simp [incidentSum, edgeIncidence, double_eq_zero]
  | @cons u v w h p ih =>
    have hsingle :
        (∑ e : M.graph.edgeSet, if x ∈ e.val then
          (if RotationSystem.edgeOfDart (⟨(u, v), h⟩ : M.Dart) = e then
            (1 : ZMod 2) else 0) else 0) =
          (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
      rw [Finset.sum_eq_single (RotationSystem.edgeOfDart (⟨(u, v), h⟩ : M.Dart))]
      · simp only [mem_edgeOfDart_iff, ite_true]
        by_cases hu : x = u <;> by_cases hv : x = v <;> simp_all [h.ne, eq_comm]
      · intro e _ he
        simp [Ne.symm he]
      · simp
    have hsplit : incidentSum M (walkEdgeCoeff (.cons h p)) x =
        (∑ e : M.graph.edgeSet, if x ∈ e.val then
          (if RotationSystem.edgeOfDart (⟨(u, v), h⟩ : M.Dart) = e then
            (1 : ZMod 2) else 0) else 0) + incidentSum M (walkEdgeCoeff p) x := by
      unfold incidentSum edgeIncidence
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rw [walkEdgeCoeff_cons]
      split_ifs <;> simp
    rw [hsplit, hsingle, ih]
    have hh := double_eq_zero (if x = v then 1 else 0)
    simpa only [add_assoc, add_zero] using
      congrArg (fun z : ZMod 2 =>
        (if x = u then 1 else 0) + z + (if x = w then 1 else 0)) hh

/-- Every closed walk determines an even edge combination. -/
theorem walkEdgeCoeff_even {u : Fin n} (p : M.graph.Walk u u) :
    IsEven M (walkEdgeCoeff p) := by
  intro x
  rw [incidentSum_walkEdgeCoeff, double_eq_zero]

/-- A closed walk is a mod-two sum of face boundaries. -/
theorem walkEdgeCoeff_is_face_sum {u : Fin n} (p : M.graph.Walk u u) :
    ∃ c : M.Face → ZMod 2, ∀ e, walkEdgeCoeff p e = faceSum M c e :=
  even_is_face_sum M _ (walkEdgeCoeff_even p)

@[simp] theorem walkEdgeCoeff_append {u v w : Fin n}
    (p : M.graph.Walk u v) (q : M.graph.Walk v w) (e : M.graph.edgeSet) :
    walkEdgeCoeff (p.append q) e = walkEdgeCoeff p e + walkEdgeCoeff q e := by
  classical
  simp [walkEdgeCoeff, Walk.edges_append, List.count_append]

/-- An edge incident to an unvisited vertex has zero walk coefficient. -/
theorem walkEdgeCoeff_zero_of_not_mem_support {u v : Fin n}
    (p : M.graph.Walk u v) (x : Fin n) (hx : x ∉ p.support)
    (e : M.graph.edgeSet) (he : x ∈ e.val) : walkEdgeCoeff p e = 0 := by
  classical
  unfold walkEdgeCoeff
  suffices e.val ∉ p.edges by simp [List.count_eq_zero.mpr this]
  intro hm
  exact hx (Walk.mem_support_of_mem_edges hm he)

end SimpleGraph.SphericalMap

namespace SimpleGraph.SphericalMap

variable {n : ℕ} {M : SphericalMap n}

private theorem eq_of_sum_zero (a b : ZMod 2) (h : a + b = 0) : a = b := by
  have hb : b + b = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
  calc
    a = a + (b + b) := by rw [hb, add_zero]
    _ = (a + b) + b := (add_assoc _ _ _).symm
    _ = b := by rw [h, zero_add]

/-- The two face coefficients adjacent to a walk-unused edge agree. -/
theorem face_coeff_eq_of_walkEdgeCoeff_zero {u : Fin n}
    (p : M.graph.Walk u u) (c : M.Face → ZMod 2)
    (hc : ∀ e, walkEdgeCoeff p e = faceSum M c e) (d : M.Dart)
    (hd : walkEdgeCoeff p (RotationSystem.edgeOfDart d) = 0) :
    c (M.faceOf d) = c (M.faceOf d.symm) := by
  apply eq_of_sum_zero
  rw [← cycle_faceSum_edgeOfDart, ← hc, hd]

/-- All outgoing darts at an unvisited vertex have the same face coefficient. -/
theorem face_coeff_eq_at_unvisited_vertex {u : Fin n}
    (p : M.graph.Walk u u) (c : M.Face → ZMod 2)
    (hc : ∀ e, walkEdgeCoeff p e = faceSum M c e)
    {x : Fin n} (hx : x ∉ p.support) (d e : M.Dart)
    (hd : d.fst = x) (he : e.fst = x) :
    c (M.faceOf d) = c (M.faceOf e) := by
  have step (a : M.Dart) (ha : a.fst = x) :
      c (M.faceOf a) = c (M.faceOf (M.rotation.next a)) := by
    calc
      _ = c (M.faceOf a.symm) := face_coeff_eq_of_walkEdgeCoeff_zero p c hc a
        (walkEdgeCoeff_zero_of_not_mem_support p x hx _
          ((mem_edgeOfDart_iff a x).2 (Or.inl ha)))
      _ = _ := by simpa using congrArg c (M.rotation.face_of_face_next a.symm).symm
  obtain ⟨k, hk⟩ := M.rotation.cyclic d e (hd.trans he.symm)
  have hi : ∀ k, (((M.rotation.next : M.Dart → M.Dart)^[k]) d).fst = x ∧
      c (M.faceOf d) = c (M.faceOf (((M.rotation.next : M.Dart → M.Dart)^[k]) d)) := by
    intro k
    induction k with
    | zero => simp [hd]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(M.rotation.next_fst _).trans ih.1, ih.2.trans (step _ ih.1)⟩
  simpa [hk] using (hi k).2

/-- A walk avoiding a closed walk preserves its face coefficient. -/
theorem face_coeff_eq_along_disjoint_walk {u x y : Fin n}
    (p : M.graph.Walk u u) (c : M.Face → ZMod 2)
    (hc : ∀ e, walkEdgeCoeff p e = faceSum M c e)
    (q : M.graph.Walk x y) (hq : ∀ z ∈ q.support, z ∉ p.support)
    (d e : M.Dart) (hd : d.fst = x) (he : e.fst = y) :
    c (M.faceOf d) = c (M.faceOf e) := by
  induction q generalizing d with
  | nil =>
      exact face_coeff_eq_at_unvisited_vertex p c hc
        (hq _ (Walk.start_mem_support _)) d e hd he
  | @cons x y z h q ih =>
    let a : M.Dart := ⟨(x, y), h⟩
    have hx := hq x (Walk.start_mem_support _)
    have hq' : ∀ t ∈ q.support, t ∉ p.support := fun t ht =>
      hq t (by simp only [Walk.support_cons, List.mem_cons]; exact Or.inr ht)
    calc
      _ = c (M.faceOf a) := face_coeff_eq_at_unvisited_vertex p c hc hx d a hd rfl
      _ = c (M.faceOf a.symm) := face_coeff_eq_of_walkEdgeCoeff_zero p c hc a
        (walkEdgeCoeff_zero_of_not_mem_support p x hx _
          ((mem_edgeOfDart_iff a x).2 (Or.inl rfl)))
      _ = c (M.faceOf e) := ih hq' a.symm rfl he

/-- An odd edge between two even edges in the rotation separates their heads
for walks avoiding the closed walk. -/
theorem closed_walk_separates {u : Fin n} (p : M.graph.Walk u u)
    (d1 d2 d3 : M.Dart)
    (h12 : M.rotation.next d1 = d2) (h23 : M.rotation.next d2 = d3)
        (h2 : walkEdgeCoeff p (RotationSystem.edgeOfDart d2) = 1)
    (q : M.graph.Walk d1.snd d3.snd)
    (hq : ∀ z ∈ q.support, z ∉ p.support) : False := by
  obtain ⟨c, hc⟩ := walkEdgeCoeff_is_face_sum p
  have hface12 : c (M.faceOf d1.symm) = c (M.faceOf d2) := by
    simpa [← h12] using congrArg c (M.rotation.face_of_face_next d1.symm).symm
  have hface23 : c (M.faceOf d2.symm) = c (M.faceOf d3) := by
    simpa [← h23] using congrArg c (M.rotation.face_of_face_next d2.symm).symm
  have hright := face_coeff_eq_of_walkEdgeCoeff_zero p c hc d3
    (walkEdgeCoeff_zero_of_not_mem_support p d3.snd
      (hq _ (Walk.end_mem_support q)) _ ((mem_edgeOfDart_iff d3 _).2 (Or.inr rfl)))
  have hwalk := face_coeff_eq_along_disjoint_walk p c hc q hq d1.symm d3.symm rfl rfl
  have heq : c (M.faceOf d2) = c (M.faceOf d2.symm) :=
    hface12.symm.trans (hwalk.trans (hright.symm.trans hface23.symm))
  have hsum : c (M.faceOf d2) + c (M.faceOf d2.symm) = 1 := by
    rw [← cycle_faceSum_edgeOfDart, ← hc, h2]
  rw [← heq, ← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2,
    zero_mul] at hsum
  exact zero_ne_one hsum

/-- Walks through alternating neighbours must meet if both avoid the centre. -/
theorem alternating_walks_intersect
    {x v0 v1 v2 v3 : Fin n}
    (h0 : M.Adj x v0) (h1 : M.Adj x v1)
    (h2 : M.Adj x v2) (h3 : M.Adj x v3)
    (h02 : v0 ≠ v2)
    (h12 : M.rotation.next ⟨(x, v1), h1⟩ = ⟨(x, v2), h2⟩)
    (h23 : M.rotation.next ⟨(x, v2), h2⟩ = ⟨(x, v3), h3⟩)
    (p : M.graph.Walk v0 v2) (hp : x ∉ p.support)
    (q : M.graph.Walk v1 v3) (hq : x ∉ q.support) :
    ∃ z, z ∈ p.support ∧ z ∈ q.support := by
  classical
  by_contra hdis
  have hdis' : ∀ z ∈ q.support, z ∉ p.support := by
    intro z hz hpz
    exact hdis ⟨z, hpz, hz⟩
  let d0 : M.Dart := ⟨(x, v0), h0⟩
  let d2 : M.Dart := ⟨(x, v2), h2⟩
  let loop : M.graph.Walk x x := .cons h0 (p.append h2.symm.toWalk)
  have he02 : RotationSystem.edgeOfDart d0 ≠ RotationSystem.edgeOfDart d2 := by
    intro hh
    rcases (RotationSystem.edge_of_dart_eq_iff d0 d2).1 hh with hh | hh
    · exact h02 (congrArg (fun d : M.Dart => d.snd) hh)
    · exact h2.ne (congrArg (fun d : M.Dart => d.fst) hh)
  have hpzero := walkEdgeCoeff_zero_of_not_mem_support p x hp
    (RotationSystem.edgeOfDart d2) ((mem_edgeOfDart_iff d2 x).2 (Or.inl rfl))
  have hodd : walkEdgeCoeff loop (RotationSystem.edgeOfDart d2) = 1 := by
    simp only [loop, walkEdgeCoeff_cons, walkEdgeCoeff_append]
    change (if RotationSystem.edgeOfDart d0 = RotationSystem.edgeOfDart d2 then
      (1 : ZMod 2) else 0) + (walkEdgeCoeff p (RotationSystem.edgeOfDart d2) +
      ((if RotationSystem.edgeOfDart d2.symm = RotationSystem.edgeOfDart d2 then
        1 else 0) + 0)) = 1
    simp [he02, hpzero, RotationSystem.edge_of_dart_symm]
  apply closed_walk_separates loop ⟨(x, v1), h1⟩ d2 ⟨(x, v3), h3⟩ h12 h23 hodd q
  intro z hz
  simp only [loop, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
    Adj.toWalk, Walk.support_nil, List.not_mem_nil, or_false]
  rintro (rfl | hpz | rfl | rfl)
  · exact hq hz
  · exact hdis' z hz hpz
  · exact hdis' _ hz (Walk.end_mem_support p)
  · exact hq hz


end SimpleGraph.SphericalMap
