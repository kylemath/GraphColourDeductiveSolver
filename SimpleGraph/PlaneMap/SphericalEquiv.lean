/-
Copyright (c) 2026 Kyle Mathewson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Mathewson
-/
module

public import Mathlib.Combinatorics.SimpleGraph.PlaneMap
public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalDelete
public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalCompletion
public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.EulerSharp
public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SupportTransport
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Equivalence of Combinatorial Plane Maps, Homological Spherical Maps, and Planar Graphs

This file closes the specification triangle between:
1. Inductively generated combinatorial plane maps (`PlaneMap n`), built from `PlaneMap.vertex`
   by leaf attachment (`PlaneMap.grow`) and intra-face edge insertion (`PlaneMap.split`).
2. Algebraic/homological spherical maps (`SphericalMap n`, `RotationSystem.Fills`), where every
   even `ZMod 2` edge combination bounds a sum of face orbits.
3. Unembedded finite planar simple graphs (`SimpleGraph.IsPlanar`), defined by existence of a
   face-filling rotation system.

## Main Definitions and Results

* `SimpleGraph.Iso.mapDart`: dart equivalence `G₁.Dart ≃ G₂.Dart` induced by `G₁ ≃g G₂`.
* `SimpleGraph.RotationSystem.MapIso`: isomorphism of combinatorial maps commuting with `next`,
  with `refl`, `symm`, `trans`, and preservation of `RotationSystem.Fills`.
* `SimpleGraph.SphericalMap.exists_planeMap_mapIso` and
  `SimpleGraph.SphericalMap.connected_iff_exists_planeMap_mapIso`: every connected
  `SphericalMap n` is map-isomorphic to `SphericalMap.ofPlaneMap P` for an inductively
  generated `P : PlaneMap n`.
* `SimpleGraph.IsPlanar`: unembedded planarity predicate `∃ R : RotationSystem G, R.Fills`,
  closed under graph isomorphism (`IsPlanar.of_iso`, `IsPlanar.iff_of_iso`) and spanning
  subgraphs (`IsPlanar.mono`), characterized for connected graphs by `PlaneMap` isomorphism
  (`isPlanar_and_connected_iff_exists_planeMap_iso`).
* `SimpleGraph.IsPlanar.card_edgeFinset_le` and
  `SimpleGraph.IsPlanar.card_edgeFinset_le_of_cliqueFree_three`: Euler sparsity bounds
  `|E| ≤ 3|V| - 6` and (for triangle-free graphs) `|E| ≤ 2|V| - 4` for arbitrary planar graphs.
* `SimpleGraph.not_isPlanar_completeGraph_five` and `SimpleGraph.not_isPlanar_k33`: both
  Kuratowski obstructions `K₅` and `K₃,₃` are non-planar.
-/

@[expose] public section

namespace SimpleGraph

open scoped BigOperators
open PlaneMapConstruction

/-! ### Dart Equivalences and Combinatorial Map Isomorphisms -/

namespace Iso

variable {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}

/-- A graph isomorphism induces an equivalence on darts. -/
def mapDart (iso : G₁ ≃g G₂) : G₁.Dart ≃ G₂.Dart where
  toFun := iso.toHom.mapDart
  invFun := iso.symm.toHom.mapDart
  left_inv d := by
    apply Dart.ext
    ext <;> simp [Hom.mapDart]
  right_inv d := by
    apply Dart.ext
    ext <;> simp [Hom.mapDart]

@[simp]
theorem mapDart_fst (iso : G₁ ≃g G₂) (d : G₁.Dart) : (iso.mapDart d).fst = iso d.fst := rfl

@[simp]
theorem mapDart_snd (iso : G₁ ≃g G₂) (d : G₁.Dart) : (iso.mapDart d).snd = iso d.snd := rfl

@[simp]
theorem mapDart_symm_dart (iso : G₁ ≃g G₂) (d : G₁.Dart) :
    iso.mapDart d.symm = (iso.mapDart d).symm := by
  apply Dart.ext
  rfl

@[simp]
theorem symm_mapDart (iso : G₁ ≃g G₂) : iso.symm.mapDart = iso.mapDart.symm := rfl

@[simp]
theorem mapDart_refl (d : G₁.Dart) : (Iso.refl : G₁ ≃g G₁).mapDart d = d := by
  apply Dart.ext
  rfl

@[simp]
theorem mapDart_comp (iso₂ : G₂ ≃g G₃) (iso₁ : G₁ ≃g G₂) (d : G₁.Dart) :
    (iso₂.comp iso₁).mapDart d = iso₂.mapDart (iso₁.mapDart d) := by
  apply Dart.ext
  rfl

@[simp]
theorem mapEdgeSet_edgeOfDart (iso : G₁ ≃g G₂) (d : G₁.Dart) :
    iso.mapEdgeSet (RotationSystem.edgeOfDart d) = RotationSystem.edgeOfDart (iso.mapDart d) := by
  apply Subtype.ext
  rfl

end Iso

namespace RotationSystem

variable {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}

/-- A combinatorial map isomorphism between `(G₁, R₁)` and `(G₂, R₂)` is a graph isomorphism
`iso : G₁ ≃g G₂` commuting with the vertex rotation `next` on all darts. -/
structure MapIso (R₁ : RotationSystem G₁) (R₂ : RotationSystem G₂) where
  /-- The underlying graph isomorphism. -/
  iso : G₁ ≃g G₂
  /-- Commutation with the rotation successor on darts. -/
  map_next : ∀ d : G₁.Dart, R₂.next (iso.mapDart d) = iso.mapDart (R₁.next d)

namespace MapIso

/-- Reflexivity of combinatorial map isomorphism. -/
def refl (R : RotationSystem G₁) : R.MapIso R where
  iso := Iso.refl
  map_next d := by simp

/-- Symmetry of combinatorial map isomorphism. -/
def symm {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂} (φ : R₁.MapIso R₂) :
    R₂.MapIso R₁ where
  iso := φ.iso.symm
  map_next d := by
    apply φ.iso.mapDart.injective
    have h := φ.map_next (φ.iso.mapDart.symm d)
    rw [φ.iso.mapDart.apply_symm_apply] at h
    simpa only [Iso.symm_mapDart, Equiv.apply_symm_apply] using h.symm

/-- Transitivity of combinatorial map isomorphism. -/
def trans {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂} {R₃ : RotationSystem G₃}
    (φ₁ : R₁.MapIso R₂) (φ₂ : R₂.MapIso R₃) : R₁.MapIso R₃ where
  iso := φ₂.iso.comp φ₁.iso
  map_next d := by
    simp only [Iso.mapDart_comp]
    rw [φ₂.map_next, φ₁.map_next]

@[simp]
theorem map_faceNext {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂}
    (φ : R₁.MapIso R₂) (d : G₁.Dart) :
    R₂.faceNext (φ.iso.mapDart d) = φ.iso.mapDart (R₁.faceNext d) := by
  simp only [face_next_apply, ← Iso.mapDart_symm_dart, φ.map_next]

theorem map_faceRelation {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂}
    (φ : R₁.MapIso R₂) {d e : G₁.Dart} (h : R₁.FaceRelation d e) :
    R₂.FaceRelation (φ.iso.mapDart d) (φ.iso.mapDart e) := by
  refine FaceRelation.map φ.iso.mapDart (fun a => ?_) h
  rw [← φ.map_faceNext]
  exact .step _

/-- Map on faces induced by a `MapIso`. -/
def mapFace {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂}
    (φ : R₁.MapIso R₂) : R₁.Face → R₂.Face
  | .inl q => .inl (Quotient.map φ.iso.mapDart (fun _ _ => φ.map_faceRelation) q)
  | .inr h => .inr ⟨(), ⟨fun d => h.property.false (φ.iso.symm.mapDart d)⟩⟩

@[simp]
theorem mapFace_faceOf {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂}
    (φ : R₁.MapIso R₂) (d : G₁.Dart) :
    φ.mapFace (R₁.faceOf d) = R₂.faceOf (φ.iso.mapDart d) := rfl

theorem faceOf_eq_iff {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂}
    (φ : R₁.MapIso R₂) (d e : G₁.Dart) :
    R₂.faceOf (φ.iso.mapDart d) = R₂.faceOf (φ.iso.mapDart e) ↔ R₁.faceOf d = R₁.faceOf e := by
  constructor
  · intro h
    have h' := congrArg φ.symm.mapFace h
    simpa [MapIso.symm] using h'
  · intro h
    simpa only [mapFace_faceOf] using congrArg φ.mapFace h

/-- Pull back a rotation system along a graph isomorphism `iso : G₁ ≃g G₂`. -/
def pullback (iso : G₁ ≃g G₂) (R₂ : RotationSystem G₂) : RotationSystem G₁ where
  next := iso.mapDart.trans (R₂.next.trans iso.mapDart.symm)
  next_fst d := by
    change iso.symm (R₂.next (iso.mapDart d)).fst = d.fst
    rw [R₂.next_fst, Iso.mapDart_fst, RelIso.symm_apply_apply]
  cyclic d e h := by
    have hfst : (iso.mapDart d).fst = (iso.mapDart e).fst := by
      simp only [Iso.mapDart_fst, h]
    obtain ⟨k, hk⟩ := R₂.cyclic _ _ hfst
    refine ⟨k, iso.mapDart.injective ?_⟩
    have hc : Function.Semiconj iso.mapDart
        (iso.mapDart.trans (R₂.next.trans iso.mapDart.symm)) R₂.next := by
      intro a
      simp
    exact (hc.iterate_right k d).trans hk

/-- Pulling back a rotation system along `iso` yields a canonical `MapIso`. -/
def pullbackMapIso (iso : G₁ ≃g G₂) (R₂ : RotationSystem G₂) :
    (pullback iso R₂).MapIso R₂ where
  iso := iso
  map_next d := by
    change R₂.next (iso.mapDart d) =
      iso.mapDart (iso.mapDart.symm (R₂.next (iso.mapDart d)))
    exact (iso.mapDart.apply_symm_apply _).symm

/-- Incidence boundary commutes with edge-set transport along a graph isomorphism. -/
theorem edgeIncidence_comp_mapEdgeSet [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (iso : G₁ ≃g G₂) (φ : G₂.edgeSet → ZMod 2) (x : V₁) :
    edgeIncidence G₁ (fun e => φ (iso.mapEdgeSet e)) x = edgeIncidence G₂ φ (iso x) := by
  classical
  unfold edgeIncidence
  refine Fintype.sum_equiv iso.mapEdgeSet
    (fun e : G₁.edgeSet => if x ∈ e.val then φ (iso.mapEdgeSet e) else 0)
    (fun t : G₂.edgeSet => if iso x ∈ t.val then φ t else 0)
    fun e => ?_
  have hm : x ∈ e.val ↔ iso x ∈ (iso.mapEdgeSet e).val := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change x ∈ s(u, v) ↔ iso x ∈ s(iso u, iso v)
      simp [Sym2.mem_iff, iso.injective.eq_iff]
  by_cases hx : x ∈ e.val
  · rw [ite_eq_left hx, ite_eq_left (hm.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hm.mpr hx)]

/-- A `MapIso` preserves the homological face-filling property `Fills` (contravariant direction). -/
theorem fills_of_mapIso [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂} (φ : R₁.MapIso R₂)
    (h₂ : R₂.Fills) : R₁.Fills := by
  classical
  intro ψ hψ
  let ψ₂ : G₂.edgeSet → ZMod 2 := fun e => ψ (φ.iso.mapEdgeSet.symm e)
  have hψ₂ : ∀ y, edgeIncidence G₂ ψ₂ y = 0 := by
    intro y
    have h := edgeIncidence_comp_mapEdgeSet φ.iso.symm ψ y
    have h' : edgeIncidence G₂ ψ₂ y = edgeIncidence G₁ ψ (φ.iso.symm y) := by
      simpa [ψ₂, Iso.mapEdgeSet] using h
    exact h'.trans (hψ (φ.iso.symm y))
  obtain ⟨c₂, hc₂⟩ := h₂ ψ₂ hψ₂
  refine ⟨fun f => c₂ (φ.mapFace f), fun d => ?_⟩
  have h := hc₂ (φ.iso.mapDart d)
  dsimp only [ψ₂] at h
  rw [← Iso.mapEdgeSet_edgeOfDart, Equiv.symm_apply_apply] at h
  simpa only [mapFace_faceOf, Iso.mapDart_symm_dart] using h

/-- `RotationSystem.Fills` is invariant under `MapIso`. -/
theorem fills_iff [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂} (φ : R₁.MapIso R₂) :
    R₁.Fills ↔ R₂.Fills :=
  ⟨fun h₁ => φ.symm.fills_of_mapIso h₁, fun h₂ => φ.fills_of_mapIso h₂⟩

/-- Forward transport of `Fills` along a `MapIso`. -/
theorem fills [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂} (φ : R₁.MapIso R₂)
    (h₁ : R₁.Fills) : R₂.Fills :=
  (φ.fills_iff).mp h₁

/-- Transport a vertex corner across a `MapIso`. -/
def mapCorner {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂}
    (φ : R₁.MapIso R₂) (u : V₁) : R₁.Corner u → R₂.Corner (φ.iso u)
  | .before a ha => .before (φ.iso.mapDart a) (by simp [ha])
  | .isolated hiso => .isolated (fun w hw => by
      have hw' : G₂.Adj (φ.iso u) (φ.iso (φ.iso.symm w)) := by simpa using hw
      exact hiso (φ.iso.symm w) (φ.iso.map_adj_iff.mp hw'))

/-- `MapIso` lifts canonically across `PlaneMapConstruction.split`. -/
noncomputable def split {R₁ : RotationSystem G₁} {R₂ : RotationSystem G₂}
    (φ : R₁.MapIso R₂) (a b : G₁.Dart) (hab : a.fst ≠ b.fst) (hmiss : ¬ G₁.Adj a.fst b.fst)
    (hab₂ : (φ.iso.mapDart a).fst ≠ (φ.iso.mapDart b).fst := fun h =>
      hab (φ.iso.injective (by simpa using h)))
    (hmiss₂ : ¬ G₂.Adj (φ.iso.mapDart a).fst (φ.iso.mapDart b).fst := fun h =>
      hmiss (φ.iso.map_adj_iff.mp (by simpa using h))) :
    (PlaneMapConstruction.split R₁ a b hab hmiss).MapIso
      (PlaneMapConstruction.split R₂ (φ.iso.mapDart a) (φ.iso.mapDart b) hab₂ hmiss₂) where
  iso := {
    toEquiv := φ.iso.toEquiv
    map_rel_iff' := by
      intro x y
      simp only [RelIso.coe_fn_toEquiv]
      change (G₂.Adj (φ.iso x) (φ.iso y) ∨
          (φ.iso x = φ.iso a.fst ∧ φ.iso y = φ.iso b.fst) ∨
          (φ.iso x = φ.iso b.fst ∧ φ.iso y = φ.iso a.fst)) ↔
        (G₁.Adj x y ∨ (x = a.fst ∧ y = b.fst) ∨ (x = b.fst ∧ y = a.fst))
      simp [φ.iso.map_adj_iff, φ.iso.injective.eq_iff]
  }
  map_next d := by
    classical
    let isoS : splitGraph G₁ a.fst b.fst hab ≃g
        splitGraph G₂ (φ.iso.mapDart a).fst (φ.iso.mapDart b).fst hab₂ := {
      toEquiv := φ.iso.toEquiv
      map_rel_iff' := by
        intro x y
        simp only [RelIso.coe_fn_toEquiv]
        change (G₂.Adj (φ.iso x) (φ.iso y) ∨
            (φ.iso x = φ.iso a.fst ∧ φ.iso y = φ.iso b.fst) ∨
            (φ.iso x = φ.iso b.fst ∧ φ.iso y = φ.iso a.fst)) ↔
          (G₁.Adj x y ∨ (x = a.fst ∧ y = b.fst) ∨ (x = b.fst ∧ y = a.fst))
        simp [φ.iso.map_adj_iff, φ.iso.injective.eq_iff]
    }
    change (PlaneMapConstruction.split R₂ (φ.iso.mapDart a) (φ.iso.mapDart b) hab₂ hmiss₂).next
        (isoS.mapDart d) =
      isoS.mapDart ((PlaneMapConstruction.split R₁ a b hab hmiss).next d)
    have hcomm : ∀ x : G₁.Dart ⊕ Bool,
        isoS.mapDart (splitDartEquiv a.fst b.fst hab hmiss x) =
          splitDartEquiv (φ.iso.mapDart a).fst (φ.iso.mapDart b).fst hab₂ hmiss₂
            (Sum.map φ.iso.mapDart id x) := by
      intro x
      cases x with
      | inl d₀ => apply Dart.ext; rfl
      | inr t => cases t <;> (apply Dart.ext; rfl)
    obtain ⟨x, rfl⟩ := (splitDartEquiv a.fst b.fst hab hmiss).surjective d
    rw [hcomm x, split_next_apply, split_next_apply, hcomm]
    congr 1
    cases x with
    | inl d₀ =>
      simp only [Sum.map_inl, split_next_old]
      have ha_iff : R₂.next (φ.iso.mapDart d₀) = φ.iso.mapDart a ↔ R₁.next d₀ = a := by
        rw [φ.map_next, φ.iso.mapDart.injective.eq_iff]
      have hb_iff : R₂.next (φ.iso.mapDart d₀) = φ.iso.mapDart b ↔ R₁.next d₀ = b := by
        rw [φ.map_next, φ.iso.mapDart.injective.eq_iff]
      rw [if_congr ha_iff rfl rfl, if_congr hb_iff rfl rfl]
      split_ifs <;> simp [φ.map_next]
    | inr t =>
      cases t
      · simp [split_next_out R₁ a b hab, split_next_out R₂ _ _ hab₂]
      · simp [split_next_back]

/-- `MapIso` lifts canonically across `PlaneMapConstruction.grow`. -/
noncomputable def grow {n : ℕ} {H₁ H₂ : SimpleGraph (Fin n)}
    {R₁ : RotationSystem H₁} {R₂ : RotationSystem H₂}
    (φ : R₁.MapIso R₂) (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (u : Fin n) (c : R₁.Corner u) :
    (PlaneMapConstruction.grow u R₁ hconn₁ c).MapIso
      (PlaneMapConstruction.grow (φ.iso u) R₂ hconn₂ (φ.mapCorner u c)) := by
  classical
  let eFin : Fin (n + 1) ≃ Fin (n + 1) := {
    toFun := Fin.lastCases (Fin.last n) (fun v => (φ.iso v).castSucc)
    invFun := Fin.lastCases (Fin.last n) (fun v => (φ.iso.symm v).castSucc)
    left_inv := Fin.lastCases (by simp) (fun v => by simp)
    right_inv := Fin.lastCases (by simp) (fun v => by simp)
  }
  let isoG : growGraph H₁ u ≃g growGraph H₂ (φ.iso u) := {
    toEquiv := eFin
    map_rel_iff' := by
      intro x y
      refine Fin.lastCases ?_ (fun vx => ?_) x <;> refine Fin.lastCases ?_ (fun vy => ?_) y
      · simp [eFin, growGraph]
      · simp only [eFin, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [adj_comm, grow_graph_adj_last, adj_comm, grow_graph_adj_last]
        exact φ.iso.injective.eq_iff
      · simp only [eFin, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [grow_graph_adj_last, grow_graph_adj_last]
        exact φ.iso.injective.eq_iff
      · simp only [eFin, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
        rw [grow_graph_adj_cast, grow_graph_adj_cast]
        exact φ.iso.map_adj_iff
  }
  refine ⟨isoG, fun d => ?_⟩
  have hcomm : ∀ x : H₁.Dart ⊕ Bool,
      isoG.mapDart (growDartEquiv u x) =
        growDartEquiv (φ.iso u) (Sum.map φ.iso.mapDart id x) := by
    intro x
    cases x with
    | inl d₀ =>
      apply Dart.ext
      ext <;> simp [isoG, eFin, growDart, growOld]
    | inr t =>
      cases t <;> {
        apply Dart.ext
        ext <;> simp [isoG, eFin, growDart, growOut, growBack]
      }
  cases c with
  | before a ha =>
    dsimp only [PlaneMapConstruction.grow, mapCorner]
    obtain ⟨x, rfl⟩ := (growDartEquiv (H := H₁) u).surjective d
    rw [hcomm x, grow_before_next_apply, grow_before_next_apply, hcomm]
    congr 1
    cases x with
    | inl d₀ =>
      simp only [Sum.map_inl, grow_before_next_old]
      have ha_iff : R₂.next (φ.iso.mapDart d₀) = φ.iso.mapDart a ↔ R₁.next d₀ = a := by
        rw [φ.map_next, φ.iso.mapDart.injective.eq_iff]
      rw [if_congr ha_iff rfl rfl]
      split_ifs <;> simp [φ.map_next]
    | inr t =>
      cases t <;> simp
  | isolated hiso =>
    dsimp only [PlaneMapConstruction.grow, mapCorner, growIsolated]
    rfl

end MapIso
end RotationSystem

namespace SphericalMap

/-- Combinatorial map isomorphism between two `SphericalMap`s. -/
abbrev MapIso {n m : ℕ} (M₁ : SphericalMap n) (M₂ : SphericalMap m) :=
  M₁.rotation.MapIso M₂.rotation

/-- `SphericalMap.ofEquiv` comes equipped with a canonical `MapIso` from the source rotation. -/
def ofEquivMapIso {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) (e : V ≃ Fin n) (R : RotationSystem G) (hFills : R.Fills) :
    R.MapIso (ofEquiv G e R hFills).rotation where
  iso := equivGraphIso G e
  map_next d := by
    apply (equivDartEquiv G e).injective
    have h1 : equivDartEquiv G e ((equivGraphIso G e).mapDart d) = d := by
      apply Dart.ext; simp [equivDartEquiv, equivGraphIso]
    have h2 : equivDartEquiv G e ((equivGraphIso G e).mapDart (R.next d)) = R.next d := by
      apply Dart.ext; simp [equivDartEquiv, equivGraphIso]
    change equivDartEquiv G e
      ((equivDartEquiv G e).symm (R.next (equivDartEquiv G e ((equivGraphIso G e).mapDart d)))) =
      equivDartEquiv G e ((equivGraphIso G e).mapDart (R.next d))
    rw [Equiv.apply_symm_apply, h1]
    exact h2.symm

/-! ### Restricting a Spherical Map When `Fin.last m` Is Isolated -/

section DropLastIsolated

variable {m : ℕ} (N : SphericalMap (m + 1)) (hiso : ∀ w, ¬ N.Adj w (Fin.last m))

/-- Dart equivalence when `Fin.last m` has no incident edges. -/
def dropLastDartEquiv : (N.graph.comap Fin.castSucc).Dart ≃ N.Dart where
  toFun d := ⟨(d.fst.castSucc, d.snd.castSucc), d.adj⟩
  invFun d :=
    have hfst : d.fst ≠ Fin.last m := fun h => hiso d.snd (h ▸ d.adj).symm
    have hsnd : d.snd ≠ Fin.last m := fun h => hiso d.fst (h ▸ d.adj)
    ⟨(d.fst.castPred hfst, d.snd.castPred hsnd), by
      change N.Adj (d.fst.castPred hfst).castSucc (d.snd.castPred hsnd).castSucc
      simp only [Fin.castSucc_castPred]
      exact d.adj⟩
  left_inv d := by apply Dart.ext; simp
  right_inv d := by apply Dart.ext; simp

/-- Edge-set equivalence when `Fin.last m` has no incident edges. -/
def dropLastEdgeEquiv : (N.graph.comap Fin.castSucc).edgeSet ≃ N.graph.edgeSet where
  toFun e := ⟨Sym2.map Fin.castSucc e.val, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact he⟩
  invFun e := ⟨Sym2.map (fun x => if hx : x ≠ Fin.last m then x.castPred hx else ⟨0, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ≠ Fin.last m := fun h => hiso v (h ▸ he).symm
        exact Nat.pos_of_ne_zero (fun hm => by subst hm; exact hu (Fin.eq_zero u))⟩) e.val, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ≠ Fin.last m := fun h => hiso v (h ▸ he).symm
      have hv : v ≠ Fin.last m := fun h => hiso u (h ▸ he)
      change N.Adj _ _
      simpa [hu, hv] using he⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ u v =>
      change Sym2.map _ (Sym2.map Fin.castSucc s(u, v)) = s(u, v)
      simp [Fin.castSucc_ne_last]
  right_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ≠ Fin.last m := fun h => hiso v (h ▸ he).symm
      have hv : v ≠ Fin.last m := fun h => hiso u (h ▸ he)
      change Sym2.map Fin.castSucc (Sym2.map _ s(u, v)) = s(u, v)
      simp [hu, hv]

/-- Rotation system restricted to `Fin m` when `Fin.last m` is isolated. -/
def dropLastRotation : RotationSystem (N.graph.comap Fin.castSucc) where
  next := (dropLastDartEquiv N hiso).trans
    (N.rotation.next.trans (dropLastDartEquiv N hiso).symm)
  next_fst d := by
    apply Fin.castSucc_injective m
    have h : ((dropLastDartEquiv N hiso)
        ((dropLastDartEquiv N hiso).symm
          (N.rotation.next (dropLastDartEquiv N hiso d)))).fst =
        (N.rotation.next (dropLastDartEquiv N hiso d)).fst := by
      rw [Equiv.apply_symm_apply]
    exact h.trans (N.rotation.next_fst _)
  cyclic d e h := by
    have hfst : (dropLastDartEquiv N hiso d).fst = (dropLastDartEquiv N hiso e).fst :=
      congrArg Fin.castSucc h
    obtain ⟨k, hk⟩ := N.rotation.cyclic _ _ hfst
    refine ⟨k, (dropLastDartEquiv N hiso).injective ?_⟩
    have hc : Function.Semiconj (dropLastDartEquiv N hiso)
        ((dropLastDartEquiv N hiso).trans
          (N.rotation.next.trans (dropLastDartEquiv N hiso).symm))
        N.rotation.next := by intro a; simp
    exact (hc.iterate_right k d).trans hk

/-- Face map from `dropLastRotation` to `N.Face`. -/
def dropLastFaceMap : (dropLastRotation N hiso).Face → N.Face
  | .inl q => .inl (Quotient.map (dropLastDartEquiv N hiso) (by
      intro d e h
      refine RotationSystem.FaceRelation.map _ (fun a => ?_) h
      have hfn : dropLastDartEquiv N hiso ((dropLastRotation N hiso).faceNext a) =
          N.rotation.faceNext (dropLastDartEquiv N hiso a) := by
        change dropLastDartEquiv N hiso
            ((dropLastDartEquiv N hiso).symm
              (N.rotation.next (dropLastDartEquiv N hiso a.symm))) =
          N.rotation.next (dropLastDartEquiv N hiso a).symm
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hfn]
      exact .step _) q)
  | .inr h => .inr ⟨(), ⟨fun d => h.property.false ((dropLastDartEquiv N hiso).symm d)⟩⟩

/-- Delete an isolated `Fin.last m` vertex from `N : SphericalMap (m + 1)`. -/
noncomputable def dropLastIsolated : SphericalMap m where
  graph := N.graph.comap Fin.castSucc
  rotation := dropLastRotation N hiso
  fills := by
    classical
    intro φ hφ
    let ψ : N.graph.edgeSet → ZMod 2 := fun e => φ ((dropLastEdgeEquiv N hiso).symm e)
    have hψ : ∀ x : Fin (m + 1), edgeIncidence N.graph ψ x = 0 := by
      refine Fin.lastCases ?_ (fun v => ?_)
      · apply incidence_zero_outside_support N ψ (Fin.last m)
        rintro ⟨w, hw⟩
        exact hiso w hw.symm
      · have hinc : edgeIncidence N.graph ψ v.castSucc =
            edgeIncidence (N.graph.comap Fin.castSucc) φ v := by
          unfold edgeIncidence
          refine Fintype.sum_equiv (dropLastEdgeEquiv N hiso).symm
            (fun e : N.graph.edgeSet => if v.castSucc ∈ e.val then ψ e else 0)
            (fun t : (N.graph.comap Fin.castSucc).edgeSet => if v ∈ t.val then φ t else 0)
            fun e => ?_
          have hm : v.castSucc ∈ e.val ↔ v ∈ ((dropLastEdgeEquiv N hiso).symm e).val := by
            obtain ⟨t, rfl⟩ := (dropLastEdgeEquiv N hiso).surjective e
            rw [Equiv.symm_apply_apply]
            rcases t with ⟨t, ht⟩
            induction t using Sym2.ind with
            | _ a b =>
              change v.castSucc ∈ s(a.castSucc, b.castSucc) ↔ v ∈ s(a, b)
              simp [Sym2.mem_iff, (Fin.castSucc_injective m).eq_iff]
          by_cases hv : v.castSucc ∈ e.val
          · rw [ite_eq_left hv, ite_eq_left (hm.mp hv)]
          · rw [ite_eq_right hv, ite_eq_right (mt hm.mpr hv)]
        exact hinc.trans (hφ v)
    obtain ⟨c, hc⟩ := N.fills ψ hψ
    refine ⟨fun f => c (dropLastFaceMap N hiso f), fun d => ?_⟩
    have h := hc (dropLastDartEquiv N hiso d)
    have hedge : (dropLastEdgeEquiv N hiso).symm
        (RotationSystem.edgeOfDart (dropLastDartEquiv N hiso d)) =
        RotationSystem.edgeOfDart d := by
      apply (dropLastEdgeEquiv N hiso).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      rfl
    dsimp only [ψ] at h
    rw [hedge] at h
    exact h

theorem dropLastIsolated_card_edges :
    (dropLastIsolated N hiso).graph.edgeFinset.card = N.graph.edgeFinset.card := by
  classical
  have h := Fintype.card_congr (dropLastDartEquiv N hiso)
  change Fintype.card (dropLastIsolated N hiso).Dart = Fintype.card N.Dart at h
  rw [card_dart_eq_twice_card_edges, card_dart_eq_twice_card_edges] at h
  omega

end DropLastIsolated

/-! ### Surgical Reversal of `split` and `grow` for Converse Completeness -/

section SurgicalReversal

/-- Explicit formula for `RotationSystem.eraseNext` on every surviving dart. -/
theorem eraseNext_of_kept {n : ℕ} {G : SimpleGraph (Fin n)} (R : RotationSystem G)
    (d z : G.Dart) (hzd : z ≠ d) (hzs : z ≠ d.symm) :
    R.eraseNext d z =
      if R.next z = d then R.next d
      else if R.next z = d.symm then R.next d.symm
      else R.next z := by
  have ep_apply : ∀ w : G.Dart, w ≠ d →
      R.next.erasePoint d w = if R.next w = d then R.next d else R.next w := by
    intro w hwd
    have hne : R.next w ≠ R.next d := R.next.injective.ne hwd
    unfold Equiv.Perm.erasePoint
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> grind
  have hds_ne_d : d.symm ≠ d := d.symm_ne
  have hnext_ds_ne_d : R.next d.symm ≠ d := by
    intro hh
    have hfst := congrArg (fun x : G.Dart => x.fst) hh
    rw [R.next_fst] at hfst
    exact d.snd_ne_fst hfst
  have hep_ds : R.next.erasePoint d d.symm = R.next d.symm := by
    rw [ep_apply d.symm hds_ne_d, ite_eq_right hnext_ds_ne_d]
  have step2 : ∀ y : G.Dart,
      (R.next.erasePoint d).erasePoint d.symm z =
        @Equiv.swap G.Dart (Classical.decEq _) d.symm (R.next.erasePoint d d.symm)
          (R.next.erasePoint d z) := fun _ => rfl
  change (R.next.erasePoint d).erasePoint d.symm z = _
  rw [step2 d, hep_ds, ep_apply z hzd]
  simp only [Equiv.swap_apply_def]
  have hy1 : R.next d ≠ d.symm := by
    intro hh
    have hfst := congrArg (fun x : G.Dart => x.fst) hh
    rw [R.next_fst] at hfst
    exact d.fst_ne_snd hfst
  have hy2 : R.next d ≠ R.next d.symm := by
    intro hh
    have hfst := congrArg (fun x : G.Dart => x.fst) hh
    rw [R.next_fst, R.next_fst] at hfst
    exact d.fst_ne_snd hfst
  have hne2 : R.next z ≠ R.next d.symm := R.next.injective.ne hzs
  split_ifs <;> grind

theorem eraseGraph_eq_deleteEdges {n : ℕ} {G : SimpleGraph (Fin n)} (d : G.Dart) :
    RotationSystem.eraseGraph d = G.deleteEdges {d.edge} := by
  ext x y
  simp [RotationSystem.eraseGraph, deleteEdges_adj, Dart.edge]

theorem eraseEdge_connected_of_not_isBridge {n : ℕ} (M : SphericalMap n)
    (hconn : M.graph.Connected) (d : M.Dart) (hnb : ¬ M.graph.IsBridge d.edge) :
    (M.eraseEdge d).graph.Connected := by
  change (RotationSystem.eraseGraph d).Connected
  rw [eraseGraph_eq_deleteEdges]
  exact hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb

theorem eraseEdge_card_edges_lt {n : ℕ} (M : SphericalMap n) (d : M.Dart) :
    (M.eraseEdge d).graph.edgeFinset.card < M.graph.edgeFinset.card := by
  classical
  have hh := Fintype.card_congr (RotationSystem.eraseEdgeTotalEquiv d)
  simp only [Fintype.card_sum, Fintype.card_unit, ← edgeFinset_card] at hh
  change (M.eraseEdge d).graph.edgeFinset.card + 1 = M.graph.edgeFinset.card at hh
  omega

/-- The two orientations of a non-bridge edge lie on distinct faces of a `SphericalMap`. -/
theorem faceOf_ne_symm_of_not_isBridge {n : ℕ} (M : SphericalMap n) (d : M.Dart)
    (hnb : ¬ M.graph.IsBridge d.edge) :
    M.faceOf d ≠ M.faceOf d.symm := by
  classical
  have hreach : (M.graph.deleteEdges {d.edge}).Reachable d.fst d.snd := by
    rw [Dart.edge] at hnb ⊢
    exact not_not.mp (mt isBridge_iff.mpr hnb)
  obtain ⟨q⟩ := hreach
  let qG : M.graph.Walk d.fst d.snd := q.mapLe (M.graph.deleteEdges_le _)
  have hnotmem : (RotationSystem.edgeOfDart d).val ∉ qG.edges := by
    rw [Walk.edges_mapLe_eq_edges]
    intro hm
    have he := q.edges_subset_edgeSet hm
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he
    exact he.2 rfl
  have hzero : walkEdgeCoeff (M := M) qG.reverse (RotationSystem.edgeOfDart d) = 0 := by
    change ((qG.reverse.edges.count (RotationSystem.edgeOfDart d).val : ℕ) : ZMod 2) = 0
    rw [Walk.edges_reverse, List.count_reverse, List.count_eq_zero.mpr hnotmem]
    rfl
  let loop : M.graph.Walk d.fst d.fst := .cons d.adj qG.reverse
  have hodd : walkEdgeCoeff (M := M) loop (RotationSystem.edgeOfDart d) = 1 := by
    simp [loop, walkEdgeCoeff_cons, hzero]
  obtain ⟨c, hc⟩ := walkEdgeCoeff_is_face_sum (M := M) loop
  have hsum : (1 : ZMod 2) = c (M.faceOf d) + c (M.faceOf d.symm) := by
    rw [← hodd, hc, M.cycle_faceSum_edgeOfDart]
  intro hsame
  rw [hsame, ← two_mul, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul] at hsum
  exact one_ne_zero hsum

theorem next_ne_self_of_not_isBridge {n : ℕ} (M : SphericalMap n) (d : M.Dart)
    (hnb : ¬ M.graph.IsBridge d.edge) :
    M.rotation.next d ≠ d := by
  classical
  intro hfix
  have hdeg := M.rotation.degree_le_one_of_next_fixed d hfix
  have hreach : (M.graph.deleteEdges {d.edge}).Reachable d.fst d.snd := by
    rw [Dart.edge] at hnb ⊢
    exact not_not.mp (mt isBridge_iff.mpr hnb)
  obtain ⟨q⟩ := hreach
  have hadj := q.adj_snd (Walk.not_nil_of_ne d.fst_ne_snd)
  let w := q.snd
  change (M.graph.deleteEdges {d.edge}).Adj d.fst w at hadj
  rw [deleteEdges_adj, Set.mem_singleton_iff, Dart.edge] at hadj
  have hwsnd : w ≠ d.snd := fun hw => hadj.2 (hw ▸ rfl)
  have hsub : ({w, d.snd} : Finset (Fin n)) ⊆ M.graph.neighborFinset d.fst := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact hadj.1
    · exact d.adj
  have hcard : 2 ≤ M.graph.degree d.fst := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_pair hwsnd).symm.le.trans (Finset.card_le_card hsub)
  omega

/-- Reversing `eraseEdge` on a non-bridge dart `d` via `PlaneMapConstruction.split`. -/
theorem exists_split_of_not_isBridge {n : ℕ} (M : SphericalMap n) (d : M.Dart)
    (hnb : ¬ M.graph.IsBridge d.edge) :
    ∃ (a' b' : (M.eraseEdge d).Dart) (hab : a'.fst ≠ b'.fst)
      (hmiss : ¬ (M.eraseEdge d).Adj a'.fst b'.fst),
      (M.eraseEdge d).faceOf a' = (M.eraseEdge d).faceOf b' ∧
      Nonempty ((PlaneMapConstruction.split (M.eraseEdge d).rotation a' b' hab hmiss).MapIso
        M.rotation) := by
  classical
  have ha_ne1 : M.rotation.next d ≠ d := next_ne_self_of_not_isBridge M d hnb
  have ha_ne2 : M.rotation.next d ≠ d.symm := by
    intro hh
    exact d.fst_ne_snd ((M.rotation.next_fst d).symm.trans (congrArg (fun x : M.Dart => x.fst) hh))
  have hnb_symm : ¬ M.graph.IsBridge d.symm.edge := by simpa [Dart.edge_symm] using hnb
  have hb_ne1 : M.rotation.next d.symm ≠ d := by
    intro hh
    exact d.snd_ne_fst
      ((M.rotation.next_fst d.symm).symm.trans (congrArg (fun x : M.Dart => x.fst) hh))
  have hb_ne2 : M.rotation.next d.symm ≠ d.symm := next_ne_self_of_not_isBridge M d.symm hnb_symm
  let a' : (M.eraseEdge d).Dart :=
    (RotationSystem.eraseDartEquiv d).symm ⟨M.rotation.next d, ha_ne1, ha_ne2⟩
  let b' : (M.eraseEdge d).Dart :=
    (RotationSystem.eraseDartEquiv d).symm ⟨M.rotation.next d.symm, hb_ne1, hb_ne2⟩
  have ha_erase : RotationSystem.eraseDart d a' = M.rotation.next d := rfl
  have hb_erase : RotationSystem.eraseDart d b' = M.rotation.next d.symm := rfl
  have ha_fst : a'.fst = d.fst := M.rotation.next_fst d
  have hb_fst : b'.fst = d.snd := M.rotation.next_fst d.symm
  have hab : a'.fst ≠ b'.fst := by rw [ha_fst, hb_fst]; exact d.fst_ne_snd
  have hmiss : ¬ (M.eraseEdge d).Adj a'.fst b'.fst := by
    rw [ha_fst, hb_fst]
    intro h
    exact h.2 rfl
  -- Prove `a'` and `b'` lie on the same face of `M.eraseEdge d`
  have hface_ne : M.faceOf d ≠ M.faceOf d.symm := faceOf_ne_symm_of_not_isBridge M d hnb
  let p := M.rotation.facePeriod d
  have hp_pos : 0 < p := M.rotation.face_period_pos d
  have hp_ne1 : p ≠ 1 := by
    intro hp1
    have hper : (⇑M.rotation.faceNext)^[p] d = d := Function.iterate_minimalPeriod
    rw [hp1, Function.iterate_one] at hper
    exact d.snd_ne_fst ((M.rotation.face_next_fst d).symm.trans
      (congrArg (fun x : M.Dart => x.fst) hper))
  have hp2 : 2 ≤ p := by omega
  have h_orbit_ne_d : ∀ k, 1 ≤ k → k < p → (⇑M.rotation.faceNext)^[k] d ≠ d := by
    intro k hk1 hkp heq
    have h0 : (⇑M.rotation.faceNext)^[k] d = (⇑M.rotation.faceNext)^[0] d := heq
    have hk0 : k = 0 := Function.iterate_injOn_Iio_minimalPeriod hkp hp_pos h0
    omega
  have h_orbit_ne_symm : ∀ k, (⇑M.rotation.faceNext)^[k] d ≠ d.symm := by
    intro k heq
    apply hface_ne
    have hf := M.rotation.face_of_iterate d k
    rw [heq] at hf
    exact hf.symm
  have h_chain : ∀ j, j ≤ p - 2 →
      RotationSystem.eraseDart d (((⇑(M.rotation.eraseRotation d).faceNext)^[j]) b') =
        (⇑M.rotation.faceNext)^[j + 1] d := by
    intro j hj
    induction j with
    | zero => exact hb_erase
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      let z' : (RotationSystem.eraseGraph d).Dart :=
        ((⇑(M.rotation.eraseRotation d).faceNext)^[j]) b'
      have ihj : RotationSystem.eraseDart d z' = (⇑M.rotation.faceNext)^[j + 1] d :=
        ih (by omega)
      have hstep_er : RotationSystem.eraseDart d ((M.rotation.eraseRotation d).faceNext z') =
          M.rotation.eraseNext d (RotationSystem.eraseDart d z').symm := by
        change RotationSystem.eraseDart d ((M.rotation.eraseRotation d).next z'.symm) = _
        rw [RotationSystem.eraseRotation_next, RotationSystem.eraseDart_symm]
      change RotationSystem.eraseDart d ((M.rotation.eraseRotation d).faceNext z') = _
      rw [hstep_er]
      have hzd : (RotationSystem.eraseDart d z').symm ≠ d := by
        intro hh
        have hh' := congrArg Dart.symm hh
        rw [Dart.symm_symm, ihj] at hh'
        exact h_orbit_ne_symm (j + 1) hh'
      have hzs : (RotationSystem.eraseDart d z').symm ≠ d.symm := by
        intro hh
        have hh' := congrArg Dart.symm hh
        rw [Dart.symm_symm, Dart.symm_symm, ihj] at hh'
        exact h_orbit_ne_d (j + 1) (by omega) (by omega) hh'
      rw [eraseNext_of_kept M.rotation d _ hzd hzs]
      have hnext_eq : M.rotation.next (RotationSystem.eraseDart d z').symm =
          (⇑M.rotation.faceNext)^[j + 2] d := by
        rw [ihj]
        exact (Function.iterate_succ_apply' (⇑M.rotation.faceNext) (j + 1) d).symm
      rw [hnext_eq, ite_eq_right (h_orbit_ne_d (j + 2) (by omega) (by omega)),
        ite_eq_right (h_orbit_ne_symm (j + 2))]
  have h_last : ((⇑(M.eraseEdge d).rotation.faceNext)^[p - 1]) b' = a' := by
    change ((⇑(M.rotation.eraseRotation d).faceNext)^[p - 1]) b' = a'
    have hp_split : p - 1 = (p - 2) + 1 := by omega
    rw [hp_split, Function.iterate_succ_apply']
    let z' : (RotationSystem.eraseGraph d).Dart :=
      ((⇑(M.rotation.eraseRotation d).faceNext)^[p - 2]) b'
    have hz_eq : RotationSystem.eraseDart d z' = (⇑M.rotation.faceNext)^[p - 1] d := by
      have hc := h_chain (p - 2) le_rfl
      rwa [show p - 2 + 1 = p - 1 by omega] at hc
    apply (RotationSystem.eraseDartEquiv d).injective
    apply Subtype.ext
    have hstep_er : RotationSystem.eraseDart d ((M.rotation.eraseRotation d).faceNext z') =
        M.rotation.eraseNext d (RotationSystem.eraseDart d z').symm := by
      change RotationSystem.eraseDart d ((M.rotation.eraseRotation d).next z'.symm) = _
      rw [RotationSystem.eraseRotation_next, RotationSystem.eraseDart_symm]
    change RotationSystem.eraseDart d ((M.rotation.eraseRotation d).faceNext z') =
      RotationSystem.eraseDart d a'
    rw [hstep_er, ha_erase]
    have hzd : (RotationSystem.eraseDart d z').symm ≠ d := by
      intro hh
      have hh' := congrArg Dart.symm hh
      rw [Dart.symm_symm, hz_eq] at hh'
      exact h_orbit_ne_symm (p - 1) hh'
    have hzs : (RotationSystem.eraseDart d z').symm ≠ d.symm := by
      intro hh
      have hh' := congrArg Dart.symm hh
      rw [Dart.symm_symm, Dart.symm_symm, hz_eq] at hh'
      exact h_orbit_ne_d (p - 1) (by omega) (by omega) hh'
    rw [eraseNext_of_kept M.rotation d _ hzd hzs]
    have hnext_d : M.rotation.next (RotationSystem.eraseDart d z').symm = d := by
      rw [hz_eq]
      have hs := (Function.iterate_succ_apply' (⇑M.rotation.faceNext) (p - 1) d).symm
      rw [show (p - 1).succ = p by omega] at hs
      exact hs.trans Function.iterate_minimalPeriod
    rw [hnext_d, ite_eq_left rfl]
  have hface_same : (M.eraseEdge d).faceOf a' = (M.eraseEdge d).faceOf b' := by
    rw [← h_last]
    exact (M.eraseEdge d).rotation.face_of_iterate b' (p - 1)
  -- Construct the exact `MapIso` from `split` back to `M.rotation`
  let isoG : splitGraph (M.eraseEdge d).graph a'.fst b'.fst hab ≃g M.graph := {
    toEquiv := Equiv.refl (Fin n)
    map_rel_iff' := by
      intro x y
      simp only [Equiv.refl_apply]
      change M.Adj x y ↔
        ((M.Adj x y ∧ s(x, y) ≠ d.edge) ∨ (x = a'.fst ∧ y = b'.fst) ∨ (x = b'.fst ∧ y = a'.fst))
      rw [ha_fst, hb_fst]
      constructor
      · intro hxy
        by_cases he : s(x, y) = d.edge
        · rw [Dart.edge, Sym2.eq_iff] at he
          exact Or.inr he
        · exact Or.inl ⟨hxy, he⟩
      · rintro (⟨hxy, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hxy
        · exact d.adj
        · exact d.adj.symm
  }
  refine ⟨a', b', hab, hmiss, hface_same, ⟨⟨isoG, fun w => ?_⟩⟩⟩
  have hmap_old : ∀ z' : (M.eraseEdge d).Dart,
      isoG.mapDart (splitDart a'.fst b'.fst hab (.inl z')) = RotationSystem.eraseDart d z' := by
    intro z'; apply Dart.ext; rfl
  have hmap_out : isoG.mapDart (splitDart a'.fst b'.fst hab (.inr false)) = d := by
    apply Dart.ext; exact Prod.ext ha_fst hb_fst
  have hmap_back : isoG.mapDart (splitDart a'.fst b'.fst hab (.inr true)) = d.symm := by
    apply Dart.ext; exact Prod.ext hb_fst ha_fst
  obtain ⟨x, rfl⟩ := (splitDartEquiv a'.fst b'.fst hab hmiss).surjective w
  rw [split_next_apply]
  cases x with
  | inl z' =>
    have hzd : RotationSystem.eraseDart d z' ≠ d := ((RotationSystem.eraseDartEquiv d) z').property.1
    have hzs : RotationSystem.eraseDart d z' ≠ d.symm :=
      ((RotationSystem.eraseDartEquiv d) z').property.2
    have herase_inj : ∀ u₁ u₂ : (M.eraseEdge d).Dart,
        u₁ = u₂ ↔ RotationSystem.eraseDart d u₁ = RotationSystem.eraseDart d u₂ := by
      intro u₁ u₂
      exact ⟨congrArg _, fun h => Dart.ext _ _
        ((Dart.ext_iff (RotationSystem.eraseDart d u₁) (RotationSystem.eraseDart d u₂)).mp h)⟩
    simp only [split_next_old]
    have hnext_er : RotationSystem.eraseDart d ((M.eraseEdge d).rotation.next z') =
        if M.rotation.next (RotationSystem.eraseDart d z') = d then M.rotation.next d
        else if M.rotation.next (RotationSystem.eraseDart d z') = d.symm then M.rotation.next d.symm
        else M.rotation.next (RotationSystem.eraseDart d z') := by
      exact (RotationSystem.eraseRotation_next M.rotation d z').trans
        (eraseNext_of_kept M.rotation d _ hzd hzs)
    by_cases h1 : M.rotation.next (RotationSystem.eraseDart d z') = d
    · have heq_a : (M.eraseEdge d).rotation.next z' = a' := by
        rw [herase_inj, hnext_er, ite_eq_left h1, ha_erase]
      rw [ite_eq_left heq_a]
      change M.rotation.next (isoG.mapDart (splitDart a'.fst b'.fst hab (.inl z'))) =
        isoG.mapDart (splitDart a'.fst b'.fst hab (.inr false))
      rw [hmap_old, hmap_out, h1]
    · by_cases h2 : M.rotation.next (RotationSystem.eraseDart d z') = d.symm
      · have hne_a : (M.eraseEdge d).rotation.next z' ≠ a' := by
          rw [ne_eq, herase_inj, hnext_er, ite_eq_right h1, ite_eq_left h2, ha_erase]
          intro hh
          exact d.snd_ne_fst ((M.rotation.next_fst d.symm).symm.trans
            ((congrArg (fun y : M.Dart => y.fst) hh).trans (M.rotation.next_fst d)))
        have heq_b : (M.eraseEdge d).rotation.next z' = b' := by
          rw [herase_inj, hnext_er, ite_eq_right h1, ite_eq_left h2, hb_erase]
        rw [ite_eq_right hne_a, ite_eq_left heq_b]
        change M.rotation.next (isoG.mapDart (splitDart a'.fst b'.fst hab (.inl z'))) =
          isoG.mapDart (splitDart a'.fst b'.fst hab (.inr true))
        rw [hmap_old, hmap_back, h2]
      · have hne_a : (M.eraseEdge d).rotation.next z' ≠ a' := by
          rw [ne_eq, herase_inj, hnext_er, ite_eq_right h1, ite_eq_right h2, ha_erase]
          exact M.rotation.next.injective.ne hzd
        have hne_b : (M.eraseEdge d).rotation.next z' ≠ b' := by
          rw [ne_eq, herase_inj, hnext_er, ite_eq_right h1, ite_eq_right h2, hb_erase]
          exact M.rotation.next.injective.ne hzs
        rw [ite_eq_right hne_a, ite_eq_right hne_b]
        change M.rotation.next (isoG.mapDart (splitDart a'.fst b'.fst hab (.inl z'))) =
          isoG.mapDart (splitDart a'.fst b'.fst hab (.inl ((M.eraseEdge d).rotation.next z')))
        rw [hmap_old, hmap_old, hnext_er, ite_eq_right h1, ite_eq_right h2]
  | inr t =>
    cases t
    · rw [split_next_out _ _ _ hab]
      change M.rotation.next (isoG.mapDart (splitDart a'.fst b'.fst hab (.inr false))) =
        isoG.mapDart (splitDart a'.fst b'.fst hab (.inl a'))
      rw [hmap_out, hmap_old, ha_erase]
    · rw [split_next_back]
      change M.rotation.next (isoG.mapDart (splitDart a'.fst b'.fst hab (.inr true))) =
        isoG.mapDart (splitDart a'.fst b'.fst hab (.inl b'))
      rw [hmap_back, hmap_old, hb_erase]

/-- Reversing leaf attachment when `Fin.last m` has degree `1` in `M₁ : SphericalMap (m + 1)`. -/
theorem exists_grow_of_degree_last_eq_one {m : ℕ} (M₁ : SphericalMap (m + 1))
    (hconn : M₁.graph.Connected) (hdeg : M₁.graph.degree (Fin.last m) = 1) :
    ∃ (M₀ : SphericalMap m) (hconn₀ : M₀.graph.Connected) (u : Fin m)
      (c : M₀.rotation.Corner u),
      Nonempty ((PlaneMapConstruction.grow u M₀.rotation hconn₀ c).MapIso M₁.rotation) := by
  classical
  obtain ⟨u_raw, hu_adj_symm, hu_uniq⟩ :=
    (M₁.graph.degree_eq_one_iff_existsUnique_adj).mp hdeg
  have hu_ne_last : u_raw ≠ Fin.last m := hu_adj_symm.ne.symm
  let u : Fin m := u_raw.castPred hu_ne_last
  have hu_cast : u.castSucc = u_raw := Fin.castSucc_castPred u_raw hu_ne_last
  have hu_adj : M₁.Adj u.castSucc (Fin.last m) := hu_cast.symm ▸ hu_adj_symm.symm
  have hadj_last_iff : ∀ w : Fin (m + 1), M₁.Adj w (Fin.last m) ↔ w = u.castSucc := by
    intro w
    constructor
    · intro hw
      exact (hu_uniq w hw.symm).trans hu_cast.symm
    · rintro rfl
      exact hu_adj
  let d_leaf : M₁.Dart := ⟨(u.castSucc, Fin.last m), hu_adj⟩
  let N : SphericalMap (m + 1) := M₁.eraseEdge d_leaf
  have hiso_last : ∀ w, ¬ N.Adj w (Fin.last m) := by
    intro w hw
    have hw_u : w = u.castSucc := (hadj_last_iff w).mp hw.1
    exact hw.2 (hw_u ▸ rfl)
  let M₀ : SphericalMap m := dropLastIsolated N hiso_last
  have hM₀_adj : ∀ v₁ v₂ : Fin m, M₀.Adj v₁ v₂ ↔ M₁.Adj v₁.castSucc v₂.castSucc := by
    intro v₁ v₂
    change (M₁.Adj v₁.castSucc v₂.castSucc ∧ s(v₁.castSucc, v₂.castSucc) ≠ d_leaf.edge) ↔ _
    simp only [and_iff_left_iff_imp]
    intro _ heq
    rw [Dart.edge, Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_ne_last v₂ h2
    · exact Fin.castSucc_ne_last v₁ h1
  have hind_conn : (M₁.graph.induce ({Fin.last m}ᶜ : Set (Fin (m + 1)))).Connected :=
    hconn.induce_compl_singleton_of_degree_eq_one hdeg
  have hne_compl : ∀ x : ({Fin.last m}ᶜ : Set (Fin (m + 1))), x.val ≠ Fin.last m := fun x => x.property
  let isoInd : M₁.graph.induce ({Fin.last m}ᶜ : Set (Fin (m + 1))) ≃g M₀.graph := {
    toFun x := x.val.castPred (hne_compl x)
    invFun v := ⟨v.castSucc, Fin.castSucc_ne_last v⟩
    left_inv x := Subtype.ext (Fin.castSucc_castPred x.val (hne_compl x))
    right_inv v := Fin.castPred_castSucc
    map_rel_iff' := by
      intro x y
      simp only [Equiv.coe_fn_mk]
      change M₀.Adj (x.val.castPred (hne_compl x)) (y.val.castPred (hne_compl y)) ↔
        M₁.Adj x.val y.val
      rw [hM₀_adj, Fin.castSucc_castPred x.val (hne_compl x),
        Fin.castSucc_castPred y.val (hne_compl y)]
  }
  have hconn₀ : M₀.graph.Connected := isoInd.connected_iff.mp hind_conn
  let isoGrow : growGraph M₀.graph u ≃g M₁.graph := {
    toEquiv := Equiv.refl (Fin (m + 1))
    map_rel_iff' := by
      intro x y
      simp only [Equiv.refl_apply]
      refine Fin.lastCases ?_ (fun vx => ?_) x <;> refine Fin.lastCases ?_ (fun vy => ?_) y
      · simp [growGraph]
      · rw [M₁.graph.adj_comm, (growGraph M₀.graph u).adj_comm]
        change M₁.Adj vy.castSucc (Fin.last m) ↔ (growGraph M₀.graph u).Adj vy.castSucc (Fin.last m)
        rw [hadj_last_iff, grow_graph_adj_last, (Fin.castSucc_injective m).eq_iff]
      · change M₁.Adj vx.castSucc (Fin.last m) ↔ (growGraph M₀.graph u).Adj vx.castSucc (Fin.last m)
        rw [hadj_last_iff, grow_graph_adj_last, (Fin.castSucc_injective m).eq_iff]
      · change M₁.Adj vx.castSucc vy.castSucc ↔ (growGraph M₀.graph u).Adj vx.castSucc vy.castSucc
        rw [grow_graph_adj_cast, ← hM₀_adj]
  }
  have hmap_old : ∀ z₀ : M₀.Dart,
      isoGrow.mapDart (growDart u (.inl z₀)) =
        RotationSystem.eraseDart d_leaf (dropLastDartEquiv N hiso_last z₀) := by
    intro z₀; apply Dart.ext; rfl
  have hmap_out : isoGrow.mapDart (growDart u (.inr false)) = d_leaf := by
    apply Dart.ext; rfl
  have hmap_back : isoGrow.mapDart (growDart u (.inr true)) = d_leaf.symm := by
    apply Dart.ext; rfl
  have hback_unique : ∀ z : M₁.Dart, z.fst = Fin.last m → z = d_leaf.symm := by
    intro z hz
    have hadj_z : M₁.Adj z.snd (Fin.last m) := hz ▸ z.adj.symm
    have hsnd : z.snd = u.castSucc := (hadj_last_iff z.snd).mp hadj_z
    apply Dart.ext
    exact Prod.ext hz hsnd
  have hnext_back : M₁.rotation.next d_leaf.symm = d_leaf.symm :=
    hback_unique _ (M₁.rotation.next_fst d_leaf.symm)
  by_cases hiso_u : ∀ w, ¬ M₀.Adj u w
  · refine ⟨M₀, hconn₀, u, .isolated hiso_u, ⟨⟨isoGrow, fun w => ?_⟩⟩⟩
    let : IsEmpty M₀.Dart := RotationSystem.is_empty_dart_of_isolated hconn₀ hiso_u
    dsimp only [PlaneMapConstruction.grow, growIsolated]
    obtain ⟨x, rfl⟩ := (growDartEquiv (H := M₀.graph) u).surjective w
    cases x with
    | inl z₀ => exact isEmptyElim z₀
    | inr t =>
      cases t
      · change M₁.rotation.next (isoGrow.mapDart (growDart u (.inr false))) =
          isoGrow.mapDart (growDart u (.inr false))
        rw [hmap_out]
        have hout_unique : ∀ z : M₁.Dart, z.fst = u.castSucc → z = d_leaf := by
          intro z hz
          obtain ⟨y, hy⟩ := (growDartEquiv (H := M₀.graph) u).surjective (isoGrow.symm.mapDart z)
          have hzy : z = isoGrow.mapDart (growDart u y) := by
            have hh : growDartEquiv (H := M₀.graph) u y = isoGrow.mapDart.symm z := hy
            exact (isoGrow.mapDart.apply_symm_apply z).symm.trans (congrArg isoGrow.mapDart hh.symm)
          cases y with
          | inl z₀ => exact isEmptyElim z₀
          | inr b =>
            cases b
            · exact hzy.trans hmap_out
            · rw [hzy, hmap_back] at hz
              exact (Fin.castSucc_ne_last u hz.symm).elim
        exact hout_unique _ (M₁.rotation.next_fst d_leaf)
      · change M₁.rotation.next (isoGrow.mapDart (growDart u (.inr true))) =
          isoGrow.mapDart (growDart u (.inr true))
        rw [hmap_back, hnext_back]
  · push Not at hiso_u
    obtain ⟨w₀, huw₀⟩ := hiso_u
    have ha_ne1 : M₁.rotation.next d_leaf ≠ d_leaf := by
      intro hfix
      have hdeg_u := M₁.rotation.degree_le_one_of_next_fixed d_leaf hfix
      change M₁.graph.degree u.castSucc ≤ 1 at hdeg_u
      have hw_adj : M₁.Adj u.castSucc w₀.castSucc := (hM₀_adj u w₀).mp huw₀
      have hsub : ({w₀.castSucc, Fin.last m} : Finset (Fin (m + 1))) ⊆
          M₁.graph.neighborFinset u.castSucc := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact hw_adj
        · exact hu_adj
      have hcard : 2 ≤ M₁.graph.degree u.castSucc := by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pair (Fin.castSucc_ne_last w₀)).symm.le.trans
          (Finset.card_le_card hsub)
      omega
    have ha_ne2 : M₁.rotation.next d_leaf ≠ d_leaf.symm := by
      intro hh
      exact d_leaf.fst_ne_snd
        ((M₁.rotation.next_fst d_leaf).symm.trans (congrArg (fun x : M₁.Dart => x.fst) hh))
    let a_N : N.Dart :=
      (RotationSystem.eraseDartEquiv d_leaf).symm ⟨M₁.rotation.next d_leaf, ha_ne1, ha_ne2⟩
    let a₀ : M₀.Dart := (dropLastDartEquiv N hiso_last).symm a_N
    have ha_drop : dropLastDartEquiv N hiso_last a₀ = a_N :=
      (dropLastDartEquiv N hiso_last).apply_symm_apply a_N
    have ha_erase : RotationSystem.eraseDart d_leaf (dropLastDartEquiv N hiso_last a₀) =
        M₁.rotation.next d_leaf := by
      rw [ha_drop]; rfl
    have ha₀_fst : a₀.fst = u := by
      apply Fin.castSucc_injective m
      have h : (RotationSystem.eraseDart d_leaf (dropLastDartEquiv N hiso_last a₀)).fst =
          a₀.fst.castSucc := rfl
      rw [ha_erase, M₁.rotation.next_fst] at h
      exact h.symm
    refine ⟨M₀, hconn₀, u, .before a₀ ha₀_fst, ⟨⟨isoGrow, fun w => ?_⟩⟩⟩
    dsimp only [PlaneMapConstruction.grow]
    obtain ⟨x, rfl⟩ := (growDartEquiv (H := M₀.graph) u).surjective w
    rw [grow_before_next_apply]
    cases x with
    | inl z₀ =>
      let z_N := dropLastDartEquiv N hiso_last z₀
      let z := RotationSystem.eraseDart d_leaf z_N
      have hzd : z ≠ d_leaf := ((RotationSystem.eraseDartEquiv d_leaf) z_N).property.1
      have hzs : z ≠ d_leaf.symm := ((RotationSystem.eraseDartEquiv d_leaf) z_N).property.2
      have hnot_symm : M₁.rotation.next z ≠ d_leaf.symm := by
        intro hh
        exact hzs (M₁.rotation.next.injective (hh.trans hnext_back.symm))
      have hM₀_next : RotationSystem.eraseDart d_leaf
          (dropLastDartEquiv N hiso_last (M₀.rotation.next z₀)) =
          if M₁.rotation.next z = d_leaf then M₁.rotation.next d_leaf
          else M₁.rotation.next z := by
        have h1 : dropLastDartEquiv N hiso_last (M₀.rotation.next z₀) = N.rotation.next z_N :=
          (dropLastDartEquiv N hiso_last).apply_symm_apply _
        have h2 : RotationSystem.eraseDart d_leaf (N.rotation.next z_N) =
            M₁.rotation.eraseNext d_leaf z := rfl
        rw [h1, h2, eraseNext_of_kept M₁.rotation d_leaf z hzd hzs, ite_eq_right hnot_symm]
      have hM₀_inj : ∀ u₁ u₂ : M₀.Dart,
          u₁ = u₂ ↔
            RotationSystem.eraseDart d_leaf (dropLastDartEquiv N hiso_last u₁) =
              RotationSystem.eraseDart d_leaf (dropLastDartEquiv N hiso_last u₂) := by
        intro u₁ u₂
        refine ⟨fun hh => congrArg (fun t => RotationSystem.eraseDart d_leaf
          (dropLastDartEquiv N hiso_last t)) hh,
          fun hh => (dropLastDartEquiv N hiso_last).injective
            (Dart.ext _ _ ((Dart.ext_iff
              (RotationSystem.eraseDart d_leaf (dropLastDartEquiv N hiso_last u₁))
              (RotationSystem.eraseDart d_leaf (dropLastDartEquiv N hiso_last u₂))).mp hh))⟩
      simp only [grow_before_next_old]
      by_cases h1 : M₁.rotation.next z = d_leaf
      · have heq_a : M₀.rotation.next z₀ = a₀ := by
          rw [hM₀_inj, hM₀_next, ite_eq_left h1, ha_erase]
        rw [ite_eq_left heq_a]
        change M₁.rotation.next (isoGrow.mapDart (growDart u (.inl z₀))) =
          isoGrow.mapDart (growDart u (.inr false))
        rw [hmap_old, hmap_out]
        exact h1
      · have hne_a : M₀.rotation.next z₀ ≠ a₀ := by
          rw [ne_eq, hM₀_inj, hM₀_next, ite_eq_right h1, ha_erase]
          exact M₁.rotation.next.injective.ne hzd
        rw [ite_eq_right hne_a]
        change M₁.rotation.next (isoGrow.mapDart (growDart u (.inl z₀))) =
          isoGrow.mapDart (growDart u (.inl (M₀.rotation.next z₀)))
        rw [hmap_old, hmap_old, hM₀_next, ite_eq_right h1]
    | inr t =>
      cases t
      · rw [grow_before_next_out]
        change M₁.rotation.next (isoGrow.mapDart (growDart u (.inr false))) =
          isoGrow.mapDart (growDart u (.inl a₀))
        rw [hmap_out, hmap_old, ha_erase]
      · rw [grow_before_next_back]
        change M₁.rotation.next (isoGrow.mapDart (growDart u (.inr true))) =
          isoGrow.mapDart (growDart u (.inr true))
        rw [hmap_back, hnext_back]

end SurgicalReversal

/-! ### Converse Completeness: Connected `SphericalMap` ↔ `PlaneMap` -/

/-- **Converse Completeness (`Connected SphericalMap → PlaneMap`)**:
Every connected algebraic spherical map `M : SphericalMap n` is combinatorially map-isomorphic
(`MapIso`) to `SphericalMap.ofPlaneMap P` for some inductively generated `P : PlaneMap n`. -/
theorem exists_planeMap_mapIso {n : ℕ} (M : SphericalMap n) (hconn : M.graph.Connected) :
    ∃ P : PlaneMap n, Nonempty (M.MapIso (ofPlaneMap P)) := by
  classical
  -- Outer strong induction on `n`, inner strong induction on `M.graph.edgeFinset.card`
  revert M
  induction n using Nat.strong_induction_on with
  | _ n ih_n =>
    intro M hconn
    generalize hk : M.graph.edgeFinset.card = k
    induction k using Nat.strong_induction_on generalizing M with
    | _ k ih_k =>
      by_cases hacyc : M.graph.IsAcyclic
      · -- Case 2: `M.graph` is a finite tree (`Connected` and `IsAcyclic`)
        have hn_pos : 0 < n := Fin.pos hconn.nonempty.some
        by_cases hn1 : n = 1
        · subst hn1
          let : IsEmpty M.Dart := ⟨fun d => d.fst_ne_snd (Subsingleton.elim _ _)⟩
          let isoV : M.graph ≃g PlaneMap.vertex.graph := {
            toEquiv := Equiv.refl (Fin 1)
            map_rel_iff' := by
              intro x y
              exact ⟨fun h => False.elim (h.ne (Subsingleton.elim x y)),
                fun h => False.elim (h.ne (Subsingleton.elim x y))⟩
          }
          exact ⟨PlaneMap.vertex, ⟨⟨isoV, fun d => isEmptyElim d⟩⟩⟩
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have hm_pos : 0 < m := by omega
          have : Nontrivial (Fin (m + 1)) :=
            ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => zero_ne_one (congrArg Fin.val h)⟩
          have hTree : M.graph.IsTree := ⟨hconn, hacyc⟩
          obtain ⟨v, hv_deg⟩ := hTree.exists_vert_degree_one_of_nontrivial
          let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap v (Fin.last m)
          let M₁ : SphericalMap (m + 1) := ofEquiv M.graph σ M.rotation M.fills
          let φ_swap : M.MapIso M₁ := ofEquivMapIso M.graph σ M.rotation M.fills
          have hconn₁ : M₁.graph.Connected := φ_swap.iso.connected_iff.mp hconn
          have hdeg_last : M₁.graph.degree (Fin.last m) = 1 := by
            have h := φ_swap.iso.degree_eq v
            have hsv : φ_swap.iso v = Fin.last m := Equiv.swap_apply_left v (Fin.last m)
            rw [hsv] at h
            exact h.trans hv_deg
          obtain ⟨M₀, hconn₀, u, c, ⟨φ_grow⟩⟩ :=
            exists_grow_of_degree_last_eq_one M₁ hconn₁ hdeg_last
          obtain ⟨P₀, ⟨φ₀⟩⟩ := ih_n m (Nat.lt_succ_self m) M₀ hconn₀
          let P : PlaneMap (m + 1) := P₀.grow (φ₀.iso u) (φ₀.mapCorner u c)
          let φ_lift : (PlaneMapConstruction.grow u M₀.rotation hconn₀ c).MapIso P.rotation :=
            φ₀.grow hconn₀ P₀.connected u c
          exact ⟨P, ⟨φ_swap.trans (φ_grow.symm.trans φ_lift)⟩⟩
      · -- Case 1: `M.graph` has a non-bridge edge `d`
        have hex_nb : ∃ u v : Fin n, M.Adj u v ∧ ¬ M.graph.IsBridge s(u, v) := by
          by_contra hall
          push Not at hall
          exact hacyc (M.graph.isAcyclic_iff_forall_adj_isBridge.mpr fun _ _ h => hall _ _ h)
        obtain ⟨u, v, huv, hnb⟩ := hex_nb
        let d : M.Dart := ⟨(u, v), huv⟩
        have hnb_d : ¬ M.graph.IsBridge d.edge := hnb
        have hconn' : (M.eraseEdge d).graph.Connected :=
          eraseEdge_connected_of_not_isBridge M hconn d hnb_d
        have hlt : (M.eraseEdge d).graph.edgeFinset.card < k :=
          hk ▸ eraseEdge_card_edges_lt M d
        obtain ⟨a', b', hab, hmiss, hface', ⟨φ_split_back⟩⟩ :=
          exists_split_of_not_isBridge M d hnb_d
        obtain ⟨P₀, ⟨φ₀⟩⟩ := ih_k _ hlt (M.eraseEdge d) hconn' rfl
        let a₁ : P₀.Dart := φ₀.iso.mapDart a'
        let b₁ : P₀.Dart := φ₀.iso.mapDart b'
        have hface₁ : P₀.faceOf a₁ = P₀.faceOf b₁ := (φ₀.faceOf_eq_iff a' b').mpr hface'
        have hab₁ : a₁.fst ≠ b₁.fst := fun h => hab (φ₀.iso.injective h)
        have hmiss₁ : ¬ P₀.Adj a₁.fst b₁.fst := fun h =>
          hmiss (φ₀.iso.map_adj_iff.mp h)
        let P : PlaneMap n := P₀.split a₁ b₁ hface₁ hab₁ hmiss₁
        let φ_lift :
            (PlaneMapConstruction.split (M.eraseEdge d).rotation a' b' hab hmiss).MapIso
              P.rotation :=
          φ₀.split a' b' hab hmiss hab₁ hmiss₁
        exact ⟨P, ⟨φ_split_back.symm.trans φ_lift⟩⟩

/-- Every connected `SphericalMap n` is graph-isomorphic to an inductively generated `PlaneMap n`. -/
theorem exists_planeMap_iso {n : ℕ} (M : SphericalMap n) (hconn : M.graph.Connected) :
    ∃ P : PlaneMap n, Nonempty (M.graph ≃g P.graph) := by
  obtain ⟨P, ⟨φ⟩⟩ := M.exists_planeMap_mapIso hconn
  exact ⟨P, ⟨φ.iso⟩⟩

/-- **Equivalence of Connected `SphericalMap` and Inductively Generated `PlaneMap`**:
An algebraic spherical map `M : SphericalMap n` is connected if and only if it is
combinatorially map-isomorphic to `SphericalMap.ofPlaneMap P` for some `P : PlaneMap n`. -/
theorem connected_iff_exists_planeMap_mapIso {n : ℕ} (M : SphericalMap n) :
    M.graph.Connected ↔ ∃ P : PlaneMap n, Nonempty (M.MapIso (ofPlaneMap P)) := by
  constructor
  · exact M.exists_planeMap_mapIso
  · rintro ⟨P, ⟨φ⟩⟩
    exact φ.iso.connected_iff.mpr P.connected

/-! ### Low-Degree Vertex Deletion and Euler Edge Bounds on `SphericalMap` -/

/-- Deleting a vertex of degree at most `1` from `M : SphericalMap (m + 1)` yields a
`SphericalMap m` embedding into `M.graph` with at most one fewer edge. -/
theorem exists_drop_degree_le_one {m : ℕ} (M : SphericalMap (m + 1))
    (v : Fin (m + 1)) (hdeg : M.graph.degree v ≤ 1) :
    ∃ M₀ : SphericalMap m,
      M.graph.edgeFinset.card ≤ M₀.graph.edgeFinset.card + 1 ∧
      Nonempty (M₀.graph ↪g M.graph) := by
  classical
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap v (Fin.last m)
  let M₁ : SphericalMap (m + 1) := ofEquiv M.graph σ M.rotation M.fills
  let iso₁ : M.graph ≃g M₁.graph := equivGraphIso M.graph σ
  have hcard₁ : M₁.graph.edgeFinset.card = M.graph.edgeFinset.card := by
    rw [edgeFinset_card, edgeFinset_card]
    exact (Fintype.card_congr iso₁.mapEdgeSet).symm
  have hdeg_last : M₁.graph.degree (Fin.last m) ≤ 1 := by
    have h := iso₁.degree_eq v
    have hsv : iso₁ v = Fin.last m := Equiv.swap_apply_left v (Fin.last m)
    rw [hsv] at h
    omega
  let castEmb : M₁.graph.comap Fin.castSucc ↪g M.graph :=
    iso₁.symm.toEmbedding.comp (Embedding.comap ⟨Fin.castSucc, Fin.castSucc_injective m⟩ M₁.graph)
  by_cases hd0 : M₁.graph.degree (Fin.last m) = 0
  · have hnot_supp : Fin.last m ∉ M₁.graph.support :=
      (M₁.graph.degree_eq_zero_iff_notMem_support (Fin.last m)).mp hd0
    have hiso : ∀ w, ¬ M₁.Adj w (Fin.last m) := fun w hw => hnot_supp ⟨w, hw.symm⟩
    let M₀ : SphericalMap m := dropLastIsolated M₁ hiso
    have hc₀ : M₀.graph.edgeFinset.card = M₁.graph.edgeFinset.card :=
      dropLastIsolated_card_edges M₁ hiso
    exact ⟨M₀, by omega, ⟨castEmb⟩⟩
  · have hd1 : M₁.graph.degree (Fin.last m) = 1 := by omega
    obtain ⟨u_raw, hu_symm, hu_uniq⟩ :=
      (M₁.graph.degree_eq_one_iff_existsUnique_adj).mp hd1
    let d_leaf : M₁.Dart := ⟨(u_raw, Fin.last m), hu_symm.symm⟩
    let N : SphericalMap (m + 1) := M₁.eraseEdge d_leaf
    have hiso : ∀ w, ¬ N.Adj w (Fin.last m) := by
      intro w hw
      have hwu : w = u_raw := hu_uniq w hw.1.symm
      exact hw.2 (hwu ▸ rfl)
    let M₀ : SphericalMap m := dropLastIsolated N hiso
    have hcN : N.graph.edgeFinset.card + 1 = M₁.graph.edgeFinset.card := by
      have hh := Fintype.card_congr (RotationSystem.eraseEdgeTotalEquiv d_leaf)
      simp only [Fintype.card_sum, Fintype.card_unit, ← edgeFinset_card] at hh
      exact hh
    have hc₀ : M₀.graph.edgeFinset.card = N.graph.edgeFinset.card :=
      dropLastIsolated_card_edges N hiso
    have hgraph_eq : M₀.graph = M₁.graph.comap Fin.castSucc := by
      ext x y
      change (M₁.Adj x.castSucc y.castSucc ∧ s(x.castSucc, y.castSucc) ≠ d_leaf.edge) ↔
        M₁.Adj x.castSucc y.castSucc
      simp only [and_iff_left_iff_imp]
      intro _ heq
      rw [Dart.edge, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.castSucc_ne_last y h2
      · exact Fin.castSucc_ne_last x h1
    exact ⟨M₀, by omega, ⟨hgraph_eq ▸ castEmb⟩⟩

/-- **Euler Edge Bound for Algebraic Spherical Maps**:
Every `M : SphericalMap n` on `3 ≤ n` vertices (connected or disconnected) satisfies
`M.graph.edgeFinset.card ≤ 3 * n - 6`. -/
theorem card_edgeFinset_le {n : ℕ} (M : SphericalMap n) (hn : 3 ≤ n) :
    M.graph.edgeFinset.card ≤ 3 * n - 6 := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn3 : n = 3
    · subst hn3
      have hb := M.graph.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin] at hb
      have hc3 : (3 : ℕ).choose 2 = 3 := by decide
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm3 : 3 ≤ m := by omega
      by_cases hlow : ∃ v : Fin (m + 1), M.graph.degree v ≤ 1
      · obtain ⟨v, hv⟩ := hlow
        obtain ⟨M₀, hcard, -⟩ := M.exists_drop_degree_le_one v hv
        have ih₀ := ih m (Nat.lt_succ_self m) M₀ hm3
        omega
      · push Not at hlow
        have hdeg2 : ∀ v : Fin (m + 1), 2 ≤ M.graph.degree v :=
          fun v => Nat.succ_le_of_lt (hlow v)
        obtain ⟨T, hle, _, htri⟩ :=
          exists_triangulated_completion (by omega : 0 < m + 1) M hdeg2
        let v₀ : Fin (m + 1) := ⟨0, by omega⟩
        have hdeg₀ : 0 < T.graph.degree v₀ := by
          have := (hdeg2 v₀).trans (degree_le_of_le hle)
          omega
        obtain ⟨w₀, hw₀⟩ := (T.graph.degree_pos_iff_exists_adj v₀).mp hdeg₀
        let d₀ : T.Dart := ⟨(v₀, w₀), hw₀⟩
        have htri_all : ∀ f : T.Face, T.rotation.faceLength f = 3 := by
          intro f
          rw [← T.rotation.face_of_representative d₀ f]
          exact htri _
        have hbound := twice_edges_add_twelve_le T d₀ htri_all
        have hmono : M.graph.edgeFinset.card ≤ T.graph.edgeFinset.card :=
          Finset.card_le_card (edgeFinset_mono hle)
        omega

private theorem cliqueFree_of_embedding {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k : ℕ} (emb : G₁ ↪g G₂) (h : G₂.CliqueFree k) : G₁.CliqueFree k := by
  classical
  intro s hs
  refine h (s.map emb.toEmbedding) ⟨?_, by rw [Finset.card_map, hs.card_eq]⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  exact emb.map_adj_iff.mpr (hs.isClique hx₀ hy₀ (fun h0 => hxy (congrArg emb h0)))

/-- **Triangle-Free Euler Edge Bound for Algebraic Spherical Maps**:
Every triangle-free (`CliqueFree 3`) `M : SphericalMap n` on `3 ≤ n` vertices satisfies
`M.graph.edgeFinset.card ≤ 2 * n - 4`. -/
theorem card_edgeFinset_le_of_cliqueFree_three {n : ℕ} (M : SphericalMap n)
    (htri : M.graph.CliqueFree 3) (hn : 3 ≤ n) :
    M.graph.edgeFinset.card ≤ 2 * n - 4 := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn3 : n = 3
    · subst hn3
      by_contra hgt
      have hge3 : 3 ≤ M.graph.edgeFinset.card := by omega
      have htop_card : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
        rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
        decide
      have hsub : M.graph.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
        edgeFinset_mono le_top
      have hle_top : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card ≤ M.graph.edgeFinset.card := by
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub hle_top
      have hadj : ∀ x y : Fin 3, x ≠ y → M.Adj x y := by
        intro x y hxy
        have hm : s(x, y) ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
          rw [mem_edgeFinset, mem_edgeSet, top_adj]
          exact hxy
        rw [← heq, mem_edgeFinset, mem_edgeSet] at hm
        exact hm
      have hcl : M.graph.IsNClique 3 (Finset.univ : Finset (Fin 3)) := by
        refine ⟨?_, by simp⟩
        intro x _ y _ hxy
        exact hadj x y hxy
      exact htri _ hcl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm3 : 3 ≤ m := by omega
      by_cases hlow : ∃ v : Fin (m + 1), M.graph.degree v ≤ 1
      · obtain ⟨v, hv⟩ := hlow
        obtain ⟨M₀, hcard, ⟨emb⟩⟩ := M.exists_drop_degree_le_one v hv
        have htri₀ : M₀.graph.CliqueFree 3 := cliqueFree_of_embedding emb htri
        have ih₀ := ih m (Nat.lt_succ_self m) M₀ htri₀ hm3
        omega
      · push Not at hlow
        have hdeg2 : ∀ v : Fin (m + 1), 2 ≤ M.graph.degree v :=
          fun v => Nat.succ_le_of_lt (hlow v)
        let v₀ : Fin (m + 1) := ⟨0, by omega⟩
        obtain ⟨w₀, hw₀⟩ := (M.graph.degree_pos_iff_exists_adj v₀).mp (by have := hdeg2 v₀; omega)
        let d₀ : M.Dart := ⟨(v₀, w₀), hw₀⟩
        have hfaces4 : ∀ f : M.Face, 4 ≤ M.rotation.faceLength f := by
          intro f
          let d := M.rotation.faceRepresentative d₀ f
          have hdf : M.faceOf d = f := M.rotation.face_of_representative d₀ f
          rw [← hdf]
          have h3 := M.rotation.three_le_face_length_of_min_degree_two (fun x _ => hdeg2 x) d
          change 3 ≤ M.rotation.faceLength (M.faceOf d) at h3
          by_contra hlt4
          have heq3 : M.rotation.faceLength (M.faceOf d) = 3 := by omega
          have hper := M.rotation.face_next_iterate_length d
          rw [heq3] at hper
          let d₁ := M.rotation.faceNext d
          let d₂ := M.rotation.faceNext d₁
          have hd3 : M.rotation.faceNext d₂ = d := hper
          have h12 : M.Adj d.fst d.snd := d.adj
          have h23 : M.Adj d.snd d₁.snd := by
            have hf1 : d₁.fst = d.snd := M.rotation.face_next_fst d
            exact hf1 ▸ d₁.adj
          have h31 : M.Adj d₁.snd d.fst := by
            have hf2 : d₂.fst = d₁.snd := M.rotation.face_next_fst d₁
            have hf3 : d.fst = d₂.snd :=
              (congrArg (fun x : M.Dart => x.fst) hd3).symm.trans (M.rotation.face_next_fst d₂)
            rw [← hf2, hf3]
            exact d₂.adj
          let s : Finset (Fin (m + 1)) := {d.fst, d.snd, d₁.snd}
          have hcard_s : s.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair h23.ne]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h12.ne, h31.ne.symm⟩
          have hcl : M.graph.IsNClique 3 s := by
            refine ⟨?_, hcard_s⟩
            intro x hx y hy hxy
            simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact (hxy rfl).elim
            · exact h12
            · exact h31.symm
            · exact h12.symm
            · exact (hxy rfl).elim
            · exact h23
            · exact h31
            · exact h23.symm
            · exact (hxy rfl).elim
          exact htri s hcl
        have hf_sum : 4 * Fintype.card M.Face ≤ 2 * M.graph.edgeFinset.card := by
          have hh := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hfaces4 f)
          have hs := M.rotation.sum_face_lengths_eq_twice_card_edges
          simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using
            hh.trans_eq hs
        have heuler := edge_card_bound_sharp M d₀
        rw [← edgeFinset_card] at heuler
        omega

end SphericalMap

/-! ### Unembedded Planarity Predicate `SimpleGraph.IsPlanar` & Kuratowski Obstructions -/

/-- A finite simple graph `G` is **planar** if it admits a rotation system `R : RotationSystem G`
satisfying the homological face-filling property `R.Fills` (every even `ZMod 2` edge combination
bounds a sum of face orbits). -/
def IsPlanar {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ R : RotationSystem G, R.Fills

/-- Every inductively generated `PlaneMap n` has a planar underlying graph. -/
theorem PlaneMap.isPlanar {n : ℕ} (P : PlaneMap n) : P.graph.IsPlanar :=
  ⟨P.rotation, (SphericalMap.ofPlaneMap P).fills⟩

/-- Every algebraic `SphericalMap n` has a planar underlying graph. -/
theorem SphericalMap.isPlanar {n : ℕ} (M : SphericalMap n) : M.graph.IsPlanar :=
  ⟨M.rotation, M.fills⟩

namespace IsPlanar

/-- Planarity pulls back along graph isomorphisms. -/
theorem of_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (iso : G₁ ≃g G₂) (h : G₂.IsPlanar) :
    G₁.IsPlanar := by
  obtain ⟨R₂, hR₂⟩ := h
  exact ⟨RotationSystem.MapIso.pullback iso R₂,
    (RotationSystem.MapIso.pullbackMapIso iso R₂).fills_of_mapIso hR₂⟩

/-- Planarity is invariant under graph isomorphism. -/
theorem iff_of_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (iso : G₁ ≃g G₂) :
    G₁.IsPlanar ↔ G₂.IsPlanar :=
  ⟨fun h => h.of_iso iso.symm, fun h => h.of_iso iso⟩

/-- **Subgraph Monotonicity of Planarity**:
Every spanning subgraph `H ≤ G` of a planar graph `G` is planar. -/
theorem mono {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} (hsub : H ≤ G) (hG : G.IsPlanar) : H.IsPlanar := by
  let e := Fintype.equivFin V
  obtain ⟨R, hR⟩ := hG
  let M : SphericalMap (Fintype.card V) := SphericalMap.ofEquiv G e R hR
  have hsub' : SphericalMap.equivGraph H e ≤ M.graph := fun _ _ h => hsub h
  obtain ⟨N, hN⟩ := M.subgraph_closed (SphericalMap.equivGraph H e) hsub'
  have hHP : (SphericalMap.equivGraph H e).IsPlanar := hN ▸ N.isPlanar
  exact hHP.of_iso (SphericalMap.equivGraphIso H e)

/-- **Embedding / Induced-Subgraph Closure of Planarity**:
If `f : G₁ ↪g G₂` is a graph embedding into a planar graph `G₂`, then `G₁` is planar. -/
theorem of_embedding {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ↪g G₂) (hG₂ : G₂.IsPlanar) :
    G₁.IsPlanar := by
  classical
  have haux : ∀ (m n : ℕ) (g : Fin m ↪ Fin n) (M : SphericalMap n),
      (M.graph.comap g).IsPlanar := by
    intro m n
    induction n generalizing m with
    | zero =>
      intro g M
      have hm0 : m = 0 := by
        by_contra hne
        exact Fin.elim0 (g ⟨0, Nat.pos_of_ne_zero hne⟩)
      subst hm0
      have heq : M.graph.comap g = M.graph := Subsingleton.elim _ _
      rw [heq]
      exact M.isPlanar
    | succ n ih =>
      intro g M
      by_cases hsurj : Function.Surjective g
      · let e : Fin m ≃ Fin (n + 1) := Equiv.ofBijective g ⟨g.injective, hsurj⟩
        let iso : M.graph.comap g ≃g M.graph :=
          { toEquiv := e
            map_rel_iff' := Iff.rfl }
        exact M.isPlanar.of_iso iso
      · obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1), ∀ x : Fin m, g x ≠ y := by
          by_contra h
          push Not at h
          exact hsurj h
        let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap y (Fin.last n)
        let M₁ : SphericalMap (n + 1) := SphericalMap.ofEquiv M.graph σ M.rotation M.fills
        obtain ⟨N, hN⟩ := M₁.subgraph_closed (M₁.isolateGraph (Fin.last n)) (fun _ _ h => h.1)
        have hiso : ∀ w, ¬ N.Adj w (Fin.last n) := by
          intro w hw
          change N.graph.Adj w (Fin.last n) at hw
          rw [hN] at hw
          exact hw.2.2 rfl
        let M₀ : SphericalMap n := SphericalMap.dropLastIsolated N hiso
        have hnot_last : ∀ x : Fin m, σ (g x) ≠ Fin.last n := by
          intro x hx
          apply hy x
          apply σ.injective
          rw [hx, Equiv.swap_apply_left]
        let g' : Fin m ↪ Fin n :=
          { toFun := fun x => (σ (g x)).castPred (hnot_last x)
            inj' := fun x₁ x₂ h => by
              apply g.injective
              apply σ.injective
              have h' := congrArg Fin.castSucc h
              simpa only [Fin.castSucc_castPred] using h' }
        have hcomap_eq : M.graph.comap g = M₀.graph.comap g' := by
          ext x₁ x₂
          change M.Adj (g x₁) (g x₂) ↔
            N.Adj ((σ (g x₁)).castPred (hnot_last x₁)).castSucc
              ((σ (g x₂)).castPred (hnot_last x₂)).castSucc
          simp only [Fin.castSucc_castPred]
          change M.Adj (g x₁) (g x₂) ↔ N.graph.Adj (σ (g x₁)) (σ (g x₂))
          rw [hN]
          change M.Adj (g x₁) (g x₂) ↔
            M.Adj (σ.symm (σ (g x₁))) (σ.symm (σ (g x₂))) ∧
              σ (g x₁) ≠ Fin.last n ∧ σ (g x₂) ≠ Fin.last n
          simp only [Equiv.symm_apply_apply, hnot_last, ne_eq, not_false_eq_true, and_self,
            and_true]
        rw [hcomap_eq]
        exact ih m g' M₀
  let e₁ := Fintype.equivFin V₁
  let e₂ := Fintype.equivFin V₂
  obtain ⟨R₂, hR₂⟩ := hG₂
  let M₂ : SphericalMap (Fintype.card V₂) := SphericalMap.ofEquiv G₂ e₂ R₂ hR₂
  let g : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂) :=
    e₁.symm.toEmbedding.trans (f.toEmbedding.trans e₂.toEmbedding)
  have hP : (M₂.graph.comap g).IsPlanar := haux _ _ g M₂
  let iso₁ : G₁ ≃g M₂.graph.comap g :=
    { toEquiv := e₁
      map_rel_iff' := by
        intro x y
        change G₂.Adj (e₂.symm (e₂ (f (e₁.symm (e₁ x)))))
          (e₂.symm (e₂ (f (e₁.symm (e₁ y))))) ↔ G₁.Adj x y
        simp only [Equiv.symm_apply_apply, f.map_adj_iff] }
  exact hP.of_iso iso₁

/-- **Induced-Subgraph / Vertex-Deletion Closure of Planarity**:
For any subset `s : Set V` of vertices of a planar graph `G`, the induced subgraph `G.induce s`
is planar. -/
theorem induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (s : Set V) [Fintype s] (hG : G.IsPlanar) :
    (G.induce s).IsPlanar :=
  hG.of_embedding (Embedding.induce s)

/-- **Euler Edge Bound for Planar Graphs**:
Every finite planar graph `G` on `3 ≤ Fintype.card V` vertices (connected or disconnected)
has at most `3 * Fintype.card V - 6` edges. -/
theorem card_edgeFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsPlanar) (hV : 3 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  let e := Fintype.equivFin V
  obtain ⟨R, hR⟩ := hG
  let M : SphericalMap (Fintype.card V) := SphericalMap.ofEquiv G e R hR
  let iso : G ≃g M.graph := SphericalMap.equivGraphIso G e
  have hcard : G.edgeFinset.card = M.graph.edgeFinset.card := by
    rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr iso.mapEdgeSet
  rw [hcard]
  exact M.card_edgeFinset_le hV

/-- **Triangle-Free Euler Edge Bound for Planar Graphs**:
Every finite triangle-free (`CliqueFree 3`) planar graph `G` on `3 ≤ Fintype.card V` vertices
has at most `2 * Fintype.card V - 4` edges. -/
theorem card_edgeFinset_le_of_cliqueFree_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsPlanar)
    (htri : G.CliqueFree 3) (hV : 3 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 4 := by
  classical
  let e := Fintype.equivFin V
  obtain ⟨R, hR⟩ := hG
  let M : SphericalMap (Fintype.card V) := SphericalMap.ofEquiv G e R hR
  let iso : G ≃g M.graph := SphericalMap.equivGraphIso G e
  have hcard : G.edgeFinset.card = M.graph.edgeFinset.card := by
    rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr iso.mapEdgeSet
  have htriM : M.graph.CliqueFree 3 :=
    SphericalMap.cliqueFree_of_embedding iso.symm.toEmbedding htri
  rw [hcard]
  exact M.card_edgeFinset_le_of_cliqueFree_three htriM hV

end IsPlanar

/-- **Characterization of Connected Planar Graphs via `PlaneMap`**:
A finite simple graph `G` is planar and connected if and only if it is graph-isomorphic to an
inductively generated combinatorial plane map `P : PlaneMap n` for some `n : ℕ`. -/
theorem isPlanar_and_connected_iff_exists_planeMap_iso
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.IsPlanar ∧ G.Connected ↔ ∃ (n : ℕ) (P : PlaneMap n), Nonempty (G ≃g P.graph) := by
  constructor
  · rintro ⟨⟨R, hR⟩, hconn⟩
    let e := Fintype.equivFin V
    let M : SphericalMap (Fintype.card V) := SphericalMap.ofEquiv G e R hR
    let iso₁ : G ≃g M.graph := SphericalMap.equivGraphIso G e
    obtain ⟨P, ⟨φ⟩⟩ := M.exists_planeMap_mapIso (iso₁.connected_iff.mp hconn)
    exact ⟨Fintype.card V, P, ⟨φ.iso.comp iso₁⟩⟩
  · rintro ⟨n, P, ⟨iso⟩⟩
    exact ⟨P.isPlanar.of_iso iso, iso.connected_iff.mpr P.connected⟩

/-- **First Kuratowski Obstruction (`K₅`)**:
The complete graph `K₅` (`⊤ : SimpleGraph (Fin 5)`) is not planar (`10 > 3 * 5 - 6 = 9`). -/
theorem not_isPlanar_completeGraph_five : ¬ (⊤ : SimpleGraph (Fin 5)).IsPlanar := by
  intro h
  have hb := h.card_edgeFinset_le (by simp : 3 ≤ Fintype.card (Fin 5))
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hb
  have hc5 : (5 : ℕ).choose 2 = 10 := by decide
  omega

/-- **Second Kuratowski Obstruction (`K₃,₃`)**:
The complete bipartite graph `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`) is not planar
(`9 > 2 * 6 - 4 = 8` for a triangle-free graph on `6` vertices). -/
theorem not_isPlanar_k33 : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsPlanar := by
  classical
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hcf : K.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    have hadj_xy : K.Adj x y := hs.isClique (by simp) (by simp) hxy
    have hadj_yz : K.Adj y z := hs.isClique (by simp) (by simp) hyz
    have hadj_xz : K.Adj x z := hs.isClique (by simp) (by simp) hxz
    rcases x with _ | _ <;> rcases y with _ | _ <;> rcases z with _ | _ <;>
      simp [K, completeBipartiteGraph] at hadj_xy hadj_yz hadj_xz
  have hdeg_inl : ∀ i : Fin 3, K.degree (.inl i) = 3 := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have heq : K.neighborFinset (.inl i) = Finset.univ.map Function.Embedding.inr := by
      ext w
      rw [mem_neighborFinset]
      rcases w with j | j <;> simp [K, completeBipartiteGraph]
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_inr : ∀ i : Fin 3, K.degree (.inr i) = 3 := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have heq : K.neighborFinset (.inr i) = Finset.univ.map Function.Embedding.inl := by
      ext w
      rw [mem_neighborFinset]
      rcases w with j | j <;> simp [K, completeBipartiteGraph]
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_edges : K.edgeFinset.card = 9 := by
    have hsum := K.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hsum
    simp only [hdeg_inl, hdeg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega
  intro hP
  have hb := hP.card_edgeFinset_le_of_cliqueFree_three hcf
    (by simp : 3 ≤ Fintype.card (Fin 3 ⊕ Fin 3))
  change K.edgeFinset.card ≤ 2 * Fintype.card (Fin 3 ⊕ Fin 3) - 4 at hb
  rw [hcard_edges] at hb
  simp only [Fintype.card_sum, Fintype.card_fin] at hb
  omega

end SimpleGraph
