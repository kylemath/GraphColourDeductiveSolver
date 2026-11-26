/-
Copyright (c) 2026 Mathlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Mathewson
-/
module

public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalCompletion
public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SupportTransport
public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.FourColorExtension
public import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalDelete

/-!
# Sides of a separating triangle and subgraph-tracked rotations

1. Basic Kempe-pair graph, induced side-graph, and triangular rotation step (`Nx`) definitions.
2. `subgraph_tracked`: every spanning subgraph `H` of a spherical map `M` carries a spherical
   rotation in which the successor of a dart is the first `H`-dart along the rotation of `M`.
3. `TriPotential` and `keep`: mod-two face potential separating the two sides of a non-facial
   triangle on a spherical triangulation.
-/

@[expose] public section

namespace SimpleGraph.KempeSlide
variable {V C : Type*} (G : SimpleGraph V)
/-- Properness on all edges avoiding a vacant vertex `r`. -/
def ProperOff (r : V) (c : V → C) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → u ≠ r → v ≠ r → c u ≠ c v
end SimpleGraph.KempeSlide

namespace SimpleGraph.ShortCycleFill
variable {V C : Type*} (G : SimpleGraph V)
def Active (h : V) (c : V → C) (a b : C) (v : V) : Prop :=
  v ≠ h ∧ (c v = a ∨ c v = b)

/-- Two-colour subgraph in the deletion of `h`; excluded vertices are isolated. -/
def pairGraph (h : V) (c : V → C) (a b : C) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ Active h c a b u ∧ Active h c a b v
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩
end SimpleGraph.ShortCycleFill

namespace SimpleGraph.KempeMobility
open ShortCycleFill
variable {V : Type*} (G : SimpleGraph V)
lemma pair_walk_support {h s t : V} {c : V → Fin 4} {a b : Fin 4}
    (p : (pairGraph G h c a b).Walk s t) (hs : Active h c a b s) :
    ∀ z ∈ p.support, Active h c a b z := by
  induction p with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hs
  | cons e _ ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (· ▸ hs) (ih e.2.2 z)
end SimpleGraph.KempeMobility

namespace SimpleGraph.CliqueLift
variable {V : Type*} (G : SimpleGraph V)
/-- Induced side subgraph on the same vertex type; outside vertices are isolated. -/
def sideGraph (A : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ A ∧ v ∈ A
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

/-- Every edge leaving `A` starts on its interface `F`. -/
def Boundary (A F : Set V) : Prop :=
  F ⊆ A ∧ ∀ u v, u ∈ A → v ∉ A → G.Adj u v → u ∈ F
end SimpleGraph.CliqueLift

namespace SimpleGraph.SphericalTriangulation
open ShortCycleFill
variable {V : Type*} (G : SimpleGraph V)
lemma first_step {h s t : V} {c : V → Fin 4} {a b : Fin 4}
    (r : (pairGraph G h c a b).Reachable s t) (hst : s ≠ t) :
    ∃ u, (pairGraph G h c a b).Adj s u := by
  obtain ⟨p⟩ := r
  cases p with
  | nil => exact (hst rfl).elim
  | cons e _ => exact ⟨_, e⟩
end SimpleGraph.SphericalTriangulation

namespace SimpleGraph.SphericalMap
variable {n : ℕ}

/-- Rotation step at `u`: `u` is adjacent to `v` and the next dart at `u` goes to `w`. -/
def Nx (M : SphericalMap n) (u v w : Fin n) : Prop :=
  ∃ huv : M.Adj u v, (M.rotation.next ⟨(u, v), huv⟩).snd = w

lemma nx_dart {M : SphericalMap n} {u v w : Fin n} (hx : Nx M u v w) :
    ∃ (huv : M.Adj u v) (huw : M.Adj u w),
      M.rotation.next ⟨(u, v), huv⟩ = ⟨(u, w), huw⟩ := by
  obtain ⟨huv, hs⟩ := hx
  have hf : (M.rotation.next ⟨(u, v), huv⟩).fst = u := M.rotation.next_fst _
  have huw : M.Adj u w := by
    have := (M.rotation.next ⟨(u, v), huv⟩).adj
    rwa [show (M.rotation.next ⟨(u, v), huv⟩).toProd.1 = u from hf,
      show (M.rotation.next ⟨(u, v), huv⟩).toProd.2 = w from hs] at this
  exact ⟨huv, huw, by apply Dart.ext; exact Prod.ext hf hs⟩

lemma nx_of_dart {M : SphericalMap n} {u v w : Fin n} {huv : M.Adj u v} {huw : M.Adj u w}
    (e : M.rotation.next ⟨(u, v), huv⟩ = ⟨(u, w), huw⟩) : Nx M u v w :=
  ⟨huv, by rw [e]⟩

lemma nx_adj_left {M : SphericalMap n} {u v w : Fin n} (hx : Nx M u v w) : M.Adj u v := hx.1

lemma nx_adj_right {M : SphericalMap n} {u v w : Fin n} (hx : Nx M u v w) : M.Adj u w :=
  (nx_dart hx).2.1

/-- Going round a triangular face. -/
lemma nx_tri {M : SphericalMap n} (htri : M.Triangulated) {u v y : Fin n} (hx : Nx M v u y) :
    Nx M y v u ∧ Nx M u y v := by
  obtain ⟨hvu, hvy, h1⟩ := nx_dart hx
  have h3 := M.rotation.face_next_iterate_length (⟨(u, v), hvu.symm⟩ : M.Dart)
  rw [show M.rotation.faceLength (M.rotation.faceOf _) = 3 from htri _] at h3
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    RotationSystem.face_next_apply] at h3
  change M.rotation.next (M.rotation.next (M.rotation.next ⟨(v, u), hvu⟩).symm).symm = _ at h3
  rw [h1] at h3
  change M.rotation.next (M.rotation.next ⟨(y, v), hvy.symm⟩).symm = _ at h3
  set d2 := M.rotation.next ⟨(y, v), hvy.symm⟩
  have hf : d2.fst = y := M.rotation.next_fst _
  have hs : d2.snd = u := by
    have := congrArg (fun d : M.Dart => d.fst) h3
    simp only [RotationSystem.next_fst] at this
    exact this
  have hyu : M.Adj y u := by
    have := d2.adj
    rwa [show d2.toProd.1 = y from hf, show d2.toProd.2 = u from hs] at this
  have hd : d2 = ⟨(y, u), hyu⟩ := by apply Dart.ext; exact Prod.ext hf hs
  exact ⟨nx_of_dart hd, nx_of_dart (hd ▸ h3)⟩

/-- `e` is reached from `d` by `k ≥ 1` rotation steps of `M`, all intermediate darts lying
outside `H`. -/
def RunTo (M : SphericalMap n) (H : SimpleGraph (Fin n)) (d e : M.Dart) : Prop :=
  ∃ k, 0 < k ∧ (⇑M.rotation.next)^[k] d = e ∧
    ∀ j, 0 < j → j < k → ¬ H.Adj ((⇑M.rotation.next)^[j] d).fst ((⇑M.rotation.next)^[j] d).snd

theorem RunTo.mono {M : SphericalMap n} {H H' : SimpleGraph (Fin n)} (hle : H ≤ H')
    {d e : M.Dart} (r : RunTo M H' d e) : RunTo M H d e := by
  obtain ⟨k, hk, he, hj⟩ := r
  exact ⟨k, hk, he, fun j h0 h1 hadj => hj j h0 h1 (hle hadj)⟩

theorem RunTo.trans {M : SphericalMap n} {H : SimpleGraph (Fin n)} {d e f : M.Dart}
    (r1 : RunTo M H d e) (he : ¬ H.Adj e.fst e.snd) (r2 : RunTo M H e f) : RunTo M H d f := by
  obtain ⟨k, hk, hde, hj⟩ := r1
  obtain ⟨l, hl, hef, hj'⟩ := r2
  refine ⟨l + k, by omega, by rw [Function.iterate_add_apply, hde, hef], ?_⟩
  intro j h0 h1
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact hj j h0 hjk
  · subst hjk; rw [hde]; exact he
  · have : (⇑M.rotation.next)^[j] d = (⇑M.rotation.next)^[j - k] e := by
      rw [← hde, ← Function.iterate_add_apply]; congr 1; omega
    rw [this]; exact hj' (j - k) (by omega) (by omega)

theorem erasePoint_hit {α : Type*} (σ : Equiv.Perm α) (a z : α) (hz : σ z = a) :
    σ.erasePoint a z = σ a := by
  classical
  simp only [Equiv.Perm.erasePoint, Equiv.Perm.mul_apply, hz, Equiv.swap_apply_left]

theorem erasePoint_miss {α : Type*} (σ : Equiv.Perm α) (a z : α) (hz : z ≠ a)
    (hσ : σ z ≠ a) : σ.erasePoint a z = σ z := by
  classical
  simp only [Equiv.Perm.erasePoint, Equiv.Perm.mul_apply]
  exact Equiv.swap_apply_of_ne_of_ne hσ (σ.injective.ne hz)

theorem eraseEdge_runTo (M : SphericalMap n) (a : M.Dart) (x : (M.eraseEdge a).Dart) :
    RunTo M (RotationSystem.eraseGraph a) (RotationSystem.eraseDart a x)
      (RotationSystem.eraseDart a ((M.eraseEdge a).rotation.next x)) := by
  classical
  set σ := M.rotation.next
  set y := RotationSystem.eraseDart a x
  have hya : y ≠ a ∧ y ≠ a.symm := ((RotationSystem.eraseDartEquiv a) x).property
  have hnext : RotationSystem.eraseDart a ((M.eraseEdge a).rotation.next x) =
      M.rotation.eraseNext a y := RotationSystem.eraseRotation_next _ _ _
  rw [hnext]
  have hfst : a.fst ≠ a.snd := a.adj.ne
  have hσa' : σ a.symm ≠ a := fun e => hfst (by
    have := congrArg (fun d : M.Dart => d.fst) e
    simp only [σ, M.rotation.next_fst] at this; exact this.symm)
  have hσaa' : σ a ≠ a.symm := fun e => hfst (by
    have := congrArg (fun d : M.Dart => d.fst) e
    simp only [σ, M.rotation.next_fst] at this; exact this)
  have hdist : a ≠ a.symm := RotationSystem.dart_ne_symm a
  have not_a : ¬ (RotationSystem.eraseGraph a).Adj a.fst a.snd := fun h => h.2 rfl
  have not_a' : ¬ (RotationSystem.eraseGraph a).Adj a.symm.fst a.symm.snd := fun h => h.2 Sym2.eq_swap
  have h1a' : (σ.erasePoint a) a.symm = σ a.symm := erasePoint_miss _ _ _ hdist.symm hσa'
  change RunTo M _ y (((σ.erasePoint a).erasePoint a.symm) y)
  by_cases e1 : σ y = a
  · have s1 : σ.erasePoint a y = σ a := erasePoint_hit _ _ _ e1
    rw [erasePoint_miss _ _ _ hya.2 (s1 ▸ hσaa'), s1]
    refine ⟨2, by norm_num, by rw [Function.iterate_succ_apply', Function.iterate_one, e1], ?_⟩
    intro j h0 h1; obtain rfl : j = 1 := by omega
    rw [Function.iterate_one, e1]; exact not_a
  · have s1 : σ.erasePoint a y = σ y := erasePoint_miss _ _ _ hya.1 e1
    by_cases e2 : σ y = a.symm
    · rw [erasePoint_hit _ _ _ (s1 ▸ e2), h1a']
      refine ⟨2, by norm_num, by rw [Function.iterate_succ_apply', Function.iterate_one, e2], ?_⟩
      intro j h0 h1; obtain rfl : j = 1 := by omega
      rw [Function.iterate_one, e2]; exact not_a'
    · rw [erasePoint_miss _ _ _ hya.2 (s1 ▸ e2), s1]
      exact ⟨1, by norm_num, by rw [Function.iterate_one], fun _ h0 h1 => by omega⟩

/-- A dart of a spanning subgraph, viewed in the ambient map. -/
def liftDart {M : SphericalMap n} {G : SimpleGraph (Fin n)} (hle : G ≤ M.graph)
    (d : G.Dart) : M.Dart := ⟨d.toProd, hle d.adj⟩

theorem liftDart_injective {M : SphericalMap n} {G : SimpleGraph (Fin n)} (hle : G ≤ M.graph) :
    Function.Injective (liftDart (M := M) hle) := by
  intro _ _ h; apply Dart.ext; exact congrArg (fun d : M.Dart => d.toProd) h

theorem runTo_eraseEdge (M : SphericalMap n) (a : M.Dart) {H : SimpleGraph (Fin n)}
    (hH : H ≤ RotationSystem.eraseGraph a) (x : (M.eraseEdge a).Dart) :
    ∀ m, 0 < m →
      (∀ j, 0 < j → j < m → ¬ H.Adj ((⇑(M.eraseEdge a).rotation.next)^[j] x).fst
        ((⇑(M.eraseEdge a).rotation.next)^[j] x).snd) →
      RunTo M H (RotationSystem.eraseDart a x)
        (RotationSystem.eraseDart a ((⇑(M.eraseEdge a).rotation.next)^[m] x)) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using (eraseEdge_runTo M a x).mono hH
    · have r1 := ih hm (fun j h0 h1 => hj j h0 (by omega))
      have r2 := (eraseEdge_runTo M a ((⇑(M.eraseEdge a).rotation.next)^[m] x)).mono hH
      rw [← Function.iterate_succ_apply' (⇑(M.eraseEdge a).rotation.next)] at r2
      exact r1.trans (hj m hm (by omega)) r2

/-- Every spanning subgraph carries a spherical rotation whose successor is the first
subgraph dart along the ambient rotation. -/
theorem subgraph_tracked (M : SphericalMap n) (H : SimpleGraph (Fin n)) (hsub : H ≤ M.graph) :
    ∃ N : SphericalMap n, N.graph = H ∧ ∃ hle : N.graph ≤ M.graph,
      ∀ d : N.Dart, RunTo M H (liftDart hle d) (liftDart hle (N.rotation.next d)) := by
  classical
  generalize hk : Fintype.card M.graph.edgeSet = k
  induction k using Nat.strong_induction_on generalizing M H with
  | h k ih =>
    by_cases heq : M.graph = H
    · exact ⟨M, heq, le_rfl, fun d => ⟨1, by norm_num, by rw [Function.iterate_one]; rfl,
        fun _ h0 h1 => by omega⟩⟩
    · have hex : ∃ u v, M.Adj u v ∧ ¬ H.Adj u v := by
        by_contra hh; push Not at hh
        exact heq (le_antisymm (fun u v huv => hh u v huv) hsub)
      obtain ⟨u, v, huv, hnot⟩ := hex
      let a : M.Dart := ⟨(u, v), huv⟩
      let N' := M.eraseEdge a
      have hcount : Fintype.card N'.graph.edgeSet < k := by
        have hh := Fintype.card_congr (RotationSystem.eraseEdgeTotalEquiv a)
        simp only [Fintype.card_sum, Fintype.card_unit] at hh
        change Fintype.card N'.graph.edgeSet + 1 = Fintype.card M.graph.edgeSet at hh
        omega
      have hsub' : H ≤ N'.graph := by
        intro x y hxy
        refine ⟨hsub hxy, fun he => ?_⟩
        have hemem : s(x, y) ∈ H.edgeSet := hxy
        rw [he] at hemem
        exact hnot hemem
      obtain ⟨N, hN, hle', spec⟩ := ih _ hcount N' H hsub' rfl
      refine ⟨N, hN, fun x y h => (hle' h).1, fun d => ?_⟩
      obtain ⟨m, hm, hmd, hj⟩ := spec d
      have r := runTo_eraseEdge M a hsub' (liftDart hle' d) m hm hj
      rwa [hmd] at r

theorem runTo_first {M : SphericalMap n} {H : SimpleGraph (Fin n)} {d e : M.Dart}
    (h : RunTo M H d e) (hn : H.Adj (M.rotation.next d).fst (M.rotation.next d).snd) :
    e = M.rotation.next d := by
  obtain ⟨k, hk, hke, hj⟩ := h
  rcases Nat.lt_or_ge 1 k with h1 | h1
  · exact absurd (by simpa using hn) (hj 1 (by norm_num) h1)
  · obtain rfl : k = 1 := by omega
    simpa using hke.symm

section Sides
open RotationSystem CliqueLift

/-- `p q r` bound a face on one of the two sides of `pq`. -/
def Facial (T : SphericalMap n) (p q r : Fin n) : Prop := Nx T q p r ∨ Nx T p q r

/-- Every triangle of `T` bounds a face (`T` has no separating triangle). -/
def NoSep (T : SphericalMap n) : Prop :=
  ∀ x y z, T.Adj x y → T.Adj y z → T.Adj z x → Facial T x y z

/-- The number of non-isolated vertices. -/
noncomputable def supportSize (T : SphericalMap n) : ℕ :=
  (Finset.univ.filter fun x => 0 < T.graph.degree x).card

noncomputable def triInd (T : SphericalMap n) (p q r : Fin n) : T.graph.edgeSet → ZMod 2 := by
  classical
  exact fun e => (if e.val = s(p, q) then 1 else 0) + (if e.val = s(q, r) then 1 else 0) +
    (if e.val = s(r, p) then 1 else 0)

theorem incidence_single (T : SphericalMap n) {u v : Fin n} (huv : T.Adj u v) (x : Fin n) :
    (∑ e : T.graph.edgeSet,
      if x ∈ e.val then (if e.val = s(u, v) then (1 : ZMod 2) else 0) else 0) =
      if x = u ∨ x = v then 1 else 0 := by
  classical
  let e0 : T.graph.edgeSet := ⟨s(u, v), huv⟩
  have h : ∀ e : T.graph.edgeSet,
      (if x ∈ e.val then (if e.val = s(u, v) then (1 : ZMod 2) else 0) else 0) =
        if e = e0 then (if x = u ∨ x = v then 1 else 0) else 0 := by
    intro e
    by_cases he : e = e0
    · subst he; simp [e0, Sym2.mem_iff]
    · simp [he, show e.val ≠ s(u, v) from fun h => he (Subtype.ext h)]
  rw [Finset.sum_congr rfl (fun e _ => h e), Finset.sum_ite_eq' Finset.univ e0]
  simp

theorem triInd_even (T : SphericalMap n) {p q r : Fin n} (hpq : T.Adj p q) (hqr : T.Adj q r)
    (hrp : T.Adj r p) : IsEven T (triInd T p q r) := by
  classical
  intro x
  change ∑ e : T.graph.edgeSet, (if x ∈ e.val then triInd T p q r e else 0) = 0
  have split : ∀ e : T.graph.edgeSet, (if x ∈ e.val then triInd T p q r e else 0) =
      (if x ∈ e.val then (if e.val = s(p, q) then (1 : ZMod 2) else 0) else 0) +
      (if x ∈ e.val then (if e.val = s(q, r) then (1 : ZMod 2) else 0) else 0) +
      (if x ∈ e.val then (if e.val = s(r, p) then (1 : ZMod 2) else 0) else 0) := by
    intro e; unfold triInd; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun e _ => split e), Finset.sum_add_distrib, Finset.sum_add_distrib,
    incidence_single T hpq, incidence_single T hqr, incidence_single T hrp]
  have h1 := hpq.ne; have h2 := hqr.ne; have h3 := hrp.ne
  by_cases xp : x = p
  · subst xp; simp [h1, h3.symm]; decide
  · by_cases xq : x = q
    · subst xq; simp [xp, h2]; decide
    · by_cases xr : x = r
      · subst xr; simp [xp, xq]; decide
      · simp [xp, xq, xr]

def TriPotential (T : SphericalMap n) (p q r : Fin n) (c : T.Face → ZMod 2) : Prop :=
  ∀ d : T.Dart, triInd T p q r (edgeOfDart d) = c (T.faceOf d) + c (T.faceOf d.symm)

theorem exists_triPotential (T : SphericalMap n) {p q r : Fin n} (hpq : T.Adj p q)
    (hqr : T.Adj q r) (hrp : T.Adj r p) : ∃ c, TriPotential T p q r c :=
  T.fills _ (triInd_even T hpq hqr hrp)

theorem faceOf_next (T : SphericalMap n) (d : T.Dart) :
    T.faceOf (T.rotation.next d) = T.faceOf d.symm := by
  simpa only [RotationSystem.face_next_apply, Dart.symm_symm] using
    T.rotation.face_of_face_next d.symm

theorem faceNext_face {T : SphericalMap n} (d : T.Dart) :
    T.faceOf (T.rotation.faceNext d) = T.faceOf d :=
  T.rotation.face_of_face_next d

theorem triInd_off (T : SphericalMap n) {p q r : Fin n} (d : T.Dart)
    (hx : d.fst ≠ p ∧ d.fst ≠ q ∧ d.fst ≠ r) : triInd T p q r (edgeOfDart d) = 0 := by
  classical
  have m : d.fst ∈ (edgeOfDart d).val := Sym2.mem_mk_left _ _
  have n1 : (edgeOfDart d).val ≠ s(p, q) := fun h => by
    rw [h, Sym2.mem_iff] at m; exact m.elim hx.1 hx.2.1
  have n2 : (edgeOfDart d).val ≠ s(q, r) := fun h => by
    rw [h, Sym2.mem_iff] at m; exact m.elim hx.2.1 hx.2.2
  have n3 : (edgeOfDart d).val ≠ s(r, p) := fun h => by
    rw [h, Sym2.mem_iff] at m; exact m.elim hx.2.2 hx.1
  simp [triInd, n1, n2, n3]

lemma zmod2_swap : ∀ a b t : ZMod 2, t = a + b → b = t + a := by decide

theorem iterate_next_fst (T : SphericalMap n) (k : ℕ) (d : T.Dart) :
    ((⇑T.rotation.next)^[k] d).fst = d.fst := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', T.rotation.next_fst, ih]

theorem side_const (T : SphericalMap n) {p q r : Fin n} {c : T.Face → ZMod 2}
    (hc : TriPotential T p q r c) {x : Fin n} (hx : x ≠ p ∧ x ≠ q ∧ x ≠ r)
    (d e : T.Dart) (hd : d.fst = x) (he : e.fst = x) :
    c (T.faceOf d) = c (T.faceOf e) := by
  obtain ⟨k, hk⟩ := T.rotation.cyclic d e (hd.trans he.symm)
  rw [← hk]; clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', faceOf_next]
    set y := (⇑T.rotation.next)^[k] d
    have hy : y.fst = x := (iterate_next_fst T k d).trans hd
    have := zmod2_swap _ _ _ (hc y)
    rw [triInd_off T y (hy ▸ hx), zero_add] at this
    rw [this, ih]

def OnSide (T : SphericalMap n) (c : T.Face → ZMod 2) (b : ZMod 2) (x : Fin n) : Prop :=
  ∀ d : T.Dart, d.fst = x → c (T.faceOf d) = b

theorem onSide_of_dart (T : SphericalMap n) {p q r : Fin n} {c : T.Face → ZMod 2}
    (hc : TriPotential T p q r c) {x : Fin n} (hx : x ≠ p ∧ x ≠ q ∧ x ≠ r) (d : T.Dart)
    (hd : d.fst = x) : OnSide T c (c (T.faceOf d)) x :=
  fun e he => (side_const T hc hx d e hd he).symm

theorem onSide_adj (T : SphericalMap n) {p q r : Fin n} {c : T.Face → ZMod 2}
    (hc : TriPotential T p q r c) {x y : Fin n} (hx : x ≠ p ∧ x ≠ q ∧ x ≠ r)
    (hy : y ≠ p ∧ y ≠ q ∧ y ≠ r) (hxy : T.Adj x y) {b : ZMod 2} (h : OnSide T c b x) :
    OnSide T c b y := by
  let d : T.Dart := ⟨(x, y), hxy⟩
  have := zmod2_swap _ _ _ (hc d)
  rw [triInd_off T d hx, zero_add, h d rfl] at this
  exact this ▸ onSide_of_dart T hc hy d.symm rfl

theorem exists_onSide (T : SphericalMap n) (htri : T.Triangulated) {p q r : Fin n}
    (hpq : T.Adj p q) (hqr : T.Adj q r) (hrp : T.Adj r p) (hnf : ¬ Facial T p q r)
    {c : T.Face → ZMod 2} (hc : TriPotential T p q r c) (b : ZMod 2) :
    ∃ z, (z ≠ p ∧ z ≠ q ∧ z ≠ r) ∧ (∃ y, T.Adj z y) ∧ OnSide T c b z := by
  classical
  have h1 := hpq.ne; have h2 := hqr.ne; have h3 := hrp.ne
  let d0 : T.Dart := ⟨(p, q), hpq⟩
  have hjump : c (T.faceOf d0) + c (T.faceOf d0.symm) = 1 := by
    rw [← hc d0]
    have n2 : s(p, q) ≠ s(q, r) := fun h => by
      rw [Sym2.eq_iff] at h; exact h.elim (fun h => h1 h.1) (fun h => h3 h.1.symm)
    have n3 : s(p, q) ≠ s(r, p) := fun h => by
      rw [Sym2.eq_iff] at h; exact h.elim (fun h => h3 h.1.symm) (fun h => h2 h.2)
    simp [triInd, d0, edgeOfDart, Dart.edge, n2, n3]
  have third : ∀ (u v : Fin n) (huv : T.Adj u v),
      (u = p ∧ v = q ∨ u = q ∧ v = p) →
      ∃ z, (z ≠ p ∧ z ≠ q ∧ z ≠ r) ∧ (∃ y, T.Adj z y) ∧
        OnSide T c (c (T.faceOf ⟨(u, v), huv⟩)) z := by
    intro u v huv huv'
    let z := (T.rotation.next ⟨(v, u), huv.symm⟩).snd
    have hN : Nx T v u z := ⟨huv.symm, rfl⟩
    obtain ⟨hzv, _⟩ := nx_tri htri hN
    have hzr : z ≠ r := fun e => hnf (by
      rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl (e ▸ hN), Or.inr (e ▸ hN)])
    have hz : z ≠ p ∧ z ≠ q ∧ z ≠ r := by
      rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨(nx_adj_right hzv).ne, (nx_adj_right hN).ne.symm, hzr⟩,
              ⟨(nx_adj_right hN).ne.symm, (nx_adj_right hzv).ne, hzr⟩]
    obtain ⟨_, hvz, e1⟩ := nx_dart hN
    obtain ⟨_, hzu', e2⟩ := nx_dart hzv
    have hface : T.faceOf ⟨(z, u), hzu'⟩ = T.faceOf ⟨(u, v), huv⟩ := by
      have f1 := T.rotation.face_of_face_next (⟨(u, v), huv⟩ : T.Dart)
      have f2 := T.rotation.face_of_face_next (⟨(v, z), hvz⟩ : T.Dart)
      simp only [RotationSystem.face_next_apply] at f1 f2
      change T.rotation.faceOf (T.rotation.next ⟨(v, u), huv.symm⟩) = _ at f1
      change T.rotation.faceOf (T.rotation.next ⟨(z, v), hvz.symm⟩) = _ at f2
      rw [e1] at f1; rw [e2] at f2
      exact f2.trans f1
    exact ⟨z, hz, ⟨u, hzu'⟩, hface ▸ onSide_of_dart T hc hz ⟨(z, u), hzu'⟩ rfl⟩
  rcases (show ∀ a : ZMod 2, a = b ∨ a + 1 = b by decide +revert) (c (T.faceOf d0)) with e | e
  · obtain ⟨z, hz, hy, hs⟩ := third p q hpq (Or.inl ⟨rfl, rfl⟩)
    exact ⟨z, hz, hy, e ▸ hs⟩
  · obtain ⟨z, hz, hy, hs⟩ := third q p hpq.symm (Or.inr ⟨rfl, rfl⟩)
    have : c (T.faceOf ⟨(q, p), hpq.symm⟩) = b := by
      change c (T.faceOf d0.symm) = b
      rw [zmod2_swap _ _ _ hjump.symm, ← e]; ring
    exact ⟨z, hz, hy, this ▸ hs⟩

def keep (T : SphericalMap n) (c : T.Face → ZMod 2) (b : ZMod 2) (p q r : Fin n) :
    Set (Fin n) := {x | x = p ∨ x = q ∨ x = r ∨ OnSide T c b x}

def triSet (p q r : Fin n) : Set (Fin n) := {x | x = p ∨ x = q ∨ x = r}

theorem inF_keep {T : SphericalMap n} {p q r : Fin n} {c : T.Face → ZMod 2} {b : ZMod 2}
    {x : Fin n} (hx : x = p ∨ x = q ∨ x = r) : x ∈ keep T c b p q r := by
  rcases hx with h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]

theorem keep_nbr {T : SphericalMap n} {p q r : Fin n} {c : T.Face → ZMod 2} {b : ZMod 2}
    (hc : TriPotential T p q r c) {x y : Fin n} (hx : x ∈ keep T c b p q r)
    (hxoff : x ≠ p ∧ x ≠ q ∧ x ≠ r) (hxy : T.Adj x y) : y ∈ keep T c b p q r := by
  have hon : OnSide T c b x := by
    rcases hx with h | h | h | h
    exacts [absurd h hxoff.1, absurd h hxoff.2.1, absurd h hxoff.2.2, h]
  by_cases hy : y ≠ p ∧ y ≠ q ∧ y ≠ r
  · exact Or.inr (Or.inr (Or.inr (onSide_adj T hc hxoff hy hxy hon)))
  · simp only [not_and_or, not_not] at hy
    exact inF_keep hy

theorem keep_boundary {T : SphericalMap n} {p q r : Fin n} {c : T.Face → ZMod 2} {b : ZMod 2}
    (hc : TriPotential T p q r c) :
    Boundary T.graph (keep T c b p q r) (triSet p q r) := by
  refine ⟨fun _ hx => inF_keep hx, fun u w hu hw huw => ?_⟩
  by_contra hoff
  have hoff' : u ≠ p ∧ u ≠ q ∧ u ≠ r := by
    have : ¬ (u = p ∨ u = q ∨ u = r) := hoff
    tauto
  exact hw (keep_nbr hc hu hoff' huw)

theorem dropped_degree {T : SphericalMap n} {p q r : Fin n} {c : T.Face → ZMod 2} {b : ZMod 2}
    {N : SphericalMap n} (hN : N.graph = sideGraph T.graph (keep T c b p q r)) {x : Fin n}
    (hx : x ∉ keep T c b p q r) : N.graph.degree x = 0 := by
  rw [← card_neighborSet_eq_degree, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨y, hy⟩ => ?_⟩
  have : N.graph.Adj x y := hy
  rw [hN] at this
  exact hx this.2.1

end Sides

end SimpleGraph.SphericalMap
