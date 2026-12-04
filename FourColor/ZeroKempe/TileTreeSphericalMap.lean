import G132SphericalMap
import ZeroKempeObstruction
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.SphericalDelete
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.OccToRing

/-!
# TileTreeSphericalMap: Inductive Spherical Embedding of Every `TileTree K` & Tracked Deletion

Constructs an explicit `SimpleGraph.SphericalMap (8 * K + 4)` for every `T : TileTree K`
(isomorphic to `TileTree.graph T`), with:
1. Outer `RingFace` `tileTree_R_out` of length `2 * (K + 2)` on `.inl 0, …, .inl (2*(K+2)-1)`.
2. All `14 * K + 2` inner faces triangular, yielding `Nat.card R.Face = 14 * K + 3` and
   `Nat.card G.edgeSet = 22 * K + 5`, hence `R.Fills` via `FourColor.Main.fills_of_euler_fin`.
3. Exact local rotation tables at every interior vertex `.inr (t, j)` matching `T_6` (or its
   reflection on glued leaf tiles, which preserves `G132`'s global orientation under `embedTile132Fun`).
4. General tracked subgraph deletion `subgraph_closed_tracked` built from `SphericalMap.eraseEdge`,
   preserving `Fills` and exact `RunTo` rotation tracking.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FourColor.ZeroKempe.TileTreeSphericalMap

open SimpleGraph SimpleGraph.RotationSystem SimpleGraph.SphericalMap
open FourColor.ZeroKempeObstruction
open scoped BigOperators

/-! ## 1. Tracked Subgraph Deletion (`subgraph_closed_tracked`) -/

private theorem eraseNext_step_or_two {n : ℕ} {G : SimpleGraph (Fin n)} (R : RotationSystem G)
    (a d : G.Dart) (hd1 : d ≠ a) (hd2 : d ≠ a.symm) :
    (R.eraseNext a d = R.next d ∧ R.next d ≠ a ∧ R.next d ≠ a.symm) ∨
    (R.eraseNext a d = R.next (R.next d) ∧ (R.next d = a ∨ R.next d = a.symm)) := by
  classical
  have hfst_ne : a.fst ≠ a.symm.fst := fun h => G.loopless.irrefl a.fst (by
    have h1 : a.fst = a.snd := h
    have hadj := a.adj
    rw [← h1] at hadj
    exact hadj)
  have h1 : ∀ (σ : Equiv.Perm G.Dart) (p z : G.Dart), z ≠ p →
      Equiv.Perm.erasePoint σ p z = if σ z = p then σ (σ z) else σ z := by
    intro σ p z hz
    unfold Equiv.Perm.erasePoint
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    have hne : σ z ≠ σ p := σ.injective.ne hz
    by_cases hzp : σ z = p
    · rw [ite_eq_left hzp, ite_eq_left hzp, hzp]
    · rw [ite_eq_right hzp, ite_eq_right hne, ite_eq_right hzp]
  have hne_both : ∀ x : G.Dart, ¬ (x = a ∧ R.next x = a.symm) ∧
      ¬ (x = a.symm ∧ R.next x = a) := by
    intro x
    constructor
    · rintro ⟨hx, h2⟩
      apply hfst_ne
      calc a.fst = x.fst := congrArg (fun z : G.Dart => z.fst) hx.symm
        _ = (R.next x).fst := (R.next_fst x).symm
        _ = a.symm.fst := congrArg (fun z : G.Dart => z.fst) h2
    · rintro ⟨hx, h2⟩
      apply hfst_ne
      calc a.fst = (R.next x).fst := congrArg (fun z : G.Dart => z.fst) h2.symm
        _ = x.fst := R.next_fst x
        _ = a.symm.fst := congrArg (fun z : G.Dart => z.fst) hx
  unfold RotationSystem.eraseNext
  rw [h1 (R.next.erasePoint a) a.symm d hd2, h1 R.next a d hd1]
  by_cases hda : R.next d = a
  · right
    have hna : R.next (R.next d) ≠ a.symm := fun h => (hne_both (R.next d)).1 ⟨hda, h⟩
    rw [ite_eq_left hda, ite_eq_right hna]
    exact ⟨rfl, Or.inl hda⟩
  · rw [ite_eq_right hda]
    by_cases hds : R.next d = a.symm
    · right
      rw [ite_eq_left hds, h1 R.next a (R.next d) hda]
      have hna : R.next (R.next d) ≠ a := fun h => (hne_both (R.next d)).2 ⟨hds, h⟩
      rw [ite_eq_right hna]
      exact ⟨rfl, Or.inr hds⟩
    · left
      rw [ite_eq_right hds]
      exact ⟨rfl, hda, hds⟩

/-- **Tracked Subgraph Deletion**: Every spanning subgraph `H ≤ M.graph` admits a `SphericalMap` `N`
with `N.graph = H` whose rotation tracks `M.rotation.next` by skipping deleted darts. -/
theorem subgraph_closed_tracked {n : ℕ} (M : SphericalMap n) (H : SimpleGraph (Fin n))
    (hsub : H ≤ M.graph) :
    ∃ (N : SphericalMap n) (hN : N.graph = H),
      ∀ (d : N.Dart), ∃ k : ℕ, 0 < k ∧
        ((M.rotation.next^[k] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).toProd = (N.rotation.next d).toProd) ∧
        (∀ j, 0 < j → j < k →
          ¬ H.Adj (M.rotation.next^[j] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).fst
                  (M.rotation.next^[j] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).snd) := by
  classical
  generalize hk : Fintype.card M.graph.edgeSet = c
  induction c using Nat.strong_induction_on generalizing M H with
  | h c ih =>
    by_cases heq : M.graph = H
    · exact ⟨M, heq, fun d => ⟨1, by omega, by simp only [Function.iterate_one], fun j hj1 hj2 => by omega⟩⟩
    · have hex : ∃ u v, M.Adj u v ∧ ¬ H.Adj u v := by
        by_contra h
        push Not at h
        exact heq (le_antisymm (fun u v huv => h u v huv) hsub)
      obtain ⟨u, v, huv, hnot⟩ := hex
      let a : M.Dart := ⟨(u, v), huv⟩
      let M1 := M.eraseEdge a
      have hcount : Fintype.card M1.graph.edgeSet < c := by
        have hh := Fintype.card_congr (RotationSystem.eraseEdgeTotalEquiv a)
        simp only [Fintype.card_sum, Fintype.card_unit] at hh
        change Fintype.card M1.graph.edgeSet + 1 = Fintype.card M.graph.edgeSet at hh
        omega
      have hsub1 : H ≤ M1.graph := by
        intro x y hxy
        refine ⟨hsub hxy, ?_⟩
        intro he
        have hm : s(x, y) ∈ H.edgeSet := hxy
        rw [he] at hm
        exact hnot hm
      obtain ⟨N, hN, htr⟩ := ih _ hcount M1 H hsub1 rfl
      refine ⟨N, hN, fun d => ?_⟩
      obtain ⟨k1, hk1, hprod1, hskip1⟩ := htr d
      -- Lift every step of M1.rotation.next into 1 or 2 steps of M.rotation.next skipping only a / a.symm
      have hnot_a : ¬ H.Adj a.fst a.snd := hnot
      have hnot_as : ¬ H.Adj a.symm.fst a.symm.snd := fun h => hnot h.symm
      have hlift_iter : ∀ (m : ℕ) (x : M1.Dart),
          (∀ j, 0 < j → j < m →
            ¬ H.Adj (M1.rotation.next^[j] x).fst (M1.rotation.next^[j] x).snd) →
          ∃ m' : ℕ, (m = 0 → m' = 0) ∧ (0 < m → 0 < m') ∧
            M.rotation.next^[m'] (eraseDart a x) = eraseDart a (M1.rotation.next^[m] x) ∧
            (∀ j, 0 < j → j < m' →
              ¬ H.Adj (M.rotation.next^[j] (eraseDart a x)).fst
                      (M.rotation.next^[j] (eraseDart a x)).snd) := by
        intro m
        induction m with
        | zero =>
          intro x _
          exact ⟨0, fun _ => rfl, fun h => by omega, rfl, fun j h1 h2 => by omega⟩
        | succ m ihm =>
          intro x hsk
          have hsk_tail : ∀ j, 0 < j → j < m →
              ¬ H.Adj (M1.rotation.next^[j] (M1.rotation.next x)).fst
                      (M1.rotation.next^[j] (M1.rotation.next x)).snd := by
            intro j hj1 hj2
            have h := hsk (j + 1) (by omega) (by omega)
            rwa [Function.iterate_succ_apply] at h
          obtain ⟨m', hm0, hmpos, heq', hsk'⟩ := ihm (M1.rotation.next x) hsk_tail
          have hx_ne : eraseDart a x ≠ a ∧ eraseDart a x ≠ a.symm :=
            ((eraseDartEquiv a) x).property
          have hstep := eraseNext_step_or_two M.rotation a (eraseDart a x) hx_ne.1 hx_ne.2
          have hnx : eraseDart a (M1.rotation.next x) = M.rotation.eraseNext a (eraseDart a x) :=
            M.rotation.eraseRotation_next a x
          rcases hstep with ⟨hs1, _, _⟩ | ⟨hs2, ha_or⟩
          · refine ⟨m' + 1, fun h => by omega, fun _ => by omega, ?_, ?_⟩
            · rw [Function.iterate_succ_apply, ← hs1, ← hnx, heq', ← Function.iterate_succ_apply]
            · intro j hj1 hj2
              cases j with
              | zero => omega
              | succ j' =>
                rw [Function.iterate_succ_apply, ← hs1, ← hnx]
                by_cases hj0 : j' = 0
                · subst hj0
                  have hm_pos : 0 < m := by
                    by_contra hm0'
                    have : m = 0 := by omega
                    have := hm0 this; omega
                  have h1' := hsk 1 (by omega) (by omega)
                  simp only [Function.iterate_one] at h1'
                  simpa only [Function.iterate_zero, id_eq, eraseDart] using h1'
                · exact hsk' j' (by omega) (by omega)
          · refine ⟨m' + 2, fun h => by omega, fun _ => by omega, ?_, ?_⟩
            · rw [show m' + 2 = m' + 1 + 1 by omega, Function.iterate_succ_apply,
                Function.iterate_succ_apply, ← hs2, ← hnx, heq', ← Function.iterate_succ_apply]
            · intro j hj1 hj2
              by_cases hj1' : j = 1
              · subst hj1'
                simp only [Function.iterate_one]
                rcases ha_or with ha1 | ha2
                · rw [ha1]; exact hnot_a
                · rw [ha2]; exact hnot_as
              · have hge2 : 2 ≤ j := by omega
                obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
                rw [show j' + 2 = j' + 1 + 1 by omega, Function.iterate_succ_apply,
                  Function.iterate_succ_apply, ← hs2, ← hnx]
                by_cases hj0 : j' = 0
                · subst hj0
                  have hm_pos : 0 < m := by
                    by_contra hm0'
                    have : m = 0 := by omega
                    have := hm0 this; omega
                  have h1' := hsk 1 (by omega) (by omega)
                  simp only [Function.iterate_one] at h1'
                  simpa only [Function.iterate_zero, id_eq, eraseDart] using h1'
                · exact hsk' j' (by omega) (by omega)
      let x0 : M1.Dart := ⟨d.toProd, hsub1 (hN ▸ d.adj)⟩
      obtain ⟨k', _, hk'pos, heq', hsk'⟩ := hlift_iter k1 x0 hskip1
      refine ⟨k', hk'pos hk1, ?_, ?_⟩
      · have hd_eq : (⟨d.toProd, hsub (hN ▸ d.adj)⟩ : M.Dart) = eraseDart a x0 := rfl
        rw [hd_eq, heq']
        exact hprod1
      · intro j hj1 hj2
        exact hsk' j hj1 hj2

/-- Uniqueness of tracked `next` (first surviving dart along `M.rotation.next`). -/
theorem tracked_next_eq {n : ℕ} {M N : SphericalMap n} {H : SimpleGraph (Fin n)}
    (hsub : H ≤ M.graph) (hN : N.graph = H)
    (htrack : ∀ (d : N.Dart), ∃ k : ℕ, 0 < k ∧
      ((M.rotation.next^[k] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).toProd = (N.rotation.next d).toProd) ∧
      (∀ j, 0 < j → j < k →
        ¬ H.Adj (M.rotation.next^[j] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).fst
                (M.rotation.next^[j] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).snd))
    (d : N.Dart) {k : ℕ} (hk : 0 < k)
    (hland : H.Adj (M.rotation.next^[k] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).fst
                   (M.rotation.next^[k] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).snd)
    (hskip : ∀ j, 0 < j → j < k →
      ¬ H.Adj (M.rotation.next^[j] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).fst
              (M.rotation.next^[j] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).snd) :
    (N.rotation.next d).toProd = (M.rotation.next^[k] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).toProd := by
  obtain ⟨k', hk', hprod', hskip'⟩ := htrack d
  have hland' : H.Adj (M.rotation.next^[k'] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).fst
                      (M.rotation.next^[k'] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).snd := by
    have h1 : (M.rotation.next^[k'] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).fst = (N.rotation.next d).fst :=
      congrArg Prod.fst hprod'
    have h2 : (M.rotation.next^[k'] ⟨d.toProd, hsub (hN ▸ d.adj)⟩).snd = (N.rotation.next d).snd :=
      congrArg Prod.snd hprod'
    rw [h1, h2]
    exact hN ▸ (N.rotation.next d).adj
  rcases lt_trichotomy k' k with hlt | heq | hgt
  · exact absurd hland' (hskip k' hk' hlt)
  · subst heq; exact hprod'.symm
  · exact absurd hland (hskip' k hk hgt)

/-! ## 2. `T_6` Local Cyclic Rotation Tables (Base & Reflected Glued Leaf) -/

/-- Oriented cyclic neighbor lists of `T_6` (matching `G132` tile 0 orientation; outer ring `0→1→2→3→4→5→0`). -/
def t6CyclicNbrs : Array (Array (Fin 12)) := #[
  #[6, 11, 5, 1, 9],
  #[0, 2, 9],
  #[7, 9, 1, 3, 10],
  #[2, 4, 10],
  #[8, 10, 3, 5, 11],
  #[0, 11, 4],
  #[0, 9, 7, 8, 11],
  #[2, 10, 8, 6, 9],
  #[4, 11, 6, 7, 10],
  #[0, 1, 2, 7, 6],
  #[2, 3, 4, 8, 7],
  #[0, 6, 8, 4, 5]
]

/-- Reversed cyclic neighbor lists of `T_6` (used for glued leaf tiles in `TileTree.step`, where
`leafVert` reverses outer-ring orientation `0 → 5 → 4 → 3 → 2`, matching `G132` via reflection `σ`). -/
def t6CyclicNbrsRev : Array (Array (Fin 12)) :=
  t6CyclicNbrs.map Array.reverse

private def idxInArr12 (arr : Array (Fin 12)) (x : Fin 12) : ℕ :=
  let rec go (i : ℕ) : ℕ :=
    if h : i < arr.size then
      if arr[i] == x then i else go (i + 1)
    else 0
  go 0

def t6NextNbr (u v : Fin 12) : Fin 12 :=
  let arr := t6CyclicNbrs.getD u.val #[]
  arr.getD ((idxInArr12 arr v + 1) % arr.size) 0

def t6PrevNbr (u v : Fin 12) : Fin 12 :=
  let arr := t6CyclicNbrs.getD u.val #[]
  arr.getD ((idxInArr12 arr v + arr.size - 1) % arr.size) 0

def t6NextNbrRev (u v : Fin 12) : Fin 12 :=
  t6PrevNbr u v

def t6PrevNbrRev (u v : Fin 12) : Fin 12 :=
  t6NextNbr u v

private def t6NextNbrN : ℕ → Fin 12 → Fin 12 → Fin 12
  | 0, _, v => v
  | k + 1, u, v => t6NextNbrN k u (t6NextNbr u v)

private def t6FaceStep (u v : Fin 12) : Fin 12 × Fin 12 :=
  (v, t6NextNbr v u)

private def t6FaceStepRev (u v : Fin 12) : Fin 12 × Fin 12 :=
  (v, t6NextNbrRev v u)

private def t6IsOuterDart (u v : Fin 12) : Bool :=
  u.val < 6 && v.val == (u.val + 1) % 6

private def t6IsInnerLeafDart (a b : Fin 12) : Bool :=
  TileTree.leafEdgeBool a b &&
  !((a == 0 && b == 5) || (a == 5 && b == 4) || (a == 4 && b == 3) || (a == 3 && b == 2) ||
    (a == 9 && b == 0) || (a == 0 && b == 9) || (a == 9 && b == 2) || (a == 2 && b == 9) ||
    (a == 9 && b == 1) || (a == 1 && b == 9))

theorem t6_rot_core :
    ∀ u v : Fin 12, t6AdjBool u v = true →
      t6AdjBool u (t6NextNbr u v) = true ∧
      t6AdjBool u (t6PrevNbr u v) = true ∧
      t6PrevNbr u (t6NextNbr u v) = v ∧
      t6NextNbr u (t6PrevNbr u v) = v ∧
      (∀ w : Fin 12, t6AdjBool u w = true → ∃ k : Fin 5, t6NextNbrN k.val u v = w) ∧
      (t6IsOuterDart u v = false →
        t6FaceStep (t6FaceStep (t6FaceStep u v).1 (t6FaceStep u v).2).1
                   (t6FaceStep (t6FaceStep u v).1 (t6FaceStep u v).2).2 = (u, v) ∧
        t6FaceStep u v ≠ (u, v)) := by
  decide +kernel

theorem t6_rot_outer :
    ∀ i : Fin 6,
      t6AdjBool ⟨i.val, by omega⟩ ⟨(i.val + 1) % 6, by omega⟩ = true ∧
      t6NextNbr ⟨i.val, by omega⟩ ⟨(i.val + 5) % 6, by omega⟩ = ⟨(i.val + 1) % 6, by omega⟩ := by
  decide +kernel

private def t6LeafSafeStep (a b : Fin 12) : Bool :=
  TileTree.leafEdgeBool a b &&
  !(b == 1) && !(b == 0 && a == 9) && !(b == 2 && a == 3)

theorem t6_rot_inner_leaf_tri :
    ∀ a b : Fin 12, t6IsInnerLeafDart a b = true →
      t6NextNbrRev (t6NextNbrRev b a) b = a ∧
      t6NextNbrRev a (t6NextNbrRev b a) = b ∧
      t6LeafSafeStep a b = true ∧
      t6LeafSafeStep b (t6NextNbrRev b a) = true ∧
      t6LeafSafeStep (t6NextNbrRev b a) a = true := by
  decide +kernel

theorem t6_leafEdge_symm : ∀ a b : Fin 12, TileTree.leafEdgeBool a b = TileTree.leafEdgeBool b a := by
  decide +kernel

theorem t6_leafEdge_ge3 : ∀ a b : Fin 12, TileTree.leafEdgeBool a b = true → 3 ≤ a.val ∨ 3 ≤ b.val := by
  decide +kernel

theorem t6_leafEdge_0_nbrs : ∀ b : Fin 12, TileTree.leafEdgeBool 0 b = true ↔ (b = 5 ∨ b = 11 ∨ b = 6 ∨ b = 9) := by
  decide +kernel

theorem t6_leafEdge_1_nbrs : ∀ b : Fin 12, TileTree.leafEdgeBool 1 b = true ↔ b = 9 := by
  decide +kernel

theorem t6_leafEdge_2_nbrs : ∀ b : Fin 12, TileTree.leafEdgeBool 2 b = true ↔ (b = 9 ∨ b = 7 ∨ b = 10 ∨ b = 3) := by
  decide +kernel

theorem t6_leafEdge_count :
    (Finset.univ.filter (fun p : Fin 12 × Fin 12 => p.1.val < p.2.val ∧ TileTree.leafEdgeBool p.1 p.2 = true)).card = 25 := by
  decide +kernel

/-- Leaf edges among `{3..11}` have identical neighbors to `T_6` (no missing neighbors). -/
theorem t6_rot_leaf_full :
    ∀ a : Fin 12, 3 ≤ a.val → ∀ b : Fin 12,
      TileTree.leafEdgeBool a b = t6AdjBool a b := by
  decide +kernel

/-- Exact cyclic orbit property for `t6NextNbrRev` on vertices `{3..11}` (and `9`). -/
private def t6NextNbrRevN : ℕ → Fin 12 → Fin 12 → Fin 12
  | 0, _, v => v
  | k + 1, u, v => t6NextNbrRevN k u (t6NextNbrRev u v)

theorem t6_rot_rev_core :
    ∀ u v : Fin 12, t6AdjBool u v = true →
      t6AdjBool u (t6NextNbrRev u v) = true ∧
      t6AdjBool u (t6PrevNbrRev u v) = true ∧
      t6PrevNbrRev u (t6NextNbrRev u v) = v ∧
      t6NextNbrRev u (t6PrevNbrRev u v) = v ∧
      (∀ w : Fin 12, t6AdjBool u w = true → ∃ k : Fin 5, t6NextNbrRevN k.val u v = w) := by
  decide +kernel

/-! ## 3. Helper Lemmas for `TileTree` Vertices & `pullVert` / `leafVert` -/

/-- Canonical embedding of `Vert K \ {bridgeMid K k}` into `Vert (K + 1)`. -/
def liftVert {K : ℕ} (k : Fin (K + 2)) : TileTree.Vert K → TileTree.Vert (K + 1)
  | .inl i => if i.val ≤ 2 * k.val then .inl ⟨i.val, by omega⟩ else .inl ⟨i.val + 2, by omega⟩
  | .inr (t, j) => .inr (t.castSucc, j)

theorem pullVert_liftVert {K : ℕ} (k : Fin (K + 2)) (u : TileTree.Vert K)
    (hne : u ≠ .inl ⟨2 * k.val + 1, by omega⟩) :
    TileTree.pullVert k (liftVert k u) = some u := by
  rcases u with i | ⟨t, j⟩
  · have hi : i.val ≠ 2 * k.val + 1 := fun h => hne (congrArg Sum.inl (Fin.ext h))
    by_cases h1 : i.val ≤ 2 * k.val
    · have hl : liftVert k (.inl i) = .inl ⟨i.val, by omega⟩ := by
        dsimp only [liftVert]; rw [ite_eq_left h1]
      rw [hl]
      change (if hj1 : i.val ≤ 2 * k.val then some (Sum.inl ⟨i.val, by omega⟩) else _) = some (.inl i)
      rw [dite_eq_left h1]
    · have hl : liftVert k (.inl i) = .inl ⟨i.val + 2, by omega⟩ := by
        dsimp only [liftVert]; rw [ite_eq_right h1]
      rw [hl]
      change (if hj1 : i.val + 2 ≤ 2 * k.val then _ else if hj2 : i.val + 2 ≤ 2 * k.val + 3 then none
        else some (Sum.inl ⟨i.val + 2 - 2, by omega⟩)) = some (.inl i)
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 2
  · change (if ht : t.castSucc.val < K then some (Sum.inr (⟨t.castSucc.val, ht⟩, j)) else none) = some (.inr (t, j))
    rw [dite_eq_left (show t.castSucc.val < K from t.isLt)]
    rfl

theorem liftVert_pullVert {K : ℕ} (k : Fin (K + 2)) {u : TileTree.Vert (K + 1)} {u' : TileTree.Vert K}
    (hp : TileTree.pullVert k u = some u') :
    liftVert k u' = u ∧ u' ≠ .inl ⟨2 * k.val + 1, by omega⟩ := by
  rcases u with i | ⟨t, j⟩
  · dsimp only [TileTree.pullVert] at hp
    split_ifs at hp with h1 h2
    · cases hp
      refine ⟨?_, ?_⟩
      · dsimp only [liftVert]; rw [ite_eq_left h1]
      · intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
    · cases hp
      refine ⟨?_, ?_⟩
      · dsimp only [liftVert]; rw [ite_eq_right (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
      · intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
  · dsimp only [TileTree.pullVert] at hp
    split_ifs at hp with ht
    cases hp
    refine ⟨?_, fun h => by cases h⟩
    dsimp only [liftVert]; congr 1

theorem liftVert_injective {K : ℕ} (k : Fin (K + 2)) {u v : TileTree.Vert K}
    (hu : u ≠ .inl ⟨2 * k.val + 1, by omega⟩) (hv : v ≠ .inl ⟨2 * k.val + 1, by omega⟩)
    (heq : liftVert k u = liftVert k v) : u = v := by
  have h := congrArg (TileTree.pullVert k) heq
  rw [pullVert_liftVert k u hu, pullVert_liftVert k v hv] at h
  exact Option.some.inj h

/-- Exact characterization of `leafVert T k a` for `a ∈ {0, 1, 2}` as lifted old vertices. -/
theorem leafVert_0 {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) :
    TileTree.leafVert T k 0 = liftVert k (.inl ⟨2 * k.val, by omega⟩) := by
  dsimp only [TileTree.leafVert, liftVert]; simp

theorem leafVert_1 {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) :
    TileTree.leafVert T k 1 = liftVert k (.inr (TileTree.bridgePartner T k)) := rfl

theorem leafVert_2 {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) :
    TileTree.leafVert T k 2 = liftVert k (.inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) := by
  have hk := k.isLt
  have hl2 : TileTree.leafVert T k 2 = .inl ⟨(2 * k.val + 4) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ := rfl
  rw [hl2]
  by_cases hl : k.val + 1 = K + 2
  · have h1 : (2 * k.val + 2) % (2 * (K + 2)) = 0 := by
      rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self]
    have h2 : (2 * k.val + 4) % (2 * (K + 3)) = 0 := by
      rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
    dsimp only [liftVert]
    rw [ite_eq_left (by omega)]
    congr 1; apply Fin.ext; dsimp only; rw [h1, h2]
  · have h1 : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 * k.val + 4) % (2 * (K + 3)) = 2 * k.val + 4 := Nat.mod_eq_of_lt (by omega)
    dsimp only [liftVert]
    rw [ite_eq_right (by omega)]
    congr 1; apply Fin.ext; dsimp only; rw [h1, h2]

theorem pullVert_leafVert_ge3 {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) (a : Fin 12) (ha : 3 ≤ a.val) :
    TileTree.pullVert k (TileTree.leafVert T k a) = none := by
  fin_cases a
  · simp at ha
  · simp at ha
  · simp at ha
  · simp only [TileTree.leafVert, TileTree.pullVert]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  · simp only [TileTree.leafVert, TileTree.pullVert]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  · simp only [TileTree.leafVert, TileTree.pullVert]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  all_goals
    simp only [TileTree.leafVert, TileTree.pullVert]
    rw [dite_eq_right (by simp [Fin.val_last])]

/-! ## 4. Inductive Spherical Rotation System on Every `TileTree K` -/

/-- Exact outer-ring dart predicate on `TileTree.Vert K`. -/
def isOuterRingDart {K : ℕ} (u v : TileTree.Vert K) : Prop :=
  ∃ i : Fin (2 * (K + 2)),
    u = .inl i ∧ v = .inl ⟨(i.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩

/-- Inductive bundle packaging `RotationSystem (TileTree.graph T)` together with its outer ring,
outer bridge triples, inner triangulation, connectedness, and exact edge count `22 * K + 5`. -/
structure TileTreeRot {K : ℕ} (T : TileTree K) where
  rot : RotationSystem (TileTree.graph T)
  conn : (TileTree.graph T).Connected
  card_edges : Nat.card (TileTree.graph T).edgeSet = 22 * K + 5
  /-- Outer boundary cycle `0 → 1 → … → 2(K+2)-1 → 0` is a single face orbit. -/
  outer_adj : ∀ i : Fin (2 * (K + 2)),
    (TileTree.graph T).Adj (.inl i) (.inl ⟨(i.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩)
  outer_next : ∀ (i : Fin (2 * (K + 2)))
      (h : (TileTree.graph T).Adj (.inl i)
        (.inl ⟨(i.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩)),
    (rot.next ⟨(.inl i, .inl ⟨(i.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩), h⟩).snd =
      .inl ⟨(i.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
  /-- Exact outer-bridge local rotation around every outer bridge `k : Fin (K + 2)`. -/
  bridge_adj_A : ∀ k : Fin (K + 2),
    (TileTree.graph T).Adj (.inl ⟨2 * k.val, by omega⟩) (.inr (TileTree.bridgePartner T k))
  bridge_adj_B : ∀ k : Fin (K + 2),
    (TileTree.graph T).Adj (.inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩)
      (.inr (TileTree.bridgePartner T k))
  bridge_adj_w : ∀ k : Fin (K + 2),
    (TileTree.graph T).Adj (.inl ⟨2 * k.val + 1, by omega⟩) (.inr (TileTree.bridgePartner T k))
  bridge_w_nbrs : ∀ (k : Fin (K + 2)) (v : TileTree.Vert K),
    (TileTree.graph T).Adj (.inl ⟨2 * k.val + 1, by omega⟩) v →
    v = .inl ⟨2 * k.val, by omega⟩ ∨
    v = .inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ ∨
    v = .inr (TileTree.bridgePartner T k)
  bridge_next_A : ∀ (k : Fin (K + 2)) (h : (TileTree.graph T).Adj (.inl ⟨2 * k.val, by omega⟩)
      (.inl ⟨2 * k.val + 1, by omega⟩)),
    (rot.next ⟨(.inl ⟨2 * k.val, by omega⟩, .inl ⟨2 * k.val + 1, by omega⟩), h⟩).snd =
      .inr (TileTree.bridgePartner T k)
  bridge_next_B : ∀ (k : Fin (K + 2)) (h : (TileTree.graph T).Adj
      (.inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) (.inr (TileTree.bridgePartner T k))),
    (rot.next ⟨(.inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩,
      .inr (TileTree.bridgePartner T k)), h⟩).snd = .inl ⟨2 * k.val + 1, by omega⟩
  bridge_next_bp_A : ∀ (k : Fin (K + 2)) (h : (TileTree.graph T).Adj
      (.inr (TileTree.bridgePartner T k)) (.inl ⟨2 * k.val, by omega⟩)),
    (rot.next ⟨(.inr (TileTree.bridgePartner T k), .inl ⟨2 * k.val, by omega⟩), h⟩).snd =
      .inl ⟨2 * k.val + 1, by omega⟩
  bridge_next_bp_w : ∀ (k : Fin (K + 2)) (h : (TileTree.graph T).Adj
      (.inr (TileTree.bridgePartner T k)) (.inl ⟨2 * k.val + 1, by omega⟩)),
    (rot.next ⟨(.inr (TileTree.bridgePartner T k), .inl ⟨2 * k.val + 1, by omega⟩), h⟩).snd =
      .inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
  bridge_next_w_A : ∀ (k : Fin (K + 2)) (h : (TileTree.graph T).Adj
      (.inl ⟨2 * k.val + 1, by omega⟩) (.inl ⟨2 * k.val, by omega⟩)),
    (rot.next ⟨(.inl ⟨2 * k.val + 1, by omega⟩, .inl ⟨2 * k.val, by omega⟩), h⟩).snd =
      .inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
  bridge_next_w_B : ∀ (k : Fin (K + 2)) (h : (TileTree.graph T).Adj
      (.inl ⟨2 * k.val + 1, by omega⟩) (.inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩)),
    (rot.next ⟨(.inl ⟨2 * k.val + 1, by omega⟩,
      .inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩), h⟩).snd =
      .inr (TileTree.bridgePartner T k)
  bridge_next_w_bp : ∀ (k : Fin (K + 2)) (h : (TileTree.graph T).Adj
      (.inl ⟨2 * k.val + 1, by omega⟩) (.inr (TileTree.bridgePartner T k))),
    (rot.next ⟨(.inl ⟨2 * k.val + 1, by omega⟩, .inr (TileTree.bridgePartner T k)), h⟩).snd =
      .inl ⟨2 * k.val, by omega⟩
  /-- Every non-outer-ring dart lies on a triangular face! -/
  inner_tri : ∀ d : (TileTree.graph T).Dart,
    ¬ isOuterRingDart d.fst d.snd →
    rot.faceNext^[3] d = d ∧ rot.faceNext d ≠ d

/-! ### 4.1 Base Case (`TileTree.base`, `K = 1`) -/

private def vert1EquivFin12 : TileTree.Vert 1 ≃ Fin 12 where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr (_, j) => ⟨6 + j.val, by omega⟩
  invFun x :=
    if h : x.val < 6 then .inl ⟨x.val, h⟩
    else .inr (0, ⟨x.val - 6, by omega⟩)
  left_inv u := by
    rcases u with i | ⟨t, j⟩
    · dsimp only; rw [dite_eq_left i.isLt]
    · have ht : t = 0 := Fin.ext (by omega); subst ht
      dsimp only; rw [dite_eq_right (by omega)]
      congr 2; apply Fin.ext; dsimp only; omega
  right_inv x := by
    dsimp only
    split_ifs with h
    · rfl
    · apply Fin.ext; dsimp only; omega

private theorem base_adj_iff (u v : TileTree.Vert 1) :
    (TileTree.graph TileTree.base).Adj u v ↔ t6AdjBool (vert1EquivFin12 u) (vert1EquivFin12 v) = true :=
  Iff.rfl

private def baseRotNext : Equiv.Perm (TileTree.graph TileTree.base).Dart where
  toFun d :=
    ⟨(d.fst, vert1EquivFin12.symm (t6NextNbr (vert1EquivFin12 d.fst) (vert1EquivFin12 d.snd))), by
      rw [base_adj_iff, Equiv.apply_symm_apply]
      exact (t6_rot_core _ _ ((base_adj_iff _ _).mp d.adj)).1⟩
  invFun d :=
    ⟨(d.fst, vert1EquivFin12.symm (t6PrevNbr (vert1EquivFin12 d.fst) (vert1EquivFin12 d.snd))), by
      rw [base_adj_iff, Equiv.apply_symm_apply]
      exact (t6_rot_core _ _ ((base_adj_iff _ _).mp d.adj)).2.1⟩
  left_inv d := by
    apply Dart.ext; apply Prod.ext
    · rfl
    · dsimp only
      rw [Equiv.apply_symm_apply, (t6_rot_core _ _ ((base_adj_iff _ _).mp d.adj)).2.2.1,
        Equiv.symm_apply_apply]
  right_inv d := by
    apply Dart.ext; apply Prod.ext
    · rfl
    · dsimp only
      rw [Equiv.apply_symm_apply, (t6_rot_core _ _ ((base_adj_iff _ _).mp d.adj)).2.2.2.1,
        Equiv.symm_apply_apply]

private theorem baseRotNext_iter (k : ℕ) (d : (TileTree.graph TileTree.base).Dart) :
    (vert1EquivFin12 (baseRotNext^[k] d).fst, vert1EquivFin12 (baseRotNext^[k] d).snd) =
      (vert1EquivFin12 d.fst, t6NextNbrN k (vert1EquivFin12 d.fst) (vert1EquivFin12 d.snd)) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h := ih (baseRotNext d)
    have hfst : (baseRotNext d).fst = d.fst := rfl
    have hsnd : vert1EquivFin12 (baseRotNext d).snd =
        t6NextNbr (vert1EquivFin12 d.fst) (vert1EquivFin12 d.snd) :=
      Equiv.apply_symm_apply vert1EquivFin12 _
    rw [hfst, hsnd] at h
    exact h

private def baseRot : RotationSystem (TileTree.graph TileTree.base) where
  next := baseRotNext
  next_fst _ := rfl
  cyclic d e hfst := by
    have hadj_e : t6AdjBool (vert1EquivFin12 d.fst) (vert1EquivFin12 e.snd) = true := by
      rw [hfst]; exact (base_adj_iff _ _).mp e.adj
    obtain ⟨k, hk⟩ := (t6_rot_core _ _ ((base_adj_iff _ _).mp d.adj)).2.2.2.2.1 (vert1EquivFin12 e.snd) hadj_e
    refine ⟨k.val, ?_⟩
    apply Dart.ext; apply Prod.ext
    · exact vert1EquivFin12.injective ((congrArg Prod.fst (baseRotNext_iter k.val d)).trans (congrArg vert1EquivFin12 hfst))
    · exact vert1EquivFin12.injective ((congrArg Prod.snd (baseRotNext_iter k.val d)).trans hk)

private theorem base_connected : (TileTree.graph TileTree.base).Connected := by
  have h12 : ∀ x : Fin 12, T6Graph.Reachable x 0 := by
    intro x
    have hstep : ∀ x : Fin 12, x = 0 ∨ T6Graph.Adj x 0 ∨
        (∃ y : Fin 12, T6Graph.Adj x y ∧ T6Graph.Adj y 0) ∨
        (∃ y z : Fin 12, T6Graph.Adj x y ∧ T6Graph.Adj y z ∧ T6Graph.Adj z 0) := by decide +kernel
    rcases hstep x with rfl | h1 | ⟨y, h1, h2⟩ | ⟨y, z, h1, h2, h3⟩
    · rfl
    · exact h1.reachable
    · exact h1.reachable.trans h2.reachable
    · exact (h1.reachable.trans h2.reachable).trans h3.reachable
  have liftR : ∀ x y : Fin 12, T6Graph.Reachable x y →
      (TileTree.graph TileTree.base).Reachable (vert1EquivFin12.symm x) (vert1EquivFin12.symm y) := by
    intro x y h
    obtain ⟨w⟩ := h
    exact ⟨w.map ⟨vert1EquivFin12.symm, fun hab => by rw [base_adj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hab⟩⟩
  refine ⟨fun u v => ?_⟩
  rw [← Equiv.symm_apply_apply vert1EquivFin12 u, ← Equiv.symm_apply_apply vert1EquivFin12 v]
  exact (liftR _ _ (h12 _)).trans (liftR _ _ (h12 _)).symm

private theorem base_card_edges : Nat.card (TileTree.graph TileTree.base).edgeSet = 27 := by
  have h12 : Nat.card T6Graph.edgeSet = 27 := by
    have hc : T6Graph.edgeFinset.card = 27 := by decide +kernel
    rw [← hc, ← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let iso : TileTree.graph TileTree.base ≃g T6Graph :=
    { toEquiv := vert1EquivFin12
      map_rel_iff' := Iff.rfl }
  have heq : (TileTree.graph TileTree.base).edgeSet ≃ T6Graph.edgeSet :=
    Equiv.ofBijective iso.toEmbedding.mapEdgeSet ⟨iso.toEmbedding.mapEdgeSet.injective, by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        refine ⟨⟨s(vert1EquivFin12.symm x, vert1EquivFin12.symm y), by
          rw [SimpleGraph.mem_edgeSet, base_adj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact he⟩, ?_⟩
        apply Subtype.ext; simp [SimpleGraph.Embedding.mapEdgeSet, iso]⟩
  rw [Nat.card_congr heq, h12]

private theorem base_inner_tri (d : (TileTree.graph TileTree.base).Dart)
    (hnot : ¬ isOuterRingDart d.fst d.snd) :
    baseRot.faceNext^[3] d = d ∧ baseRot.faceNext d ≠ d := by
  have hnot_b : t6IsOuterDart (vert1EquivFin12 d.fst) (vert1EquivFin12 d.snd) = false := by
    by_contra h
    have ht : t6IsOuterDart (vert1EquivFin12 d.fst) (vert1EquivFin12 d.snd) = true := by
      cases hb : t6IsOuterDart (vert1EquivFin12 d.fst) (vert1EquivFin12 d.snd) <;> simp_all
    unfold t6IsOuterDart at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    apply hnot
    refine ⟨⟨(vert1EquivFin12 d.fst).val, ht.1⟩, ?_, ?_⟩
    · exact vert1EquivFin12.injective (by apply Fin.ext; rfl)
    · exact vert1EquivFin12.injective (by apply Fin.ext; exact ht.2)
  have h3 := (t6_rot_core _ _ ((base_adj_iff _ _).mp d.adj)).2.2.2.2.2 hnot_b
  have hstep_eq : ∀ e : (TileTree.graph TileTree.base).Dart,
      (vert1EquivFin12 (baseRot.faceNext e).fst, vert1EquivFin12 (baseRot.faceNext e).snd) =
        t6FaceStep (vert1EquivFin12 e.fst) (vert1EquivFin12 e.snd) := by
    intro e
    simp [RotationSystem.face_next_apply, baseRot, baseRotNext, t6FaceStep, Equiv.apply_symm_apply]
  constructor
  · change baseRot.faceNext (baseRot.faceNext (baseRot.faceNext d)) = d
    have h1 := hstep_eq d
    have h2 := hstep_eq (baseRot.faceNext d)
    have h3' := hstep_eq (baseRot.faceNext (baseRot.faceNext d))
    rw [show vert1EquivFin12 (baseRot.faceNext d).fst = _ from congrArg Prod.fst h1,
        show vert1EquivFin12 (baseRot.faceNext d).snd = _ from congrArg Prod.snd h1] at h2
    rw [show vert1EquivFin12 (baseRot.faceNext (baseRot.faceNext d)).fst = _ from congrArg Prod.fst h2,
        show vert1EquivFin12 (baseRot.faceNext (baseRot.faceNext d)).snd = _ from congrArg Prod.snd h2] at h3'
    apply Dart.ext; apply Prod.ext
    · exact vert1EquivFin12.injective ((congrArg Prod.fst h3').trans (congrArg Prod.fst h3.1))
    · exact vert1EquivFin12.injective ((congrArg Prod.snd h3').trans (congrArg Prod.snd h3.1))
  · intro heq
    apply h3.2
    have h1 := hstep_eq d
    rw [heq] at h1
    exact h1.symm

/-- Base `TileTreeRot` for `TileTree.base` (`K = 1`, `12` vertices, `27` edges, `17` faces). -/
def tileTreeRotBase : TileTreeRot TileTree.base where
  rot := baseRot
  conn := base_connected
  card_edges := base_card_edges
  outer_adj i := (t6_rot_outer i).1
  outer_next i _ := by
    apply vert1EquivFin12.injective
    change vert1EquivFin12 (vert1EquivFin12.symm (t6NextNbr (vert1EquivFin12 (.inl i))
      (vert1EquivFin12 (.inl ⟨(i.val + 2 * (1 + 2) - 1) % (2 * (1 + 2)), Nat.mod_lt _ (by omega)⟩)))) = _
    rw [Equiv.apply_symm_apply]
    have h := (t6_rot_outer i).2
    have hv : vert1EquivFin12 (.inl i) = ⟨i.val, by omega⟩ := rfl
    have hp : vert1EquivFin12 (.inl ⟨(i.val + 2 * (1 + 2) - 1) % (2 * (1 + 2)), by omega⟩) =
        ⟨(i.val + 5) % 6, by omega⟩ := by
      apply Fin.ext; change (i.val + 2 * (1 + 2) - 1) % (2 * (1 + 2)) = (i.val + 5) % 6; omega
    rw [hv, hp, h]
    rfl
  bridge_adj_A k := by fin_cases k <;> decide +kernel
  bridge_adj_B k := by fin_cases k <;> decide +kernel
  bridge_adj_w k := by fin_cases k <;> decide +kernel
  bridge_w_nbrs k v hv := by
    have h12 : ∀ (k : Fin 3) (x : Fin 12), t6AdjBool ⟨2 * k.val + 1, by have := k.isLt; omega⟩ x = true →
        x = ⟨2 * k.val, by have := k.isLt; omega⟩ ∨
        x = ⟨(2 * k.val + 2) % 6, by have := Nat.mod_lt (2 * k.val + 2) (show 0 < 6 by omega); omega⟩ ∨
        x = ⟨9 + k.val, by have := k.isLt; omega⟩ := by decide +kernel
    rcases h12 k (vert1EquivFin12 v) hv with h | h | h
    · left; exact vert1EquivFin12.injective h
    · right; left; exact vert1EquivFin12.injective h
    · right; right; fin_cases k <;> exact vert1EquivFin12.injective h
  bridge_next_A k _ := by
    apply vert1EquivFin12.injective
    change vert1EquivFin12 (vert1EquivFin12.symm (t6NextNbr _ _)) = _
    rw [Equiv.apply_symm_apply]; dsimp only; fin_cases k <;> decide +kernel
  bridge_next_B k _ := by
    apply vert1EquivFin12.injective
    change vert1EquivFin12 (vert1EquivFin12.symm (t6NextNbr _ _)) = _
    rw [Equiv.apply_symm_apply]; dsimp only; fin_cases k <;> decide +kernel
  bridge_next_bp_A k _ := by
    apply vert1EquivFin12.injective
    change vert1EquivFin12 (vert1EquivFin12.symm (t6NextNbr _ _)) = _
    rw [Equiv.apply_symm_apply]; dsimp only; fin_cases k <;> decide +kernel
  bridge_next_bp_w k _ := by
    apply vert1EquivFin12.injective
    change vert1EquivFin12 (vert1EquivFin12.symm (t6NextNbr _ _)) = _
    rw [Equiv.apply_symm_apply]; dsimp only; fin_cases k <;> decide +kernel
  bridge_next_w_A k _ := by
    apply vert1EquivFin12.injective
    change vert1EquivFin12 (vert1EquivFin12.symm (t6NextNbr _ _)) = _
    rw [Equiv.apply_symm_apply]; dsimp only; fin_cases k <;> decide +kernel
  bridge_next_w_B k _ := by
    apply vert1EquivFin12.injective
    change vert1EquivFin12 (vert1EquivFin12.symm (t6NextNbr _ _)) = _
    rw [Equiv.apply_symm_apply]; dsimp only; fin_cases k <;> decide +kernel
  bridge_next_w_bp k _ := by
    apply vert1EquivFin12.injective
    change vert1EquivFin12 (vert1EquivFin12.symm (t6NextNbr _ _)) = _
    rw [Equiv.apply_symm_apply]; dsimp only; fin_cases k <;> decide +kernel
  inner_tri := base_inner_tri

/-! ### 4.2 Abstract Local-Permutation Splicing & Step Graph Classification -/

section LocalPermHelpers

/-- Build a `RotationSystem G` from a cyclic permutation of `G.neighborSet u` at each vertex `u`. -/
def rotationOfLocalPerms {V : Type*} {G : SimpleGraph V}
    (p : ∀ u : V, Equiv.Perm (G.neighborSet u))
    (hcyc : ∀ (u : V) (x y : G.neighborSet u), ∃ m : ℕ, (p u)^[m] x = y) :
    RotationSystem G where
  next :=
    { toFun := fun d => ⟨(d.fst, (p d.fst ⟨d.snd, d.adj⟩).1), (p d.fst ⟨d.snd, d.adj⟩).2⟩
      invFun := fun d => ⟨(d.fst, ((p d.fst).symm ⟨d.snd, d.adj⟩).1), ((p d.fst).symm ⟨d.snd, d.adj⟩).2⟩
      left_inv := fun d => by
        apply Dart.ext; apply Prod.ext
        · rfl
        · exact congrArg Subtype.val ((p d.fst).symm_apply_apply ⟨d.snd, d.adj⟩)
      right_inv := fun d => by
        apply Dart.ext; apply Prod.ext
        · rfl
        · exact congrArg Subtype.val ((p d.fst).apply_symm_apply ⟨d.snd, d.adj⟩) }
  next_fst _ := rfl
  cyclic d e hfst := by
    have hiter : ∀ (m : ℕ) (x : G.Dart),
        ({ toFun := fun d : G.Dart => ⟨(d.fst, (p d.fst ⟨d.snd, d.adj⟩).1), (p d.fst ⟨d.snd, d.adj⟩).2⟩
           invFun := fun d : G.Dart => ⟨(d.fst, ((p d.fst).symm ⟨d.snd, d.adj⟩).1), ((p d.fst).symm ⟨d.snd, d.adj⟩).2⟩
           left_inv := fun d => by apply Dart.ext; apply Prod.ext; rfl; exact congrArg Subtype.val ((p d.fst).symm_apply_apply ⟨d.snd, d.adj⟩)
           right_inv := fun d => by apply Dart.ext; apply Prod.ext; rfl; exact congrArg Subtype.val ((p d.fst).apply_symm_apply ⟨d.snd, d.adj⟩) } : Equiv.Perm G.Dart)^[m] x =
          ⟨(x.fst, ((p x.fst)^[m] ⟨x.snd, x.adj⟩).1), ((p x.fst)^[m] ⟨x.snd, x.adj⟩).2⟩ := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
        rfl
    obtain ⟨m, hm⟩ := hcyc d.fst ⟨d.snd, d.adj⟩ ⟨e.snd, hfst ▸ e.adj⟩
    refine ⟨m, ?_⟩
    rw [hiter m d]
    apply Dart.ext; apply Prod.ext
    · exact hfst
    · exact congrArg Subtype.val hm

/-- Conjugating a cyclic permutation by an equivalence preserves cyclicity. -/
theorem permCongr_cyclic {α β : Type*} (e : α ≃ β) (f : Equiv.Perm α)
    (hcyc : ∀ a b : α, ∃ m : ℕ, f^[m] a = b) :
    ∀ x y : β, ∃ m : ℕ, (e.permCongr f)^[m] x = y := by
  have hiter : ∀ (m : ℕ) (x : β), (e.permCongr f)^[m] x = e (f^[m] (e.symm x)) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [Equiv.permCongr_apply]
  intro x y
  obtain ⟨m, hm⟩ := hcyc (e.symm x) (e.symm y)
  exact ⟨m, by rw [hiter, hm, Equiv.apply_symm_apply]⟩

/-- Replace a single non-fixed element `w₀` of a permutation `f : Equiv.Perm α` with a 4-step chain
`0 → 1 → 2 → 3`. -/
def splice4Perm {α : Type*} [DecidableEq α] (f : Equiv.Perm α) (w₀ : α) (hne : f w₀ ≠ w₀) :
    Equiv.Perm ({a : α // a ≠ w₀} ⊕ Fin 4) where
  toFun
    | .inl ⟨a, _⟩ => if h : f a = w₀ then .inr 0 else .inl ⟨f a, h⟩
    | .inr 0 => .inr 1
    | .inr 1 => .inr 2
    | .inr 2 => .inr 3
    | .inr 3 => .inl ⟨f w₀, hne⟩
  invFun
    | .inl ⟨a, _⟩ => if h : f.symm a = w₀ then .inr 3 else .inl ⟨f.symm a, h⟩
    | .inr 0 => .inl ⟨f.symm w₀, fun h => hne (by
        have h1 : f (f.symm w₀) = f w₀ := congrArg f h
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm)⟩
    | .inr 1 => .inr 0
    | .inr 2 => .inr 1
    | .inr 3 => .inr 2
  left_inv x := by
    rcases x with ⟨a, ha⟩ | j
    · dsimp only
      split_ifs with h
      · dsimp only; congr 1; apply Subtype.ext; dsimp only; rw [← h, Equiv.symm_apply_apply]
      · dsimp only
        rw [dite_eq_right (by rw [Equiv.symm_apply_apply]; exact ha)]
        congr 1; apply Subtype.ext; exact Equiv.symm_apply_apply f a
    · fin_cases j
      · rfl
      · rfl
      · rfl
      · dsimp only
        rw [dite_eq_left (Equiv.symm_apply_apply f w₀)]; rfl
  right_inv x := by
    rcases x with ⟨a, ha⟩ | j
    · dsimp only
      split_ifs with h
      · dsimp only; congr 1; apply Subtype.ext; dsimp only; rw [← h, Equiv.apply_symm_apply]
      · dsimp only
        rw [dite_eq_right (by rw [Equiv.apply_symm_apply]; exact ha)]
        congr 1; apply Subtype.ext; exact Equiv.apply_symm_apply f a
    · fin_cases j
      · dsimp only
        rw [dite_eq_left (Equiv.apply_symm_apply f w₀)]; rfl
      · rfl
      · rfl
      · rfl

theorem splice4Perm_cyclic {α : Type*} [DecidableEq α] (f : Equiv.Perm α) (w₀ : α) (hne : f w₀ ≠ w₀)
    (hcyc : ∀ a b : α, ∃ m : ℕ, f^[m] a = b) :
    ∀ x y : {a : α // a ≠ w₀} ⊕ Fin 4, ∃ n : ℕ, (splice4Perm f w₀ hne)^[n] x = y := by
  let g := splice4Perm f w₀ hne
  have hwalk : ∀ (m : ℕ) (a : α) (ha : a ≠ w₀),
      if h : f^[m] a = w₀ then ∃ n, g^[n] (.inl ⟨a, ha⟩) = .inr 0
      else ∃ n, g^[n] (.inl ⟨a, ha⟩) = .inl ⟨f^[m] a, h⟩ := by
    intro m
    induction m with
    | zero =>
      intro a ha
      rw [Function.iterate_zero_apply, dite_eq_right ha]
      exact ⟨0, rfl⟩
    | succ m ih =>
      intro a ha
      have hih := ih a ha
      rw [Function.iterate_succ_apply']
      by_cases hm : f^[m] a = w₀
      · rw [dite_eq_left hm] at hih
        obtain ⟨n, hn⟩ := hih
        rw [hm, dite_eq_right hne]
        refine ⟨4 + n, ?_⟩
        rw [Function.iterate_add_apply, hn]
        rfl
      · rw [dite_eq_right hm] at hih
        obtain ⟨n, hn⟩ := hih
        by_cases hm1 : f (f^[m] a) = w₀
        · rw [dite_eq_left hm1]
          refine ⟨n + 1, ?_⟩
          rw [Function.iterate_succ_apply', hn]
          change (if h : f (f^[m] a) = w₀ then _ else _) = _
          rw [dite_eq_left hm1]
        · rw [dite_eq_right hm1]
          refine ⟨n + 1, ?_⟩
          rw [Function.iterate_succ_apply', hn]
          change (if h : f (f^[m] a) = w₀ then _ else _) = _
          rw [dite_eq_right hm1]
  have hto0 : ∀ x : {a : α // a ≠ w₀} ⊕ Fin 4, ∃ n, g^[n] x = .inr 0 := by
    intro x
    rcases x with ⟨a, ha⟩ | j
    · obtain ⟨m, hm⟩ := hcyc a w₀
      have h := hwalk m a ha
      rwa [dite_eq_left hm] at h
    · have hto_fw : ∃ k, g^[k] (.inr j) = .inl ⟨f w₀, hne⟩ := by
        fin_cases j
        · exact ⟨4, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
      obtain ⟨k, hk⟩ := hto_fw
      obtain ⟨m, hm⟩ := hcyc (f w₀) w₀
      have h := hwalk m (f w₀) hne
      rw [dite_eq_left hm] at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n + k, by rw [Function.iterate_add_apply, hk, hn]⟩
  have hfrom0 : ∀ y : {a : α // a ≠ w₀} ⊕ Fin 4, ∃ n, g^[n] (.inr 0) = y := by
    intro y
    rcases y with ⟨b, hb⟩ | j
    · obtain ⟨m, hm⟩ := hcyc (f w₀) b
      have h := hwalk m (f w₀) hne
      rw [dite_eq_right (hm ▸ hb)] at h
      obtain ⟨n, hn⟩ := h
      refine ⟨n + 4, ?_⟩
      rw [Function.iterate_add_apply]
      have h4 : g^[4] (.inr 0) = .inl ⟨f w₀, hne⟩ := rfl
      rw [h4, hn]
      congr 1; apply Subtype.ext; exact hm
    · fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  intro x y
  obtain ⟨n1, h1⟩ := hto0 x
  obtain ⟨n2, h2⟩ := hfrom0 y
  exact ⟨n2 + n1, by rw [Function.iterate_add_apply, h1, h2]⟩

end LocalPermHelpers

/-! ### 4.3 Step Adjacency, Connectedness, and Exact Edge Count (`22*(K+1) + 5`) -/

/-- Every vertex of `Vert (K + 1)` is either pulled back to `Vert K` or is a fresh leaf vertex
`leafVert T k a` with `3 ≤ a.val`. -/
theorem vert_step_cases {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) (v : TileTree.Vert (K + 1)) :
    (∃ v' : TileTree.Vert K, TileTree.pullVert k v = some v') ∨
    (∃ a : Fin 12, 3 ≤ a.val ∧ v = TileTree.leafVert T k a) := by
  have hk := k.isLt
  rcases v with i | ⟨t, j⟩
  · by_cases h1 : i.val ≤ 2 * k.val
    · left; refine ⟨.inl ⟨i.val, by omega⟩, ?_⟩
      dsimp only [TileTree.pullVert]; rw [dite_eq_left h1]
    · by_cases h2 : i.val ≤ 2 * k.val + 3
      · right
        have hi : i.val = 2 * k.val + 1 ∨ i.val = 2 * k.val + 2 ∨ i.val = 2 * k.val + 3 := by omega
        rcases hi with h | h | h
        · exact ⟨5, by decide, congrArg Sum.inl (Fin.ext h)⟩
        · exact ⟨4, by decide, congrArg Sum.inl (Fin.ext h)⟩
        · exact ⟨3, by decide, congrArg Sum.inl (Fin.ext h)⟩
      · left; refine ⟨.inl ⟨i.val - 2, by omega⟩, ?_⟩
        dsimp only [TileTree.pullVert]; rw [dite_eq_right h1, dite_eq_right h2]
  · by_cases ht : t.val < K
    · left; refine ⟨.inr (⟨t.val, ht⟩, j), ?_⟩
      dsimp only [TileTree.pullVert]; rw [dite_eq_left ht]
    · right
      have ht_last : t = Fin.last K := Fin.ext (by simp [Fin.val_last]; omega)
      subst ht_last
      refine ⟨⟨6 + j.val, by omega⟩, by dsimp only; omega, ?_⟩
      fin_cases j <;> rfl

/-- Clean symmetric edge characterization of `TileTree.graph (.step T k)`. -/
theorem step_adj_iff {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) (u v : TileTree.Vert (K + 1)) :
    (TileTree.graph (.step T k)).Adj u v ↔
      (∃ u' v' : TileTree.Vert K,
        TileTree.pullVert k u = some u' ∧ TileTree.pullVert k v = some v' ∧
        (TileTree.graph T).Adj u' v') ∨
      (∃ a b : Fin 12,
        TileTree.leafEdgeBool a b = true ∧ u = TileTree.leafVert T k a ∧ v = TileTree.leafVert T k b) := by
  change TileTree.stepAdjBool T (TileTree.adjBool T) k u v = true ↔ _
  unfold TileTree.stepAdjBool
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (h1 | ⟨a, b, hle, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · left
      cases hu : TileTree.pullVert k u with
      | none => simp [hu] at h1
      | some u' =>
        cases hv : TileTree.pullVert k v with
        | none => simp [hu, hv] at h1
        | some v' =>
          simp only [hu, hv] at h1
          exact ⟨u', v', rfl, rfl, h1⟩
    · right; exact ⟨a, b, hle, rfl, rfl⟩
    · right; exact ⟨b, a, (t6_leafEdge_symm b a).trans hle, rfl, rfl⟩
  · rintro (⟨u', v', hu, hv, hadj⟩ | ⟨a, b, hle, rfl, rfl⟩)
    · left; rw [hu, hv]; exact hadj
    · right; exact ⟨a, b, hle, Or.inl ⟨rfl, rfl⟩⟩

/-- Old surviving edges and new leaf edges are completely disjoint! -/
theorem step_old_leaf_disjoint {K : ℕ} (T : TileTree K) (k : Fin (K + 2))
    {u v : TileTree.Vert (K + 1)} {u' v' : TileTree.Vert K} {a b : Fin 12}
    (hu : TileTree.pullVert k u = some u') (hv : TileTree.pullVert k v = some v')
    (hle : TileTree.leafEdgeBool a b = true)
    (hua : u = TileTree.leafVert T k a) (hvb : v = TileTree.leafVert T k b) : False := by
  rcases t6_leafEdge_ge3 a b hle with ha | hb
  · rw [hua, pullVert_leafVert_ge3 T k a ha] at hu; cases hu
  · rw [hvb, pullVert_leafVert_ge3 T k b hb] at hv; cases hv

theorem step_connected {K : ℕ} {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    (TileTree.graph (.step T k)).Connected := by
  let G := TileTree.graph T
  let G' := TileTree.graph (.step T k)
  let w0 : TileTree.Vert K := .inl ⟨2 * k.val + 1, by omega⟩
  let uA : TileTree.Vert K := .inl ⟨2 * k.val, by omega⟩
  let uB : TileTree.Vert K := .inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
  let bp : TileTree.Vert K := .inr (TileTree.bridgePartner T k)
  -- First, any two leaf vertices are reachable in G' via leafEdgeBool (all 12 vertices of leafEdgeBool are connected!).
  have hleaf_conn : ∀ a : Fin 12, G'.Reachable (TileTree.leafVert T k a) (TileTree.leafVert T k 0) := by
    have h12 : ∀ a : Fin 12, a = 0 ∨ TileTree.leafEdgeBool a 0 = true ∨
        (∃ b : Fin 12, TileTree.leafEdgeBool a b = true ∧ TileTree.leafEdgeBool b 0 = true) ∨
        (∃ b c : Fin 12, TileTree.leafEdgeBool a b = true ∧ TileTree.leafEdgeBool b c = true ∧ TileTree.leafEdgeBool c 0 = true) ∨
        (∃ b c d : Fin 12, TileTree.leafEdgeBool a b = true ∧ TileTree.leafEdgeBool b c = true ∧ TileTree.leafEdgeBool c d = true ∧ TileTree.leafEdgeBool d 0 = true) := by
      decide +kernel
    intro a
    have hadj : ∀ x y : Fin 12, TileTree.leafEdgeBool x y = true →
        G'.Adj (TileTree.leafVert T k x) (TileTree.leafVert T k y) := fun x y h =>
      (step_adj_iff T k _ _).mpr (Or.inr ⟨x, y, h, rfl, rfl⟩)
    rcases h12 a with rfl | h1 | ⟨b, h1, h2⟩ | ⟨b, c, h1, h2, h3⟩ | ⟨b, c, d, h1, h2, h3, h4⟩
    · rfl
    · exact (hadj _ _ h1).reachable
    · exact (hadj _ _ h1).reachable.trans (hadj _ _ h2).reachable
    · exact ((hadj _ _ h1).reachable.trans (hadj _ _ h2).reachable).trans (hadj _ _ h3).reachable
    · exact (((hadj _ _ h1).reachable.trans (hadj _ _ h2).reachable).trans (hadj _ _ h3).reachable).trans (hadj _ _ h4).reachable
  -- Any old edge {x', y'} with x', y' ≠ w0 lifts to an edge in G'.
  have hlift_adj : ∀ {x' y' : TileTree.Vert K}, x' ≠ w0 → y' ≠ w0 → G.Adj x' y' →
      G'.Adj (liftVert k x') (liftVert k y') := by
    intro x' y' hx hy hxy
    exact (step_adj_iff T k _ _).mpr (Or.inl ⟨x', y', pullVert_liftVert k x' hx, pullVert_liftVert k y' hy, hxy⟩)
  -- The 3 neighbors of w0 are pairwise reachable in G' through leafVert 0, 1, 2!
  have hnbr_reach : ∀ {x' : TileTree.Vert K}, G.Adj w0 x' →
      G'.Reachable (liftVert k x') (TileTree.leafVert T k 0) := by
    intro x' hx'
    rcases R.bridge_w_nbrs k x' hx' with rfl | rfl | rfl
    · rw [← leafVert_0 T k]
    · rw [← leafVert_2 T k]; exact hleaf_conn 2
    · rw [← leafVert_1 T k]; exact hleaf_conn 1
  -- Every old vertex x' ≠ w0 reaches leafVert 0 in G': walk from x' to uA in G, rerouting any hit on w0 via leafVert 0!
  have hwalk_reach : ∀ {x' y' : TileTree.Vert K}, G.Walk x' y' → x' ≠ w0 → y' = uA →
      G'.Reachable (liftVert k x') (TileTree.leafVert T k 0) := by
    intro x' y' p hx' hy'
    induction p with
    | nil => subst hy'; rw [← leafVert_0 T k]
    | @cons a b c hab p ih =>
      by_cases hb : b = w0
      · subst hb
        exact hnbr_reach hab.symm
      · exact (hlift_adj hx' hb hab).reachable.trans (ih hb hy')
  have hold_reach : ∀ {x' : TileTree.Vert K}, x' ≠ w0 →
      G'.Reachable (liftVert k x') (TileTree.leafVert T k 0) := by
    intro x' hx'
    obtain ⟨p⟩ := R.conn x' uA
    exact hwalk_reach p hx' rfl
  -- Finally, every vertex of G' reaches leafVert 0!
  have hall : ∀ v : TileTree.Vert (K + 1), G'.Reachable v (TileTree.leafVert T k 0) := by
    intro v
    rcases vert_step_cases T k v with ⟨v', hv'⟩ | ⟨a, _, rfl⟩
    · obtain ⟨rfl, hne⟩ := liftVert_pullVert k hv'
      exact hold_reach hne
    · exact hleaf_conn a
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

theorem step_card_edges {K : ℕ} {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    Nat.card (TileTree.graph (.step T k)).edgeSet = 22 * (K + 1) + 5 := by
  classical
  let G := TileTree.graph T
  let G' := TileTree.graph (.step T k)
  let w0 : TileTree.Vert K := .inl ⟨2 * k.val + 1, by omega⟩
  let uA : TileTree.Vert K := .inl ⟨2 * k.val, by omega⟩
  let uB : TileTree.Vert K := .inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
  let bp : TileTree.Vert K := .inr (TileTree.bridgePartner T k)
  -- Partition G'.edgeFinset into S_old (lifted old edges avoiding w0) and S_leaf (25 new leaf edges).
  let S_old_pre : Finset (Sym2 (TileTree.Vert K)) :=
    G.edgeFinset.filter (fun e => w0 ∉ e)
  let S_w : Finset (Sym2 (TileTree.Vert K)) :=
    G.edgeFinset.filter (fun e => w0 ∈ e)
  have hS_w_eq : S_w = {s(w0, uA), s(w0, uB), s(w0, bp)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [S_w, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxy, rfl | rfl⟩
        · rcases R.bridge_w_nbrs k y hxy with rfl | rfl | rfl <;> simp [uA, uB, bp]
        · rcases R.bridge_w_nbrs k x hxy.symm with rfl | rfl | rfl <;> simp [Sym2.eq_swap, uA, uB, bp]
      · rintro (h | h | h)
        · have h1 := R.outer_adj ⟨2 * k.val, by omega⟩
          have h2 : (⟨(2 * k.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) =
              ⟨2 * k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [h2] at h1
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨h1.symm, Or.inl rfl⟩
          · exact ⟨h1, Or.inr rfl⟩
        · have h1 := R.outer_adj ⟨2 * k.val + 1, by omega⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨h1, Or.inl rfl⟩
          · exact ⟨h1.symm, Or.inr rfl⟩
        · have h1 := R.bridge_adj_w k
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨h1, Or.inl rfl⟩
          · exact ⟨h1.symm, Or.inr rfl⟩
  have hAB : uA ≠ uB := by
    intro h
    have hv := congrArg Fin.val (Sum.inl.inj h)
    dsimp only [uA, uB] at hv
    have hk := k.isLt
    by_cases hl : k.val + 1 = K + 2
    · rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hS_w_card : S_w.card = 3 := by
    have huA_w : uA ≠ w0 := by
      intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only [uA, w0] at hv; omega
    have huB_w : uB ≠ w0 := by
      intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only [uB, w0] at hv
      have hk := k.isLt
      by_cases hl : k.val + 1 = K + 2
      · rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    rw [hS_w_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · dsimp only [uB, bp] at h; cases h
      · dsimp only [w0, bp] at h; cases h
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
      · exact hAB h
      · exact huB_w h.symm
      · dsimp only [uA, bp] at h; cases h
      · dsimp only [w0, bp] at h; cases h
  have hG_card : G.edgeFinset.card = 22 * K + 5 := by
    have h := R.card_edges
    rwa [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  have hS_old_pre_card : S_old_pre.card = 22 * K + 2 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => w0 ∈ e)
    change S_w.card + S_old_pre.card = G.edgeFinset.card at hpart
    omega
  let S_old : Finset (Sym2 (TileTree.Vert (K + 1))) := S_old_pre.image (Sym2.map (liftVert k))
  let S_leaf_pairs : Finset (Fin 12 × Fin 12) :=
    Finset.univ.filter (fun p => p.1.val < p.2.val ∧ TileTree.leafEdgeBool p.1 p.2 = true)
  let S_leaf : Finset (Sym2 (TileTree.Vert (K + 1))) :=
    S_leaf_pairs.image (fun p => s(TileTree.leafVert T k p.1, TileTree.leafVert T k p.2))
  have hS_old_card : S_old.card = 22 * K + 2 := by
    rw [Finset.card_image_of_injOn, hS_old_pre_card]
    intro e1 he1 e2 he2 hmap
    simp only [Finset.mem_coe, S_old_pre, Finset.mem_filter] at he1 he2
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        change s(liftVert k x1, liftVert k y1) = s(liftVert k x2, liftVert k y2) at hmap
        simp only [Sym2.eq_iff] at hmap
        have hx1 : x1 ≠ w0 := fun h => he1.2 (h ▸ Sym2.mem_mk_left x1 y1)
        have hy1 : y1 ≠ w0 := fun h => he1.2 (h ▸ Sym2.mem_mk_right x1 y1)
        have hx2 : x2 ≠ w0 := fun h => he2.2 (h ▸ Sym2.mem_mk_left x2 y2)
        have hy2 : y2 ≠ w0 := fun h => he2.2 (h ▸ Sym2.mem_mk_right x2 y2)
        rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [liftVert_injective k hx1 hx2 h1, liftVert_injective k hy1 hy2 h2]
        · rw [liftVert_injective k hx1 hy2 h1, liftVert_injective k hy1 hx2 h2, Sym2.eq_swap]
  have hS_leaf_card : S_leaf.card = 25 := by
    rw [Finset.card_image_of_injOn, t6_leafEdge_count]
    intro p1 hp1 p2 hp2 hmap
    simp only [Finset.mem_coe, S_leaf_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    simp only [Sym2.eq_iff] at hmap
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (TileTree.leafVert_inj T k h1) (TileTree.leafVert_inj T k h2)
    · have ha := TileTree.leafVert_inj T k h1
      have hb := TileTree.leafVert_inj T k h2
      omega
  have hdisj : Disjoint S_old S_leaf := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [S_old, S_old_pre, Finset.mem_image, Finset.mem_filter] at he1
    simp only [S_leaf, S_leaf_pairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he2
    rcases he1 with ⟨e', ⟨_, hnot⟩, rfl⟩
    rcases he2 with ⟨⟨a, b⟩, ⟨_, hle⟩, heq⟩
    induction e' using Sym2.ind with
    | _ x' y' =>
      have hx' : x' ≠ w0 := fun h => hnot (h ▸ Sym2.mem_mk_left x' y')
      have hy' : y' ≠ w0 := fun h => hnot (h ▸ Sym2.mem_mk_right x' y')
      change s(TileTree.leafVert T k a, TileTree.leafVert T k b) = s(liftVert k x', liftVert k y') at heq
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact step_old_leaf_disjoint T k (pullVert_liftVert k x' hx') (pullVert_liftVert k y' hy') hle h1.symm h2.symm
      · exact step_old_leaf_disjoint T k (pullVert_liftVert k x' hx') (pullVert_liftVert k y' hy')
          ((t6_leafEdge_symm b a).trans hle) h2.symm h1.symm
  have hunion : G'.edgeFinset = S_old ∪ S_leaf := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        S_old, S_old_pre, S_leaf, S_leaf_pairs, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [step_adj_iff]
      constructor
      · rintro (⟨u', v', hu, hv, hadj⟩ | ⟨a, b, hle, rfl, rfl⟩)
        · left
          obtain ⟨rfl, hu'⟩ := liftVert_pullVert k hu
          obtain ⟨rfl, hv'⟩ := liftVert_pullVert k hv
          refine ⟨s(u', v'), ⟨hadj, ?_⟩, rfl⟩
          simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm hu', Ne.symm hv'⟩
        · right
          have hab : a ≠ b := fun h => by
            subst h
            have hfalse : ∀ x : Fin 12, TileTree.leafEdgeBool x x = false := by decide +kernel
            rw [hfalse a] at hle; cases hle
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
          · exact ⟨(a, b), ⟨hlt, hle⟩, rfl⟩
          · exact ⟨(b, a), ⟨hgt, (t6_leafEdge_symm b a).trans hle⟩, Sym2.eq_swap⟩
      · rintro (⟨e', ⟨he', hnot⟩, hmap⟩ | ⟨⟨a, b⟩, ⟨_, hle⟩, hmap⟩)
        · left
          induction e' using Sym2.ind with
          | _ x' y' =>
            have hx' : x' ≠ w0 := fun h => hnot (h ▸ Sym2.mem_mk_left x' y')
            have hy' : y' ≠ w0 := fun h => hnot (h ▸ Sym2.mem_mk_right x' y')
            have hadj : G.Adj x' y' := he'
            change s(liftVert k x', liftVert k y') = s(u, v) at hmap
            simp only [Sym2.eq_iff] at hmap
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨x', y', pullVert_liftVert k x' hx', pullVert_liftVert k y' hy', hadj⟩
            · exact ⟨y', x', pullVert_liftVert k y' hy', pullVert_liftVert k x' hx', hadj.symm⟩
        · right
          simp only [Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a, b, hle, rfl, rfl⟩
          · exact ⟨b, a, (t6_leafEdge_symm b a).trans hle, rfl, rfl⟩
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    hunion, Finset.card_union_of_disjoint hdisj, hS_old_card, hS_leaf_card]
  omega

/-! ### 4.4 Inductive Rotation Step (`tileTreeRotStep`) -/

private def t6RevLocalPerm (a : Fin 12) : Equiv.Perm {b : Fin 12 // t6AdjBool a b = true} where
  toFun x := ⟨t6NextNbrRev a x.1, (t6_rot_rev_core a x.1 x.2).1⟩
  invFun x := ⟨t6PrevNbrRev a x.1, (t6_rot_rev_core a x.1 x.2).2.1⟩
  left_inv x := Subtype.ext (t6_rot_rev_core a x.1 x.2).2.2.1
  right_inv x := Subtype.ext (t6_rot_rev_core a x.1 x.2).2.2.2.1

private theorem t6RevLocalPerm_cyclic (a : Fin 12) :
    ∀ x y : {b : Fin 12 // t6AdjBool a b = true}, ∃ m : ℕ, (t6RevLocalPerm a)^[m] x = y := by
  have hiter : ∀ (m : ℕ) (x : {b : Fin 12 // t6AdjBool a b = true}),
      ((t6RevLocalPerm a)^[m] x).1 = t6NextNbrRevN m a x.1 := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, ih]
      rfl
  intro x y
  obtain ⟨k, hk⟩ := (t6_rot_rev_core a x.1 x.2).2.2.2.2 y.1 y.2
  exact ⟨k.val, Subtype.ext ((hiter k.val x).trans hk)⟩

section StepRotConstruction

variable {K : ℕ}

private abbrev uA_old {K : ℕ} (k : Fin (K + 2)) : TileTree.Vert K := .inl ⟨2 * k.val, by omega⟩
private abbrev w_old {K : ℕ} (k : Fin (K + 2)) : TileTree.Vert K := .inl ⟨2 * k.val + 1, by omega⟩
private abbrev uB_old {K : ℕ} (k : Fin (K + 2)) : TileTree.Vert K :=
  .inl ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
private abbrev bp_old {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) : TileTree.Vert K :=
  .inr (TileTree.bridgePartner T k)

private theorem uA_ne_w (k : Fin (K + 2)) : uA_old k ≠ w_old k := by
  intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp only [uA_old, w_old] at this; omega

private theorem uB_ne_w (k : Fin (K + 2)) : uB_old k ≠ w_old k := by
  intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp only [uB_old, w_old] at this
  have hk := k.isLt
  by_cases hl : k.val + 1 = K + 2
  · rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self] at this; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at this; omega

private theorem bp_ne_w (T : TileTree K) (k : Fin (K + 2)) : bp_old T k ≠ w_old k := fun h => by cases h

private theorem adj_uA_w {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    (TileTree.graph T).Adj (uA_old k) (w_old k) := by
  have h := R.outer_adj ⟨2 * k.val, by omega⟩
  have h2 : (⟨(2 * k.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) =
      ⟨2 * k.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  simpa [uA_old, w_old, h2] using h

private theorem adj_uB_w {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    (TileTree.graph T).Adj (uB_old k) (w_old k) :=
  (R.outer_adj ⟨2 * k.val + 1, by omega⟩).symm

private theorem adj_bp_w {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    (TileTree.graph T).Adj (bp_old T k) (w_old k) :=
  (R.bridge_adj_w k).symm

private theorem step_lift_adj {T : TileTree K} (k : Fin (K + 2)) {u' v' : TileTree.Vert K}
    (hu : u' ≠ w_old k) (hv : v' ≠ w_old k) (hadj : (TileTree.graph T).Adj u' v') :
    (TileTree.graph (.step T k)).Adj (liftVert k u') (liftVert k v') :=
  (step_adj_iff T k _ _).mpr (Or.inl ⟨u', v', pullVert_liftVert k u' hu, pullVert_liftVert k v' hv, hadj⟩)

private theorem step_leaf_adj {T : TileTree K} (k : Fin (K + 2)) {a b : Fin 12}
    (hle : TileTree.leafEdgeBool a b = true) :
    (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k a) (TileTree.leafVert T k b) :=
  (step_adj_iff T k _ _).mpr (Or.inr ⟨a, b, hle, rfl, rfl⟩)

private theorem leafVert_0_ne_1 (T : TileTree K) (k : Fin (K + 2)) :
    TileTree.leafVert T k 0 ≠ TileTree.leafVert T k 1 :=
  fun h => by have := TileTree.leafVert_inj T k h; cases this

private theorem leafVert_0_ne_2 (T : TileTree K) (k : Fin (K + 2)) :
    TileTree.leafVert T k 0 ≠ TileTree.leafVert T k 2 :=
  fun h => by have := TileTree.leafVert_inj T k h; cases this

private theorem leafVert_1_ne_2 (T : TileTree K) (k : Fin (K + 2)) :
    TileTree.leafVert T k 1 ≠ TileTree.leafVert T k 2 :=
  fun h => by have := TileTree.leafVert_inj T k h; cases this

private def nbrs0Tuple : Fin 4 → Fin 12
  | 0 => 5
  | 1 => 11
  | 2 => 6
  | 3 => 9

private def nbrs2Tuple : Fin 4 → Fin 12
  | 0 => 9
  | 1 => 7
  | 2 => 10
  | 3 => 3

private theorem nbrs0Tuple_edge (j : Fin 4) : TileTree.leafEdgeBool 0 (nbrs0Tuple j) = true := by
  fin_cases j <;> decide +kernel

private theorem nbrs0Tuple_ge3 (j : Fin 4) : 3 ≤ (nbrs0Tuple j).val := by
  fin_cases j <;> decide +kernel

private theorem nbrs2Tuple_edge (j : Fin 4) : TileTree.leafEdgeBool 2 (nbrs2Tuple j) = true := by
  fin_cases j <;> decide +kernel

private theorem nbrs2Tuple_ge3 (j : Fin 4) : 3 ≤ (nbrs2Tuple j).val := by
  fin_cases j <;> decide +kernel

/-- Neighbor-set equivalence at `u = leafVert T k 0` (`uA`). -/
private def stepEquiv0 {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    {a : (TileTree.graph T).neighborSet (uA_old k) // a ≠ ⟨w_old k, adj_uA_w R k⟩} ⊕ Fin 4 ≃
      (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 0) where
  toFun
    | .inl ⟨⟨v', hv'⟩, hne⟩ =>
      ⟨liftVert k v', by
        rw [leafVert_0]
        exact step_lift_adj k (uA_ne_w k) (fun h => hne (Subtype.ext h)) hv'⟩
    | .inr j =>
      ⟨TileTree.leafVert T k (nbrs0Tuple j), step_leaf_adj k (nbrs0Tuple_edge j)⟩
  invFun x :=
    if h : (TileTree.pullVert k x.1).isSome then
      let v' := (TileTree.pullVert k x.1).get h
      have hp : TileTree.pullVert k x.1 = some v' := (Option.some_get h).symm
      .inl ⟨⟨v', by
        have hadj := (step_adj_iff T k _ _).mp x.2
        rcases hadj with ⟨u'', v'', hu'', hv'', h'⟩ | ⟨a, b, hle, h0, hvb⟩
        · rw [leafVert_0, pullVert_liftVert k _ (uA_ne_w k)] at hu''
          rw [hp] at hv''
          cases hu''; cases hv''; exact h'
        · exfalso
          exact step_old_leaf_disjoint T k (by rw [leafVert_0]; exact pullVert_liftVert k _ (uA_ne_w k)) hp hle h0 hvb⟩,
        fun heq => (liftVert_pullVert k hp).2 (congrArg Subtype.val heq)⟩
    else
      match TileTree.leafIndex T k x.1 with
      | some 5 => .inr 0
      | some 11 => .inr 1
      | some 6 => .inr 2
      | _ => .inr 3
  left_inv y := by
    rcases y with ⟨⟨v', hv'⟩, hne⟩ | j
    · dsimp only
      have hp := pullVert_liftVert k v' (fun h => hne (Subtype.ext h))
      rw [dite_eq_left (by rw [hp]; rfl)]
      congr 1; apply Subtype.ext; apply Subtype.ext; dsimp only; simp [hp]
    · dsimp only
      have hp := pullVert_leafVert_ge3 T k (nbrs0Tuple j) (nbrs0Tuple_ge3 j)
      rw [dite_eq_right (by rw [hp]; simp), TileTree.leafIndex_leafVert]
      fin_cases j <;> rfl
  right_inv x := by
    dsimp only
    split_ifs with h
    · exact Subtype.ext (liftVert_pullVert k (Option.some_get h).symm).1
    · have hq : TileTree.pullVert k x.1 = none := Option.eq_none_iff_forall_ne_some.mpr (fun a ha => by rw [ha] at h; simp at h)
      have hadj := (step_adj_iff T k _ _).mp x.2
      rcases hadj with ⟨_, _, _, hv', _⟩ | ⟨a, b, hle, ha0, hxb⟩
      · rw [hq] at hv'; cases hv'
      · have ha : a = 0 := TileTree.leafVert_inj T k ha0.symm
        subst ha
        rw [hxb, TileTree.leafIndex_leafVert]
        rcases (t6_leafEdge_0_nbrs b).mp hle with rfl | rfl | rfl | rfl <;> exact Subtype.ext hxb.symm

/-- Neighbor-set equivalence at `u = leafVert T k 2` (`uB`). -/
private def stepEquiv2 {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    {a : (TileTree.graph T).neighborSet (uB_old k) // a ≠ ⟨w_old k, adj_uB_w R k⟩} ⊕ Fin 4 ≃
      (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 2) where
  toFun
    | .inl ⟨⟨v', hv'⟩, hne⟩ =>
      ⟨liftVert k v', by
        rw [leafVert_2]
        exact step_lift_adj k (uB_ne_w k) (fun h => hne (Subtype.ext h)) hv'⟩
    | .inr j =>
      ⟨TileTree.leafVert T k (nbrs2Tuple j), step_leaf_adj k (nbrs2Tuple_edge j)⟩
  invFun x :=
    if h : (TileTree.pullVert k x.1).isSome then
      let v' := (TileTree.pullVert k x.1).get h
      have hp : TileTree.pullVert k x.1 = some v' := (Option.some_get h).symm
      .inl ⟨⟨v', by
        have hadj := (step_adj_iff T k _ _).mp x.2
        rcases hadj with ⟨u'', v'', hu'', hv'', h'⟩ | ⟨a, b, hle, h2, hvb⟩
        · rw [leafVert_2, pullVert_liftVert k _ (uB_ne_w k)] at hu''
          rw [hp] at hv''
          cases hu''; cases hv''; exact h'
        · exfalso
          exact step_old_leaf_disjoint T k (by rw [leafVert_2]; exact pullVert_liftVert k _ (uB_ne_w k)) hp hle h2 hvb⟩,
        fun heq => (liftVert_pullVert k hp).2 (congrArg Subtype.val heq)⟩
    else
      match TileTree.leafIndex T k x.1 with
      | some 9 => .inr 0
      | some 7 => .inr 1
      | some 10 => .inr 2
      | _ => .inr 3
  left_inv y := by
    rcases y with ⟨⟨v', hv'⟩, hne⟩ | j
    · dsimp only
      have hp := pullVert_liftVert k v' (fun h => hne (Subtype.ext h))
      rw [dite_eq_left (by rw [hp]; rfl)]
      congr 1; apply Subtype.ext; apply Subtype.ext; dsimp only; simp [hp]
    · dsimp only
      have hp := pullVert_leafVert_ge3 T k (nbrs2Tuple j) (nbrs2Tuple_ge3 j)
      rw [dite_eq_right (by rw [hp]; simp), TileTree.leafIndex_leafVert]
      fin_cases j <;> rfl
  right_inv x := by
    dsimp only
    split_ifs with h
    · exact Subtype.ext (liftVert_pullVert k (Option.some_get h).symm).1
    · have hq : TileTree.pullVert k x.1 = none := Option.eq_none_iff_forall_ne_some.mpr (fun a ha => by rw [ha] at h; simp at h)
      have hadj := (step_adj_iff T k _ _).mp x.2
      rcases hadj with ⟨_, _, _, hv', _⟩ | ⟨a, b, hle, ha2, hxb⟩
      · rw [hq] at hv'; cases hv'
      · have ha : a = 2 := TileTree.leafVert_inj T k ha2.symm
        subst ha
        rw [hxb, TileTree.leafIndex_leafVert]
        rcases (t6_leafEdge_2_nbrs b).mp hle with rfl | rfl | rfl | rfl <;> exact Subtype.ext hxb.symm

/-- Neighbor-set equivalence at `u = leafVert T k 1` (`bp`), replacing `w_old` with `leafVert T k 9`. -/
private def stepEquiv1 {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    (TileTree.graph T).neighborSet (bp_old T k) ≃
      (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 1) where
  toFun x :=
    if h : x.1 = w_old k then
      ⟨TileTree.leafVert T k 9, step_leaf_adj k (by decide +kernel : TileTree.leafEdgeBool 1 9 = true)⟩
    else
      ⟨liftVert k x.1, by rw [leafVert_1]; exact step_lift_adj k (bp_ne_w T k) h x.2⟩
  invFun x :=
    match hp : TileTree.pullVert k x.1 with
    | some v' =>
      ⟨v', by
        have hadj := (step_adj_iff T k _ _).mp x.2
        rcases hadj with ⟨u'', v'', hu'', hv'', h⟩ | ⟨a, b, hle, h1, hvb⟩
        · rw [leafVert_1, pullVert_liftVert k _ (bp_ne_w T k)] at hu''
          rw [hp] at hv''
          cases hu''; cases hv''; exact h
        · exfalso
          exact step_old_leaf_disjoint T k (by rw [leafVert_1]; exact pullVert_liftVert k _ (bp_ne_w T k)) hp hle h1 hvb⟩
    | none => ⟨w_old k, adj_bp_w R k⟩
  left_inv y := by
    dsimp only
    split_ifs with h
    · split
      · rename_i v' hp
        rw [dite_eq_left h] at hp
        rw [pullVert_leafVert_ge3 T k 9 (by decide)] at hp; cases hp
      · exact Subtype.ext h.symm
    · split
      · rename_i v' hp
        rw [dite_eq_right h] at hp
        rw [pullVert_liftVert k y.1 h] at hp; cases hp; rfl
      · rename_i hp
        rw [dite_eq_right h] at hp
        rw [pullVert_liftVert k y.1 h] at hp; cases hp
  right_inv x := by
    dsimp only
    split
    · rename_i v' hp
      have hne := (liftVert_pullVert k hp).2
      rw [dite_eq_right hne]
      exact Subtype.ext (liftVert_pullVert k hp).1
    · rename_i hp
      rw [dite_eq_left rfl]
      have hadj := (step_adj_iff T k _ _).mp x.2
      rcases hadj with ⟨_, _, _, hv', _⟩ | ⟨a, b, hle, ha1, hxb⟩
      · rw [hp] at hv'; cases hv'
      · have ha : a = 1 := TileTree.leafVert_inj T k ha1.symm
        subst ha
        have hb : b = 9 := (t6_leafEdge_1_nbrs b).mp hle
        subst hb
        exact Subtype.ext hxb.symm

/-- Neighbor-set equivalence at any other old vertex `u` (`pullVert k u = some u'`, `u ∉ {L 0, L 1, L 2}`). -/
private def stepEquivOld {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    {u : TileTree.Vert (K + 1)} {u' : TileTree.Vert K}
    (hp : TileTree.pullVert k u = some u')
    (h0 : u ≠ TileTree.leafVert T k 0) (h1 : u ≠ TileTree.leafVert T k 1)
    (h2 : u ≠ TileTree.leafVert T k 2) :
    (TileTree.graph T).neighborSet u' ≃ (TileTree.graph (.step T k)).neighborSet u where
  toFun x :=
    have hne_u : u' ≠ w_old k := (liftVert_pullVert k hp).2
    have hne_x : x.1 ≠ w_old k := by
      intro hxw
      have hadj_w : (TileTree.graph T).Adj (w_old k) u' := (hxw ▸ x.2).symm
      rcases R.bridge_w_nbrs k u' hadj_w with rfl | rfl | rfl
      · exact h0 ((liftVert_pullVert k hp).1.symm.trans (leafVert_0 T k).symm)
      · exact h2 ((liftVert_pullVert k hp).1.symm.trans (leafVert_2 T k).symm)
      · exact h1 ((liftVert_pullVert k hp).1.symm.trans (leafVert_1 T k).symm)
    ⟨liftVert k x.1, by
      rw [← (liftVert_pullVert k hp).1]
      exact step_lift_adj k hne_u hne_x x.2⟩
  invFun x :=
    match hpx : TileTree.pullVert k x.1 with
    | some v' =>
      ⟨v', by
        have hadj := (step_adj_iff T k _ _).mp x.2
        rcases hadj with ⟨u'', v'', hu'', hv'', h⟩ | ⟨a, b, hle, hua, hxb⟩
        · rw [hp] at hu''; rw [hpx] at hv''
          cases hu''; cases hv''; exact h
        · exfalso; exact step_old_leaf_disjoint T k hp hpx hle hua hxb⟩
    | none =>
      absurd x.2 (by
        change ¬ (TileTree.graph (.step T k)).Adj u x.1
        rw [step_adj_iff]
        rintro (⟨_, _, _, hv', _⟩ | ⟨a, b, hle, hua, _⟩)
        · rw [hpx] at hv'; cases hv'
        · by_cases ha3 : 3 ≤ a.val
          · rw [hua, pullVert_leafVert_ge3 T k a ha3] at hp; cases hp
          · have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by
              fin_cases a <;> first | left; rfl | right; left; rfl | right; right; rfl | omega
            rcases ha012 with rfl | rfl | rfl
            · exact h0 hua
            · exact h1 hua
            · exact h2 hua)
  left_inv y := by
    dsimp only
    have hne_y : y.1 ≠ w_old k := by
      intro hxw
      have hadj_w : (TileTree.graph T).Adj (w_old k) u' := (hxw ▸ y.2).symm
      rcases R.bridge_w_nbrs k u' hadj_w with rfl | rfl | rfl
      · exact h0 ((liftVert_pullVert k hp).1.symm.trans (leafVert_0 T k).symm)
      · exact h2 ((liftVert_pullVert k hp).1.symm.trans (leafVert_2 T k).symm)
      · exact h1 ((liftVert_pullVert k hp).1.symm.trans (leafVert_1 T k).symm)
    split
    · rename_i v' hpy
      rw [pullVert_liftVert k y.1 hne_y] at hpy; cases hpy; rfl
    · rename_i hpy
      rw [pullVert_liftVert k y.1 hne_y] at hpy; cases hpy
  right_inv x := by
    dsimp only
    split
    · rename_i v' hpx
      exact Subtype.ext (liftVert_pullVert k hpx).1
    · rename_i hpx
      exfalso
      have hadj := (step_adj_iff T k _ _).mp x.2
      rcases hadj with ⟨_, _, _, hv', _⟩ | ⟨a, b, hle, hua, _⟩
      · rw [hpx] at hv'; cases hv'
      · by_cases ha3 : 3 ≤ a.val
        · rw [hua, pullVert_leafVert_ge3 T k a ha3] at hp; cases hp
        · have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by
            fin_cases a <;> first | left; rfl | right; left; rfl | right; right; rfl | omega
          rcases ha012 with rfl | rfl | rfl
          · exact h0 hua
          · exact h1 hua
          · exact h2 hua

/-- Neighbor-set equivalence at a fresh leaf vertex `u = leafVert T k a` (`3 ≤ a.val`). -/
private def stepEquivNew (T : TileTree K) (k : Fin (K + 2)) (a : Fin 12) (ha : 3 ≤ a.val) :
    {b : Fin 12 // t6AdjBool a b = true} ≃
      (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k a) where
  toFun x :=
    ⟨TileTree.leafVert T k x.1, step_leaf_adj k ((t6_rot_leaf_full a ha x.1).trans x.2)⟩
  invFun x :=
    match hli : TileTree.leafIndex T k x.1 with
    | some b =>
      ⟨b, by
        have hadj := (step_adj_iff T k _ _).mp x.2
        rcases hadj with ⟨_, _, hu', _, _⟩ | ⟨a', b', hle, ha', hxb⟩
        · rw [pullVert_leafVert_ge3 T k a ha] at hu'; cases hu'
        · have hae : a = a' := TileTree.leafVert_inj T k ha'
          subst hae
          rw [hxb, TileTree.leafIndex_leafVert] at hli
          cases hli
          exact (t6_rot_leaf_full a ha b).symm.trans hle⟩
    | none =>
      absurd x.2 (by
        change ¬ (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k a) x.1
        rw [step_adj_iff]
        rintro (⟨_, _, hu', _, _⟩ | ⟨_, _, _, _, hxb⟩)
        · rw [pullVert_leafVert_ge3 T k a ha] at hu'; cases hu'
        · rw [hxb, TileTree.leafIndex_leafVert] at hli; cases hli)
  left_inv y := by
    dsimp only
    split
    · rename_i b hli
      rw [TileTree.leafIndex_leafVert] at hli; cases hli; rfl
    · rename_i hli
      rw [TileTree.leafIndex_leafVert] at hli; cases hli
  right_inv x := by
    dsimp only
    split
    · rename_i b hli
      have hadj := (step_adj_iff T k _ _).mp x.2
      rcases hadj with ⟨_, _, hu', _, _⟩ | ⟨_, b', _, _, hxb⟩
      · rw [pullVert_leafVert_ge3 T k a ha] at hu'; cases hu'
      · rw [hxb, TileTree.leafIndex_leafVert] at hli
        cases hli
        exact Subtype.ext hxb.symm
    · rename_i hli
      exfalso
      have hadj := (step_adj_iff T k _ _).mp x.2
      rcases hadj with ⟨_, _, hu', _, _⟩ | ⟨_, _, _, _, hxb⟩
      · rw [pullVert_leafVert_ge3 T k a ha] at hu'; cases hu'
      · rw [hxb, TileTree.leafIndex_leafVert] at hli; cases hli

private theorem w0_A_not_fixed {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    R.rot.neighborRotation (uA_old k) ⟨w_old k, adj_uA_w R k⟩ ≠ ⟨w_old k, adj_uA_w R k⟩ := by
  intro h
  have h1 := congrArg (fun z => (SimpleGraph.dartOfNeighborSet _ (uA_old k) z).snd) h
  rw [R.rot.neighbor_rotation_dart] at h1
  have h2 := R.bridge_next_A k (adj_uA_w R k)
  change (R.rot.next ⟨(uA_old k, w_old k), adj_uA_w R k⟩).snd = w_old k at h1
  rw [h2] at h1
  exact bp_ne_w T k h1

private theorem w0_B_not_fixed {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    R.rot.neighborRotation (uB_old k) ⟨w_old k, adj_uB_w R k⟩ ≠ ⟨w_old k, adj_uB_w R k⟩ := by
  intro h
  have h1 := congrArg (fun z => (SimpleGraph.dartOfNeighborSet _ (uB_old k) z).snd) h
  rw [R.rot.neighbor_rotation_dart] at h1
  let iB : Fin (2 * (K + 2)) := ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
  have hprev : (⟨(iB.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) =
      ⟨2 * k.val + 1, by omega⟩ := by
    apply Fin.ext; dsimp only [iB]
    have hk := k.isLt
    by_cases hl : k.val + 1 = K + 2
    · rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hm : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hsub : 2 * k.val + 2 + 2 * (K + 2) - 1 = (2 * k.val + 1) + 2 * (K + 2) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 := R.outer_next iB (by rw [hprev]; exact adj_uB_w R k)
  have hd_eq : (⟨(uB_old k, w_old k), adj_uB_w R k⟩ : (TileTree.graph T).Dart) =
      ⟨(.inl iB, .inl ⟨(iB.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩),
        by rw [hprev]; exact adj_uB_w R k⟩ :=
    Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hprev.symm))
  have h3 : (R.rot.next ⟨(uB_old k, w_old k), adj_uB_w R k⟩).snd =
      .inl ⟨(iB.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ :=
    (congrArg (fun d => (R.rot.next d).snd) hd_eq).trans h2
  change (R.rot.next ⟨(uB_old k, w_old k), adj_uB_w R k⟩).snd = w_old k at h1
  rw [h3] at h1
  have hv := congrArg Fin.val (Sum.inl.inj h1)
  dsimp only [iB, w_old] at hv
  have hk := k.isLt
  by_cases hl : k.val + 1 = K + 2
  · rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have hm1 : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-- Local cyclic neighbor permutation at every vertex `u` of `TileTree.graph (.step T k)`. -/
private def stepLocalPerm {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) (u : TileTree.Vert (K + 1)) :
    Equiv.Perm ((TileTree.graph (.step T k)).neighborSet u) :=
  if hu0 : u = TileTree.leafVert T k 0 then
    hu0 ▸ (stepEquiv0 R k).permCongr
      (splice4Perm (R.rot.neighborRotation (uA_old k)) ⟨w_old k, adj_uA_w R k⟩ (w0_A_not_fixed R k))
  else if hu1 : u = TileTree.leafVert T k 1 then
    hu1 ▸ (stepEquiv1 R k).permCongr (R.rot.neighborRotation (bp_old T k))
  else if hu2 : u = TileTree.leafVert T k 2 then
    hu2 ▸ (stepEquiv2 R k).permCongr
      (splice4Perm (R.rot.neighborRotation (uB_old k)) ⟨w_old k, adj_uB_w R k⟩ (w0_B_not_fixed R k))
  else
    match hpu : TileTree.pullVert k u with
    | some u' => (stepEquivOld R k hpu hu0 hu1 hu2).permCongr (R.rot.neighborRotation u')
    | none =>
      match hli : TileTree.leafIndex T k u with
      | some a =>
        have ha : 3 ≤ a.val ∧ u = TileTree.leafVert T k a := by
          rcases vert_step_cases T k u with ⟨v', hv'⟩ | ⟨a', ha', rfl⟩
          · rw [hv'] at hpu; cases hpu
          · rw [TileTree.leafIndex_leafVert] at hli; cases hli; exact ⟨ha', rfl⟩
        ha.2 ▸ (stepEquivNew T k a ha.1).permCongr (t6RevLocalPerm a)
      | none =>
        absurd hli (by
          rcases vert_step_cases T k u with ⟨v', hv'⟩ | ⟨a', _, rfl⟩
          · rw [hv'] at hpu; cases hpu
          · rw [TileTree.leafIndex_leafVert]; simp)

private theorem stepLocalPerm_cyclic {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (u : TileTree.Vert (K + 1)) :
    ∀ x y : (TileTree.graph (.step T k)).neighborSet u, ∃ m : ℕ, (stepLocalPerm R k u)^[m] x = y := by
  unfold stepLocalPerm
  split_ifs with hu0 hu1 hu2
  · subst hu0
    exact permCongr_cyclic _ _ (splice4Perm_cyclic _ _ _ (R.rot.neighbor_rotation_cyclic (uA_old k)))
  · subst hu1
    exact permCongr_cyclic _ _ (R.rot.neighbor_rotation_cyclic (bp_old T k))
  · subst hu2
    exact permCongr_cyclic _ _ (splice4Perm_cyclic _ _ _ (R.rot.neighbor_rotation_cyclic (uB_old k)))
  · split
    · rename_i u' hpu
      exact permCongr_cyclic _ _ (R.rot.neighbor_rotation_cyclic u')
    · rename_i hpu
      split
      · rename_i a hli
        have ha : 3 ≤ a.val ∧ u = TileTree.leafVert T k a := by
          rcases vert_step_cases T k u with ⟨v', hv'⟩ | ⟨a', ha', rfl⟩
          · rw [hv'] at hpu; cases hpu
          · rw [TileTree.leafIndex_leafVert] at hli; cases hli; exact ⟨ha', rfl⟩
        rcases ha with ⟨ha3, rfl⟩
        exact permCongr_cyclic _ _ (t6RevLocalPerm_cyclic a)
      · rename_i hli
        exfalso
        rcases vert_step_cases T k u with ⟨v', hv'⟩ | ⟨a', _, rfl⟩
        · rw [hv'] at hpu; cases hpu
        · rw [TileTree.leafIndex_leafVert] at hli; cases hli

/-- The induced `RotationSystem` on `TileTree.graph (.step T k)`. -/
def stepRot {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    RotationSystem (TileTree.graph (.step T k)) :=
  rotationOfLocalPerms (stepLocalPerm R k) (stepLocalPerm_cyclic R k)

/-! ### 4.5 Exact Evaluation Lemmas for `stepRot` and `tileTreeRotStep` -/

private theorem neighborRotation_snd {V : Type*} {G : SimpleGraph V}
    (rot : RotationSystem G) (u v : V) (h : G.Adj u v) :
    (rot.neighborRotation u ⟨v, h⟩).1 = (rot.next ⟨(u, v), h⟩).snd := by
  have hd := rot.neighbor_rotation_dart u ⟨v, h⟩
  simpa [SimpleGraph.dartOfNeighborSet] using congrArg (fun d : G.Dart => d.snd) hd

private theorem stepRot_next_eq {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (u v : TileTree.Vert (K + 1)) (h : (TileTree.graph (.step T k)).Adj u v) :
    ((stepRot R k).next ⟨(u, v), h⟩).snd = (stepLocalPerm R k u ⟨v, h⟩).1 := rfl

theorem stepRot_next_L0_leaf {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (j : Fin 4) (h : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 0) (TileTree.leafVert T k (nbrs0Tuple j))) :
    ((stepRot R k).next ⟨(TileTree.leafVert T k 0, TileTree.leafVert T k (nbrs0Tuple j)), h⟩).snd =
      match j.val with
      | 0 => TileTree.leafVert T k 11
      | 1 => TileTree.leafVert T k 6
      | 2 => TileTree.leafVert T k 9
      | _ => TileTree.leafVert T k 1 := by
  rw [stepRot_next_eq]
  unfold stepLocalPerm
  rw [dite_eq_left rfl]
  have hx : (⟨TileTree.leafVert T k (nbrs0Tuple j), h⟩ : (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 0)) =
      stepEquiv0 R k (.inr j) := rfl
  rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  fin_cases j
  · rfl
  · rfl
  · rfl
  · change liftVert k (R.rot.neighborRotation (uA_old k) ⟨w_old k, adj_uA_w R k⟩).1 = TileTree.leafVert T k 1
    rw [neighborRotation_snd, R.bridge_next_A k (adj_uA_w R k), leafVert_1]

theorem stepRot_next_L0_old {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    {v' : TileTree.Vert K} (hv' : v' ≠ w_old k)
    (hadj : (TileTree.graph T).Adj (uA_old k) v')
    (h : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 0) (liftVert k v')) :
    ((stepRot R k).next ⟨(TileTree.leafVert T k 0, liftVert k v'), h⟩).snd =
      if (R.rot.next ⟨(uA_old k, v'), hadj⟩).snd = w_old k then
        TileTree.leafVert T k 5
      else
        liftVert k (R.rot.next ⟨(uA_old k, v'), hadj⟩).snd := by
  rw [stepRot_next_eq]
  unfold stepLocalPerm
  rw [dite_eq_left rfl]
  let a : {x : (TileTree.graph T).neighborSet (uA_old k) // x ≠ ⟨w_old k, adj_uA_w R k⟩} :=
    ⟨⟨v', hadj⟩, fun heq => hv' (congrArg Subtype.val heq)⟩
  have hx : (⟨liftVert k v', h⟩ : (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 0)) =
      stepEquiv0 R k (.inl a) := rfl
  rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change (stepEquiv0 R k (if h1 : R.rot.neighborRotation (uA_old k) ⟨v', hadj⟩ = ⟨w_old k, adj_uA_w R k⟩
      then .inr 0 else .inl ⟨_, h1⟩)).1 = _
  have hiff : (R.rot.neighborRotation (uA_old k) ⟨v', hadj⟩ = ⟨w_old k, adj_uA_w R k⟩) ↔
      (R.rot.next ⟨(uA_old k, v'), hadj⟩).snd = w_old k := by
    rw [Subtype.ext_iff, neighborRotation_snd]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact congrArg (liftVert k) (neighborRotation_snd R.rot (uA_old k) v' hadj)

theorem stepRot_next_L2_leaf {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (j : Fin 4) (h : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 2) (TileTree.leafVert T k (nbrs2Tuple j))) :
    ((stepRot R k).next ⟨(TileTree.leafVert T k 2, TileTree.leafVert T k (nbrs2Tuple j)), h⟩).snd =
      match j.val with
      | 0 => TileTree.leafVert T k 7
      | 1 => TileTree.leafVert T k 10
      | 2 => TileTree.leafVert T k 3
      | _ => liftVert k (R.rot.next ⟨(uB_old k, w_old k), adj_uB_w R k⟩).snd := by
  rw [stepRot_next_eq]
  unfold stepLocalPerm
  rw [dite_eq_right (leafVert_0_ne_2 T k).symm, dite_eq_right (leafVert_1_ne_2 T k).symm, dite_eq_left rfl]
  have hx : (⟨TileTree.leafVert T k (nbrs2Tuple j), h⟩ : (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 2)) =
      stepEquiv2 R k (.inr j) := rfl
  rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  fin_cases j
  · rfl
  · rfl
  · rfl
  · change liftVert k (R.rot.neighborRotation (uB_old k) ⟨w_old k, adj_uB_w R k⟩).1 = _
    rw [neighborRotation_snd]; rfl

theorem stepRot_next_L2_old {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    {v' : TileTree.Vert K} (hv' : v' ≠ w_old k)
    (hadj : (TileTree.graph T).Adj (uB_old k) v')
    (h : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 2) (liftVert k v')) :
    ((stepRot R k).next ⟨(TileTree.leafVert T k 2, liftVert k v'), h⟩).snd =
      if (R.rot.next ⟨(uB_old k, v'), hadj⟩).snd = w_old k then
        TileTree.leafVert T k 9
      else
        liftVert k (R.rot.next ⟨(uB_old k, v'), hadj⟩).snd := by
  rw [stepRot_next_eq]
  unfold stepLocalPerm
  rw [dite_eq_right (leafVert_0_ne_2 T k).symm, dite_eq_right (leafVert_1_ne_2 T k).symm, dite_eq_left rfl]
  let a : {x : (TileTree.graph T).neighborSet (uB_old k) // x ≠ ⟨w_old k, adj_uB_w R k⟩} :=
    ⟨⟨v', hadj⟩, fun heq => hv' (congrArg Subtype.val heq)⟩
  have hx : (⟨liftVert k v', h⟩ : (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 2)) =
      stepEquiv2 R k (.inl a) := rfl
  rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change (stepEquiv2 R k (if h1 : R.rot.neighborRotation (uB_old k) ⟨v', hadj⟩ = ⟨w_old k, adj_uB_w R k⟩
      then .inr 0 else .inl ⟨_, h1⟩)).1 = _
  have hiff : (R.rot.neighborRotation (uB_old k) ⟨v', hadj⟩ = ⟨w_old k, adj_uB_w R k⟩) ↔
      (R.rot.next ⟨(uB_old k, v'), hadj⟩).snd = w_old k := by
    rw [Subtype.ext_iff, neighborRotation_snd]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact congrArg (liftVert k) (neighborRotation_snd R.rot (uB_old k) v' hadj)

private theorem stepEquiv1_apply_val {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (x : (TileTree.graph T).neighborSet (bp_old T k)) :
    (stepEquiv1 R k x).1 = if x.1 = w_old k then TileTree.leafVert T k 9 else liftVert k x.1 := by
  simp only [stepEquiv1, Equiv.coe_fn_mk]
  split_ifs <;> rfl

theorem stepRot_next_L1_9 {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (h : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 1) (TileTree.leafVert T k 9)) :
    ((stepRot R k).next ⟨(TileTree.leafVert T k 1, TileTree.leafVert T k 9), h⟩).snd =
      TileTree.leafVert T k 2 := by
  rw [stepRot_next_eq]
  unfold stepLocalPerm
  rw [dite_eq_right (leafVert_0_ne_1 T k).symm, dite_eq_left rfl]
  have hx : (⟨TileTree.leafVert T k 9, h⟩ : (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 1)) =
      stepEquiv1 R k ⟨w_old k, adj_bp_w R k⟩ :=
    Subtype.ext (by rw [stepEquiv1_apply_val]; simp)
  rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply, stepEquiv1_apply_val]
  have hnxt : (R.rot.neighborRotation (bp_old T k) ⟨w_old k, adj_bp_w R k⟩).1 = uB_old k := by
    rw [neighborRotation_snd, R.bridge_next_bp_w k (adj_bp_w R k)]
  rw [hnxt, ite_eq_right (uB_ne_w k), leafVert_2]

theorem stepRot_next_L1_old {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    {v' : TileTree.Vert K} (hv' : v' ≠ w_old k)
    (hadj : (TileTree.graph T).Adj (bp_old T k) v')
    (h : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 1) (liftVert k v')) :
    ((stepRot R k).next ⟨(TileTree.leafVert T k 1, liftVert k v'), h⟩).snd =
      if (R.rot.next ⟨(bp_old T k, v'), hadj⟩).snd = w_old k then
        TileTree.leafVert T k 9
      else
        liftVert k (R.rot.next ⟨(bp_old T k, v'), hadj⟩).snd := by
  rw [stepRot_next_eq]
  unfold stepLocalPerm
  rw [dite_eq_right (leafVert_0_ne_1 T k).symm, dite_eq_left rfl]
  have hx : (⟨liftVert k v', h⟩ : (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k 1)) =
      stepEquiv1 R k ⟨v', hadj⟩ :=
    Subtype.ext (by rw [stepEquiv1_apply_val, ite_eq_right hv'])
  rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply, stepEquiv1_apply_val, neighborRotation_snd]

theorem stepRot_next_old {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    {u : TileTree.Vert (K + 1)} {u' v' : TileTree.Vert K}
    (hp : TileTree.pullVert k u = some u')
    (h0 : u ≠ TileTree.leafVert T k 0) (h1 : u ≠ TileTree.leafVert T k 1)
    (h2 : u ≠ TileTree.leafVert T k 2)
    (hadj : (TileTree.graph T).Adj u' v')
    (h : (TileTree.graph (.step T k)).Adj u (liftVert k v')) :
    ((stepRot R k).next ⟨(u, liftVert k v'), h⟩).snd =
      liftVert k (R.rot.next ⟨(u', v'), hadj⟩).snd := by
  rw [stepRot_next_eq]
  unfold stepLocalPerm
  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
  split
  · rename_i u'' hpu'
    have hu'' : u'' = u' := Option.some.inj (hpu'.symm.trans hp)
    subst hu''
    have hx : (⟨liftVert k v', h⟩ : (TileTree.graph (.step T k)).neighborSet u) =
        stepEquivOld R k hpu' h0 h1 h2 ⟨v', hadj⟩ := rfl
    rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg (liftVert k) (neighborRotation_snd R.rot u'' v' hadj)
  · rename_i hpu'
    rw [hp] at hpu'; cases hpu'

theorem stepRot_next_new {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (a b : Fin 12) (ha : 3 ≤ a.val) (hab : t6AdjBool a b = true)
    (h : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k a) (TileTree.leafVert T k b)) :
    ((stepRot R k).next ⟨(TileTree.leafVert T k a, TileTree.leafVert T k b), h⟩).snd =
      TileTree.leafVert T k (t6NextNbrRev a b) := by
  rw [stepRot_next_eq]
  unfold stepLocalPerm
  have h0 : TileTree.leafVert T k a ≠ TileTree.leafVert T k 0 := fun heq => by
    have := TileTree.leafVert_inj T k heq; subst this; simp at ha
  have h1 : TileTree.leafVert T k a ≠ TileTree.leafVert T k 1 := fun heq => by
    have := TileTree.leafVert_inj T k heq; subst this; simp at ha
  have h2 : TileTree.leafVert T k a ≠ TileTree.leafVert T k 2 := fun heq => by
    have := TileTree.leafVert_inj T k heq; subst this; simp at ha
  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
  split
  · rename_i u' hpu
    rw [pullVert_leafVert_ge3 T k a ha] at hpu; cases hpu
  · split
    · rename_i a' hli
      rw [TileTree.leafIndex_leafVert] at hli; cases hli
      have hx : (⟨TileTree.leafVert T k b, h⟩ : (TileTree.graph (.step T k)).neighborSet (TileTree.leafVert T k a)) =
          stepEquivNew T k a ha ⟨b, hab⟩ := rfl
      rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    · rename_i hli
      rw [TileTree.leafIndex_leafVert] at hli; cases hli

/-- Unified evaluation of `stepRot.next` on any lifted old dart `(u, liftVert k v')` whose old
successor is not `w_old k`! -/
theorem stepRot_next_old_generic {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    {u : TileTree.Vert (K + 1)} {u' v' : TileTree.Vert K}
    (hp : TileTree.pullVert k u = some u') (hv' : v' ≠ w_old k)
    (hadj : (TileTree.graph T).Adj u' v')
    (h : (TileTree.graph (.step T k)).Adj u (liftVert k v'))
    (hnxt_ne : (R.rot.next ⟨(u', v'), hadj⟩).snd ≠ w_old k) :
    ((stepRot R k).next ⟨(u, liftVert k v'), h⟩).snd =
      liftVert k (R.rot.next ⟨(u', v'), hadj⟩).snd := by
  by_cases h0 : u = TileTree.leafVert T k 0
  · subst h0
    have hu' : u' = uA_old k := by
      rw [leafVert_0, pullVert_liftVert k _ (uA_ne_w k)] at hp; exact Option.some.inj hp.symm
    subst hu'
    rw [stepRot_next_L0_old R k hv' hadj h, ite_eq_right hnxt_ne]
  · by_cases h1 : u = TileTree.leafVert T k 1
    · subst h1
      have hu' : u' = bp_old T k := by
        rw [leafVert_1, pullVert_liftVert k _ (bp_ne_w T k)] at hp; exact Option.some.inj hp.symm
      subst hu'
      rw [stepRot_next_L1_old R k hv' hadj h, ite_eq_right hnxt_ne]
    · by_cases h2 : u = TileTree.leafVert T k 2
      · subst h2
        have hu' : u' = uB_old k := by
          rw [leafVert_2, pullVert_liftVert k _ (uB_ne_w k)] at hp; exact Option.some.inj hp.symm
        subst hu'
        rw [stepRot_next_L2_old R k hv' hadj h, ite_eq_right hnxt_ne]
      · exact stepRot_next_old R k hp h0 h1 h2 hadj h

/-- Evaluation of `stepRot.next` on any `t6LeafSafeStep a b = true` leaf dart `(leafVert b, leafVert a)`. -/
theorem stepRot_next_leaf_safe {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (a b : Fin 12) (hsafe : t6LeafSafeStep a b = true)
    (h : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k b) (TileTree.leafVert T k a)) :
    ((stepRot R k).next ⟨(TileTree.leafVert T k b, TileTree.leafVert T k a), h⟩).snd =
      TileTree.leafVert T k (t6NextNbrRev b a) := by
  unfold t6LeafSafeStep at hsafe
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    Bool.and_eq_false_iff] at hsafe
  rcases hsafe with ⟨⟨⟨hle, hb1⟩, hnot09⟩, hnot23⟩
  by_cases hb3 : 3 ≤ b.val
  · exact stepRot_next_new R k b a hb3 ((t6_rot_leaf_full b hb3 a).symm.trans ((t6_leafEdge_symm b a).trans hle)) h
  · have hb02 : b = 0 ∨ b = 2 := by
      fin_cases b <;> first | left; rfl | right; rfl | exact absurd rfl hb1 | omega
    rcases hb02 with rfl | rfl
    · rcases (t6_leafEdge_0_nbrs a).mp ((t6_leafEdge_symm 0 a).trans hle) with rfl | rfl | rfl | rfl
      · exact (stepRot_next_L0_leaf R k 0 h).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
      · exact (stepRot_next_L0_leaf R k 1 h).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
      · exact (stepRot_next_L0_leaf R k 2 h).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
      · exfalso; exact absurd rfl (hnot09.resolve_left (fun hc => hc rfl))
    · rcases (t6_leafEdge_2_nbrs a).mp ((t6_leafEdge_symm 2 a).trans hle) with rfl | rfl | rfl | rfl
      · exact (stepRot_next_L2_leaf R k 0 h).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
      · exact (stepRot_next_L2_leaf R k 1 h).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
      · exact (stepRot_next_L2_leaf R k 2 h).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
      · exfalso; exact absurd rfl (hnot23.resolve_left (fun hc => hc rfl))

private theorem step_outer_adj {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (i : Fin (2 * (K + 3))) :
    (TileTree.graph (.step T k)).Adj (.inl i)
      (.inl ⟨(i.val + 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩) := by
  have hk := k.isLt; have hi := i.isLt
  by_cases h1 : i.val = 2 * k.val
  · have hi0 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 0 :=
      congrArg Sum.inl (Fin.ext h1)
    have hn5 : (Sum.inl ⟨(i.val + 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert (K + 1)) =
        TileTree.leafVert T k 5 :=
      congrArg Sum.inl (Fin.ext (by change (i.val + 1) % (2 * (K + 3)) = 2 * k.val + 1; rw [Nat.mod_eq_of_lt (by omega)]; omega))
    rw [hi0, hn5]; exact step_leaf_adj k (by decide +kernel)
  · by_cases h2 : i.val = 2 * k.val + 1
    · have hi5 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 5 :=
        congrArg Sum.inl (Fin.ext h2)
      have hn4 : (Sum.inl ⟨(i.val + 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert (K + 1)) =
          TileTree.leafVert T k 4 :=
        congrArg Sum.inl (Fin.ext (by change (i.val + 1) % (2 * (K + 3)) = 2 * k.val + 2; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      rw [hi5, hn4]; exact step_leaf_adj k (by decide +kernel)
    · by_cases h3 : i.val = 2 * k.val + 2
      · have hi4 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 4 :=
          congrArg Sum.inl (Fin.ext h3)
        have hn3 : (Sum.inl ⟨(i.val + 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert (K + 1)) =
            TileTree.leafVert T k 3 :=
          congrArg Sum.inl (Fin.ext (by change (i.val + 1) % (2 * (K + 3)) = 2 * k.val + 3; rw [Nat.mod_eq_of_lt (by omega)]; omega))
        rw [hi4, hn3]; exact step_leaf_adj k (by decide +kernel)
      · by_cases h4 : i.val = 2 * k.val + 3
        · have hi3 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 3 :=
            congrArg Sum.inl (Fin.ext h4)
          have hn2 : (Sum.inl ⟨(i.val + 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert (K + 1)) =
              TileTree.leafVert T k 2 :=
            congrArg Sum.inl (Fin.ext (by change (i.val + 1) % (2 * (K + 3)) = (2 * k.val + 4) % (2 * (K + 3)); rw [h4]))
          rw [hi3, hn2]; exact step_leaf_adj k (by decide +kernel)
        · -- Old outer edge lifted by liftVert k!
          have hpull_i : ∃ i' : Fin (2 * (K + 2)),
              TileTree.pullVert k (.inl i) = some (.inl i') ∧
              TileTree.pullVert k (.inl ⟨(i.val + 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩) =
                some (.inl ⟨(i'.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) := by
            by_cases hlt : i.val < 2 * k.val
            · refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
              · dsimp only [TileTree.pullVert]; rw [dite_eq_left (by omega)]
              · dsimp only [TileTree.pullVert]
                rw [dite_eq_left (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
                congr 2; apply Fin.ext; dsimp only
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            · have hge : 2 * k.val + 4 ≤ i.val := by omega
              refine ⟨⟨i.val - 2, by omega⟩, ?_, ?_⟩
              · dsimp only [TileTree.pullVert]
                rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              · by_cases hlast : i.val + 1 = 2 * (K + 3)
                · have hm1 : (i.val + 1) % (2 * (K + 3)) = 0 := by rw [hlast, Nat.mod_self]
                  have hm2 : (i.val - 2 + 1) % (2 * (K + 2)) = 0 := by
                    rw [show i.val - 2 + 1 = 2 * (K + 2) by omega, Nat.mod_self]
                  dsimp only [TileTree.pullVert]
                  rw [dite_eq_left (by rw [hm1]; omega)]
                  congr 2; apply Fin.ext; dsimp only; rw [hm1, hm2]
                · have hm1 : (i.val + 1) % (2 * (K + 3)) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                  have hm2 : (i.val - 2 + 1) % (2 * (K + 2)) = i.val - 1 := by
                    rw [show i.val - 2 + 1 = i.val - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
                  dsimp only [TileTree.pullVert]
                  rw [dite_eq_right (by rw [hm1]; omega), dite_eq_right (by rw [hm1]; omega)]
                  congr 2; apply Fin.ext; dsimp only; rw [hm1, hm2]; omega
          obtain ⟨i', hpi, hpn⟩ := hpull_i
          exact (step_adj_iff T k _ _).mpr (Or.inl ⟨.inl i', .inl ⟨(i'.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩, hpi, hpn, R.outer_adj i'⟩)

private theorem step_outer_next {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (i : Fin (2 * (K + 3)))
    (h : (TileTree.graph (.step T k)).Adj (.inl i)
      (.inl ⟨(i.val + 2 * (K + 3) - 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩)) :
    ((stepRot R k).next ⟨(.inl i, .inl ⟨(i.val + 2 * (K + 3) - 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩), h⟩).snd =
      .inl ⟨(i.val + 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ := by
  have hk := k.isLt; have hi := i.isLt
  let pFin : Fin (2 * (K + 3)) := ⟨(i.val + 2 * (K + 3) - 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩
  let nFin : Fin (2 * (K + 3)) := ⟨(i.val + 1) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩
  by_cases h0 : i.val = 2 * k.val
  · have hi0 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 0 := congrArg Sum.inl (Fin.ext h0)
    have hn5 : (Sum.inl nFin : TileTree.Vert (K + 1)) = TileTree.leafVert T k 5 :=
      congrArg Sum.inl (Fin.ext (by change (i.val + 1) % (2 * (K + 3)) = 2 * k.val + 1; rw [Nat.mod_eq_of_lt (by omega)]; omega))
    let pOld : Fin (2 * (K + 2)) := ⟨(2 * k.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
    have hp_ne : (Sum.inl pOld : TileTree.Vert K) ≠ w_old k := by
      intro heq
      have hv := congrArg Fin.val (Sum.inl.inj heq)
      dsimp only [pOld, w_old] at hv
      by_cases hk0 : k.val = 0
      · rw [hk0, show 2 * 0 + 2 * (K + 2) - 1 = 2 * (K + 2) - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hs : 2 * k.val + 2 * (K + 2) - 1 = (2 * k.val - 1) + 2 * (K + 2) := by omega
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hp_lift : (Sum.inl pFin : TileTree.Vert (K + 1)) = liftVert k (.inl pOld) := by
      dsimp only [liftVert, pFin, pOld]
      by_cases hk0 : k.val = 0
      · have h1 : (i.val + 2 * (K + 3) - 1) % (2 * (K + 3)) = 2 * (K + 3) - 1 := by
          rw [h0, hk0, show 2 * 0 + 2 * (K + 3) - 1 = 2 * (K + 3) - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h2 : (2 * k.val + 2 * (K + 2) - 1) % (2 * (K + 2)) = 2 * (K + 2) - 1 := by
          rw [hk0, show 2 * 0 + 2 * (K + 2) - 1 = 2 * (K + 2) - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_right (by rw [h2]; omega)]
        congr 1; apply Fin.ext; dsimp only; rw [h1, h2]; omega
      · have h1 : (i.val + 2 * (K + 3) - 1) % (2 * (K + 3)) = 2 * k.val - 1 := by
          have hs : i.val + 2 * (K + 3) - 1 = (2 * k.val - 1) + 2 * (K + 3) := by omega
          rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (2 * k.val + 2 * (K + 2) - 1) % (2 * (K + 2)) = 2 * k.val - 1 := by
          have hs : 2 * k.val + 2 * (K + 2) - 1 = (2 * k.val - 1) + 2 * (K + 2) := by omega
          rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left (by rw [h2]; omega)]
        congr 1; apply Fin.ext; dsimp only; rw [h1, h2]
    have hadj_old : (TileTree.graph T).Adj (uA_old k) (.inl pOld) := by
      have h1 := R.outer_adj pOld
      have hm : (⟨(pOld.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) =
          ⟨2 * k.val, by omega⟩ := by
        apply Fin.ext; dsimp only [pOld]
        by_cases hk0 : k.val = 0
        · have hm0 : (2 * k.val + 2 * (K + 2) - 1) % (2 * (K + 2)) = 2 * (K + 2) - 1 := by
            rw [hk0, show 2 * 0 + 2 * (K + 2) - 1 = 2 * (K + 2) - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hm0, show 2 * (K + 2) - 1 + 1 = 2 * (K + 2) by omega, Nat.mod_self, hk0]
        · have hm0 : (2 * k.val + 2 * (K + 2) - 1) % (2 * (K + 2)) = 2 * k.val - 1 := by
            have hs : 2 * k.val + 2 * (K + 2) - 1 = (2 * k.val - 1) + 2 * (K + 2) := by omega
            rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm0, show 2 * k.val - 1 + 1 = 2 * k.val by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hm] at h1; exact h1.symm
    have hnxt_w : (R.rot.next ⟨(uA_old k, .inl pOld), hadj_old⟩).snd = w_old k := by
      have h1 := R.outer_next ⟨2 * k.val, by omega⟩ hadj_old
      refine h1.trans ?_
      congr 1; apply Fin.ext; change (2 * k.val + 1) % (2 * (K + 2)) = 2 * k.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    have hstep := stepRot_next_L0_old R k hp_ne hadj_old (by rw [← hi0, ← hp_lift]; exact h)
    rw [ite_eq_left hnxt_w] at hstep
    calc ((stepRot R k).next ⟨(.inl i, .inl pFin), h⟩).snd
        = ((stepRot R k).next ⟨(TileTree.leafVert T k 0, liftVert k (.inl pOld)), by rw [← hi0, ← hp_lift]; exact h⟩).snd :=
          congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hi0 hp_lift))
      _ = TileTree.leafVert T k 5 := hstep
      _ = .inl nFin := hn5.symm
  · by_cases h1 : i.val = 2 * k.val + 1
    · have hi5 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 5 := congrArg Sum.inl (Fin.ext h1)
      have hp0 : (Sum.inl pFin : TileTree.Vert (K + 1)) = TileTree.leafVert T k 0 := by
        congr 1; apply Fin.ext; dsimp only [pFin]
        have hs : i.val + 2 * (K + 3) - 1 = 2 * k.val + 2 * (K + 3) := by omega
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hn4 : (Sum.inl nFin : TileTree.Vert (K + 1)) = TileTree.leafVert T k 4 :=
        congrArg Sum.inl (Fin.ext (by change (i.val + 1) % (2 * (K + 3)) = 2 * k.val + 2; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      have hstep := stepRot_next_new R k 5 0 (by decide) (by decide +kernel) (by rw [← hi5, ← hp0]; exact h)
      have hrev : t6NextNbrRev 5 0 = 4 := by decide +kernel
      rw [hrev] at hstep
      exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hi5 hp0))).trans (hstep.trans hn4.symm)
    · by_cases h2 : i.val = 2 * k.val + 2
      · have hi4 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 4 := congrArg Sum.inl (Fin.ext h2)
        have hp5 : (Sum.inl pFin : TileTree.Vert (K + 1)) = TileTree.leafVert T k 5 := by
          congr 1; apply Fin.ext; dsimp only [pFin]
          have hs : i.val + 2 * (K + 3) - 1 = (2 * k.val + 1) + 2 * (K + 3) := by omega
          rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hn3 : (Sum.inl nFin : TileTree.Vert (K + 1)) = TileTree.leafVert T k 3 :=
          congrArg Sum.inl (Fin.ext (by change (i.val + 1) % (2 * (K + 3)) = 2 * k.val + 3; rw [Nat.mod_eq_of_lt (by omega)]; omega))
        have hstep := stepRot_next_new R k 4 5 (by decide) (by decide +kernel) (by rw [← hi4, ← hp5]; exact h)
        have hrev : t6NextNbrRev 4 5 = 3 := by decide +kernel
        rw [hrev] at hstep
        exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hi4 hp5))).trans (hstep.trans hn3.symm)
      · by_cases h3 : i.val = 2 * k.val + 3
        · have hi3 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 3 := congrArg Sum.inl (Fin.ext h3)
          have hp4 : (Sum.inl pFin : TileTree.Vert (K + 1)) = TileTree.leafVert T k 4 := by
            congr 1; apply Fin.ext; dsimp only [pFin]
            have hs : i.val + 2 * (K + 3) - 1 = (2 * k.val + 2) + 2 * (K + 3) := by omega
            rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hn2 : (Sum.inl nFin : TileTree.Vert (K + 1)) = TileTree.leafVert T k 2 :=
            congrArg Sum.inl (Fin.ext (by change (i.val + 1) % (2 * (K + 3)) = (2 * k.val + 4) % (2 * (K + 3)); rw [h3]))
          have hstep := stepRot_next_new R k 3 4 (by decide) (by decide +kernel) (by rw [← hi3, ← hp4]; exact h)
          have hrev : t6NextNbrRev 3 4 = 2 := by decide +kernel
          rw [hrev] at hstep
          exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hi3 hp4))).trans (hstep.trans hn2.symm)
        · by_cases h4 : i.val = (2 * k.val + 4) % (2 * (K + 3))
          · have hi2 : (Sum.inl i : TileTree.Vert (K + 1)) = TileTree.leafVert T k 2 := congrArg Sum.inl (Fin.ext h4)
            have hp3 : (Sum.inl pFin : TileTree.Vert (K + 1)) = TileTree.leafVert T k 3 := by
              congr 1; apply Fin.ext; dsimp only [pFin]
              by_cases hl : k.val + 1 = K + 2
              · have hm : (2 * k.val + 4) % (2 * (K + 3)) = 0 := by
                  rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
                rw [h4, hm, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              · have hm : (2 * k.val + 4) % (2 * (K + 3)) = 2 * k.val + 4 := Nat.mod_eq_of_lt (by omega)
                rw [h4, hm]
                have hs : 2 * k.val + 4 + 2 * (K + 3) - 1 = (2 * k.val + 3) + 2 * (K + 3) := by omega
                rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hstep : ((stepRot R k).next ⟨(TileTree.leafVert T k 2, TileTree.leafVert T k 3),
                by rw [← hi2, ← hp3]; exact h⟩).snd =
                liftVert k (R.rot.next ⟨(uB_old k, w_old k), adj_uB_w R k⟩).snd :=
              stepRot_next_L2_leaf R k 3 (by change (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 2) (TileTree.leafVert T k 3); rw [← hi2, ← hp3]; exact h)
            let iB : Fin (2 * (K + 2)) := ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
            have hprevB : (⟨(iB.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) =
                ⟨2 * k.val + 1, by omega⟩ := by
              apply Fin.ext; dsimp only [iB]
              by_cases hl : k.val + 1 = K + 2
              · rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              · have hmB : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
                rw [hmB]
                have hs : 2 * k.val + 2 + 2 * (K + 2) - 1 = (2 * k.val + 1) + 2 * (K + 2) := by omega
                rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hd_eq : (⟨(uB_old k, w_old k), adj_uB_w R k⟩ : (TileTree.graph T).Dart) =
                ⟨(.inl iB, .inl ⟨(iB.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩),
                  by rw [hprevB]; exact adj_uB_w R k⟩ :=
              Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hprevB.symm))
            have hnxtB : (R.rot.next ⟨(uB_old k, w_old k), adj_uB_w R k⟩).snd =
                .inl ⟨(iB.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ :=
              (congrArg (fun d => (R.rot.next d).snd) hd_eq).trans (R.outer_next iB (by rw [hprevB]; exact adj_uB_w R k))
            rw [hnxtB] at hstep
            have hlift_n : liftVert k (.inl ⟨(iB.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) = .inl nFin := by
              dsimp only [liftVert, iB, nFin]
              by_cases hl : k.val + 1 = K + 2
              · have hmB : (2 * k.val + 2) % (2 * (K + 2)) = 0 := by
                  rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self]
                have hm4 : (2 * k.val + 4) % (2 * (K + 3)) = 0 := by
                  rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
                have hmB1 : ((2 * k.val + 2) % (2 * (K + 2)) + 1) % (2 * (K + 2)) = 1 := by
                  rw [hmB, zero_add, Nat.mod_eq_of_lt (by omega)]
                rw [ite_eq_left (by rw [hmB1]; omega)]
                congr 1; apply Fin.ext; dsimp only; rw [hmB1, h4, hm4, zero_add, Nat.mod_eq_of_lt (by omega)]
              · have hmB : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
                have hm4 : (2 * k.val + 4) % (2 * (K + 3)) = 2 * k.val + 4 := Nat.mod_eq_of_lt (by omega)
                have hmB1 : ((2 * k.val + 2) % (2 * (K + 2)) + 1) % (2 * (K + 2)) = 2 * k.val + 3 := by
                  rw [hmB, Nat.mod_eq_of_lt (by omega)]
                rw [ite_eq_right (by rw [hmB1]; omega)]
                congr 1; apply Fin.ext; dsimp only; rw [hmB1, h4, hm4, Nat.mod_eq_of_lt (by omega)]
            exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hi2 hp3))).trans (hstep.trans hlift_n)
          · have hpull : ∃ i' : Fin (2 * (K + 2)),
                TileTree.pullVert k (.inl i) = some (.inl i') ∧
                liftVert k (.inl ⟨(i'.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) = .inl pFin ∧
                liftVert k (.inl ⟨(i'.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) = .inl nFin ∧
                (Sum.inl ⟨(i'.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert K) ≠ w_old k ∧
                (Sum.inl ⟨(i'.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert K) ≠ w_old k := by
              by_cases hlt : i.val < 2 * k.val
              · have hnot_last : i.val = 0 → k.val + 1 ≠ K + 2 := by
                  intro hi0 hl
                  apply h4
                  rw [hi0, show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
                refine ⟨⟨i.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
                · dsimp only [TileTree.pullVert]; rw [dite_eq_left (by omega)]
                · dsimp only [liftVert, pFin]
                  by_cases hi0 : i.val = 0
                  · have hnl := hnot_last hi0
                    have h1' : (i.val + 2 * (K + 2) - 1) % (2 * (K + 2)) = 2 * (K + 2) - 1 := by
                      rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
                    have h2' : (i.val + 2 * (K + 3) - 1) % (2 * (K + 3)) = 2 * (K + 3) - 1 := by
                      rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
                    rw [ite_eq_right (by rw [h1']; omega)]
                    congr 1; apply Fin.ext; dsimp only; rw [h1', h2']; omega
                  · have h1' : (i.val + 2 * (K + 2) - 1) % (2 * (K + 2)) = i.val - 1 := by
                      have hs : i.val + 2 * (K + 2) - 1 = (i.val - 1) + 2 * (K + 2) := by omega
                      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    have h2' : (i.val + 2 * (K + 3) - 1) % (2 * (K + 3)) = i.val - 1 := by
                      have hs : i.val + 2 * (K + 3) - 1 = (i.val - 1) + 2 * (K + 3) := by omega
                      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [ite_eq_left (by rw [h1']; omega)]
                    congr 1; apply Fin.ext; dsimp only; rw [h1', h2']
                · dsimp only [liftVert, nFin]
                  have h1' : (i.val + 1) % (2 * (K + 2)) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                  have h2' : (i.val + 1) % (2 * (K + 3)) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [ite_eq_left (by rw [h1']; omega)]
                  congr 1; apply Fin.ext; dsimp only; rw [h1', h2']
                · intro heq; have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only [w_old] at hv
                  by_cases hi0 : i.val = 0
                  · have hnl := hnot_last hi0
                    rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
                  · have hs : i.val + 2 * (K + 2) - 1 = (i.val - 1) + 2 * (K + 2) := by omega
                    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
                · intro heq; have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only [w_old] at hv
                  rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
              · have hge : 2 * k.val + 5 ≤ i.val := by
                  have hne4 : i.val ≠ 2 * k.val + 4 := by
                    intro heq; apply h4; rw [heq, Nat.mod_eq_of_lt (by omega)]
                  omega
                refine ⟨⟨i.val - 2, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
                · dsimp only [TileTree.pullVert]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
                · dsimp only [liftVert, pFin]
                  have h1' : (i.val - 2 + 2 * (K + 2) - 1) % (2 * (K + 2)) = i.val - 3 := by
                    have hs : i.val - 2 + 2 * (K + 2) - 1 = (i.val - 3) + 2 * (K + 2) := by omega
                    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  have h2' : (i.val + 2 * (K + 3) - 1) % (2 * (K + 3)) = i.val - 1 := by
                    have hs : i.val + 2 * (K + 3) - 1 = (i.val - 1) + 2 * (K + 3) := by omega
                    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [ite_eq_right (by rw [h1']; omega)]
                  congr 1; apply Fin.ext; dsimp only; rw [h1', h2']; omega
                · dsimp only [liftVert, nFin]
                  by_cases hlast : i.val + 1 = 2 * (K + 3)
                  · have h1' : (i.val - 2 + 1) % (2 * (K + 2)) = 0 := by
                      rw [show i.val - 2 + 1 = 2 * (K + 2) by omega, Nat.mod_self]
                    have h2' : (i.val + 1) % (2 * (K + 3)) = 0 := by rw [hlast, Nat.mod_self]
                    rw [ite_eq_left (by rw [h1']; omega)]
                    congr 1; apply Fin.ext; dsimp only; rw [h1', h2']
                  · have h1' : (i.val - 2 + 1) % (2 * (K + 2)) = i.val - 1 := by
                      rw [show i.val - 2 + 1 = i.val - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
                    have h2' : (i.val + 1) % (2 * (K + 3)) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                    rw [ite_eq_right (by rw [h1']; omega)]
                    congr 1; apply Fin.ext; dsimp only; rw [h1', h2']; omega
                · intro heq; have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only [w_old] at hv
                  have hs : i.val - 2 + 2 * (K + 2) - 1 = (i.val - 3) + 2 * (K + 2) := by omega
                  rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
                · intro heq; have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp only [w_old] at hv
                  by_cases hlast : i.val + 1 = 2 * (K + 3)
                  · rw [show i.val - 2 + 1 = 2 * (K + 2) by omega, Nat.mod_self] at hv; omega
                  · rw [show i.val - 2 + 1 = i.val - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv; omega
            obtain ⟨i', hpi, hplift, hnlift, hpne, hnne⟩ := hpull
            let pOld : Fin (2 * (K + 2)) := ⟨(i'.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
            have hadj_old : (TileTree.graph T).Adj (.inl i') (.inl pOld) := by
              have h1 := R.outer_adj pOld
              have hm : (⟨(pOld.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) = i' := by
                apply Fin.ext; dsimp only [pOld]
                have hi' := i'.isLt
                by_cases hi0 : i'.val = 0
                · have hm0 : (i'.val + 2 * (K + 2) - 1) % (2 * (K + 2)) = 2 * (K + 2) - 1 := by
                    rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
                  rw [hm0, show 2 * (K + 2) - 1 + 1 = 2 * (K + 2) by omega, Nat.mod_self, hi0]
                · have hm0 : (i'.val + 2 * (K + 2) - 1) % (2 * (K + 2)) = i'.val - 1 := by
                    have hs : i'.val + 2 * (K + 2) - 1 = (i'.val - 1) + 2 * (K + 2) := by omega
                    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hm0, show i'.val - 1 + 1 = i'.val by omega, Nat.mod_eq_of_lt (by omega)]
              rw [hm] at h1; exact h1.symm
            have hnxt_old := R.outer_next i' hadj_old
            have hstep := stepRot_next_old_generic R k hpi hpne hadj_old (by rw [hplift]; exact h) (hnxt_old ▸ hnne)
            rw [hnxt_old, hnlift] at hstep
            have hd_eq : (⟨(.inl i, .inl pFin), h⟩ : (TileTree.graph (.step T k)).Dart) =
                ⟨(.inl i, liftVert k (.inl pOld)), by rw [hplift]; exact h⟩ :=
              Dart.ext _ _ (Prod.ext rfl hplift.symm)
            exact (congrArg (fun d => ((stepRot R k).next d).snd) hd_eq).trans hstep

/-! ### 4.6 Bridge Invariants & Inner Triangulation for `tileTreeRotStep` -/

/-- Helper characterizing outer bridge `j` in `.step T k` in all 4 regimes (`j < k`, `j = k`,
`j = k + 1`, `j > k + 1`). -/
private theorem step_bridge_lift_old {T : TileTree K} (k : Fin (K + 2)) (j : Fin (K + 3))
    (hnotk : j.val ≠ k.val) (hnotk1 : j.val ≠ k.val + 1) :
    ∃ j' : Fin (K + 2),
      j' ≠ k ∧
      (Sum.inl ⟨2 * j.val, by omega⟩ : TileTree.Vert (K + 1)) = liftVert k (.inl ⟨2 * j'.val, by omega⟩) ∧
      (Sum.inl ⟨2 * j.val + 1, by omega⟩ : TileTree.Vert (K + 1)) = liftVert k (.inl ⟨2 * j'.val + 1, by omega⟩) ∧
      (Sum.inl ⟨(2 * j.val + 2) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert (K + 1)) =
        liftVert k (.inl ⟨(2 * j'.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) ∧
      (Sum.inr (TileTree.bridgePartner (.step T k) j) : TileTree.Vert (K + 1)) =
        liftVert k (.inr (TileTree.bridgePartner T j')) := by
  have hk := k.isLt; have hj := j.isLt
  by_cases hlt : j.val < k.val
  · refine ⟨⟨j.val, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega, ?_, ?_, ?_, ?_⟩
    · dsimp only [liftVert]; rw [ite_eq_left (by omega)]
    · dsimp only [liftVert]; rw [ite_eq_left (by omega)]
    · dsimp only [liftVert]
      have h1 : (2 * j.val + 2) % (2 * (K + 2)) = 2 * j.val + 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : (2 * j.val + 2) % (2 * (K + 3)) = 2 * j.val + 2 := Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_left (by rw [h1]; omega)]
      congr 1; apply Fin.ext; dsimp only; rw [h1, h2]
    · simp only [TileTree.bridgePartner, dite_eq_left hlt]; rfl
  · have hgt : k.val + 1 < j.val := by omega
    refine ⟨⟨j.val - 1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega, ?_, ?_, ?_, ?_⟩
    · dsimp only [liftVert]; rw [ite_eq_right (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · dsimp only [liftVert]; rw [ite_eq_right (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · dsimp only [liftVert]
      by_cases hlast : j.val + 1 = K + 3
      · have h1 : (2 * (j.val - 1) + 2) % (2 * (K + 2)) = 0 := by
          rw [show 2 * (j.val - 1) + 2 = 2 * (K + 2) by omega, Nat.mod_self]
        have h2 : (2 * j.val + 2) % (2 * (K + 3)) = 0 := by
          rw [show 2 * j.val + 2 = 2 * (K + 3) by omega, Nat.mod_self]
        rw [ite_eq_left (by rw [h1]; omega)]
        congr 1; apply Fin.ext; dsimp only; rw [h1, h2]
      · have h1 : (2 * (j.val - 1) + 2) % (2 * (K + 2)) = 2 * j.val := by
          rw [show 2 * (j.val - 1) + 2 = 2 * j.val by omega]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * j.val + 2) % (2 * (K + 3)) = 2 * j.val + 2 := Nat.mod_eq_of_lt (by omega)
        rw [ite_eq_right (by rw [h1]; omega)]
        congr 1; apply Fin.ext; dsimp only; rw [h1, h2]
    · simp only [TileTree.bridgePartner, dite_eq_right (by omega : ¬ j.val < k.val),
        dite_eq_right hnotk, dite_eq_right hnotk1]; rfl

private theorem old_bridge_verts_ne_w {T : TileTree K} (k j' : Fin (K + 2)) (hne : j' ≠ k) :
    (Sum.inl ⟨2 * j'.val, by omega⟩ : TileTree.Vert K) ≠ w_old k ∧
    (Sum.inl ⟨2 * j'.val + 1, by omega⟩ : TileTree.Vert K) ≠ w_old k ∧
    (Sum.inl ⟨(2 * j'.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert K) ≠ w_old k ∧
    (Sum.inr (TileTree.bridgePartner T j') : TileTree.Vert K) ≠ w_old k := by
  have hk := k.isLt; have hj' := j'.isLt
  have hval : j'.val ≠ k.val := fun h => hne (Fin.ext h)
  refine ⟨?_, ?_, ?_, fun h => by cases h⟩
  · intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp only [w_old] at this; omega
  · intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp only [w_old] at this; omega
  · intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only [w_old] at hv
    by_cases hl : j'.val + 1 = K + 2
    · rw [show 2 * j'.val + 2 = 2 * (K + 2) by omega, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem step_bridge_eq_k {T : TileTree K} (k : Fin (K + 2)) (j : Fin (K + 3)) (hj : j.val = k.val) :
    (Sum.inl ⟨2 * j.val, by omega⟩ : TileTree.Vert (K + 1)) = TileTree.leafVert T k 0 ∧
    (Sum.inl ⟨2 * j.val + 1, by omega⟩ : TileTree.Vert (K + 1)) = TileTree.leafVert T k 5 ∧
    (Sum.inl ⟨(2 * j.val + 2) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert (K + 1)) = TileTree.leafVert T k 4 ∧
    (Sum.inr (TileTree.bridgePartner (.step T k) j) : TileTree.Vert (K + 1)) = TileTree.leafVert T k 11 := by
  have hk := k.isLt
  refine ⟨congrArg Sum.inl (Fin.ext (by change 2 * j.val = 2 * k.val; omega)),
    congrArg Sum.inl (Fin.ext (by change 2 * j.val + 1 = 2 * k.val + 1; omega)),
    congrArg Sum.inl (Fin.ext (by change (2 * j.val + 2) % (2 * (K + 3)) = 2 * k.val + 2; rw [Nat.mod_eq_of_lt (by omega)]; omega)),
    ?_⟩
  simp only [TileTree.bridgePartner, dite_eq_right (by omega : ¬ j.val < k.val), dite_eq_left hj]; rfl

private theorem step_bridge_eq_k1 {T : TileTree K} (k : Fin (K + 2)) (j : Fin (K + 3)) (hj : j.val = k.val + 1) :
    (Sum.inl ⟨2 * j.val, by omega⟩ : TileTree.Vert (K + 1)) = TileTree.leafVert T k 4 ∧
    (Sum.inl ⟨2 * j.val + 1, by omega⟩ : TileTree.Vert (K + 1)) = TileTree.leafVert T k 3 ∧
    (Sum.inl ⟨(2 * j.val + 2) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ : TileTree.Vert (K + 1)) = TileTree.leafVert T k 2 ∧
    (Sum.inr (TileTree.bridgePartner (.step T k) j) : TileTree.Vert (K + 1)) = TileTree.leafVert T k 10 := by
  have hk := k.isLt
  refine ⟨congrArg Sum.inl (Fin.ext (by change 2 * j.val = 2 * k.val + 2; omega)),
    congrArg Sum.inl (Fin.ext (by change 2 * j.val + 1 = 2 * k.val + 3; omega)),
    congrArg Sum.inl (Fin.ext (by change (2 * j.val + 2) % (2 * (K + 3)) = (2 * k.val + 4) % (2 * (K + 3)); rw [hj]; ring_nf)),
    ?_⟩
  simp only [TileTree.bridgePartner, dite_eq_right (by omega : ¬ j.val < k.val),
    dite_eq_right (by omega : j.val ≠ k.val), dite_eq_left hj]; rfl

private theorem tri_of_steps {V : Type*} {G : SimpleGraph V} (rot : RotationSystem G)
    {u v x : V} (huv : G.Adj u v) (hvx : G.Adj v x) (hxu : G.Adj x u)
    (hn1 : (rot.next ⟨(v, u), huv.symm⟩).snd = x)
    (hn2 : (rot.next ⟨(x, v), hvx.symm⟩).snd = u)
    (hn3 : (rot.next ⟨(u, x), hxu.symm⟩).snd = v) :
    rot.faceNext^[3] ⟨(u, v), huv⟩ = ⟨(u, v), huv⟩ ∧ rot.faceNext ⟨(u, v), huv⟩ ≠ ⟨(u, v), huv⟩ := by
  have hf1 : rot.faceNext ⟨(u, v), huv⟩ = ⟨(v, x), hvx⟩ := by
    apply Dart.ext; apply Prod.ext
    · exact rot.next_fst _
    · exact hn1
  have hf2 : rot.faceNext ⟨(v, x), hvx⟩ = ⟨(x, u), hxu⟩ := by
    apply Dart.ext; apply Prod.ext
    · exact rot.next_fst _
    · exact hn2
  have hf3 : rot.faceNext ⟨(x, u), hxu⟩ = ⟨(u, v), huv⟩ := by
    apply Dart.ext; apply Prod.ext
    · exact rot.next_fst _
    · exact hn3
  constructor
  · change rot.faceNext (rot.faceNext (rot.faceNext ⟨(u, v), huv⟩)) = ⟨(u, v), huv⟩
    rw [hf1, hf2, hf3]
  · intro h
    rw [hf1] at h
    exact huv.ne.symm (congrArg (fun d : G.Dart => d.fst) h)

private theorem t6_non_inner_leaf_cases :
    ∀ a b : Fin 12, TileTree.leafEdgeBool a b = true → t6IsInnerLeafDart a b = false →
      (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
      (a = 1 ∧ b = 9) ∨ (a = 9 ∧ b = 0) ∨ (a = 2 ∧ b = 9) ∨ (a = 9 ∧ b = 1) ∨
      (a = 0 ∧ b = 9) ∨ (a = 9 ∧ b = 2) := by
  decide +kernel

private theorem step_inner_tri {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2))
    (d : (TileTree.graph (.step T k)).Dart)
    (hnot : ¬ isOuterRingDart d.fst d.snd) :
    (stepRot R k).faceNext^[3] d = d ∧ (stepRot R k).faceNext d ≠ d := by
  have hk := k.isLt
  -- Reusable gluing triangle helper for (L 0, L 1, L 9), (L 1, L 2, L 9), (L 0, L 9, L 6), (L 9, L 2, L 7).
  have h01 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 0) (TileTree.leafVert T k 1) := by
    rw [leafVert_0, leafVert_1]; exact step_lift_adj k (uA_ne_w k) (bp_ne_w T k) (R.bridge_adj_A k)
  have h12 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 1) (TileTree.leafVert T k 2) := by
    rw [leafVert_1, leafVert_2]; exact step_lift_adj k (bp_ne_w T k) (uB_ne_w k) (R.bridge_adj_B k).symm
  have h19 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 1) (TileTree.leafVert T k 9) :=
    step_leaf_adj k (by decide +kernel)
  have h90 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 9) (TileTree.leafVert T k 0) :=
    step_leaf_adj k (by decide +kernel)
  have h29 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 2) (TileTree.leafVert T k 9) :=
    step_leaf_adj k (by decide +kernel)
  have h96 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 9) (TileTree.leafVert T k 6) :=
    step_leaf_adj k (by decide +kernel)
  have h60 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 6) (TileTree.leafVert T k 0) :=
    step_leaf_adj k (by decide +kernel)
  have h27 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 2) (TileTree.leafVert T k 7) :=
    step_leaf_adj k (by decide +kernel)
  have h79 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 7) (TileTree.leafVert T k 9) :=
    step_leaf_adj k (by decide +kernel)
  -- The 3 next equations around triangle (L 0 → L 1 → L 9 → L 0):
  have hn_10 : ((stepRot R k).next ⟨(TileTree.leafVert T k 1, TileTree.leafVert T k 0), h01.symm⟩).snd =
      TileTree.leafVert T k 9 := by
    have h1 := stepRot_next_L1_old R k (uA_ne_w k) (R.bridge_adj_A k).symm (by rw [← leafVert_0]; exact h01.symm)
    rw [ite_eq_left (R.bridge_next_bp_A k (R.bridge_adj_A k).symm)] at h1
    have hd_eq : (⟨(TileTree.leafVert T k 1, TileTree.leafVert T k 0), h01.symm⟩ : (TileTree.graph (.step T k)).Dart) =
        ⟨(TileTree.leafVert T k 1, liftVert k (uA_old k)), by rw [← leafVert_0 T k]; exact h01.symm⟩ :=
      Dart.ext _ _ (Prod.ext rfl (leafVert_0 T k))
    exact (congrArg (fun e => ((stepRot R k).next e).snd) hd_eq).trans h1
  have hn_91 : ((stepRot R k).next ⟨(TileTree.leafVert T k 9, TileTree.leafVert T k 1), h19.symm⟩).snd =
      TileTree.leafVert T k 0 :=
    (stepRot_next_new R k 9 1 (by decide) (by decide +kernel) h19.symm).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
  have hn_09 : ((stepRot R k).next ⟨(TileTree.leafVert T k 0, TileTree.leafVert T k 9), h90.symm⟩).snd =
      TileTree.leafVert T k 1 :=
    stepRot_next_L0_leaf R k 3 h90.symm
  -- The 3 next equations around triangle (L 1 → L 2 → L 9 → L 1):
  have hn_21 : ((stepRot R k).next ⟨(TileTree.leafVert T k 2, TileTree.leafVert T k 1), h12.symm⟩).snd =
      TileTree.leafVert T k 9 := by
    have h1 := stepRot_next_L2_old R k (bp_ne_w T k) (R.bridge_adj_B k) (by rw [← leafVert_1]; exact h12.symm)
    rw [ite_eq_left (R.bridge_next_B k (R.bridge_adj_B k))] at h1
    have hd_eq : (⟨(TileTree.leafVert T k 2, TileTree.leafVert T k 1), h12.symm⟩ : (TileTree.graph (.step T k)).Dart) =
        ⟨(TileTree.leafVert T k 2, liftVert k (bp_old T k)), by rw [← leafVert_1]; exact h12.symm⟩ :=
      Dart.ext _ _ (Prod.ext rfl (leafVert_1 T k))
    exact (congrArg (fun e => ((stepRot R k).next e).snd) hd_eq).trans h1
  have hn_92 : ((stepRot R k).next ⟨(TileTree.leafVert T k 9, TileTree.leafVert T k 2), h29.symm⟩).snd =
      TileTree.leafVert T k 1 :=
    (stepRot_next_new R k 9 2 (by decide) (by decide +kernel) h29.symm).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
  have hn_19 : ((stepRot R k).next ⟨(TileTree.leafVert T k 1, TileTree.leafVert T k 9), h19⟩).snd =
      TileTree.leafVert T k 2 :=
    stepRot_next_L1_9 R k h19
  -- Classify dart d = (u, v) via step_adj_iff:
  rcases d with ⟨⟨u, v⟩, hadj_uv⟩
  rcases (step_adj_iff T k u v).mp hadj_uv with ⟨u', v', hpu, hpv, hadj_old⟩ | ⟨a, b, hle, rfl, rfl⟩
  · -- Case 1: Old surviving dart!
    obtain ⟨rfl, hu'_ne⟩ := liftVert_pullVert k hpu
    obtain ⟨rfl, hv'_ne⟩ := liftVert_pullVert k hpv
    have hnot_old : ¬ isOuterRingDart u' v' := by
      rintro ⟨i', rfl, rfl⟩
      have hi' := i'.isLt
      have hne1 : i'.val ≠ 2 * k.val + 1 := fun h => hu'_ne (congrArg Sum.inl (Fin.ext h))
      have hne2 : i'.val ≠ 2 * k.val := by
        intro h; apply hv'_ne; congr 1; apply Fin.ext; dsimp only [w_old]
        rw [h, Nat.mod_eq_of_lt (by omega)]
      apply hnot
      by_cases hlt : i'.val < 2 * k.val
      · refine ⟨⟨i'.val, by omega⟩, ?_, ?_⟩
        · dsimp only [liftVert]; rw [ite_eq_left (by omega)]
        · dsimp only [liftVert]
          have hm : (i'.val + 1) % (2 * (K + 2)) = i'.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [ite_eq_left (by rw [hm]; omega)]
          congr 1; apply Fin.ext; dsimp only; rw [hm, Nat.mod_eq_of_lt (by omega)]
      · have hge : 2 * k.val + 2 ≤ i'.val := by omega
        refine ⟨⟨i'.val + 2, by omega⟩, ?_, ?_⟩
        · dsimp only [liftVert]; rw [ite_eq_right (by omega)]
        · dsimp only [liftVert]
          by_cases hlast : i'.val + 1 = 2 * (K + 2)
          · have hm1 : (i'.val + 1) % (2 * (K + 2)) = 0 := by rw [hlast, Nat.mod_self]
            have hm2 : (i'.val + 2 + 1) % (2 * (K + 3)) = 0 := by
              rw [show i'.val + 2 + 1 = 2 * (K + 3) by omega, Nat.mod_self]
            rw [ite_eq_left (by rw [hm1]; omega)]
            congr 1; apply Fin.ext; dsimp only; rw [hm1, hm2]
          · have hm1 : (i'.val + 1) % (2 * (K + 2)) = i'.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (i'.val + 2 + 1) % (2 * (K + 3)) = i'.val + 3 := Nat.mod_eq_of_lt (by omega)
            rw [ite_eq_right (by rw [hm1]; omega)]
            congr 1; apply Fin.ext; dsimp only; rw [hm1, hm2]
    -- Extract the old triangle (u' → v' → x' → u') in R:
    let d0 : (TileTree.graph T).Dart := ⟨(u', v'), hadj_old⟩
    have htri := (R.inner_tri d0 hnot_old).1
    let d1 := R.rot.faceNext d0
    let d2 := R.rot.faceNext d1
    have hd1_fst : d1.fst = v' := R.rot.next_fst _
    have hd3 : R.rot.faceNext d2 = d0 := htri
    have hd2_snd : d2.snd = u' := by
      have h := congrArg (fun e : (TileTree.graph T).Dart => e.fst) hd3
      change (R.rot.next d2.symm).fst = u' at h
      rwa [R.rot.next_fst] at h
    generalize hx_def : d1.snd = x'
    have hd2_fst : d2.fst = x' := by
      have h : d2.fst = d1.snd := R.rot.next_fst _
      exact h.trans hx_def
    have hvx_old : (TileTree.graph T).Adj v' x' := by rw [← hd1_fst, ← hx_def]; exact d1.adj
    have hxu_old : (TileTree.graph T).Adj x' u' := by rw [← hd2_fst, ← hd2_snd]; exact d2.adj
    have hn1_old : (R.rot.next ⟨(v', u'), hadj_old.symm⟩).snd = x' := hx_def
    have hn2_old : (R.rot.next ⟨(x', v'), hvx_old.symm⟩).snd = u' := by
      have h := congrArg (fun e : (TileTree.graph T).Dart => e.snd)
        (show R.rot.next ⟨(x', v'), hvx_old.symm⟩ = d2 from by
          change R.rot.next ⟨(x', v'), _⟩ = R.rot.next d1.symm
          congr 1; apply Dart.ext; exact Prod.ext hx_def.symm hd1_fst.symm)
      exact h.trans hd2_snd
    have hn3_old : (R.rot.next ⟨(u', x'), hxu_old.symm⟩).snd = v' := by
      have h := congrArg (fun e : (TileTree.graph T).Dart => e.snd)
        (show R.rot.next ⟨(u', x'), hxu_old.symm⟩ = R.rot.faceNext d2 from by
          change R.rot.next ⟨(u', x'), _⟩ = R.rot.next d2.symm
          congr 1; apply Dart.ext; exact Prod.ext hd2_snd.symm hd2_fst.symm)
      exact h.trans (congrArg (fun e : (TileTree.graph T).Dart => e.snd) hd3)
    by_cases hx' : x' = w_old k
    · -- Subcase 1b: x' = w_old k! Check the 3 neighbors of w_old k via bridge_w_nbrs!
      subst hx'
      rcases R.bridge_w_nbrs k v' hvx_old.symm with rfl | rfl | rfl
      · -- v' = uA_old -> u' = uB_old -> impossible by outer_next at uB_old!
        exfalso
        have hu'_eq : u' = uB_old k := hn2_old.symm.trans (R.bridge_next_w_A k hvx_old.symm)
        subst hu'_eq
        let iB : Fin (2 * (K + 2)) := ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
        have hprevB : (⟨(iB.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) =
            ⟨2 * k.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp only [iB]
          by_cases hl : k.val + 1 = K + 2
          · rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · have hmB : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
            rw [hmB]
            have hs : 2 * k.val + 2 + 2 * (K + 2) - 1 = (2 * k.val + 1) + 2 * (K + 2) := by omega
            rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hd_eq : (⟨(uB_old k, w_old k), hxu_old.symm⟩ : (TileTree.graph T).Dart) =
            ⟨(.inl iB, .inl ⟨(iB.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩),
              by rw [hprevB]; exact hxu_old.symm⟩ :=
          Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hprevB.symm))
        have hnxt := (congrArg (fun e => (R.rot.next e).snd) hd_eq).trans (R.outer_next iB (by rw [hprevB]; exact hxu_old.symm))
        rw [hn3_old] at hnxt
        have hv := congrArg Fin.val (Sum.inl.inj hnxt)
        dsimp only [iB, uA_old] at hv
        by_cases hl : k.val + 1 = K + 2
        · rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have hmB : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
          rw [hmB, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · -- v' = uB_old -> u' = bp_old -> (L 1, L 2, L 9)!
        have hu'_eq : u' = bp_old T k := hn2_old.symm.trans (R.bridge_next_w_B k hvx_old.symm)
        subst hu'_eq
        have heq_d : (⟨(liftVert k (bp_old T k), liftVert k (uB_old k)), hadj_uv⟩ : (TileTree.graph (.step T k)).Dart) =
            ⟨(TileTree.leafVert T k 1, TileTree.leafVert T k 2), h12⟩ :=
          Dart.ext _ _ (Prod.ext (leafVert_1 T k).symm (leafVert_2 T k).symm)
        rw [heq_d]
        exact tri_of_steps (stepRot R k) h12 h29 h19.symm hn_21 hn_92 hn_19
      · -- v' = bp_old -> u' = uA_old -> (L 0, L 1, L 9)!
        have hu'_eq : u' = uA_old k := hn2_old.symm.trans (R.bridge_next_w_bp k hvx_old.symm)
        subst hu'_eq
        have heq_d : (⟨(liftVert k (uA_old k), liftVert k (bp_old T k)), hadj_uv⟩ : (TileTree.graph (.step T k)).Dart) =
            ⟨(TileTree.leafVert T k 0, TileTree.leafVert T k 1), h01⟩ :=
          Dart.ext _ _ (Prod.ext (leafVert_0 T k).symm (leafVert_1 T k).symm)
        rw [heq_d]
        exact tri_of_steps (stepRot R k) h01 h19 h90 hn_10 hn_91 hn_09
    · -- Subcase 1a: x' ≠ w_old k -> lifted triangle (liftVert u', liftVert v', liftVert x')!
      have hvx' := step_lift_adj k hv'_ne hx' hvx_old
      have hxu' := step_lift_adj k hx' hu'_ne hxu_old
      refine tri_of_steps (stepRot R k) hadj_uv hvx' hxu' ?_ ?_ ?_
      · exact (stepRot_next_old_generic R k hpv hu'_ne hadj_old.symm hadj_uv.symm (hn1_old ▸ hx')).trans (congrArg (liftVert k) hn1_old)
      · exact (stepRot_next_old_generic R k (pullVert_liftVert k x' hx') hv'_ne hvx_old.symm hvx'.symm (hn2_old ▸ hu'_ne)).trans (congrArg (liftVert k) hn2_old)
      · exact (stepRot_next_old_generic R k hpu hx' hxu_old.symm hxu'.symm (hn3_old ▸ hv'_ne)).trans (congrArg (liftVert k) hn3_old)
  · -- Case 2: New leaf dart (L a, L b)!
    cases hinner : t6IsInnerLeafDart a b
    · -- Subcase 2b: One of the 10 excluded leaf darts!
      rcases t6_non_inner_leaf_cases a b hle hinner with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso; apply hnot; refine ⟨⟨2 * k.val, by omega⟩, rfl, ?_⟩
        exact congrArg Sum.inl (Fin.ext (by change 2 * k.val + 1 = (2 * k.val + 1) % (2 * (K + 3)); rw [Nat.mod_eq_of_lt (by omega)]))
      · exfalso; apply hnot; refine ⟨⟨2 * k.val + 1, by omega⟩, rfl, ?_⟩
        exact congrArg Sum.inl (Fin.ext (by change 2 * k.val + 2 = (2 * k.val + 1 + 1) % (2 * (K + 3)); rw [Nat.mod_eq_of_lt (by omega)]))
      · exfalso; apply hnot; refine ⟨⟨2 * k.val + 2, by omega⟩, rfl, ?_⟩
        exact congrArg Sum.inl (Fin.ext (by change 2 * k.val + 3 = (2 * k.val + 2 + 1) % (2 * (K + 3)); rw [Nat.mod_eq_of_lt (by omega)]))
      · exfalso; apply hnot; refine ⟨⟨2 * k.val + 3, by omega⟩, rfl, ?_⟩
        exact congrArg Sum.inl (Fin.ext rfl)
      · exact tri_of_steps (stepRot R k) h19 h90 h01 hn_91 hn_09 hn_10
      · exact tri_of_steps (stepRot R k) h90 h01 h19 hn_09 hn_10 hn_91
      · exact tri_of_steps (stepRot R k) h29 h19.symm h12 hn_92 hn_19 hn_21
      · exact tri_of_steps (stepRot R k) h19.symm h12 h29 hn_19 hn_21 hn_92
      · refine tri_of_steps (stepRot R k) h90.symm h96 h60 ?_ ?_ ?_
        · exact (stepRot_next_new R k 9 0 (by decide) (by decide +kernel) h90).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
        · exact (stepRot_next_new R k 6 9 (by decide) (by decide +kernel) h96.symm).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
        · exact (stepRot_next_L0_leaf R k 2 h60.symm).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
      · refine tri_of_steps (stepRot R k) h29.symm h27 h79 ?_ ?_ ?_
        · exact (stepRot_next_L2_leaf R k 0 h29).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
        · exact (stepRot_next_new R k 7 2 (by decide) (by decide +kernel) h27.symm).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
        · exact (stepRot_next_new R k 9 7 (by decide) (by decide +kernel) h79.symm).trans (congrArg (TileTree.leafVert T k) (by decide +kernel))
    · -- Subcase 2a: Strictly internal leaf dart — all 3 steps are safe under t6_rot_inner_leaf_tri!
      obtain ⟨hca_eq, hab_eq, hs0, hs1, hs2⟩ := t6_rot_inner_leaf_tri a b hinner
      let c := t6NextNbrRev b a
      have hbc : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k b) (TileTree.leafVert T k c) := by
        unfold t6LeafSafeStep at hs1; simp only [Bool.and_eq_true] at hs1
        exact step_leaf_adj k hs1.1.1.1
      have hca : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k c) (TileTree.leafVert T k a) := by
        unfold t6LeafSafeStep at hs2; simp only [Bool.and_eq_true] at hs2
        exact step_leaf_adj k hs2.1.1.1
      refine tri_of_steps (stepRot R k) hadj_uv hbc hca ?_ ?_ ?_
      · exact stepRot_next_leaf_safe R k a b hs0 hadj_uv.symm
      · exact (stepRot_next_leaf_safe R k b c hs1 hbc.symm).trans (congrArg (TileTree.leafVert T k) hca_eq)
      · exact (stepRot_next_leaf_safe R k c a hs2 hca.symm).trans (congrArg (TileTree.leafVert T k) hab_eq)

/-- Inductive step packaging `TileTreeRot (.step T k)`. -/
def tileTreeRotStep {T : TileTree K} (R : TileTreeRot T) (k : Fin (K + 2)) :
    TileTreeRot (.step T k) where
  rot := stepRot R k
  conn := step_connected R k
  card_edges := step_card_edges R k
  outer_adj := step_outer_adj R k
  outer_next := step_outer_next R k
  bridge_adj_A j := by
    by_cases h1 : j.val = k.val
    · obtain ⟨hA, _, _, hbp⟩ := step_bridge_eq_k k j h1
      rw [hA, hbp]; exact step_leaf_adj k (by decide +kernel)
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨hA, _, _, hbp⟩ := step_bridge_eq_k1 k j h2
        rw [hA, hbp]; exact step_leaf_adj k (by decide +kernel)
      · obtain ⟨j', hne, hA, _, _, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        rw [hA, hbp]; exact step_lift_adj k hnw.1 hnw.2.2.2 (R.bridge_adj_A j')
  bridge_adj_B j := by
    by_cases h1 : j.val = k.val
    · obtain ⟨_, _, hB, hbp⟩ := step_bridge_eq_k k j h1
      rw [hB, hbp]; exact step_leaf_adj k (by decide +kernel)
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨_, _, hB, hbp⟩ := step_bridge_eq_k1 k j h2
        rw [hB, hbp]; exact step_leaf_adj k (by decide +kernel)
      · obtain ⟨j', hne, _, _, hB, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        rw [hB, hbp]; exact step_lift_adj k hnw.2.2.1 hnw.2.2.2 (R.bridge_adj_B j')
  bridge_adj_w j := by
    by_cases h1 : j.val = k.val
    · obtain ⟨_, hw, _, hbp⟩ := step_bridge_eq_k k j h1
      rw [hw, hbp]; exact step_leaf_adj k (by decide +kernel)
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨_, hw, _, hbp⟩ := step_bridge_eq_k1 k j h2
        rw [hw, hbp]; exact step_leaf_adj k (by decide +kernel)
      · obtain ⟨j', hne, _, hw, _, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        rw [hw, hbp]; exact step_lift_adj k hnw.2.1 hnw.2.2.2 (R.bridge_adj_w j')
  bridge_w_nbrs j v hv := by
    by_cases h1 : j.val = k.val
    · obtain ⟨hA, hw, hB, hbp⟩ := step_bridge_eq_k k j h1
      rw [hw] at hv
      rcases (step_adj_iff T k _ _).mp hv with ⟨_, _, hu', _, _⟩ | ⟨a, b, hle, ha, rfl⟩
      · rw [pullVert_leafVert_ge3 T k 5 (by decide)] at hu'; cases hu'
      · have ha5 : a = 5 := TileTree.leafVert_inj T k ha.symm; subst ha5
        have h5 : ∀ b : Fin 12, TileTree.leafEdgeBool 5 b = true → b = 0 ∨ b = 4 ∨ b = 11 := by decide +kernel
        rcases h5 b hle with rfl | rfl | rfl
        · left; exact hA.symm
        · right; left; exact hB.symm
        · right; right; exact hbp.symm
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨hA, hw, hB, hbp⟩ := step_bridge_eq_k1 k j h2
        rw [hw] at hv
        rcases (step_adj_iff T k _ _).mp hv with ⟨_, _, hu', _, _⟩ | ⟨a, b, hle, ha, rfl⟩
        · rw [pullVert_leafVert_ge3 T k 3 (by decide)] at hu'; cases hu'
        · have ha3 : a = 3 := TileTree.leafVert_inj T k ha.symm; subst ha3
          have h3 : ∀ b : Fin 12, TileTree.leafEdgeBool 3 b = true → b = 4 ∨ b = 2 ∨ b = 10 := by decide +kernel
          rcases h3 b hle with rfl | rfl | rfl
          · left; exact hA.symm
          · right; left; exact hB.symm
          · right; right; exact hbp.symm
      · obtain ⟨j', hne, hA, hw, hB, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        have hpw : TileTree.pullVert k (.inl ⟨2 * j.val + 1, by omega⟩) = some (.inl ⟨2 * j'.val + 1, by omega⟩) := by
          rw [hw]; exact pullVert_liftVert k _ hnw.2.1
        rcases (step_adj_iff T k _ _).mp hv with ⟨u', v', hu', hv', hadj⟩ | ⟨a, b, hle, ha, _⟩
        · rw [hpw] at hu'; cases hu'
          obtain ⟨rfl, _⟩ := liftVert_pullVert k hv'
          rcases R.bridge_w_nbrs j' v' hadj with rfl | rfl | rfl
          · left; exact hA.symm
          · right; left; exact hB.symm
          · right; right; exact hbp.symm
        · exfalso
          by_cases ha3 : 3 ≤ a.val
          · rw [ha, pullVert_leafVert_ge3 T k a ha3] at hpw; cases hpw
          · have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by
              fin_cases a <;> first | left; rfl | right; left; rfl | right; right; rfl | omega
            rcases ha012 with rfl | rfl | rfl
            · have := congrArg Fin.val (Sum.inl.inj ha); dsimp only [TileTree.leafVert] at this; omega
            · cases ha
            · have hv' := congrArg Fin.val (Sum.inl.inj ha); dsimp only [TileTree.leafVert] at hv'
              by_cases hl : k.val + 1 = K + 2
              · rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self] at hv'; omega
              · rw [Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hv'; omega
  bridge_next_A j h := by
    by_cases h1 : j.val = k.val
    · obtain ⟨hA, hw, _, hbp⟩ := step_bridge_eq_k k j h1
      have h05 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 0) (TileTree.leafVert T k (nbrs0Tuple 0)) := by
        change (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 0) (TileTree.leafVert T k 5)
        rw [← hA, ← hw]; exact h
      exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hA hw))).trans
        ((stepRot_next_L0_leaf R k 0 h05).trans hbp.symm)
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨hA, hw, _, hbp⟩ := step_bridge_eq_k1 k j h2
        exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hA hw))).trans
          ((stepRot_next_new R k 4 3 (by decide) (by decide +kernel) (by rw [← hA, ← hw]; exact h)).trans
            ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hbp.symm))
      · obtain ⟨j', hne, hA, hw, _, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        have hadj_old : (TileTree.graph T).Adj (.inl ⟨2 * j'.val, by omega⟩) (.inl ⟨2 * j'.val + 1, by omega⟩) := by
          have h0 := R.outer_adj ⟨2 * j'.val, by omega⟩
          have hm : (⟨(2 * j'.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) =
              ⟨2 * j'.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rwa [hm] at h0
        have hnxt := R.bridge_next_A j' hadj_old
        have hpu : TileTree.pullVert k (.inl ⟨2 * j.val, by omega⟩) = some (.inl ⟨2 * j'.val, by omega⟩) := by
          rw [hA]; exact pullVert_liftVert k _ hnw.1
        have hstep := stepRot_next_old_generic R k hpu hnw.2.1 hadj_old (by rw [← hw]; exact h) (hnxt ▸ hnw.2.2.2)
        rw [hnxt, ← hbp] at hstep
        have hd_eq : (⟨(.inl ⟨2 * j.val, by omega⟩, .inl ⟨2 * j.val + 1, by omega⟩), h⟩ : (TileTree.graph (.step T k)).Dart) =
            ⟨(.inl ⟨2 * j.val, by omega⟩, liftVert k (.inl ⟨2 * j'.val + 1, by omega⟩)), by rw [← hw]; exact h⟩ :=
          Dart.ext _ _ (Prod.ext rfl hw)
        exact (congrArg (fun d => ((stepRot R k).next d).snd) hd_eq).trans hstep
  bridge_next_B j h := by
    by_cases h1 : j.val = k.val
    · obtain ⟨_, hw, hB, hbp⟩ := step_bridge_eq_k k j h1
      exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hB hbp))).trans
        ((stepRot_next_new R k 4 11 (by decide) (by decide +kernel) (by rw [← hB, ← hbp]; exact h)).trans
          ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hw.symm))
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨_, hw, hB, hbp⟩ := step_bridge_eq_k1 k j h2
        have h210 : (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 2) (TileTree.leafVert T k (nbrs2Tuple 2)) := by
          change (TileTree.graph (.step T k)).Adj (TileTree.leafVert T k 2) (TileTree.leafVert T k 10)
          rw [← hB, ← hbp]; exact h
        exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hB hbp))).trans
          ((stepRot_next_L2_leaf R k 2 h210).trans hw.symm)
      · obtain ⟨j', hne, _, hw, hB, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        have hadj_old := R.bridge_adj_B j'
        have hnxt := R.bridge_next_B j' hadj_old
        have hpu : TileTree.pullVert k (.inl ⟨(2 * j.val + 2) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩) =
            some (.inl ⟨(2 * j'.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) := by
          rw [hB]; exact pullVert_liftVert k _ hnw.2.2.1
        have hstep := stepRot_next_old_generic R k hpu hnw.2.2.2 hadj_old (by rw [← hbp]; exact h) (hnxt ▸ hnw.2.1)
        rw [hnxt, ← hw] at hstep
        have hd_eq : (⟨(.inl ⟨(2 * j.val + 2) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩,
              .inr (TileTree.bridgePartner (.step T k) j)), h⟩ : (TileTree.graph (.step T k)).Dart) =
            ⟨(.inl ⟨(2 * j.val + 2) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩,
              liftVert k (.inr (TileTree.bridgePartner T j'))), by rw [← hbp]; exact h⟩ :=
          Dart.ext _ _ (Prod.ext rfl hbp)
        exact (congrArg (fun d => ((stepRot R k).next d).snd) hd_eq).trans hstep
  bridge_next_bp_A j h := by
    by_cases h1 : j.val = k.val
    · obtain ⟨hA, hw, _, hbp⟩ := step_bridge_eq_k k j h1
      exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hbp hA))).trans
        ((stepRot_next_new R k 11 0 (by decide) (by decide +kernel) (by rw [← hbp, ← hA]; exact h)).trans
          ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hw.symm))
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨hA, hw, _, hbp⟩ := step_bridge_eq_k1 k j h2
        exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hbp hA))).trans
          ((stepRot_next_new R k 10 4 (by decide) (by decide +kernel) (by rw [← hbp, ← hA]; exact h)).trans
            ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hw.symm))
      · obtain ⟨j', hne, hA, hw, _, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        have hadj_old := (R.bridge_adj_A j').symm
        have hnxt := R.bridge_next_bp_A j' hadj_old
        have hpu : TileTree.pullVert k (.inr (TileTree.bridgePartner (.step T k) j)) =
            some (.inr (TileTree.bridgePartner T j')) := by
          rw [hbp]; exact pullVert_liftVert k _ hnw.2.2.2
        have hstep := stepRot_next_old_generic R k hpu hnw.1 hadj_old (by rw [← hA]; exact h) (hnxt ▸ hnw.2.1)
        rw [hnxt, ← hw] at hstep
        have hd_eq : (⟨(.inr (TileTree.bridgePartner (.step T k) j), .inl ⟨2 * j.val, by omega⟩), h⟩ :
              (TileTree.graph (.step T k)).Dart) =
            ⟨(.inr (TileTree.bridgePartner (.step T k) j), liftVert k (.inl ⟨2 * j'.val, by omega⟩)), by rw [← hA]; exact h⟩ :=
          Dart.ext _ _ (Prod.ext rfl hA)
        exact (congrArg (fun d => ((stepRot R k).next d).snd) hd_eq).trans hstep
  bridge_next_bp_w j h := by
    by_cases h1 : j.val = k.val
    · obtain ⟨_, hw, hB, hbp⟩ := step_bridge_eq_k k j h1
      exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hbp hw))).trans
        ((stepRot_next_new R k 11 5 (by decide) (by decide +kernel) (by rw [← hbp, ← hw]; exact h)).trans
          ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hB.symm))
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨_, hw, hB, hbp⟩ := step_bridge_eq_k1 k j h2
        exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hbp hw))).trans
          ((stepRot_next_new R k 10 3 (by decide) (by decide +kernel) (by rw [← hbp, ← hw]; exact h)).trans
            ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hB.symm))
      · obtain ⟨j', hne, _, hw, hB, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        have hadj_old := (R.bridge_adj_w j').symm
        have hnxt := R.bridge_next_bp_w j' hadj_old
        have hpu : TileTree.pullVert k (.inr (TileTree.bridgePartner (.step T k) j)) =
            some (.inr (TileTree.bridgePartner T j')) := by
          rw [hbp]; exact pullVert_liftVert k _ hnw.2.2.2
        have hstep := stepRot_next_old_generic R k hpu hnw.2.1 hadj_old (by rw [← hw]; exact h) (hnxt ▸ hnw.2.2.1)
        rw [hnxt, ← hB] at hstep
        have hd_eq : (⟨(.inr (TileTree.bridgePartner (.step T k) j), .inl ⟨2 * j.val + 1, by omega⟩), h⟩ :
              (TileTree.graph (.step T k)).Dart) =
            ⟨(.inr (TileTree.bridgePartner (.step T k) j), liftVert k (.inl ⟨2 * j'.val + 1, by omega⟩)), by rw [← hw]; exact h⟩ :=
          Dart.ext _ _ (Prod.ext rfl hw)
        exact (congrArg (fun d => ((stepRot R k).next d).snd) hd_eq).trans hstep
  bridge_next_w_A j h := by
    by_cases h1 : j.val = k.val
    · obtain ⟨hA, hw, hB, _⟩ := step_bridge_eq_k k j h1
      exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hw hA))).trans
        ((stepRot_next_new R k 5 0 (by decide) (by decide +kernel) (by rw [← hw, ← hA]; exact h)).trans
          ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hB.symm))
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨hA, hw, hB, _⟩ := step_bridge_eq_k1 k j h2
        exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hw hA))).trans
          ((stepRot_next_new R k 3 4 (by decide) (by decide +kernel) (by rw [← hw, ← hA]; exact h)).trans
            ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hB.symm))
      · obtain ⟨j', hne, hA, hw, hB, _⟩ := step_bridge_lift_old (T := T) k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        have hadj_old : (TileTree.graph T).Adj (.inl ⟨2 * j'.val + 1, by omega⟩) (.inl ⟨2 * j'.val, by omega⟩) := by
          have h0 := R.outer_adj ⟨2 * j'.val, by omega⟩
          have hm : (⟨(2 * j'.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) =
              ⟨2 * j'.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hm] at h0; exact h0.symm
        have hnxt := R.bridge_next_w_A j' hadj_old
        have hpu : TileTree.pullVert k (.inl ⟨2 * j.val + 1, by omega⟩) = some (.inl ⟨2 * j'.val + 1, by omega⟩) := by
          rw [hw]; exact pullVert_liftVert k _ hnw.2.1
        have hstep := stepRot_next_old_generic R k hpu hnw.1 hadj_old (by rw [← hA]; exact h) (hnxt ▸ hnw.2.2.1)
        rw [hnxt, ← hB] at hstep
        have hd_eq : (⟨(.inl ⟨2 * j.val + 1, by omega⟩, .inl ⟨2 * j.val, by omega⟩), h⟩ :
              (TileTree.graph (.step T k)).Dart) =
            ⟨(.inl ⟨2 * j.val + 1, by omega⟩, liftVert k (.inl ⟨2 * j'.val, by omega⟩)), by rw [← hA]; exact h⟩ :=
          Dart.ext _ _ (Prod.ext rfl hA)
        exact (congrArg (fun d => ((stepRot R k).next d).snd) hd_eq).trans hstep
  bridge_next_w_B j h := by
    by_cases h1 : j.val = k.val
    · obtain ⟨_, hw, hB, hbp⟩ := step_bridge_eq_k k j h1
      exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hw hB))).trans
        ((stepRot_next_new R k 5 4 (by decide) (by decide +kernel) (by rw [← hw, ← hB]; exact h)).trans
          ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hbp.symm))
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨_, hw, hB, hbp⟩ := step_bridge_eq_k1 k j h2
        exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hw hB))).trans
          ((stepRot_next_new R k 3 2 (by decide) (by decide +kernel) (by rw [← hw, ← hB]; exact h)).trans
            ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hbp.symm))
      · obtain ⟨j', hne, _, hw, hB, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        have hadj_old := R.outer_adj ⟨2 * j'.val + 1, by omega⟩
        have hnxt := R.bridge_next_w_B j' hadj_old
        have hpu : TileTree.pullVert k (.inl ⟨2 * j.val + 1, by omega⟩) = some (.inl ⟨2 * j'.val + 1, by omega⟩) := by
          rw [hw]; exact pullVert_liftVert k _ hnw.2.1
        have hstep := stepRot_next_old_generic R k hpu hnw.2.2.1 hadj_old (by rw [← hB]; exact h) (hnxt ▸ hnw.2.2.2)
        rw [hnxt, ← hbp] at hstep
        have hd_eq : (⟨(.inl ⟨2 * j.val + 1, by omega⟩,
              .inl ⟨(2 * j.val + 2) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩), h⟩ :
              (TileTree.graph (.step T k)).Dart) =
            ⟨(.inl ⟨2 * j.val + 1, by omega⟩,
              liftVert k (.inl ⟨(2 * j'.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩)), by rw [← hB]; exact h⟩ :=
          Dart.ext _ _ (Prod.ext rfl hB)
        exact (congrArg (fun d => ((stepRot R k).next d).snd) hd_eq).trans hstep
  bridge_next_w_bp j h := by
    by_cases h1 : j.val = k.val
    · obtain ⟨hA, hw, _, hbp⟩ := step_bridge_eq_k k j h1
      exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hw hbp))).trans
        ((stepRot_next_new R k 5 11 (by decide) (by decide +kernel) (by rw [← hw, ← hbp]; exact h)).trans
          ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hA.symm))
    · by_cases h2 : j.val = k.val + 1
      · obtain ⟨hA, hw, _, hbp⟩ := step_bridge_eq_k1 k j h2
        exact (congrArg (fun d => ((stepRot R k).next d).snd) (Dart.ext _ _ (Prod.ext hw hbp))).trans
          ((stepRot_next_new R k 3 10 (by decide) (by decide +kernel) (by rw [← hw, ← hbp]; exact h)).trans
            ((congrArg (TileTree.leafVert T k) (by decide +kernel)).trans hA.symm))
      · obtain ⟨j', hne, hA, hw, _, hbp⟩ := step_bridge_lift_old k j h1 h2
        have hnw := old_bridge_verts_ne_w (T := T) k j' hne
        have hadj_old := R.bridge_adj_w j'
        have hnxt := R.bridge_next_w_bp j' hadj_old
        have hpu : TileTree.pullVert k (.inl ⟨2 * j.val + 1, by omega⟩) = some (.inl ⟨2 * j'.val + 1, by omega⟩) := by
          rw [hw]; exact pullVert_liftVert k _ hnw.2.1
        have hstep := stepRot_next_old_generic R k hpu hnw.2.2.2 hadj_old (by rw [← hbp]; exact h) (hnxt ▸ hnw.1)
        rw [hnxt, ← hA] at hstep
        have hd_eq : (⟨(.inl ⟨2 * j.val + 1, by omega⟩, .inr (TileTree.bridgePartner (.step T k) j)), h⟩ :
              (TileTree.graph (.step T k)).Dart) =
            ⟨(.inl ⟨2 * j.val + 1, by omega⟩, liftVert k (.inr (TileTree.bridgePartner T j'))), by rw [← hbp]; exact h⟩ :=
          Dart.ext _ _ (Prod.ext rfl hbp)
        exact (congrArg (fun d => ((stepRot R k).next d).snd) hd_eq).trans hstep
  inner_tri := step_inner_tri R k

end StepRotConstruction

/-- Inductive spherical rotation system for EVERY `T : TileTree K`. -/
def tileTreeRot : {K : ℕ} → (T : TileTree K) → TileTreeRot T
  | _, .base => tileTreeRotBase
  | _, .step T k => tileTreeRotStep (tileTreeRot T) k

/-! ## 5. Euler Face Count (`14 * K + 3`), `SphericalMap (8 * K + 4)`, and Outer `RingFace` -/

/-- Explicit bijection `TileTree.Vert K ≃ Fin (8 * K + 4)` placing the `2*(K+2)` outer boundary
vertices at `0 .. 2*(K+2)-1` and the `6*K` tile interior vertices at `2*(K+2) .. 8*K+3`. -/
def vertEquivFin (K : ℕ) : TileTree.Vert K ≃ Fin (8 * K + 4) where
  toFun
    | .inl i => ⟨i.val, by have := i.isLt; omega⟩
    | .inr (t, j) => ⟨2 * (K + 2) + 6 * t.val + j.val, by have := t.isLt; have := j.isLt; omega⟩
  invFun x :=
    if h : x.val < 2 * (K + 2) then .inl ⟨x.val, h⟩
    else .inr (⟨(x.val - 2 * (K + 2)) / 6, by have := x.isLt; omega⟩,
               ⟨(x.val - 2 * (K + 2)) % 6, Nat.mod_lt _ (by omega)⟩)
  left_inv u := by
    rcases u with i | ⟨t, j⟩
    · dsimp only; rw [dite_eq_left i.isLt]
    · have ht := t.isLt; have hj := j.isLt
      dsimp only
      rw [dite_eq_right (by omega)]
      congr 1; apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · apply Fin.ext; dsimp only; omega
  right_inv x := by
    have hx := x.isLt
    dsimp only
    split_ifs with h
    · rfl
    · apply Fin.ext; dsimp only; omega

/-- Outer-ring dart `i → (i+1) mod 2(K+2)` in `TileTree.graph T`. -/
def tileTreeOuterDart {K : ℕ} (T : TileTree K) (i : Fin (2 * (K + 2))) :
    (TileTree.graph T).Dart :=
  ⟨(.inl i, .inl ⟨(i.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩), (tileTreeRot T).outer_adj i⟩

theorem tileTreeRot_outer_faceNext {K : ℕ} (T : TileTree K) (i : Fin (2 * (K + 2))) :
    (tileTreeRot T).rot.faceNext (tileTreeOuterDart T i) =
      tileTreeOuterDart T ⟨(i.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ := by
  let R := tileTreeRot T
  let i1 : Fin (2 * (K + 2)) := ⟨(i.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
  have hprev : (⟨(i1.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (K + 2))) = i := by
    apply Fin.ext; dsimp only [i1]; have hi := i.isLt
    by_cases hl : i.val + 1 = 2 * (K + 2)
    · rw [hl, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hm1 : (i.val + 1) % (2 * (K + 2)) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm1]
      have hs : i.val + 1 + 2 * (K + 2) - 1 = i.val + 2 * (K + 2) := by omega
      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  apply Dart.ext; apply Prod.ext
  · exact R.rot.next_fst _
  · have hd_eq : (tileTreeOuterDart T i).symm =
        ⟨(.inl i1, .inl ⟨(i1.val + 2 * (K + 2) - 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩),
          by rw [hprev]; exact (R.outer_adj i).symm⟩ :=
      Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hprev.symm))
    exact (congrArg (fun d => (R.rot.next d).snd) hd_eq).trans (R.outer_next i1 (by rw [hprev]; exact (R.outer_adj i).symm))

theorem tileTreeRot_outer_faceNext_iter {K : ℕ} (T : TileTree K) (m : ℕ) :
    ((tileTreeRot T).rot.faceNext)^[m] (tileTreeOuterDart T ⟨0, by omega⟩) =
      tileTreeOuterDart T ⟨m % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, tileTreeRot_outer_faceNext]
    congr 1; apply Fin.ext; dsimp only; simp [Nat.add_mod]

/-- Exact face count of `tileTreeRot T` via `(2K+4) + 3*(|F| - 1) = 2*(22K + 5)`. -/
theorem tileTreeRot_card_face {K : ℕ} (T : TileTree K) :
    Nat.card (tileTreeRot T).rot.Face = 14 * K + 3 := by
  classical
  let R := tileTreeRot T
  let G := TileTree.graph T
  let d0 := tileTreeOuterDart T ⟨0, by omega⟩
  let fOut : R.rot.Face := R.rot.faceOf d0
  -- 1. Outer face has length 2*(K+2).
  have hper_out : R.rot.facePeriod d0 = 2 * (K + 2) := by
    unfold RotationSystem.facePeriod
    have hpt : Function.IsPeriodicPt (⇑R.rot.faceNext) (2 * (K + 2)) d0 := by
      change (⇑R.rot.faceNext)^[2 * (K + 2)] d0 = d0
      rw [tileTreeRot_outer_faceNext_iter T (2 * (K + 2))]
      congr 1; apply Fin.ext; exact Nat.mod_self _
    have hdvd : Function.minimalPeriod (⇑R.rot.faceNext) d0 ∣ 2 * (K + 2) :=
      hpt.minimalPeriod_dvd
    have hpos : 0 < Function.minimalPeriod (⇑R.rot.faceNext) d0 := R.rot.face_period_pos d0
    have hle : Function.minimalPeriod (⇑R.rot.faceNext) d0 ≤ 2 * (K + 2) := Nat.le_of_dvd (by omega) hdvd
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · exfalso
      have hfix : (⇑R.rot.faceNext)^[Function.minimalPeriod (⇑R.rot.faceNext) d0] d0 = d0 :=
        Function.iterate_minimalPeriod
      rw [tileTreeRot_outer_faceNext_iter] at hfix
      have hfst := congrArg (fun d : G.Dart => d.fst) hfix
      have hv : Function.minimalPeriod (⇑R.rot.faceNext) d0 % (2 * (K + 2)) = 0 :=
        congrArg Fin.val (Sum.inl.inj hfst)
      rw [Nat.mod_eq_of_lt hlt] at hv
      omega
  have hlen_out : R.rot.faceLength fOut = 2 * (K + 2) :=
    (R.rot.face_length_eq_period d0).trans hper_out
  -- 2. Every outer dart lies on fOut.
  have houter_mem : ∀ d : G.Dart, isOuterRingDart d.fst d.snd → R.rot.faceOf d = fOut := by
    rintro d ⟨i, h1, h2⟩
    have hd : d = tileTreeOuterDart T i := Dart.ext _ _ (Prod.ext h1 h2)
    have hiter : (⇑R.rot.faceNext)^[i.val] d0 = d := by
      rw [tileTreeRot_outer_faceNext_iter, hd]
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
    rw [← hiter]
    exact R.rot.face_of_iterate d0 i.val
  -- 3. Every other face f ≠ fOut has length 3!
  have hlen_other : ∀ f : R.rot.Face, f ≠ fOut → R.rot.faceLength f = 3 := by
    intro f hf
    obtain ⟨d, rfl⟩ := R.rot.face_of_surjective d0 f
    have hnot : ¬ isOuterRingDart d.fst d.snd := fun h => hf (houter_mem d h)
    obtain ⟨h3, hne1⟩ := R.inner_tri d hnot
    have hper : R.rot.facePeriod d = 3 := by
      unfold RotationSystem.facePeriod
      have hdvd : Function.minimalPeriod (⇑R.rot.faceNext) d ∣ 3 :=
        Function.IsPeriodicPt.minimalPeriod_dvd h3
      have hpos : 0 < Function.minimalPeriod (⇑R.rot.faceNext) d := R.rot.face_period_pos d
      have hle : Function.minimalPeriod (⇑R.rot.faceNext) d ≤ 3 := Nat.le_of_dvd (by omega) hdvd
      have hne_1 : Function.minimalPeriod (⇑R.rot.faceNext) d ≠ 1 := by
        intro h1
        have hfix : (⇑R.rot.faceNext)^[1] d = d := h1 ▸ Function.iterate_minimalPeriod
        exact hne1 hfix
      have hne_2 : Function.minimalPeriod (⇑R.rot.faceNext) d ≠ 2 := by
        intro h2; rw [h2] at hdvd; omega
      omega
    exact (R.rot.face_length_eq_period d).trans hper
  -- 4. Sum face lengths = 2 * |E| = 44*K + 10.
  have hsum : (∑ f : R.rot.Face, R.rot.faceLength f) = 2 * G.edgeFinset.card :=
    R.rot.sum_face_lengths_eq_twice_card_edges
  have hE : G.edgeFinset.card = 22 * K + 5 := by
    have h := R.card_edges
    rwa [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  have hsplit : (∑ f : R.rot.Face, R.rot.faceLength f) =
      R.rot.faceLength fOut + ∑ f ∈ Finset.univ.erase fOut, R.rot.faceLength f :=
    (Finset.add_sum_erase Finset.univ (fun f => R.rot.faceLength f) (Finset.mem_univ fOut)).symm
  have hsum_other : (∑ f ∈ Finset.univ.erase fOut, R.rot.faceLength f) =
      3 * (Fintype.card R.rot.Face - 1) := by
    rw [Finset.sum_congr rfl (fun f hf => hlen_other f (Finset.ne_of_mem_erase hf)),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ fOut), Finset.card_univ,
      smul_eq_mul, mul_comm]
  have hpos_F : 1 ≤ Fintype.card R.rot.Face := Fintype.card_pos_iff.mpr ⟨fOut⟩
  rw [hsplit, hlen_out, hsum_other, hE] at hsum
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card R.rot.Face = 14 * K + 3 := by omega
  convert hcard

/-- The `SimpleGraph (Fin (8 * K + 4))` isomorphic to `TileTree.graph T` via `vertEquivFin K`. -/
def tileTreeFinGraph {K : ℕ} (T : TileTree K) : SimpleGraph (Fin (8 * K + 4)) :=
  SimpleGraph.comap (vertEquivFin K).symm (TileTree.graph T)

instance tileTreeFinGraph_decidableRel {K : ℕ} (T : TileTree K) :
    DecidableRel (tileTreeFinGraph T).Adj := fun u v =>
  inferInstanceAs (Decidable ((TileTree.graph T).Adj ((vertEquivFin K).symm u) ((vertEquivFin K).symm v)))

/-- Graph isomorphism `TileTree.graph T ≃g tileTreeFinGraph T`. -/
def tileTreeFinIso {K : ℕ} (T : TileTree K) : TileTree.graph T ≃g tileTreeFinGraph T where
  toEquiv := vertEquivFin K
  map_rel_iff' := by
    intro u v
    change (TileTree.graph T).Adj ((vertEquivFin K).symm (vertEquivFin K u))
      ((vertEquivFin K).symm (vertEquivFin K v)) ↔ (TileTree.graph T).Adj u v
    simp

/-- Dart equivalence induced by `tileTreeFinIso T`. -/
private def tileTreeDartEquiv {K : ℕ} (T : TileTree K) :
    (TileTree.graph T).Dart ≃ (tileTreeFinGraph T).Dart where
  toFun d := ⟨(vertEquivFin K d.fst, vertEquivFin K d.snd), (tileTreeFinIso T).map_rel_iff.mpr d.adj⟩
  invFun d := ⟨((vertEquivFin K).symm d.fst, (vertEquivFin K).symm d.snd), d.adj⟩
  left_inv d := by apply Dart.ext; apply Prod.ext <;> exact Equiv.symm_apply_apply _ _
  right_inv d := by apply Dart.ext; apply Prod.ext <;> exact Equiv.apply_symm_apply _ _

/-- Transported rotation system on `tileTreeFinGraph T`. -/
def tileTreeFinRot {K : ℕ} (T : TileTree K) : RotationSystem (tileTreeFinGraph T) where
  next := (tileTreeDartEquiv T).permCongr (tileTreeRot T).rot.next
  next_fst d := by
    dsimp only [Equiv.permCongr_apply, tileTreeDartEquiv]
    change vertEquivFin K ((tileTreeRot T).rot.next _).fst = d.fst
    rw [(tileTreeRot T).rot.next_fst]
    exact Equiv.apply_symm_apply _ _
  cyclic d e hfst := by
    have hiter : ∀ (m : ℕ) (x : (tileTreeFinGraph T).Dart),
        (((tileTreeDartEquiv T).permCongr (tileTreeRot T).rot.next)^[m] x) =
          tileTreeDartEquiv T (((tileTreeRot T).rot.next)^[m] ((tileTreeDartEquiv T).symm x)) := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [Equiv.permCongr_apply]
    have hfst' : ((tileTreeDartEquiv T).symm d).fst = ((tileTreeDartEquiv T).symm e).fst :=
      congrArg (vertEquivFin K).symm hfst
    obtain ⟨m, hm⟩ := (tileTreeRot T).rot.cyclic _ _ hfst'
    exact ⟨m, by rw [hiter, hm, Equiv.apply_symm_apply]⟩

theorem tileTreeFinRot_next_eq {K : ℕ} (T : TileTree K) (d : (tileTreeFinGraph T).Dart) :
    ((tileTreeFinRot T).next d).snd =
      vertEquivFin K ((tileTreeRot T).rot.next ((tileTreeDartEquiv T).symm d)).snd := rfl

theorem tileTreeFinRot_faceNext_eq {K : ℕ} (T : TileTree K) (d : (TileTree.graph T).Dart) :
    (tileTreeFinRot T).faceNext (tileTreeDartEquiv T d) =
      tileTreeDartEquiv T ((tileTreeRot T).rot.faceNext d) := by
  apply Dart.ext; apply Prod.ext
  · change ((tileTreeFinRot T).next (tileTreeDartEquiv T d).symm).fst = _
    rw [(tileTreeFinRot T).next_fst]
    change vertEquivFin K d.snd = vertEquivFin K ((tileTreeRot T).rot.next d.symm).fst
    rw [(tileTreeRot T).rot.next_fst]
    rfl
  · change vertEquivFin K ((tileTreeRot T).rot.next ((tileTreeDartEquiv T).symm (tileTreeDartEquiv T d).symm)).snd = _
    have hsymm : (tileTreeDartEquiv T).symm (tileTreeDartEquiv T d).symm = d.symm := by
      apply Dart.ext; apply Prod.ext <;> exact Equiv.symm_apply_apply _ _
    rw [hsymm]
    rfl

/-- Face bijection between `tileTreeRot T` and `tileTreeFinRot T`. -/
private def tileTreeFaceEquiv {K : ℕ} (T : TileTree K) :
    (tileTreeRot T).rot.Face ≃ (tileTreeFinRot T).Face := by
  have hrel : ∀ a b : (TileTree.graph T).Dart,
      (tileTreeRot T).rot.FaceRelation a b ↔
        (tileTreeFinRot T).FaceRelation (tileTreeDartEquiv T a) (tileTreeDartEquiv T b) := by
    have hiter : ∀ (m : ℕ) (a : (TileTree.graph T).Dart),
        ((tileTreeFinRot T).faceNext)^[m] (tileTreeDartEquiv T a) =
          tileTreeDartEquiv T (((tileTreeRot T).rot.faceNext)^[m] a) := by
      intro m
      induction m with
      | zero => intro a; rfl
      | succ m ih =>
        intro a
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tileTreeFinRot_faceNext_eq]
    intro a b
    rw [(tileTreeRot T).rot.face_relation_iff_iterate, (tileTreeFinRot T).face_relation_iff_iterate]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, by rw [hiter, hm]⟩
    · rintro ⟨m, hm⟩; exact ⟨m, (tileTreeDartEquiv T).injective (by rw [← hiter, hm])⟩
  let q1 := (tileTreeRot T).rot.faceQuotientEquiv (tileTreeOuterDart T ⟨0, by omega⟩)
  let q2 := (tileTreeFinRot T).faceQuotientEquiv (tileTreeDartEquiv T (tileTreeOuterDart T ⟨0, by omega⟩))
  let qMid : Quotient (tileTreeRot T).rot.faceSetoid ≃ Quotient (tileTreeFinRot T).faceSetoid :=
    { toFun := Quotient.lift (fun d => Quotient.mk _ (tileTreeDartEquiv T d))
        (fun a b hab => Quotient.sound ((hrel a b).mp hab))
      invFun := Quotient.lift (fun d => Quotient.mk _ ((tileTreeDartEquiv T).symm d))
        (fun a b hab => Quotient.sound ((hrel _ _).mpr (by
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hab)))
      left_inv := fun f => Quotient.inductionOn f fun d => by simp
      right_inv := fun f => Quotient.inductionOn f fun d => by simp }
  exact q1.trans (qMid.trans q2.symm)

/-- **Main Theorem of `TileTreeSphericalMap.lean`**: Every `T : TileTree K` carries an explicit
planar `SphericalMap (8 * K + 4)` on `tileTreeFinGraph T` with `Fills` proved via Euler's formula
`(8K + 4) + (14K + 3) = (22K + 5) + 2`. -/
def tileTreeSphericalMap {K : ℕ} (T : TileTree K) : SphericalMap (8 * K + 4) where
  graph := tileTreeFinGraph T
  rotation := tileTreeFinRot T
  fills := by
    apply FourColor.Main.fills_of_euler_fin (tileTreeFinRot T)
    · exact (tileTreeFinIso T).connected_iff.mp (tileTreeRot T).conn
    · have hF : Nat.card (tileTreeFinRot T).Face = 14 * K + 3 := by
        rw [← Nat.card_congr (tileTreeFaceEquiv T), tileTreeRot_card_face T]
      have hE : Nat.card (tileTreeFinGraph T).edgeSet = 22 * K + 5 := by
        let eEq : (TileTree.graph T).edgeSet ≃ (tileTreeFinGraph T).edgeSet :=
          Equiv.ofBijective (tileTreeFinIso T).toEmbedding.mapEdgeSet
            ⟨(tileTreeFinIso T).toEmbedding.mapEdgeSet.injective, by
              rintro ⟨e, he⟩
              induction e using Sym2.ind with
              | _ x y =>
                refine ⟨⟨s((vertEquivFin K).symm x, (vertEquivFin K).symm y), he⟩, ?_⟩
                apply Subtype.ext; simp [SimpleGraph.Embedding.mapEdgeSet, tileTreeFinIso]⟩
        rw [← Nat.card_congr eEq, (tileTreeRot T).card_edges]
      rw [hF, hE]; omega

/-- Outer boundary ring sequence of `tileTreeSphericalMap T`. -/
def tileTreeOuterRing {K : ℕ} (t : ℕ) : Fin (8 * K + 4) :=
  vertEquivFin K (.inl ⟨t % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩)

/-- The outer `2*(K+2)`-cycle of `tileTreeSphericalMap T` is a genuine `RingFace`. -/
theorem tileTree_R_out {K : ℕ} (T : TileTree K) :
    RingFace (tileTreeSphericalMap T) (2 * (K + 2)) (tileTreeOuterRing (K := K)) where
  pos := by omega
  per t := by
    unfold tileTreeOuterRing
    congr 2; apply Fin.ext; dsimp only; exact Nat.add_mod_right t (2 * (K + 2))
  adj t := by
    have h := (tileTreeRot T).outer_adj ⟨t % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
    have hm : ((t % (2 * (K + 2)) + 1) % (2 * (K + 2))) = (t + 1) % (2 * (K + 2)) := by
      simp [Nat.add_mod]
    have h' : (TileTree.graph T).Adj
        (.inl ⟨t % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩)
        (.inl ⟨(t + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) := by
      simpa [hm] using h
    exact (tileTreeFinIso T).map_rel_iff.mpr h'
  step t := by
    let i : Fin (2 * (K + 2)) := ⟨t % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩
    have hm1 : (i.val + 1) % (2 * (K + 2)) = (t + 1) % (2 * (K + 2)) := by
      dsimp only [i]; exact Nat.mod_add_mod t (2 * (K + 2)) 1
    have hm2 : ((i.val + 1) % (2 * (K + 2)) + 1) % (2 * (K + 2)) = (t + 2) % (2 * (K + 2)) := by
      rw [hm1, Nat.mod_add_mod, Nat.add_assoc]
    have hfn := tileTreeFinRot_faceNext_eq T (tileTreeOuterDart T i)
    rw [tileTreeRot_outer_faceNext T i] at hfn
    have hd1 : ∀ h_adj, (⟨(tileTreeOuterRing t, tileTreeOuterRing (t + 1)), h_adj⟩ : (tileTreeSphericalMap T).Dart) =
        tileTreeDartEquiv T (tileTreeOuterDart T i) := fun _ => by
      apply Dart.ext; apply Prod.ext
      · rfl
      · unfold tileTreeOuterRing tileTreeDartEquiv tileTreeOuterDart
        dsimp only; congr 2; apply Fin.ext; exact hm1.symm
    have hd2 : ∀ h_adj, tileTreeDartEquiv T (tileTreeOuterDart T ⟨(i.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩) =
        (⟨(tileTreeOuterRing (t + 1), tileTreeOuterRing (t + 2)), h_adj⟩ : (tileTreeSphericalMap T).Dart) := fun _ => by
      apply Dart.ext; apply Prod.ext
      · unfold tileTreeOuterRing tileTreeDartEquiv tileTreeOuterDart
        dsimp only; apply Fin.ext; exact hm1
      · unfold tileTreeOuterRing tileTreeDartEquiv tileTreeOuterDart
        dsimp only; apply Fin.ext; exact hm2
    exact (congrArg (tileTreeSphericalMap T).rotation.faceNext (hd1 _)).trans (hfn.trans (hd2 _))
  inj s t hs ht heq := by
    unfold tileTreeOuterRing at heq
    have h1 := Sum.inl.inj ((vertEquivFin K).injective heq)
    have h2 := congrArg Fin.val h1
    dsimp only at h2
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2

end FourColor.ZeroKempe.TileTreeSphericalMap
