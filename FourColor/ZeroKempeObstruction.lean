import PlanarSpanFarkas
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.Icosahedron
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# ZeroKempeObstruction: The Degree-14 Zero-Kempe (`PlanarSpanFarkas`) Obstruction Theorem

This standalone, pure-kernel companion module formalizes the sharp **Degree-14 Zero-Kempe
(`PlanarSpanFarkas`) Obstruction Theorem**:

1. **The `T_6` Tile (`cf_2`) & Exact Non-Negative Planar Ghost `g6`**:
   Constructs `T6Graph : SimpleGraph (Fin 12)` (`0..5` outer 6-ring, `6..11` interior degree-5
   vertices), defines its extendable 6-ring predicate `S0_T6`, exhibits the exact integer planar-span
   coefficients `α6 : NCPartition 6 → ℤ` supported on the 15 proper non-crossing partitions of
   `Fin 6`, proves `g6` vanishes on `S0_T6`, is non-negative on all proper 6-ring colourings, equals
   `1` on `![0, 1, 0, 1, 0, 1]`, and deduces `no_zero_kempe_farkas_cert_T6`.

2. **The `T_6` Forced-Colour Lemma, Inductive `TileTree` Gluing, & Strong Greedy Deletion**:
   Proves `t6_forced_bridge_color` (and symmetric bridge versions), formalizes the arbitrary-size
   inductive tile tree `TileTree K` (`K ≥ 1` tiles, `6K` degree-5 interior vertices, boundary
   length `2K + 4`) with glued ghost `gTree`, proves `gTree_nonneg`, `gTree_zero_on_S0`,
   `gTree_pos_alt`, and the Strong Greedy Deletion Lemma `t6_deleted_vertex_colorable`.

3. **The Explicit `132`-Vertex Spherical Triangulation `G132`**:
   Constructs `G132 : SimpleGraph (Fin 132)` from the 12-vertex icosahedron `0..11` and 20 `T_6`
   tiles `12..131` (30 bridge pairs and 60 flanking hub triangles), proves exact degrees (`15` on
   hubs `0..11`, `5` on tile vertices `12..131`), `390` edges, `260` triangles (`132 - 390 + 260 = 2`),
   max degree `≤ 5` on every induced subgraph avoiding `{0..11}`, and exhibits an explicit proper
   4-colouring `col132` verified by `decide +kernel`.

Zero `sorry`, zero `native_decide`, zero custom axioms, zero custom macros.
-/

namespace FourColor.ZeroKempeObstruction

open SimpleGraph FourColor.PlanarSpanFarkas
open scoped BigOperators

/-! ## 1. The `T_6` Tile (`cf_2`) & Exact Non-Negative Planar Ghost `g6` -/

/-- The 16 interior triangular faces of `T_6` (`cf_2`) on `Fin 12`:
`0..5` = 6-ring `(A=0, oAB=1, B=2, oBC=3, C=4, oCA=5)`,
`6..11` = interior degree-5 vertices `(sA=6, sB=7, sC=8, wAB=9, wBC=10, wCA=11)`. -/
def t6Triangles : List (Fin 12 × Fin 12 × Fin 12) :=
  [(6, 7, 8), (6, 7, 9), (7, 8, 10), (8, 6, 11),
   (0, 6, 9), (0, 6, 11), (2, 7, 9), (2, 7, 10), (4, 8, 10), (4, 8, 11),
   (0, 9, 1), (2, 9, 1), (2, 10, 3), (4, 10, 3), (4, 11, 5), (0, 11, 5)]

/-- The 27 undirected edges `(u, v)` (`u < v`) of `T_6`. -/
def t6EdgesList : List (Fin 12 × Fin 12) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5),
   (6, 7), (7, 8), (6, 8),
   (6, 9), (7, 9), (7, 10), (8, 10), (6, 11), (8, 11),
   (0, 6), (0, 9), (0, 11),
   (2, 7), (2, 9), (2, 10),
   (4, 8), (4, 10), (4, 11),
   (1, 9), (3, 10), (5, 11)]

/-- Boolean adjacency predicate for `T_6` derived from its 6 ring edges and 16 triangles. -/
def t6AdjBool (u v : Fin 12) : Bool :=
  (u != v) &&
  (((List.range 6).any fun i =>
      let j := (i + 1) % 6
      (u.val == i && v.val == j) || (v.val == i && u.val == j)) ||
   t6Triangles.any fun (a, b, c) =>
      (u == a && v == b) || (u == b && v == a) ||
      (u == b && v == c) || (u == c && v == b) ||
      (u == a && v == c) || (u == c && v == a))

/-- The 12-vertex `T_6` graph (`cf_2`). -/
def T6Graph : SimpleGraph (Fin 12) where
  Adj u v := t6AdjBool u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 12, t6AdjBool u v = true → t6AdjBool v u = true := by decide +kernel
    exact h⟩
  loopless := ⟨by
    have h : ∀ u : Fin 12, t6AdjBool u u ≠ true := by decide +kernel
    exact h⟩

instance : DecidableRel T6Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (t6AdjBool u v = true))

theorem t6AdjBool_eq_edgesList :
    ∀ u v : Fin 12,
      t6AdjBool u v =
        t6EdgesList.any (fun e => (u == e.1 && v == e.2) || (v == e.1 && u == e.2)) := by
  decide +kernel

theorem t6_ring_adj (i : Fin 6) :
    T6Graph.Adj ⟨i.val, by omega⟩ ⟨(i.val + 1) % 6, by omega⟩ := by
  have h : ∀ i : Fin 6, t6AdjBool ⟨i.val, by omega⟩ ⟨(i.val + 1) % 6, by omega⟩ = true := by
    decide +kernel
  exact h i

theorem t6_interior_deg (v : Fin 12) (hv : 6 ≤ v.val) : T6Graph.degree v = 5 := by
  have h : ∀ v : Fin 12, 6 ≤ v.val → T6Graph.degree v = 5 := by decide +kernel
  exact h v hv

theorem t6_edge_count : T6Graph.edgeFinset.card = 27 := by
  have h : ∑ v : Fin 12, T6Graph.degree v = 54 := by decide +kernel
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges T6Graph
  omega

/-- Extendable 6-ring 4-colouring predicate `S0_T6` on `Fin 6 → Fin 4`. -/
def S0_T6 (κ : Fin 6 → Fin 4) : Prop :=
  ∃ c : Fin 12 → Fin 4,
    (∀ u v, T6Graph.Adj u v → c u ≠ c v) ∧
    (∀ i : Fin 6, c ⟨i.val, by omega⟩ = κ i)

private theorem mem_fin4_list (x : Fin 4) : x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  fin_cases x <;> decide +kernel

private theorem getD_ofFn_fin6 (κ : Fin 6 → Fin 4) (i : Fin 6) :
    (List.ofFn κ).getD i.val 0 = κ i := by
  fin_cases i <;> rfl

/-- Fast computable backtracker checking whether a 6-ring colouring list extends to `T_6`. -/
def extendsT6List (col : List (Fin 4)) : Bool :=
  (col.getD 0 0 != col.getD 1 0) && (col.getD 1 0 != col.getD 2 0) &&
  (col.getD 2 0 != col.getD 3 0) && (col.getD 3 0 != col.getD 4 0) &&
  (col.getD 4 0 != col.getD 5 0) && (col.getD 5 0 != col.getD 0 0) &&
  ([0, 1, 2, 3] : List (Fin 4)).any fun c6 => (c6 != col.getD 0 0) &&
  ([0, 1, 2, 3] : List (Fin 4)).any fun c7 => (c7 != col.getD 2 0) && (c7 != c6) &&
  ([0, 1, 2, 3] : List (Fin 4)).any fun c8 =>
    (c8 != col.getD 4 0) && (c8 != c6) && (c8 != c7) &&
  ([0, 1, 2, 3] : List (Fin 4)).any fun c9 =>
    (c9 != col.getD 0 0) && (c9 != col.getD 1 0) && (c9 != col.getD 2 0) &&
    (c9 != c6) && (c9 != c7) &&
  ([0, 1, 2, 3] : List (Fin 4)).any fun c10 =>
    (c10 != col.getD 2 0) && (c10 != col.getD 3 0) && (c10 != col.getD 4 0) &&
    (c10 != c7) && (c10 != c8) &&
  ([0, 1, 2, 3] : List (Fin 4)).any fun c11 =>
    (c11 != col.getD 4 0) && (c11 != col.getD 5 0) && (c11 != col.getD 0 0) &&
    (c11 != c8) && (c11 != c6)

theorem S0_T6_proper {κ : Fin 6 → Fin 4} (hS : S0_T6 κ) :
    ProperRingColoring 6 4 κ := by
  obtain ⟨c, hc, hbd⟩ := hS
  intro i
  have hadj := hc _ _ (t6_ring_adj i)
  rw [hbd i, hbd ⟨(i.val + 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩] at hadj
  exact hadj

theorem extendsT6List_of_S0 {κ : Fin 6 → Fin 4} (hS : S0_T6 κ) :
    extendsT6List (List.ofFn κ) = true := by
  obtain ⟨c, hc, hbd⟩ := hS
  have he : ∀ u v : Fin 12, t6AdjBool u v = true → c u ≠ c v := fun u v huv => hc u v huv
  have hr : ∀ i : Fin 6, (List.ofFn κ).getD i.val 0 = c ⟨i.val, by omega⟩ := fun i => by
    rw [getD_ofFn_fin6, hbd i]
  have h0 : (List.ofFn κ).getD 0 0 = c 0 := hr 0
  have h1 : (List.ofFn κ).getD 1 0 = c 1 := hr 1
  have h2 : (List.ofFn κ).getD 2 0 = c 2 := hr 2
  have h3 : (List.ofFn κ).getD 3 0 = c 3 := hr 3
  have h4 : (List.ofFn κ).getD 4 0 = c 4 := hr 4
  have h5 : (List.ofFn κ).getD 5 0 = c 5 := hr 5
  unfold extendsT6List
  rw [h0, h1, h2, h3, h4, h5]
  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  refine ⟨⟨⟨⟨⟨⟨he 0 1 (by decide +kernel), he 1 2 (by decide +kernel)⟩,
    he 2 3 (by decide +kernel)⟩, he 3 4 (by decide +kernel)⟩,
    he 4 5 (by decide +kernel)⟩, he 5 0 (by decide +kernel)⟩, ?_⟩
  refine ⟨c 6, mem_fin4_list _, he 6 0 (by decide +kernel), ?_⟩
  refine ⟨c 7, mem_fin4_list _, ⟨he 7 2 (by decide +kernel), he 7 6 (by decide +kernel)⟩, ?_⟩
  refine ⟨c 8, mem_fin4_list _,
    ⟨⟨he 8 4 (by decide +kernel), he 8 6 (by decide +kernel)⟩, he 8 7 (by decide +kernel)⟩, ?_⟩
  refine ⟨c 9, mem_fin4_list _,
    ⟨⟨⟨⟨he 9 0 (by decide +kernel), he 9 1 (by decide +kernel)⟩, he 9 2 (by decide +kernel)⟩,
      he 9 6 (by decide +kernel)⟩, he 9 7 (by decide +kernel)⟩, ?_⟩
  refine ⟨c 10, mem_fin4_list _,
    ⟨⟨⟨⟨he 10 2 (by decide +kernel), he 10 3 (by decide +kernel)⟩, he 10 4 (by decide +kernel)⟩,
      he 10 7 (by decide +kernel)⟩, he 10 8 (by decide +kernel)⟩, ?_⟩
  exact ⟨c 11, mem_fin4_list _,
    ⟨⟨⟨⟨he 11 4 (by decide +kernel), he 11 5 (by decide +kernel)⟩, he 11 0 (by decide +kernel)⟩,
      he 11 8 (by decide +kernel)⟩, he 11 6 (by decide +kernel)⟩⟩

/-! ### 1.1 Exact Planar-Span Coefficients `α6` & Non-Negative Ghost `g6` -/

/-- Exact integer coefficients of the unique normalized `T_6` ghost vector over the 15 proper
non-crossing partitions `genProperNCReps 6`. -/
def alpha6Coeffs : List ℤ :=
  [3, 1, -2, -1, 1, 1, -1, -2, -1, 1, -2, -1, -1, -1, 3]

/-- Lookup coefficient of a list representative `rep` in `(genProperNCReps 6).zip alpha6Coeffs`. -/
def alpha6OfRep (rep : List ℕ) : ℤ :=
  ((genProperNCReps 6).zip alpha6Coeffs).foldl
    (fun acc p => if p.1 == rep then acc + p.2 else acc) 0

/-- Explicit integer coefficient function `α6 : NCPartition 6 → ℤ` (supported on proper
non-crossing partitions of `Fin 6`). -/
noncomputable def α6 (π : NCPartition 6) : ℤ :=
  alpha6OfRep (List.ofFn (fun i : Fin 6 => (π.rep i).val))

/-- Exact non-negative `T_6` planar ghost `g6 = ∑ π : NCPartition 6, α6 π * ncBasisVec π`. -/
noncomputable def g6 (κ : Fin 6 → Fin 4) : ℤ :=
  ∑ π : NCPartition 6, α6 π * ncBasisVec π κ

/-- Boolean checker certifying that a `List ℕ` encodes a valid **proper** `NCPartition r`. -/
def isProperNCRepBool (r : ℕ) (rep : List ℕ) : Bool :=
  Nat.beq rep.length r &&
  (List.range r).all (fun i =>
    let ri := rep.getD i 0
    Nat.ble ri i && Nat.beq (rep.getD ri 0) ri &&
    !Nat.beq ri (rep.getD ((i + 1) % r) 0)) &&
  (List.range r).all (fun i =>
    (List.range r).all (fun j =>
      (List.range r).all (fun k =>
        (List.range r).all (fun l =>
          !(Nat.blt i j && Nat.blt j k && Nat.blt k l) ||
          !(Nat.beq (rep.getD i 0) (rep.getD k 0) && Nat.beq (rep.getD j 0) (rep.getD l 0)) ||
          Nat.beq (rep.getD i 0) (rep.getD j 0)))))

theorem genProperNCReps6_ok :
    (genProperNCReps 6).length = 15 ∧
    alpha6Coeffs.length = 15 ∧
    (genProperNCReps 6).Nodup ∧
    (genProperNCReps 6).all (isProperNCRepBool 6) = true := by
  decide +kernel

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : ℕ}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (by simpa using hi)

private theorem foldl_alpha6_not_mem (xs : List (List ℕ × ℤ)) (rep : List ℕ)
    (hnot : ∀ p ∈ xs, p.1 ≠ rep) (acc : ℤ) :
    xs.foldl (fun a p => if p.1 == rep then a + p.2 else a) acc = acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have hne : (hd.1 == rep) = false := beq_false_of_ne (hnot hd List.mem_cons_self)
    rw [hne]
    exact ih (fun p hp => hnot p (List.mem_cons_of_mem _ hp)) acc

private theorem foldl_alpha6_unique (xs : List (List ℕ)) (ys : List ℤ)
    (hnodup : xs.Nodup) (hlen : xs.length = ys.length)
    {i : ℕ} (hi : i < xs.length) (acc : ℤ) :
    (xs.zip ys).foldl (fun a p => if p.1 == xs[i] then a + p.2 else a) acc = acc + ys[i] := by
  induction xs generalizing ys i acc with
  | nil => simp at hi
  | cons hd tl ih =>
    cases ys with
    | nil => simp at hlen
    | cons yhd ytl =>
      simp only [List.length_cons] at hlen hi
      rw [List.nodup_cons] at hnodup
      rw [List.zip_cons_cons, List.foldl_cons]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, beq_self_eq_true, ↓reduceIte]
        exact foldl_alpha6_not_mem (tl.zip ytl) hd (fun p hp heq => by
          have hmem : p.1 ∈ tl := by
            have := List.mem_map_of_mem (f := Prod.fst) hp
            simpa [List.map_fst_zip (Nat.le_of_eq (by omega : tl.length = ytl.length))] using this
          exact hnodup.1 (heq ▸ hmem)) (acc + yhd)
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hne : hd ≠ tl[j] := fun heq => hnodup.1 (heq ▸ List.getElem_mem _)
        rw [beq_false_of_ne hne]
        exact ih ytl hnodup.2 (by omega) (by omega) acc

private theorem ncPartition_of_isProperNCRepBool {rep : List ℕ}
    (hok : isProperNCRepBool 6 rep = true) :
    ∃ π : NCPartition 6, π.Proper ∧ List.ofFn (fun i : Fin 6 => (π.rep i).val) = rep := by
  have hlen : rep.length = 6 := by
    unfold isProperNCRepBool at hok
    simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    exact hok.1.1
  have hprop : ∀ i < 6,
      rep.getD i 0 ≤ i ∧ rep.getD (rep.getD i 0) 0 = rep.getD i 0 ∧
      rep.getD i 0 ≠ rep.getD ((i + 1) % 6) 0 := by
    unfold isProperNCRepBool at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Nat.beq_eq, Nat.ble_eq] at hok
    intro i hi
    have hi' := hok.1.2 i hi
    refine ⟨hi'.1.1, hi'.1.2, ?_⟩
    intro heq
    have := hi'.2
    rw [heq, Nat.beq_refl] at this
    cases this
  have hnc : ∀ i j k l : ℕ, i < 6 → j < 6 → k < 6 → l < 6 →
      i < j → j < k → k < l →
      rep.getD i 0 = rep.getD k 0 → rep.getD j 0 = rep.getD l 0 →
      rep.getD i 0 = rep.getD j 0 := by
    unfold isProperNCRepBool at hok
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
    intro i j k l hi hj hk hl hij hjk hkl hik hjl
    have h := hok.2 i hi j hj k hk l hl
    have h1 : (Nat.blt i j && Nat.blt j k && Nat.blt k l) = true := by
      simp only [Bool.and_eq_true, Nat.blt_eq]; exact ⟨⟨hij, hjk⟩, hkl⟩
    have h2 : (Nat.beq (rep.getD i 0) (rep.getD k 0) &&
        Nat.beq (rep.getD j 0) (rep.getD l 0)) = true := by
      simp only [Bool.and_eq_true, Nat.beq_eq]; exact ⟨hik, hjl⟩
    rw [h1, h2] at h
    simp only [Bool.not_true, Bool.false_or, Nat.beq_eq] at h
    exact h
  have hlt : ∀ i : Fin 6, rep.getD i.val 0 < 6 := fun i => by
    have hle := (hprop i.val i.isLt).1
    omega
  let π : NCPartition 6 :=
    { rep := fun i => ⟨rep.getD i.val 0, hlt i⟩
      rep_le := fun i => (hprop i.val i.isLt).1
      rep_idem := fun i => Fin.ext (hprop i.val i.isLt).2.1
      nonCrossing := fun i j k l hij hjk hkl hik hjl =>
        Fin.ext (hnc i.val j.val k.val l.val i.isLt j.isLt k.isLt l.isLt hij hjk hkl
          (congrArg Fin.val hik) (congrArg Fin.val hjl)) }
  refine ⟨π, fun i heq => (hprop i.val i.isLt).2.2 (congrArg Fin.val heq), ?_⟩
  apply List.ext_getElem
  · rw [List.length_ofFn, hlen]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    exact list_getD_eq_getElem rep 0 hi2

theorem alpha6_eq_zero_of_not_proper (π : NCPartition 6) (hnot : ¬ π.Proper) :
    α6 π = 0 := by
  unfold α6 alpha6OfRep
  apply foldl_alpha6_not_mem
  intro p hp heq
  have hp1 : p.1 ∈ genProperNCReps 6 := by
    have hlen : (genProperNCReps 6).length ≤ alpha6Coeffs.length := by
      have h := genProperNCReps6_ok; omega
    have := List.mem_map_of_mem (f := Prod.fst) hp
    simpa [List.map_fst_zip hlen] using this
  have hok : isProperNCRepBool 6 p.1 = true :=
    List.all_eq_true.mp genProperNCReps6_ok.2.2.2 p.1 hp1
  obtain ⟨π', hπ'_prop, hπ'_eq⟩ := ncPartition_of_isProperNCRepBool hok
  have hpi : π = π' := by
    ext i
    have h1 : (List.ofFn (fun j : Fin 6 => (π.rep j).val)).getD i.val 0 =
        (List.ofFn (fun j : Fin 6 => (π'.rep j).val)).getD i.val 0 :=
      congrArg (fun l => l.getD i.val 0) (heq.symm.trans hπ'_eq.symm)
    rw [list_getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact i.isLt),
      list_getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact i.isLt),
      List.getElem_ofFn, List.getElem_ofFn] at h1
    exact h1
  exact hnot (hpi ▸ hπ'_prop)

private theorem getElem_congr_idx {α : Type} {xs : List α} {a b : ℕ}
    (ha : a < xs.length) (hb : b < xs.length) (hab : a = b) : xs[a] = xs[b] := by
  subst hab; rfl

theorem g6_eq_evalPlanarSpanVec (κ : Fin 6 → Fin 4) :
    g6 κ = evalPlanarSpanVec 6 (genProperNCReps 6) alpha6Coeffs (List.ofFn κ) := by
  classical
  have hlen15 : (genProperNCReps 6).length = 15 := genProperNCReps6_ok.1
  have hlenA15 : alpha6Coeffs.length = 15 := genProperNCReps6_ok.2.1
  unfold g6
  have hsub :
      (∑ π : NCPartition 6, α6 π * ncBasisVec π κ) =
      ∑ π ∈ Finset.univ.filter (fun π : NCPartition 6 => π.Proper), α6 π * ncBasisVec π κ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro π _ hnot
    have hnp : ¬ π.Proper := by simpa [Finset.mem_filter] using hnot
    rw [alpha6_eq_zero_of_not_proper π hnp, zero_mul]
  rw [hsub]
  have hbij :
      (∑ π ∈ Finset.univ.filter (fun π : NCPartition 6 => π.Proper), α6 π * ncBasisVec π κ) =
      ∑ i : Fin 15,
        (if repCompatCol 6 ((genProperNCReps 6)[i.val]'(by omega)) (List.ofFn κ)
          then alpha6Coeffs[i.val]'(by omega) else 0) := by
    refine Finset.sum_bij
      (fun π hπ =>
        ⟨(genProperNCReps 6).idxOf (List.ofFn (fun i : Fin 6 => (π.rep i).val)), by
          have hmem := ofFn_rep_mem_genProperNCReps π (Finset.mem_filter.mp hπ).2
          have := List.idxOf_lt_length_of_mem hmem
          omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have hm1 := ofFn_rep_mem_genProperNCReps π₁ (Finset.mem_filter.mp hπ₁).2
      have hm2 := ofFn_rep_mem_genProperNCReps π₂ (Finset.mem_filter.mp hπ₂).2
      have hidx : (genProperNCReps 6).idxOf (List.ofFn (fun i : Fin 6 => (π₁.rep i).val)) =
          (genProperNCReps 6).idxOf (List.ofFn (fun i : Fin 6 => (π₂.rep i).val)) :=
        congrArg Fin.val heq
      have hrep := (List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)).symm.trans
        ((getElem_congr_idx (List.idxOf_lt_length_of_mem hm1)
          (List.idxOf_lt_length_of_mem hm2) hidx).trans
          (List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)))
      ext i
      have h1 : (List.ofFn (fun j : Fin 6 => (π₁.rep j).val)).getD i.val 0 =
          (List.ofFn (fun j : Fin 6 => (π₂.rep j).val)).getD i.val 0 :=
        congrArg (fun l => l.getD i.val 0) hrep
      rw [list_getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact i.isLt),
        list_getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact i.isLt),
        List.getElem_ofFn, List.getElem_ofFn] at h1
      exact h1
    · intro i _
      have hi_lt : i.val < (genProperNCReps 6).length := by omega
      let rep := (genProperNCReps 6)[i.val]'hi_lt
      have hmem : rep ∈ genProperNCReps 6 := List.getElem_mem hi_lt
      have hok : isProperNCRepBool 6 rep = true :=
        List.all_eq_true.mp genProperNCReps6_ok.2.2.2 rep hmem
      obtain ⟨π, hπ_prop, hπ_eq⟩ := ncPartition_of_isProperNCRepBool hok
      refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_prop⟩, ?_⟩
      apply Fin.ext
      change (genProperNCReps 6).idxOf (List.ofFn (fun j : Fin 6 => (π.rep j).val)) = i.val
      rw [hπ_eq]
      exact genProperNCReps6_ok.2.2.1.idxOf_getElem i.val hi_lt
    · intro π hπ
      have hmem := ofFn_rep_mem_genProperNCReps π (Finset.mem_filter.mp hπ).2
      set idx := (genProperNCReps 6).idxOf (List.ofFn (fun i : Fin 6 => (π.rep i).val))
      have hidx_lt : idx < (genProperNCReps 6).length := List.idxOf_lt_length_of_mem hmem
      have hget : (genProperNCReps 6)[idx]'hidx_lt =
          List.ofFn (fun i : Fin 6 => (π.rep i).val) := List.getElem_idxOf hidx_lt
      have hα : α6 π = alpha6Coeffs[idx]'(by omega) := by
        unfold α6 alpha6OfRep
        rw [← hget]
        simpa using foldl_alpha6_unique (genProperNCReps 6) alpha6Coeffs
          genProperNCReps6_ok.2.2.1 (by omega) hidx_lt 0
      have hcompat :
          (∀ i : Fin 6, κ i = κ (π.rep i)) ↔
          repCompatCol 6 ((genProperNCReps 6)[idx]'hidx_lt) (List.ofFn κ) = true := by
        rw [hget]
        unfold repCompatCol
        simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
        constructor
        · intro hall j hj
          have hrepj : (List.ofFn (fun t : Fin 6 => (π.rep t).val)).getD j 0 =
              (π.rep ⟨j, hj⟩).val := by
            rw [list_getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn]
          rw [hrepj, getD_ofFn_fin6 κ ⟨j, hj⟩, getD_ofFn_fin6 κ (π.rep ⟨j, hj⟩)]
          exact hall ⟨j, hj⟩
        · intro hall j
          have h1 := hall j.val j.isLt
          have hrepj : (List.ofFn (fun t : Fin 6 => (π.rep t).val)).getD j.val 0 =
              (π.rep j).val := by
            rw [list_getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
          rw [hrepj, getD_ofFn_fin6 κ j, getD_ofFn_fin6 κ (π.rep j)] at h1
          exact h1
      rw [hα]
      change _ =
        (if repCompatCol 6 ((genProperNCReps 6)[idx]'hidx_lt) (List.ofFn κ) = true
          then alpha6Coeffs[idx]'(by omega) else 0)
      unfold ncBasisVec
      by_cases h1 : ∀ i : Fin 6, κ i = κ (π.rep i)
      · have h2 := hcompat.mp h1
        rw [ite_eq_left h1, ite_eq_left h2, mul_one]
      · have h2 : ¬ repCompatCol 6 ((genProperNCReps 6)[idx]'hidx_lt) (List.ofFn κ) = true :=
          fun hh => h1 (hcompat.mpr hh)
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  rw [hbij]
  unfold evalPlanarSpanVec
  have hsum_fin :
      (∑ i : Fin 15,
        (if repCompatCol 6 ((genProperNCReps 6)[i.val]'(by omega)) (List.ofFn κ)
          then alpha6Coeffs[i.val]'(by omega) else 0)) =
      ((List.finRange 15).map (fun i : Fin 15 =>
        if repCompatCol 6 ((genProperNCReps 6)[i.val]'(by omega)) (List.ofFn κ)
          then alpha6Coeffs[i.val]'(by omega) else 0)).sum := by
    rw [← Fin.sum_univ_def]
  rw [hsum_fin]
  refine congrArg List.sum (List.ext_getElem ?_ ?_)
  · simp [List.length_zip, hlen15, hlenA15]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_zip, hlen15, hlenA15, Nat.min_self] at hi1 hi2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_zip]
    rfl

theorem g6_mem_planarSpan :
    (∀ π : NCPartition 6, ¬ π.Proper → α6 π = 0) ∧
    (∀ κ : Fin 6 → Fin 4, g6 κ = ∑ π : NCPartition 6, α6 π * ncBasisVec π κ) ∧
    g6 ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := 6) (q := 4))) := by
  refine ⟨alpha6_eq_zero_of_not_proper, fun _ => rfl, ?_⟩
  have heq : g6 = ∑ π : NCPartition 6, α6 π • ncBasisVec (r := 6) (q := 4) π := by
    funext κ
    rw [g6, Finset.sum_apply]
    rfl
  rw [heq]
  exact Submodule.sum_mem _ fun π _ =>
    Submodule.smul_mem _ (α6 π) (Submodule.subset_span ⟨π, rfl⟩)

theorem g6_perm_invariant (σ : Equiv.Perm (Fin 4)) (κ : Fin 6 → Fin 4) :
    g6 (fun i => σ (κ i)) = g6 κ := by
  unfold g6
  apply Finset.sum_congr rfl
  intro π _
  have hb : ncBasisVec π (fun i => σ (κ i)) = ncBasisVec π κ := by
    unfold ncBasisVec
    congr 1
    exact propext ⟨fun h i => σ.injective (h i), fun h i => congrArg σ (h i)⟩
  rw [hb]

theorem S0_T6_perm_invariant (σ : Equiv.Perm (Fin 4)) {κ : Fin 6 → Fin 4}
    (hS : S0_T6 κ) : S0_T6 (fun i => σ (κ i)) := by
  obtain ⟨c, hc, hbd⟩ := hS
  exact ⟨fun u => σ (c u),
    fun u v huv heq => hc u v huv (σ.injective heq),
    fun i => congrArg σ (hbd i)⟩

private theorem g6_canon_checks :
    ((genCanonRingCols4 6).all fun col =>
      decide (0 ≤ evalPlanarSpanVec 6 (genProperNCReps 6) alpha6Coeffs col)) = true ∧
    ((genCanonRingCols4 6).all fun col =>
      !extendsT6List col || (evalPlanarSpanVec 6 (genProperNCReps 6) alpha6Coeffs col == 0)) = true := by
  decide +kernel

theorem g6_nonneg_on_proper (κ : Fin 6 → Fin 4) (hκ : ProperRingColoring 6 4 κ) :
    0 ≤ g6 κ := by
  obtain ⟨σ, hmem⟩ := exists_perm_mem_genCanonRingCols4 (by omega : 2 ≤ 6) hκ
  rw [← g6_perm_invariant σ κ, g6_eq_evalPlanarSpanVec]
  have h := List.all_eq_true.mp g6_canon_checks.1 _ hmem
  exact decide_eq_true_eq.mp h

theorem g6_zero_on_S0 (κ : Fin 6 → Fin 4) (hS : S0_T6 κ) :
    g6 κ = 0 := by
  obtain ⟨σ, hmem⟩ := exists_perm_mem_genCanonRingCols4 (by omega : 2 ≤ 6) (S0_T6_proper hS)
  rw [← g6_perm_invariant σ κ, g6_eq_evalPlanarSpanVec]
  have hext : extendsT6List (List.ofFn (fun i => σ (κ i))) = true :=
    extendsT6List_of_S0 (S0_T6_perm_invariant σ hS)
  have h := List.all_eq_true.mp g6_canon_checks.2 _ hmem
  simp only [hext, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h

theorem g6_pos_alt :
    g6 ![0, 1, 0, 1, 0, 1] = 1 ∧
    ProperRingColoring 6 4 ![0, 1, 0, 1, 0, 1] ∧
    ¬ S0_T6 ![0, 1, 0, 1, 0, 1] := by
  have hg : g6 ![0, 1, 0, 1, 0, 1] = 1 := by
    rw [g6_eq_evalPlanarSpanVec]
    decide +kernel
  have hprop : ProperRingColoring 6 4 ![0, 1, 0, 1, 0, 1] := by
    intro i; fin_cases i <;> decide +kernel
  have hnot : ¬ S0_T6 ![0, 1, 0, 1, 0, 1] := by
    intro hS
    have h0 := g6_zero_on_S0 _ hS
    omega
  exact ⟨hg, hprop, hnot⟩

/-- **Zero-Kempe Farkas Impossibility Corollary for `T_6` (`cf_2`)**:
No integer Farkas nullspace vector `w : (Fin 6 → Fin 4) → ℤ` satisfies the hypotheses of
`PlanarSpanFarkas.exists_coloring_in_S0_of_farkas_cert` for `S0_T6`. -/
theorem no_zero_kempe_farkas_cert_T6 :
    ¬ ∃ w : (Fin 6 → Fin 4) → ℤ,
      (∀ κ, ¬ ProperRingColoring 6 4 κ → w κ = 0) ∧
      (∀ π : NCPartition 6, π.Proper → ∑ κ : Fin 6 → Fin 4, w κ * ncBasisVec π κ = 0) ∧
      (∀ κ : Fin 6 → Fin 4, ProperRingColoring 6 4 κ → ¬ S0_T6 κ → 0 < w κ) := by
  rintro ⟨w, hw_supp, hnull, hpos⟩
  have hdot_zero : ∑ κ : Fin 6 → Fin 4, w κ * g6 κ = 0 := by
    calc
      ∑ κ : Fin 6 → Fin 4, w κ * g6 κ
          = ∑ κ : Fin 6 → Fin 4, w κ * ∑ π : NCPartition 6, α6 π * ncBasisVec π κ := rfl
      _ = ∑ κ : Fin 6 → Fin 4, ∑ π : NCPartition 6, α6 π * (w κ * ncBasisVec π κ) := by
            apply Finset.sum_congr rfl; intro κ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro π _; ring
      _ = ∑ π : NCPartition 6, ∑ κ : Fin 6 → Fin 4, α6 π * (w κ * ncBasisVec π κ) :=
            Finset.sum_comm
      _ = ∑ π : NCPartition 6, α6 π * ∑ κ : Fin 6 → Fin 4, w κ * ncBasisVec π κ := by
            apply Finset.sum_congr rfl; intro π _; rw [← Finset.mul_sum]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro π _
            by_cases hp : π.Proper
            · rw [hnull π hp, mul_zero]
            · rw [alpha6_eq_zero_of_not_proper π hp, zero_mul]
  have hterm_nonneg : ∀ κ : Fin 6 → Fin 4, 0 ≤ w κ * g6 κ := by
    intro κ
    by_cases hκ : ProperRingColoring 6 4 κ
    · by_cases hS : S0_T6 κ
      · rw [g6_zero_on_S0 κ hS, mul_zero]
      · exact mul_nonneg (le_of_lt (hpos κ hκ hS)) (g6_nonneg_on_proper κ hκ)
    · rw [hw_supp κ hκ, zero_mul]
  have halt_pos : 0 < w ![0, 1, 0, 1, 0, 1] * g6 ![0, 1, 0, 1, 0, 1] := by
    obtain ⟨hg1, hprop, hnot⟩ := g6_pos_alt
    rw [hg1, mul_one]
    exact hpos _ hprop hnot
  have hdot_pos : 0 < ∑ κ : Fin 6 → Fin 4, w κ * g6 κ :=
    Finset.sum_pos' (fun κ _ => hterm_nonneg κ) ⟨_, Finset.mem_univ _, halt_pos⟩
  omega

/-! ## 2. The `T_6` Forced-Colour Lemma, `TileTree` Gluing, & Strong Greedy Deletion -/

/-- **Forced Bridge-Colour Lemma on `T_6`**:
In any proper 4-colouring `c` of `T_6`, replacing `oAB = 1` by any `z ∉ {c 0, c 2}` yields a
nonzero ghost value `g6 ![c 0, z, c 2, c 3, c 4, c 5] ≠ 0` only when `z = c 9` (`wAB`). -/
theorem t6_forced_bridge_color (c : Fin 12 → Fin 4)
    (hc : ∀ u v, T6Graph.Adj u v → c u ≠ c v)
    (z : Fin 4) (hz0 : z ≠ c 0) (hz2 : z ≠ c 2)
    (hg : g6 ![c 0, z, c 2, c 3, c 4, c 5] ≠ 0) :
    z = c 9 := by
  by_contra hne9
  let c' : Fin 12 → Fin 4 := Function.update c 1 z
  have h1nbrs : ∀ v : Fin 12, T6Graph.Adj 1 v → v = 0 ∨ v = 2 ∨ v = 9 := by decide +kernel
  have hc' : ∀ u v, T6Graph.Adj u v → c' u ≠ c' v := by
    intro u v huv
    by_cases hu : u = 1
    · subst hu
      have hv_ne : v ≠ 1 := huv.ne.symm
      simp only [c', Function.update_self, Function.update_of_ne hv_ne]
      rcases h1nbrs v huv with rfl | rfl | rfl
      · exact hz0
      · exact hz2
      · exact hne9
    · by_cases hv : v = 1
      · subst hv
        simp only [c', Function.update_self, Function.update_of_ne hu]
        rcases h1nbrs u huv.symm with rfl | rfl | rfl
        · exact hz0.symm
        · exact hz2.symm
        · exact Ne.symm hne9
      · simp only [c', Function.update_of_ne hu, Function.update_of_ne hv]
        exact hc u v huv
  have hS : S0_T6 ![c 0, z, c 2, c 3, c 4, c 5] := by
    refine ⟨c', hc', fun i => ?_⟩
    fin_cases i <;> simp [c']
  exact hg (g6_zero_on_S0 _ hS)

/-- Symmetric forced bridge-colour lemma on bridge `BC` (`c 10 = wBC`). -/
theorem t6_forced_bridge_color_BC (c : Fin 12 → Fin 4)
    (hc : ∀ u v, T6Graph.Adj u v → c u ≠ c v)
    (z : Fin 4) (hz2 : z ≠ c 2) (hz4 : z ≠ c 4)
    (hg : g6 ![c 0, c 1, c 2, z, c 4, c 5] ≠ 0) :
    z = c 10 := by
  by_contra hne10
  let c' : Fin 12 → Fin 4 := Function.update c 3 z
  have h3nbrs : ∀ v : Fin 12, T6Graph.Adj 3 v → v = 2 ∨ v = 4 ∨ v = 10 := by decide +kernel
  have hc' : ∀ u v, T6Graph.Adj u v → c' u ≠ c' v := by
    intro u v huv
    by_cases hu : u = 3
    · subst hu
      simp only [c', Function.update_self, Function.update_of_ne huv.ne.symm]
      rcases h3nbrs v huv with rfl | rfl | rfl <;> assumption
    · by_cases hv : v = 3
      · subst hv
        simp only [c', Function.update_self, Function.update_of_ne hu]
        rcases h3nbrs u huv.symm with rfl | rfl | rfl
        · exact hz2.symm
        · exact hz4.symm
        · exact Ne.symm hne10
      · simp only [c', Function.update_of_ne hu, Function.update_of_ne hv]
        exact hc u v huv
  have hS : S0_T6 ![c 0, c 1, c 2, z, c 4, c 5] := by
    refine ⟨c', hc', fun i => ?_⟩
    fin_cases i <;> simp [c']
  exact hg (g6_zero_on_S0 _ hS)

/-- Symmetric forced bridge-colour lemma on bridge `CA` (`c 11 = wCA`). -/
theorem t6_forced_bridge_color_CA (c : Fin 12 → Fin 4)
    (hc : ∀ u v, T6Graph.Adj u v → c u ≠ c v)
    (z : Fin 4) (hz4 : z ≠ c 4) (hz0 : z ≠ c 0)
    (hg : g6 ![c 0, c 1, c 2, c 3, c 4, z] ≠ 0) :
    z = c 11 := by
  by_contra hne11
  let c' : Fin 12 → Fin 4 := Function.update c 5 z
  have h5nbrs : ∀ v : Fin 12, T6Graph.Adj 5 v → v = 4 ∨ v = 0 ∨ v = 11 := by decide +kernel
  have hc' : ∀ u v, T6Graph.Adj u v → c' u ≠ c' v := by
    intro u v huv
    by_cases hu : u = 5
    · subst hu
      simp only [c', Function.update_self, Function.update_of_ne huv.ne.symm]
      rcases h5nbrs v huv with rfl | rfl | rfl <;> assumption
    · by_cases hv : v = 5
      · subst hv
        simp only [c', Function.update_self, Function.update_of_ne hu]
        rcases h5nbrs u huv.symm with rfl | rfl | rfl
        · exact hz4.symm
        · exact hz0.symm
        · exact Ne.symm hne11
      · simp only [c', Function.update_of_ne hu, Function.update_of_ne hv]
        exact hc u v huv
  have hS : S0_T6 ![c 0, c 1, c 2, c 3, c 4, z] := by
    refine ⟨c', hc', fun i => ?_⟩
    fin_cases i <;> simp [c']
  exact hg (g6_zero_on_S0 _ hS)

/-! ### 2.1 Inductive `TileTree K` & Glued Ghost `gTree` -/

/-- Inductive tree of `K` `T_6` tiles (`K ≥ 1` tiles, `6K` interior degree-5 vertices,
`K + 2` outer bridges, boundary ring length `2 * (K + 2) = 2K + 4`). -/
inductive TileTree : ℕ → Type where
  | base : TileTree 1
  | step {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) : TileTree (K + 1)

namespace TileTree

/-- Vertex carrier of the realized graph of a `K`-tile `TileTree`: boundary ring `Fin (2*(K+2))`
plus `K` interior blocks of `6` vertices (`sA=0, sB=1, sC=2, wAB=3, wBC=4, wCA=5`). -/
abbrev Vert (K : ℕ) : Type := Fin (2 * (K + 2)) ⊕ (Fin K × Fin 6)

def hubA (K : ℕ) (k : Fin (K + 2)) : Fin (2 * (K + 2)) := ⟨2 * k.val, by omega⟩
def bridgeMid (K : ℕ) (k : Fin (K + 2)) : Fin (2 * (K + 2)) := ⟨2 * k.val + 1, by omega⟩
def hubB (K : ℕ) (k : Fin (K + 2)) : Fin (2 * (K + 2)) :=
  ⟨(2 * k.val + 2) % (2 * (K + 2)), Nat.mod_lt _ (by omega)⟩

/-- Interior bridge vertex `(tile, local_idx)` partnered with outer bridge `j : Fin (K + 2)`. -/
def bridgePartner : {K : ℕ} → TileTree K → Fin (K + 2) → Fin K × Fin 6
  | _, .base, j => (0, ⟨3 + j.val, by omega⟩)
  | K + 1, .step T k, j =>
    if hj_lt : j.val < k.val then
      let p := bridgePartner T ⟨j.val, by omega⟩
      (p.1.castSucc, p.2)
    else if hj_eq : j.val = k.val then
      (Fin.last K, 5)
    else if hj_eq1 : j.val = k.val + 1 then
      (Fin.last K, 4)
    else
      let p := bridgePartner T ⟨j.val - 1, by omega⟩
      (p.1.castSucc, p.2)

/-- Boundary contraction map recovering parent colouring `(..., A, z, B, ...)` from
child colouring `(..., A, o1, C, o2, B, ...)`. -/
def spliceContract {b : ℕ} (k : Fin b) (z : Fin 4) (κ : Fin (2 * (b + 1)) → Fin 4) :
    Fin (2 * b) → Fin 4 :=
  fun i =>
    if hle : i.val ≤ 2 * k.val then κ ⟨i.val, by omega⟩
    else if heq : i.val = 2 * k.val + 1 then z
    else κ ⟨i.val + 2, by omega⟩

/-- Leaf `T_6` 6-ring colouring `![A, z, B, o2, C, o1]` extracted from `(2*(b+1))`-boundary. -/
def leafRing {b : ℕ} (k : Fin b) (z : Fin 4) (κ : Fin (2 * (b + 1)) → Fin 4) :
    Fin 6 → Fin 4 :=
  ![κ ⟨2 * k.val, by omega⟩,
    z,
    κ ⟨(2 * k.val + 4) % (2 * (b + 1)), Nat.mod_lt _ (by omega)⟩,
    κ ⟨2 * k.val + 3, by omega⟩,
    κ ⟨2 * k.val + 2, by omega⟩,
    κ ⟨2 * k.val + 1, by omega⟩]

/-- Pulls back non-deleted vertices of `step T k` into `Vert K`. -/
def pullVert {K : ℕ} (k : Fin (K + 2)) : Vert (K + 1) → Option (Vert K)
  | .inl j =>
    if hj1 : j.val ≤ 2 * k.val then
      some (.inl ⟨j.val, by omega⟩)
    else if hj2 : j.val ≤ 2 * k.val + 3 then
      none
    else
      some (.inl ⟨j.val - 2, by omega⟩)
  | .inr (t, v) =>
    if ht : t.val < K then
      some (.inr (⟨t.val, ht⟩, v))
    else
      none

/-- Maps the 12 vertices of the attached leaf `T_6` tile into `Vert (K + 1)`. -/
def leafVert {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) (a : Fin 12) : Vert (K + 1) :=
  match a.val with
  | 0 => .inl ⟨2 * k.val, by omega⟩
  | 1 => let p := bridgePartner T k; .inr (p.1.castSucc, p.2)
  | 2 => .inl ⟨(2 * k.val + 4) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩
  | 3 => .inl ⟨2 * k.val + 3, by omega⟩
  | 4 => .inl ⟨2 * k.val + 2, by omega⟩
  | 5 => .inl ⟨2 * k.val + 1, by omega⟩
  | 6 => .inr (Fin.last K, 0)
  | 7 => .inr (Fin.last K, 1)
  | 8 => .inr (Fin.last K, 2)
  | 9 => .inr (Fin.last K, 3)
  | 10 => .inr (Fin.last K, 4)
  | _ => .inr (Fin.last K, 5)

/-- Left inverse of `leafVert T k` proving injectivity in 12 branches. -/
def leafIndex {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) : Vert (K + 1) → Option (Fin 12)
  | .inl j =>
    if j.val = 2 * k.val then some 0
    else if j.val = (2 * k.val + 4) % (2 * (K + 3)) then some 2
    else if j.val = 2 * k.val + 3 then some 3
    else if j.val = 2 * k.val + 2 then some 4
    else if j.val = 2 * k.val + 1 then some 5
    else none
  | .inr (t, v) =>
    let p := bridgePartner T k
    if t.val = p.1.val ∧ v = p.2 then some 1
    else if t.val = K then some ⟨6 + v.val, by omega⟩
    else none

theorem leafIndex_leafVert {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) (a : Fin 12) :
    leafIndex T k (leafVert T k a) = some a := by
  have hk := k.isLt
  have hmod_ne : (2 * k.val + 4) % (2 * (K + 3)) ≠ 2 * k.val ∧
      (2 * k.val + 4) % (2 * (K + 3)) ≠ 2 * k.val + 1 ∧
      (2 * k.val + 4) % (2 * (K + 3)) ≠ 2 * k.val + 2 ∧
      (2 * k.val + 4) % (2 * (K + 3)) ≠ 2 * k.val + 3 := by
    by_cases hlast : k.val + 1 = K + 2
    · have hm : (2 * k.val + 4) % (2 * (K + 3)) = 0 := by
        rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
      rw [hm]; omega
    · have hm : (2 * k.val + 4) % (2 * (K + 3)) = 2 * k.val + 4 := Nat.mod_eq_of_lt (by omega)
      rw [hm]; omega
  have hp := (bridgePartner T k).1.isLt
  fin_cases a <;> dsimp only [leafVert, leafIndex]
  · simp
  · simp [Fin.val_castSucc]
  · simp [hmod_ne.1]
  · simp [hmod_ne.2.2.2.symm]
  · simp [hmod_ne.2.2.1.symm]
  · simp [hmod_ne.2.1.symm]
  all_goals
    simp only [Fin.val_last]
    split_ifs with h
    · exfalso; omega
    · rfl

theorem leafVert_inj {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) :
    Function.Injective (leafVert T k) := by
  intro a b hab
  have h := congrArg (leafIndex T k) hab
  rw [leafIndex_leafVert, leafIndex_leafVert] at h
  exact Option.some.inj h

/-- Edges of the attached leaf `T_6` tile not already present in the parent graph (`(0, 1)`, `(2, 1)`). -/
def leafEdgeBool (a b : Fin 12) : Bool :=
  t6AdjBool a b &&
  !((a == 0 && b == 1) || (a == 1 && b == 0) ||
    (a == 2 && b == 1) || (a == 1 && b == 2))

def baseAdjBool (u v : Vert 1) : Bool :=
  let to12 : Vert 1 → Fin 12
    | .inl i => ⟨i.val, by omega⟩
    | .inr (_, j) => ⟨6 + j.val, by omega⟩
  t6AdjBool (to12 u) (to12 v)

def stepAdjBool {K : ℕ} (T : TileTree K) (adjT : Vert K → Vert K → Bool)
    (k : Fin (K + 2)) (u v : Vert (K + 1)) : Bool :=
  (match pullVert k u, pullVert k v with
   | some u', some v' => adjT u' v'
   | _, _ => false) ||
  ((List.finRange 12).any fun a =>
    (List.finRange 12).any fun b =>
      leafEdgeBool a b &&
      ((decide (u = leafVert T k a) && decide (v = leafVert T k b)) ||
       (decide (v = leafVert T k a) && decide (u = leafVert T k b))))

/-- Boolean adjacency of the realized graph of `T : TileTree K`. -/
def adjBool : {K : ℕ} → TileTree K → Vert K → Vert K → Bool
  | _, .base, u, v => baseAdjBool u v
  | _, .step T k, u, v => stepAdjBool T (adjBool T) k u v

theorem adjBool_symm : ∀ {K : ℕ} (T : TileTree K) (u v : Vert K),
    adjBool T u v = true → adjBool T v u = true
  | _, .base, u, v, h => by
    unfold adjBool baseAdjBool at h ⊢
    exact T6Graph.symm.symm _ _ h
  | K + 1, .step T k, u, v, h => by
    unfold adjBool stepAdjBool at h ⊢
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h ⊢
    rcases h with h1 | ⟨a, ha, b, hb, his, hpair⟩
    · left
      cases hu : pullVert k u with
      | none => simp [hu] at h1
      | some u' =>
        cases hv : pullVert k v with
        | none => simp [hu, hv] at h1
        | some v' =>
          simp only [hu, hv] at h1 ⊢
          exact adjBool_symm T u' v' h1
    · right
      refine ⟨a, ha, b, hb, his, ?_⟩
      tauto

theorem adjBool_loopless : ∀ {K : ℕ} (T : TileTree K) (u : Vert K),
    adjBool T u u ≠ true
  | _, .base, u, h => by
    unfold adjBool baseAdjBool at h
    exact T6Graph.loopless.irrefl _ h
  | K + 1, .step T k, u, h => by
    unfold adjBool stepAdjBool at h
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h1 | ⟨a, _, b, _, his, hpair⟩
    · cases hu : pullVert k u with
      | none => simp [hu] at h1
      | some u' =>
        simp only [hu] at h1
        exact adjBool_loopless T u' h1
    · have hne : a ≠ b := by
        have hcheck : ∀ a b : Fin 12, leafEdgeBool a b = true → a ≠ b := by decide +kernel
        exact hcheck a b his
      have hu_eq : leafVert T k a = leafVert T k b := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.symm.trans h2
      exact hne (leafVert_inj T k hu_eq)

/-- Realized simple graph of a `K`-tile `TileTree`. -/
def graph {K : ℕ} (T : TileTree K) : SimpleGraph (Vert K) where
  Adj u v := adjBool T u v = true
  symm := ⟨fun _ _ h => adjBool_symm T _ _ h⟩
  loopless := ⟨fun u h => adjBool_loopless T u h⟩

instance {K : ℕ} (T : TileTree K) : DecidableRel (graph T).Adj := fun u v =>
  inferInstanceAs (Decidable (adjBool T u v = true))

/-- Extendability predicate `S0` on the boundary ring of a `TileTree`. -/
def S0 {K : ℕ} (T : TileTree K) (κ : Fin (2 * (K + 2)) → Fin 4) : Prop :=
  ∃ c : Vert K → Fin 4,
    (∀ u v, (graph T).Adj u v → c u ≠ c v) ∧
    (∀ i : Fin (2 * (K + 2)), c (.inl i) = κ i)

private theorem pullVert_leafVert_none {K : ℕ} (T : TileTree K) (k : Fin (K + 2))
    (a : Fin 12) (ha : 3 ≤ a.val) : pullVert k (leafVert T k a) = none := by
  fin_cases a <;> simp only [leafVert, pullVert, Fin.val_last] at ha ⊢ <;>
    first | exfalso; omega | (split_ifs <;> first | rfl | omega)

private theorem pullVert_eq_some_inl_iff {K : ℕ} (k : Fin (K + 2)) (u : Vert (K + 1))
    (m : Fin (2 * (K + 2))) :
    pullVert k u = some (.inl m) ↔
      u = .inl (if m.val ≤ 2 * k.val then ⟨m.val, by omega⟩ else ⟨m.val + 2, by omega⟩) ∧
      m.val ≠ 2 * k.val + 1 := by
  constructor
  · intro h
    cases u with
    | inl j =>
      dsimp only [pullVert] at h
      by_cases h1 : j.val ≤ 2 * k.val
      · simp only [h1] at h
        have hm : m.val = j.val := congrArg Fin.val (Sum.inl.inj (Option.some.inj h)).symm
        have hle : m.val ≤ 2 * k.val := by omega
        refine ⟨congrArg Sum.inl (Fin.ext ?_), by omega⟩
        simp only [hle, ↓reduceIte]; exact hm.symm
      · simp only [h1] at h
        by_cases h2 : j.val ≤ 2 * k.val + 3
        · simp only [h2] at h; cases h
        · simp only [h2] at h
          have hm : m.val = j.val - 2 := congrArg Fin.val (Sum.inl.inj (Option.some.inj h)).symm
          have hnot : ¬ m.val ≤ 2 * k.val := by omega
          refine ⟨congrArg Sum.inl (Fin.ext ?_), by omega⟩
          simp only [hnot, ↓reduceIte]; omega
    | inr p =>
      dsimp only [pullVert] at h
      by_cases ht : p.1.val < K
      · simp only [ht] at h; cases h
      · simp only [ht] at h; cases h
  · rintro ⟨rfl, hne⟩
    dsimp only [pullVert]
    by_cases hle : m.val ≤ 2 * k.val
    · simp only [ite_eq_left hle, Fin.val_mk, dite_eq_left hle]
    · have hnot1 : ¬ m.val + 2 ≤ 2 * k.val := by omega
      have hnot2 : ¬ m.val + 2 ≤ 2 * k.val + 3 := by omega
      simp only [ite_eq_right hle, Fin.val_mk, dite_eq_right hnot1, dite_eq_right hnot2]
      apply congrArg some; apply congrArg Sum.inl; apply Fin.ext; simp

private theorem pullVert_eq_some_inr_iff {K : ℕ} (k : Fin (K + 2)) (u : Vert (K + 1))
    (p : Fin K × Fin 6) :
    pullVert k u = some (.inr p) ↔ u = .inr (p.1.castSucc, p.2) := by
  constructor
  · intro h
    cases u with
    | inl j =>
      dsimp only [pullVert] at h
      by_cases h1 : j.val ≤ 2 * k.val
      · simp only [h1] at h; cases h
      · simp only [h1] at h
        by_cases h2 : j.val ≤ 2 * k.val + 3
        · simp only [h2] at h; cases h
        · simp only [h2] at h; cases h
    | inr q =>
      dsimp only [pullVert] at h
      by_cases ht : q.1.val < K
      · simp only [ht] at h
        have hq := Sum.inr.inj (Option.some.inj h)
        apply congrArg Sum.inr; ext
        · exact congrArg (fun x => x.1.val) hq
        · exact congrArg (fun x => x.2.val) hq
      · simp only [ht] at h; cases h
  · rintro rfl
    simp [pullVert, p.1.isLt]

private theorem pullVert_hubA {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) :
    pullVert k (leafVert T k 0) = some (.inl (hubA K k)) := by
  simp [leafVert, pullVert, hubA]

private theorem pullVert_hubB {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) :
    pullVert k (leafVert T k 2) = some (.inl (hubB K k)) := by
  have hk := k.isLt
  simp only [leafVert, pullVert, hubB]
  by_cases hlast : k.val + 1 = K + 2
  · have hmod1 : (2 * k.val + 4) % (2 * (K + 3)) = 0 := by
      rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
    have hmod2 : (2 * k.val + 2) % (2 * (K + 2)) = 0 := by
      rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self]
    simp [hmod1, hmod2]
  · have hmod1 : (2 * k.val + 4) % (2 * (K + 3)) = 2 * k.val + 4 := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
    have hnot1 : ¬ 2 * k.val + 4 ≤ 2 * k.val := by omega
    have hnot2 : ¬ 2 * k.val + 4 ≤ 2 * k.val + 3 := by omega
    simp [hmod1, hmod2, hnot1, hnot2]

private theorem pullVert_bridge1 {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) :
    pullVert k (leafVert T k 1) = some (.inr (bridgePartner T k)) := by
  simp [leafVert, pullVert, (bridgePartner T k).1.isLt]

private theorem leafVert_ne_bridgeMid_of_lt {K : ℕ} (T : TileTree K) {k : Fin (K + 2)}
    {j : Fin (K + 3)} (hne1 : j.val ≠ k.val) (hne2 : j.val ≠ k.val + 1)
    {a : Fin 12} (ha : 3 ≤ a.val) :
    leafVert T k a ≠ .inl (bridgeMid (K + 1) j) := by
  intro heq
  fin_cases a <;> dsimp only at ha heq <;> try (exfalso; omega)
  · simp [leafVert, bridgeMid] at heq; omega
  · simp [leafVert, bridgeMid] at heq; omega
  · simp [leafVert, bridgeMid] at heq; omega
  all_goals simp [leafVert] at heq

private theorem leafVert_lt3_ne_bridgeMid {K : ℕ} (T : TileTree K) {k : Fin (K + 2)}
    {j : Fin (K + 3)} {a : Fin 12} (ha : a.val < 3) :
    leafVert T k a ≠ .inl (bridgeMid (K + 1) j) := by
  have hk := k.isLt
  have hmod_cases : (2 * k.val + 4) % (2 * (K + 3)) = 2 * k.val + 4 ∨
      (2 * k.val + 4) % (2 * (K + 3)) = 0 := by
    by_cases hlast : k.val + 1 = K + 2
    · right; rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
    · left; rw [Nat.mod_eq_of_lt (by omega)]
  intro heq
  fin_cases a <;> dsimp only at ha heq <;> try (exfalso; omega)
  · simp [leafVert, bridgeMid] at heq; omega
  · simp [leafVert] at heq
  · simp [leafVert, bridgeMid] at heq
    rcases hmod_cases with hm | hm <;> rw [hm] at heq <;> omega

/-- Inductive structural invariants on `TileTree.graph T`:
1. `bridge_neighbors`: outer bridge midpoint `bridgeMid K j` is adjacent ONLY to `hubA K j`,
   `hubB K j`, and `bridgePartner T j`.
2. `hub_bridge_adj`: both flanking hubs `hubA K j` and `hubB K j` are adjacent to `bridgePartner T j`. -/
theorem graph_bridge_invariants : ∀ {K : ℕ} (T : TileTree K) (j : Fin (K + 2)),
    (∀ u : Vert K, (graph T).Adj (.inl (bridgeMid K j)) u ↔
      u = .inl (hubA K j) ∨ u = .inl (hubB K j) ∨ u = .inr (bridgePartner T j)) ∧
    ((graph T).Adj (.inl (hubA K j)) (.inr (bridgePartner T j)) ∧
     (graph T).Adj (.inl (hubB K j)) (.inr (bridgePartner T j)))
  | _, .base, j => by
    have hbase1 : ∀ (j : Fin 3) (i : Fin 6),
        (graph .base).Adj (.inl (bridgeMid 1 j)) (.inl i) ↔
          (.inl i : Vert 1) = .inl (hubA 1 j) ∨ (.inl i : Vert 1) = .inl (hubB 1 j) := by
      decide +kernel
    have hbase2 : ∀ (j : Fin 3) (t : Fin 1) (v : Fin 6),
        (graph .base).Adj (.inl (bridgeMid 1 j)) (.inr (t, v)) ↔
          (t, v) = bridgePartner .base j := by
      decide +kernel
    have hbase3 : ∀ j : Fin 3,
        (graph .base).Adj (.inl (hubA 1 j)) (.inr (bridgePartner .base j)) ∧
        (graph .base).Adj (.inl (hubB 1 j)) (.inr (bridgePartner .base j)) := by
      decide +kernel
    constructor
    · intro u
      cases u with
      | inl i => rw [hbase1 j i]; simp
      | inr p => rcases p with ⟨t, v⟩; rw [hbase2 j t v]; simp
    · exact hbase3 j
  | K + 1, .step T k, j => by
    have IH := graph_bridge_invariants T
    have hleaf_iff : ∀ u v : Vert (K + 1),
        (graph (.step T k)).Adj u v ↔
          (match pullVert k u, pullVert k v with
           | some u', some v' => (graph T).Adj u' v'
           | _, _ => false) = true ∨
          (∃ a b : Fin 12, leafEdgeBool a b = true ∧
            ((u = leafVert T k a ∧ v = leafVert T k b) ∨
             (v = leafVert T k a ∧ u = leafVert T k b))) := by
      intro u v
      change adjBool (.step T k) u v = true ↔ _
      unfold adjBool stepAdjBool
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.mem_finRange, true_and]
      rfl
    by_cases hj_lt : j.val < k.val
    · have hjK : j.val < K + 2 := by omega
      let j' : Fin (K + 2) := ⟨j.val, hjK⟩
      have hj'v : j'.val = j.val := rfl
      have hbp : bridgePartner (.step T k) j =
          ((bridgePartner T j').1.castSucc, (bridgePartner T j').2) := by
        simp [bridgePartner, hj_lt, j']
      have hpull_mid : pullVert k (.inl (bridgeMid (K + 1) j)) = some (.inl (bridgeMid K j')) := by
        rw [pullVert_eq_some_inl_iff]
        refine ⟨congrArg Sum.inl (Fin.ext ?_), by simp [bridgeMid, hj'v]; omega⟩
        have hle : (bridgeMid K j').val ≤ 2 * k.val := by simp [bridgeMid, hj'v]; omega
        simp only [hle, ↓reduceIte]; simp [bridgeMid, hj'v]
      have hpull_A : pullVert k (.inl (hubA (K + 1) j)) = some (.inl (hubA K j')) := by
        rw [pullVert_eq_some_inl_iff]
        refine ⟨congrArg Sum.inl (Fin.ext ?_), by simp [hubA, hj'v]; omega⟩
        have hle : (hubA K j').val ≤ 2 * k.val := by simp [hubA, hj'v]; omega
        simp only [hle, ↓reduceIte]; simp [hubA, hj'v]
      have hpull_B : pullVert k (.inl (hubB (K + 1) j)) = some (.inl (hubB K j')) := by
        have hk := k.isLt
        have hmod1 : (2 * j.val + 2) % (2 * (K + 3)) = 2 * j.val + 2 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (2 * j'.val + 2) % (2 * (K + 2)) = 2 * j.val + 2 := by
          rw [hj'v]; exact Nat.mod_eq_of_lt (by omega)
        rw [pullVert_eq_some_inl_iff]
        refine ⟨congrArg Sum.inl (Fin.ext ?_), by simp [hubB, hmod2]; omega⟩
        have hle : (hubB K j').val ≤ 2 * k.val := by simp [hubB, hmod2]; omega
        simp only [hle, ↓reduceIte]; simp [hubB, hmod1, hmod2]
      have hpull_bp : pullVert k (.inr (bridgePartner (.step T k) j)) =
          some (.inr (bridgePartner T j')) := by
        rw [hbp, pullVert_eq_some_inr_iff]
      constructor
      · intro u
        rw [hleaf_iff]
        constructor
        · rintro (h_old | ⟨a, b, hab, hpair⟩)
          · cases hu : pullVert k u with
            | none => simp [hpull_mid, hu] at h_old
            | some u' =>
              simp only [hpull_mid, hu] at h_old
              rcases ((IH j').1 u').mp h_old with rfl | rfl | rfl
              · left
                rw [pullVert_eq_some_inl_iff] at hu
                rw [hu.1]; apply congrArg Sum.inl; apply Fin.ext
                have hle : (hubA K j').val ≤ 2 * k.val := by simp [hubA, hj'v]; omega
                simp only [hle, ↓reduceIte]; simp [hubA, hj'v]
              · right; left
                have hk := k.isLt
                have hmod1 : (2 * j.val + 2) % (2 * (K + 3)) = 2 * j.val + 2 := Nat.mod_eq_of_lt (by omega)
                have hmod2 : (2 * j'.val + 2) % (2 * (K + 2)) = 2 * j.val + 2 := by
                  rw [hj'v]; exact Nat.mod_eq_of_lt (by omega)
                rw [pullVert_eq_some_inl_iff] at hu
                rw [hu.1]; apply congrArg Sum.inl; apply Fin.ext
                have hle : (hubB K j').val ≤ 2 * k.val := by simp [hubB, hmod2]; omega
                simp only [hle, ↓reduceIte]; simp [hubB, hmod1, hmod2]
              · right; right
                rw [pullVert_eq_some_inr_iff] at hu
                rw [hu, hbp]
          · exfalso
            rcases hpair with ⟨hm, _⟩ | ⟨_, hm⟩
            · by_cases ha3 : 3 ≤ a.val
              · exact leafVert_ne_bridgeMid_of_lt T (by omega) (by omega) ha3 hm.symm
              · exact leafVert_lt3_ne_bridgeMid T (by omega) hm.symm
            · by_cases hb3 : 3 ≤ b.val
              · exact leafVert_ne_bridgeMid_of_lt T (by omega) (by omega) hb3 hm.symm
              · exact leafVert_lt3_ne_bridgeMid T (by omega) hm.symm
        · intro hu; left
          rcases hu with rfl | rfl | rfl
          · rw [hpull_mid, hpull_A]; exact ((IH j').1 (.inl (hubA K j'))).mpr (Or.inl rfl)
          · rw [hpull_mid, hpull_B]; exact ((IH j').1 (.inl (hubB K j'))).mpr (Or.inr (Or.inl rfl))
          · rw [hpull_mid, hpull_bp]; exact ((IH j').1 (.inr (bridgePartner T j'))).mpr (Or.inr (Or.inr rfl))
      · constructor
        · rw [hleaf_iff]; left; rw [hpull_A, hpull_bp]; exact (IH j').2.1
        · rw [hleaf_iff]; left; rw [hpull_B, hpull_bp]; exact (IH j').2.2
    · by_cases hj_eq : j.val = k.val
      · have hbp : bridgePartner (.step T k) j = (Fin.last K, 5) := by
          simp [bridgePartner, hj_eq]
        have hmid : .inl (bridgeMid (K + 1) j) = leafVert T k 5 := by
          apply congrArg Sum.inl; apply Fin.ext; simp [bridgeMid, hj_eq]
        have hA : .inl (hubA (K + 1) j) = leafVert T k 0 := by
          apply congrArg Sum.inl; apply Fin.ext; simp [hubA, hj_eq]
        have hB : .inl (hubB (K + 1) j) = leafVert T k 4 := by
          apply congrArg Sum.inl; apply Fin.ext
          have hk := k.isLt
          have hmod : (2 * j.val + 2) % (2 * (K + 1 + 2)) = 2 * k.val + 2 := by
            rw [hj_eq]; exact Nat.mod_eq_of_lt (by omega)
          simp [hubB, hmod]
        have hW : .inr (bridgePartner (.step T k) j) = leafVert T k 11 := by
          rw [hbp]; simp [leafVert]
        have h5nbrs : ∀ x : Fin 12, leafEdgeBool 5 x = true ↔ x = 0 ∨ x = 4 ∨ x = 11 := by
          decide +kernel
        have h5nbrs' : ∀ x : Fin 12, leafEdgeBool x 5 = true ↔ x = 0 ∨ x = 4 ∨ x = 11 := by
          decide +kernel
        constructor
        · intro u
          rw [hleaf_iff, hmid]
          have hpull5 : pullVert k (leafVert T k 5) = none := pullVert_leafVert_none T k 5 (by omega)
          rw [hpull5]
          constructor
          · rintro (h_old | ⟨a, b, hab, hpair⟩)
            · cases pullVert k u <;> simp at h_old
            · rcases hpair with ⟨ha5, rfl⟩ | ⟨rfl, hb5⟩
              · have ha : a = 5 := leafVert_inj T k ha5.symm
                subst ha
                rcases (h5nbrs b).mp hab with rfl | rfl | rfl
                · left; exact hA.symm
                · right; left; exact hB.symm
                · right; right; exact hW.symm
              · have hb : b = 5 := leafVert_inj T k hb5.symm
                subst hb
                rcases (h5nbrs' a).mp hab with rfl | rfl | rfl
                · left; exact hA.symm
                · right; left; exact hB.symm
                · right; right; exact hW.symm
          · intro hu; right
            rcases hu with rfl | rfl | rfl
            · exact ⟨5, 0, by decide +kernel, Or.inl ⟨rfl, hA⟩⟩
            · exact ⟨5, 4, by decide +kernel, Or.inl ⟨rfl, hB⟩⟩
            · exact ⟨5, 11, by decide +kernel, Or.inl ⟨rfl, hW⟩⟩
        · constructor
          · rw [hleaf_iff]; right; exact ⟨0, 11, by decide +kernel, Or.inl ⟨hA, hW⟩⟩
          · rw [hleaf_iff]; right; exact ⟨4, 11, by decide +kernel, Or.inl ⟨hB, hW⟩⟩
      · by_cases hj_eq1 : j.val = k.val + 1
        · have hbp : bridgePartner (.step T k) j = (Fin.last K, 4) := by
            simp [bridgePartner, hj_eq1]
          have hmid : .inl (bridgeMid (K + 1) j) = leafVert T k 3 := by
            apply congrArg Sum.inl; apply Fin.ext; simp [bridgeMid, hj_eq1]; omega
          have hA : .inl (hubA (K + 1) j) = leafVert T k 4 := by
            apply congrArg Sum.inl; apply Fin.ext; simp [hubA, hj_eq1]; omega
          have hB : .inl (hubB (K + 1) j) = leafVert T k 2 := by
            apply congrArg Sum.inl; apply Fin.ext
            simp [hubB, hj_eq1, show 2 * (k.val + 1) + 2 = 2 * k.val + 4 by omega]
          have hW : .inr (bridgePartner (.step T k) j) = leafVert T k 10 := by
            rw [hbp]; simp [leafVert]
          have h3nbrs : ∀ x : Fin 12, leafEdgeBool 3 x = true ↔ x = 2 ∨ x = 4 ∨ x = 10 := by
            decide +kernel
          have h3nbrs' : ∀ x : Fin 12, leafEdgeBool x 3 = true ↔ x = 2 ∨ x = 4 ∨ x = 10 := by
            decide +kernel
          constructor
          · intro u
            rw [hleaf_iff, hmid]
            have hpull3 : pullVert k (leafVert T k 3) = none := pullVert_leafVert_none T k 3 (by omega)
            rw [hpull3]
            constructor
            · rintro (h_old | ⟨a, b, hab, hpair⟩)
              · cases pullVert k u <;> simp at h_old
              · rcases hpair with ⟨ha3, rfl⟩ | ⟨rfl, hb3⟩
                · have ha : a = 3 := leafVert_inj T k ha3.symm
                  subst ha
                  rcases (h3nbrs b).mp hab with rfl | rfl | rfl
                  · right; left; exact hB.symm
                  · left; exact hA.symm
                  · right; right; exact hW.symm
                · have hb : b = 3 := leafVert_inj T k hb3.symm
                  subst hb
                  rcases (h3nbrs' a).mp hab with rfl | rfl | rfl
                  · right; left; exact hB.symm
                  · left; exact hA.symm
                  · right; right; exact hW.symm
            · intro hu; right
              rcases hu with rfl | rfl | rfl
              · exact ⟨3, 4, by decide +kernel, Or.inl ⟨rfl, hA⟩⟩
              · exact ⟨3, 2, by decide +kernel, Or.inl ⟨rfl, hB⟩⟩
              · exact ⟨3, 10, by decide +kernel, Or.inl ⟨rfl, hW⟩⟩
          · constructor
            · rw [hleaf_iff]; right; exact ⟨4, 10, by decide +kernel, Or.inl ⟨hA, hW⟩⟩
            · rw [hleaf_iff]; right; exact ⟨2, 10, by decide +kernel, Or.inl ⟨hB, hW⟩⟩
        · have hj_gt : k.val + 1 < j.val := by omega
          have hj_lt_K3 := j.isLt
          let j' : Fin (K + 2) := ⟨j.val - 1, by omega⟩
          have hj'v : j'.val = j.val - 1 := rfl
          have hbp : bridgePartner (.step T k) j =
              ((bridgePartner T j').1.castSucc, (bridgePartner T j').2) := by
            simp [bridgePartner, hj_lt, hj_eq, hj_eq1, j']
          have hpull_mid : pullVert k (.inl (bridgeMid (K + 1) j)) = some (.inl (bridgeMid K j')) := by
            rw [pullVert_eq_some_inl_iff]
            refine ⟨congrArg Sum.inl (Fin.ext ?_), by simp [bridgeMid, hj'v]; omega⟩
            have hnot : ¬ (bridgeMid K j').val ≤ 2 * k.val := by simp [bridgeMid, hj'v]; omega
            simp only [hnot, ↓reduceIte]; simp [bridgeMid, hj'v]; omega
          have hpull_A : pullVert k (.inl (hubA (K + 1) j)) = some (.inl (hubA K j')) := by
            rw [pullVert_eq_some_inl_iff]
            refine ⟨congrArg Sum.inl (Fin.ext ?_), by simp [hubA, hj'v]; omega⟩
            have hnot : ¬ (hubA K j').val ≤ 2 * k.val := by simp [hubA, hj'v]; omega
            simp only [hnot, ↓reduceIte]; simp [hubA, hj'v]; omega
          have hpull_B : pullVert k (.inl (hubB (K + 1) j)) = some (.inl (hubB K j')) := by
            rw [pullVert_eq_some_inl_iff]
            by_cases hlast : j.val + 1 = K + 3
            · have hm1 : (2 * j.val + 2) % (2 * (K + 3)) = 0 := by
                rw [show 2 * j.val + 2 = 2 * (K + 3) by omega, Nat.mod_self]
              have hm2 : (2 * j'.val + 2) % (2 * (K + 2)) = 0 := by
                rw [show 2 * j'.val + 2 = 2 * (K + 2) by rw [hj'v]; omega, Nat.mod_self]
              refine ⟨congrArg Sum.inl (Fin.ext ?_), by simp [hubB, hm2]⟩
              have hle : (hubB K j').val ≤ 2 * k.val := by simp [hubB, hm2]
              simp only [hle, ↓reduceIte]; simp [hubB, hm1, hm2]
            · have hm1 : (2 * j.val + 2) % (2 * (K + 3)) = 2 * j.val + 2 := Nat.mod_eq_of_lt (by omega)
              have hm2 : (2 * j'.val + 2) % (2 * (K + 2)) = 2 * j'.val + 2 := by
                rw [hj'v]; exact Nat.mod_eq_of_lt (by omega)
              refine ⟨congrArg Sum.inl (Fin.ext ?_), by simp only [hubB]; rw [hm2, hj'v]; omega⟩
              have hnot : ¬ (hubB K j').val ≤ 2 * k.val := by
                simp only [hubB]; rw [hm2, hj'v]; omega
              simp only [hnot, ↓reduceIte]; simp only [hubB]; rw [hm1, hm2, hj'v]; omega
          have hpull_bp : pullVert k (.inr (bridgePartner (.step T k) j)) =
              some (.inr (bridgePartner T j')) := by
            rw [hbp, pullVert_eq_some_inr_iff]
          constructor
          · intro u
            rw [hleaf_iff]
            constructor
            · rintro (h_old | ⟨a, b, hab, hpair⟩)
              · cases hu : pullVert k u with
                | none => simp [hpull_mid, hu] at h_old
                | some u' =>
                  simp only [hpull_mid, hu] at h_old
                  rcases ((IH j').1 u').mp h_old with rfl | rfl | rfl
                  · left
                    rw [pullVert_eq_some_inl_iff] at hu
                    rw [hu.1]; apply congrArg Sum.inl; apply Fin.ext
                    have hnot : ¬ (hubA K j').val ≤ 2 * k.val := by simp [hubA, hj'v]; omega
                    simp only [hnot, ↓reduceIte]; simp [hubA, hj'v]; omega
                  · right; left
                    rw [pullVert_eq_some_inl_iff] at hu
                    rw [hu.1]; apply congrArg Sum.inl; apply Fin.ext
                    by_cases hlast : j.val + 1 = K + 3
                    · have hm1 : (2 * j.val + 2) % (2 * (K + 3)) = 0 := by
                        rw [show 2 * j.val + 2 = 2 * (K + 3) by omega, Nat.mod_self]
                      have hm2 : (2 * j'.val + 2) % (2 * (K + 2)) = 0 := by
                        rw [show 2 * j'.val + 2 = 2 * (K + 2) by rw [hj'v]; omega, Nat.mod_self]
                      have hle : (hubB K j').val ≤ 2 * k.val := by simp [hubB, hm2]
                      simp only [hle, ↓reduceIte]; simp [hubB, hm1, hm2]
                    · have hm1 : (2 * j.val + 2) % (2 * (K + 3)) = 2 * j.val + 2 := Nat.mod_eq_of_lt (by omega)
                      have hm2 : (2 * j'.val + 2) % (2 * (K + 2)) = 2 * j'.val + 2 := by
                        rw [hj'v]; exact Nat.mod_eq_of_lt (by omega)
                      have hnot : ¬ (hubB K j').val ≤ 2 * k.val := by
                        simp only [hubB]; rw [hm2, hj'v]; omega
                      simp only [hnot, ↓reduceIte]; simp only [hubB]; rw [hm1, hm2, hj'v]; omega
                  · right; right
                    rw [pullVert_eq_some_inr_iff] at hu
                    rw [hu, hbp]
              · exfalso
                rcases hpair with ⟨hm, _⟩ | ⟨_, hm⟩
                · by_cases ha3 : 3 ≤ a.val
                  · exact leafVert_ne_bridgeMid_of_lt T (by omega) (by omega) ha3 hm.symm
                  · exact leafVert_lt3_ne_bridgeMid T (by omega) hm.symm
                · by_cases hb3 : 3 ≤ b.val
                  · exact leafVert_ne_bridgeMid_of_lt T (by omega) (by omega) hb3 hm.symm
                  · exact leafVert_lt3_ne_bridgeMid T (by omega) hm.symm
            · intro hu; left
              rcases hu with rfl | rfl | rfl
              · rw [hpull_mid, hpull_A]; exact ((IH j').1 (.inl (hubA K j'))).mpr (Or.inl rfl)
              · rw [hpull_mid, hpull_B]; exact ((IH j').1 (.inl (hubB K j'))).mpr (Or.inr (Or.inl rfl))
              · rw [hpull_mid, hpull_bp]; exact ((IH j').1 (.inr (bridgePartner T j'))).mpr (Or.inr (Or.inr rfl))
          · constructor
            · rw [hleaf_iff]; left; rw [hpull_A, hpull_bp]; exact (IH j').2.1
            · rw [hleaf_iff]; left; rw [hpull_B, hpull_bp]; exact (IH j').2.2

/-- Embeds vertices of `T : TileTree K` into `.step T k` (`bridgeMid K k ↦ leafVert T k 9`). -/
def embedPrev {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) : Vert K → Vert (K + 1)
  | .inl i =>
    if i.val ≤ 2 * k.val then .inl ⟨i.val, by omega⟩
    else if i.val = 2 * k.val + 1 then leafVert T k 9
    else .inl ⟨i.val + 2, by omega⟩
  | .inr (t, v) => .inr (t.castSucc, v)

private theorem pullVert_embedPrev_ne {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) (x : Vert K)
    (hx : x ≠ .inl (bridgeMid K k)) : pullVert k (embedPrev T k x) = some x := by
  cases x with
  | inl i =>
    have hne : i.val ≠ 2 * k.val + 1 := fun h => hx (congrArg Sum.inl (Fin.ext h))
    dsimp only [embedPrev, pullVert]
    by_cases h1 : i.val ≤ 2 * k.val
    · simp only [ite_eq_left h1, dite_eq_left h1]
    · have hn1 : ¬ i.val + 2 ≤ 2 * k.val := by omega
      have hn2 : ¬ i.val + 2 ≤ 2 * k.val + 3 := by omega
      simp only [ite_eq_right h1, ite_eq_right hne, dite_eq_right hn1, dite_eq_right hn2]
      apply congrArg some; apply congrArg Sum.inl; apply Fin.ext; simp
  | inr p =>
    simp [embedPrev, pullVert, p.1.isLt]

private theorem pullVert_eq_some_iff {K : ℕ} (T : TileTree K) (k : Fin (K + 2))
    (w : Vert (K + 1)) (u' : Vert K) :
    pullVert k w = some u' ↔ u' ≠ .inl (bridgeMid K k) ∧ w = embedPrev T k u' := by
  constructor
  · intro h
    cases u' with
    | inl m =>
      rw [pullVert_eq_some_inl_iff] at h
      refine ⟨fun heq => h.2 (congrArg Fin.val (Sum.inl.inj heq)), ?_⟩
      rw [h.1]
      dsimp only [embedPrev]
      by_cases hle : m.val ≤ 2 * k.val
      · simp only [ite_eq_left hle]
      · simp only [ite_eq_right hle, ite_eq_right h.2]
    | inr q =>
      rw [pullVert_eq_some_inr_iff] at h
      exact ⟨by simp, h⟩
  · rintro ⟨hne, rfl⟩
    exact pullVert_embedPrev_ne T k u' hne

private theorem embedPrev_inj {K : ℕ} (T : TileTree K) (k : Fin (K + 2)) :
    Function.Injective (embedPrev T k) := by
  intro x y hxy
  have hbm : embedPrev T k (.inl (bridgeMid K k)) = .inr (Fin.last K, 3) := by
    simp [embedPrev, bridgeMid, leafVert]
  by_cases hx : x = .inl (bridgeMid K k)
  · subst hx
    rw [hbm] at hxy
    cases y with
    | inl j =>
      by_cases hj : j.val = 2 * k.val + 1
      · exact congrArg Sum.inl (Fin.ext (by simp [bridgeMid, hj]))
      · dsimp only [embedPrev] at hxy
        by_cases h1 : j.val ≤ 2 * k.val
        · rw [ite_eq_left h1] at hxy; cases hxy
        · rw [ite_eq_right h1, ite_eq_right hj] at hxy; cases hxy
    | inr p =>
      dsimp only [embedPrev] at hxy
      have hval : (Fin.last K).val = (p.1.castSucc).val :=
        congrArg (fun z => z.1.val) (Sum.inr.inj hxy)
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      exact absurd hval.symm (Nat.ne_of_lt p.1.isLt)
  · by_cases hy : y = .inl (bridgeMid K k)
    · subst hy
      rw [hbm] at hxy
      cases x with
      | inl i =>
        have hi : i.val ≠ 2 * k.val + 1 := fun h => hx (congrArg Sum.inl (Fin.ext h))
        dsimp only [embedPrev] at hxy
        by_cases h1 : i.val ≤ 2 * k.val
        · rw [ite_eq_left h1] at hxy; cases hxy
        · rw [ite_eq_right h1, ite_eq_right hi] at hxy; cases hxy
      | inr p =>
        dsimp only [embedPrev] at hxy
        have hval : (p.1.castSucc).val = (Fin.last K).val :=
          congrArg (fun z => z.1.val) (Sum.inr.inj hxy)
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        exact absurd hval (Nat.ne_of_lt p.1.isLt)
    · have hp := congrArg (pullVert k) hxy
      rw [pullVert_embedPrev_ne T k x hx, pullVert_embedPrev_ne T k y hy] at hp
      exact Option.some.inj hp

private theorem leafEdgeBool_symm :
    ∀ a b : Fin 12, leafEdgeBool a b = true → leafEdgeBool b a = true := by
  decide +kernel

private theorem leafEdgeBool_1 :
    ∀ b : Fin 12, leafEdgeBool 1 b = true ↔ b = 9 := by
  decide +kernel

private theorem leafEdgeBool_ge6 :
    ∀ a b : Fin 12, 6 ≤ a.val → leafEdgeBool a b = t6AdjBool a b := by
  decide +kernel

/-- **Every Interior Vertex in `TileTree.graph T` Has Degree `5`**:
Every `T : TileTree K` (`K ≥ 1` tiles) has `6K` interior vertices, each of exact degree `5`. -/
theorem interior_degree_five : ∀ {K : ℕ} (T : TileTree K) (p : Fin K × Fin 6),
    (graph T).degree (.inr p) = 5
  | _, .base, p => by
    let to12 : Vert 1 → Fin 12
      | .inl i => ⟨i.val, by omega⟩
      | .inr (_, j) => ⟨6 + j.val, by omega⟩
    let of12 : Fin 12 → Vert 1 := fun x =>
      if h : x.val < 6 then .inl ⟨x.val, h⟩ else .inr (0, ⟨x.val - 6, by omega⟩)
    have hinv : ∀ u : Vert 1, of12 (to12 u) = u := by
      intro u
      cases u with
      | inl i => simp [to12, of12, i.isLt]
      | inr q =>
        rcases q with ⟨t, j⟩
        have ht : t = 0 := Fin.ext (by omega)
        subst ht
        simp [to12, of12]
    have hinj : Function.Injective to12 := fun u v h => by
      have := congrArg of12 h
      rwa [hinv u, hinv v] at this
    have hadj : ∀ u v : Vert 1, (graph .base).Adj u v ↔ T6Graph.Adj (to12 u) (to12 v) :=
      fun _ _ => Iff.rfl
    have hbij : ((graph .base).neighborFinset (.inr p)).card =
        (T6Graph.neighborFinset (to12 (.inr p))).card := by
      refine Finset.card_bij (fun u _ => to12 u) ?_ (fun u _ v _ h => hinj h) ?_
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact (hadj (.inr p) u).mp hu
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        refine ⟨of12 w, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset, hadj]
          have hro : to12 (of12 w) = w := by
            dsimp only [of12]
            split_ifs with hlt
            · apply Fin.ext; rfl
            · apply Fin.ext; dsimp only [to12]; omega
          rwa [hro]
        · dsimp only [of12]
          split_ifs
          · apply Fin.ext; rfl
          · apply Fin.ext; dsimp only [to12]; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
      SimpleGraph.card_neighborFinset_eq_degree]
    change T6Graph.degree ⟨6 + p.2.val, by omega⟩ = 5
    exact t6_interior_deg _ (by simp)
  | K + 1, .step T k, ⟨t, v⟩ => by
    by_cases ht : t.val = K
    · let a₀ : Fin 12 := ⟨6 + v.val, by omega⟩
      have ha₀_val : a₀.val = 6 + v.val := rfl
      have ha₀_ge3 : 3 ≤ a₀.val := by rw [ha₀_val]; omega
      have ha₀_ge6 : 6 ≤ a₀.val := by rw [ha₀_val]; omega
      have ha₀_eq : leafVert T k a₀ = .inr (t, v) := by
        have ht_last : t = Fin.last K := Fin.ext ht
        fin_cases v <;> simp [a₀, leafVert, ht_last]
      have hbij : (T6Graph.neighborFinset a₀).card =
          ((graph (.step T k)).neighborFinset (.inr (t, v))).card := by
        refine Finset.card_bij (fun b _ => leafVert T k b) ?_ (fun b₁ _ b₂ _ h => leafVert_inj T k h) ?_
        · intro b hb
          rw [SimpleGraph.mem_neighborFinset] at hb ⊢
          rw [← ha₀_eq]
          change adjBool (.step T k) (leafVert T k a₀) (leafVert T k b) = true
          unfold adjBool stepAdjBool
          rw [Bool.or_eq_true]; right
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            List.mem_finRange, true_and]
          refine ⟨a₀, b, ?_, Or.inl ⟨rfl, rfl⟩⟩
          rw [leafEdgeBool_ge6 a₀ b ha₀_ge6]
          exact hb
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset, ← ha₀_eq] at hw
          change adjBool (.step T k) (leafVert T k a₀) w = true at hw
          unfold adjBool stepAdjBool at hw
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            List.mem_finRange, true_and] at hw
          rcases hw with h_old | ⟨a, b, hab, hpair⟩
          · rw [pullVert_leafVert_none T k a₀ ha₀_ge3] at h_old
            cases pullVert k w <;> cases h_old
          · rcases hpair with ⟨ha, hb⟩ | ⟨hw_eq, hb⟩
            · have ha' : a₀ = a := leafVert_inj T k ha
              subst ha'
              refine ⟨b, ?_, hb.symm⟩
              rw [SimpleGraph.mem_neighborFinset]
              change t6AdjBool a₀ b = true
              rwa [← leafEdgeBool_ge6 a₀ b ha₀_ge6]
            · have hb' : a₀ = b := leafVert_inj T k hb
              subst hb'
              refine ⟨a, ?_, hw_eq.symm⟩
              rw [SimpleGraph.mem_neighborFinset]
              change t6AdjBool a₀ a = true
              rw [← leafEdgeBool_ge6 a₀ a ha₀_ge6]
              exact leafEdgeBool_symm a a₀ hab
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hbij,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact t6_interior_deg a₀ ha₀_ge6
    · have ht_lt : t.val < K := by omega
      let p' : Fin K × Fin 6 := (⟨t.val, ht_lt⟩, v)
      have hp_eq : embedPrev T k (.inr p') = .inr (t, v) := by
        simp [embedPrev, p', Fin.castSucc]
      have hpull_p : pullVert k (.inr (t, v)) = some (.inr p') := by
        rw [pullVert_eq_some_inr_iff]; simp [p', Fin.castSucc]
      have hbij : ((graph T).neighborFinset (.inr p')).card =
          ((graph (.step T k)).neighborFinset (.inr (t, v))).card := by
        refine Finset.card_bij (fun u' _ => embedPrev T k u') ?_
          (fun u₁ _ u₂ _ h => embedPrev_inj T k h) ?_
        · intro u' hu'
          rw [SimpleGraph.mem_neighborFinset] at hu' ⊢
          by_cases hu_mid : u' = .inl (bridgeMid K k)
          · subst hu_mid
            have hbp : p' = bridgePartner T k := by
              have hinv := (graph_bridge_invariants T k).1 (.inr p') |>.mp hu'.symm
              rcases hinv with h | h | h <;> simp at h
              exact h
            have h1 : leafVert T k 1 = .inr (t, v) := by
              dsimp only [leafVert]
              rw [← hbp]
              simp [p', Fin.castSucc]
            have h9 : embedPrev T k (.inl (bridgeMid K k)) = leafVert T k 9 := by
              simp [embedPrev, bridgeMid]
            rw [← h1, h9]
            change adjBool (.step T k) (leafVert T k 1) (leafVert T k 9) = true
            unfold adjBool stepAdjBool
            rw [Bool.or_eq_true]; right
            simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              List.mem_finRange, true_and]
            exact ⟨1, 9, by decide +kernel, Or.inl ⟨rfl, rfl⟩⟩
          · rw [← hp_eq]
            change adjBool (.step T k) (embedPrev T k (.inr p')) (embedPrev T k u') = true
            unfold adjBool stepAdjBool
            rw [Bool.or_eq_true]; left
            rw [hp_eq, hpull_p, pullVert_embedPrev_ne T k u' hu_mid]
            exact hu'
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          change adjBool (.step T k) (.inr (t, v)) w = true at hw
          unfold adjBool stepAdjBool at hw
          simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            List.mem_finRange, true_and] at hw
          rcases hw with h_old | ⟨a, b, hab, hpair⟩
          · cases hpw : pullVert k w with
            | none => simp [hpull_p, hpw] at h_old
            | some u' =>
              simp only [hpull_p, hpw] at h_old
              obtain ⟨_, hw_eq⟩ := (pullVert_eq_some_iff T k w u').mp hpw
              refine ⟨u', ?_, hw_eq.symm⟩
              rw [SimpleGraph.mem_neighborFinset]
              exact h_old
          · have hab' : ∃ b0 : Fin 12, leafEdgeBool 1 b0 = true ∧
                .inr (t, v) = leafVert T k 1 ∧ w = leafVert T k b0 := by
              have ha_is1 : ∀ (a0 b0 : Fin 12), leafEdgeBool a0 b0 = true →
                  .inr (t, v) = leafVert T k a0 → a0 = 1 := by
                intro a0 b0 _ heq
                fin_cases a0
                · cases heq
                · rfl
                · cases heq
                · cases heq
                · cases heq
                · cases heq
                all_goals
                  dsimp only [leafVert] at heq
                  have hval : t.val = K := by
                    have := congrArg (fun z => z.1.val) (Sum.inr.inj heq)
                    simpa [Fin.val_last] using this
                  exact absurd hval (Nat.ne_of_lt ht_lt)
              rcases hpair with ⟨ha, hb⟩ | ⟨hw_eq, hb⟩
              · have ha1 := ha_is1 a b hab ha
                subst ha1
                exact ⟨b, hab, ha, hb⟩
              · have hba := leafEdgeBool_symm a b hab
                have hb1 := ha_is1 b a hba hb
                subst hb1
                exact ⟨a, hba, hb, hw_eq⟩
            obtain ⟨b0, hb0_edge, hp_eq1, hw_eq1⟩ := hab'
            have hb9 : b0 = 9 := (leafEdgeBool_1 b0).mp hb0_edge
            subst hb9
            have hbp : p' = bridgePartner T k := by
              dsimp only [leafVert] at hp_eq1
              have hfst : p'.1 = (bridgePartner T k).1 := by
                apply Fin.ext
                exact (congrArg (fun z => z.1.val) (Sum.inr.inj hp_eq1))
              have hsnd : p'.2 = (bridgePartner T k).2 :=
                congrArg (fun z => z.2) (Sum.inr.inj hp_eq1)
              exact Prod.ext hfst hsnd
            refine ⟨.inl (bridgeMid K k), ?_, ?_⟩
            · rw [SimpleGraph.mem_neighborFinset, hbp]
              exact ((graph_bridge_invariants T k).1 (.inr (bridgePartner T k)) |>.mpr
                (Or.inr (Or.inr rfl))).symm
            · rw [hw_eq1]; simp [embedPrev, bridgeMid]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hbij,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact interior_degree_five T p'

section ClassicalTree
attribute [local instance] Classical.propDecidable

/-- **Glued Planar Ghost `gTree` on `TileTree`**:
`g6Prop` guards `g6` with `ProperRingColoring 6 4` so off-ring non-proper intermediate choices
contribute `0` and `gTree` remains strictly non-negative on all boundary colourings. -/
noncomputable def g6Prop (κ : Fin 6 → Fin 4) : ℤ :=
  if ProperRingColoring 6 4 κ then g6 κ else 0

theorem g6Prop_nonneg (κ : Fin 6 → Fin 4) : 0 ≤ g6Prop κ := by
  unfold g6Prop
  split_ifs with h
  · exact g6_nonneg_on_proper κ h
  · exact le_rfl

/-- Underlying block-minimum representative map for `joinAdj π i`. -/
def joinAdjRep {r : ℕ} (π : NCPartition r) (i : Fin r) (x : Fin r) : Fin r :=
  let j : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩
  if π.rep x = max (π.rep i) (π.rep j) then min (π.rep i) (π.rep j) else π.rep x

/-- Adjacent-merge non-crossing partition `joinAdj π i`: merges the blocks containing `i` and
`(i + 1) % r` in `π`, preserving `rep_le`, `rep_idem`, and `nonCrossing`. -/
def joinAdj {r : ℕ} (π : NCPartition r) (i : Fin r) : NCPartition r where
  rep := joinAdjRep π i
  rep_le := by
    let j : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩
    let a := π.rep i
    let b := π.rep j
    let m := min a b
    let M := max a b
    intro x
    change (if π.rep x = M then m else π.rep x) ≤ x
    split_ifs with hx
    · exact (min_le_max).trans (le_trans (le_of_eq hx.symm) (π.rep_le x))
    · exact π.rep_le x
  rep_idem := by
    let j : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩
    let a := π.rep i
    let b := π.rep j
    let m := min a b
    let M := max a b
    have hm_idem : π.rep m = m := by
      dsimp only [m]
      rcases min_choice a b with h | h <;> rw [h, π.rep_idem]
    intro x
    change (if π.rep (if π.rep x = M then m else π.rep x) = M then m else
      π.rep (if π.rep x = M then m else π.rep x)) = (if π.rep x = M then m else π.rep x)
    by_cases hx : π.rep x = M
    · rw [ite_eq_left hx, hm_idem]
      split_ifs <;> rfl
    · rw [ite_eq_right hx, π.rep_idem, ite_eq_right hx]
  nonCrossing := by
    let j : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩
    let a := π.rep i
    let b := π.rep j
    let m := min a b
    let M := max a b
    let rep' : Fin r → Fin r := joinAdjRep π i
    have hrep_congr : ∀ {u v : Fin r}, π.rep u = π.rep v → rep' u = rep' v := by
      intro u v h
      dsimp only [rep', joinAdjRep]
      rw [h]
    have hsame_side : ∀ {x y : Fin r}, x < y →
        i ≠ x → i ≠ y → j ≠ x → j ≠ y →
        ((x < i ∧ i < y) ↔ (x < j ∧ j < y)) := by
      intro x y hxy hix hiy hjx hjy
      by_cases hlast : i.val + 1 < r
      · have hjv : j.val = i.val + 1 := Nat.mod_eq_of_lt hlast
        have hx_lt : x.val < i.val ↔ x.val < j.val := by
          have := Fin.val_ne_of_ne hix
          have := Fin.val_ne_of_ne hjx
          omega
        have hy_lt : i.val < y.val ↔ j.val < y.val := by
          have := Fin.val_ne_of_ne hiy
          have := Fin.val_ne_of_ne hjy
          omega
        exact and_congr hx_lt hy_lt
      · have hi_eq : i.val = r - 1 := by omega
        have hjv : j.val = 0 := by
          dsimp only [j]
          rw [show i.val + 1 = r by omega, Nat.mod_self]
        have h1 : ¬ (x < i ∧ i < y) := by
          intro ⟨_, hiy'⟩
          have : y.val < r := y.isLt
          change i.val < y.val at hiy'
          omega
        have h2 : ¬ (x < j ∧ j < y) := by
          intro ⟨hxj', _⟩
          change x.val < j.val at hxj'
          omega
        exact iff_of_false h1 h2
    have hmem_pair : ∀ {x : Fin r}, π.rep x = M ∨ π.rep x = m →
        π.rep x = a ∨ π.rep x = b := by
      intro x hx
      rcases hx with h | h <;> rw [h]
      · exact max_choice a b
      · exact min_choice a b
    have hdiff_ab : ∀ {p s : Fin r}, rep' p = rep' s → π.rep p ≠ π.rep s →
        (π.rep p = a ∧ π.rep s = b) ∨ (π.rep p = b ∧ π.rep s = a) := by
      intro p s hps hne
      have hcases : (π.rep p = M ∧ π.rep s = m) ∨ (π.rep p = m ∧ π.rep s = M) := by
        change (if π.rep p = M then m else π.rep p) = (if π.rep s = M then m else π.rep s) at hps
        by_cases hp : π.rep p = M <;> by_cases hs : π.rep s = M
        · exact absurd (hp.trans hs.symm) hne
        · rw [ite_eq_left hp, ite_eq_right hs] at hps
          exact Or.inl ⟨hp, hps.symm⟩
        · rw [ite_eq_right hp, ite_eq_left hs] at hps
          exact Or.inr ⟨hps, hs⟩
        · rw [ite_eq_right hp, ite_eq_right hs] at hps
          exact absurd hps hne
      rcases hcases with ⟨hp, hs⟩ | ⟨hp, hs⟩
      · have ha_or : π.rep p = a ∨ π.rep p = b := hmem_pair (Or.inl hp)
        have hb_or : π.rep s = a ∨ π.rep s = b := hmem_pair (Or.inr hs)
        rcases ha_or with hpa | hpb <;> rcases hb_or with hsa | hsb
        · exact absurd (hpa.trans hsa.symm) hne
        · exact Or.inl ⟨hpa, hsb⟩
        · exact Or.inr ⟨hpb, hsa⟩
        · exact absurd (hpb.trans hsb.symm) hne
      · have ha_or : π.rep p = a ∨ π.rep p = b := hmem_pair (Or.inr hp)
        have hb_or : π.rep s = a ∨ π.rep s = b := hmem_pair (Or.inl hs)
        rcases ha_or with hpa | hpb <;> rcases hb_or with hsa | hsb
        · exact absurd (hpa.trans hsa.symm) hne
        · exact Or.inl ⟨hpa, hsb⟩
        · exact Or.inr ⟨hpb, hsa⟩
        · exact absurd (hpb.trans hsb.symm) hne
    have hrep_m : ∀ {x : Fin r}, π.rep x = a ∨ π.rep x = b → rep' x = m := by
      intro x hx
      change (if π.rep x = M then m else π.rep x) = m
      dsimp only [m, M]
      rcases le_total a b with hab | hba
      · simp only [min_eq_left hab, max_eq_right hab]
        rcases hx with hxa | hxb
        · rw [hxa]; split_ifs <;> rfl
        · rw [hxb]; simp
      · simp only [min_eq_right hba, max_eq_left hba]
        rcases hx with hxa | hxb
        · rw [hxa]; simp
        · rw [hxb]; split_ifs <;> rfl
    intro p q s t hpq hqs hst hps hqt
    change rep' p = rep' s at hps
    change rep' q = rep' t at hqt
    change rep' p = rep' q
    by_contra hneq
    by_cases h1 : π.rep p = π.rep s
    · by_cases h2 : π.rep q = π.rep t
      · exact hneq (hrep_congr (π.nonCrossing p q s t hpq hqs hst h1 h2))
      · have hqt_ab := hdiff_ab hqt h2
        have hqm : rep' q = m := by
          rcases hqt_ab with ⟨hq, _⟩ | ⟨hq, _⟩ <;> exact hrep_m (by simp [hq])
        have hne_ab : ∀ x, rep' x = rep' p → π.rep x ≠ a ∧ π.rep x ≠ b := by
          intro x hx
          constructor <;> intro h <;> apply hneq <;>
            exact (hx.symm.trans (hrep_m (by simp [h]))).trans hqm.symm
        have hp_nab := hne_ab p rfl
        have hs_nab := hne_ab s (hrep_congr h1.symm)
        have hpi : i ≠ p := fun h => hp_nab.1 (h ▸ rfl)
        have hsi : i ≠ s := fun h => hs_nab.1 (h ▸ rfl)
        have hpj : j ≠ p := fun h => hp_nab.2 (h ▸ rfl)
        have hsj : j ≠ s := fun h => hs_nab.2 (h ▸ rfl)
        have hside := hsame_side (lt_trans hpq hqs) hpi hsi hpj hsj
        by_cases hin : p < i ∧ i < s
        · have hj_in : p < j ∧ j < s := hside.mp hin
          rcases hqt_ab with ⟨_, ht⟩ | ⟨_, ht⟩
          · have heq := π.nonCrossing p j s t hj_in.1 hj_in.2 hst h1 ht.symm
            exact hp_nab.2 heq
          · have heq := π.nonCrossing p i s t hin.1 hin.2 hst h1 ht.symm
            exact hp_nab.1 heq
        · have hj_out : ¬ (p < j ∧ j < s) := fun h => hin (hside.mpr h)
          rcases hqt_ab with ⟨hq, _⟩ | ⟨hq, _⟩
          · have h_or : i < p ∨ s < i := by
              rcases lt_trichotomy i p with h | rfl | h
              · exact Or.inl h
              · exact absurd rfl hpi
              · rcases lt_trichotomy i s with h' | rfl | h'
                · exact absurd ⟨h, h'⟩ hin
                · exact absurd rfl hsi
                · exact Or.inr h'
            rcases h_or with hip | hsi'
            · exact hp_nab.1 (π.nonCrossing i p q s hip hpq hqs hq.symm h1).symm
            · exact hp_nab.1 ((π.nonCrossing p q s i hpq hqs hsi' h1 hq).trans hq)
          · have h_or : j < p ∨ s < j := by
              rcases lt_trichotomy j p with h | rfl | h
              · exact Or.inl h
              · exact absurd rfl hpj
              · rcases lt_trichotomy j s with h' | rfl | h'
                · exact absurd ⟨h, h'⟩ hj_out
                · exact absurd rfl hsj
                · exact Or.inr h'
            rcases h_or with hjp | hsj'
            · exact hp_nab.2 (π.nonCrossing j p q s hjp hpq hqs hq.symm h1).symm
            · exact hp_nab.2 ((π.nonCrossing p q s j hpq hqs hsj' h1 hq).trans hq)
    · have hps_ab := hdiff_ab hps h1
      have hpm : rep' p = m := by
        rcases hps_ab with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hrep_m (by simp [hp])
      by_cases h2 : π.rep q = π.rep t
      · have hne_ab : ∀ x, rep' x = rep' q → π.rep x ≠ a ∧ π.rep x ≠ b := by
          intro x hx
          constructor <;> intro h <;> apply hneq <;>
            exact hpm.trans (hrep_m (by simp [h]) |>.symm.trans hx)
        have hq_nab := hne_ab q rfl
        have ht_nab := hne_ab t (hrep_congr h2.symm)
        have hqi : i ≠ q := fun h => hq_nab.1 (h ▸ rfl)
        have hti : i ≠ t := fun h => ht_nab.1 (h ▸ rfl)
        have hqj : j ≠ q := fun h => hq_nab.2 (h ▸ rfl)
        have htj : j ≠ t := fun h => ht_nab.2 (h ▸ rfl)
        have hside := hsame_side (lt_trans hqs hst) hqi hti hqj htj
        by_cases hin : q < i ∧ i < t
        · have hj_in : q < j ∧ j < t := hside.mp hin
          rcases hps_ab with ⟨hp, _⟩ | ⟨hp, _⟩
          · have heq := π.nonCrossing p q i t hpq hin.1 hin.2 hp h2
            exact hq_nab.1 (heq.symm.trans hp)
          · have heq := π.nonCrossing p q j t hpq hj_in.1 hj_in.2 hp h2
            exact hq_nab.2 (heq.symm.trans hp)
        · have hj_out : ¬ (q < j ∧ j < t) := fun h => hin (hside.mpr h)
          rcases hps_ab with ⟨_, hs⟩ | ⟨_, hs⟩
          · have h_or : j < q ∨ t < j := by
              rcases lt_trichotomy j q with h | rfl | h
              · exact Or.inl h
              · exact absurd rfl hqj
              · rcases lt_trichotomy j t with h' | rfl | h'
                · exact absurd ⟨h, h'⟩ hj_out
                · exact absurd rfl htj
                · exact Or.inr h'
            rcases h_or with hjq | htj'
            · exact hq_nab.2 (π.nonCrossing j q s t hjq hqs hst hs.symm h2).symm
            · exact hq_nab.2 ((π.nonCrossing q s t j hqs hst htj' h2 hs).trans hs)
          · have h_or : i < q ∨ t < i := by
              rcases lt_trichotomy i q with h | rfl | h
              · exact Or.inl h
              · exact absurd rfl hqi
              · rcases lt_trichotomy i t with h' | rfl | h'
                · exact absurd ⟨h, h'⟩ hin
                · exact absurd rfl hti
                · exact Or.inr h'
            rcases h_or with hiq | hti'
            · exact hq_nab.1 (π.nonCrossing i q s t hiq hqs hst hs.symm h2).symm
            · exact hq_nab.1 ((π.nonCrossing q s t i hqs hst hti' h2 hs).trans hs)
      · have hqt_ab := hdiff_ab hqt h2
        have hqm : rep' q = m := by
          rcases hqt_ab with ⟨hq, _⟩ | ⟨hq, _⟩ <;> exact hrep_m (by simp [hq])
        exact hneq (hpm.trans hqm.symm)

theorem ncBasisVec_mul_eqAdj {r q : ℕ} (π : NCPartition r) (i : Fin r) (κ : Fin r → Fin q) :
    ncBasisVec π κ *
      (if κ i = κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ then (1 : ℤ) else 0) =
      ncBasisVec (joinAdj π i) κ := by
  let j : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩
  change ncBasisVec π κ * (if κ i = κ j then (1 : ℤ) else 0) = ncBasisVec (joinAdj π i) κ
  unfold ncBasisVec
  by_cases h1 : ∀ x : Fin r, κ x = κ (π.rep x)
  · by_cases hij : κ i = κ j
    · have hjoin : ∀ x : Fin r, κ x = κ ((joinAdj π i).rep x) := by
        intro x
        change κ x = κ (joinAdjRep π i x)
        dsimp only [joinAdjRep]
        split_ifs with hM
        · have hxM : κ x = κ (max (π.rep i) (π.rep j)) := (h1 x).trans (congrArg κ hM)
          have hκab : κ (π.rep i) = κ (π.rep j) := by rw [← h1 i, ← h1 j]; exact hij
          have hmM : κ (min (π.rep i) (π.rep j)) = κ (max (π.rep i) (π.rep j)) := by
            rcases le_total (π.rep i) (π.rep j) with hle | hle
            · rw [min_eq_left hle, max_eq_right hle, hκab]
            · rw [min_eq_right hle, max_eq_left hle, hκab]
          exact hxM.trans hmM.symm
        · exact h1 x
      rw [ite_eq_left h1, ite_eq_left hij, ite_eq_left hjoin, mul_one]
    · have hnj : ¬ ∀ x : Fin r, κ x = κ ((joinAdj π i).rep x) := by
        intro hjoin
        apply hij
        have hi := hjoin i
        have hj := hjoin j
        have hri : (joinAdj π i).rep i = min (π.rep i) (π.rep j) := by
          change joinAdjRep π i i = min (π.rep i) (π.rep j)
          dsimp only [joinAdjRep, j]
          rcases le_total (π.rep i) (π.rep ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
            split_ifs <;> rfl
          · rw [min_eq_right hle, max_eq_left hle]
            simp
        have hrj : (joinAdj π i).rep j = min (π.rep i) (π.rep j) := by
          change joinAdjRep π i j = min (π.rep i) (π.rep j)
          dsimp only [joinAdjRep, j]
          rcases le_total (π.rep i) (π.rep ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
            simp
          · rw [min_eq_right hle, max_eq_left hle]
            split_ifs <;> rfl
        rw [hi, hri, ← hrj, ← hj]
      rw [ite_eq_left h1, ite_eq_right hij, ite_eq_right hnj, mul_zero]
  · have hnj : ¬ ∀ x : Fin r, κ x = κ ((joinAdj π i).rep x) := by
      intro hjoin
      apply h1
      intro x
      have hx := hjoin x
      have hrx := hjoin (π.rep x)
      have hrep_eq : (joinAdj π i).rep (π.rep x) = (joinAdj π i).rep x := by
        change joinAdjRep π i (π.rep x) = joinAdjRep π i x
        dsimp only [joinAdjRep]; rw [π.rep_idem]
      rw [hx, ← hrep_eq, ← hrx]
    rw [ite_eq_right h1, ite_eq_right hnj, zero_mul]

theorem span_mul_one_sub_eqAdj {r q : ℕ} (i : Fin r) {f : (Fin r → Fin q) → ℤ}
    (hf : f ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := q)))) :
    (fun κ => if κ i ≠ κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ then f κ else 0) ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := q))) := by
  let ind : (Fin r → Fin q) → ℤ := fun κ =>
    if κ i = κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ then 1 else 0
  have hmul : (fun κ => f κ * ind κ) ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := q))) := by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨π, rfl⟩
      have heq : (fun κ => ncBasisVec π κ * ind κ) = ncBasisVec (joinAdj π i) := by
        funext κ; exact ncBasisVec_mul_eqAdj π i κ
      rw [heq]
      exact Submodule.subset_span ⟨joinAdj π i, rfl⟩
    | zero =>
      have heq : (fun κ => (0 : (Fin r → Fin q) → ℤ) κ * ind κ) = 0 := by
        funext κ; simp
      rw [heq]
      exact Submodule.zero_mem _
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have heq : (fun κ => (g₁ + g₂) κ * ind κ) = (fun κ => g₁ κ * ind κ) + (fun κ => g₂ κ * ind κ) := by
        funext κ; simp [add_mul]
      rw [heq]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c g _ ih =>
      have heq : (fun κ => (c • g) κ * ind κ) = c • (fun κ => g κ * ind κ) := by
        funext κ; simp [mul_assoc]
      rw [heq]
      exact Submodule.smul_mem _ c ih
  have hsub : (fun κ => if κ i ≠ κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ then f κ else 0) =
      f - (fun κ => f κ * ind κ) := by
    funext κ
    dsimp only [ind, Pi.sub_apply]
    by_cases h : κ i = κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ <;> simp [h]
  rw [hsub]
  exact Submodule.sub_mem _ hf hmul

private theorem span_filter_adj_list {r q : ℕ} (l : List (Fin r)) {f : (Fin r → Fin q) → ℤ}
    (hf : f ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := q)))) :
    (fun κ => if ∀ i ∈ l, κ i ≠ κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ then f κ else 0) ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := q))) := by
  induction l generalizing f with
  | nil =>
    have heq : (fun κ => if ∀ i ∈ ([] : List (Fin r)),
        κ i ≠ κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ then f κ else 0) = f := by
      funext κ; simp
    rw [heq]; exact hf
  | cons a tl ih =>
    have h1 := span_mul_one_sub_eqAdj a (ih hf)
    have heq : (fun κ => if ∀ i ∈ (a :: tl),
        κ i ≠ κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ then f κ else 0) =
        (fun κ => if κ a ≠ κ ⟨(a.val + 1) % r, Nat.mod_lt _ (Fin.pos a)⟩ then
          (if ∀ i ∈ tl, κ i ≠ κ ⟨(i.val + 1) % r, Nat.mod_lt _ (Fin.pos i)⟩ then f κ else 0)
        else 0) := by
      funext κ
      simp only [List.mem_cons, forall_eq_or_imp]
      split_ifs <;> tauto
    rw [heq]; exact h1

/-- Guarded ghost `g6Prop` also lies in `Submodule.span ℤ (Set.range ncBasisVec)` (over all
132 non-crossing partitions of `Fin 6`). -/
theorem g6Prop_mem_planarSpan :
    g6Prop ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := 6) (q := 4))) := by
  have h1 := span_filter_adj_list (List.finRange 6) g6_mem_planarSpan.2.2
  have heq : g6Prop = (fun κ => if ∀ i ∈ List.finRange 6,
      κ i ≠ κ ⟨(i.val + 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩ then g6 κ else 0) := by
    funext κ
    unfold g6Prop ProperRingColoring
    simp only [List.mem_finRange, true_implies]
    by_cases h : ∀ i : Fin 6, κ i ≠ κ ⟨(i.val + 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩ <;> simp [h]
  rw [heq]; exact h1

noncomputable def gTree : {K : ℕ} → TileTree K → (Fin (2 * (K + 2)) → Fin 4) → ℤ
  | _, .base, κ => g6Prop κ
  | _, .step T k, κ => ∑ z : Fin 4, gTree T (spliceContract k z κ) * g6Prop (leafRing k z κ)

/-- **Inductive Non-Negativity of `gTree`**: `0 ≤ gTree T κ` for all `T` and all `κ`. -/
theorem gTree_nonneg : ∀ {K : ℕ} (T : TileTree K) (κ : Fin (2 * (K + 2)) → Fin 4),
    0 ≤ gTree T κ
  | _, .base, κ => g6Prop_nonneg κ
  | _, .step T k, κ => by
    unfold gTree
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (gTree_nonneg T _) (g6Prop_nonneg _)

/-- **Inductive Vanishing of `gTree` on Extendable Boundary Colourings (`S0`)**:
For every `T : TileTree K` of arbitrary size `K ≥ 1`, `gTree T κ = 0` whenever `κ` extends to a
proper 4-colouring of `TileTree.graph T`. -/
theorem gTree_zero_on_S0 : ∀ {K : ℕ} (T : TileTree K) (κ : Fin (2 * (K + 2)) → Fin 4),
    S0 T κ → gTree T κ = 0
  | _, .base, κ, hS => by
    obtain ⟨c, hc, hbd⟩ := hS
    have hS6 : S0_T6 κ := by
      let toVert1 : Fin 12 → Vert 1 := fun x =>
        if h : x.val < 6 then .inl ⟨x.val, h⟩ else .inr (0, ⟨x.val - 6, by omega⟩)
      let c6 : Fin 12 → Fin 4 := fun a => c (toVert1 a)
      refine ⟨c6, ?_, fun i => ?_⟩
      · intro u v huv
        have hto12 : ∀ x : Fin 12,
            (match toVert1 x with
             | .inl i => (⟨i.val, by omega⟩ : Fin 12)
             | .inr (_, j) => ⟨6 + j.val, by omega⟩) = x := by
          intro x; dsimp only [toVert1]
          split_ifs
          · apply Fin.ext; rfl
          · apply Fin.ext; dsimp only; omega
        have hadj : (graph .base).Adj (toVert1 u) (toVert1 v) := by
          change t6AdjBool _ _ = true
          dsimp only
          rw [hto12 u, hto12 v]
          exact huv
        exact hc (toVert1 u) (toVert1 v) hadj
      · simp [c6, toVert1, i.isLt, hbd i]
    unfold gTree g6Prop
    split_ifs
    · exact g6_zero_on_S0 κ hS6
    · rfl
  | K + 1, .step T k, κ, hS => by
    obtain ⟨c, hc, hbd⟩ := hS
    unfold gTree
    apply Finset.sum_eq_zero
    intro z _
    by_cases hprop : ProperRingColoring 6 4 (leafRing k z κ)
    · have hzA : z ≠ κ ⟨2 * k.val, by omega⟩ := by
        have h := hprop 0
        simpa [leafRing] using h.symm
      have hzB : z ≠ κ ⟨(2 * k.val + 4) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ := by
        have h := hprop 1
        simpa [leafRing] using h
      by_cases hgz : g6 (leafRing k z κ) = 0
      · simp [g6Prop, hprop, hgz]
      · let cLeaf : Fin 12 → Fin 4 := fun a => c (leafVert T k a)
        have hcLeaf : ∀ a b : Fin 12, T6Graph.Adj a b → cLeaf a ≠ cLeaf b := by
          intro a b hab
          apply hc
          change adjBool (.step T k) (leafVert T k a) (leafVert T k b) = true
          unfold adjBool stepAdjBool
          by_cases hspecial :
              (a == 0 && b == 1) || (a == 1 && b == 0) ||
              (a == 2 && b == 1) || (a == 1 && b == 2) = true
          · rw [Bool.or_eq_true]; left
            have hinv := (graph_bridge_invariants T k).2
            rcases (by decide +kernel +revert :
                (a == 0 && b == 1) || (a == 1 && b == 0) ||
                (a == 2 && b == 1) || (a == 1 && b == 2) = true →
                (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) hspecial with
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [pullVert_hubA T k, pullVert_bridge1 T k]; exact hinv.1
            · rw [pullVert_bridge1 T k, pullVert_hubA T k]; exact hinv.1.symm
            · rw [pullVert_hubB T k, pullVert_bridge1 T k]; exact hinv.2
            · rw [pullVert_bridge1 T k, pullVert_hubB T k]; exact hinv.2.symm
          · rw [Bool.or_eq_true]; right
            simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              List.mem_finRange, true_and]
            have hadj_ab : t6AdjBool a b = true := hab
            have hspec' : ((a == 0 && b == 1) || (a == 1 && b == 0) ||
                (a == 2 && b == 1) || (a == 1 && b == 2)) = false := Bool.eq_false_iff.mpr hspecial
            refine ⟨a, b, ?_, Or.inl ⟨rfl, rfl⟩⟩
            rw [leafEdgeBool, hadj_ab, hspec']; rfl
        have hringLeaf : ![cLeaf 0, z, cLeaf 2, cLeaf 3, cLeaf 4, cLeaf 5] = leafRing k z κ := by
          ext i
          fin_cases i <;> simp [cLeaf, leafRing, leafVert, hbd]
        have hz0' : z ≠ cLeaf 0 := by simpa [cLeaf, leafVert, hbd] using hzA
        have hz2' : z ≠ cLeaf 2 := by simpa [cLeaf, leafVert, hbd] using hzB
        have hgz' : g6 ![cLeaf 0, z, cLeaf 2, cLeaf 3, cLeaf 4, cLeaf 5] ≠ 0 := by
          rwa [hringLeaf]
        have hz_eq : z = cLeaf 9 := t6_forced_bridge_color cLeaf hcLeaf z hz0' hz2' hgz'
        have hSprev : S0 T (spliceContract k z κ) := by
          let embedPrev : Vert K → Vert (K + 1) := fun
            | .inl i =>
              if i.val ≤ 2 * k.val then .inl ⟨i.val, by omega⟩
              else if i.val = 2 * k.val + 1 then leafVert T k 9
              else .inl ⟨i.val + 2, by omega⟩
            | .inr (t, v) => .inr (t.castSucc, v)
          refine ⟨fun u => c (embedPrev u), ?_, fun i => ?_⟩
          · intro u v huv
            apply hc
            have hpull_ne : ∀ x : Vert K,
                x ≠ .inl (bridgeMid K k) → pullVert k (embedPrev x) = some x := by
              intro x hx
              cases x with
              | inl i =>
                have hne : i.val ≠ 2 * k.val + 1 := fun h => hx (congrArg Sum.inl (Fin.ext h))
                dsimp only [embedPrev, pullVert]
                by_cases h1 : i.val ≤ 2 * k.val
                · simp only [ite_eq_left h1, dite_eq_left h1]
                · have hn1 : ¬ i.val + 2 ≤ 2 * k.val := by omega
                  have hn2 : ¬ i.val + 2 ≤ 2 * k.val + 3 := by omega
                  simp only [ite_eq_right h1, ite_eq_right hne,
                    dite_eq_right hn1, dite_eq_right hn2]
                  apply congrArg some; apply congrArg Sum.inl; apply Fin.ext; simp
              | inr p =>
                simp [embedPrev, pullVert, p.1.isLt]
            have hA_eq : embedPrev (.inl (hubA K k)) = leafVert T k 0 := by
              simp [embedPrev, hubA, leafVert]
            have hB_eq : embedPrev (.inl (hubB K k)) = leafVert T k 2 := by
              have hk := k.isLt
              simp only [embedPrev, hubB, leafVert]
              by_cases hlast : k.val + 1 = K + 2
              · have hm1 : (2 * k.val + 2) % (2 * (K + 2)) = 0 := by
                  rw [show 2 * k.val + 2 = 2 * (K + 2) by omega, Nat.mod_self]
                have hm2 : (2 * k.val + 4) % (2 * (K + 3)) = 0 := by
                  rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
                simp [hm1, hm2]
              · have hm1 : (2 * k.val + 2) % (2 * (K + 2)) = 2 * k.val + 2 := Nat.mod_eq_of_lt (by omega)
                have hm2 : (2 * k.val + 4) % (2 * (K + 3)) = 2 * k.val + 4 := Nat.mod_eq_of_lt (by omega)
                simp [hm1, hm2]
            have hW_eq : embedPrev (.inr (bridgePartner T k)) = leafVert T k 1 := by
              simp [embedPrev, leafVert]
            have hstep_leaf : ∀ a b : Fin 12, leafEdgeBool a b = true →
                (graph (.step T k)).Adj (leafVert T k a) (leafVert T k b) := by
              intro a b hab
              change adjBool (.step T k) (leafVert T k a) (leafVert T k b) = true
              unfold adjBool stepAdjBool
              rw [Bool.or_eq_true]; right
              simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                List.mem_finRange, true_and]
              exact ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩
            by_cases hu_mid : u = .inl (bridgeMid K k)
            · subst hu_mid
              have hu_eq : embedPrev (.inl (bridgeMid K k)) = leafVert T k 9 := by
                simp [embedPrev, bridgeMid]
              rw [hu_eq]
              rcases (graph_bridge_invariants T k).1 v |>.mp huv with rfl | rfl | rfl
              · rw [hA_eq]; exact hstep_leaf 9 0 (by decide +kernel)
              · rw [hB_eq]; exact hstep_leaf 9 2 (by decide +kernel)
              · rw [hW_eq]; exact hstep_leaf 9 1 (by decide +kernel)
            · by_cases hv_mid : v = .inl (bridgeMid K k)
              · subst hv_mid
                have hv_eq : embedPrev (.inl (bridgeMid K k)) = leafVert T k 9 := by
                  simp [embedPrev, bridgeMid]
                rw [hv_eq]
                rcases (graph_bridge_invariants T k).1 u |>.mp huv.symm with rfl | rfl | rfl
                · rw [hA_eq]; exact hstep_leaf 0 9 (by decide +kernel)
                · rw [hB_eq]; exact hstep_leaf 2 9 (by decide +kernel)
                · rw [hW_eq]; exact hstep_leaf 1 9 (by decide +kernel)
              · change adjBool (.step T k) (embedPrev u) (embedPrev v) = true
                unfold adjBool stepAdjBool
                rw [Bool.or_eq_true]; left
                rw [hpull_ne u hu_mid, hpull_ne v hv_mid]
                exact huv
          · simp only [embedPrev, spliceContract]
            split_ifs with hle heq
            · exact hbd _
            · exact hz_eq.symm
            · exact hbd _
        rw [gTree_zero_on_S0 T (spliceContract k z κ) hSprev, zero_mul]
    · simp [g6Prop, hprop]

/-- Alternating hub=`0`, outer-bridge=`1` boundary colouring of length `r`. -/
def altBoundary (r : ℕ) (i : Fin r) : Fin 4 :=
  if i.val % 2 = 0 then 0 else 1

theorem altBoundary_proper {K : ℕ} :
    ProperRingColoring (2 * (K + 2)) 4 (altBoundary (2 * (K + 2))) := by
  intro i
  let j : Fin (2 * (K + 2)) := ⟨(i.val + 1) % (2 * (K + 2)), Nat.mod_lt _ (Fin.pos i)⟩
  change altBoundary (2 * (K + 2)) i ≠ altBoundary (2 * (K + 2)) j
  have hjv : j.val = (i.val + 1) % (2 * (K + 2)) := rfl
  have hpar : i.val % 2 ≠ j.val % 2 := by
    rw [hjv]
    by_cases hi : i.val + 1 < 2 * (K + 2)
    · rw [Nat.mod_eq_of_lt hi]; omega
    · rw [show i.val + 1 = 2 * (K + 2) by omega, Nat.mod_self]; omega
  unfold altBoundary
  split_ifs with h1 h2
  · omega
  · decide +kernel
  · decide +kernel
  · omega

private theorem spliceContract_alt {b : ℕ} (k : Fin b) :
    spliceContract k 1 (altBoundary (2 * (b + 1))) = altBoundary (2 * b) := by
  funext i
  dsimp only [spliceContract]
  by_cases hle : i.val ≤ 2 * k.val
  · rw [dite_eq_left hle]; rfl
  · by_cases heq : i.val = 2 * k.val + 1
    · rw [dite_eq_right hle, dite_eq_left heq]
      dsimp only [altBoundary]
      have hodd : ¬ i.val % 2 = 0 := by omega
      rw [ite_eq_right hodd]
    · rw [dite_eq_right hle, dite_eq_right heq]
      simp only [altBoundary]
      have hev : (i.val + 2) % 2 = 0 ↔ i.val % 2 = 0 := by omega
      simp only [hev]

private theorem leafRing_alt {b : ℕ} (k : Fin b) :
    leafRing k 1 (altBoundary (2 * (b + 1))) = ![0, 1, 0, 1, 0, 1] := by
  ext i
  fin_cases i <;> dsimp only [leafRing, altBoundary]
  · simp
  · rfl
  · have heven : ((2 * k.val + 4) % (2 * (b + 1))) % 2 = 0 := by
      have h2 := Nat.mod_mod_of_dvd (2 * k.val + 4) (show 2 ∣ 2 * (b + 1) from dvd_mul_right 2 _)
      rw [h2]; omega
    simp [heven]
  · simp [show (2 * k.val + 3) % 2 = 1 by omega]
  · simp [show (2 * k.val + 2) % 2 = 0 by omega]
  · simp [show (2 * k.val + 1) % 2 = 1 by omega]

/-- **Strict Positivity on Alternating Boundary Colouring**: `0 < gTree T (altBoundary ...)`
for every `T : TileTree K` of arbitrary size `K ≥ 1`. -/
theorem gTree_pos_alt : ∀ {K : ℕ} (T : TileTree K),
    0 < gTree T (altBoundary (2 * (K + 2)))
  | _, .base => by
    unfold gTree g6Prop
    have heq : altBoundary (2 * (1 + 2)) = ![0, 1, 0, 1, 0, 1] := by
      ext i; fin_cases i <;> decide +kernel
    have hprop : ProperRingColoring 6 4 ![0, 1, 0, 1, 0, 1] := g6_pos_alt.2.1
    simp only [heq, hprop, ↓reduceIte, g6_pos_alt.1]
    omega
  | K + 1, .step T k => by
    unfold gTree
    have ih := gTree_pos_alt T
    have hterm_nonneg : ∀ z : Fin 4,
        0 ≤ gTree T (spliceContract k z (altBoundary (2 * (K + 3)))) *
          g6Prop (leafRing k z (altBoundary (2 * (K + 3)))) := fun z =>
      mul_nonneg (gTree_nonneg T _) (g6Prop_nonneg _)
    have hz1 : 0 < gTree T (spliceContract k 1 (altBoundary (2 * (K + 3)))) *
        g6Prop (leafRing k 1 (altBoundary (2 * (K + 3)))) := by
      rw [spliceContract_alt k, leafRing_alt k]
      have hprop6 : ProperRingColoring 6 4 ![0, 1, 0, 1, 0, 1] := g6_pos_alt.2.1
      unfold g6Prop
      simp only [hprop6, ↓reduceIte, g6_pos_alt.1, mul_one]
      exact ih
    exact Finset.sum_pos' (fun z _ => hterm_nonneg z) ⟨1, Finset.mem_univ 1, hz1⟩

/-- Every `TileTree` rejects the alternating hub=`0`, bridge=`1` boundary colouring (`¬ S0`). -/
theorem not_S0_TileTree_alt {K : ℕ} (T : TileTree K) :
    ¬ S0 T (altBoundary (2 * (K + 2))) := by
  intro hS
  have h0 := gTree_zero_on_S0 T _ hS
  have hp := gTree_pos_alt T
  omega

/-! #### Cyclic Rotation and Non-Crossing Partition Gluing (`gTree ∈ col_ℤ(P)`) -/

def rotFin (r s : ℕ) (hr : 0 < r) (x : Fin r) : Fin r :=
  ⟨(x.val + s) % r, Nat.mod_lt _ hr⟩

def unrotFin (r s : ℕ) (hr : 0 < r) (y : Fin r) : Fin r :=
  ⟨(y.val + (r - s % r)) % r, Nat.mod_lt _ hr⟩

private theorem shift_add_mod_self (r s : ℕ) (hr : 0 < r) :
    (r - s % r) + s = (1 + s / r) * r := by
  have hs : s = r * (s / r) + s % r := (Nat.div_add_mod s r).symm
  have hm : s % r ≤ r := Nat.le_of_lt (Nat.mod_lt s hr)
  calc (r - s % r) + s
      = (r - s % r) + (r * (s / r) + s % r) := by rw [← hs]
    _ = ((r - s % r) + s % r) + r * (s / r) := by ac_rfl
    _ = r + r * (s / r) := by rw [Nat.sub_add_cancel hm]
    _ = (1 + s / r) * r := by ring

theorem rotFin_unrotFin (r s : ℕ) (hr : 0 < r) (y : Fin r) :
    rotFin r s hr (unrotFin r s hr y) = y := by
  apply Fin.ext
  dsimp only [rotFin, unrotFin]
  rw [Nat.mod_add_mod, Nat.add_assoc, shift_add_mod_self r s hr,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]

theorem unrotFin_rotFin (r s : ℕ) (hr : 0 < r) (x : Fin r) :
    unrotFin r s hr (rotFin r s hr x) = x := by
  apply Fin.ext
  dsimp only [rotFin, unrotFin]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm s, shift_add_mod_self r s hr,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

private theorem unrotFin_lt_cases {r : ℕ} (s : ℕ) (hr : 0 < r) (x : Fin r) :
    (s % r ≤ x.val → (unrotFin r s hr x).val = x.val - s % r) ∧
    (x.val < s % r → (unrotFin r s hr x).val = x.val + (r - s % r)) := by
  have hm : s % r < r := Nat.mod_lt s hr
  have hx := x.isLt
  constructor
  · intro hle
    dsimp only [unrotFin]
    rw [show x.val + (r - s % r) = (x.val - s % r) + r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · intro hlt
    dsimp only [unrotFin]
    exact Nat.mod_eq_of_lt (by omega)

private def rotGraph {r : ℕ} (π : NCPartition r) (s : ℕ) (hr : 0 < r) : SimpleGraph (Fin r) where
  Adj u v := u ≠ v ∧ π.rep (unrotFin r s hr u) = π.rep (unrotFin r s hr v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem rotGraph_reachable_iff {r : ℕ} (π : NCPartition r) (s : ℕ) (hr : 0 < r)
    (u v : Fin r) :
    (rotGraph π s hr).Reachable u v ↔ π.rep (unrotFin r s hr u) = π.rep (unrotFin r s hr v) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact h.2.trans ih
  · intro h
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨huv, h⟩

noncomputable def rotNC {r : ℕ} (π : NCPartition r) (s : ℕ) (hr : 0 < r) : NCPartition r where
  rep := repOfSubgraph (rotGraph π s hr) id
  rep_le := repOfSubgraph_le (rotGraph π s hr) id
  rep_idem := repOfSubgraph_idem (rotGraph π s hr) id
  nonCrossing := by
    intro a b c d hab hbc hcd hac hbd
    rw [repOfSubgraph_eq_iff, rotGraph_reachable_iff] at hac hbd ⊢
    set a' := unrotFin r s hr a
    set b' := unrotFin r s hr b
    set c' := unrotFin r s hr c
    set d' := unrotFin r s hr d
    change π.rep a' = π.rep c' at hac
    change π.rep b' = π.rep d' at hbd
    change π.rep a' = π.rep b'
    have hca := unrotFin_lt_cases s hr a
    have hcb := unrotFin_lt_cases s hr b
    have hcc := unrotFin_lt_cases s hr c
    have hcd' := unrotFin_lt_cases s hr d
    have hlt_ord :
        (a' < b' ∧ b' < c' ∧ c' < d') ∨
        (b' < c' ∧ c' < d' ∧ d' < a') ∨
        (c' < d' ∧ d' < a' ∧ a' < b') ∨
        (d' < a' ∧ a' < b' ∧ b' < c') := by
      change (a'.val < b'.val ∧ b'.val < c'.val ∧ c'.val < d'.val) ∨
        (b'.val < c'.val ∧ c'.val < d'.val ∧ d'.val < a'.val) ∨
        (c'.val < d'.val ∧ d'.val < a'.val ∧ a'.val < b'.val) ∨
        (d'.val < a'.val ∧ a'.val < b'.val ∧ b'.val < c'.val)
      by_cases ha : s % r ≤ a.val
      · have hb : s % r ≤ b.val := le_trans ha (le_of_lt hab)
        have hc : s % r ≤ c.val := le_trans hb (le_of_lt hbc)
        have hd : s % r ≤ d.val := le_trans hc (le_of_lt hcd)
        rw [hca.1 ha, hcb.1 hb, hcc.1 hc, hcd'.1 hd]; left; omega
      · by_cases hb : s % r ≤ b.val
        · have hc : s % r ≤ c.val := le_trans hb (le_of_lt hbc)
          have hd : s % r ≤ d.val := le_trans hc (le_of_lt hcd)
          rw [hca.2 (by omega), hcb.1 hb, hcc.1 hc, hcd'.1 hd]; right; left; omega
        · by_cases hc : s % r ≤ c.val
          · have hd : s % r ≤ d.val := le_trans hc (le_of_lt hcd)
            rw [hca.2 (by omega), hcb.2 (by omega), hcc.1 hc, hcd'.1 hd]; right; right; left; omega
          · by_cases hd : s % r ≤ d.val
            · rw [hca.2 (by omega), hcb.2 (by omega), hcc.2 (by omega), hcd'.1 hd]
              right; right; right; omega
            · rw [hca.2 (by omega), hcb.2 (by omega), hcc.2 (by omega), hcd'.2 (by omega)]
              left; omega
    rcases hlt_ord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact π.nonCrossing a' b' c' d' h1 h2 h3 hac hbd
    · exact hac.trans (π.nonCrossing b' c' d' a' h1 h2 h3 hbd hac.symm).symm
    · have hc_eq_d := π.nonCrossing c' d' a' b' h1 h2 h3 hac.symm hbd.symm
      exact hac.trans (hc_eq_d.trans hbd.symm)
    · have hb_eq_a := hbd.trans (π.nonCrossing d' a' b' c' h1 h2 h3 hbd.symm hac)
      exact hb_eq_a.symm

theorem ncBasisVec_rot {r q : ℕ} (π : NCPartition r) (s : ℕ) (hr : 0 < r) (κ : Fin r → Fin q) :
    ncBasisVec π (fun x => κ (rotFin r s hr x)) = ncBasisVec (rotNC π s hr) κ := by
  unfold ncBasisVec
  have hiff :
      (∀ i : Fin r, κ (rotFin r s hr i) = κ (rotFin r s hr (π.rep i))) ↔
      (∀ j : Fin r, κ j = κ ((rotNC π s hr).rep j)) := by
    have h1 : (∀ i : Fin r, κ (rotFin r s hr i) = κ (rotFin r s hr (π.rep i))) ↔
        (∀ x y : Fin r, π.rep x = π.rep y → κ (rotFin r s hr x) = κ (rotFin r s hr y)) := by
      constructor
      · intro hall x y hxy; rw [hall x, hall y, hxy]
      · intro hall i; exact hall i (π.rep i) (π.rep_idem i).symm
    have h2 : (∀ j : Fin r, κ j = κ ((rotNC π s hr).rep j)) ↔
        (∀ u v : Fin r, (rotNC π s hr).rep u = (rotNC π s hr).rep v → κ u = κ v) := by
      constructor
      · intro hall u v huv; rw [hall u, hall v, huv]
      · intro hall j; exact hall j ((rotNC π s hr).rep j) ((rotNC π s hr).rep_idem j).symm
    rw [h1, h2]
    constructor
    · intro hall u v huv
      have hrep : π.rep (unrotFin r s hr u) = π.rep (unrotFin r s hr v) := by
        change repOfSubgraph (rotGraph π s hr) id u = repOfSubgraph (rotGraph π s hr) id v at huv
        rwa [repOfSubgraph_eq_iff, rotGraph_reachable_iff] at huv
      have heq := hall _ _ hrep
      rwa [rotFin_unrotFin, rotFin_unrotFin] at heq
    · intro hall x y hxy
      have hrep : (rotNC π s hr).rep (rotFin r s hr x) = (rotNC π s hr).rep (rotFin r s hr y) := by
        change repOfSubgraph (rotGraph π s hr) id (rotFin r s hr x) =
          repOfSubgraph (rotGraph π s hr) id (rotFin r s hr y)
        rw [repOfSubgraph_eq_iff, rotGraph_reachable_iff]
        dsimp only [id]
        rw [unrotFin_rotFin, unrotFin_rotFin]
        exact hxy
      exact hall _ _ hrep
  by_cases h : ∀ i : Fin r, κ (rotFin r s hr i) = κ (rotFin r s hr (π.rep i))
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

theorem span_rot {r q : ℕ} (s : ℕ) (hr : 0 < r) {f : (Fin r → Fin q) → ℤ}
    (hf : f ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := q)))) :
    (fun κ => f (fun x => κ (rotFin r s hr x))) ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := q))) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨π, rfl⟩
    have heq : (fun κ : Fin r → Fin q => ncBasisVec π (fun x => κ (rotFin r s hr x))) =
        ncBasisVec (rotNC π s hr) := by
      funext κ; exact ncBasisVec_rot π s hr κ
    rw [heq]; exact Submodule.subset_span ⟨rotNC π s hr, rfl⟩
  | zero =>
    have heq : (fun κ : Fin r → Fin q =>
        (0 : (Fin r → Fin q) → ℤ) (fun x => κ (rotFin r s hr x))) = 0 := rfl
    rw [heq]; exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have heq : (fun κ : Fin r → Fin q => (g₁ + g₂) (fun x => κ (rotFin r s hr x))) =
        (fun κ : Fin r → Fin q => g₁ (fun x => κ (rotFin r s hr x))) +
        (fun κ : Fin r → Fin q => g₂ (fun x => κ (rotFin r s hr x))) := rfl
    rw [heq]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    have heq : (fun κ : Fin r → Fin q => (c • g) (fun x => κ (rotFin r s hr x))) =
        c • (fun κ : Fin r → Fin q => g (fun x => κ (rotFin r s hr x))) := rfl
    rw [heq]; exact Submodule.smul_mem _ c ih

section Glue0
variable (b : ℕ) (hb : 2 ≤ b)

private def glueK_A : Fin (2 * (b + 1) + 1) := ⟨0, by omega⟩
private def glueK_B : Fin (2 * (b + 1) + 1) := ⟨4, by omega⟩
private def glueK_Z : Fin (2 * (b + 1) + 1) := Fin.last (2 * (b + 1))

private def glueE1 (i : Fin (2 * b)) : Fin (2 * (b + 1) + 1) :=
  if h0 : i.val = 0 then ⟨0, by omega⟩
  else if h1 : i.val = 1 then Fin.last (2 * (b + 1))
  else ⟨i.val + 2, by have := i.isLt; omega⟩

private def glueE2 (j : Fin 6) : Fin (2 * (b + 1) + 1) :=
  match j.val with
  | 0 => ⟨0, by omega⟩
  | 1 => Fin.last (2 * (b + 1))
  | 2 => ⟨4, by omega⟩
  | 3 => ⟨3, by omega⟩
  | 4 => ⟨2, by omega⟩
  | _ => ⟨1, by omega⟩

private theorem glueE2_0 : glueE2 b hb 0 = ⟨0, by omega⟩ := rfl
private theorem glueE2_1 : glueE2 b hb 1 = Fin.last (2 * (b + 1)) := rfl
private theorem glueE2_2 : glueE2 b hb 2 = ⟨4, by omega⟩ := rfl
private theorem glueE2_3 : glueE2 b hb 3 = ⟨3, by omega⟩ := rfl
private theorem glueE2_4 : glueE2 b hb 4 = ⟨2, by omega⟩ := rfl
private theorem glueE2_5 : glueE2 b hb 5 = ⟨1, by omega⟩ := rfl

private theorem glueE2_val0 {j : Fin 6} (h : j.val = 0) : glueE2 b hb j = ⟨0, by omega⟩ := by
  have : j = 0 := Fin.ext h; subst this; rfl
private theorem glueE2_val1 {j : Fin 6} (h : j.val = 1) : glueE2 b hb j = Fin.last (2 * (b + 1)) := by
  have : j = 1 := Fin.ext h; subst this; rfl
private theorem glueE2_val2 {j : Fin 6} (h : j.val = 2) : glueE2 b hb j = ⟨4, by omega⟩ := by
  have : j = 2 := Fin.ext h; subst this; rfl
private theorem glueE2_val3 {j : Fin 6} (h : j.val = 3) : glueE2 b hb j = ⟨3, by omega⟩ := by
  have : j = 3 := Fin.ext h; subst this; rfl
private theorem glueE2_val4 {j : Fin 6} (h : j.val = 4) : glueE2 b hb j = ⟨2, by omega⟩ := by
  have : j = 4 := Fin.ext h; subst this; rfl
private theorem glueE2_val5 {j : Fin 6} (h : j.val = 5) : glueE2 b hb j = ⟨1, by omega⟩ := by
  have : j = 5 := Fin.ext h; subst this; rfl

private def glueIdx1 (u : Fin (2 * (b + 1) + 1)) : Fin (2 * b) :=
  if h0 : u.val = 0 then ⟨0, by omega⟩
  else if hL : u.val = 2 * (b + 1) then ⟨1, by omega⟩
  else if h4 : 4 ≤ u.val then ⟨u.val - 2, by have := u.isLt; omega⟩
  else ⟨0, by omega⟩

private def glueIdx2 (u : Fin (2 * (b + 1) + 1)) : Fin 6 :=
  if h0 : u.val = 0 then 0
  else if hL : u.val = 2 * (b + 1) then 1
  else if hle : u.val ≤ 4 then ⟨6 - u.val, by have : 0 < u.val := Nat.pos_of_ne_zero h0; omega⟩
  else 0

private theorem glueIdx1_glueE1 (i : Fin (2 * b)) : glueIdx1 b hb (glueE1 b hb i) = i := by
  dsimp only [glueE1, glueIdx1]
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]
    have hz : (⟨0, by omega⟩ : Fin (2 * (b + 1) + 1)).val = 0 := rfl
    rw [dite_eq_left hz]
    apply Fin.ext; exact h0.symm
  · by_cases h1 : i.val = 1
    · rw [dite_eq_right h0, dite_eq_left h1]
      have hnz : (Fin.last (2 * (b + 1))).val ≠ 0 := by rw [Fin.val_last]; omega
      have hL : (Fin.last (2 * (b + 1))).val = 2 * (b + 1) := Fin.val_last _
      rw [dite_eq_right hnz, dite_eq_left hL]
      apply Fin.ext; exact h1.symm
    · rw [dite_eq_right h0, dite_eq_right h1]
      have hi := i.isLt
      have hnz : (⟨i.val + 2, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 0 := by dsimp only; omega
      have hnL : (⟨i.val + 2, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 2 * (b + 1) := by dsimp only; omega
      have hge4 : 4 ≤ (⟨i.val + 2, by omega⟩ : Fin (2 * (b + 1) + 1)).val := by dsimp only; omega
      rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left hge4]
      apply Fin.ext; dsimp only; omega

private theorem glueIdx2_glueE2 (j : Fin 6) : glueIdx2 b (glueE2 b hb j) = j := by
  fin_cases j
  · rw [glueE2_val0 b hb rfl]; dsimp only [glueIdx2]
    rw [dite_eq_left (rfl : (⟨0, by omega⟩ : Fin (2 * (b + 1) + 1)).val = 0)]; rfl
  · rw [glueE2_val1 b hb rfl]; dsimp only [glueIdx2]
    have hnz : (Fin.last (2 * (b + 1))).val ≠ 0 := by rw [Fin.val_last]; omega
    have hL : (Fin.last (2 * (b + 1))).val = 2 * (b + 1) := Fin.val_last _
    rw [dite_eq_right hnz, dite_eq_left hL]; rfl
  · rw [glueE2_val2 b hb rfl]; dsimp only [glueIdx2]
    have hnz : (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 0 := by dsimp only; omega
    have hnL : (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 2 * (b + 1) := by dsimp only; omega
    have hle : (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≤ 4 := by dsimp only; omega
    rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left hle]
  · rw [glueE2_val3 b hb rfl]; dsimp only [glueIdx2]
    have hnz : (⟨3, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 0 := by dsimp only; omega
    have hnL : (⟨3, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 2 * (b + 1) := by dsimp only; omega
    have hle : (⟨3, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≤ 4 := by dsimp only; omega
    rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left hle]
  · rw [glueE2_val4 b hb rfl]; dsimp only [glueIdx2]
    have hnz : (⟨2, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 0 := by dsimp only; omega
    have hnL : (⟨2, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 2 * (b + 1) := by dsimp only; omega
    have hle : (⟨2, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≤ 4 := by dsimp only; omega
    rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left hle]
  · rw [glueE2_val5 b hb rfl]; dsimp only [glueIdx2]
    have hnz : (⟨1, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 0 := by dsimp only; omega
    have hnL : (⟨1, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 2 * (b + 1) := by dsimp only; omega
    have hle : (⟨1, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≤ 4 := by dsimp only; omega
    rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left hle]

private theorem glueE1_inj : Function.Injective (glueE1 b hb) := by
  intro i₁ i₂ h
  have := congrArg (glueIdx1 b hb) h
  rwa [glueIdx1_glueE1, glueIdx1_glueE1] at this

private theorem glueE2_inj : Function.Injective (glueE2 b hb) := by
  intro j₁ j₂ h
  have := congrArg (glueIdx2 b) h
  rwa [glueIdx2_glueE2, glueIdx2_glueE2] at this

private def glueInK (u : Fin (2 * (b + 1) + 1)) : Prop :=
  u = glueK_A b hb ∨ u = glueK_Z b ∨ u = glueK_B b hb

private def glueInN (u : Fin (2 * (b + 1) + 1)) : Prop :=
  1 ≤ u.val ∧ u.val ≤ 3

private def glueInO (u : Fin (2 * (b + 1) + 1)) : Prop :=
  5 ≤ u.val ∧ u.val < 2 * (b + 1)

private theorem glue_partition (u : Fin (2 * (b + 1) + 1)) :
    glueInK b hb u ∨ glueInN b u ∨ glueInO b u := by
  have hu := u.isLt
  by_cases h0 : u.val = 0
  · left; left; exact Fin.ext h0
  · by_cases hL : u.val = 2 * (b + 1)
    · left; right; left; exact Fin.ext (by simpa [glueK_Z] using hL)
    · by_cases hN : u.val ≤ 3
      · right; left; exact ⟨by omega, hN⟩
      · by_cases h4 : u.val = 4
        · left; right; right; exact Fin.ext h4
        · right; right; exact ⟨by omega, by omega⟩

private def glueR1 (π₁ : NCPartition (2 * b)) (u v : Fin (2 * (b + 1) + 1)) : Prop :=
  ∃ i₁ i₂ : Fin (2 * b), u = glueE1 b hb i₁ ∧ v = glueE1 b hb i₂ ∧ π₁.rep i₁ = π₁.rep i₂

private def glueR2 (π₂ : NCPartition 6) (u v : Fin (2 * (b + 1) + 1)) : Prop :=
  ∃ j₁ j₂ : Fin 6, u = glueE2 b hb j₁ ∧ v = glueE2 b hb j₂ ∧ π₂.rep j₁ = π₂.rep j₂

private theorem glueR1_symm {π₁ : NCPartition (2 * b)} {u v : Fin (2 * (b + 1) + 1)}
    (h : glueR1 b hb π₁ u v) : glueR1 b hb π₁ v u := by
  obtain ⟨i₁, i₂, rfl, rfl, heq⟩ := h
  exact ⟨i₂, i₁, rfl, rfl, heq.symm⟩

private theorem glueR1_trans {π₁ : NCPartition (2 * b)} {u v w : Fin (2 * (b + 1) + 1)}
    (h1 : glueR1 b hb π₁ u v) (h2 : glueR1 b hb π₁ v w) : glueR1 b hb π₁ u w := by
  obtain ⟨i₁, i₂, rfl, hv1, heq1⟩ := h1
  obtain ⟨i₂', i₃, hv2, rfl, heq2⟩ := h2
  have hi := glueE1_inj b hb (hv1.symm.trans hv2)
  subst hi
  exact ⟨i₁, i₃, rfl, rfl, heq1.trans heq2⟩

private theorem glueR2_symm {π₂ : NCPartition 6} {u v : Fin (2 * (b + 1) + 1)}
    (h : glueR2 b hb π₂ u v) : glueR2 b hb π₂ v u := by
  obtain ⟨j₁, j₂, rfl, rfl, heq⟩ := h
  exact ⟨j₂, j₁, rfl, rfl, heq.symm⟩

private theorem glueR2_trans {π₂ : NCPartition 6} {u v w : Fin (2 * (b + 1) + 1)}
    (h1 : glueR2 b hb π₂ u v) (h2 : glueR2 b hb π₂ v w) : glueR2 b hb π₂ u w := by
  obtain ⟨j₁, j₂, rfl, hv1, heq1⟩ := h1
  obtain ⟨j₂', j₃, hv2, rfl, heq2⟩ := h2
  have hj := glueE2_inj b hb (hv1.symm.trans hv2)
  subst hj
  exact ⟨j₁, j₃, rfl, rfl, heq1.trans heq2⟩

private theorem glueE1_not_inN (i : Fin (2 * b)) : ¬ glueInN b (glueE1 b hb i) := by
  intro ⟨h1, h3⟩
  have hi := i.isLt
  dsimp only [glueE1] at h1 h3
  by_cases h0' : i.val = 0
  · rw [dite_eq_left h0'] at h1; dsimp only at h1; omega
  · by_cases h1' : i.val = 1
    · rw [dite_eq_right h0', dite_eq_left h1'] at h3; simp only [Fin.val_last] at h3; omega
    · rw [dite_eq_right h0', dite_eq_right h1'] at h1 h3; dsimp only at h1 h3; omega

private theorem glueE2_not_inO (j : Fin 6) : ¬ glueInO b (glueE2 b hb j) := by
  intro ⟨h5, hlt⟩
  fin_cases j
  · rw [glueE2_val0 b hb rfl] at h5; dsimp only at h5; omega
  · rw [glueE2_val1 b hb rfl] at hlt; simp only [Fin.val_last] at hlt; omega
  · rw [glueE2_val2 b hb rfl] at h5; dsimp only at h5; omega
  · rw [glueE2_val3 b hb rfl] at h5; dsimp only at h5; omega
  · rw [glueE2_val4 b hb rfl] at h5; dsimp only at h5; omega
  · rw [glueE2_val5 b hb rfl] at h5; dsimp only at h5; omega

private theorem glueR1_not_inN {π₁ : NCPartition (2 * b)} {u v : Fin (2 * (b + 1) + 1)}
    (h : glueR1 b hb π₁ u v) : ¬ glueInN b u ∧ ¬ glueInN b v := by
  obtain ⟨i₁, i₂, rfl, rfl, _⟩ := h
  exact ⟨glueE1_not_inN b hb i₁, glueE1_not_inN b hb i₂⟩

private theorem glueR2_not_inO {π₂ : NCPartition 6} {u v : Fin (2 * (b + 1) + 1)}
    (h : glueR2 b hb π₂ u v) : ¬ glueInO b u ∧ ¬ glueInO b v := by
  obtain ⟨j₁, j₂, rfl, rfl, _⟩ := h
  exact ⟨glueE2_not_inO b hb j₁, glueE2_not_inO b hb j₂⟩

private theorem glue_inO_eq_E1 {u : Fin (2 * (b + 1) + 1)} (hu : glueInO b u) :
    u = glueE1 b hb (glueIdx1 b hb u) := by
  obtain ⟨h5, hlt⟩ := hu
  dsimp only [glueIdx1, glueE1]
  have hne0 : u.val ≠ 0 := by omega
  have hneL : u.val ≠ 2 * (b + 1) := by omega
  have h4 : 4 ≤ u.val := by omega
  rw [dite_eq_right hne0, dite_eq_right hneL, dite_eq_left h4]
  have hn0 : (⟨u.val - 2, by have := u.isLt; omega⟩ : Fin (2 * b)).val ≠ 0 := by dsimp only; omega
  have hn1 : (⟨u.val - 2, by have := u.isLt; omega⟩ : Fin (2 * b)).val ≠ 1 := by dsimp only; omega
  rw [dite_eq_right hn0, dite_eq_right hn1]
  apply Fin.ext; dsimp only; omega

private theorem glue_inN_eq_E2 {u : Fin (2 * (b + 1) + 1)} (hu : glueInN b u) :
    u = glueE2 b hb (glueIdx2 b u) := by
  obtain ⟨h1, h3⟩ := hu
  dsimp only [glueIdx2]
  have hne0 : u.val ≠ 0 := by omega
  have hneL : u.val ≠ 2 * (b + 1) := by omega
  have hle4 : u.val ≤ 4 := by omega
  rw [dite_eq_right hne0, dite_eq_right hneL, dite_eq_left hle4]
  have hcases : u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := by omega
  rcases hcases with h | h | h
  · have hidx : (⟨6 - u.val, by omega⟩ : Fin 6) = 5 := Fin.ext (by dsimp only; omega)
    rw [hidx, glueE2_5]; exact Fin.ext (by dsimp only; omega)
  · have hidx : (⟨6 - u.val, by omega⟩ : Fin 6) = 4 := Fin.ext (by dsimp only; omega)
    rw [hidx, glueE2_4]; exact Fin.ext (by dsimp only; omega)
  · have hidx : (⟨6 - u.val, by omega⟩ : Fin 6) = 3 := Fin.ext (by dsimp only; omega)
    rw [hidx, glueE2_3]; exact Fin.ext (by dsimp only; omega)

private theorem glue_inK_eq_E1 {u : Fin (2 * (b + 1) + 1)} (hu : glueInK b hb u) :
    u = glueE1 b hb (glueIdx1 b hb u) := by
  rcases hu with rfl | rfl | rfl
  · dsimp only [glueK_A, glueIdx1, glueE1]
    rw [dite_eq_left (rfl : (⟨0, by omega⟩ : Fin (2 * (b + 1) + 1)).val = 0)]
    rw [dite_eq_left (rfl : (⟨0, by omega⟩ : Fin (2 * b)).val = 0)]
  · dsimp only [glueK_Z, glueIdx1, glueE1]
    have hnz : (Fin.last (2 * (b + 1))).val ≠ 0 := by rw [Fin.val_last]; omega
    have hL : (Fin.last (2 * (b + 1))).val = 2 * (b + 1) := Fin.val_last _
    rw [dite_eq_right hnz, dite_eq_left hL]
    have h1nz : (⟨1, by omega⟩ : Fin (2 * b)).val ≠ 0 := by dsimp only; omega
    have h1eq : (⟨1, by omega⟩ : Fin (2 * b)).val = 1 := rfl
    rw [dite_eq_right h1nz, dite_eq_left h1eq]
  · dsimp only [glueK_B, glueIdx1, glueE1]
    have hnz : (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 0 := by dsimp only; omega
    have hnL : (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 2 * (b + 1) := by dsimp only; omega
    have h4 : 4 ≤ (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val := by dsimp only; omega
    rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left h4]
    have h2nz : (⟨4 - 2, by omega⟩ : Fin (2 * b)).val ≠ 0 := by dsimp only; omega
    have h2n1 : (⟨4 - 2, by omega⟩ : Fin (2 * b)).val ≠ 1 := by dsimp only; omega
    rw [dite_eq_right h2nz, dite_eq_right h2n1]

private theorem glue_inK_eq_E2 {u : Fin (2 * (b + 1) + 1)} (hu : glueInK b hb u) :
    u = glueE2 b hb (glueIdx2 b u) := by
  rcases hu with rfl | rfl | rfl
  · dsimp only [glueK_A, glueIdx2]
    rw [dite_eq_left (rfl : (⟨0, by omega⟩ : Fin (2 * (b + 1) + 1)).val = 0), glueE2_0]
  · dsimp only [glueK_Z, glueIdx2]
    have hnz : (Fin.last (2 * (b + 1))).val ≠ 0 := by rw [Fin.val_last]; omega
    have hL : (Fin.last (2 * (b + 1))).val = 2 * (b + 1) := Fin.val_last _
    rw [dite_eq_right hnz, dite_eq_left hL, glueE2_1]
  · dsimp only [glueK_B, glueIdx2]
    have hnz : (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 0 := by dsimp only; omega
    have hnL : (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≠ 2 * (b + 1) := by dsimp only; omega
    have hle : (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val ≤ 4 := by dsimp only; omega
    rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left hle]
    have h2 : (⟨6 - (⟨4, by omega⟩ : Fin (2 * (b + 1) + 1)).val, by omega⟩ : Fin 6) = 2 := rfl
    rw [h2, glueE2_2]

private theorem glueR1_refl_of_O {π₁ : NCPartition (2 * b)} {u : Fin (2 * (b + 1) + 1)}
    (hu : glueInO b u) : glueR1 b hb π₁ u u :=
  ⟨glueIdx1 b hb u, glueIdx1 b hb u, glue_inO_eq_E1 b hb hu, glue_inO_eq_E1 b hb hu, rfl⟩

private theorem glueR2_refl_of_N {π₂ : NCPartition 6} {u : Fin (2 * (b + 1) + 1)}
    (hu : glueInN b u) : glueR2 b hb π₂ u u :=
  ⟨glueIdx2 b u, glueIdx2 b u, glue_inN_eq_E2 b hb hu, glue_inN_eq_E2 b hb hu, rfl⟩

private def glueGraph (π₁ : NCPartition (2 * b)) (π₂ : NCPartition 6) :
    SimpleGraph (Fin (2 * (b + 1) + 1)) where
  Adj u v := u ≠ v ∧ (glueR1 b hb π₁ u v ∨ glueR2 b hb π₂ u v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (Or.inl ∘ glueR1_symm b hb) (Or.inr ∘ glueR2_symm b hb)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem glueR1_reachable {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {u v : Fin (2 * (b + 1) + 1)} (h : glueR1 b hb π₁ u v) :
    (glueGraph b hb π₁ π₂).Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨huv, Or.inl h⟩

private theorem glueR2_reachable {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {u v : Fin (2 * (b + 1) + 1)} (h : glueR2 b hb π₂ u v) :
    (glueGraph b hb π₁ π₂).Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨huv, Or.inr h⟩

private theorem glue_walk_from_O {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6} :
    ∀ {u v : Fin (2 * (b + 1) + 1)}, glueInO b u → ∀ (w : (glueGraph b hb π₁ π₂).Walk u v),
      glueR1 b hb π₁ u v ∨
      ∃ (k : Fin (2 * (b + 1) + 1)) (w' : (glueGraph b hb π₁ π₂).Walk k v),
        glueInK b hb k ∧ glueR1 b hb π₁ u k ∧ w'.length ≤ w.length
  | u, _, hu, .nil => Or.inl (glueR1_refl_of_O b hb hu)
  | u, v, hu, .cons hstep w' => by
    rename_i y
    have hr1 : glueR1 b hb π₁ u y := by
      rcases hstep.2 with h1 | h2
      · exact h1
      · exact absurd hu (glueR2_not_inO b hb h2).1
    rcases glue_partition b hb y with hyK | hyN | hyO
    · exact Or.inr ⟨y, w', hyK, hr1, Nat.le_succ _⟩
    · exact absurd hyN (glueR1_not_inN b hb hr1).2
    · rcases glue_walk_from_O hyO w' with hy1 | ⟨k, w'', hkK, hyk, hlen⟩
      · exact Or.inl (glueR1_trans b hb hr1 hy1)
      · exact Or.inr ⟨k, w'', hkK, glueR1_trans b hb hr1 hyk, Nat.le_succ_of_le hlen⟩

private theorem glue_walk_from_N {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6} :
    ∀ {u v : Fin (2 * (b + 1) + 1)}, glueInN b u → ∀ (w : (glueGraph b hb π₁ π₂).Walk u v),
      glueR2 b hb π₂ u v ∨
      ∃ (k : Fin (2 * (b + 1) + 1)) (w' : (glueGraph b hb π₁ π₂).Walk k v),
        glueInK b hb k ∧ glueR2 b hb π₂ u k ∧ w'.length ≤ w.length
  | u, _, hu, .nil => Or.inl (glueR2_refl_of_N b hb hu)
  | u, v, hu, .cons hstep w' => by
    rename_i y
    have hr2 : glueR2 b hb π₂ u y := by
      rcases hstep.2 with h1 | h2
      · exact absurd hu (glueR1_not_inN b hb h1).1
      · exact h2
    rcases glue_partition b hb y with hyK | hyN | hyO
    · exact Or.inr ⟨y, w', hyK, hr2, Nat.le_succ _⟩
    · rcases glue_walk_from_N hyN w' with hy2 | ⟨k, w'', hkK, hyk, hlen⟩
      · exact Or.inl (glueR2_trans b hb hr2 hy2)
      · exact Or.inr ⟨k, w'', hkK, glueR2_trans b hb hr2 hyk, Nat.le_succ_of_le hlen⟩
    · exact absurd hyO (glueR2_not_inO b hb hr2).2

private def glueIdxK (u : Fin (2 * (b + 1) + 1)) : ℕ :=
  if u.val = 0 then 0 else if u.val = 2 * (b + 1) then 1 else 2

private theorem glueIdxK_A : glueIdxK b (glueK_A b hb) = 0 := by
  simp [glueK_A, glueIdxK]

private theorem glueIdxK_Z : glueIdxK b (glueK_Z b) = 1 := by
  simp [glueK_Z, glueIdxK, show 2 * (b + 1) ≠ 0 by omega]

private theorem glueIdxK_B : glueIdxK b (glueK_B b hb) = 2 := by
  simp [glueK_B, glueIdxK, show ¬ 4 = 2 * (b + 1) by omega]

private theorem glueInK_idx_le_two {u : Fin (2 * (b + 1) + 1)} (hu : glueInK b hb u) :
    glueIdxK b u ≤ 2 := by
  rcases hu with rfl | rfl | rfl
  · rw [glueIdxK_A]; omega
  · rw [glueIdxK_Z]; omega
  · rw [glueIdxK_B]

private theorem glueInK_idx_inj {u v : Fin (2 * (b + 1) + 1)}
    (hu : glueInK b hb u) (hv : glueInK b hb v)
    (heq : glueIdxK b u = glueIdxK b v) : u = v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [glueIdxK_A, glueIdxK_Z, glueIdxK_B] at heq <;>
    first | rfl | omega

private theorem glueInK_avoid_eq {u v k k₃ : Fin (2 * (b + 1) + 1)}
    (hu : glueInK b hb u) (hv : glueInK b hb v) (hk : glueInK b hb k) (hk₃ : glueInK b hb k₃)
    (huk₃ : u ≠ k₃) (hvk₃ : v ≠ k₃) (hkk₃ : k ≠ k₃) (huv : u ≠ v) :
    k = u ∨ k = v := by
  have hiu := glueInK_idx_le_two b hb hu
  have hiv := glueInK_idx_le_two b hb hv
  have hik := glueInK_idx_le_two b hb hk
  have hik3 := glueInK_idx_le_two b hb hk₃
  have hne1 : glueIdxK b u ≠ glueIdxK b k₃ := fun h => huk₃ (glueInK_idx_inj b hb hu hk₃ h)
  have hne2 : glueIdxK b v ≠ glueIdxK b k₃ := fun h => hvk₃ (glueInK_idx_inj b hb hv hk₃ h)
  have hne3 : glueIdxK b k ≠ glueIdxK b k₃ := fun h => hkk₃ (glueInK_idx_inj b hb hk hk₃ h)
  have hneuv : glueIdxK b u ≠ glueIdxK b v := fun h => huv (glueInK_idx_inj b hb hu hv h)
  have hor : glueIdxK b k = glueIdxK b u ∨ glueIdxK b k = glueIdxK b v := by omega
  exact hor.elim (fun h => Or.inl (glueInK_idx_inj b hb hk hu h))
    (fun h => Or.inr (glueInK_idx_inj b hb hk hv h))

private theorem glue_walk_K_avoid {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {u v k₃ : Fin (2 * (b + 1) + 1)} (hu : glueInK b hb u) (hv : glueInK b hb v)
    (hk₃ : glueInK b hb k₃) (huk₃ : u ≠ k₃) (hvk₃ : v ≠ k₃)
    (hreach : (glueGraph b hb π₁ π₂).Reachable u v)
    (havoid : ¬ (glueGraph b hb π₁ π₂).Reachable u k₃) :
    glueR1 b hb π₁ u v ∨ glueR2 b hb π₂ u v := by
  by_cases huv : u = v
  · subst huv; left; exact ⟨glueIdx1 b hb u, glueIdx1 b hb u,
      glue_inK_eq_E1 b hb hu, glue_inK_eq_E1 b hb hu, rfl⟩
  · suffices hmain : ∀ n : ℕ, ∀ (w : (glueGraph b hb π₁ π₂).Walk u v), w.length ≤ n →
        glueR1 b hb π₁ u v ∨ glueR2 b hb π₂ u v by
      rcases hreach with ⟨w⟩
      exact hmain w.length w le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen
      cases w with
      | nil => exact absurd rfl huv
      | cons hstep w' =>
        rename_i y
        have hlen' : w'.length < n := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        have huy : (glueGraph b hb π₁ π₂).Reachable u y := SimpleGraph.Adj.reachable hstep
        rcases glue_partition b hb y with hyK | hyN | hyO
        · have hy_ne_k3 : y ≠ k₃ := fun heq => havoid (heq ▸ huy)
          rcases glueInK_avoid_eq b hb hu hv hyK hk₃ huk₃ hvk₃ hy_ne_k3 huv with rfl | rfl
          · exact ih w'.length hlen' w' le_rfl
          · exact hstep.2
        · have hr2_uy : glueR2 b hb π₂ u y := by
            rcases hstep.2 with h1 | h2
            · exact absurd hyN (glueR1_not_inN b hb h1).2
            · exact h2
          rcases glue_walk_from_N b hb hyN w' with hr2_yv | ⟨k, w'', hkK, hyk, hlen''⟩
          · exact Or.inr (glueR2_trans b hb hr2_uy hr2_yv)
          · have hr2_uk : glueR2 b hb π₂ u k := glueR2_trans b hb hr2_uy hyk
            have hk_ne_k3 : k ≠ k₃ := fun heq => havoid (heq ▸ glueR2_reachable b hb hr2_uk)
            rcases glueInK_avoid_eq b hb hu hv hkK hk₃ huk₃ hvk₃ hk_ne_k3 huv with rfl | rfl
            · exact ih w''.length (lt_of_le_of_lt hlen'' hlen') w'' le_rfl
            · exact Or.inr hr2_uk
        · have hr1_uy : glueR1 b hb π₁ u y := by
            rcases hstep.2 with h1 | h2
            · exact h1
            · exact absurd hyO (glueR2_not_inO b hb h2).2
          rcases glue_walk_from_O b hb hyO w' with hr1_yv | ⟨k, w'', hkK, hyk, hlen''⟩
          · exact Or.inl (glueR1_trans b hb hr1_uy hr1_yv)
          · have hr1_uk : glueR1 b hb π₁ u k := glueR1_trans b hb hr1_uy hyk
            have hk_ne_k3 : k ≠ k₃ := fun heq => havoid (heq ▸ glueR1_reachable b hb hr1_uk)
            rcases glueInK_avoid_eq b hb hu hv hkK hk₃ huk₃ hvk₃ hk_ne_k3 huv with rfl | rfl
            · exact ih w''.length (lt_of_le_of_lt hlen'' hlen') w'' le_rfl
            · exact Or.inl hr1_uk

private theorem glueR1_to_rep {π₁ : NCPartition (2 * b)} {u v : Fin (2 * (b + 1) + 1)}
    (h : glueR1 b hb π₁ u v) : π₁.rep (glueIdx1 b hb u) = π₁.rep (glueIdx1 b hb v) := by
  obtain ⟨i₁, i₂, rfl, rfl, heq⟩ := h
  rwa [glueIdx1_glueE1, glueIdx1_glueE1]

private theorem glueR2_to_rep {π₂ : NCPartition 6} {u v : Fin (2 * (b + 1) + 1)}
    (h : glueR2 b hb π₂ u v) : π₂.rep (glueIdx2 b u) = π₂.rep (glueIdx2 b v) := by
  obtain ⟨j₁, j₂, rfl, rfl, heq⟩ := h
  rwa [glueIdx2_glueE2, glueIdx2_glueE2]

private theorem glue_inK_idx_eq {u : Fin (2 * (b + 1) + 1)} (hu : glueInK b hb u) :
    (glueIdx1 b hb u).val = glueIdxK b u ∧ (glueIdx2 b u).val = glueIdxK b u := by
  rcases hu with rfl | rfl | rfl
  · have h1 : glueIdx1 b hb (glueK_A b hb) = ⟨0, by omega⟩ := by
      dsimp only [glueIdx1, glueK_A]; rw [dite_eq_left rfl]
    have h2 : glueIdx2 b (glueK_A b hb) = 0 := by
      dsimp only [glueIdx2, glueK_A]; rw [dite_eq_left rfl]
    have hk : glueIdxK b (glueK_A b hb) = 0 := by simp [glueIdxK, glueK_A]
    simp [h1, h2, hk]
  · have hnz : (glueK_Z b).val ≠ 0 := by simp [glueK_Z]
    have hL : (glueK_Z b).val = 2 * (b + 1) := by simp [glueK_Z]
    have h1 : glueIdx1 b hb (glueK_Z b) = ⟨1, by omega⟩ := by
      dsimp only [glueIdx1]; rw [dite_eq_right hnz, dite_eq_left hL]
    have h2 : glueIdx2 b (glueK_Z b) = 1 := by
      dsimp only [glueIdx2]; rw [dite_eq_right hnz, dite_eq_left hL]
    have hk : glueIdxK b (glueK_Z b) = 1 := by
      dsimp only [glueIdxK]; simp [hL]
    simp [h1, h2, hk]
  · have hnz : (glueK_B b hb).val ≠ 0 := by simp [glueK_B]
    have hnL : (glueK_B b hb).val ≠ 2 * (b + 1) := by simp [glueK_B]; omega
    have h4 : 4 ≤ (glueK_B b hb).val := by simp [glueK_B]
    have hle4 : (glueK_B b hb).val ≤ 4 := by simp [glueK_B]
    have h1 : glueIdx1 b hb (glueK_B b hb) = ⟨2, by omega⟩ := by
      dsimp only [glueIdx1]; rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left h4]; rfl
    have h2 : glueIdx2 b (glueK_B b hb) = 2 := by
      dsimp only [glueIdx2]
      rw [dite_eq_right hnz, dite_eq_right hnL, dite_eq_left hle4]
      apply Fin.ext; simp [glueK_B]
    have hk : glueIdxK b (glueK_B b hb) = 2 := by
      dsimp only [glueIdxK]; simp [glueK_B, show ¬ 4 = 2 * (b + 1) by omega]
    simp [h1, h2, hk]

section
include hb
private theorem glueInN_idx2_eq {u : Fin (2 * (b + 1) + 1)} (hu : glueInN b u) :
    (glueIdx2 b u).val = 6 - u.val := by
  obtain ⟨h1, h3⟩ := hu
  have hne0 : u.val ≠ 0 := by omega
  have hneL : u.val ≠ 2 * (b + 1) := by omega
  have hle4 : u.val ≤ 4 := by omega
  dsimp only [glueIdx2]
  rw [dite_eq_right hne0, dite_eq_right hneL, dite_eq_left hle4]
end

private theorem glueInO_idx1_eq {u : Fin (2 * (b + 1) + 1)} (hu : glueInO b u) :
    (glueIdx1 b hb u).val = u.val - 2 := by
  obtain ⟨h5, hlt⟩ := hu
  have hne0 : u.val ≠ 0 := by omega
  have hneL : u.val ≠ 2 * (b + 1) := by omega
  have h4 : 4 ≤ u.val := by omega
  dsimp only [glueIdx1]
  rw [dite_eq_right hne0, dite_eq_right hneL, dite_eq_left h4]

private theorem glueR1_AB_OZ_imp_AZ {π₁ : NCPartition (2 * b)}
    (hAB : glueR1 b hb π₁ (glueK_A b hb) (glueK_B b hb))
    {o : Fin (2 * (b + 1) + 1)} (ho : glueInO b o)
    (hOZ : glueR1 b hb π₁ o (glueK_Z b)) :
    glueR1 b hb π₁ (glueK_A b hb) (glueK_Z b) := by
  have h1 := glueR1_to_rep b hb hAB
  have h2 := glueR1_to_rep b hb hOZ
  have hA1 : glueIdx1 b hb (glueK_A b hb) = ⟨0, by omega⟩ := by
    apply Fin.ext; rw [(glue_inK_idx_eq b hb (Or.inl rfl)).1, glueIdxK_A]
  have hZ1 : glueIdx1 b hb (glueK_Z b) = ⟨1, by omega⟩ := by
    apply Fin.ext; rw [(glue_inK_idx_eq b hb (Or.inr (Or.inl rfl))).1, glueIdxK_Z]
  have hB1 : glueIdx1 b hb (glueK_B b hb) = ⟨2, by omega⟩ := by
    apply Fin.ext; rw [(glue_inK_idx_eq b hb (Or.inr (Or.inr rfl))).1, glueIdxK_B]
  have ho1 : 3 ≤ (glueIdx1 b hb o).val := by
    rw [glueInO_idx1_eq b hb ho]; exact Nat.le_sub_of_add_le ho.1
  rw [hA1, hB1] at h1
  rw [hZ1] at h2
  have heq := π₁.nonCrossing ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (glueIdx1 b hb o)
    (Fin.lt_def.mpr (by dsimp only; omega))
    (Fin.lt_def.mpr (by dsimp only; omega))
    (Fin.lt_def.mpr (by dsimp only; omega))
    h1 h2.symm
  have hnz1 : (⟨1, by omega⟩ : Fin (2 * b)).val ≠ 0 := by dsimp only; omega
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    by dsimp only [glueK_A, glueE1]; rw [dite_eq_left rfl],
    by dsimp only [glueK_Z, glueE1]; rw [dite_eq_right hnz1, dite_eq_left rfl],
    heq⟩

private theorem glueR2_AB_NZ_imp_AZ {π₂ : NCPartition 6}
    (hAB : glueR2 b hb π₂ (glueK_A b hb) (glueK_B b hb))
    {n : Fin (2 * (b + 1) + 1)} (hn : glueInN b n)
    (hNZ : glueR2 b hb π₂ n (glueK_Z b)) :
    glueR2 b hb π₂ (glueK_A b hb) (glueK_Z b) := by
  have h1 := glueR2_to_rep b hb hAB
  have h2 := glueR2_to_rep b hb hNZ
  have hA2 : glueIdx2 b (glueK_A b hb) = 0 := by
    apply Fin.ext; rw [(glue_inK_idx_eq b hb (Or.inl rfl)).2, glueIdxK_A]; rfl
  have hZ2 : glueIdx2 b (glueK_Z b) = 1 := by
    apply Fin.ext; rw [(glue_inK_idx_eq b hb (Or.inr (Or.inl rfl))).2, glueIdxK_Z]; rfl
  have hB2 : glueIdx2 b (glueK_B b hb) = 2 := by
    apply Fin.ext; rw [(glue_inK_idx_eq b hb (Or.inr (Or.inr rfl))).2, glueIdxK_B]; rfl
  have hn2 : 3 ≤ (glueIdx2 b n).val := by
    rw [glueInN_idx2_eq b hb hn]; have := hn.2; omega
  rw [hA2, hB2] at h1
  rw [hZ2] at h2
  have heq := π₂.nonCrossing 0 1 2 (glueIdx2 b n)
    (by decide) (by decide) (Fin.lt_def.mpr (by omega)) h1 h2.symm
  exact ⟨0, 1, glueE2_0 b hb, glueE2_1 b hb, heq⟩

private theorem glue_AB_avoid_Z_summary {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {u v : Fin (2 * (b + 1) + 1)}
    (huA : (glueGraph b hb π₁ π₂).Reachable (glueK_A b hb) u)
    (huB : (glueGraph b hb π₁ π₂).Reachable (glueK_B b hb) u)
    (hdisj : ¬ (glueGraph b hb π₁ π₂).Reachable u v)
    (hvZ : (glueGraph b hb π₁ π₂).Reachable v (glueK_Z b)) :
    (∀ w, (glueGraph b hb π₁ π₂).Reachable v w →
      ¬ glueInO b w ∧ (glueInN b w → glueR2 b hb π₂ w (glueK_Z b))) ∨
    (∀ w, (glueGraph b hb π₁ π₂).Reachable v w →
      ¬ glueInN b w ∧ (glueInO b w → glueR1 b hb π₁ w (glueK_Z b))) := by
  have hnAZ : ¬ (glueGraph b hb π₁ π₂).Reachable (glueK_A b hb) (glueK_Z b) :=
    fun h => hdisj (huA.symm.trans (h.trans hvZ.symm))
  have hnBZ : ¬ (glueGraph b hb π₁ π₂).Reachable (glueK_B b hb) (glueK_Z b) :=
    fun h => hdisj (huB.symm.trans (h.trans hvZ.symm))
  have hAB : glueR1 b hb π₁ (glueK_A b hb) (glueK_B b hb) ∨
      glueR2 b hb π₂ (glueK_A b hb) (glueK_B b hb) :=
    glue_walk_K_avoid b hb
      (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      (by simp [glueK_A, glueK_Z, Fin.ext_iff])
      (by simp [glueK_B, glueK_Z, Fin.ext_iff]; omega)
      (huA.trans huB.symm) hnAZ
  rcases hAB with hR1 | hR2
  · left
    intro w hvw
    have hwZ : (glueGraph b hb π₁ π₂).Reachable w (glueK_Z b) := hvw.symm.trans hvZ
    refine ⟨?_, ?_⟩
    · intro hwO
      rcases hwZ with ⟨walk⟩
      rcases glue_walk_from_O b hb hwO walk with h1 | ⟨k, w', hkK, hwk, _⟩
      · exact hnAZ (glueR1_reachable b hb (glueR1_AB_OZ_imp_AZ b hb hR1 hwO h1))
      · have hwk' : glueR1 b hb π₁ w (glueK_Z b) := by
          have hk_reach : (glueGraph b hb π₁ π₂).Reachable k (glueK_Z b) := ⟨w'⟩
          rcases hkK with rfl | rfl | rfl
          · exact absurd hk_reach hnAZ
          · exact hwk
          · exact absurd hk_reach hnBZ
        exact hnAZ (glueR1_reachable b hb (glueR1_AB_OZ_imp_AZ b hb hR1 hwO hwk'))
    · intro hwN
      rcases hwZ with ⟨walk⟩
      rcases glue_walk_from_N b hb hwN walk with h2 | ⟨k, w', hkK, hwk, _⟩
      · exact h2
      · have hk_reach : (glueGraph b hb π₁ π₂).Reachable k (glueK_Z b) := ⟨w'⟩
        rcases hkK with rfl | rfl | rfl
        · exact absurd hk_reach hnAZ
        · exact hwk
        · exact absurd hk_reach hnBZ
  · right
    intro w hvw
    have hwZ : (glueGraph b hb π₁ π₂).Reachable w (glueK_Z b) := hvw.symm.trans hvZ
    refine ⟨?_, ?_⟩
    · intro hwN
      rcases hwZ with ⟨walk⟩
      rcases glue_walk_from_N b hb hwN walk with h2 | ⟨k, w', hkK, hwk, _⟩
      · exact hnAZ (glueR2_reachable b hb (glueR2_AB_NZ_imp_AZ b hb hR2 hwN h2))
      · have hwk' : glueR2 b hb π₂ w (glueK_Z b) := by
          have hk_reach : (glueGraph b hb π₁ π₂).Reachable k (glueK_Z b) := ⟨w'⟩
          rcases hkK with rfl | rfl | rfl
          · exact absurd hk_reach hnAZ
          · exact hwk
          · exact absurd hk_reach hnBZ
        exact hnAZ (glueR2_reachable b hb (glueR2_AB_NZ_imp_AZ b hb hR2 hwN hwk'))
    · intro hwO
      rcases hwZ with ⟨walk⟩
      rcases glue_walk_from_O b hb hwO walk with h1 | ⟨k, w', hkK, hwk, _⟩
      · exact h1
      · have hk_reach : (glueGraph b hb π₁ π₂).Reachable k (glueK_Z b) := ⟨w'⟩
        rcases hkK with rfl | rfl | rfl
        · exact absurd hk_reach hnAZ
        · exact hwk
        · exact absurd hk_reach hnBZ

private theorem glue_pi1_cross_contra {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {u₁ u₂ s t : Fin (2 * (b + 1) + 1)}
    (hu₁ : glueInK b hb u₁) (hu₂ : glueInK b hb u₂)
    (hs : glueInO b s) (ht : glueInO b t)
    (h12 : glueIdxK b u₁ < glueIdxK b u₂) (hst : s.val < t.val)
    (hr1 : glueR1 b hb π₁ u₁ s) (hr2 : glueR1 b hb π₁ u₂ t) :
    (glueGraph b hb π₁ π₂).Reachable u₁ u₂ := by
  have hs1 := glueInO_idx1_eq b hb hs
  have ht1 := glueInO_idx1_eq b hb ht
  have hiu1 := (glue_inK_idx_eq b hb hu₁).1
  have hiu2 := (glue_inK_idx_eq b hb hu₂).1
  have hku2 := glueInK_idx_le_two b hb hu₂
  have hs5 := hs.1
  have heq := π₁.nonCrossing (glueIdx1 b hb u₁) (glueIdx1 b hb u₂) (glueIdx1 b hb s) (glueIdx1 b hb t)
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (glueR1_to_rep b hb hr1) (glueR1_to_rep b hb hr2)
  exact glueR1_reachable b hb ⟨glueIdx1 b hb u₁, glueIdx1 b hb u₂,
    glue_inK_eq_E1 b hb hu₁, glue_inK_eq_E1 b hb hu₂, heq⟩

private theorem glue_pi2_cross_contra {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {u₁ u₂ s q : Fin (2 * (b + 1) + 1)}
    (hu₁ : glueInK b hb u₁) (hu₂ : glueInK b hb u₂)
    (hs : glueInN b s ∨ s = glueK_B b hb) (hq : glueInN b q)
    (h12 : glueIdxK b u₁ < glueIdxK b u₂) (hqs : q.val < s.val)
    (hr1 : glueR2 b hb π₂ u₁ s) (hr2 : glueR2 b hb π₂ u₂ q) :
    (glueGraph b hb π₁ π₂).Reachable u₁ u₂ := by
  by_cases hsu2 : s = u₂
  · subst hsu2; exact glueR2_reachable b hb hr1
  · have hiu1 := (glue_inK_idx_eq b hb hu₁).2
    have hiu2 := (glue_inK_idx_eq b hb hu₂).2
    have hku2 := glueInK_idx_le_two b hb hu₂
    have hq2 := glueInN_idx2_eq b hb hq
    have hs2 : (glueIdx2 b s).val = 6 - s.val := by
      rcases hs with hsN | rfl
      · exact glueInN_idx2_eq b hb hsN
      · rw [(glue_inK_idx_eq b hb (Or.inr (Or.inr rfl))).2, glueIdxK_B]; simp [glueK_B]
    have hs_le4 : s.val ≤ 4 := by
      rcases hs with ⟨_, hs3⟩ | rfl
      · omega
      · simp [glueK_B]
    have hlt_u2_s : (glueIdx2 b u₂).val < (glueIdx2 b s).val := by
      rcases hs with ⟨_, hs3⟩ | rfl
      · omega
      · have hne_idx : glueIdxK b u₂ ≠ glueIdxK b (glueK_B b hb) :=
          fun heq => hsu2 (glueInK_idx_inj b hb hu₂ (Or.inr (Or.inr rfl)) heq).symm
        rw [glueIdxK_B] at hne_idx
        rw [(glue_inK_idx_eq b hb (Or.inr (Or.inr rfl))).2, glueIdxK_B]
        omega
    have hq_ge1 : 1 ≤ q.val := hq.1
    have heq := π₂.nonCrossing (glueIdx2 b u₁) (glueIdx2 b u₂) (glueIdx2 b s) (glueIdx2 b q)
      (Fin.lt_def.mpr (by omega))
      (Fin.lt_def.mpr hlt_u2_s)
      (Fin.lt_def.mpr (by omega))
      (glueR2_to_rep b hb hr1) (glueR2_to_rep b hb hr2)
    exact glueR2_reachable b hb ⟨glueIdx2 b u₁, glueIdx2 b u₂,
      glue_inK_eq_E2 b hb hu₁, glue_inK_eq_E2 b hb hu₂, heq⟩

private theorem glue_pi2_pure {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {p q s t : Fin (2 * (b + 1) + 1)}
    (hp : glueInN b p) (hq : glueInN b q) (hs : glueInN b s) (ht : glueInN b t)
    (hpq : p.val < q.val) (hqs : q.val < s.val) (hst : s.val < t.val)
    (hps : glueR2 b hb π₂ p s) (hqt : glueR2 b hb π₂ q t) :
    (glueGraph b hb π₁ π₂).Reachable p q := by
  have hp2 := glueInN_idx2_eq b hb hp
  have hq2 := glueInN_idx2_eq b hb hq
  have hs2 := glueInN_idx2_eq b hb hs
  have ht2 := glueInN_idx2_eq b hb ht
  have ht_le := ht.2
  have heq := π₂.nonCrossing (glueIdx2 b t) (glueIdx2 b s)
    (glueIdx2 b q) (glueIdx2 b p)
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (glueR2_to_rep b hb hqt).symm (glueR2_to_rep b hb hps).symm
  exact glueR2_reachable b hb ⟨glueIdx2 b p, glueIdx2 b q,
    glue_inN_eq_E2 b hb hp, glue_inN_eq_E2 b hb hq,
    (glueR2_to_rep b hb hps).trans (heq.symm.trans (glueR2_to_rep b hb hqt).symm)⟩

private theorem glue_pi2_N_left {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {p q s kq : Fin (2 * (b + 1) + 1)}
    (hp : glueInN b p) (hq : glueInN b q) (hs : glueInN b s) (hkq : glueInK b hb kq)
    (hpq : p.val < q.val) (hqs : q.val < s.val)
    (hps : glueR2 b hb π₂ p s) (hkqq : glueR2 b hb π₂ kq q) :
    (glueGraph b hb π₁ π₂).Reachable p kq := by
  have hp2 := glueInN_idx2_eq b hb hp
  have hq2 := glueInN_idx2_eq b hb hq
  have hs2 := glueInN_idx2_eq b hb hs
  have hk2 := (glue_inK_idx_eq b hb hkq).2
  have hkle := glueInK_idx_le_two b hb hkq
  have hs_le := hs.2
  have heq := π₂.nonCrossing (glueIdx2 b kq) (glueIdx2 b s)
    (glueIdx2 b q) (glueIdx2 b p)
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (glueR2_to_rep b hb hkqq) (glueR2_to_rep b hb hps).symm
  exact glueR2_reachable b hb ⟨glueIdx2 b p, glueIdx2 b kq,
    glue_inN_eq_E2 b hb hp, glue_inK_eq_E2 b hb hkq,
    (glueR2_to_rep b hb hps).trans heq.symm⟩

private theorem glue_pi2_N_right {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {ks q s t : Fin (2 * (b + 1) + 1)}
    (hks : glueInK b hb ks) (hq : glueInN b q) (hs : glueInN b s) (ht : glueInN b t)
    (hqs : q.val < s.val) (hst : s.val < t.val)
    (hkss : glueR2 b hb π₂ ks s) (hqt : glueR2 b hb π₂ q t) :
    (glueGraph b hb π₁ π₂).Reachable ks q := by
  have hq2 := glueInN_idx2_eq b hb hq
  have hs2 := glueInN_idx2_eq b hb hs
  have ht2 := glueInN_idx2_eq b hb ht
  have hk2 := (glue_inK_idx_eq b hb hks).2
  have hkle := glueInK_idx_le_two b hb hks
  have ht_le := ht.2
  have heq := π₂.nonCrossing (glueIdx2 b ks) (glueIdx2 b t)
    (glueIdx2 b s) (glueIdx2 b q)
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (glueR2_to_rep b hb hkss) (glueR2_to_rep b hb hqt).symm
  exact glueR2_reachable b hb ⟨glueIdx2 b ks, glueIdx2 b q,
    glue_inK_eq_E2 b hb hks, glue_inN_eq_E2 b hb hq,
    heq.trans (glueR2_to_rep b hb hqt).symm⟩

private theorem glue_pi1_pure {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {p q s t : Fin (2 * (b + 1) + 1)}
    (hp : glueInO b p) (hq : glueInO b q) (hs : glueInO b s) (ht : glueInO b t)
    (hpq : p.val < q.val) (hqs : q.val < s.val) (hst : s.val < t.val)
    (hps : glueR1 b hb π₁ p s) (hqt : glueR1 b hb π₁ q t) :
    (glueGraph b hb π₁ π₂).Reachable p q := by
  have hp1 := glueInO_idx1_eq b hb hp
  have hq1 := glueInO_idx1_eq b hb hq
  have hs1 := glueInO_idx1_eq b hb hs
  have ht1 := glueInO_idx1_eq b hb ht
  have hp5 := hp.1
  have heq := π₁.nonCrossing (glueIdx1 b hb p) (glueIdx1 b hb q)
    (glueIdx1 b hb s) (glueIdx1 b hb t)
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (glueR1_to_rep b hb hps) (glueR1_to_rep b hb hqt)
  exact glueR1_reachable b hb ⟨glueIdx1 b hb p, glueIdx1 b hb q,
    glue_inO_eq_E1 b hb hp, glue_inO_eq_E1 b hb hq, heq⟩

private theorem glue_pi1_O_left {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {p q s kq : Fin (2 * (b + 1) + 1)}
    (hp : glueInO b p) (hq : glueInO b q) (hs : glueInO b s) (hkq : glueInK b hb kq)
    (hpq : p.val < q.val) (hqs : q.val < s.val)
    (hps : glueR1 b hb π₁ p s) (hkqq : glueR1 b hb π₁ kq q) :
    (glueGraph b hb π₁ π₂).Reachable kq p := by
  have hp1 := glueInO_idx1_eq b hb hp
  have hq1 := glueInO_idx1_eq b hb hq
  have hs1 := glueInO_idx1_eq b hb hs
  have hk1 := (glue_inK_idx_eq b hb hkq).1
  have hkle := glueInK_idx_le_two b hb hkq
  have hp5 := hp.1
  have heq := π₁.nonCrossing (glueIdx1 b hb kq) (glueIdx1 b hb p)
    (glueIdx1 b hb q) (glueIdx1 b hb s)
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (glueR1_to_rep b hb hkqq) (glueR1_to_rep b hb hps)
  exact glueR1_reachable b hb ⟨glueIdx1 b hb kq, glueIdx1 b hb p,
    glue_inK_eq_E1 b hb hkq, glue_inO_eq_E1 b hb hp, heq⟩

private theorem glue_pi1_O_right {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {ks q s t : Fin (2 * (b + 1) + 1)}
    (hks : glueInK b hb ks) (hq : glueInO b q) (hs : glueInO b s) (ht : glueInO b t)
    (hqs : q.val < s.val) (hst : s.val < t.val)
    (hkss : glueR1 b hb π₁ ks s) (hqt : glueR1 b hb π₁ q t) :
    (glueGraph b hb π₁ π₂).Reachable ks q := by
  have hq1 := glueInO_idx1_eq b hb hq
  have hs1 := glueInO_idx1_eq b hb hs
  have ht1 := glueInO_idx1_eq b hb ht
  have hk1 := (glue_inK_idx_eq b hb hks).1
  have hkle := glueInK_idx_le_two b hb hks
  have hq5 := hq.1
  have heq := π₁.nonCrossing (glueIdx1 b hb ks) (glueIdx1 b hb q)
    (glueIdx1 b hb s) (glueIdx1 b hb t)
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega))
    (glueR1_to_rep b hb hkss) (glueR1_to_rep b hb hqt)
  exact glueR1_reachable b hb ⟨glueIdx1 b hb ks, glueIdx1 b hb q,
    glue_inK_eq_E1 b hb hks, glue_inO_eq_E1 b hb hq, heq⟩

private theorem glue_AB_Z_no_NO {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {cAB cZ wN wO : Fin (2 * (b + 1) + 1)}
    (hA : (glueGraph b hb π₁ π₂).Reachable (glueK_A b hb) cAB)
    (hB : (glueGraph b hb π₁ π₂).Reachable (glueK_B b hb) cAB)
    (hdisj : ¬ (glueGraph b hb π₁ π₂).Reachable cAB cZ)
    (hZ : (glueGraph b hb π₁ π₂).Reachable cZ (glueK_Z b))
    (hN : glueInN b wN) (hwN : (glueGraph b hb π₁ π₂).Reachable cZ wN)
    (hO : glueInO b wO) (hwO : (glueGraph b hb π₁ π₂).Reachable cZ wO) : False := by
  rcases glue_AB_avoid_Z_summary b hb hA hB hdisj hZ with hL | hR
  · exact (hL wO hwO).1 hO
  · exact (hR wN hwN).1 hN

private theorem glue_reach_inO_to_K {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {x y : Fin (2 * (b + 1) + 1)} (hx : glueInO b x) (hy : ¬ glueInO b y)
    (hreach : (glueGraph b hb π₁ π₂).Reachable x y) :
    ∃ k : Fin (2 * (b + 1) + 1), glueInK b hb k ∧ glueR1 b hb π₁ x k ∧
      (glueGraph b hb π₁ π₂).Reachable k y := by
  rcases hreach with ⟨w⟩
  rcases glue_walk_from_O b hb hx w with h1 | ⟨k, w', hkK, hxk, _⟩
  · have hyK : glueInK b hb y := by
      rcases glue_partition b hb y with hK | hN | hO
      · exact hK
      · exact absurd hN (glueR1_not_inN b hb h1).2
      · exact absurd hO hy
    exact ⟨y, hyK, h1, SimpleGraph.Reachable.refl y⟩
  · exact ⟨k, hkK, hxk, ⟨w'⟩⟩

private theorem glue_reach_inN_to_K {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {x y : Fin (2 * (b + 1) + 1)} (hx : glueInN b x) (hy : ¬ glueInN b y)
    (hreach : (glueGraph b hb π₁ π₂).Reachable x y) :
    ∃ k : Fin (2 * (b + 1) + 1), glueInK b hb k ∧ glueR2 b hb π₂ x k ∧
      (glueGraph b hb π₁ π₂).Reachable k y := by
  rcases hreach with ⟨w⟩
  rcases glue_walk_from_N b hb hx w with h2 | ⟨k, w', hkK, hxk, _⟩
  · have hyK : glueInK b hb y := by
      rcases glue_partition b hb y with hK | hN | hO
      · exact hK
      · exact absurd hN hy
      · exact absurd hO (glueR2_not_inO b hb h2).2
    exact ⟨y, hyK, h2, SimpleGraph.Reachable.refl y⟩
  · exact ⟨k, hkK, hxk, ⟨w'⟩⟩

private theorem glue_reach_inO_both {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {x y : Fin (2 * (b + 1) + 1)} (hx : glueInO b x) (hy : glueInO b y)
    (hreach : (glueGraph b hb π₁ π₂).Reachable x y) :
    glueR1 b hb π₁ x y ∨
    ∃ kx ky : Fin (2 * (b + 1) + 1), glueInK b hb kx ∧ glueInK b hb ky ∧
      glueR1 b hb π₁ x kx ∧ glueR1 b hb π₁ y ky ∧
      (glueGraph b hb π₁ π₂).Reachable x kx ∧ (glueGraph b hb π₁ π₂).Reachable x ky := by
  obtain ⟨w⟩ := id hreach
  rcases glue_walk_from_O b hb hx w with h1 | ⟨kx, wx, hkxK, hxk, _⟩
  · exact Or.inl h1
  · right
    obtain ⟨w_rev⟩ := hreach.symm
    rcases glue_walk_from_O b hb hy w_rev with h2 | ⟨ky, wy, hkyK, hyk, _⟩
    · exact ⟨kx, kx, hkxK, hkxK, hxk, glueR1_trans b hb h2 hxk,
        glueR1_reachable b hb hxk, glueR1_reachable b hb hxk⟩
    · exact ⟨kx, ky, hkxK, hkyK, hxk, hyk,
        glueR1_reachable b hb hxk, hreach.trans (glueR1_reachable b hb hyk)⟩

private theorem glue_reach_inN_both {π₁ : NCPartition (2 * b)} {π₂ : NCPartition 6}
    {x y : Fin (2 * (b + 1) + 1)} (hx : glueInN b x) (hy : glueInN b y)
    (hreach : (glueGraph b hb π₁ π₂).Reachable x y) :
    glueR2 b hb π₂ x y ∨
    ∃ kx ky : Fin (2 * (b + 1) + 1), glueInK b hb kx ∧ glueInK b hb ky ∧
      glueR2 b hb π₂ x kx ∧ glueR2 b hb π₂ y ky ∧
      (glueGraph b hb π₁ π₂).Reachable x kx ∧ (glueGraph b hb π₁ π₂).Reachable x ky := by
  obtain ⟨w⟩ := id hreach
  rcases glue_walk_from_N b hb hx w with h2 | ⟨kx, wx, hkxK, hxk, _⟩
  · exact Or.inl h2
  · right
    obtain ⟨w_rev⟩ := hreach.symm
    rcases glue_walk_from_N b hb hy w_rev with h2' | ⟨ky, wy, hkyK, hyk, _⟩
    · exact ⟨kx, kx, hkxK, hkxK, hxk, glueR2_trans b hb h2' hxk,
        glueR2_reachable b hb hxk, glueR2_reachable b hb hxk⟩
    · exact ⟨kx, ky, hkxK, hkyK, hxk, hyk,
        glueR2_reachable b hb hxk, hreach.trans (glueR2_reachable b hb hyk)⟩

private theorem glueGraph_nonCrossing (π₁ : NCPartition (2 * b)) (π₂ : NCPartition 6) :
    ∀ p q s t : Fin (2 * (b + 1)), p < q → q < s → s < t →
      (glueGraph b hb π₁ π₂).Reachable p.castSucc s.castSucc →
      (glueGraph b hb π₁ π₂).Reachable q.castSucc t.castSucc →
      (glueGraph b hb π₁ π₂).Reachable p.castSucc q.castSucc := by
  intro p q s t hpq hqs hst hps hqt
  by_contra hdisj
  let H := glueGraph b hb π₁ π₂
  change H.Reachable p.castSucc s.castSucc at hps
  change H.Reachable q.castSucc t.castSucc at hqt
  change ¬ H.Reachable p.castSucc q.castSucc at hdisj
  have hpq_val : p.castSucc.val < q.castSucc.val := hpq
  have hqs_val : q.castSucc.val < s.castSucc.val := hqs
  have hst_val : s.castSucc.val < t.castSucc.val := hst
  have hnot_C : ∀ {x y : Fin (2 * (b + 1) + 1)},
      H.Reachable p.castSucc x → H.Reachable q.castSucc y → x ≠ y :=
    fun hx hy heq => hdisj (hx.trans (heq ▸ hy.symm))
  have hK_ne_idx : ∀ {x y : Fin (2 * (b + 1) + 1)},
      glueInK b hb x → glueInK b hb y →
      H.Reachable p.castSucc x → H.Reachable q.castSucc y →
      glueIdxK b x ≠ glueIdxK b y :=
    fun hxK hyK hx hy h => hnot_C hx hy (glueInK_idx_inj b hb hxK hyK h)
  have hcross_K_pi2_12 : ∀ {k₁ k₂ x₁ x₂ : Fin (2 * (b + 1) + 1)},
      glueInK b hb k₁ → glueInK b hb k₂ → glueInN b x₁ → glueInN b x₂ →
      H.Reachable p.castSucc k₁ → H.Reachable q.castSucc k₂ →
      x₂.val < x₁.val → glueR2 b hb π₂ k₁ x₁ → glueR2 b hb π₂ k₂ x₂ →
      glueIdxK b k₂ < glueIdxK b k₁ := by
    intro k₁ k₂ x₁ x₂ hk1 hk2 hx1 hx2 hr1 hr2 hx21 h21 h22
    have hne := hK_ne_idx hk1 hk2 hr1 hr2
    by_contra hnot
    have hlt : glueIdxK b k₁ < glueIdxK b k₂ := by omega
    exact hdisj (hr1.trans
      ((glue_pi2_cross_contra (π₁ := π₁) b hb hk1 hk2 (Or.inl hx1) hx2 hlt hx21 h21 h22).trans
        hr2.symm))
  have hcross_K_pi2_21 : ∀ {k₁ k₂ x₁ x₂ : Fin (2 * (b + 1) + 1)},
      glueInK b hb k₁ → glueInK b hb k₂ → glueInN b x₁ → glueInN b x₂ →
      H.Reachable p.castSucc k₁ → H.Reachable q.castSucc k₂ →
      x₁.val < x₂.val → glueR2 b hb π₂ k₁ x₁ → glueR2 b hb π₂ k₂ x₂ →
      glueIdxK b k₁ < glueIdxK b k₂ := by
    intro k₁ k₂ x₁ x₂ hk1 hk2 hx1 hx2 hr1 hr2 hx12 h21 h22
    have hne := hK_ne_idx hk1 hk2 hr1 hr2
    by_contra hnot
    have hlt : glueIdxK b k₂ < glueIdxK b k₁ := by omega
    exact hdisj (hr1.trans
      ((glue_pi2_cross_contra (π₁ := π₁) b hb hk2 hk1 (Or.inl hx2) hx1 hlt hx12 h22 h21).symm.trans
        hr2.symm))
  have hcross_K_pi1_12 : ∀ {k₁ k₂ x₁ x₂ : Fin (2 * (b + 1) + 1)},
      glueInK b hb k₁ → glueInK b hb k₂ → glueInO b x₁ → glueInO b x₂ →
      H.Reachable p.castSucc k₁ → H.Reachable q.castSucc k₂ →
      x₁.val < x₂.val → glueR1 b hb π₁ k₁ x₁ → glueR1 b hb π₁ k₂ x₂ →
      glueIdxK b k₂ < glueIdxK b k₁ := by
    intro k₁ k₂ x₁ x₂ hk1 hk2 hx1 hx2 hr1 hr2 hx12 h11 h12
    have hne := hK_ne_idx hk1 hk2 hr1 hr2
    by_contra hnot
    have hlt : glueIdxK b k₁ < glueIdxK b k₂ := by omega
    exact hdisj (hr1.trans
      ((glue_pi1_cross_contra (π₂ := π₂) b hb hk1 hk2 hx1 hx2 hlt hx12 h11 h12).trans hr2.symm))
  have hcross_K_pi1_21 : ∀ {k₁ k₂ x₁ x₂ : Fin (2 * (b + 1) + 1)},
      glueInK b hb k₁ → glueInK b hb k₂ → glueInO b x₁ → glueInO b x₂ →
      H.Reachable p.castSucc k₁ → H.Reachable q.castSucc k₂ →
      x₂.val < x₁.val → glueR1 b hb π₁ k₁ x₁ → glueR1 b hb π₁ k₂ x₂ →
      glueIdxK b k₁ < glueIdxK b k₂ := by
    intro k₁ k₂ x₁ x₂ hk1 hk2 hx1 hx2 hr1 hr2 hx21 h11 h12
    have hne := hK_ne_idx hk1 hk2 hr1 hr2
    by_contra hnot
    have hlt : glueIdxK b k₂ < glueIdxK b k₁ := by omega
    exact hdisj (hr1.trans
      ((glue_pi1_cross_contra (π₂ := π₂) b hb hk2 hk1 hx2 hx1 hlt hx21 h12 h11).symm.trans
        hr2.symm))
  by_cases ht4 : t.val ≤ 4
  · -- Case 1: p < q < s < t ≤ 4
    have hqN : glueInN b q.castSucc := ⟨by simp; omega, by simp; omega⟩
    have hsN : glueInN b s.castSucc := ⟨by simp; omega, by simp; omega⟩
    by_cases hp0 : p.val = 0
    · have hpA : p.castSucc = glueK_A b hb := Fin.ext (by simp [glueK_A, hp0])
      obtain ⟨ks, hksK, hsks, _⟩ :=
        glue_reach_inN_to_K b hb hsN (by rw [hpA]; simp [glueInN, glueK_A]) hps.symm
      have hks_r2 : glueR2 b hb π₂ ks s.castSucc := glueR2_symm b hb hsks
      have hks_reach : H.Reachable p.castSucc ks := hps.trans (glueR2_reachable b hb hsks)
      have hks_le := glueInK_idx_le_two b hb hksK
      by_cases ht4' : t.val = 4
      · -- Subcase 1b: p = kA, t = kB
        have htB : t.castSucc = glueK_B b hb := Fin.ext (by simp [glueK_B, ht4'])
        obtain ⟨kq, hkqK, hqkq, _⟩ :=
          glue_reach_inN_to_K b hb hqN (by rw [htB]; simp [glueInN, glueK_B]) hqt
        have hkq_r2 : glueR2 b hb π₂ kq q.castSucc := glueR2_symm b hb hqkq
        have hkq_reach : H.Reachable q.castSucc kq := glueR2_reachable b hb hqkq
        have hlt := hcross_K_pi2_12 hksK hkqK hsN hqN hks_reach hkq_reach hqs_val hks_r2 hkq_r2
        have hkqs := hK_ne_idx (Or.inl rfl) hkqK (by rw [← hpA]) hkq_reach
        have hksB := hK_ne_idx hksK (Or.inr (Or.inr rfl)) hks_reach (by rw [← htB]; exact hqt)
        rw [glueIdxK_A] at hkqs
        rw [glueIdxK_B] at hksB
        omega
      · -- Subcase 1a: p = kA, t ∈ N
        have htN : glueInN b t.castSucc := ⟨by simp; omega, by simp; omega⟩
        rcases glue_reach_inN_both b hb hqN htN hqt with
            hqt2 | ⟨kq, kt, hkqK, hktK, hqk, htk, hrq, hrt⟩
        · exact hdisj (hks_reach.trans
            (glue_pi2_N_right b hb hksK hqN hsN htN hqs_val hst_val hks_r2 hqt2))
        · have hlt := hcross_K_pi2_12 hksK hkqK hsN hqN hks_reach hrq hqs_val
            hks_r2 (glueR2_symm b hb hqk)
          have hlt' := hcross_K_pi2_21 hksK hktK hsN htN hks_reach hrt hst_val
            hks_r2 (glueR2_symm b hb htk)
          have hkq_neA := hK_ne_idx (Or.inl rfl) hkqK (by rw [← hpA]) hrq
          rw [glueIdxK_A] at hkq_neA
          have hktle := glueInK_idx_le_two b hb hktK
          omega
    · -- Subcase 1c: 1 ≤ p < q < s < t ≤ 4 -> p=1, q=2, s=3, t=4 = kB
      have htB : t.castSucc = glueK_B b hb := Fin.ext (by simp [glueK_B]; omega)
      have hpN : glueInN b p.castSucc := ⟨by simp; omega, by simp; omega⟩
      obtain ⟨kq, hkqK, hqkq, _⟩ :=
        glue_reach_inN_to_K b hb hqN (by rw [htB]; simp [glueInN, glueK_B]) hqt
      have hkq_r2 : glueR2 b hb π₂ kq q.castSucc := glueR2_symm b hb hqkq
      have hkq_reach : H.Reachable q.castSucc kq := glueR2_reachable b hb hqkq
      rcases glue_reach_inN_both b hb hpN hsN hps with
          hps2 | ⟨kp, ks, hkpK, hksK, hpk, hsk, hrp, hrs⟩
      · exact hdisj ((glue_pi2_N_left b hb hpN hqN hsN hkqK hpq_val hqs_val hps2 hkq_r2).trans
          hkq_reach.symm)
      · have hlt1 := hcross_K_pi2_21 hkpK hkqK hpN hqN hrp hkq_reach hpq_val
          (glueR2_symm b hb hpk) hkq_r2
        have hlt2 := hcross_K_pi2_12 hksK hkqK hsN hqN hrs hkq_reach hqs_val
          (glueR2_symm b hb hsk) hkq_r2
        have hkpB := hK_ne_idx hkpK (Or.inr (Or.inr rfl)) hrp (by rw [← htB]; exact hqt)
        have hksB := hK_ne_idx hksK (Or.inr (Or.inr rfl)) hrs (by rw [← htB]; exact hqt)
        rw [glueIdxK_B] at hkpB hksB
        have hkple := glueInK_idx_le_two b hb hkpK
        have hksle := glueInK_idx_le_two b hb hksK
        omega
  · by_cases hp4 : 4 ≤ p.val
    · -- Case 2: 4 ≤ p < q < s < t
      have hqO : glueInO b q.castSucc := ⟨by simp; omega, by simp⟩
      have hsO : glueInO b s.castSucc := ⟨by simp; omega, by simp⟩
      have htO : glueInO b t.castSucc := ⟨by simp; omega, by simp⟩
      rcases glue_reach_inO_both b hb hqO htO hqt with
          hqt1 | ⟨kq, kt, hkqK, hktK, hqk, htk, hrq, hrt⟩
      · by_cases hp4' : p.val = 4
        · have hpB : p.castSucc = glueK_B b hb := Fin.ext (by simp [glueK_B, hp4'])
          obtain ⟨ks, hksK, hsks, _⟩ :=
            glue_reach_inO_to_K b hb hsO (by rw [hpB]; simp [glueInO, glueK_B]) hps.symm
          exact hdisj (hps.trans ((glueR1_reachable b hb hsks).trans
            (glue_pi1_O_right b hb hksK hqO hsO htO hqs_val hst_val (glueR1_symm b hb hsks) hqt1)))
        · have hpO : glueInO b p.castSucc := ⟨by simp; omega, by simp⟩
          rcases glue_reach_inO_both b hb hpO hsO hps with
              hps1 | ⟨kp, ks, hkpK, hksK, hpk, hsk, hrp, hrs⟩
          · exact hdisj (glue_pi1_pure b hb hpO hqO hsO htO hpq_val hqs_val hst_val hps1 hqt1)
          · exact hdisj (hrs.trans
              (glue_pi1_O_right b hb hksK hqO hsO htO hqs_val hst_val (glueR1_symm b hb hsk) hqt1))
      · by_cases hp4' : p.val = 4
        · have hpB : p.castSucc = glueK_B b hb := Fin.ext (by simp [glueK_B, hp4'])
          obtain ⟨ks, hksK, hsks, _⟩ :=
            glue_reach_inO_to_K b hb hsO (by rw [hpB]; simp [glueInO, glueK_B]) hps.symm
          have hks_reach : H.Reachable p.castSucc ks := hps.trans (glueR1_reachable b hb hsks)
          have hlt1 := hcross_K_pi1_21 hksK hkqK hsO hqO hks_reach hrq hqs_val
            (glueR1_symm b hb hsks) (glueR1_symm b hb hqk)
          have hlt2 := hcross_K_pi1_12 hksK hktK hsO htO hks_reach hrt hst_val
            (glueR1_symm b hb hsks) (glueR1_symm b hb htk)
          have hkqB := hK_ne_idx (Or.inr (Or.inr rfl)) hkqK (by rw [← hpB]) hrq
          rw [glueIdxK_B] at hkqB
          have hkqle := glueInK_idx_le_two b hb hkqK
          omega
        · have hpO : glueInO b p.castSucc := ⟨by simp; omega, by simp⟩
          rcases glue_reach_inO_both b hb hpO hsO hps with
              hps1 | ⟨kp, ks, hkpK, hksK, hpk, hsk, hrp, hrs⟩
          · exact hdisj (hrq.trans
              (glue_pi1_O_left b hb hpO hqO hsO hkqK hpq_val hqs_val hps1 (glueR1_symm b hb hqk))).symm
          · have hlt0 := hcross_K_pi1_12 hkpK hkqK hpO hqO hrp hrq hpq_val
              (glueR1_symm b hb hpk) (glueR1_symm b hb hqk)
            have hlt1 := hcross_K_pi1_21 hksK hkqK hsO hqO hrs hrq hqs_val
              (glueR1_symm b hb hsk) (glueR1_symm b hb hqk)
            have hlt2 := hcross_K_pi1_12 hksK hktK hsO htO hrs hrt hst_val
              (glueR1_symm b hb hsk) (glueR1_symm b hb htk)
            have hkple := glueInK_idx_le_two b hb hkpK
            omega
    · -- Case 3: p < 4 < t
      have htO : glueInO b t.castSucc := ⟨by simp; omega, by simp⟩
      by_cases hs4 : s.val < 4
      · -- Subcase 3A: p < q < s < 4 < t
        have hqN : glueInN b q.castSucc := ⟨by simp; omega, by simp; omega⟩
        have hsN : glueInN b s.castSucc := ⟨by simp; omega, by simp; omega⟩
        obtain ⟨kq, hkqK, hqkq, _⟩ :=
          glue_reach_inN_to_K b hb hqN (by simp [glueInN]; omega) hqt
        have hkq_r2 : glueR2 b hb π₂ kq q.castSucc := glueR2_symm b hb hqkq
        have hkq_reach : H.Reachable q.castSucc kq := glueR2_reachable b hb hqkq
        by_cases hp0 : p.val = 0
        · have hpA : p.castSucc = glueK_A b hb := Fin.ext (by simp [glueK_A, hp0])
          obtain ⟨ks, hksK, hsks, _⟩ :=
            glue_reach_inN_to_K b hb hsN (by rw [hpA]; simp [glueInN, glueK_A]) hps.symm
          have hks_reach : H.Reachable p.castSucc ks := hps.trans (glueR2_reachable b hb hsks)
          have hksle := glueInK_idx_le_two b hb hksK
          have hlt := hcross_K_pi2_12 hksK hkqK hsN hqN hks_reach hkq_reach hqs_val
            (glueR2_symm b hb hsks) hkq_r2
          have hkq_neA := hK_ne_idx (Or.inl rfl) hkqK (by rw [← hpA]) hkq_reach
          rw [glueIdxK_A] at hkq_neA
          have hks_eqB : ks = glueK_B b hb :=
            glueInK_idx_inj b hb hksK (Or.inr (Or.inr rfl)) (by rw [glueIdxK_B]; omega)
          have hkq_eqZ : kq = glueK_Z b :=
            glueInK_idx_inj b hb hkqK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z]; omega)
          exact glue_AB_Z_no_NO b hb (by rw [← hpA]) (hks_eqB ▸ hks_reach).symm hdisj
            (hkq_eqZ ▸ hkq_reach) hqN (SimpleGraph.Reachable.refl _) htO hqt
        · have hpN : glueInN b p.castSucc := ⟨by simp; omega, by simp; omega⟩
          rcases glue_reach_inN_both b hb hpN hsN hps with
              hps2 | ⟨kp, ks, hkpK, hksK, hpk, hsk, hrp, hrs⟩
          · exact hdisj ((glue_pi2_N_left b hb hpN hqN hsN hkqK hpq_val hqs_val hps2 hkq_r2).trans
              hkq_reach.symm)
          · have hlt1 := hcross_K_pi2_21 hkpK hkqK hpN hqN hrp hkq_reach hpq_val
              (glueR2_symm b hb hpk) hkq_r2
            have hlt2 := hcross_K_pi2_12 hksK hkqK hsN hqN hrs hkq_reach hqs_val
              (glueR2_symm b hb hsk) hkq_r2
            have hksle := glueInK_idx_le_two b hb hksK
            have hkp_eqA : kp = glueK_A b hb :=
              glueInK_idx_inj b hb hkpK (Or.inl rfl) (by rw [glueIdxK_A]; omega)
            have hks_eqB : ks = glueK_B b hb :=
              glueInK_idx_inj b hb hksK (Or.inr (Or.inr rfl)) (by rw [glueIdxK_B]; omega)
            have hkq_eqZ : kq = glueK_Z b :=
              glueInK_idx_inj b hb hkqK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z]; omega)
            exact glue_AB_Z_no_NO b hb (hkp_eqA ▸ hrp).symm (hks_eqB ▸ hrs).symm hdisj
              (hkq_eqZ ▸ hkq_reach) hqN (SimpleGraph.Reachable.refl _) htO hqt
      · by_cases hs4' : s.val = 4
        · -- Subcase 3B: p < q < s = 4 < t
          have hqN : glueInN b q.castSucc := ⟨by simp; omega, by simp; omega⟩
          have hsB : s.castSucc = glueK_B b hb := Fin.ext (by simp [glueK_B, hs4'])
          obtain ⟨kt, hktK, htkt, _⟩ :=
            glue_reach_inO_to_K b hb htO (by simp [glueInO]; omega) hqt.symm
          have hkt_reach : H.Reachable q.castSucc kt := hqt.trans (glueR1_reachable b hb htkt)
          by_cases hp0 : p.val = 0
          · have hpA : p.castSucc = glueK_A b hb := Fin.ext (by simp [glueK_A, hp0])
            have hkt_neA := hK_ne_idx (Or.inl rfl) hktK (by rw [← hpA]) hkt_reach
            have hkt_neB := hK_ne_idx (Or.inr (Or.inr rfl)) hktK (hsB ▸ hps) hkt_reach
            rw [glueIdxK_A] at hkt_neA
            rw [glueIdxK_B] at hkt_neB
            have hktle := glueInK_idx_le_two b hb hktK
            have hkt_eqZ : kt = glueK_Z b :=
              glueInK_idx_inj b hb hktK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z]; omega)
            exact glue_AB_Z_no_NO b hb (by rw [← hpA]) (hsB ▸ hps.symm) hdisj
              (hkt_eqZ ▸ hkt_reach) hqN (SimpleGraph.Reachable.refl _) htO hqt
          · have hpN : glueInN b p.castSucc := ⟨by simp; omega, by simp; omega⟩
            obtain ⟨kp, hkpK, hpkp, _⟩ :=
              glue_reach_inN_to_K b hb hpN (by rw [hsB]; simp [glueInN, glueK_B]) hps
            obtain ⟨kq, hkqK, hqkq, _⟩ :=
              glue_reach_inN_to_K b hb hqN (by simp [glueInN]; omega) hqt
            have hkp_reach : H.Reachable p.castSucc kp := glueR2_reachable b hb hpkp
            have hkq_reach : H.Reachable q.castSucc kq := glueR2_reachable b hb hqkq
            have hlt := hcross_K_pi2_21 hkpK hkqK hpN hqN hkp_reach hkq_reach hpq_val
              (glueR2_symm b hb hpkp) (glueR2_symm b hb hqkq)
            have hkq_neB := hK_ne_idx (Or.inr (Or.inr rfl)) hkqK (hsB ▸ hps) hkq_reach
            rw [glueIdxK_B] at hkq_neB
            have hkq_le := glueInK_idx_le_two b hb hkqK
            have hkp_eqA : kp = glueK_A b hb :=
              glueInK_idx_inj b hb hkpK (Or.inl rfl) (by rw [glueIdxK_A]; omega)
            have hkq_eqZ : kq = glueK_Z b :=
              glueInK_idx_inj b hb hkqK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z]; omega)
            exact glue_AB_Z_no_NO b hb (hkp_eqA ▸ hkp_reach).symm (hsB ▸ hps.symm) hdisj
              (hkq_eqZ ▸ hkq_reach) hqN (SimpleGraph.Reachable.refl _) htO hqt
        · -- s > 4 (s ∈ O)
          have hsO : glueInO b s.castSucc := ⟨by simp; omega, by simp⟩
          obtain ⟨ks, hksK, hsks, _⟩ :=
            glue_reach_inO_to_K b hb hsO (by simp [glueInO]; omega) hps.symm
          have hks_reach : H.Reachable p.castSucc ks := hps.trans (glueR1_reachable b hb hsks)
          have hks_r1 : glueR1 b hb π₁ ks s.castSucc := glueR1_symm b hb hsks
          by_cases hq4 : 4 < q.val
          · -- Subcase 3E: p < 4 < q < s < t
            have hqO : glueInO b q.castSucc := ⟨by simp; omega, by simp⟩
            rcases glue_reach_inO_both b hb hqO htO hqt with
                hqt1 | ⟨kq, kt, hkqK, hktK, hqk, htk, hrq, hrt⟩
            · exact hdisj (hks_reach.trans
                (glue_pi1_O_right b hb hksK hqO hsO htO hqs_val hst_val hks_r1 hqt1))
            · have hlt1 := hcross_K_pi1_21 hksK hkqK hsO hqO hks_reach hrq hqs_val
                hks_r1 (glueR1_symm b hb hqk)
              have hlt2 := hcross_K_pi1_12 hksK hktK hsO htO hks_reach hrt hst_val
                hks_r1 (glueR1_symm b hb htk)
              have hkqle := glueInK_idx_le_two b hb hkqK
              have hkt_eqA : kt = glueK_A b hb :=
                glueInK_idx_inj b hb hktK (Or.inl rfl) (by rw [glueIdxK_A]; omega)
              have hkq_eqB : kq = glueK_B b hb :=
                glueInK_idx_inj b hb hkqK (Or.inr (Or.inr rfl)) (by rw [glueIdxK_B]; omega)
              have hks_eqZ : ks = glueK_Z b :=
                glueInK_idx_inj b hb hksK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z]; omega)
              have hp_ne0 : p.val ≠ 0 := by
                intro hp0
                have hpA : p.castSucc = glueK_A b hb := Fin.ext (by simp [glueK_A, hp0])
                exact hnot_C (by rw [← hpA]) (hkt_eqA ▸ hrt) rfl
              have hpN : glueInN b p.castSucc := ⟨by simp; omega, by simp; omega⟩
              exact glue_AB_Z_no_NO b hb (hkt_eqA ▸ hrt).symm (hkq_eqB ▸ hrq).symm
                (fun h => hdisj h.symm) (hks_eqZ ▸ hks_reach)
                hpN (SimpleGraph.Reachable.refl _) hsO hps
          · by_cases hq4' : q.val = 4
            · -- Subcase 3D: p < q = 4 < s < t
              have hqB : q.castSucc = glueK_B b hb := Fin.ext (by simp [glueK_B, hq4'])
              obtain ⟨kt, hktK, htkt, _⟩ :=
                glue_reach_inO_to_K b hb htO (by rw [hqB]; simp [glueInO, glueK_B]) hqt.symm
              have hkt_reach : H.Reachable q.castSucc kt := hqt.trans (glueR1_reachable b hb htkt)
              have hlt := hcross_K_pi1_12 hksK hktK hsO htO hks_reach hkt_reach hst_val
                hks_r1 (glueR1_symm b hb htkt)
              have hks_neB := hK_ne_idx hksK (Or.inr (Or.inr rfl)) hks_reach (by rw [← hqB])
              rw [glueIdxK_B] at hks_neB
              have hksle := glueInK_idx_le_two b hb hksK
              have hkt_eqA : kt = glueK_A b hb :=
                glueInK_idx_inj b hb hktK (Or.inl rfl) (by rw [glueIdxK_A]; omega)
              have hks_eqZ : ks = glueK_Z b :=
                glueInK_idx_inj b hb hksK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z]; omega)
              have hp_ne0 : p.val ≠ 0 := by
                intro hp0
                have hpA : p.castSucc = glueK_A b hb := Fin.ext (by simp [glueK_A, hp0])
                exact hnot_C (by rw [← hpA]) (hkt_eqA ▸ hkt_reach) rfl
              have hpN : glueInN b p.castSucc := ⟨by simp; omega, by simp; omega⟩
              exact glue_AB_Z_no_NO b hb (hkt_eqA ▸ hkt_reach).symm (by rw [← hqB])
                (fun h => hdisj h.symm) (hks_eqZ ▸ hks_reach)
                hpN (SimpleGraph.Reachable.refl _) hsO hps
            · -- Subcase 3C: p < q < 4 < s < t
              have hqN : glueInN b q.castSucc := ⟨by simp; omega, by simp; omega⟩
              obtain ⟨kq, hkqK, hqkq, _⟩ :=
                glue_reach_inN_to_K b hb hqN (by simp [glueInN]; omega) hqt
              obtain ⟨kt, hktK, htkt, _⟩ :=
                glue_reach_inO_to_K b hb htO (by simp [glueInO]; omega) hqt.symm
              have hkq_reach : H.Reachable q.castSucc kq := glueR2_reachable b hb hqkq
              have hkt_reach : H.Reachable q.castSucc kt := hqt.trans (glueR1_reachable b hb htkt)
              have hlt_st := hcross_K_pi1_12 hksK hktK hsO htO hks_reach hkt_reach hst_val
                hks_r1 (glueR1_symm b hb htkt)
              by_cases hp0 : p.val = 0
              · have hpA : p.castSucc = glueK_A b hb := Fin.ext (by simp [glueK_A, hp0])
                have hkt_neA := hK_ne_idx (Or.inl rfl) hktK (by rw [← hpA]) hkt_reach
                rw [glueIdxK_A] at hkt_neA
                have hksle := glueInK_idx_le_two b hb hksK
                have hks_eqB : ks = glueK_B b hb :=
                  glueInK_idx_inj b hb hksK (Or.inr (Or.inr rfl)) (by rw [glueIdxK_B]; omega)
                have hkt_eqZ : kt = glueK_Z b :=
                  glueInK_idx_inj b hb hktK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z]; omega)
                exact glue_AB_Z_no_NO b hb (by rw [← hpA]) (hks_eqB ▸ hks_reach).symm hdisj
                  (hkt_eqZ ▸ hkt_reach) hqN (SimpleGraph.Reachable.refl _) htO hqt
              · have hpN : glueInN b p.castSucc := ⟨by simp; omega, by simp; omega⟩
                obtain ⟨kp, hkpK, hpkp, _⟩ :=
                  glue_reach_inN_to_K b hb hpN (by simp [glueInN]; omega) hps
                have hkp_reach : H.Reachable p.castSucc kp := glueR2_reachable b hb hpkp
                have hlt_pq := hcross_K_pi2_21 hkpK hkqK hpN hqN hkp_reach hkq_reach hpq_val
                  (glueR2_symm b hb hpkp) (glueR2_symm b hb hqkq)
                have hkple := glueInK_idx_le_two b hb hkpK
                have hksle := glueInK_idx_le_two b hb hksK
                have hkqle := glueInK_idx_le_two b hb hkqK
                have hktle := glueInK_idx_le_two b hb hktK
                have hk_pq' := hK_ne_idx hkpK hkqK hkp_reach hkq_reach
                have hk_pt := hK_ne_idx hkpK hktK hkp_reach hkt_reach
                have hk_sq := hK_ne_idx hksK hkqK hks_reach hkq_reach
                have hk_st' := hK_ne_idx hksK hktK hks_reach hkt_reach
                have hsplit :
                    (glueIdxK b kp = 0 ∧ glueIdxK b ks = 2 ∧
                      glueIdxK b kq = 1 ∧ glueIdxK b kt = 1) ∨
                    (glueIdxK b kp = 1 ∧ glueIdxK b ks = 1 ∧
                      glueIdxK b kq = 2 ∧ glueIdxK b kt = 0) := by
                  omega
                rcases hsplit with ⟨h1, h2, _, h4⟩ | ⟨_, h2, h3, h4⟩
                · have hkp_eqA : kp = glueK_A b hb :=
                    glueInK_idx_inj b hb hkpK (Or.inl rfl) (by rw [glueIdxK_A, h1])
                  have hks_eqB : ks = glueK_B b hb :=
                    glueInK_idx_inj b hb hksK (Or.inr (Or.inr rfl)) (by rw [glueIdxK_B, h2])
                  have hkt_eqZ : kt = glueK_Z b :=
                    glueInK_idx_inj b hb hktK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z, h4])
                  exact glue_AB_Z_no_NO b hb (hkp_eqA ▸ hkp_reach).symm (hks_eqB ▸ hks_reach).symm
                    hdisj (hkt_eqZ ▸ hkt_reach) hqN (SimpleGraph.Reachable.refl _) htO hqt
                · have hkt_eqA : kt = glueK_A b hb :=
                    glueInK_idx_inj b hb hktK (Or.inl rfl) (by rw [glueIdxK_A, h4])
                  have hkq_eqB : kq = glueK_B b hb :=
                    glueInK_idx_inj b hb hkqK (Or.inr (Or.inr rfl)) (by rw [glueIdxK_B, h3])
                  have hks_eqZ : ks = glueK_Z b :=
                    glueInK_idx_inj b hb hksK (Or.inr (Or.inl rfl)) (by rw [glueIdxK_Z, h2])
                  exact glue_AB_Z_no_NO b hb (hkt_eqA ▸ hkt_reach).symm (hkq_eqB ▸ hkq_reach).symm
                    (fun h => hdisj h.symm) (hks_eqZ ▸ hks_reach)
                    hpN (SimpleGraph.Reachable.refl _) hsO hps

noncomputable def glue0NC (π₁ : NCPartition (2 * b)) (π₂ : NCPartition 6) :
    NCPartition (2 * (b + 1)) where
  rep := repOfSubgraph (glueGraph b hb π₁ π₂) Fin.castSucc
  rep_le := repOfSubgraph_le _ _
  rep_idem := repOfSubgraph_idem _ _
  nonCrossing := by
    intro p q s t hpq hqs hst hps hqt
    rw [repOfSubgraph_eq_iff] at hps hqt ⊢
    exact glueGraph_nonCrossing b hb π₁ π₂ p q s t hpq hqs hst hps hqt

private def glueExtZ (κ : Fin (2 * (b + 1)) → Fin 4) (z : Fin 4) :
    Fin (2 * (b + 1) + 1) → Fin 4 :=
  fun u => if h : u.val < 2 * (b + 1) then κ ⟨u.val, h⟩ else z

private theorem glueExtZ_lt (κ : Fin (2 * (b + 1)) → Fin 4) (z : Fin 4)
    (u : Fin (2 * (b + 1) + 1)) (hu : u.val < 2 * (b + 1)) :
    glueExtZ b κ z u = κ ⟨u.val, hu⟩ :=
  dite_eq_left hu

private theorem glueExtZ_castSucc (κ : Fin (2 * (b + 1)) → Fin 4) (z : Fin 4)
    (i : Fin (2 * (b + 1))) : glueExtZ b κ z i.castSucc = κ i :=
  glueExtZ_lt b κ z i.castSucc i.isLt

private theorem glueExtZ_last' (κ : Fin (2 * (b + 1)) → Fin 4) (z : Fin 4) :
    glueExtZ b κ z (Fin.last (2 * (b + 1))) = z := by
  dsimp only [glueExtZ]
  simp

private theorem glueExtZ_last (κ : Fin (2 * (b + 1)) → Fin 4) (z : Fin 4) :
    glueExtZ b κ z (glueK_Z b) = z :=
  glueExtZ_last' b κ z

def glueSlice1 (z : Fin 4) (κ : Fin (2 * (b + 1)) → Fin 4) : Fin (2 * b) → Fin 4 :=
  fun i => glueExtZ b κ z (glueE1 b hb i)

def glueSlice2 (z : Fin 4) (κ : Fin (2 * (b + 1)) → Fin 4) : Fin 6 → Fin 4 :=
  fun j => glueExtZ b κ z (glueE2 b hb j)

private noncomputable def glueFactor (π₁ : NCPartition (2 * b)) (π₂ : NCPartition 6) : ℤ :=
  if ∃ i : Fin (2 * (b + 1)), (glueGraph b hb π₁ π₂).Reachable i.castSucc (glueK_Z b)
  then 1 else 4

private theorem glue_vert_cases (u : Fin (2 * (b + 1) + 1)) :
    (∃ i : Fin (2 * (b + 1)), u = i.castSucc) ∨ u = glueK_Z b := by
  by_cases h : u.val < 2 * (b + 1)
  · left; exact ⟨⟨u.val, h⟩, Fin.ext rfl⟩
  · right; apply Fin.ext; simp only [glueK_Z, Fin.val_last]; have := u.isLt; omega

theorem glue0_sum_eq_factor_mul (π₁ : NCPartition (2 * b)) (π₂ : NCPartition 6)
    (κ : Fin (2 * (b + 1)) → Fin 4) :
    ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) * ncBasisVec π₂ (glueSlice2 b hb z κ) =
      glueFactor b hb π₁ π₂ * ncBasisVec (glue0NC b hb π₁ π₂) κ := by
  let H := glueGraph b hb π₁ π₂
  let P : Fin 4 → Prop := fun z =>
    ∀ u v : Fin (2 * (b + 1) + 1), H.Reachable u v →
      glueExtZ b κ z u = glueExtZ b κ z v
  have hP_iff : ∀ z : Fin 4,
      ((∀ i : Fin (2 * b), glueSlice1 b hb z κ i = glueSlice1 b hb z κ (π₁.rep i)) ∧
       (∀ j : Fin 6, glueSlice2 b hb z κ j = glueSlice2 b hb z κ (π₂.rep j))) ↔ P z := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩ u v ⟨w⟩
      have hadj_eq : ∀ {a c : Fin (2 * (b + 1) + 1)}, H.Adj a c →
          glueExtZ b κ z a = glueExtZ b κ z c := by
        intro a c hac
        rcases hac.2 with hr1 | hr2
        · obtain ⟨i₁, i₂, rfl, rfl, heq⟩ := hr1
          have := (h1 i₁).trans ((congrArg (glueSlice1 b hb z κ) heq).trans (h1 i₂).symm)
          simpa [glueSlice1] using this
        · obtain ⟨j₁, j₂, rfl, rfl, heq⟩ := hr2
          have := (h2 j₁).trans ((congrArg (glueSlice2 b hb z κ) heq).trans (h2 j₂).symm)
          simpa [glueSlice2] using this
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq hadj).trans ih
    · intro hP
      constructor
      · intro i
        exact hP _ _ (glueR1_reachable b hb ⟨i, π₁.rep i, rfl, rfl, (π₁.rep_idem i).symm⟩)
      · intro j
        exact hP _ _ (glueR2_reachable b hb ⟨j, π₂.rep j, rfl, rfl, (π₂.rep_idem j).symm⟩)
  have hterm : ∀ z : Fin 4,
      ncBasisVec π₁ (glueSlice1 b hb z κ) * ncBasisVec π₂ (glueSlice2 b hb z κ) =
        if P z then (1 : ℤ) else 0 := by
    intro z
    unfold ncBasisVec
    by_cases h1 : ∀ i : Fin (2 * b), glueSlice1 b hb z κ i = glueSlice1 b hb z κ (π₁.rep i)
    · by_cases h2 : ∀ j : Fin 6, glueSlice2 b hb z κ j = glueSlice2 b hb z κ (π₂.rep j)
      · rw [ite_eq_left h1, ite_eq_left h2, mul_one, ite_eq_left ((hP_iff z).mp ⟨h1, h2⟩)]
      · have hn : ¬ P z := fun hP => h2 ((hP_iff z).mpr hP).2
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right hn]
    · have hn : ¬ P z := fun hP => h1 ((hP_iff z).mpr hP).1
      rw [ite_eq_right h1, zero_mul, ite_eq_right hn]
  simp_rw [hterm]
  by_cases hcompat : ∀ i : Fin (2 * (b + 1)), κ i = κ ((glue0NC b hb π₁ π₂).rep i)
  · have hcompat_reach : ∀ i j : Fin (2 * (b + 1)),
        H.Reachable i.castSucc j.castSucc → κ i = κ j := by
      intro i j hij
      rw [hcompat i, hcompat j]
      change κ (repOfSubgraph H Fin.castSucc i) = κ (repOfSubgraph H Fin.castSucc j)
      rw [(repOfSubgraph_eq_iff H Fin.castSucc i j).mpr hij]
    have hnc : ncBasisVec (glue0NC b hb π₁ π₂) κ = 1 := by
      unfold ncBasisVec; rw [ite_eq_left hcompat]
    rw [hnc, mul_one]
    by_cases hZ : ∃ i₀ : Fin (2 * (b + 1)), H.Reachable i₀.castSucc (glueK_Z b)
    · obtain ⟨i₀, hi0⟩ := hZ
      have hfac : glueFactor b hb π₁ π₂ = 1 := by
        unfold glueFactor; exact ite_eq_left ⟨i₀, hi0⟩
      rw [hfac]
      have hP_eq : ∀ z : Fin 4, P z ↔ z = κ i₀ := by
        intro z
        constructor
        · intro hP
          have h := hP i₀.castSucc (glueK_Z b) hi0
          rw [glueExtZ_castSucc, glueExtZ_last] at h
          exact h.symm
        · rintro rfl u v huv
          rcases glue_vert_cases b u with ⟨i, rfl⟩ | rfl <;>
            rcases glue_vert_cases b v with ⟨j, rfl⟩ | rfl
          · rw [glueExtZ_castSucc, glueExtZ_castSucc]
            exact hcompat_reach i j huv
          · rw [glueExtZ_castSucc, glueExtZ_last]
            exact hcompat_reach i i₀ (huv.trans hi0.symm)
          · rw [glueExtZ_last, glueExtZ_castSucc]
            exact (hcompat_reach j i₀ (huv.symm.trans hi0.symm)).symm
          · rfl
      have hite : ∀ z : Fin 4, (if P z then (1 : ℤ) else 0) = if z = κ i₀ then 1 else 0 := by
        intro z
        by_cases hz : z = κ i₀
        · rw [ite_eq_left hz, ite_eq_left ((hP_eq z).mpr hz)]
        · rw [ite_eq_right hz, ite_eq_right (fun hP => hz ((hP_eq z).mp hP))]
      simp_rw [hite]
      simp
    · have hfac : glueFactor b hb π₁ π₂ = 4 := by
        unfold glueFactor; exact ite_eq_right hZ
      rw [hfac]
      have hP_all : ∀ z : Fin 4, P z := by
        intro z u v huv
        rcases glue_vert_cases b u with ⟨i, rfl⟩ | rfl <;>
          rcases glue_vert_cases b v with ⟨j, rfl⟩ | rfl
        · rw [glueExtZ_castSucc, glueExtZ_castSucc]
          exact hcompat_reach i j huv
        · exact absurd ⟨i, huv⟩ hZ
        · exact absurd ⟨j, huv.symm⟩ hZ
        · rfl
      have hite : ∀ z : Fin 4, (if P z then (1 : ℤ) else 0) = 1 := fun z => ite_eq_left (hP_all z)
      simp_rw [hite]
      simp
  · have hnc : ncBasisVec (glue0NC b hb π₁ π₂) κ = 0 := by
      unfold ncBasisVec; exact ite_eq_right hcompat
    rw [hnc, mul_zero]
    apply Finset.sum_eq_zero
    intro z _
    have hnP : ¬ P z := by
      intro hP
      apply hcompat
      intro i
      have hr : H.Reachable i.castSucc ((glue0NC b hb π₁ π₂).rep i).castSucc :=
        repOfSubgraph_reachable H Fin.castSucc i
      have heq := hP _ _ hr
      rwa [glueExtZ_castSucc, glueExtZ_castSucc] at heq
    exact ite_eq_right hnP

theorem glue0_mem_span (π₁ : NCPartition (2 * b)) (π₂ : NCPartition 6) :
    (fun κ => ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) * ncBasisVec π₂ (glueSlice2 b hb z κ)) ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := 2 * (b + 1)) (q := 4))) := by
  have heq :
      (fun κ => ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) * ncBasisVec π₂ (glueSlice2 b hb z κ)) =
      glueFactor b hb π₁ π₂ • ncBasisVec (glue0NC b hb π₁ π₂) := by
    funext κ
    exact glue0_sum_eq_factor_mul b hb π₁ π₂ κ
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨glue0NC b hb π₁ π₂, rfl⟩)

end Glue0

theorem glueStep_mem_span (b : ℕ) (hb : 2 ≤ b)
    {f₁ : (Fin (2 * b) → Fin 4) → ℤ} {f₂ : (Fin 6 → Fin 4) → ℤ}
    (hf₁ : f₁ ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := 2 * b) (q := 4))))
    (hf₂ : f₂ ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := 6) (q := 4)))) :
    (fun κ => ∑ z : Fin 4, f₁ (glueSlice1 b hb z κ) * f₂ (glueSlice2 b hb z κ)) ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := 2 * (b + 1)) (q := 4))) := by
  induction hf₁ using Submodule.span_induction with
  | mem g₁ hg₁ =>
    rcases hg₁ with ⟨π₁, rfl⟩
    induction hf₂ using Submodule.span_induction with
    | mem g₂ hg₂ =>
      rcases hg₂ with ⟨π₂, rfl⟩
      exact glue0_mem_span b hb π₁ π₂
    | zero =>
      have heq : (fun κ => ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) *
          (0 : (Fin 6 → Fin 4) → ℤ) (glueSlice2 b hb z κ)) = 0 := by
        funext κ; simp
      rw [heq]; exact Submodule.zero_mem _
    | add g₂ g₂' _ _ ih₁ ih₂ =>
      have heq : (fun κ => ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) *
          (g₂ + g₂') (glueSlice2 b hb z κ)) =
          (fun κ => ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) * g₂ (glueSlice2 b hb z κ)) +
          (fun κ => ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) * g₂' (glueSlice2 b hb z κ)) := by
        funext κ
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [heq]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c g₂ _ ih =>
      have heq : (fun κ => ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) *
          (c • g₂) (glueSlice2 b hb z κ)) =
          c • (fun κ => ∑ z : Fin 4, ncBasisVec π₁ (glueSlice1 b hb z κ) * g₂ (glueSlice2 b hb z κ)) := by
        funext κ
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]
      rw [heq]; exact Submodule.smul_mem _ c ih
  | zero =>
    have heq : (fun κ => ∑ z : Fin 4, (0 : (Fin (2 * b) → Fin 4) → ℤ) (glueSlice1 b hb z κ) *
        f₂ (glueSlice2 b hb z κ)) = 0 := by
      funext κ; simp
    rw [heq]; exact Submodule.zero_mem _
  | add g₁ g₁' _ _ ih₁ ih₂ =>
    have heq : (fun κ => ∑ z : Fin 4, (g₁ + g₁') (glueSlice1 b hb z κ) * f₂ (glueSlice2 b hb z κ)) =
        (fun κ => ∑ z : Fin 4, g₁ (glueSlice1 b hb z κ) * f₂ (glueSlice2 b hb z κ)) +
        (fun κ => ∑ z : Fin 4, g₁' (glueSlice1 b hb z κ) * f₂ (glueSlice2 b hb z κ)) := by
      funext κ
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [heq]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c g₁ _ ih =>
    have heq : (fun κ => ∑ z : Fin 4, (c • g₁) (glueSlice1 b hb z κ) * f₂ (glueSlice2 b hb z κ)) =
        c • (fun κ => ∑ z : Fin 4, g₁ (glueSlice1 b hb z κ) * f₂ (glueSlice2 b hb z κ)) := by
      funext κ
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rw [heq]; exact Submodule.smul_mem _ c ih

private theorem leafRing_rot {b : ℕ} (hb : 2 ≤ b) (k : Fin b) (z : Fin 4)
    (κ : Fin (2 * (b + 1)) → Fin 4) :
    leafRing k z κ =
      glueSlice2 b hb z (fun y => κ (rotFin (2 * (b + 1)) (2 * k.val) (by omega) y)) := by
  funext j
  have hk := k.isLt
  fin_cases j <;> dsimp only [leafRing, glueSlice2, rotFin]
  · rw [glueE2_val0 b hb rfl, glueExtZ_lt b _ _ _ (by dsimp only; omega)]
    apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt (by omega : 2 * k.val < 2 * (b + 1))]
  · rw [glueE2_val1 b hb rfl, glueExtZ_last']; simp
  · rw [glueE2_val2 b hb rfl, glueExtZ_lt b _ _ _ (by dsimp only; omega)]
    apply Fin.ext; dsimp only; simp [Nat.add_comm]
  · rw [glueE2_val3 b hb rfl, glueExtZ_lt b _ _ _ (by dsimp only; omega)]
    have h3 : (3 + 2 * k.val) % (2 * (b + 1)) = 2 * k.val + 3 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [h3]
  · rw [glueE2_val4 b hb rfl, glueExtZ_lt b _ _ _ (by dsimp only; omega)]
    have h4 : (2 + 2 * k.val) % (2 * (b + 1)) = 2 * k.val + 2 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [h4]
  · rw [glueE2_val5 b hb rfl, glueExtZ_lt b _ _ _ (by dsimp only; omega)]
    have h5 : (1 + 2 * k.val) % (2 * (b + 1)) = 2 * k.val + 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [h5]

private theorem spliceContract_rot {b : ℕ} (hb : 2 ≤ b) (k : Fin b) (z : Fin 4)
    (κ : Fin (2 * (b + 1)) → Fin 4) :
    (fun i : Fin (2 * b) =>
      spliceContract k z κ (rotFin (2 * b) (2 * k.val) (by omega) i)) =
      glueSlice1 b hb z (fun y => κ (rotFin (2 * (b + 1)) (2 * k.val) (by omega) y)) := by
  funext i
  have hk := k.isLt
  have hi := i.isLt
  dsimp only [spliceContract, glueSlice1, glueE1, rotFin]
  by_cases hi0 : i.val = 0
  · rw [dite_eq_left hi0, glueExtZ_lt b _ _ _ (by dsimp only; omega)]
    have hm : (i.val + 2 * k.val) % (2 * b) = 2 * k.val := by
      rw [hi0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hle : (⟨(i.val + 2 * k.val) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)).val ≤ 2 * k.val := by
      dsimp only; rw [hm]
    rw [dite_eq_left hle]
    congr 1; apply Fin.ext; dsimp only
    rw [hm, Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases hi1 : i.val = 1
    · rw [dite_eq_right hi0, dite_eq_left hi1, glueExtZ_last']
      have hm : (i.val + 2 * k.val) % (2 * b) = 2 * k.val + 1 := by
        rw [hi1, Nat.add_comm 1 (2 * k.val)]; exact Nat.mod_eq_of_lt (by omega)
      have hnle : ¬ (⟨(i.val + 2 * k.val) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)).val ≤ 2 * k.val := by
        dsimp only; rw [hm]; omega
      have heq : (⟨(i.val + 2 * k.val) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)).val = 2 * k.val + 1 := hm
      rw [dite_eq_right hnle, dite_eq_left heq]
    · rw [dite_eq_right hi0, dite_eq_right hi1, glueExtZ_lt b _ _ _ (by dsimp only; omega)]
      by_cases hwrap : i.val + 2 * k.val < 2 * b
      · have hm : (i.val + 2 * k.val) % (2 * b) = i.val + 2 * k.val := Nat.mod_eq_of_lt hwrap
        have hnle : ¬ (⟨(i.val + 2 * k.val) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)).val ≤ 2 * k.val := by
          dsimp only; rw [hm]; omega
        have hneq : (⟨(i.val + 2 * k.val) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)).val ≠ 2 * k.val + 1 := by
          dsimp only; rw [hm]; omega
        rw [dite_eq_right hnle, dite_eq_right hneq]
        congr 1; apply Fin.ext; dsimp only
        simp [hm, Nat.mod_eq_of_lt (by omega : i.val + 2 + 2 * k.val < 2 * (b + 1))]; omega
      · have hm1 : (i.val + 2 * k.val) % (2 * b) = i.val + 2 * k.val - 2 * b := by
          have hsub : i.val + 2 * k.val - 2 * b < 2 * b := by omega
          trans ((i.val + 2 * k.val - 2 * b) + 2 * b) % (2 * b)
          · congr 1; omega
          · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
        have hle : (⟨(i.val + 2 * k.val) % (2 * b), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b)).val ≤ 2 * k.val := by
          dsimp only; rw [hm1]; omega
        rw [dite_eq_left hle]
        have hm2 : (i.val + 2 + 2 * k.val) % (2 * (b + 1)) = i.val + 2 * k.val - 2 * b := by
          have hsub : i.val + 2 * k.val - 2 * b < 2 * (b + 1) := by omega
          trans ((i.val + 2 * k.val - 2 * b) + 2 * (b + 1)) % (2 * (b + 1))
          · congr 1; omega
          · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
        congr 1; apply Fin.ext; dsimp only; simp [hm1, hm2]

/-- **Planar-Span Membership of `gTree T`**: For every `T : TileTree K`, `gTree T` lies in the
integer non-crossing partition span `Submodule.span ℤ (Set.range ncBasisVec)` on `Fin (2*(K+2))`. -/
theorem gTree_mem_planarSpan : ∀ {K : ℕ} (T : TileTree K),
    gTree T ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := 2 * (K + 2)) (q := 4)))
  | _, .base => g6Prop_mem_planarSpan
  | K + 1, .step T k => by
    have hb : 2 ≤ K + 2 := by omega
    have ih := gTree_mem_planarSpan T
    let s1 : ℕ := 2 * (K + 2) - (2 * k.val) % (2 * (K + 2))
    let H₁ : (Fin (2 * (K + 2)) → Fin 4) → ℤ := fun ψ =>
      gTree T (fun x => ψ (unrotFin (2 * (K + 2)) (2 * k.val) (by omega) x))
    have hH₁_eq : H₁ = fun ψ =>
        gTree T (fun x => ψ (rotFin (2 * (K + 2)) s1 (by omega) x)) := rfl
    have hH₁_span : H₁ ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := 2 * (K + 2)) (q := 4))) := by
      rw [hH₁_eq]
      exact span_rot s1 (by omega) ih
    have hG_span := glueStep_mem_span (K + 2) hb hH₁_span g6Prop_mem_planarSpan
    have hg_eq : gTree (.step T k) =
        fun κ => (fun χ => ∑ z : Fin 4, H₁ (glueSlice1 (K + 2) hb z χ) *
          g6Prop (glueSlice2 (K + 2) hb z χ))
          (fun y => κ (rotFin (2 * (K + 3)) (2 * k.val) (by omega) y)) := by
      funext κ
      dsimp only [gTree]
      apply Finset.sum_congr rfl
      intro z _
      rw [← leafRing_rot hb k z κ, ← spliceContract_rot hb k z κ]
      dsimp only [H₁]
      congr 1
      apply congrArg (gTree T)
      funext x
      rw [rotFin_unrotFin]
    rw [hg_eq]
    exact span_rot (2 * k.val) (by omega) hG_span

private theorem sum_mul_eq_zero_of_mem_span {r : ℕ}
    {w : (Fin r → Fin 4) → ℤ}
    (hw_supp : ∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0)
    (hnull : ∀ π : NCPartition r, π.Proper → ∑ κ : Fin r → Fin 4, w κ * ncBasisVec π κ = 0)
    {g : (Fin r → Fin 4) → ℤ}
    (hg : g ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := 4)))) :
    ∑ κ : Fin r → Fin 4, w κ * g κ = 0 := by
  have hnull_all : ∀ π : NCPartition r, ∑ κ : Fin r → Fin 4, w κ * ncBasisVec π κ = 0 := by
    intro π
    by_cases hp : π.Proper
    · exact hnull π hp
    · apply Finset.sum_eq_zero
      intro κ _
      by_cases hκ : ProperRingColoring r 4 κ
      · rw [ncBasisVec_eq_zero_of_not_proper hκ hp, mul_zero]
      · rw [hw_supp κ hκ, zero_mul]
  induction hg using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨π, rfl⟩
    exact hnull_all π
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [ih₁, ih₂, add_zero]
  | smul c f _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul]
    conv_lhs =>
      arg 2
      ext κ
      rw [mul_left_comm]
    rw [← Finset.mul_sum, ih, mul_zero]

/-- **General `TileTree` Zero-Kempe Farkas Impossibility Theorem**:
For **every** `T : TileTree K` of arbitrary size `K ≥ 1`, there exists no Zero-Kempe Farkas nullspace
certificate satisfying the hypotheses of `PlanarSpanFarkas.exists_coloring_in_S0_of_farkas_cert`
for `S0 T`. -/
theorem no_zero_kempe_farkas_cert_TileTree {K : ℕ} (T : TileTree K) :
    ¬ ∃ w : (Fin (2 * (K + 2)) → Fin 4) → ℤ,
      (∀ κ, ¬ ProperRingColoring (2 * (K + 2)) 4 κ → w κ = 0) ∧
      (∀ π : NCPartition (2 * (K + 2)), π.Proper →
        ∑ κ : Fin (2 * (K + 2)) → Fin 4, w κ * ncBasisVec π κ = 0) ∧
      (∀ κ : Fin (2 * (K + 2)) → Fin 4,
        ProperRingColoring (2 * (K + 2)) 4 κ → ¬ S0 T κ → 0 < w κ) := by
  rintro ⟨w, hw_supp, hnull, hpos⟩
  have hdot_zero : ∑ κ : Fin (2 * (K + 2)) → Fin 4, w κ * gTree T κ = 0 :=
    sum_mul_eq_zero_of_mem_span hw_supp hnull (gTree_mem_planarSpan T)
  have hterm_nonneg : ∀ κ : Fin (2 * (K + 2)) → Fin 4, 0 ≤ w κ * gTree T κ := by
    intro κ
    by_cases hκ : ProperRingColoring (2 * (K + 2)) 4 κ
    · by_cases hS : S0 T κ
      · rw [gTree_zero_on_S0 T κ hS, mul_zero]
      · exact mul_nonneg (le_of_lt (hpos κ hκ hS)) (gTree_nonneg T κ)
    · rw [hw_supp κ hκ, zero_mul]
  have halt_pos : 0 < w (altBoundary (2 * (K + 2))) * gTree T (altBoundary (2 * (K + 2))) :=
    mul_pos (hpos _ altBoundary_proper (not_S0_TileTree_alt T)) (gTree_pos_alt T)
  have hdot_pos : 0 < ∑ κ : Fin (2 * (K + 2)) → Fin 4, w κ * gTree T κ :=
    Finset.sum_pos' (fun κ _ => hterm_nonneg κ) ⟨_, Finset.mem_univ _, halt_pos⟩
  omega

/-- Explicit degree-`14` configuration (`K = 5` `T_6` tiles, `30` interior degree-`5` vertices,
outer `14`-ring). -/
def deg14Tree : TileTree 5 :=
  .step (.step (.step (.step .base 0) 0) 0) 0

/-- **Degree-14 Zero-Kempe (`PlanarSpanFarkas`) Obstruction Theorem**:
`deg14Tree` has a 14-vertex boundary ring and 30 interior vertices of exact degree `5`, yet its
planar ghost `gTree deg14Tree` witnesses that no Zero-Kempe Farkas nullspace certificate exists on
the 14-ring. -/
theorem deg14_zero_kempe_obstruction :
    Fintype.card (Fin 5 × Fin 6) = 30 ∧
    (∀ p : Fin 5 × Fin 6, (graph deg14Tree).degree (.inr p) = 5) ∧
    (∀ κ : Fin 14 → Fin 4, 0 ≤ gTree deg14Tree κ) ∧
    (∀ κ : Fin 14 → Fin 4, S0 deg14Tree κ → gTree deg14Tree κ = 0) ∧
    0 < gTree deg14Tree (altBoundary 14) ∧
    ProperRingColoring 14 4 (altBoundary 14) ∧
    ¬ S0 deg14Tree (altBoundary 14) ∧
    gTree deg14Tree ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := 14) (q := 4))) ∧
    ¬ ∃ w : (Fin 14 → Fin 4) → ℤ,
      (∀ κ, ¬ ProperRingColoring 14 4 κ → w κ = 0) ∧
      (∀ π : NCPartition 14, π.Proper → ∑ κ : Fin 14 → Fin 4, w κ * ncBasisVec π κ = 0) ∧
      (∀ κ : Fin 14 → Fin 4, ProperRingColoring 14 4 κ → ¬ S0 deg14Tree κ → 0 < w κ) :=
  ⟨by decide,
   fun p => interior_degree_five deg14Tree p,
   gTree_nonneg deg14Tree,
   gTree_zero_on_S0 deg14Tree,
   gTree_pos_alt deg14Tree,
   altBoundary_proper (K := 5),
   not_S0_TileTree_alt deg14Tree,
   gTree_mem_planarSpan deg14Tree,
   no_zero_kempe_farkas_cert_TileTree deg14Tree⟩

end ClassicalTree
end TileTree

/-! ### 2.2 Strong Greedy Deletion Lemma on `T_6` -/

/-- Explicit `{1, 2, 3}`-colouring witness table on `T_6` when interior vertex `v ∈ {6..11}` is
deleted and parent-bridge colour `f ∈ {1, 2, 3}` is forbidden on `wAB = 9`. -/
def delWitnessT6 (v : Fin 12) (f : Fin 4) : Fin 12 → Fin 4 :=
  let (c6, c7, c8, c9, c10, c11) : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    match v.val, f.val with
    | 6, 2 => (1, 1, 2, 3, 3, 3)
    | 6, _ => (1, 1, 2, 2, 3, 3)
    | 7, 2 => (1, 1, 2, 3, 3, 3)
    | 7, _ => (1, 1, 2, 2, 3, 3)
    | 8, 1 => (1, 2, 1, 3, 3, 2)
    | 8, 2 => (1, 2, 1, 3, 3, 2)
    | 8, _ => (1, 3, 1, 2, 2, 2)
    | 9, _ => (2, 3, 1, 1, 2, 3)
    | 10, 1 => (1, 2, 3, 3, 1, 2)
    | 10, 2 => (1, 2, 3, 3, 1, 2)
    | 10, _ => (1, 3, 2, 2, 1, 3)
    | 11, 1 => (2, 1, 3, 3, 2, 1)
    | 11, 2 => (2, 1, 3, 3, 2, 1)
    | _, _ => (2, 3, 1, 1, 2, 1)
  let c1 : Fin 4 := if c9 == 1 then 2 else 1
  ![0, c1, 0, 1, 0, 1, c6, c7, c8, c9, c10, c11]

/-- **Strong Greedy Deletion Lemma on `T_6`**:
For every deleted interior vertex `v ∈ {6..11}` and every forbidden parent-bridge colour
`f ∈ {1, 2, 3}`, there exists a proper `{1, 2, 3}`-colouring of `T_6 \ {v}` avoiding `0` on the
remaining 5 interior vertices, setting hubs `A = B = C = 0`, avoiding `f` on `wAB = 9`, and
avoiding `1` on `wBC = 10` and `wCA = 11`. -/
theorem t6_deleted_vertex_colorable (v : Fin 12) (hv : 6 ≤ v.val) (f : Fin 4) (hf : f ≠ 0) :
    ∃ c : Fin 12 → Fin 4,
      c 0 = 0 ∧ c 2 = 0 ∧ c 4 = 0 ∧
      (∀ u : Fin 12, 6 ≤ u.val → u ≠ v → c u ≠ 0) ∧
      (v ≠ 9 → c 9 ≠ f) ∧
      (v ≠ 10 → c 10 ≠ 1) ∧
      (v ≠ 11 → c 11 ≠ 1) ∧
      (∀ u w : Fin 12, T6Graph.Adj u w → u ≠ v → w ≠ v → c u ≠ c w) := by
  have hok :
      ∀ v : Fin 12, 6 ≤ v.val → ∀ f : Fin 4, f ≠ 0 →
        let c := delWitnessT6 v f
        c 0 = 0 ∧ c 2 = 0 ∧ c 4 = 0 ∧
        (∀ u : Fin 12, 6 ≤ u.val → u ≠ v → c u ≠ 0) ∧
        (v ≠ 9 → c 9 ≠ f) ∧
        (v ≠ 10 → c 10 ≠ 1) ∧
        (v ≠ 11 → c 11 ≠ 1) ∧
        (∀ u w : Fin 12, T6Graph.Adj u w → u ≠ v → w ≠ v → c u ≠ c w) := by
    decide +kernel
  exact ⟨delWitnessT6 v f, hok v hv f hf⟩

/-! ## 3. The Explicit `132`-Vertex Spherical Triangulation `G132` -/

/-- The 20 oriented triangular faces `(A, B, C)` of `SimpleGraph.Icosahedron`. -/
def icoFaces20 : List (Fin 12 × Fin 12 × Fin 12) :=
  [(0, 1, 8), (1, 0, 5), (5, 0, 11), (0, 7, 11), (7, 0, 8),
   (1, 2, 8), (2, 1, 6), (1, 5, 6), (2, 3, 9), (3, 2, 6),
   (8, 2, 9), (3, 4, 10), (4, 3, 6), (9, 3, 10), (4, 5, 11),
   (5, 4, 6), (10, 4, 11), (7, 8, 9), (7, 9, 10), (7, 10, 11)]

/-- Certifies that `icoFaces20` matches `SimpleGraph.Icosahedron`'s 20 faces from
`representatives` and `nextTable`, and that every edge in `endpoints` is flanked by two distinct
icosahedral faces via `labelTable`. -/
theorem icoFaces20_matches_icosahedron :
    icoFaces20.length = 20 ∧
    (List.finRange 20).all (fun f =>
      let r := SimpleGraph.Icosahedron.representatives f
      let c := SimpleGraph.Icosahedron.nextTable r.snd r.fst
      icoFaces20.getD f.val (0, 0, 0) == (r.fst, r.snd, c)) = true ∧
    (List.finRange 30).all (fun e =>
      let (u, v) := SimpleGraph.Icosahedron.endpoints e
      let f1 := SimpleGraph.Icosahedron.labelTable u v
      let f2 := SimpleGraph.Icosahedron.labelTable v u
      f1 != f2) = true := by
  decide +kernel

/-- Bridge vertex `w_{uv}` inside icosahedral face `f` (`12 + 6*f + {3,4,5}`). -/
def wVertexOnFace (f : Fin 20) (u v : Fin 12) : Fin 132 :=
  let (A, B, C) := icoFaces20.getD f.val (0, 0, 0)
  let b := 12 + 6 * f.val
  if (u == A && v == B) || (u == B && v == A) then ⟨b + 3, by omega⟩
  else if (u == B && v == C) || (u == C && v == B) then ⟨b + 4, by omega⟩
  else ⟨b + 5, by omega⟩

private def sort3 (x y z : Fin 132) : Fin 132 × Fin 132 × Fin 132 :=
  let (a, b) := if x ≤ y then (x, y) else (y, x)
  if z ≤ a then (z, a, b)
  else if z ≤ b then (a, z, b)
  else (a, b, z)

/-- All 260 sorted triangular faces `(a < b < c)` of `G132`: `200` interior/hub tile triangles
(`10` per icosahedral face) plus `60` flanking hub triangles (`2` per icosahedral edge). -/
def g132Triangles : List (Fin 132 × Fin 132 × Fin 132) :=
  let tileTris := (List.finRange 20).flatMap fun f =>
    let (A, B, C) := icoFaces20.getD f.val (0, 0, 0)
    let b := 12 + 6 * f.val
    let hA : Fin 132 := ⟨A.val, by omega⟩
    let hB : Fin 132 := ⟨B.val, by omega⟩
    let hC : Fin 132 := ⟨C.val, by omega⟩
    let sA : Fin 132 := ⟨b, by omega⟩
    let sB : Fin 132 := ⟨b + 1, by omega⟩
    let sC : Fin 132 := ⟨b + 2, by omega⟩
    let wAB : Fin 132 := ⟨b + 3, by omega⟩
    let wBC : Fin 132 := ⟨b + 4, by omega⟩
    let wCA : Fin 132 := ⟨b + 5, by omega⟩
    [(sA, sB, sC), (sA, sB, wAB), (sB, sC, wBC), (sC, sA, wCA),
     (hA, sA, wAB), (hA, sA, wCA), (hB, sB, wAB), (hB, sB, wBC),
     (hC, sC, wBC), (hC, sC, wCA)].map fun (x, y, z) => sort3 x y z
  let bridgeTris := (List.finRange 30).flatMap fun e =>
    let (u, v) := SimpleGraph.Icosahedron.endpoints e
    let f1 := SimpleGraph.Icosahedron.labelTable u v
    let f2 := SimpleGraph.Icosahedron.labelTable v u
    let w1 := wVertexOnFace f1 u v
    let w2 := wVertexOnFace f2 u v
    [sort3 ⟨u.val, by omega⟩ w1 w2, sort3 ⟨v.val, by omega⟩ w1 w2]
  tileTris ++ bridgeTris

/-- Explicit per-vertex neighbor lists of `G132` (`15` neighbors for hubs `0..11`, `5` neighbors
for tile vertices `12..131`), certified below to match `g132Triangles` edge-for-edge. -/
def g132NbrsList : List (List (Fin 132)) := [
  [12, 15, 17, 19, 21, 22, 25, 27, 28, 30, 33, 35, 37, 39, 40],
  [13, 15, 16, 18, 21, 23, 42, 45, 47, 49, 51, 52, 54, 57, 59],
  [43, 45, 46, 48, 51, 53, 60, 63, 65, 67, 69, 70, 73, 75, 76],
  [61, 63, 64, 66, 69, 71, 78, 81, 83, 85, 87, 88, 91, 93, 94],
  [79, 81, 82, 84, 87, 89, 96, 99, 101, 103, 105, 106, 109, 111, 112],
  [20, 22, 23, 24, 27, 29, 55, 57, 58, 97, 99, 100, 102, 105, 107],
  [50, 52, 53, 56, 58, 59, 68, 70, 71, 86, 88, 89, 104, 106, 107],
  [31, 33, 34, 36, 39, 41, 114, 117, 119, 120, 123, 125, 126, 129, 131],
  [14, 16, 17, 38, 40, 41, 44, 46, 47, 72, 75, 77, 115, 117, 118],
  [62, 64, 65, 74, 76, 77, 90, 93, 95, 116, 118, 119, 121, 123, 124],
  [80, 82, 83, 92, 94, 95, 108, 111, 113, 122, 124, 125, 127, 129, 130],
  [26, 28, 29, 32, 34, 35, 98, 100, 101, 110, 112, 113, 128, 130, 131],
  [0, 13, 14, 15, 17], [1, 12, 14, 15, 16], [8, 12, 13, 16, 17],
  [0, 1, 12, 13, 21], [1, 8, 13, 14, 47], [0, 8, 12, 14, 40],
  [1, 19, 20, 21, 23], [0, 18, 20, 21, 22], [5, 18, 19, 22, 23],
  [0, 1, 15, 18, 19], [0, 5, 19, 20, 27], [1, 5, 18, 20, 57],
  [5, 25, 26, 27, 29], [0, 24, 26, 27, 28], [11, 24, 25, 28, 29],
  [0, 5, 22, 24, 25], [0, 11, 25, 26, 35], [5, 11, 24, 26, 100],
  [0, 31, 32, 33, 35], [7, 30, 32, 33, 34], [11, 30, 31, 34, 35],
  [0, 7, 30, 31, 39], [7, 11, 31, 32, 131], [0, 11, 28, 30, 32],
  [7, 37, 38, 39, 41], [0, 36, 38, 39, 40], [8, 36, 37, 40, 41],
  [0, 7, 33, 36, 37], [0, 8, 17, 37, 38], [7, 8, 36, 38, 117],
  [1, 43, 44, 45, 47], [2, 42, 44, 45, 46], [8, 42, 43, 46, 47],
  [1, 2, 42, 43, 51], [2, 8, 43, 44, 75], [1, 8, 16, 42, 44],
  [2, 49, 50, 51, 53], [1, 48, 50, 51, 52], [6, 48, 49, 52, 53],
  [1, 2, 45, 48, 49], [1, 6, 49, 50, 59], [2, 6, 48, 50, 70],
  [1, 55, 56, 57, 59], [5, 54, 56, 57, 58], [6, 54, 55, 58, 59],
  [1, 5, 23, 54, 55], [5, 6, 55, 56, 107], [1, 6, 52, 54, 56],
  [2, 61, 62, 63, 65], [3, 60, 62, 63, 64], [9, 60, 61, 64, 65],
  [2, 3, 60, 61, 69], [3, 9, 61, 62, 93], [2, 9, 60, 62, 76],
  [3, 67, 68, 69, 71], [2, 66, 68, 69, 70], [6, 66, 67, 70, 71],
  [2, 3, 63, 66, 67], [2, 6, 53, 67, 68], [3, 6, 66, 68, 88],
  [8, 73, 74, 75, 77], [2, 72, 74, 75, 76], [9, 72, 73, 76, 77],
  [2, 8, 46, 72, 73], [2, 9, 65, 73, 74], [8, 9, 72, 74, 118],
  [3, 79, 80, 81, 83], [4, 78, 80, 81, 82], [10, 78, 79, 82, 83],
  [3, 4, 78, 79, 87], [4, 10, 79, 80, 111], [3, 10, 78, 80, 94],
  [4, 85, 86, 87, 89], [3, 84, 86, 87, 88], [6, 84, 85, 88, 89],
  [3, 4, 81, 84, 85], [3, 6, 71, 85, 86], [4, 6, 84, 86, 106],
  [9, 91, 92, 93, 95], [3, 90, 92, 93, 94], [10, 90, 91, 94, 95],
  [3, 9, 64, 90, 91], [3, 10, 83, 91, 92], [9, 10, 90, 92, 124],
  [4, 97, 98, 99, 101], [5, 96, 98, 99, 100], [11, 96, 97, 100, 101],
  [4, 5, 96, 97, 105], [5, 11, 29, 97, 98], [4, 11, 96, 98, 112],
  [5, 103, 104, 105, 107], [4, 102, 104, 105, 106], [6, 102, 103, 106, 107],
  [4, 5, 99, 102, 103], [4, 6, 89, 103, 104], [5, 6, 58, 102, 104],
  [10, 109, 110, 111, 113], [4, 108, 110, 111, 112], [11, 108, 109, 112, 113],
  [4, 10, 82, 108, 109], [4, 11, 101, 109, 110], [10, 11, 108, 110, 130],
  [7, 115, 116, 117, 119], [8, 114, 116, 117, 118], [9, 114, 115, 118, 119],
  [7, 8, 41, 114, 115], [8, 9, 77, 115, 116], [7, 9, 114, 116, 123],
  [7, 121, 122, 123, 125], [9, 120, 122, 123, 124], [10, 120, 121, 124, 125],
  [7, 9, 119, 120, 121], [9, 10, 95, 121, 122], [7, 10, 120, 122, 129],
  [7, 127, 128, 129, 131], [10, 126, 128, 129, 130], [11, 126, 127, 130, 131],
  [7, 10, 125, 126, 127], [10, 11, 113, 127, 128], [7, 11, 34, 126, 128]
]

def g132AdjBool (u v : Fin 132) : Bool :=
  (g132NbrsList.getD u.val []).contains v

set_option maxRecDepth 20000 in
theorem g132Nbrs_checks :
    g132NbrsList.length = 132 ∧
    g132Triangles.length = 260 ∧
    g132Triangles.Nodup ∧
    g132Triangles.all (fun (a, b, c) => decide (a < b ∧ b < c)) = true ∧
    (List.finRange 132).all (fun u =>
      let ns := g132NbrsList.getD u.val []
      ns.Nodup && !(ns.contains u) &&
      Nat.beq ns.length (if u.val < 12 then 15 else 5) &&
      ns.all fun v => (g132NbrsList.getD v.val []).contains u) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem g132_matches_triangles :
    g132Triangles.all (fun (a, b, c) =>
      g132AdjBool a b && g132AdjBool b c && g132AdjBool a c) = true ∧
    (List.finRange 132).all (fun u =>
      (g132NbrsList.getD u.val []).all fun v =>
        g132Triangles.any fun (a, b, c) =>
          (u == a && v == b) || (u == b && v == a) ||
          (u == b && v == c) || (u == c && v == b) ||
          (u == a && v == c) || (u == c && v == a)) = true := by
  decide +kernel

/-- The explicit `132`-vertex spherical triangulation `G132` obtained by substituting 20 `T_6` tiles
into the 20 faces of the icosahedron, deleting all 30 hub-hub edges, and connecting the 30
opposite bridge pairs with 60 flanking hub triangles. -/
def G132 : SimpleGraph (Fin 132) where
  Adj u v := g132AdjBool u v = true
  symm := ⟨by
    intro u v huv
    have hall := List.all_eq_true.mp g132Nbrs_checks.2.2.2.2 u (List.mem_finRange u)
    simp only [Bool.and_eq_true, List.all_eq_true] at hall
    exact hall.2 v (List.contains_iff_mem.mp huv)⟩
  loopless := ⟨by
    intro u hu
    have hall := List.all_eq_true.mp g132Nbrs_checks.2.2.2.2 u (List.mem_finRange u)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
    change g132AdjBool u u = true at hu
    unfold g132AdjBool at hu
    rw [hall.1.1.2] at hu
    cases hu⟩

instance : DecidableRel G132.Adj := fun u v =>
  inferInstanceAs (Decidable (g132AdjBool u v = true))

private theorem g132_neighborFinset_eq (u : Fin 132) :
    G132.neighborFinset u = (g132NbrsList.getD u.val []).toFinset := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
  change (g132NbrsList.getD u.val []).contains v = true ↔ v ∈ g132NbrsList.getD u.val []
  exact List.contains_iff_mem

theorem G132_hub_degree (v : Fin 132) (hv : v.val < 12) : G132.degree v = 15 := by
  have hall := List.all_eq_true.mp g132Nbrs_checks.2.2.2.2 v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hall
  have hnodup : (g132NbrsList.getD v.val []).Nodup := hall.1.1.1
  have hlen : (g132NbrsList.getD v.val []).length = 15 := by simpa [hv] using hall.1.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, g132_neighborFinset_eq,
    List.toFinset_card_of_nodup hnodup, hlen]

theorem G132_tile_degree (v : Fin 132) (hv : 12 ≤ v.val) : G132.degree v = 5 := by
  have hall := List.all_eq_true.mp g132Nbrs_checks.2.2.2.2 v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hall
  have hnodup : (g132NbrsList.getD v.val []).Nodup := hall.1.1.1
  have hlen : (g132NbrsList.getD v.val []).length = 5 := by
    have hnot : ¬ v.val < 12 := by omega
    simpa [hnot] using hall.1.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, g132_neighborFinset_eq,
    List.toFinset_card_of_nodup hnodup, hlen]

set_option maxRecDepth 20000 in
theorem G132_edge_count : G132.edgeFinset.card = 390 := by
  have hsum_val : ∑ v : Fin 132, (if v.val < 12 then 15 else 5) = 780 := by decide +kernel
  have hsum : ∑ v : Fin 132, G132.degree v = 780 := by
    calc
      ∑ v : Fin 132, G132.degree v
          = ∑ v : Fin 132, (if v.val < 12 then 15 else 5) := by
            apply Finset.sum_congr rfl
            intro v _
            split_ifs with hv
            · exact G132_hub_degree v hv
            · exact G132_tile_degree v (by omega)
      _ = 780 := hsum_val
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G132
  omega

set_option maxRecDepth 20000 in
private theorem g132_tri_checks :
    g132Triangles.all (fun (a, b, c) =>
      g132AdjBool a b && g132AdjBool b c && g132AdjBool a c) = true ∧
    (List.finRange 132).all (fun a =>
      (g132NbrsList.getD a.val []).all fun b =>
        (g132NbrsList.getD a.val []).all fun c =>
          !(decide (a < b ∧ b < c) && g132AdjBool b c) ||
          g132Triangles.contains (a, b, c)) = true := by
  decide +kernel

/-- Exact count of `3`-cliques (triangles) in `G132`: `(G132.cliqueFinset 3).card = 260`,
giving Euler characteristic `132 - 390 + 260 = 2`. -/
theorem G132_triangle_count :
    (G132.cliqueFinset 3).card = 260 ∧ (132 : ℤ) - 390 + 260 = 2 := by
  classical
  have hcard_list : g132Triangles.toFinset.card = 260 := by
    rw [List.toFinset_card_of_nodup g132Nbrs_checks.2.2.1, g132Nbrs_checks.2.1]
  have hbij : g132Triangles.toFinset.card = (G132.cliqueFinset 3).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2.1, p.2.2} : Finset (Fin 132))) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ hp
      have hmem : (a, b, c) ∈ g132Triangles := List.mem_toFinset.mp hp
      have hord := List.all_eq_true.mp g132Nbrs_checks.2.2.2.1 (a, b, c) hmem
      simp only [decide_eq_true_eq] at hord
      have hadj := List.all_eq_true.mp g132_tri_checks.1 (a, b, c) hmem
      simp only [Bool.and_eq_true] at hadj
      rw [SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hadj.1.1
        · exact hadj.2
        · exact G132.symm.symm _ _ hadj.1.1
        · exact absurd rfl hxy
        · exact hadj.1.2
        · exact G132.symm.symm _ _ hadj.2
        · exact G132.symm.symm _ _ hadj.1.2
        · exact absurd rfl hxy
      · have hab : a ≠ b := ne_of_lt hord.1
        have hac : a ≠ c := ne_of_lt (lt_trans hord.1 hord.2)
        have hbc : b ≠ c := ne_of_lt hord.2
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    · rintro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq
      have ho1 := List.all_eq_true.mp g132Nbrs_checks.2.2.2.1 (a₁, b₁, c₁) (List.mem_toFinset.mp h1)
      have ho2 := List.all_eq_true.mp g132Nbrs_checks.2.2.2.1 (a₂, b₂, c₂) (List.mem_toFinset.mp h2)
      simp only [decide_eq_true_eq] at ho1 ho2
      have ha12 : a₁ = a₂ := by
        have hm1 : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin 132)) := heq ▸ by simp
        have hm2 : a₂ ∈ ({a₁, b₁, c₁} : Finset (Fin 132)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h | h | h <;> rcases hm2 with h' | h' | h' <;> omega
      have hc12 : c₁ = c₂ := by
        have hm1 : c₁ ∈ ({a₂, b₂, c₂} : Finset (Fin 132)) := heq ▸ by simp
        have hm2 : c₂ ∈ ({a₁, b₁, c₁} : Finset (Fin 132)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h | h | h <;> rcases hm2 with h' | h' | h' <;> omega
      have hb12 : b₁ = b₂ := by
        have hm1 : b₁ ∈ ({a₂, b₂, c₂} : Finset (Fin 132)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        rcases hm1 with h | h | h <;> omega
      simp [ha12, hb12, hc12]
    · intro t ht
      rw [SimpleGraph.mem_cliqueFinset_iff] at ht
      obtain ⟨hclique, hcard⟩ := ht
      have ht_ne : t.Nonempty := Finset.card_pos.mp (by omega)
      let a := t.min' ht_ne
      have ha_mem : a ∈ t := Finset.min'_mem t ht_ne
      have ht1_card : (t.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha_mem, hcard]
      have ht1_ne : (t.erase a).Nonempty := Finset.card_pos.mp (by omega)
      let b := (t.erase a).min' ht1_ne
      have hb_erase : b ∈ t.erase a := Finset.min'_mem _ ht1_ne
      have hb_mem : b ∈ t := Finset.mem_of_mem_erase hb_erase
      have hab_ne : a ≠ b := (Finset.mem_erase.mp hb_erase).1.symm
      have hab : a < b := lt_of_le_of_ne (Finset.min'_le t b hb_mem) hab_ne
      have ht2_card : ((t.erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb_erase, ht1_card]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp ht2_card
      have hc_erase2 : c ∈ (t.erase a).erase b := hc_eq ▸ Finset.mem_singleton_self c
      have hc_erase1 : c ∈ t.erase a := Finset.mem_of_mem_erase hc_erase2
      have hc_mem : c ∈ t := Finset.mem_of_mem_erase hc_erase1
      have hbc_ne : b ≠ c := (Finset.mem_erase.mp hc_erase2).1.symm
      have hac_ne : a ≠ c := (Finset.mem_erase.mp hc_erase1).1.symm
      have hbc : b < c := lt_of_le_of_ne (Finset.min'_le _ c hc_erase1) hbc_ne
      have hab_adj : G132.Adj a b := hclique ha_mem hb_mem hab_ne
      have hac_adj : G132.Adj a c := hclique ha_mem hc_mem hac_ne
      have hbc_adj : G132.Adj b c := hclique hb_mem hc_mem hbc_ne
      have hb_nbr : b ∈ g132NbrsList.getD a.val [] := List.contains_iff_mem.mp hab_adj
      have hc_nbr : c ∈ g132NbrsList.getD a.val [] := List.contains_iff_mem.mp hac_adj
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp g132_tri_checks.2
        a (List.mem_finRange a)) b hb_nbr) c hc_nbr
      have h1 : (decide (a < b ∧ b < c) && g132AdjBool b c) = true :=
        (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨hab, hbc⟩, hbc_adj⟩
      rw [h1, Bool.not_true, Bool.false_or] at hchk
      refine ⟨(a, b, c), List.mem_toFinset.mpr (List.contains_iff_mem.mp hchk), ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hcard, Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]),
          Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
  exact ⟨hbij.symm.trans hcard_list, by decide⟩

/-- **Induced Subgraph Max-Degree Bound Avoiding Hubs `{0..11}`**:
Every induced subgraph of `G132` on any vertex set `S` disjoint from `{0..11}` has maximum
degree `≤ 5` (in fact, every vertex `12..131` already has degree `5` in `G132` itself). -/
theorem G132_avoiding_hubs_max_degree_le_five (S : Finset (Fin 132))
    (hnohub : ∀ v ∈ S, 12 ≤ v.val) (v : S) :
    (G132.induce (S : Set (Fin 132))).degree v ≤ 5 := by
  classical
  have hcard : (G132.induce (S : Set (Fin 132))).degree v ≤ G132.degree v.val := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro x _ y _ hxy
      exact Subtype.ext hxy
  exact hcard.trans (le_of_eq (G132_tile_degree v.val (hnohub v.val v.property)))

/-- Explicit proper 4-colouring of `G132` (colouring all 12 hubs `0..11` with `0` and the 120
degree-5 tile vertices `12..131` with `{1, 2, 3}`). -/
def col132List : List (Fin 4) :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   1, 2, 3, 3, 1, 2, 1, 3, 2, 2, 1, 3, 1, 2, 3, 3, 1, 2, 1, 2, 3, 3, 1, 2,
   1, 3, 2, 2, 1, 3, 1, 2, 3, 3, 1, 2, 1, 3, 2, 2, 1, 3, 1, 3, 2, 2, 1, 3,
   1, 2, 3, 3, 1, 2, 1, 3, 2, 2, 1, 3, 1, 2, 3, 3, 1, 2, 1, 2, 3, 3, 1, 2,
   1, 3, 2, 2, 1, 3, 1, 2, 3, 3, 1, 2, 1, 2, 3, 3, 1, 2, 1, 3, 2, 2, 1, 3,
   1, 2, 3, 3, 1, 2, 1, 3, 2, 2, 1, 3, 1, 3, 2, 2, 1, 3, 1, 3, 2, 2, 1, 3]

def col132 (v : Fin 132) : Fin 4 :=
  col132List.getD v.val 0

set_option maxRecDepth 20000 in
/-- **Pure-Kernel 4-Colourability of `G132`**: `col132` is a proper 4-colouring of `G132`. -/
theorem col132_valid : ∀ u v : Fin 132, G132.Adj u v → col132 u ≠ col132 v := by
  have h : (List.finRange 132).all (fun u =>
      (g132NbrsList.getD u.val []).all fun v =>
        col132 u != col132 v) = true := by
    decide +kernel
  intro u v huv
  have hu := List.all_eq_true.mp h u (List.mem_finRange u)
  have hv := List.all_eq_true.mp hu v (List.contains_iff_mem.mp huv)
  exact bne_iff_ne.mp hv

theorem G132_colorable_four : G132.Colorable 4 :=
  ⟨SimpleGraph.Coloring.mk col132 (fun h => col132_valid _ _ h)⟩

end FourColor.ZeroKempeObstruction
