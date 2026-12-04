import G132SphericalMap
import ZeroKempeObstruction
import PlanarSpanFarkas
import Mathlib.Combinatorics.SimpleGraph.PlaneMap.RotationSplitFills
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic

/-!
# G132ZeroKempeBridge: Rational/Real Extension, Annulus Pushforward, & `G132` Sub-Patch Obstruction

Closes Referee Gaps #1, #3, and #4 of `FourColor/ZeroKempeObstruction.lean` without modifying
any tracked baseline files:

1. **Ordered-Ring / `ℚ` / `ℝ` Extension (Gap #4a):**
   Proves `no_zero_kempe_farkas_cone_sep_orderedRing` and `no_zero_kempe_farkas_cert_orderedRing`
   for any strictly ordered commutative ring `R`, specializing to `ℚ` and `ℝ` for `T_6`, every
   `TileTree K`, and every pushed-forward sub-patch ghost. Explicitly scoped to **Zero-Kempe
   D-reducibility** (`PlanarSpanFarkas`, Gap #4b).

2. **Strong Greedy Deletion Tree Theorem (`tileTree_annulus_colorable`, Connecting Unused Lemma):**
   Inducts on `T : TileTree K` using `ZeroKempeObstruction.t6_deleted_vertex_colorable` to prove
   that for *every* interior subset `I ⊆ Fin K × Fin 6` hitting every tile of `T`, the annulus
   `TileTree.graph T \ I` admits a proper 4-colouring matching `altBoundary (2*(K+2))` on `∂T`.

3. **General Planar Annulus Pushforward Theorem (`annulusPushforward_mem_colP`):**
   Using `RotationSystem.split` / `split_fills` and the non-crossing `prevInBlock` spanning forest
   of any `π : NCPartition r_out`, proves that pushing any planar-span vector `g_out ∈ Col_ℤ(P_{r_out})`
   inward across a planar annulus `H ≤ M.graph` between two distinct `RingFace`s `R_out`, `R_in`
   always lands in `Col_ℤ(P_{r_in})`.

4. **End-to-End Sub-Patch Obstruction & `G132` Bridge (Gap #1):**
   - `tileTree_subpatch_no_zero_kempe_farkas`: combines `gTree`, `tileTree_annulus_colorable`, and
     `annulusPushforward_mem_colP` to obstruct Zero-Kempe Farkas certificates over `ℤ`, `ℚ`, `ℝ` for
     **every** sub-patch `(I, R_in)` of any `TileTree K` hitting every tile of `T`.
   - `G132_tile_embed`: explicit injective graph embeddings of all 20 `T_6` tiles into `G132`.
   - `G132_dual_cycle_separates_hubs`: linear-algebraic homology proof on the 12-vertex icosahedron
     that every nonempty even edge set in the 20-tile dual dodecahedron separates the 12 degree-15
     hubs `{0..11}` into two nonempty parts (ruling out tile-cycles inside hub-avoiding disks).

5. **Exact Degree/Ring-Size Clarification (Gap #3):**
   Proves `deg14Tree_boundary_hub0_degree` (`degree (.inl 0) = 17`), `G132_degree_dichotomy`
   (`deg ∈ {5, 15}`), and `deg14Tree_not_embed_in_G132`, transparently correcting the ring-size-14
   vs. vertex-degree-14 conflation (and noting that `T_6` is `[5^6]` on `r = 6`, not RSST `cf_2`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FourColor.ZeroKempe.G132ZeroKempeBridge

open SimpleGraph SimpleGraph.RotationSystem SimpleGraph.SphericalMap
open SimpleGraph.PlaneMapConstruction
open FourColor.PlanarSpanFarkas FourColor.ZeroKempeObstruction
open FourColor.ZeroKempe.G132SphericalMap
open scoped BigOperators

/-! ## 1. Ordered-Ring (`ℤ`, `ℚ`, `ℝ`) Zero-Kempe Farkas Obstruction (Gap #4a) -/

/-- Orthogonality of any nullspace weight vector `w : (Fin r → Fin 4) → R` against any integer
planar-span vector `g ∈ Submodule.span ℤ (Set.range ncBasisVec)`. -/
theorem sum_mul_intCast_eq_zero_of_mem_span
    {R : Type*} [CommRing R] {r : ℕ}
    {w : (Fin r → Fin 4) → R}
    (hw_supp : ∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0)
    (hnull : ∀ π : NCPartition r, π.Proper →
      ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : R) = 0)
    {g : (Fin r → Fin 4) → ℤ}
    (hg : g ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := 4)))) :
    ∑ κ : Fin r → Fin 4, w κ * (g κ : R) = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    by_cases hp : π.Proper
    · exact hnull π hp
    · apply Finset.sum_eq_zero
      intro κ _
      by_cases hκ : ProperRingColoring r 4 κ
      · rw [ncBasisVec_eq_zero_of_not_proper hκ hp, Int.cast_zero, mul_zero]
      · rw [hw_supp κ hκ, zero_mul]
  | zero =>
    simp
  | add x y _ _ ihx ihy =>
    have hadd : ∀ κ : Fin r → Fin 4,
        w κ * (((x + y) κ : ℤ) : R) = w κ * (x κ : R) + w κ * (y κ : R) := fun κ => by
      change w κ * (((x κ + y κ : ℤ) : R)) = _
      rw [Int.cast_add, mul_add]
    rw [Finset.sum_congr rfl (fun κ _ => hadd κ), Finset.sum_add_distrib, ihx, ihy, add_zero]
  | smul a x _ ih =>
    have hsmul : ∀ κ : Fin r → Fin 4,
        w κ * (((a • x) κ : ℤ) : R) = (a : R) * (w κ * (x κ : R)) := fun κ => by
      change w κ * (((a * x κ : ℤ) : R)) = _
      rw [Int.cast_mul]; ring
    rw [Finset.sum_congr rfl (fun κ _ => hsmul κ), ← Finset.mul_sum, ih, mul_zero]

private theorem intCast_nonneg_of_nonneg
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {z : ℤ} (hz : 0 ≤ z) : (0 : R) ≤ (z : R) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  simp only [Int.cast_natCast]
  exact Nat.cast_nonneg k

private theorem intCast_pos_of_pos
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {z : ℤ} (hz : 0 < z) : (0 : R) < (z : R) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hz)
  have hk : 0 < k := by omega
  simp only [Int.cast_natCast]
  exact Nat.cast_pos.mpr hk

/-- **General Ordered-Ring Cone-Separation Obstruction**:
Any non-negative integer planar-span ghost `g` vanishing on `S0` and strictly positive at a proper
non-extendable colouring `κ₀` rules out any `R`-valued Farkas certificate (`R = ℤ, ℚ, ℝ, ...`)
even under the weakened non-negativity condition `0 ≤ w κ` on `¬ S0` and `0 < w κ₀`. -/
theorem no_zero_kempe_farkas_cone_sep_orderedRing
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {g : (Fin r → Fin 4) → ℤ}
    (hg_span : g ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := 4))))
    (hg_nn : ∀ κ, ProperRingColoring r 4 κ → 0 ≤ g κ)
    (hg_zero : ∀ κ, S0 κ → g κ = 0)
    {κ₀ : Fin r → Fin 4}
    (_hκ₀_prop : ProperRingColoring r 4 κ₀) (_hκ₀_not : ¬ S0 κ₀) (hκ₀_pos : 0 < g κ₀) :
    ¬ ∃ w : (Fin r → Fin 4) → R,
      (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
      (∀ π : NCPartition r, π.Proper → ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : R) = 0) ∧
      (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0 κ → 0 ≤ w κ) ∧
      0 < w κ₀ := by
  rintro ⟨w, hw_supp, hnull, hnn, hw₀⟩
  have hzero : ∑ κ : Fin r → Fin 4, w κ * (g κ : R) = 0 :=
    sum_mul_intCast_eq_zero_of_mem_span hw_supp hnull hg_span
  have hterm_nn : ∀ κ : Fin r → Fin 4, 0 ≤ w κ * (g κ : R) := by
    intro κ
    by_cases hκ : ProperRingColoring r 4 κ
    · by_cases hS : S0 κ
      · rw [hg_zero κ hS, Int.cast_zero, mul_zero]
      · exact mul_nonneg (hnn κ hκ hS) (intCast_nonneg_of_nonneg (hg_nn κ hκ))
    · rw [hw_supp κ hκ, zero_mul]
  have hpos₀ : 0 < w κ₀ * (g κ₀ : R) :=
    mul_pos hw₀ (intCast_pos_of_pos hκ₀_pos)
  have hsum_pos : 0 < ∑ κ : Fin r → Fin 4, w κ * (g κ : R) :=
    Finset.sum_pos' (fun κ _ => hterm_nn κ) ⟨κ₀, Finset.mem_univ κ₀, hpos₀⟩
  exact ne_of_gt hsum_pos hzero

/-- **General Ordered-Ring Zero-Kempe Farkas Obstruction** (`0 < w κ` on all proper `¬ S0`). -/
theorem no_zero_kempe_farkas_cert_orderedRing
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {r : ℕ} {S0 : (Fin r → Fin 4) → Prop} {g : (Fin r → Fin 4) → ℤ}
    (hg_span : g ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r) (q := 4))))
    (hg_nn : ∀ κ, ProperRingColoring r 4 κ → 0 ≤ g κ)
    (hg_zero : ∀ κ, S0 κ → g κ = 0)
    (hg_pos : ∃ κ₀, ProperRingColoring r 4 κ₀ ∧ ¬ S0 κ₀ ∧ 0 < g κ₀) :
    ¬ ∃ w : (Fin r → Fin 4) → R,
      (∀ κ, ¬ ProperRingColoring r 4 κ → w κ = 0) ∧
      (∀ π : NCPartition r, π.Proper → ∑ κ : Fin r → Fin 4, w κ * (ncBasisVec π κ : R) = 0) ∧
      (∀ κ : Fin r → Fin 4, ProperRingColoring r 4 κ → ¬ S0 κ → 0 < w κ) := by
  obtain ⟨κ₀, hprop, hnot, hpos⟩ := hg_pos
  rintro ⟨w, hw_supp, hnull, hstrict⟩
  exact no_zero_kempe_farkas_cone_sep_orderedRing (R := R) hg_span hg_nn hg_zero hprop hnot hpos
    ⟨w, hw_supp, hnull, fun κ hκ hS => le_of_lt (hstrict κ hκ hS), hstrict κ₀ hprop hnot⟩

/-- No **rational** (`ℚ`) Zero-Kempe Farkas certificate exists for `T_6`. -/
theorem no_zero_kempe_farkas_cert_T6_rat :
    ¬ ∃ w : (Fin 6 → Fin 4) → ℚ,
      (∀ κ, ¬ ProperRingColoring 6 4 κ → w κ = 0) ∧
      (∀ π : NCPartition 6, π.Proper → ∑ κ : Fin 6 → Fin 4, w κ * (ncBasisVec π κ : ℚ) = 0) ∧
      (∀ κ : Fin 6 → Fin 4, ProperRingColoring 6 4 κ → ¬ S0_T6 κ → 0 < w κ) :=
  no_zero_kempe_farkas_cert_orderedRing (R := ℚ)
    g6_mem_planarSpan.2.2 g6_nonneg_on_proper g6_zero_on_S0
    ⟨![0, 1, 0, 1, 0, 1], g6_pos_alt.2.1, g6_pos_alt.2.2, by rw [g6_pos_alt.1]; omega⟩

/-- No **real** (`ℝ`) Zero-Kempe Farkas certificate exists for `T_6`. -/
theorem no_zero_kempe_farkas_cert_T6_real :
    ¬ ∃ w : (Fin 6 → Fin 4) → ℝ,
      (∀ κ, ¬ ProperRingColoring 6 4 κ → w κ = 0) ∧
      (∀ π : NCPartition 6, π.Proper → ∑ κ : Fin 6 → Fin 4, w κ * (ncBasisVec π κ : ℝ) = 0) ∧
      (∀ κ : Fin 6 → Fin 4, ProperRingColoring 6 4 κ → ¬ S0_T6 κ → 0 < w κ) :=
  no_zero_kempe_farkas_cert_orderedRing (R := ℝ)
    g6_mem_planarSpan.2.2 g6_nonneg_on_proper g6_zero_on_S0
    ⟨![0, 1, 0, 1, 0, 1], g6_pos_alt.2.1, g6_pos_alt.2.2, by rw [g6_pos_alt.1]; omega⟩

/-- No **rational** (`ℚ`) Zero-Kempe Farkas certificate exists for any `T : TileTree K`. -/
theorem no_zero_kempe_farkas_cert_TileTree_rat {K : ℕ} (T : TileTree K) :
    ¬ ∃ w : (Fin (2 * (K + 2)) → Fin 4) → ℚ,
      (∀ κ, ¬ ProperRingColoring (2 * (K + 2)) 4 κ → w κ = 0) ∧
      (∀ π : NCPartition (2 * (K + 2)), π.Proper →
        ∑ κ : Fin (2 * (K + 2)) → Fin 4, w κ * (ncBasisVec π κ : ℚ) = 0) ∧
      (∀ κ : Fin (2 * (K + 2)) → Fin 4,
        ProperRingColoring (2 * (K + 2)) 4 κ → ¬ TileTree.S0 T κ → 0 < w κ) :=
  no_zero_kempe_farkas_cert_orderedRing (R := ℚ)
    (TileTree.gTree_mem_planarSpan T) (fun κ _ => TileTree.gTree_nonneg T κ)
    (TileTree.gTree_zero_on_S0 T)
    ⟨TileTree.altBoundary (2 * (K + 2)), TileTree.altBoundary_proper,
      TileTree.not_S0_TileTree_alt T, TileTree.gTree_pos_alt T⟩

/-- No **real** (`ℝ`) Zero-Kempe Farkas certificate exists for any `T : TileTree K`. -/
theorem no_zero_kempe_farkas_cert_TileTree_real {K : ℕ} (T : TileTree K) :
    ¬ ∃ w : (Fin (2 * (K + 2)) → Fin 4) → ℝ,
      (∀ κ, ¬ ProperRingColoring (2 * (K + 2)) 4 κ → w κ = 0) ∧
      (∀ π : NCPartition (2 * (K + 2)), π.Proper →
        ∑ κ : Fin (2 * (K + 2)) → Fin 4, w κ * (ncBasisVec π κ : ℝ) = 0) ∧
      (∀ κ : Fin (2 * (K + 2)) → Fin 4,
        ProperRingColoring (2 * (K + 2)) 4 κ → ¬ TileTree.S0 T κ → 0 < w κ) :=
  no_zero_kempe_farkas_cert_orderedRing (R := ℝ)
    (TileTree.gTree_mem_planarSpan T) (fun κ _ => TileTree.gTree_nonneg T κ)
    (TileTree.gTree_zero_on_S0 T)
    ⟨TileTree.altBoundary (2 * (K + 2)), TileTree.altBoundary_proper,
      TileTree.not_S0_TileTree_alt T, TileTree.gTree_pos_alt T⟩

/-! ## 2. Strong Greedy Deletion Tree Theorem (`tileTree_annulus_colorable`) -/

private theorem t6_adj_classification :
    ∀ a b : Fin 12, t6AdjBool a b = true →
      (a.val < 6 ∧ b.val < 6 ∧ a.val % 2 ≠ b.val % 2) ∨
      (a.val < 6 ∧ 6 ≤ b.val ∧
        ((a.val = 0 ∨ a.val = 2 ∨ a.val = 4) ∨
         (a.val = 1 ∧ b.val = 9) ∨ (a.val = 3 ∧ b.val = 10) ∨ (a.val = 5 ∧ b.val = 11))) ∨
      (6 ≤ a.val ∧ b.val < 6 ∧
        ((b.val = 0 ∨ b.val = 2 ∨ b.val = 4) ∨
         (b.val = 1 ∧ a.val = 9) ∨ (b.val = 3 ∧ a.val = 10) ∨ (b.val = 5 ∧ a.val = 11))) ∨
      (6 ≤ a.val ∧ 6 ≤ b.val) := by
  decide +kernel

private theorem leafEdgeBool_classification :
    ∀ a b : Fin 12, TileTree.leafEdgeBool a b = true →
      t6AdjBool a b = true ∧
      ((a.val = 1 ∧ b.val = 9) ∨ (a.val = 9 ∧ b.val = 1) ∨
       (a.val ≠ 1 ∧ b.val ≠ 1)) := by
  decide +kernel

/-- **Strong Greedy Deletion Tree Theorem**:
For *every* `K ≥ 1`, *every* `T : TileTree K`, and *every* deleted interior vertex set
`I : Finset (Fin K × Fin 6)` hitting every tile of `T` (`∀ t : Fin K, ∃ j : Fin 6, (t, j) ∈ I`),
there exists a proper 4-colouring of the annulus `TileTree.graph T \ I` extending the alternating
boundary colouring `altBoundary (2 * (K + 2))` (`hubs = 0`, `outer bridges = 1`) on `∂T`.
Directly invokes `ZeroKempeObstruction.t6_deleted_vertex_colorable`. -/
theorem tileTree_annulus_colorable :
    ∀ {K : ℕ} (T : TileTree K) (I : Finset (Fin K × Fin 6)),
      (∀ t : Fin K, ∃ j : Fin 6, (t, j) ∈ I) →
      ∃ c : TileTree.Vert K → Fin 4,
        (∀ i : Fin (2 * (K + 2)), c (.inl i) = TileTree.altBoundary (2 * (K + 2)) i) ∧
        (∀ p : Fin K × Fin 6, p ∉ I → c (.inr p) ≠ 0) ∧
        (∀ j : Fin (K + 2), TileTree.bridgePartner T j ∉ I → c (.inr (TileTree.bridgePartner T j)) ≠ 1) ∧
        (∀ u v : TileTree.Vert K, (TileTree.graph T).Adj u v →
          (∀ p ∈ I, u ≠ .inr p) → (∀ p ∈ I, v ≠ .inr p) → c u ≠ c v)
  | _, .base, I, hhit => by
    obtain ⟨j₀, hj₀⟩ := hhit 0
    let v₀ : Fin 12 := ⟨6 + j₀.val, by omega⟩
    have hv₀ : 6 ≤ v₀.val := by dsimp only [v₀]; omega
    obtain ⟨c6, hc0, hc2, hc4, hne0, hne9, hne10, hne11, hprop6⟩ :=
      t6_deleted_vertex_colorable v₀ hv₀ 1 (by decide)
    let to12 : TileTree.Vert 1 → Fin 12
      | .inl i => ⟨i.val, by omega⟩
      | .inr (_, j) => ⟨6 + j.val, by omega⟩
    let c : TileTree.Vert 1 → Fin 4
      | .inl i => TileTree.altBoundary 6 i
      | .inr (_, j) => c6 ⟨6 + j.val, by omega⟩
    have hnot_del : ∀ j : Fin 6, (0, j) ∉ I → (⟨6 + j.val, by omega⟩ : Fin 12) ≠ v₀ := by
      intro j hj heq
      have hval : j.val = j₀.val := by
        have hv : (⟨6 + j.val, by omega⟩ : Fin 12).val = v₀.val := congrArg Fin.val heq
        dsimp only [v₀] at hv; omega
      exact hj (by convert hj₀ using 2; exact Fin.ext hval)
    refine ⟨c, fun _ => rfl, ?_, ?_, ?_⟩
    · rintro ⟨t, j⟩ hp
      have ht0 : t = 0 := Fin.ext (by omega)
      subst ht0
      exact hne0 ⟨6 + j.val, by omega⟩ (by dsimp; omega) (hnot_del j hp)
    · intro j hj
      fin_cases j
      · exact hne9 (hnot_del 3 hj).symm
      · exact hne10 (hnot_del 4 hj).symm
      · exact hne11 (hnot_del 5 hj).symm
    · intro u v huv hu hv
      have hadj : t6AdjBool (to12 u) (to12 v) = true := huv
      rcases u with iu | ⟨tu, ju⟩ <;> rcases v with iv | ⟨tv, jv⟩
      · rcases t6_adj_classification (to12 (.inl iu)) (to12 (.inl iv)) hadj with
          ⟨_, _, hpar⟩ | ⟨_, hge, _⟩ | ⟨hge, _, _⟩ | ⟨hge, _⟩
        · dsimp only [to12] at hpar
          dsimp only [c, TileTree.altBoundary]
          split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) hpar
          · decide
          · decide
          · exfalso; omega
        · dsimp only [to12] at hge; omega
        · dsimp only [to12] at hge; omega
        · dsimp only [to12] at hge; omega
      · have htv : tv = 0 := Fin.ext (by omega); subst htv
        have hv_not : (0, jv) ∉ I := fun h => hv (0, jv) h rfl
        have hv_ne0 : c6 ⟨6 + jv.val, by omega⟩ ≠ 0 :=
          hne0 ⟨6 + jv.val, by omega⟩ (by dsimp; omega) (hnot_del jv hv_not)
        rcases t6_adj_classification (to12 (.inl iu)) (to12 (.inr (0, jv))) hadj with
          ⟨_, hlt, _⟩ | ⟨_, _, hcases⟩ | ⟨hge, _, _⟩ | ⟨hge, _⟩
        · dsimp only [to12] at hlt; omega
        · dsimp only [to12] at hcases
          dsimp only [c, TileTree.altBoundary]
          rcases hcases with (h0 | h2 | h4) | ⟨h1, h9⟩ | ⟨h3, h10⟩ | ⟨h5, h11⟩
          · rw [ite_eq_left (by omega : iu.val % 2 = 0)]; exact hv_ne0.symm
          · rw [ite_eq_left (by omega : iu.val % 2 = 0)]; exact hv_ne0.symm
          · rw [ite_eq_left (by omega : iu.val % 2 = 0)]; exact hv_ne0.symm
          · rw [ite_eq_right (by omega : iu.val % 2 ≠ 0)]
            have hjv3 : jv = 3 := Fin.ext (by omega); subst hjv3
            exact (hne9 (hnot_del 3 hv_not).symm).symm
          · rw [ite_eq_right (by omega : iu.val % 2 ≠ 0)]
            have hjv4 : jv = 4 := Fin.ext (by omega); subst hjv4
            exact (hne10 (hnot_del 4 hv_not).symm).symm
          · rw [ite_eq_right (by omega : iu.val % 2 ≠ 0)]
            have hjv5 : jv = 5 := Fin.ext (by omega); subst hjv5
            exact (hne11 (hnot_del 5 hv_not).symm).symm
        · dsimp only [to12] at hge; omega
        · dsimp only [to12] at hge; omega
      · have htu : tu = 0 := Fin.ext (by omega); subst htu
        have hu_not : (0, ju) ∉ I := fun h => hu (0, ju) h rfl
        have hu_ne0 : c6 ⟨6 + ju.val, by omega⟩ ≠ 0 :=
          hne0 ⟨6 + ju.val, by omega⟩ (by dsimp; omega) (hnot_del ju hu_not)
        rcases t6_adj_classification (to12 (.inr (0, ju))) (to12 (.inl iv)) hadj with
          ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ | ⟨_, _, hcases⟩ | ⟨_, hge⟩
        · dsimp only [to12] at hlt; omega
        · dsimp only [to12] at hlt; omega
        · dsimp only [to12] at hcases
          dsimp only [c, TileTree.altBoundary]
          rcases hcases with (h0 | h2 | h4) | ⟨h1, h9⟩ | ⟨h3, h10⟩ | ⟨h5, h11⟩
          · rw [ite_eq_left (by omega : iv.val % 2 = 0)]; exact hu_ne0
          · rw [ite_eq_left (by omega : iv.val % 2 = 0)]; exact hu_ne0
          · rw [ite_eq_left (by omega : iv.val % 2 = 0)]; exact hu_ne0
          · rw [ite_eq_right (by omega : iv.val % 2 ≠ 0)]
            have hju3 : ju = 3 := Fin.ext (by omega); subst hju3
            exact hne9 (hnot_del 3 hu_not).symm
          · rw [ite_eq_right (by omega : iv.val % 2 ≠ 0)]
            have hju4 : ju = 4 := Fin.ext (by omega); subst hju4
            exact hne10 (hnot_del 4 hu_not).symm
          · rw [ite_eq_right (by omega : iv.val % 2 ≠ 0)]
            have hju5 : ju = 5 := Fin.ext (by omega); subst hju5
            exact hne11 (hnot_del 5 hu_not).symm
        · dsimp only [to12] at hge; omega
      · have htu : tu = 0 := Fin.ext (by omega); subst htu
        have htv : tv = 0 := Fin.ext (by omega); subst htv
        have hu_not : (0, ju) ∉ I := fun h => hu (0, ju) h rfl
        have hv_not : (0, jv) ∉ I := fun h => hv (0, jv) h rfl
        exact hprop6 _ _ hadj (hnot_del ju hu_not) (hnot_del jv hv_not)
  | K + 1, .step T k, I, hhit => by
    classical
    let I_prev : Finset (Fin K × Fin 6) :=
      Finset.univ.filter fun p => (p.1.castSucc, p.2) ∈ I
    have hhit_prev : ∀ t : Fin K, ∃ j : Fin 6, (t, j) ∈ I_prev := fun t => by
      obtain ⟨j, hj⟩ := hhit t.castSucc
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨c_prev, hprev_bd, hprev_ne0, hprev_br, hprev_prop⟩ :=
      tileTree_annulus_colorable T I_prev hhit_prev
    obtain ⟨j_new, hj_new⟩ := hhit (Fin.last K)
    let v_new : Fin 12 := ⟨6 + j_new.val, by omega⟩
    have hv_new : 6 ≤ v_new.val := by dsimp only [v_new]; omega
    let p_br : Fin K × Fin 6 := TileTree.bridgePartner T k
    let f_forbid : Fin 4 := if p_br ∈ I_prev then 1 else c_prev (.inr p_br)
    have hf_ne0 : f_forbid ≠ 0 := by
      dsimp only [f_forbid]
      split_ifs with hp
      · decide
      · exact hprev_ne0 p_br hp
    obtain ⟨c_leaf, hcl0, hcl2, hcl4, hcl_ne0, hcl9, hcl10, hcl11, hcl_prop⟩ :=
      t6_deleted_vertex_colorable v_new hv_new f_forbid hf_ne0
    let c : TileTree.Vert (K + 1) → Fin 4
      | .inl i => TileTree.altBoundary (2 * (K + 3)) i
      | .inr (t, j) =>
        if ht : t.val < K then c_prev (.inr (⟨t.val, ht⟩, j))
        else c_leaf ⟨6 + j.val, by omega⟩
    have hnot_del_new : ∀ j : Fin 6, (Fin.last K, j) ∉ I →
        (⟨6 + j.val, by omega⟩ : Fin 12) ≠ v_new := by
      intro j hj heq
      have hval : j.val = j_new.val := by
        have hv : (⟨6 + j.val, by omega⟩ : Fin 12).val = v_new.val := congrArg Fin.val heq
        dsimp only [v_new] at hv; omega
      exact hj (by convert hj_new using 2; exact Fin.ext hval)
    have hc_pull : ∀ (u : TileTree.Vert (K + 1)) (u' : TileTree.Vert K),
        TileTree.pullVert k u = some u' → c u = c_prev u' := by
      intro u u' hpull
      rcases u with i | ⟨t, j⟩
      · dsimp only [TileTree.pullVert] at hpull
        split_ifs at hpull with h1 h2
        · cases hpull
          rw [hprev_bd]
          rfl
        · cases hpull
          rw [hprev_bd]
          change TileTree.altBoundary (2 * (K + 3)) i = TileTree.altBoundary (2 * (K + 2)) ⟨i.val - 2, by omega⟩
          unfold TileTree.altBoundary
          have hpar : i.val % 2 = (i.val - 2) % 2 := by omega
          simp [hpar]
      · dsimp only [TileTree.pullVert] at hpull
        split_ifs at hpull with ht
        cases hpull
        dsimp only [c]; rw [dite_eq_left ht]
    have hnot_pull : ∀ (u : TileTree.Vert (K + 1)) (u' : TileTree.Vert K),
        TileTree.pullVert k u = some u' → (∀ p ∈ I, u ≠ .inr p) → (∀ p ∈ I_prev, u' ≠ .inr p) := by
      intro u u' hpull hu p hp heq
      rcases u with i | ⟨t, j⟩
      · dsimp only [TileTree.pullVert] at hpull
        split_ifs at hpull <;> cases hpull <;> cases heq
      · dsimp only [TileTree.pullVert] at hpull
        split_ifs at hpull with ht
        cases hpull
        have hp_eq : (⟨t.val, ht⟩, j) = p := Sum.inr.inj heq
        have hpI : (p.1.castSucc, p.2) ∈ I := (Finset.mem_filter.mp hp).2
        have hu_eq : (.inr (t, j) : TileTree.Vert (K + 1)) = .inr (p.1.castSucc, p.2) := by
          congr 1; apply Prod.ext
          · apply Fin.ext
            have h1 : (⟨t.val, ht⟩ : Fin K).val = p.1.val := congrArg (fun x : Fin K × Fin 6 => x.1.val) hp_eq
            simpa using h1
          · exact congrArg (fun x : Fin K × Fin 6 => x.2) hp_eq
        exact hu _ hpI hu_eq
    refine ⟨c, fun _ => rfl, ?_, ?_, ?_⟩
    · rintro ⟨t, j⟩ hp
      dsimp only [c]
      split_ifs with ht
      · apply hprev_ne0 (⟨t.val, ht⟩, j)
        intro hmem
        have hpI : ((⟨t.val, ht⟩ : Fin K).castSucc, j) ∈ I := (Finset.mem_filter.mp hmem).2
        have ht_eq : t = (⟨t.val, ht⟩ : Fin K).castSucc := Fin.ext rfl
        rw [← ht_eq] at hpI
        exact hp hpI
      · have htl : t = Fin.last K := Fin.ext (by have := t.isLt; simp [Fin.val_last]; omega)
        subst htl
        exact hcl_ne0 ⟨6 + j.val, by omega⟩ (by dsimp; omega) (hnot_del_new j hp)
    · intro j hj
      unfold TileTree.bridgePartner at hj ⊢
      split_ifs at hj ⊢ with h1 h2 h3
      · dsimp only [c]
        have hlt : (TileTree.bridgePartner T ⟨j.val, by omega⟩).1.castSucc.val < K :=
          (TileTree.bridgePartner T ⟨j.val, by omega⟩).1.isLt
        rw [dite_eq_left hlt]
        have hnot : TileTree.bridgePartner T ⟨j.val, by omega⟩ ∉ I_prev := fun hm =>
          hj (Finset.mem_filter.mp hm).2
        simpa using hprev_br ⟨j.val, by omega⟩ hnot
      · dsimp only [c]
        rw [dite_eq_right (by simp [Fin.val_last])]
        exact hcl11 (hnot_del_new 5 hj).symm
      · dsimp only [c]
        rw [dite_eq_right (by simp [Fin.val_last])]
        exact hcl10 (hnot_del_new 4 hj).symm
      · dsimp only [c]
        have hlt : (TileTree.bridgePartner T ⟨j.val - 1, by omega⟩).1.castSucc.val < K :=
          (TileTree.bridgePartner T ⟨j.val - 1, by omega⟩).1.isLt
        rw [dite_eq_left hlt]
        have hnot : TileTree.bridgePartner T ⟨j.val - 1, by omega⟩ ∉ I_prev := fun hm =>
          hj (Finset.mem_filter.mp hm).2
        simpa using hprev_br ⟨j.val - 1, by omega⟩ hnot
    · intro u v huv hu hv
      change TileTree.stepAdjBool T (TileTree.adjBool T) k u v = true at huv
      unfold TileTree.stepAdjBool at huv
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
      rcases huv with hpar | ⟨a, _, b, _, hle_ab, hpair⟩
      · cases hpu : TileTree.pullVert k u with
        | none => simp [hpu] at hpar
        | some u' =>
          cases hpv : TileTree.pullVert k v with
          | none => simp [hpu, hpv] at hpar
          | some v' =>
            simp only [hpu, hpv] at hpar
            rw [hc_pull u u' hpu, hc_pull v v' hpv]
            exact hprev_prop u' v' hpar (hnot_pull u u' hpu hu) (hnot_pull v v' hpv hv)
      · have check_leaf : ∀ a b : Fin 12, TileTree.leafEdgeBool a b = true →
            (∀ p ∈ I, TileTree.leafVert T k a ≠ .inr p) →
            (∀ p ∈ I, TileTree.leafVert T k b ≠ .inr p) →
            c (TileTree.leafVert T k a) ≠ c (TileTree.leafVert T k b) := by
          intro a b hlab ha_ok hb_ok
          have ⟨ht6, hcls⟩ := leafEdgeBool_classification a b hlab
          have hval_024 : ∀ x : Fin 12, x.val = 0 ∨ x.val = 2 ∨ x.val = 4 →
              c (TileTree.leafVert T k x) = 0 := by
            intro x hx
            have hk := k.isLt
            rcases hx with h0 | h2 | h4
            · have : x = 0 := Fin.ext h0; subst this
              change TileTree.altBoundary (2 * (K + 3)) ⟨2 * k.val, by omega⟩ = 0
              unfold TileTree.altBoundary; simp
            · have : x = 2 := Fin.ext h2; subst this
              change TileTree.altBoundary (2 * (K + 3)) ⟨(2 * k.val + 4) % (2 * (K + 3)), Nat.mod_lt _ (by omega)⟩ = 0
              unfold TileTree.altBoundary
              have hmod : (2 * k.val + 4) % (2 * (K + 3)) % 2 = 0 := by
                by_cases hlast : k.val + 1 = K + 2
                · rw [show 2 * k.val + 4 = 2 * (K + 3) by omega, Nat.mod_self]
                · rw [Nat.mod_eq_of_lt (by omega : 2 * k.val + 4 < 2 * (K + 3))]; omega
              dsimp only; rw [ite_eq_left hmod]
            · have : x = 4 := Fin.ext h4; subst this
              change TileTree.altBoundary (2 * (K + 3)) ⟨2 * k.val + 2, by omega⟩ = 0
              unfold TileTree.altBoundary
              dsimp only; rw [ite_eq_left (by omega : (2 * k.val + 2) % 2 = 0)]
          have hval_35 : ∀ x : Fin 12, x.val = 3 ∨ x.val = 5 →
              c (TileTree.leafVert T k x) = 1 := by
            intro x hx
            have hk := k.isLt
            rcases hx with h3 | h5
            · have : x = 3 := Fin.ext h3; subst this
              change TileTree.altBoundary (2 * (K + 3)) ⟨2 * k.val + 3, by omega⟩ = 1
              unfold TileTree.altBoundary
              dsimp only; rw [ite_eq_right (by omega : (2 * k.val + 3) % 2 ≠ 0)]
            · have : x = 5 := Fin.ext h5; subst this
              change TileTree.altBoundary (2 * (K + 3)) ⟨2 * k.val + 1, by omega⟩ = 1
              unfold TileTree.altBoundary
              dsimp only; rw [ite_eq_right (by omega : (2 * k.val + 1) % 2 ≠ 0)]
          have hval_1 : ∀ x : Fin 12, x.val = 1 →
              c (TileTree.leafVert T k x) = c_prev (.inr p_br) := by
            intro x hx
            have : x = 1 := Fin.ext hx; subst this
            change (if ht : p_br.1.castSucc.val < K then c_prev (.inr (⟨p_br.1.castSucc.val, ht⟩, p_br.2))
              else c_leaf ⟨6 + p_br.2.val, by omega⟩) = c_prev (.inr p_br)
            rw [dite_eq_left (show p_br.1.castSucc.val < K from p_br.1.isLt)]
            rfl
          have hval_ge6 : ∀ x : Fin 12, 6 ≤ x.val →
              c (TileTree.leafVert T k x) = c_leaf x := by
            intro x hx
            fin_cases x <;> first | (simp at hx; done) |
              (change (if ht : (Fin.last K).val < K then _ else c_leaf _) = c_leaf _;
               rw [dite_eq_right (by simp [Fin.val_last])]; rfl)
          have hnot_I_of_ge6 : ∀ x : Fin 12, (hx : 6 ≤ x.val) →
              (∀ p ∈ I, TileTree.leafVert T k x ≠ .inr p) →
              x ≠ v_new := by
            intro x hx hok
            have hmem_not : (Fin.last K, (⟨x.val - 6, by omega⟩ : Fin 6)) ∉ I := by
              intro hmem
              apply hok _ hmem
              fin_cases x <;> simp [TileTree.leafVert] at hx ⊢
            have hnd := hnot_del_new ⟨x.val - 6, by omega⟩ hmem_not
            intro heq; apply hnd; apply Fin.ext
            have hv : x.val = v_new.val := congrArg Fin.val heq
            dsimp only [v_new] at hv ⊢; omega
          rcases hcls with ⟨ha1, hb9⟩ | ⟨ha9, hb1⟩ | ⟨ha_ne1, hb_ne1⟩
          · -- Bridge edge a = 1, b = 9
            have hp_not : p_br ∉ I_prev := fun hmem =>
              ha_ok _ (Finset.mem_filter.mp hmem).2 (by fin_cases a <;> simp [TileTree.leafVert, p_br] at ha1 ⊢)
            rw [hval_1 a ha1, hval_ge6 b (by omega)]
            have hb_eq : b = 9 := Fin.ext hb9; subst hb_eq
            have h9 : c_leaf 9 ≠ f_forbid := hcl9 (hnot_I_of_ge6 9 (by omega) hb_ok).symm
            dsimp only [f_forbid] at h9; rw [ite_eq_right hp_not] at h9
            exact h9.symm
          · -- Bridge edge a = 9, b = 1
            have hp_not : p_br ∉ I_prev := fun hmem =>
              hb_ok _ (Finset.mem_filter.mp hmem).2 (by fin_cases b <;> simp [TileTree.leafVert, p_br] at hb1 ⊢)
            rw [hval_ge6 a (by omega), hval_1 b hb1]
            have ha_eq : a = 9 := Fin.ext ha9; subst ha_eq
            have h9 : c_leaf 9 ≠ f_forbid := hcl9 (hnot_I_of_ge6 9 (by omega) ha_ok).symm
            dsimp only [f_forbid] at h9; rw [ite_eq_right hp_not] at h9
            exact h9
          · -- Neither a nor b is 1
            rcases t6_adj_classification a b ht6 with
              ⟨ha6, hb6, hpar⟩ | ⟨ha6, hb6, hcases⟩ | ⟨ha6, hb6, hcases⟩ | ⟨ha6, hb6⟩
            · -- Both < 6, neither is 1: opposite parity => one in {0,2,4} (color 0), one in {3,5} (color 1)
              have ha_c : (a.val = 0 ∨ a.val = 2 ∨ a.val = 4) ∨ (a.val = 3 ∨ a.val = 5) := by omega
              have hb_c : (b.val = 0 ∨ b.val = 2 ∨ b.val = 4) ∨ (b.val = 3 ∨ b.val = 5) := by omega
              rcases ha_c with h0a | h1a <;> rcases hb_c with h0b | h1b
              · exfalso; omega
              · rw [hval_024 a h0a, hval_35 b h1b]; decide
              · rw [hval_35 a h1a, hval_024 b h0b]; decide
              · exfalso; omega
            · -- a < 6, 6 ≤ b
              rw [hval_ge6 b hb6]
              have hb_nd := hnot_I_of_ge6 b hb6 hb_ok
              rcases hcases with h0 | ⟨h1, _⟩ | ⟨h3, h10⟩ | ⟨h5, h11⟩
              · rw [hval_024 a h0]; exact (hcl_ne0 b hb6 hb_nd).symm
              · exact absurd h1 ha_ne1
              · rw [hval_35 a (Or.inl h3)]
                have hb10 : b = 10 := Fin.ext h10; subst hb10; exact (hcl10 hb_nd.symm).symm
              · rw [hval_35 a (Or.inr h5)]
                have hb11 : b = 11 := Fin.ext h11; subst hb11; exact (hcl11 hb_nd.symm).symm
            · -- 6 ≤ a, b < 6
              rw [hval_ge6 a ha6]
              have ha_nd := hnot_I_of_ge6 a ha6 ha_ok
              rcases hcases with h0 | ⟨h1, _⟩ | ⟨h3, h10⟩ | ⟨h5, h11⟩
              · rw [hval_024 b h0]; exact hcl_ne0 a ha6 ha_nd
              · exact absurd h1 hb_ne1
              · rw [hval_35 b (Or.inl h3)]
                have ha10 : a = 10 := Fin.ext h10; subst ha10; exact hcl10 ha_nd.symm
              · rw [hval_35 b (Or.inr h5)]
                have ha11 : a = 11 := Fin.ext h11; subst ha11; exact hcl11 ha_nd.symm
            · -- Both ≥ 6
              rw [hval_ge6 a ha6, hval_ge6 b hb6]
              exact hcl_prop a b ht6 (hnot_I_of_ge6 a ha6 ha_ok) (hnot_I_of_ge6 b hb6 hb_ok)
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact check_leaf a b hle_ab hu hv
        · exact (check_leaf a b hle_ab hv hu).symm

/-! ## 3. General Planar Annulus Pushforward Theorem (`annulusPushforward_mem_colP`) -/

/-- The planar annulus pushforward of an outer-ring function `g_out` across a spanning subgraph `H`
connecting outer ring `ρ_out` to inner ring `ρ_in`. -/
noncomputable def annulusPushforward {n r_out r_in q : ℕ} (H : SimpleGraph (Fin n))
    (ρ_out : Fin r_out → Fin n) (ρ_in : Fin r_in → Fin n)
    (g_out : (Fin r_out → Fin q) → ℤ) (κ_in : Fin r_in → Fin q) : ℤ := by
  classical
  exact ∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin q =>
      (∀ u v, H.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r_in, c (ρ_in i) = κ_in i)),
    g_out (fun j : Fin r_out => c (ρ_out j))

/-- For `j : Fin r` with `π.rep j < j`, the largest index `i < j` in the same block of `π`. -/
def prevInBlock {r : ℕ} (π : NCPartition r) (j : Fin r) (h : π.rep j < j) : Fin r :=
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i < j ∧ π.rep i = π.rep j)
  have hne : S.Nonempty := ⟨π.rep j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, π.rep_idem j⟩⟩
  S.max' hne

private theorem prevInBlock_lt {r : ℕ} (π : NCPartition r) (j : Fin r) (h : π.rep j < j) :
    prevInBlock π j h < j := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i < j ∧ π.rep i = π.rep j)
  have hne : S.Nonempty := ⟨π.rep j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, π.rep_idem j⟩⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.1

private theorem prevInBlock_rep {r : ℕ} (π : NCPartition r) (j : Fin r) (h : π.rep j < j) :
    π.rep (prevInBlock π j h) = π.rep j := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i < j ∧ π.rep i = π.rep j)
  have hne : S.Nonempty := ⟨π.rep j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, π.rep_idem j⟩⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.2

private theorem prevInBlock_le_max {r : ℕ} (π : NCPartition r) (j : Fin r) (h : π.rep j < j)
    {i : Fin r} (hij : i < j) (hrep : π.rep i = π.rep j) :
    i ≤ prevInBlock π j h :=
  Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hrep⟩)

/-- The non-crossing spanning forest chord list of `π : NCPartition r`:
connects each non-minimum element `j` of a block to its immediate predecessor `prevInBlock π j`. -/
def ncForestChords {r : ℕ} (π : NCPartition r) : List (ℕ × ℕ) :=
  (List.finRange r).filterMap fun j =>
    if h : π.rep j < j then some ((prevInBlock π j h).val, j.val) else none

theorem ncForestChords_props {r : ℕ} (π : NCPartition r) :
    (∀ p ∈ ncForestChords π, p.1 < p.2 ∧ p.2 < r) ∧
    (∀ p ∈ ncForestChords π, ∀ (h1 : p.1 < r) (h2 : p.2 < r),
      π.rep ⟨p.1, h1⟩ = π.rep ⟨p.2, h2⟩) ∧
    (∀ p ∈ ncForestChords π, ∀ q ∈ ncForestChords π,
      ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)) := by
  have hmem : ∀ p, p ∈ ncForestChords π ↔
      ∃ (j : Fin r) (h : π.rep j < j), p = ((prevInBlock π j h).val, j.val) := by
    intro p
    unfold ncForestChords
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨j, _, hj⟩
      split_ifs at hj with h
      exact ⟨j, h, (Option.some.inj hj).symm⟩
    · rintro ⟨j, h, rfl⟩
      exact ⟨j, List.mem_finRange j, by rw [dite_eq_left h]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, h, rfl⟩ := (hmem p).1 hp
    exact ⟨prevInBlock_lt π j h, j.isLt⟩
  · intro p hp h1 h2
    obtain ⟨j, h, rfl⟩ := (hmem p).1 hp
    simpa using prevInBlock_rep π j h
  · intro p hp q hq ⟨h1, h2, h3⟩
    obtain ⟨j₁, hj₁, rfl⟩ := (hmem p).1 hp
    obtain ⟨j₂, hj₂, rfl⟩ := (hmem q).1 hq
    let a := prevInBlock π j₁ hj₁
    let c := prevInBlock π j₂ hj₂
    have ha_rep : π.rep a = π.rep j₁ := prevInBlock_rep π j₁ hj₁
    have hc_rep : π.rep c = π.rep j₂ := prevInBlock_rep π j₂ hj₂
    have hmerge : π.rep a = π.rep c := π.nonCrossing a c j₁ j₂ h1 h2 h3 ha_rep hc_rep
    have hcj1 : π.rep c = π.rep j₁ := hmerge.symm.trans ha_rep
    have hle : c ≤ a := prevInBlock_le_max π j₁ hj₁ h2 hcj1
    exact absurd h1 (not_lt.mpr hle)

/-- Every `j : Fin r` is reachable from `π.rep j` along the edges of `ncForestChords π`. -/
theorem ncForestChords_reachable {r : ℕ} (π : NCPartition r) (G : SimpleGraph (Fin r))
    (hG : ∀ p ∈ ncForestChords π, ∀ (h1 : p.1 < r) (h2 : p.2 < r), G.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩) :
    ∀ j : Fin r, G.Reachable (π.rep j) j := by
  intro j
  induction hn : j.val using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    have hle : π.rep j ≤ j := π.rep_le j
    by_cases heq : π.rep j = j
    · rw [heq]
    · have hlt : π.rep j < j := lt_of_le_of_ne hle heq
      let a := prevInBlock π j hlt
      have ha_lt : a.val < m := by rw [← hn]; exact prevInBlock_lt π j hlt
      have ha_rep : π.rep a = π.rep j := prevInBlock_rep π j hlt
      have hreach_a : G.Reachable (π.rep j) a := by
        rw [← ha_rep]; exact ih a.val ha_lt a rfl
      have hmem : (a.val, j.val) ∈ ncForestChords π := by
        unfold ncForestChords
        rw [List.mem_filterMap]
        exact ⟨j, List.mem_finRange j, by rw [dite_eq_left hlt]⟩
      have hadj : G.Adj a j := hG (a.val, j.val) hmem a.isLt j.isLt
      exact hreach_a.trans hadj.reachable

private theorem mod_succ_eq {L t : ℕ} (h : t % L + 1 < L) : (t + 1) % L = t % L + 1 := by
  have h1 := Nat.div_add_mod t L
  rw [show t + 1 = L * (t / L) + (t % L + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private theorem mod_succ_eq_zero {L t : ℕ} (_hL : 0 < L) (h : t % L + 1 = L) : (t + 1) % L = 0 := by
  have h1 := Nat.div_add_mod t L
  have h2 : t + 1 = L * (t / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h2, Nat.mul_mod_right]

private theorem mod_add_two_eq {L t : ℕ} (h : t % L + 2 < L) : (t + 2) % L = t % L + 2 := by
  have h1 := Nat.div_add_mod t L
  rw [show t + 2 = L * (t / L) + (t % L + 2) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private theorem mod_add_two_eq_zero {L t : ℕ} (_hL : 0 < L) (h : t % L + 2 = L) : (t + 2) % L = 0 := by
  have h1 := Nat.div_add_mod t L
  have h2 : t + 2 = L * (t / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h2, Nat.mul_mod_right]

private theorem mod_add_two_eq_one {L t : ℕ} (hL : 1 < L) (h : t % L + 1 = L) : (t + 2) % L = 1 := by
  have h1 := Nat.div_add_mod t L
  have h2 : t + 2 = L * (t / L + 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hL]

/-- Single chord insertion inside a `RingFace` `R_out` splits `R_out` into two smaller `RingFace`s
while preserving `faceNext` and face separation for every dart outside `R_out`. -/
private theorem split_ringFace_chords {n r_out : ℕ} (M : SphericalMap n)
    {ρ_out : ℕ → Fin n} (R_out : RingFace M r_out ρ_out)
    {a b : ℕ} (hab_lt : a < b) (hb_lt : b < r_out)
    (hmiss : ¬ M.graph.Adj (ρ_out a) (ρ_out b)) :
    let L1 := b - a + 1
    let L2 := r_out - (b - a) + 1
    let ρ1 : ℕ → Fin n := fun t => ρ_out (a + t % L1)
    let ρ2 : ℕ → Fin n := fun t => ρ_out ((b + t % L2) % r_out)
    ∃ (M1 : SphericalMap n) (hle : M.graph ≤ M1.graph)
      (F1 : RingFace M1 L1 ρ1) (F2 : RingFace M1 L2 ρ2),
      M1.graph.Adj (ρ_out a) (ρ_out b) ∧
      M1.faceOf (ringDart F1 0) ≠ M1.faceOf (ringDart F2 0) ∧
      (∀ d : M.Dart, M.faceOf d ≠ M.faceOf (ringDart R_out 0) →
        M1.rotation.faceNext (liftDart hle d) = liftDart hle (M.rotation.faceNext d)) ∧
      (∀ d : M.Dart, M.faceOf d ≠ M.faceOf (ringDart R_out 0) →
        M1.faceOf (liftDart hle d) ≠ M1.faceOf (ringDart F1 0) ∧
        M1.faceOf (liftDart hle d) ≠ M1.faceOf (ringDart F2 0)) ∧
      (∀ d e : M.Dart, M.faceOf d ≠ M.faceOf (ringDart R_out 0) →
        M.faceOf d ≠ M.faceOf e →
        M1.faceOf (liftDart hle d) ≠ M1.faceOf (liftDart hle e)) := by
  classical
  intro L1 L2 ρ1 ρ2
  let da := ringDart R_out a
  let db := ringDart R_out b
  have hne : da.fst ≠ db.fst := fun h => by
    have := R_out.inj a b (by omega) hb_lt h; omega
  have hface_da0 : M.faceOf da = M.faceOf (ringDart R_out 0) := by
    have hbd : bd M (ringDart R_out 0) a = da := ring_bd R_out a
    have hrel : M.rotation.FaceRelation (ringDart R_out 0) da := by
      rw [← hbd]; exact (M.rotation.face_relation_iff_iterate _ _).2 ⟨a, rfl⟩
    exact ((M.rotation.face_of_eq_iff _ _).2 hrel).symm
  have hface_ab : M.faceOf da = M.faceOf db := by
    have hbd : bd M (ringDart R_out 0) b = db := ring_bd R_out b
    have hrel : M.rotation.FaceRelation (ringDart R_out 0) db := by
      rw [← hbd]; exact (M.rotation.face_relation_iff_iterate _ _).2 ⟨b, rfl⟩
    exact hface_da0.trans ((M.rotation.face_of_eq_iff _ _).2 hrel)
  let M1 : SphericalMap n :=
    ⟨splitGraph M.graph da.fst db.fst hne,
     split M.rotation da db hne hmiss,
     RotationSystem.split_fills M.rotation M.fills da db hface_ab hne hmiss⟩
  have hle : M.graph ≤ M1.graph := le_splitGraph M.graph da.fst db.fst hne
  have hlift_eq : ∀ d : M.Dart, liftDart hle d = splitOld da.fst db.fst hne d := fun _ => rfl
  have hab_ge2 : a + 2 ≤ b := by
    by_contra hlt
    have hba1 : b = a + 1 := by omega
    subst hba1; exact hmiss (R_out.adj a)
  have hba_lt_rm1 : b - a + 1 < r_out := by
    by_contra hge
    have ha0 : a = 0 := by omega
    have hb1 : b = r_out - 1 := by omega
    subst ha0; subst hb1
    have hadj := R_out.adj (r_out - 1)
    have hper : ρ_out (r_out - 1 + 1) = ρ_out 0 := by
      rw [show r_out - 1 + 1 = 0 + r_out by omega]; exact R_out.per 0
    rw [hper] at hadj
    exact hmiss hadj.symm
  have hper_mod : ∀ t : ℕ, ρ_out (t % r_out) = ρ_out t := fun t => by
    conv_rhs => rw [← Nat.mod_add_div t r_out]
    induction t / r_out with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, R_out.per, ih]
  have hmod_inj : ∀ s t : ℕ, ρ_out s = ρ_out t → s % r_out = t % r_out := fun s t h =>
    R_out.inj _ _ (Nat.mod_lt _ R_out.pos) (Nat.mod_lt _ R_out.pos) (by rw [hper_mod, hper_mod]; exact h)
  -- RingFace F1
  have hF1_adj : ∀ t, M1.Adj (ρ1 t) (ρ1 (t + 1)) := by
    intro t
    dsimp only [ρ1]
    have hlt := Nat.mod_lt t (show 0 < L1 by omega)
    by_cases hlast : t % L1 + 1 < L1
    · rw [mod_succ_eq hlast, ← Nat.add_assoc]
      exact hle (R_out.adj (a + t % L1))
    · have hteq : t % L1 = b - a := by omega
      rw [mod_succ_eq_zero (show 0 < L1 by omega) (by omega), hteq, Nat.add_zero,
        show a + (b - a) = b by omega]
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hF1 : RingFace M1 L1 ρ1 := by
    refine ⟨by omega, fun t => by dsimp only [ρ1]; rw [Nat.add_mod_right], hF1_adj, ?_, ?_⟩
    · intro t
      have hlt := Nat.mod_lt t (show 0 < L1 by omega)
      by_cases hlast : t % L1 = b - a
      · -- Dart is splitBack (b -> a)
        have h1 : (⟨(ρ1 t, ρ1 (t + 1)), hF1_adj t⟩ : M1.Dart) = splitBack da.fst db.fst hne := by
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ1]; rw [hlast, show a + (b - a) = b by omega]; rfl
          · dsimp only [ρ1]; rw [mod_succ_eq_zero (show 0 < L1 by omega) (by omega)]; rfl
        have h2 : (⟨(ρ1 (t + 1), ρ1 (t + 2)), hF1_adj (t + 1)⟩ : M1.Dart) = splitOld da.fst db.fst hne da := by
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ1]; rw [mod_succ_eq_zero (show 0 < L1 by omega) (by omega)]; rfl
          · dsimp only [ρ1]; rw [mod_add_two_eq_one (show 1 < L1 by omega) (by omega)]; rfl
        rw [h1, h2]
        exact split_face_back M.rotation da db hne hmiss
      · -- Dart is splitOld (ringDart R_out (a + t % L1))
        have hlt2 : t % L1 < b - a := by omega
        have hm1 : (t + 1) % L1 = t % L1 + 1 := mod_succ_eq (by omega)
        have h1 : (⟨(ρ1 t, ρ1 (t + 1)), hF1_adj t⟩ : M1.Dart) =
            splitOld da.fst db.fst hne (ringDart R_out (a + t % L1)) := by
          apply Dart.ext; apply Prod.ext
          · rfl
          · dsimp only [ρ1, splitOld, ringDart]; rw [hm1, Nat.add_assoc]
        rw [h1]
        change (split M.rotation da db hne hmiss).faceNext (splitOld da.fst db.fst hne (ringDart R_out (a + t % L1))) = _
        have hRs1 : M.rotation.faceNext (ringDart R_out (a + t % L1)) = ringDart R_out (a + t % L1 + 1) :=
          R_out.step (a + t % L1)
        rw [split_face_old M.rotation da db hne hmiss (ringDart R_out (a + t % L1)), hRs1]
        have hne_a : ringDart R_out (a + t % L1 + 1) ≠ da := by
          intro h
          have := hmod_inj (a + t % L1 + 1) a (congrArg (fun x : M.Dart => x.fst) h)
          have h1' : (a + t % L1 + 1) % r_out = a + t % L1 + 1 := Nat.mod_eq_of_lt (by omega)
          have h2' : a % r_out = a := Nat.mod_eq_of_lt (by omega)
          rw [h1', h2'] at this; omega
        rw [ite_eq_right hne_a]
        by_cases hpen : t % L1 + 1 = b - a
        · have heq_b : ringDart R_out (a + t % L1 + 1) = db := by
            apply Dart.ext; apply Prod.ext
            · show ρ_out (a + t % L1 + 1) = ρ_out b; rw [show a + t % L1 + 1 = b by omega]
            · show ρ_out (a + t % L1 + 1 + 1) = ρ_out (b + 1); rw [show a + t % L1 + 1 = b by omega]
          rw [ite_eq_left heq_b]
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ1, splitBack, splitOut, db, ringDart]; rw [hm1, show a + (t % L1 + 1) = b by omega]; rfl
          · dsimp only [ρ1, splitBack, splitOut, da, ringDart]
            rw [mod_add_two_eq_zero (show 0 < L1 by omega) (by omega), Nat.add_zero]; rfl
        · have hne_b : ringDart R_out (a + t % L1 + 1) ≠ db := by
            intro h
            have := hmod_inj (a + t % L1 + 1) b (congrArg (fun x : M.Dart => x.fst) h)
            have h1' : (a + t % L1 + 1) % r_out = a + t % L1 + 1 := Nat.mod_eq_of_lt (by omega)
            have h2' : b % r_out = b := Nat.mod_eq_of_lt hb_lt
            rw [h1', h2'] at this; omega
          rw [ite_eq_right hne_b]
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ1, splitOld, ringDart]; rw [hm1, Nat.add_assoc]
          · dsimp only [ρ1, splitOld, ringDart]
            rw [mod_add_two_eq (by omega), show a + t % L1 + 1 + 1 = a + (t % L1 + 2) by omega]
    · intro s t hs ht hst
      dsimp only [ρ1] at hst
      rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at hst
      have := R_out.inj (a + s) (a + t) (by omega) (by omega) hst
      omega
  -- RingFace F2
  have hF2_adj : ∀ t, M1.Adj (ρ2 t) (ρ2 (t + 1)) := by
    intro t
    dsimp only [ρ2]
    have hlt := Nat.mod_lt t (show 0 < L2 by omega)
    by_cases hlast : t % L2 + 1 < L2
    · rw [mod_succ_eq hlast, hper_mod, hper_mod, ← Nat.add_assoc]
      exact hle (R_out.adj (b + t % L2))
    · have hteq : t % L2 = r_out - (b - a) := by omega
      rw [mod_succ_eq_zero (show 0 < L2 by omega) (by omega), hteq, Nat.add_zero, hper_mod, hper_mod]
      have hwrap : ρ_out (b + (r_out - (b - a))) = ρ_out a := by
        rw [show b + (r_out - (b - a)) = a + r_out by omega]; exact R_out.per a
      rw [hwrap]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hF2 : RingFace M1 L2 ρ2 := by
    refine ⟨by omega, fun t => by dsimp only [ρ2]; rw [Nat.add_mod_right], hF2_adj, ?_, ?_⟩
    · intro t
      have hlt := Nat.mod_lt t (show 0 < L2 by omega)
      by_cases hlast : t % L2 = r_out - (b - a)
      · have h1 : (⟨(ρ2 t, ρ2 (t + 1)), hF2_adj t⟩ : M1.Dart) = splitOut da.fst db.fst hne := by
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ2]; rw [hlast, hper_mod, show b + (r_out - (b - a)) = a + r_out by omega, R_out.per]; rfl
          · dsimp only [ρ2]; rw [mod_succ_eq_zero (show 0 < L2 by omega) (by omega), Nat.add_zero, hper_mod]; rfl
        have h2 : (⟨(ρ2 (t + 1), ρ2 (t + 2)), hF2_adj (t + 1)⟩ : M1.Dart) = splitOld da.fst db.fst hne db := by
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ2]; rw [mod_succ_eq_zero (show 0 < L2 by omega) (by omega), Nat.add_zero, hper_mod]; rfl
          · dsimp only [ρ2]; rw [mod_add_two_eq_one (show 1 < L2 by omega) (by omega), hper_mod]; rfl
        rw [h1, h2]
        exact split_face_out M.rotation da db hne hmiss
      · have hlt2 : t % L2 < r_out - (b - a) := by omega
        have hm1 : (t + 1) % L2 = t % L2 + 1 := mod_succ_eq (by omega)
        have h1 : (⟨(ρ2 t, ρ2 (t + 1)), hF2_adj t⟩ : M1.Dart) =
            splitOld da.fst db.fst hne (ringDart R_out (b + t % L2)) := by
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ2, splitOld, ringDart]; rw [hper_mod]
          · dsimp only [ρ2, splitOld, ringDart]; rw [hm1, hper_mod, Nat.add_assoc]
        rw [h1]
        change (split M.rotation da db hne hmiss).faceNext (splitOld da.fst db.fst hne (ringDart R_out (b + t % L2))) = _
        have hRs2 : M.rotation.faceNext (ringDart R_out (b + t % L2)) = ringDart R_out (b + t % L2 + 1) :=
          R_out.step (b + t % L2)
        rw [split_face_old M.rotation da db hne hmiss (ringDart R_out (b + t % L2)), hRs2]
        by_cases hpen : t % L2 + 1 = r_out - (b - a)
        · have heq_a : ringDart R_out (b + t % L2 + 1) = da := by
            apply Dart.ext; apply Prod.ext
            · show ρ_out (b + t % L2 + 1) = ρ_out a
              rw [show b + t % L2 + 1 = a + r_out by omega, R_out.per]
            · show ρ_out (b + t % L2 + 1 + 1) = ρ_out (a + 1)
              rw [show b + t % L2 + 1 + 1 = (a + 1) + r_out by omega, R_out.per]
          rw [ite_eq_left heq_a]
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ2, splitOut, da, ringDart]
            rw [hm1, hpen, hper_mod, show b + (r_out - (b - a)) = a + r_out by omega, R_out.per]
          · dsimp only [ρ2, splitOut, db, ringDart]
            rw [mod_add_two_eq_zero (show 0 < L2 by omega) (by omega), Nat.add_zero, hper_mod]
        · have hne_a : ringDart R_out (b + t % L2 + 1) ≠ da := by
            intro h
            have := hmod_inj (b + t % L2 + 1) a (congrArg (fun x : M.Dart => x.fst) h)
            have hma : a % r_out = a := Nat.mod_eq_of_lt (by omega)
            rw [hma] at this
            by_cases hwrap : b + t % L2 + 1 < r_out
            · rw [Nat.mod_eq_of_lt hwrap] at this; omega
            · have hm' : (b + t % L2 + 1) % r_out = b + t % L2 + 1 - r_out := by
                have hlt' : b + t % L2 + 1 - r_out < r_out := by omega
                have heq' : (b + t % L2 + 1) % r_out = ((b + t % L2 + 1 - r_out) + r_out) % r_out :=
                  congrArg (· % r_out) (by omega)
                rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
              rw [hm'] at this; omega
          have hne_b : ringDart R_out (b + t % L2 + 1) ≠ db := by
            intro h
            have := hmod_inj (b + t % L2 + 1) b (congrArg (fun x : M.Dart => x.fst) h)
            have hmb : b % r_out = b := Nat.mod_eq_of_lt hb_lt
            rw [hmb] at this
            by_cases hwrap : b + t % L2 + 1 < r_out
            · rw [Nat.mod_eq_of_lt hwrap] at this; omega
            · have hm' : (b + t % L2 + 1) % r_out = b + t % L2 + 1 - r_out := by
                have hlt' : b + t % L2 + 1 - r_out < r_out := by omega
                have heq' : (b + t % L2 + 1) % r_out = ((b + t % L2 + 1 - r_out) + r_out) % r_out :=
                  congrArg (· % r_out) (by omega)
                rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
              rw [hm'] at this; omega
          rw [ite_eq_right hne_a, ite_eq_right hne_b]
          apply Dart.ext; apply Prod.ext
          · dsimp only [ρ2, splitOld, ringDart]; rw [hm1, hper_mod, Nat.add_assoc]
          · dsimp only [ρ2, splitOld, ringDart]
            rw [mod_add_two_eq (by omega), hper_mod, show b + t % L2 + 1 + 1 = b + (t % L2 + 2) by omega]
    · intro s t hs ht hst
      dsimp only [ρ2] at hst
      rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at hst
      have hm := hmod_inj (b + s) (b + t) (by rwa [← hper_mod (b + s), ← hper_mod (b + t)])
      have hcalc : ∀ x < L2, (b + x) % r_out = if b + x < r_out then b + x else b + x - r_out := fun x hx => by
        dsimp only [L2] at hx
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have hsub : b + x - r_out < r_out := by omega
          have heq' : (b + x) % r_out = ((b + x - r_out) + r_out) % r_out :=
            congrArg (· % r_out) (by omega)
          rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      rw [hcalc s hs, hcalc t ht] at hm
      dsimp only [L2] at hs ht
      split_ifs at hm <;> omega
  have hF1_d0 : ringDart hF1 0 = splitOld da.fst db.fst hne da := by
    apply Dart.ext; apply Prod.ext
    · dsimp only [ringDart, ρ1, splitOld, da]; simp
    · dsimp only [ringDart, ρ1, splitOld, da]; simp [Nat.mod_eq_of_lt (show 1 < L1 by omega)]
  have hF2_d0 : ringDart hF2 0 = splitOld da.fst db.fst hne db := by
    apply Dart.ext; apply Prod.ext
    · dsimp only [ringDart, ρ2, splitOld, db]; simp [hper_mod]
    · dsimp only [ringDart, ρ2, splitOld, db]; simp [Nat.mod_eq_of_lt (show 1 < L2 by omega), hper_mod]
  refine ⟨M1, hle, hF1, hF2, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_, ?_, ?_⟩
  · -- M1.faceOf F1 ≠ M1.faceOf F2
    intro h
    have hrel := (M1.rotation.face_of_eq_iff _ _).1 h
    have hl := split_label_relation M.rotation da db hne hmiss hface_ab hrel
    rw [hF1_d0, hF2_d0, split_label_old M.rotation da db hne hmiss da,
      split_label_old M.rotation da db hne hmiss db,
      split_old_label_a M.rotation da db hne hface_ab,
      split_old_label_b M.rotation da db hface_ab] at hl
    cases hl
  · -- faceNext preserved for darts outside R_out
    intro d hd
    rw [hlift_eq, hlift_eq]
    change (split M.rotation da db hne hmiss).faceNext (splitOld da.fst db.fst hne d) = _
    rw [split_face_old M.rotation da db hne hmiss d]
    have h1 : M.rotation.faceNext d ≠ da := fun h => by
      have hf : M.faceOf (M.rotation.faceNext d) = M.faceOf d := M.rotation.face_of_face_next d
      exact hd (hf.symm.trans ((congrArg M.faceOf h).trans hface_da0))
    have h2 : M.rotation.faceNext d ≠ db := fun h => by
      have hf : M.faceOf (M.rotation.faceNext d) = M.faceOf d := M.rotation.face_of_face_next d
      exact hd (hf.symm.trans ((congrArg M.faceOf h).trans (hface_ab.symm.trans hface_da0)))
    rw [ite_eq_right h1, ite_eq_right h2]
  · -- face separation from F1 and F2
    intro d hd
    have hd_da : M.faceOf d ≠ M.faceOf da := fun h => hd (h.trans hface_da0)
    have hld : splitFaceLabel M.rotation da db hne hmiss (splitOld da.fst db.fst hne d) = .inl (M.faceOf d) := by
      rw [split_label_old M.rotation da db hne hmiss d]
      unfold splitOldLabel
      rw [ite_eq_right (fun h => hd_da h.1)]
    constructor
    · intro h
      have hl := split_label_relation M.rotation da db hne hmiss hface_ab
        ((M1.rotation.face_of_eq_iff _ _).1 h)
      rw [hlift_eq, hld, hF1_d0, split_label_old M.rotation da db hne hmiss da,
        split_old_label_a M.rotation da db hne hface_ab] at hl
      exact hd_da (Sum.inl.inj hl)
    · intro h
      have hl := split_label_relation M.rotation da db hne hmiss hface_ab
        ((M1.rotation.face_of_eq_iff _ _).1 h)
      rw [hlift_eq, hld, hF2_d0, split_label_old M.rotation da db hne hmiss db,
        split_old_label_b M.rotation da db hface_ab] at hl
      cases hl
  · -- face separation from every distinct old face
    intro d e hd hde h
    have hd_da : M.faceOf d ≠ M.faceOf da := fun h' => hd (h'.trans hface_da0)
    have hl := split_label_relation M.rotation da db hne hmiss hface_ab
      ((M1.rotation.face_of_eq_iff _ _).1 h)
    rw [hlift_eq, hlift_eq, split_label_old M.rotation da db hne hmiss d,
      split_label_old M.rotation da db hne hmiss e] at hl
    unfold splitOldLabel at hl
    rw [ite_eq_right (fun h' => hd_da h'.1)] at hl
    by_cases he_cond : M.faceOf e = M.faceOf da ∧ M.rotation.facePosition da db ≤ M.rotation.facePosition da e
    · rw [ite_eq_left he_cond] at hl; cases hl
    · rw [ite_eq_right he_cond] at hl; exact hde (Sum.inl.inj hl)

/-- **Non-Crossing Chord Embedding Theorem**:
Any list of pairwise non-crossing chords inside a `RingFace` `R_out` can be embedded into a larger
`SphericalMap` `M'` (`M.graph ≤ M'.graph`) without altering `faceNext` or merging faces for any
dart outside `R_out`. -/
theorem embed_nc_chords :
    ∀ (m : ℕ) {n r_out : ℕ} (M : SphericalMap n) {ρ_out : ℕ → Fin n}
      (R_out : RingFace M r_out ρ_out) (chords : List (ℕ × ℕ)),
      chords.length ≤ m →
      (∀ p ∈ chords, p.1 < p.2 ∧ p.2 < r_out) →
      (∀ p ∈ chords, ∀ q ∈ chords, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)) →
      ∃ M' : SphericalMap n, ∃ hle : M.graph ≤ M'.graph,
        (∀ p ∈ chords, M'.graph.Adj (ρ_out p.1) (ρ_out p.2)) ∧
        (∀ d : M.Dart, M.faceOf d ≠ M.faceOf (ringDart R_out 0) →
          M'.rotation.faceNext (liftDart hle d) = liftDart hle (M.rotation.faceNext d)) ∧
        (∀ d e : M.Dart, M.faceOf d ≠ M.faceOf (ringDart R_out 0) →
          M.faceOf d ≠ M.faceOf e →
          M'.faceOf (liftDart hle d) ≠ M'.faceOf (liftDart hle e))
  | 0, _, _, M, _, _, chords, hlen, _, _ => by
    cases chords with
    | nil => exact ⟨M, le_rfl, by simp, fun _ _ => rfl, fun _ _ _ h => h⟩
    | cons _ _ => simp at hlen
  | m + 1, n, r_out, M, ρ_out, R_out, chords, hlen, hbounds, hnc => by
    cases chords with
    | nil => exact ⟨M, le_rfl, by simp, fun _ _ => rfl, fun _ _ _ h => h⟩
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      have hab_b := hbounds (a, b) List.mem_cons_self
      have hrest_b : ∀ p ∈ rest, p.1 < p.2 ∧ p.2 < r_out :=
        fun p hp => hbounds p (List.mem_cons_of_mem _ hp)
      have hrest_nc : ∀ p ∈ rest, ∀ q ∈ rest, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) :=
        fun p hp q hq => hnc p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
      by_cases hadj : M.graph.Adj (ρ_out a) (ρ_out b)
      · obtain ⟨M', hle, hch, hfn, hsep⟩ :=
          embed_nc_chords m M R_out rest (by simp at hlen; omega) hrest_b hrest_nc
        refine ⟨M', hle, ?_, hfn, hsep⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hle hadj
        · exact hch p hp'
      · -- Split R_out along (a, b) into F1 and F2, partition rest into L1 and L2, and recurse twice!
        obtain ⟨M1, hle1, F1, F2, hab1, hF12, hfn1, hsepF12, hsep1⟩ :=
          split_ringFace_chords M R_out hab_b.1 hab_b.2 hadj
        let L1 := b - a + 1
        let L2 := r_out - (b - a) + 1
        let ρ1 : ℕ → Fin n := fun t => ρ_out (a + t % L1)
        let ρ2 : ℕ → Fin n := fun t => ρ_out ((b + t % L2) % r_out)
        have hper_mod : ∀ t : ℕ, ρ_out (t % r_out) = ρ_out t := fun t => by
          conv_rhs => rw [← Nat.mod_add_div t r_out]
          induction t / r_out with
          | zero => simp
          | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, R_out.per, ih]
        -- Partition rest into side-1 chords and side-2 chords
        let chords1 : List (ℕ × ℕ) :=
          rest.filterMap fun p => if a ≤ p.1 ∧ p.2 ≤ b then some (p.1 - a, p.2 - a) else none
        let map2 (x : ℕ) : ℕ := if b ≤ x then x - b else x + (r_out - b)
        let chords2 : List (ℕ × ℕ) :=
          rest.filterMap fun p =>
            if a ≤ p.1 ∧ p.2 ≤ b then none
            else
              let u := map2 p.1
              let v := map2 p.2
              some (min u v, max u v)
        have hlen1 : chords1.length ≤ m := by
          have hfm : chords1.length ≤ rest.length := List.length_filterMap_le _ _
          simp only [List.length_cons] at hlen; omega
        have hlen2 : chords2.length ≤ m := by
          have hfm : chords2.length ≤ rest.length := List.length_filterMap_le _ _
          simp only [List.length_cons] at hlen; omega
        have hside2_loc : ∀ p ∈ rest, ¬ (a ≤ p.1 ∧ p.2 ≤ b) →
            (p.1 ≤ a ∨ b ≤ p.1) ∧ (p.2 ≤ a ∨ b ≤ p.2) := by
          intro p hp hnot
          have hpb := hrest_b p hp
          have hnc1 := hnc (a, b) List.mem_cons_self p (List.mem_cons_of_mem _ hp)
          have hnc2 := hnc p (List.mem_cons_of_mem _ hp) (a, b) List.mem_cons_self
          omega
        have hρ2_map2 : ∀ x, x < r_out → (x ≤ a ∨ b ≤ x) → ρ2 (map2 x) = ρ_out x := by
          intro x hx hloc
          dsimp only [ρ2, map2]
          split_ifs with hbx
          · have hlt : x - b < L2 := by omega
            rw [Nat.mod_eq_of_lt hlt, show b + (x - b) = x by omega, Nat.mod_eq_of_lt hx]
          · have hlt : x + (r_out - b) < L2 := by omega
            rw [Nat.mod_eq_of_lt hlt, show b + (x + (r_out - b)) = x + r_out by omega,
              hper_mod, R_out.per]
        have hb1 : ∀ p ∈ chords1, p.1 < p.2 ∧ p.2 < L1 := by
          intro p hp
          obtain ⟨q, hq, hqm⟩ := List.mem_filterMap.mp hp
          split_ifs at hqm with h
          cases hqm
          have hqb := hrest_b q hq
          omega
        have hnc1 : ∀ p ∈ chords1, ∀ q ∈ chords1, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) := by
          intro p hp q hq hcross
          obtain ⟨p0, hp0, hpm⟩ := List.mem_filterMap.mp hp
          obtain ⟨q0, hq0, hqm⟩ := List.mem_filterMap.mp hq
          split_ifs at hpm with h1
          cases hpm
          split_ifs at hqm with h2
          cases hqm
          exact hrest_nc p0 hp0 q0 hq0 (by omega)
        have hb2 : ∀ p ∈ chords2, p.1 < p.2 ∧ p.2 < L2 := by
          intro p hp
          obtain ⟨q, hq, hqm⟩ := List.mem_filterMap.mp hp
          split_ifs at hqm with h
          cases hqm
          have hqb := hrest_b q hq
          have hloc := hside2_loc q hq h
          dsimp only [map2]
          split_ifs <;> omega
        have hnc2 : ∀ p ∈ chords2, ∀ q ∈ chords2, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) := by
          intro p hp q hq hcross
          obtain ⟨p0, hp0, hpm⟩ := List.mem_filterMap.mp hp
          obtain ⟨q0, hq0, hqm⟩ := List.mem_filterMap.mp hq
          split_ifs at hpm with h1
          cases hpm
          split_ifs at hqm with h2
          cases hqm
          have hpb := hrest_b p0 hp0
          have hqb := hrest_b q0 hq0
          have hlp := hside2_loc p0 hp0 h1
          have hlq := hside2_loc q0 hq0 h2
          have hnc_pq := hrest_nc p0 hp0 q0 hq0
          have hnc_qp := hrest_nc q0 hq0 p0 hp0
          dsimp only [map2] at hcross
          split_ifs at hcross <;> omega
        -- Recurse 1: split inside F1
        obtain ⟨M2, hle2, hch1, hfn2, hsep2⟩ :=
          embed_nc_chords m M1 F1 chords1 hlen1 hb1 hnc1
        -- Lift F2 into M2 (its face is distinct from F1!)
        have hF2_in_M2 : RingFace M2 L2 ρ2 := by
          refine ⟨F2.pos, F2.per, fun t => hle2 (F2.adj t), ?_, F2.inj⟩
          intro t
          have hft : M1.faceOf (ringDart F2 t) = M1.faceOf (ringDart F2 0) := by
            have hrel : M1.rotation.FaceRelation (ringDart F2 0) (ringDart F2 t) := by
              rw [← ring_bd F2 t]; exact (M1.rotation.face_relation_iff_iterate _ _).2 ⟨t, rfl⟩
            exact ((M1.rotation.face_of_eq_iff _ _).2 hrel).symm
          have hne_f1 : M1.faceOf (ringDart F2 t) ≠ M1.faceOf (ringDart F1 0) := by
            rw [hft]; exact hF12.symm
          have hstep := hfn2 (ringDart F2 t) hne_f1
          have hF2s : M1.rotation.faceNext (ringDart F2 t) = ringDart F2 (t + 1) := F2.step t
          rw [hF2s] at hstep
          exact hstep
        -- Recurse 2: split inside F2 (on M2)
        obtain ⟨M3, hle3, hch2, hfn3, hsep3⟩ :=
          embed_nc_chords m M2 hF2_in_M2 chords2 hlen2 hb2 hnc2
        have hle123 : M.graph ≤ M3.graph := (hle1.trans hle2).trans hle3
        have hlift123 : ∀ d : M.Dart, liftDart hle123 d = liftDart hle3 (liftDart hle2 (liftDart hle1 d)) :=
          fun _ => rfl
        have hd_ne_F1 : ∀ d : M.Dart, M.faceOf d ≠ M.faceOf (ringDart R_out 0) →
            M1.faceOf (liftDart hle1 d) ≠ M1.faceOf (ringDart F1 0) :=
          fun d hd => (hsepF12 d hd).1
        have hd_ne_F2 : ∀ d : M.Dart, M.faceOf d ≠ M.faceOf (ringDart R_out 0) →
            M2.faceOf (liftDart hle2 (liftDart hle1 d)) ≠ M2.faceOf (ringDart hF2_in_M2 0) :=
          fun d hd => hsep2 (liftDart hle1 d) (ringDart F2 0) (hd_ne_F1 d hd) (hsepF12 d hd).2
        refine ⟨M3, hle123, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hle3 (hle2 hab1)
          · by_cases h1 : a ≤ p.1 ∧ p.2 ≤ b
            · have hmem1 : (p.1 - a, p.2 - a) ∈ chords1 :=
                List.mem_filterMap.mpr ⟨p, hp', by rw [ite_eq_left h1]⟩
              have hadj2 : M2.graph.Adj (ρ1 (p.1 - a)) (ρ1 (p.2 - a)) := hch1 _ hmem1
              have hpb := hrest_b p hp'
              have h1' : ρ1 (p.1 - a) = ρ_out p.1 := by
                dsimp only [ρ1]; rw [Nat.mod_eq_of_lt (by omega), show a + (p.1 - a) = p.1 by omega]
              have h2' : ρ1 (p.2 - a) = ρ_out p.2 := by
                dsimp only [ρ1]; rw [Nat.mod_eq_of_lt (by omega), show a + (p.2 - a) = p.2 by omega]
              rw [h1', h2'] at hadj2
              exact hle3 hadj2
            · have hmem2 : (min (map2 p.1) (map2 p.2), max (map2 p.1) (map2 p.2)) ∈ chords2 :=
                List.mem_filterMap.mpr ⟨p, hp', by rw [ite_eq_right h1]⟩
              have hadj3 := hch2 _ hmem2
              have hpb := hrest_b p hp'
              have hloc := hside2_loc p hp' h1
              have hp1 := hρ2_map2 p.1 (by omega) hloc.1
              have hp2 := hρ2_map2 p.2 hpb.2 hloc.2
              rcases le_total (map2 p.1) (map2 p.2) with hle_m | hle_m
              · rw [min_eq_left hle_m, max_eq_right hle_m, hp1, hp2] at hadj3
                exact hadj3
              · rw [min_eq_right hle_m, max_eq_left hle_m, hp1, hp2] at hadj3
                exact hadj3.symm
        · intro d hd
          rw [hlift123, hfn3 _ (hd_ne_F2 d hd), hfn2 _ (hd_ne_F1 d hd), hfn1 d hd]
          rfl
        · intro d e hd hde
          rw [hlift123, hlift123]
          exact hsep3 _ _ (hd_ne_F2 d hd)
            (hsep2 _ _ (hd_ne_F1 d hd) (hsep1 d e hd hde))

/-- **Single-Partition Planar Annulus Pushforward**:
For any `π : NCPartition r_out`, pushing `ncBasisVec π` inward across a planar annulus `H ≤ M.graph`
between two distinct `RingFace`s `R_out` and `R_in` lands in `Submodule.span ℤ (Set.range ncBasisVec)`. -/
theorem annulusPushforward_ncBasisVec_mem_colP {n r_out r_in q : ℕ} (M : SphericalMap n)
    {ρ_out ρ_in : ℕ → Fin n}
    (R_out : RingFace M r_out ρ_out) (R_in : RingFace M r_in ρ_in)
    (hdiff : M.faceOf (ringDart R_out 0) ≠ M.faceOf (ringDart R_in 0))
    (H : SimpleGraph (Fin n)) (hH : H ≤ M.graph)
    (π : NCPartition r_out) :
    annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val)
      (ncBasisVec (r := r_out) (q := q) π) ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := q))) := by
  classical
  have ⟨hcb, hcrep, hcnc⟩ := ncForestChords_props π
  obtain ⟨M', hle, hchords, hfn, _⟩ :=
    embed_nc_chords (ncForestChords π).length M R_out (ncForestChords π) le_rfl hcb hcnc
  -- R_in remains a RingFace of M'
  have hRin' : RingFace M' r_in ρ_in := by
    refine ⟨R_in.pos, R_in.per, fun t => hle (R_in.adj t), ?_, R_in.inj⟩
    intro t
    have hft : M.faceOf (ringDart R_in t) = M.faceOf (ringDart R_in 0) := by
      have hrel : M.rotation.FaceRelation (ringDart R_in 0) (ringDart R_in t) := by
        rw [← ring_bd R_in t]; exact (M.rotation.face_relation_iff_iterate _ _).2 ⟨t, rfl⟩
      exact ((M.rotation.face_of_eq_iff _ _).2 hrel).symm
    have hne : M.faceOf (ringDart R_in t) ≠ M.faceOf (ringDart R_out 0) := by
      rw [hft]; exact hdiff.symm
    have hstep := hfn (ringDart R_in t) hne
    have hRs : M.rotation.faceNext (ringDart R_in t) = ringDart R_in (t + 1) := R_in.step t
    rw [hRs] at hstep
    exact hstep
  -- Edge set F_edges of the spanning forest of π inside M'.graph
  let F_edges : Finset (Sym2 (Fin n)) :=
    (ncForestChords π).toFinset.image (fun p => s(ρ_out p.1, ρ_out p.2))
  have hF_sub : ∀ e ∈ F_edges, e ∈ M'.graph.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact M'.graph.mem_edgeFinset.mpr (hchords p (List.mem_toFinset.mp hp))
  have hF_compat : ∀ c : Fin n → Fin q,
      (∀ e ∈ F_edges, monoEdge c e) ↔
      (∀ j : Fin r_out, c (ρ_out j.val) = c (ρ_out (π.rep j).val)) := by
    intro c
    constructor
    · intro hmono j
      let Gf : SimpleGraph (Fin r_out) :=
        { Adj := fun a b =>
            (a.val, b.val) ∈ ncForestChords π ∨ (b.val, a.val) ∈ ncForestChords π
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun a h => by
            rcases h with h | h <;> have := (hcb _ h).1 <;> omega⟩ }
      have hreach : Gf.Reachable (π.rep j) j :=
        ncForestChords_reachable π Gf (fun p hp h1 h2 => Or.inl hp) j
      obtain ⟨w⟩ := hreach
      suffices ∀ {x y : Fin r_out}, Gf.Walk x y → c (ρ_out x.val) = c (ρ_out y.val) by
        exact (this w).symm
      intro x y walk
      induction walk with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        have hcx : c (ρ_out x.val) = c (ρ_out y.val) := by
          rcases hxy with h | h
          · have he : s(ρ_out x.val, ρ_out y.val) ∈ F_edges :=
              Finset.mem_image.mpr ⟨(x.val, y.val), List.mem_toFinset.mpr h, rfl⟩
            exact hmono _ he
          · have he : s(ρ_out y.val, ρ_out x.val) ∈ F_edges :=
              Finset.mem_image.mpr ⟨(y.val, x.val), List.mem_toFinset.mpr h, rfl⟩
            exact (hmono _ he).symm
        exact hcx.trans ih
    · intro hcompat e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      have hp' := List.mem_toFinset.mp hp
      have hpb := hcb p hp'
      have hrep := hcrep p hp' (by omega) hpb.2
      show c (ρ_out p.1) = c (ρ_out p.2)
      have h1 := hcompat ⟨p.1, by omega⟩
      have h2 := hcompat ⟨p.2, hpb.2⟩
      rw [h1, h2, hrep]
  -- Expand annulusPushforward by Whitney cluster expansion over H.edgeFinset
  have hexpand : ∀ κ_in : Fin r_in → Fin q,
      annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val)
        (ncBasisVec (r := r_out) (q := q) π) κ_in =
      ∑ A ∈ H.edgeFinset.powerset,
        (-1 : ℤ) ^ A.card *
          ((q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val)) *
            (if ∀ i : Fin r_in, κ_in i =
                κ_in (repOfSubgraph (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val) i)
              then 1 else 0)) := by
    intro κ_in
    unfold annulusPushforward
    have hite1 : ∀ (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S],
        (R ↔ S) →
        (if P ∧ Q then (if S then (1 : ℤ) else 0) else 0) =
        (if Q then (1 : ℤ) else 0) * (if R then (1 : ℤ) else 0) * (if P then (1 : ℤ) else 0) := by
      intro P Q R S _ _ _ _ hRS
      by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
        simp [hP, hQ, hR, ← hRS]
    have hite2 : ∀ (Q R A_p U_p : Prop) [Decidable Q] [Decidable R] [Decidable A_p] [Decidable U_p] (sgn : ℤ),
        (U_p ↔ A_p ∧ R) →
        (if Q then (1 : ℤ) else 0) * (if R then (1 : ℤ) else 0) * (if A_p then sgn else 0) =
        sgn * (if U_p ∧ Q then (1 : ℤ) else 0) := by
      intro Q R A_p U_p _ _ _ _ sgn hU
      by_cases hQ : Q <;> by_cases hR : R <;> by_cases hA : A_p <;>
        simp [hQ, hR, hA, hU]
    have hrew1 :
        (∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin q =>
            (∀ u v, H.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r_in, c (ρ_in i.val) = κ_in i)),
          ncBasisVec (r := r_out) (q := q) π (fun j : Fin r_out => c (ρ_out j.val))) =
        ∑ c : Fin n → Fin q,
          (if ∀ i : Fin r_in, c (ρ_in i.val) = κ_in i then (1 : ℤ) else 0) *
          (if ∀ e ∈ F_edges, monoEdge c e then (1 : ℤ) else 0) *
          (if ∀ u v, H.Adj u v → c u ≠ c v then (1 : ℤ) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro c _
      unfold ncBasisVec
      exact hite1 _ _ _ _ (hF_compat c)
    rw [hrew1]
    have hrew2 : ∀ c : Fin n → Fin q,
        (if ∀ i : Fin r_in, c (ρ_in i.val) = κ_in i then (1 : ℤ) else 0) *
        (if ∀ e ∈ F_edges, monoEdge c e then (1 : ℤ) else 0) *
        (if ∀ u v, H.Adj u v → c u ≠ c v then (1 : ℤ) else 0) =
        ∑ A ∈ H.edgeFinset.powerset,
          (-1 : ℤ) ^ A.card *
            (if (∀ e ∈ A ∪ F_edges, monoEdge c e) ∧ (∀ i : Fin r_in, c (ρ_in i.val) = κ_in i)
              then (1 : ℤ) else 0) := by
      intro c
      rw [proper_indicator_eq_sum_powerset H c, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro A _
      have hunion : (∀ e ∈ A ∪ F_edges, monoEdge c e) ↔
          (∀ e ∈ A, monoEdge c e) ∧ (∀ e ∈ F_edges, monoEdge c e) :=
        ⟨fun h => ⟨fun e he => h e (Finset.mem_union_left _ he),
                   fun e he => h e (Finset.mem_union_right _ he)⟩,
         fun ⟨h1, h2⟩ e he => (Finset.mem_union.mp he).elim (h1 e) (h2 e)⟩
      exact hite2 _ _ _ _ ((-1 : ℤ) ^ A.card) hunion
    rw [Finset.sum_congr rfl (fun c _ => hrew2 c), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro A _
    rw [← Finset.mul_sum]
    have hcard :
        (∑ c : Fin n → Fin q,
          if (∀ e ∈ A ∪ F_edges, monoEdge c e) ∧ (∀ i : Fin r_in, c (ρ_in i.val) = κ_in i)
          then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun c : Fin n → Fin q =>
          (∀ e ∈ A ∪ F_edges, monoEdge c e) ∧ (∀ i : Fin r_in, c (ρ_in i.val) = κ_in i))).card : ℤ) := by
      rw [Finset.sum_boole]
    rw [hcard, count_mono_eq_pow_mul_indicator (A ∪ F_edges) (fun i : Fin r_in => ρ_in i.val) κ_in]
  -- Every A ∪ F_edges is a subgraph of M'.graph, hence induces a non-crossing partition on R_in'
  have hterm_mem : ∀ A ∈ H.edgeFinset.powerset,
      (fun κ_in : Fin r_in → Fin q =>
        (-1 : ℤ) ^ A.card *
          ((q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val)) *
            (if ∀ i : Fin r_in, κ_in i =
                κ_in (repOfSubgraph (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val) i)
              then 1 else 0))) ∈
        Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := q))) := by
    intro A hA
    have hsub_AF : subGraphOfEdges (A ∪ F_edges) ≤ M'.graph := by
      have hAF_mem : A ∪ F_edges ∈ M'.graph.edgeFinset.powerset := by
        rw [Finset.mem_powerset]
        intro e he
        rcases Finset.mem_union.mp he with heA | heF
        · exact M'.graph.mem_edgeFinset.mpr
            (SimpleGraph.edgeSet_mono (hH.trans hle) (H.mem_edgeFinset.mp ((Finset.mem_powerset.mp hA) heA)))
        · exact hF_sub e heF
      exact subGraphOfEdges_le hAF_mem
    let π_in : NCPartition r_in := ncPartitionOfSubgraph M' hRin' (subGraphOfEdges (A ∪ F_edges)) hsub_AF
    let coeff : ℤ := (-1 : ℤ) ^ A.card *
      (q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val))
    have heq :
        (fun κ_in : Fin r_in → Fin q =>
          (-1 : ℤ) ^ A.card *
            ((q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val)) *
              (if ∀ i : Fin r_in, κ_in i =
                  κ_in (repOfSubgraph (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val) i)
                then 1 else 0))) =
        coeff • ncBasisVec (r := r_in) (q := q) π_in := by
      funext κ_in
      change _ = coeff * ncBasisVec π_in κ_in
      dsimp only [coeff, ncBasisVec, π_in, ncPartitionOfSubgraph]
      ring
    rw [heq]
    exact Submodule.smul_mem _ coeff (Submodule.subset_span ⟨π_in, rfl⟩)
  have hfun :
      annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val)
        (ncBasisVec (r := r_out) (q := q) π) =
      ∑ A ∈ H.edgeFinset.powerset,
        (fun κ_in : Fin r_in → Fin q =>
          (-1 : ℤ) ^ A.card *
            ((q : ℤ) ^ (interiorCompCount (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val)) *
              (if ∀ i : Fin r_in, κ_in i =
                  κ_in (repOfSubgraph (subGraphOfEdges (A ∪ F_edges)) (fun i : Fin r_in => ρ_in i.val) i)
                then 1 else 0))) := by
    funext κ_in
    rw [hexpand κ_in, Finset.sum_apply]
  rw [hfun]
  exact Submodule.sum_mem _ hterm_mem

/-- **THE GENERAL PLANAR ANNULUS PUSHFORWARD THEOREM**:
Pushing *any* integer planar-span vector `g_out ∈ Col_ℤ(P_{r_out})` inward across *any* planar
annulus `H ≤ M.graph` between two distinct `RingFace`s `R_out` and `R_in` produces a vector in
`Col_ℤ(P_{r_in})`. -/
theorem annulusPushforward_mem_colP {n r_out r_in q : ℕ} (M : SphericalMap n)
    {ρ_out ρ_in : ℕ → Fin n}
    (R_out : RingFace M r_out ρ_out) (R_in : RingFace M r_in ρ_in)
    (hdiff : M.faceOf (ringDart R_out 0) ≠ M.faceOf (ringDart R_in 0))
    (H : SimpleGraph (Fin n)) (hH : H ≤ M.graph)
    {g_out : (Fin r_out → Fin q) → ℤ}
    (hg : g_out ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r_out) (q := q)))) :
    annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val) g_out ∈
      Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := q))) := by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact annulusPushforward_ncBasisVec_mem_colP M R_out R_in hdiff H hH π
  | zero =>
    have hz : annulusPushforward H (fun j : Fin r_out => ρ_out j.val)
        (fun i : Fin r_in => ρ_in i.val) (0 : (Fin r_out → Fin q) → ℤ) = 0 := by
      funext κ_in; unfold annulusPushforward; simp
    rw [hz]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    have hadd : annulusPushforward H (fun j : Fin r_out => ρ_out j.val)
        (fun i : Fin r_in => ρ_in i.val) (x + y) =
        annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val) x +
        annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val) y := by
      funext κ_in; unfold annulusPushforward
      change (∑ c ∈ _, (x _ + y _)) = _
      rw [Finset.sum_add_distrib]; rfl
    rw [hadd]; exact Submodule.add_mem _ ihx ihy
  | smul a x _ ih =>
    have hsmul : annulusPushforward H (fun j : Fin r_out => ρ_out j.val)
        (fun i : Fin r_in => ρ_in i.val) (a • x) =
        a • annulusPushforward H (fun j : Fin r_out => ρ_out j.val) (fun i : Fin r_in => ρ_in i.val) x := by
      funext κ_in; unfold annulusPushforward
      change (∑ c ∈ _, a * x _) = a * _
      rw [← Finset.mul_sum]
    rw [hsmul]; exact Submodule.smul_mem _ a ih

/-! ## 4. End-to-End Sub-Patch Obstruction & Concrete `G132` Bridge (Gap #1) -/

/-- Specification of an arbitrary sub-patch `K = (I, R_in)` embedded inside a `TileTree K_tiles`,
whose complementary planar annulus `H = T \ I` is realized as a spherical map `M_ann` with
outer boundary ring face `R_out` (`∂T`) and inner boundary ring face `R_in` (`∂I`). -/
structure TileTreeSubpatchAnnulus (K_tiles n r_in : ℕ) (T : TileTree K_tiles) where
  /-- Deleted interior vertices of `T` (the interior of the sub-patch `K`), hitting every tile of `T`. -/
  I : Finset (Fin K_tiles × Fin 6)
  hits_every_tile : ∀ t : Fin K_tiles, ∃ j : Fin 6, (t, j) ∈ I
  /-- Planar spherical map realizing the annulus `T \ I` (on `Fin n`, with vertices `V(T) \ I`
  mapped by `emb`). -/
  M_ann : SphericalMap n
  H : SimpleGraph (Fin n)
  H_le : H ≤ M_ann.graph
  ρ_out : ℕ → Fin n
  ρ_in : ℕ → Fin n
  R_out : RingFace M_ann (2 * (K_tiles + 2)) ρ_out
  R_in : RingFace M_ann r_in ρ_in
  rings_distinct : M_ann.faceOf (ringDart R_out 0) ≠ M_ann.faceOf (ringDart R_in 0)
  /-- Vertex map sending `V(T)` into `Fin n` (mapping outer boundary onto `ρ_out`, preserving
  non-`I` annulus edges, and separating `I` from `V(T) \ (I ∪ R_in)`). -/
  toAnn : TileTree.Vert K_tiles → Fin n
  toAnn_out : ∀ j : Fin (2 * (K_tiles + 2)), toAnn (.inl j) = ρ_out j.val
  /-- Every annulus colouring `c_ann` of `H` pulls back via `toAnn` to a proper colouring of `T \ I`. -/
  pullback_ann_edges : ∀ (u v : TileTree.Vert K_tiles),
    (TileTree.graph T).Adj u v → (∀ p ∈ I, u ≠ .inr p) → (∀ p ∈ I, v ≠ .inr p) →
    H.Adj (toAnn u) (toAnn v)
  /-- Every proper colouring of `T \ I` pushes forward to a proper colouring of `H` matching `toAnn`
  on `V(T) \ I` (in particular preserving `ρ_out`). -/
  pushforward_witness : ∀ cT : TileTree.Vert K_tiles → Fin 4,
    (∀ u v : TileTree.Vert K_tiles, (TileTree.graph T).Adj u v →
      (∀ p ∈ I, u ≠ .inr p) → (∀ p ∈ I, v ≠ .inr p) → cT u ≠ cT v) →
    ∃ cH : Fin n → Fin 4,
      (∀ u v, H.Adj u v → cH u ≠ cH v) ∧
      (∀ j : Fin (2 * (K_tiles + 2)), cH (ρ_out j.val) = cT (.inl j))
  /-- Extendability predicate `S0_patch` of the sub-patch `K` on its boundary ring `R_in`:
  if `κ_in ∈ S0_patch` and `cH` properly colours `H` with `cH|_in = κ_in`, they paste into a
  proper 4-colouring of `TileTree.graph T` extending `cH|_out` (so `cH|_out ∈ TileTree.S0 T`). -/
  S0_patch : (Fin r_in → Fin 4) → Prop
  paste_sound : ∀ (κ_in : Fin r_in → Fin 4), S0_patch κ_in →
    ∀ (cH : Fin n → Fin 4),
      (∀ u v, H.Adj u v → cH u ≠ cH v) →
      (∀ i : Fin r_in, cH (ρ_in i.val) = κ_in i) →
      TileTree.S0 T (fun j : Fin (2 * (K_tiles + 2)) => cH (ρ_out j.val))
  /-- Properness on `R_in` edges follows from properness on `H` (since `R_in` edges lie in `H`). -/
  ring_in_edges : ∀ t : ℕ, H.Adj (ρ_in t) (ρ_in (t + 1))

/-- **End-to-End Sub-Patch Zero-Kempe Obstruction Theorem (`ℤ`, `ℚ`, `ℝ`)**:
For **every** sub-patch `(I, R_in)` of any `TileTree K_tiles` hitting every tile of `T`,
the annulus-pushed ghost `g_K := annulusPushforward H ρ_out ρ_in (gTree T)` lies in `Col_ℤ(P_{r_in})`,
is non-negative, vanishes on `S0_patch`, is strictly positive at a proper non-extendable colouring
`κ₀` produced by `tileTree_annulus_colorable`, and therefore **no Zero-Kempe Farkas certificate
exists over any strictly ordered commutative ring `R` (`ℤ`, `ℚ`, `ℝ`)**! -/
theorem tileTree_subpatch_no_zero_kempe_farkas
    {K_tiles n r_in : ℕ} {T : TileTree K_tiles}
    (A : TileTreeSubpatchAnnulus K_tiles n r_in T)
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    let g_K := annulusPushforward A.H (fun j : Fin (2 * (K_tiles + 2)) => A.ρ_out j.val)
      (fun i : Fin r_in => A.ρ_in i.val) (TileTree.gTree T)
    g_K ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := 4))) ∧
    (∀ κ : Fin r_in → Fin 4, 0 ≤ g_K κ) ∧
    (∀ κ : Fin r_in → Fin 4, A.S0_patch κ → g_K κ = 0) ∧
    (∃ κ₀ : Fin r_in → Fin 4, ProperRingColoring r_in 4 κ₀ ∧ ¬ A.S0_patch κ₀ ∧ 0 < g_K κ₀) ∧
    ¬ ∃ w : (Fin r_in → Fin 4) → R,
      (∀ κ, ¬ ProperRingColoring r_in 4 κ → w κ = 0) ∧
      (∀ π : NCPartition r_in, π.Proper →
        ∑ κ : Fin r_in → Fin 4, w κ * (ncBasisVec π κ : R) = 0) ∧
      (∀ κ : Fin r_in → Fin 4, ProperRingColoring r_in 4 κ → ¬ A.S0_patch κ → 0 < w κ) := by
  classical
  dsimp only
  set g_K := annulusPushforward A.H (fun j : Fin (2 * (K_tiles + 2)) => A.ρ_out j.val)
    (fun i : Fin r_in => A.ρ_in i.val) (TileTree.gTree T)
  have hg_span : g_K ∈ Submodule.span ℤ (Set.range (ncBasisVec (r := r_in) (q := 4))) :=
    annulusPushforward_mem_colP A.M_ann A.R_out A.R_in A.rings_distinct A.H A.H_le
      (TileTree.gTree_mem_planarSpan T)
  have hg_nn : ∀ κ : Fin r_in → Fin 4, 0 ≤ g_K κ := fun κ => by
    unfold g_K annulusPushforward
    exact Finset.sum_nonneg fun c _ => TileTree.gTree_nonneg T _
  have hg_zero : ∀ κ : Fin r_in → Fin 4, A.S0_patch κ → g_K κ = 0 := fun κ hS => by
    unfold g_K annulusPushforward
    apply Finset.sum_eq_zero
    intro c hc
    obtain ⟨hc_prop, hc_in⟩ := (Finset.mem_filter.mp hc).2
    exact TileTree.gTree_zero_on_S0 T _ (A.paste_sound κ hS c hc_prop hc_in)
  have hg_pos : ∃ κ₀ : Fin r_in → Fin 4, ProperRingColoring r_in 4 κ₀ ∧ ¬ A.S0_patch κ₀ ∧ 0 < g_K κ₀ := by
    obtain ⟨cT, hcT_bd, _, _, hcT_prop⟩ := tileTree_annulus_colorable T A.I A.hits_every_tile
    obtain ⟨cH, hcH_prop, hcH_out⟩ := A.pushforward_witness cT hcT_prop
    let κ₀ : Fin r_in → Fin 4 := fun i => cH (A.ρ_in i.val)
    have hκ₀_prop : ProperRingColoring r_in 4 κ₀ := by
      intro i
      change cH (A.ρ_in i.val) ≠ cH (A.ρ_in ((i.val + 1) % r_in))
      have hper_in : ∀ t, A.ρ_in (t % r_in) = A.ρ_in t := fun t => by
        conv_rhs => rw [← Nat.mod_add_div t r_in]
        induction t / r_in with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, A.R_in.per, ih]
      rw [hper_in]
      exact hcH_prop _ _ (A.ring_in_edges i.val)
    have hg_pos₀ : 0 < g_K κ₀ := by
      unfold g_K annulusPushforward
      have hcH_mem : cH ∈ Finset.univ.filter (fun c : Fin n → Fin 4 =>
          (∀ u v, A.H.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r_in, c (A.ρ_in i.val) = κ₀ i)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcH_prop, fun _ => rfl⟩
      have hout_eq : (fun j : Fin (2 * (K_tiles + 2)) => cH (A.ρ_out j.val)) =
          TileTree.altBoundary (2 * (K_tiles + 2)) :=
        funext fun j => (hcH_out j).trans (hcT_bd j)
      refine Finset.sum_pos' (fun c _ => TileTree.gTree_nonneg T _) ⟨cH, hcH_mem, ?_⟩
      rw [hout_eq]
      exact TileTree.gTree_pos_alt T
    have hκ₀_not : ¬ A.S0_patch κ₀ := fun hS => by
      have := hg_zero κ₀ hS; omega
    exact ⟨κ₀, hκ₀_prop, hκ₀_not, hg_pos₀⟩
  exact ⟨hg_span, hg_nn, hg_zero, hg_pos,
    no_zero_kempe_farkas_cert_orderedRing (R := R) hg_span (fun κ _ => hg_nn κ) hg_zero hg_pos⟩

/-! ### 4.1 Concrete Embeddings of All 20 `T_6` Tiles into `G132` & Dual Hub-Separation Theorem -/

/-- Explicit vertex embedding of the `f`-th `T_6` tile (`f : Fin 20`) into `G132`:
maps outer ring `0..5` to `(A, oAB, B, oBC, C, oCA)` and interior `6..11` to `12 + 6*f + {0..5}`. -/
def embedTile132Fun (f : Fin 20) (x : Fin 12) : Fin 132 :=
  let (A, B, C) := icoFaces20.getD f.val (0, 0, 0)
  let b := 12 + 6 * f.val
  let other (u v : Fin 12) : Fin 132 :=
    let f1 := SimpleGraph.Icosahedron.labelTable u v
    let f2 := SimpleGraph.Icosahedron.labelTable v u
    let f' := if f1 == f then f2 else f1
    wVertexOnFace f' u v
  match x.val with
  | 0 => ⟨A.val, by omega⟩
  | 1 => other A B
  | 2 => ⟨B.val, by omega⟩
  | 3 => other B C
  | 4 => ⟨C.val, by omega⟩
  | 5 => other C A
  | 6 => ⟨b, by omega⟩
  | 7 => ⟨b + 1, by omega⟩
  | 8 => ⟨b + 2, by omega⟩
  | 9 => ⟨b + 3, by omega⟩
  | 10 => ⟨b + 4, by omega⟩
  | _ => ⟨b + 5, by omega⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem embedTile132_checks :
    (List.finRange 20).all (fun f =>
      -- Injective on Fin 12
      (List.finRange 12).all (fun x =>
        (List.finRange 12).all (fun y =>
          decide (x = y) || (embedTile132Fun f x != embedTile132Fun f y))) &&
      -- Preserves every edge of T_6 into G132
      (List.finRange 12).all (fun x =>
        (List.finRange 12).all (fun y =>
          !t6AdjBool x y || g132AdjBool (embedTile132Fun f x) (embedTile132Fun f y)))) = true := by
  decide +kernel

/-- **Concrete `T_6` Tile Embedding into `G132`**:
Every one of the 20 icosahedral faces `f : Fin 20` embeds `T6Graph` injectively into `G132`
with interior vertices `{6..11}` landing strictly in `{12..131}` (degree-5 vertices) and hubs
`{0, 2, 4}` landing in `{0..11}` (degree-15 hubs). -/
theorem G132_tile_embed (f : Fin 20) :
    Function.Injective (embedTile132Fun f) ∧
    (∀ x y : Fin 12, T6Graph.Adj x y → G132.Adj (embedTile132Fun f x) (embedTile132Fun f y)) ∧
    (∀ x : Fin 12, 6 ≤ x.val → 12 ≤ (embedTile132Fun f x).val) := by
  have hall := List.all_eq_true.mp embedTile132_checks f (List.mem_finRange f)
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, bne_iff_ne] at hall
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rcases hall.1 x (List.mem_finRange x) y (List.mem_finRange y) with h | hne
    · exact h
    · exact absurd hxy hne
  · intro x y hadj
    rcases hall.2 x (List.mem_finRange x) y (List.mem_finRange y) with h | hok
    · have ht : t6AdjBool x y = true := hadj
      rw [ht] at h; cases h
    · exact hok
  · intro x hx
    fin_cases x <;> first | (simp at hx; done) | (dsimp only [embedTile132Fun]; simp only []; omega)

/-- Coboundary of a hub 2-colouring `S : Fin 12 → ZMod 2` on the 30 icosahedral edges (which are
in 1-to-1 correspondence with the 30 bridge pairs between `G132`'s 20 `T_6` tiles). -/
def icoCoboundary (S : Fin 12 → ZMod 2) (e : Fin 30) : ZMod 2 :=
  let (u, v) := SimpleGraph.Icosahedron.endpoints e
  S u + S v

/-- Dual incidence at icosahedral face `f : Fin 20` of a bridge-edge vector `ψ : Fin 30 → ZMod 2`:
equals `0` when `ψ` has even degree (0 or 2) at tile `f` (e.g. any cycle of `T_6` tiles). -/
def icoDualIncidence (ψ : Fin 30 → ZMod 2) (f : Fin 20) : ZMod 2 :=
  ∑ e : Fin 30,
    let (u, v) := SimpleGraph.Icosahedron.endpoints e
    if SimpleGraph.Icosahedron.labelTable u v = f ∨
       SimpleGraph.Icosahedron.labelTable v u = f then ψ e else 0

/-- Bitmask evaluation of `icoCoboundary` for `mask : Fin 4096` (`S u = (mask >>> u) % 2`). -/
private def icoCoboundaryMask (mask : ℕ) (e : Fin 30) : Bool :=
  let (u, v) := SimpleGraph.Icosahedron.endpoints e
  (((mask >>> u.val) &&& 1) != ((mask >>> v.val) &&& 1))

private def icoCoboundaryBits (mask : ℕ) : ℕ :=
  (List.finRange 30).foldl (fun acc e => if icoCoboundaryMask mask e then acc ||| (1 <<< e.val) else acc) 0

/-- 19-row incidence matrix of faces `1..19` on the 30 icosahedral edges, plus a 30×30 invertible
block witness (via `Icosahedron`'s spanning tree of 11 edges `treeEdges11`) recovering `S` from
any dual cycle `ψ` directly! -/
private def icoSpanTree11 : List (Fin 30) :=
  -- BFS spanning tree of SimpleGraph.Icosahedron rooted at hub 0:
  -- 0-1 (0), 0-5 (1), 0-7 (2), 0-8 (3), 0-11 (4),
  -- 1-2 (5), 1-6 (7), 2-3 (9), 2-9 (12), 3-4 (13), 3-10 (16)
  [0, 1, 2, 3, 4, 5, 7, 9, 12, 13, 16]

/-- Tree-integrated hub potential `S_of_ψ (ψ) : Fin 12 → ZMod 2` integrating `ψ` along the
11 spanning-tree edges rooted at hub `0` (`S 0 = 0`). -/
def icoHubPotential (ψ : Fin 30 → ZMod 2) (h : Fin 12) : ZMod 2 :=
  match h.val with
  | 0 => 0
  | 1 => ψ 0
  | 5 => ψ 1
  | 7 => ψ 2
  | 8 => ψ 3
  | 11 => ψ 4
  | 2 => ψ 0 + ψ 5
  | 6 => ψ 0 + ψ 7
  | 3 => ψ 0 + ψ 5 + ψ 9
  | 9 => ψ 0 + ψ 5 + ψ 12
  | 4 => ψ 0 + ψ 5 + ψ 9 + ψ 13
  | _ => ψ 0 + ψ 5 + ψ 9 + ψ 16

/-- For each of the 19 non-tree edges `e`, explicit list of icosahedral faces whose dual-incidence
sum equals `ψ e + icoCoboundary (icoHubPotential ψ) e`! -/
private def icoEdgeFaceChain (e : Fin 30) : List (Fin 20) :=
  -- Every fundamental cycle of `e` with `icoSpanTree11` bounds a disk of icosahedral faces;
  -- summing `icoDualIncidence` over those faces cancels every internal edge mod 2!
  match e.val with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 9 | 12 | 13 | 16 => []
  | 6 => [1]
  | 8 => [0]
  | 10 => [6]
  | 11 => [0, 5]
  | 14 => [6, 9]
  | 15 => [8]
  | 17 => [1, 6, 7, 9, 12, 15]
  | 18 => [6, 9, 12]
  | 19 => [11]
  | 20 => [1, 2, 6, 7, 9, 12, 14, 15]
  | 21 => [1, 7]
  | 22 => [2]
  | 23 => [4]
  | 24 => [0, 4, 5, 10, 17]
  | 25 => [0, 4, 5, 8, 10, 13, 17, 18]
  | 26 => [3]
  | 27 => [0, 5, 10]
  | 28 => [8, 13]
  | _ => [1, 2, 6, 7, 9, 11, 12, 14, 15, 16]

private def faceHitsEdge (f : Fin 20) (e : Fin 30) : Bool :=
  let (u, v) := SimpleGraph.Icosahedron.endpoints e
  (SimpleGraph.Icosahedron.labelTable u v == f) || (SimpleGraph.Icosahedron.labelTable v u == f)

private def hubPathMask (h : Fin 12) : List (Fin 30) :=
  match h.val with
  | 0 => []
  | 1 => [0]
  | 5 => [1]
  | 7 => [2]
  | 8 => [3]
  | 11 => [4]
  | 2 => [0, 5]
  | 6 => [0, 7]
  | 3 => [0, 5, 9]
  | 9 => [0, 5, 12]
  | 4 => [0, 5, 9, 13]
  | _ => [0, 5, 9, 16]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem icoEdgeFaceChain_check :
    (List.finRange 30).all (fun e =>
      let (u, v) := SimpleGraph.Icosahedron.endpoints e
      let fs := icoEdgeFaceChain e
      let pu := hubPathMask u
      let pv := hubPathMask v
      (List.finRange 30).all fun e' =>
        let lhs : Bool := fs.foldl (fun acc f => xor acc (faceHitsEdge f e')) false
        let rhs : Bool := xor (e == e') (xor (pu.contains e') (pv.contains e'))
        lhs == rhs) = true := by
  decide +kernel

/-- Abstract `ZMod 2` linear identity parameterized by arbitrary `V E F : ℕ` so Lean never
unfolds concrete `Fin` sums or `Icosahedron` tables during `whnf`. -/
private theorem dualIncidence_chain_eq_abstract {V E F : ℕ}
    (ep : Fin E → Fin V × Fin V)
    (hits : Fin F → Fin E → Bool)
    (path : Fin V → List (Fin E))
    (chain : Fin E → List (Fin F))
    (hchk : ∀ e e' : Fin E,
      (chain e).foldl (fun acc f => xor acc (hits f e')) false =
      xor (e == e') (xor ((path (ep e).1).contains e') ((path (ep e).2).contains e')))
    (ψ : Fin E → ZMod 2) (e : Fin E) :
    ((chain e).map fun f => ∑ e' : Fin E, if hits f e' = true then ψ e' else 0).sum =
      ψ e +
      (∑ e' : Fin E, if (path (ep e).1).contains e' = true then ψ e' else 0) +
      (∑ e' : Fin E, if (path (ep e).2).contains e' = true then ψ e' else 0) := by
  have hfold_sum : ∀ (fs : List (Fin F)) (e' : Fin E),
      (fs.map fun f => if hits f e' = true then (1 : ZMod 2) else 0).sum =
      if fs.foldl (fun acc f => xor acc (hits f e')) false = true then (1 : ZMod 2) else 0 := by
    intro fs e'
    have hgen : ∀ (l : List (Fin F)) (init : Bool),
        (if init = true then (1 : ZMod 2) else 0) +
          (l.map fun f => if hits f e' = true then (1 : ZMod 2) else 0).sum =
        if l.foldl (fun acc f => xor acc (hits f e')) init = true then (1 : ZMod 2) else 0 := by
      intro l
      induction l with
      | nil => intro init; cases init <;> simp
      | cons hd tl ih =>
        intro init
        simp only [List.map_cons, List.sum_cons, List.foldl_cons]
        rw [← add_assoc]
        have hstep :
            (if init = true then (1 : ZMod 2) else 0) +
            (if hits hd e' = true then (1 : ZMod 2) else 0) =
            if xor init (hits hd e') = true then (1 : ZMod 2) else 0 := by
          cases init <;> cases hits hd e' <;> decide
        rw [hstep]
        exact ih (xor init (hits hd e'))
    simpa using hgen fs false
  have hlhs :
      ((chain e).map fun f => ∑ e' : Fin E, if hits f e' = true then ψ e' else 0).sum =
      ∑ e' : Fin E,
        (if (chain e).foldl (fun acc f => xor acc (hits f e')) false = true
          then (1 : ZMod 2) else 0) * ψ e' := by
    have hswap : ∀ (fs : List (Fin F)),
        (fs.map fun f => ∑ e' : Fin E, if hits f e' = true then ψ e' else 0).sum =
        ∑ e' : Fin E,
          (fs.map fun f => if hits f e' = true then (1 : ZMod 2) else 0).sum * ψ e' := by
      intro fs
      induction fs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
        exact congrArg (· + _) (Finset.sum_congr rfl fun e' _ => by cases hits hd e' <;> simp)
    rw [hswap]
    apply Finset.sum_congr rfl; intro e' _
    rw [hfold_sum]
  have hrhs :
      ψ e +
      (∑ e' : Fin E, if (path (ep e).1).contains e' = true then ψ e' else 0) +
      (∑ e' : Fin E, if (path (ep e).2).contains e' = true then ψ e' else 0) =
      ∑ e' : Fin E,
        (if xor (e == e') (xor ((path (ep e).1).contains e') ((path (ep e).2).contains e')) = true
          then (1 : ZMod 2) else 0) * ψ e' := by
    have he_single : ψ e = ∑ e' : Fin E, if (e == e') = true then ψ e' else 0 := by
      have : ∀ e' : Fin E, (if (e == e') = true then ψ e' else 0) = if e' = e then ψ e' else 0 := by
        intro e'
        by_cases h : e' = e
        · subst h; simp
        · have hne : (e == e') = false := beq_false_of_ne (Ne.symm h)
          simp [h, hne]
      rw [Finset.sum_congr rfl (fun e' _ => this e'), Finset.sum_ite_eq' Finset.univ e]
      simp
    rw [he_single, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e' _
    have h3 : ∀ (b1 b2 b3 : Bool) (x : ZMod 2),
        ((if b1 = true then x else 0) + (if b2 = true then x else 0)) + (if b3 = true then x else 0) =
        (if xor b1 (xor b2 b3) = true then (1 : ZMod 2) else 0) * x := by
      intro b1 b2 b3 x
      revert x; cases b1 <;> cases b2 <;> cases b3 <;> decide
    exact h3 _ _ _ _
  rw [hlhs, hrhs]
  apply Finset.sum_congr rfl; intro e' _
  rw [hchk e e']

private theorem icoDualIncidence_chain_eq (ψ : Fin 30 → ZMod 2) (e : Fin 30) :
    ((icoEdgeFaceChain e).map (icoDualIncidence ψ)).sum =
      ψ e + icoCoboundary (icoHubPotential ψ) e := by
  have hpot_eq : ∀ h : Fin 12,
      icoHubPotential ψ h = ∑ e' : Fin 30, if (hubPathMask h).contains e' = true then ψ e' else 0 := by
    intro h
    have hnodup : (hubPathMask h).Nodup := by
      fin_cases h <;> decide +kernel
    have hsum_list : (∑ e' : Fin 30, if (hubPathMask h).contains e' = true then ψ e' else 0) =
        ((hubPathMask h).map ψ).sum := by
      have h1 : ∀ e' : Fin 30,
          (if (hubPathMask h).contains e' = true then ψ e' else 0) =
          if e' ∈ (hubPathMask h).toFinset then ψ e' else 0 := fun e' => by
        simp [List.mem_toFinset]
      rw [Finset.sum_congr rfl (fun e' _ => h1 e'), ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, List.sum_toFinset _ hnodup]
    rw [hsum_list]
    fin_cases h <;> simp [icoHubPotential, hubPathMask, add_assoc]
  have hinc_eq : ∀ f : Fin 20, icoDualIncidence ψ f =
      ∑ e' : Fin 30, if faceHitsEdge f e' = true then ψ e' else 0 := by
    intro f
    unfold icoDualIncidence
    apply Finset.sum_congr rfl; intro e' _
    have hcond : (faceHitsEdge f e' = true) ↔
        (SimpleGraph.Icosahedron.labelTable (SimpleGraph.Icosahedron.endpoints e').1
          (SimpleGraph.Icosahedron.endpoints e').2 = f ∨
         SimpleGraph.Icosahedron.labelTable (SimpleGraph.Icosahedron.endpoints e').2
          (SimpleGraph.Icosahedron.endpoints e').1 = f) := by
      unfold faceHitsEdge; simp only [Bool.or_eq_true, beq_iff_eq]
    change (if SimpleGraph.Icosahedron.labelTable (SimpleGraph.Icosahedron.endpoints e').1
        (SimpleGraph.Icosahedron.endpoints e').2 = f ∨
        SimpleGraph.Icosahedron.labelTable (SimpleGraph.Icosahedron.endpoints e').2
        (SimpleGraph.Icosahedron.endpoints e').1 = f then ψ e' else 0) = _
    by_cases h : faceHitsEdge f e' = true
    · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun x => h (hcond.mpr x))]
  have hchk : ∀ e e' : Fin 30,
      (icoEdgeFaceChain e).foldl (fun acc f => xor acc (faceHitsEdge f e')) false =
      xor (e == e') (xor ((hubPathMask (SimpleGraph.Icosahedron.endpoints e).1).contains e')
        ((hubPathMask (SimpleGraph.Icosahedron.endpoints e).2).contains e')) := by
    intro e1 e2
    have h := List.all_eq_true.mp (List.all_eq_true.mp icoEdgeFaceChain_check e1 (List.mem_finRange e1))
      e2 (List.mem_finRange e2)
    exact beq_iff_eq.mp h
  have hfun : icoDualIncidence ψ = fun f => ∑ e' : Fin 30, if faceHitsEdge f e' = true then ψ e' else 0 :=
    funext hinc_eq
  rw [hfun]
  have hcob : ψ e + icoCoboundary (icoHubPotential ψ) e =
      ψ e +
      (∑ e' : Fin 30, if (hubPathMask (SimpleGraph.Icosahedron.endpoints e).1).contains e' = true then ψ e' else 0) +
      (∑ e' : Fin 30, if (hubPathMask (SimpleGraph.Icosahedron.endpoints e).2).contains e' = true then ψ e' else 0) := by
    change ψ e + (icoHubPotential ψ (SimpleGraph.Icosahedron.endpoints e).1 +
      icoHubPotential ψ (SimpleGraph.Icosahedron.endpoints e).2) = _
    rw [hpot_eq, hpot_eq, add_assoc]
  rw [hcob]
  exact dualIncidence_chain_eq_abstract SimpleGraph.Icosahedron.endpoints faceHitsEdge hubPathMask
    icoEdgeFaceChain hchk ψ e

/-- **Icosahedral Dual-Cycle Hub-Separation Theorem (`G132_dual_cycle_separates_hubs`)**:
Every nonempty even edge set `ψ : Fin 30 → ZMod 2` in the 20-tile dual dodecahedron of `G132`
(in particular, every cycle of `T_6` tiles!) equals the coboundary of an explicit hub 2-partition
`S = icoHubPotential ψ : Fin 12 → ZMod 2` separating the 12 degree-15 hubs `{0..11}` into two
**nonempty** sides (`∃ h₀ h₁ : Fin 12, S h₀ = 0 ∧ S h₁ = 1`).
Consequently, no cycle of `T_6` tiles can bound a hub-avoiding disk inside `G132`. -/
theorem G132_dual_cycle_separates_hubs (ψ : Fin 30 → ZMod 2)
    (heven : ∀ f : Fin 20, icoDualIncidence ψ f = 0)
    (hne : ∃ e : Fin 30, ψ e ≠ 0) :
    (∀ e : Fin 30, ψ e = icoCoboundary (icoHubPotential ψ) e) ∧
    (∃ h₀ h₁ : Fin 12, icoHubPotential ψ h₀ = 0 ∧ icoHubPotential ψ h₁ = 1) := by
  have hcob : ∀ e : Fin 30, ψ e = icoCoboundary (icoHubPotential ψ) e := by
    intro e
    have hch := icoDualIncidence_chain_eq ψ e
    have hzero : ((icoEdgeFaceChain e).map (icoDualIncidence ψ)).sum = 0 := by
      have : ∀ l : List (Fin 20), (l.map (icoDualIncidence ψ)).sum = 0 := fun l => by
        induction l with
        | nil => rfl
        | cons hd tl ih => simp [heven hd, ih]
      exact this _
    rw [hzero] at hch
    have h2 : ∀ a b : ZMod 2, (0 : ZMod 2) = a + b → a = b := by intro a b; revert a b; decide
    exact h2 _ _ hch
  refine ⟨hcob, ?_⟩
  obtain ⟨e, he⟩ := hne
  rw [hcob e] at he
  let u := (SimpleGraph.Icosahedron.endpoints e).1
  let v := (SimpleGraph.Icosahedron.endpoints e).2
  have he' : icoHubPotential ψ u + icoHubPotential ψ v ≠ 0 := he
  have hne_uv : icoHubPotential ψ u ≠ icoHubPotential ψ v := by
    intro h; rw [h] at he'
    have : ∀ x : ZMod 2, x + x = 0 := fun x => by revert x; decide
    exact he' (this _)
  have h01 : ∀ x y : ZMod 2, x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
    intro x y; revert x y; decide
  rcases h01 _ _ hne_uv with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact ⟨u, v, h0, h1⟩
  · exact ⟨v, u, h0, h1⟩

/-! ### 4.2 Concrete Non-Vacuity Witness: `T_6 \ {6}` (`n = 11`, `r_in = 5`) -/

private def t6Del6Nbrs : Array (Array (Fin 11)) := #[
  #[1, 8, 10, 5],
  #[0, 2, 8],
  #[1, 3, 9, 6, 8],
  #[2, 4, 9],
  #[3, 5, 10, 7, 9],
  #[0, 10, 4],
  #[2, 9, 7, 8],
  #[4, 10, 6, 9],
  #[0, 1, 2, 6],
  #[2, 3, 4, 7, 6],
  #[0, 7, 4, 5]
]

private def t6Del6Faces : Array (Array (Fin 13)) := #[
  #[0, 2, 1, 3],
  #[2, 0, 4],
  #[4, 0, 5, 6, 7],
  #[5, 0, 8],
  #[8, 0, 9, 10, 11],
  #[0, 3, 9],
  #[7, 6, 12, 1],
  #[11, 10, 1, 12],
  #[1, 2, 4, 7],
  #[6, 5, 8, 11, 12],
  #[3, 1, 10, 9]
]

private def t6Del6FaceReps : Array (Fin 11 × Fin 11) := #[
  (0, 1), (10, 7), (0, 8), (0, 5), (1, 8), (2, 9), (2, 6),
  (2, 8), (3, 9), (4, 10), (4, 7), (4, 9), (6, 7)
]

private def t6Del6BfsParent : Array (Fin 11) := #[0, 0, 1, 2, 10, 0, 8, 10, 0, 2, 0]
private def t6Del6BfsDepth : Array ℕ := #[0, 1, 2, 3, 2, 1, 2, 2, 1, 3, 1]

private def t6Del6AdjBool (u v : Fin 11) : Bool :=
  (t6Del6Nbrs.getD u.val #[]).contains v

/-- The 11-vertex, 22-edge planar annulus graph `T_6 \ {6}` (`0..5` = outer 6-ring, `6..10` = orig `7..11`). -/
def T6Del6Graph : SimpleGraph (Fin 11) where
  Adj u v := t6Del6AdjBool u v = true
  symm := ⟨fun u v h => by revert u v h; decide +kernel⟩
  loopless := ⟨fun u h => by revert u h; decide +kernel⟩

instance : DecidableRel T6Del6Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (t6Del6AdjBool u v = true))

private def idxInArr11 (arr : Array (Fin 11)) (x : Fin 11) : ℕ :=
  let rec go (i : ℕ) : ℕ :=
    if h : i < arr.size then
      if arr[i] == x then i else go (i + 1)
    else 0
  go 0

private def t6Del6NextNbr (u v : Fin 11) : Fin 11 :=
  let arr := t6Del6Nbrs.getD u.val #[]
  let k := idxInArr11 arr v
  arr.getD ((k + 1) % arr.size) 0

private def t6Del6PrevNbr (u v : Fin 11) : Fin 11 :=
  let arr := t6Del6Nbrs.getD u.val #[]
  let k := idxInArr11 arr v
  arr.getD ((k + arr.size - 1) % arr.size) 0

private def t6Del6DartFace (u v : Fin 11) : Fin 13 :=
  let arr := t6Del6Nbrs.getD u.val #[]
  let farr := t6Del6Faces.getD u.val #[]
  farr.getD (idxInArr11 arr v) 0

private def t6Del6FaceStep (u v : Fin 11) : Fin 11 × Fin 11 :=
  (v, t6Del6NextNbr v u)

private def t6Del6FaceStepN : ℕ → Fin 11 × Fin 11 → Fin 11 × Fin 11
  | 0, p => p
  | k + 1, p => t6Del6FaceStepN k (t6Del6FaceStep p.1 p.2)

private def t6Del6NextNbrN : ℕ → Fin 11 → Fin 11 → Fin 11
  | 0, _, v => v
  | k + 1, u, v => t6Del6NextNbrN k u (t6Del6NextNbr u v)

private theorem t6Del6_rot_checks :
    (∀ u v : Fin 11, t6Del6AdjBool u v = true →
      t6Del6AdjBool u (t6Del6NextNbr u v) = true ∧
      t6Del6AdjBool u (t6Del6PrevNbr u v) = true ∧
      t6Del6PrevNbr u (t6Del6NextNbr u v) = v ∧
      t6Del6NextNbr u (t6Del6PrevNbr u v) = v ∧
      t6Del6DartFace v (t6Del6NextNbr v u) = t6Del6DartFace u v ∧
      (∃ k : Fin 6, t6Del6FaceStepN k.val (t6Del6FaceReps.getD (t6Del6DartFace u v).val (0, 1)) = (u, v)) ∧
      (∀ w : Fin 11, t6Del6AdjBool u w = true → ∃ k : Fin 5, t6Del6NextNbrN k.val u v = w)) ∧
    (∀ f : Fin 13,
      let r := t6Del6FaceReps.getD f.val (0, 1)
      t6Del6AdjBool r.1 r.2 = true ∧ t6Del6DartFace r.1 r.2 = f) ∧
    (∀ v : Fin 11, v ≠ 0 →
      t6Del6AdjBool v (t6Del6BfsParent.getD v.val 0) = true ∧
      t6Del6BfsDepth.getD (t6Del6BfsParent.getD v.val 0).val 0 < t6Del6BfsDepth.getD v.val 0) := by
  decide +kernel

private def rT6Del6Next : Equiv.Perm T6Del6Graph.Dart where
  toFun d := ⟨(d.fst, t6Del6NextNbr d.fst d.snd), (t6Del6_rot_checks.1 d.fst d.snd d.adj).1⟩
  invFun d := ⟨(d.fst, t6Del6PrevNbr d.fst d.snd), (t6Del6_rot_checks.1 d.fst d.snd d.adj).2.1⟩
  left_inv d := by
    apply Dart.ext; apply Prod.ext
    · rfl
    · exact (t6Del6_rot_checks.1 d.fst d.snd d.adj).2.2.1
  right_inv d := by
    apply Dart.ext; apply Prod.ext
    · rfl
    · exact (t6Del6_rot_checks.1 d.fst d.snd d.adj).2.2.2.1

private theorem rT6Del6Next_iter (k : ℕ) (d : T6Del6Graph.Dart) :
    ((rT6Del6Next^[k] d).fst, (rT6Del6Next^[k] d).snd) = (d.fst, t6Del6NextNbrN k d.fst d.snd) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (rT6Del6Next d)

/-- Explicit planar rotation system on `T_6 \ {6}` (`11` vertices, `22` edges, `13` faces). -/
def R_T6Del6 : RotationSystem T6Del6Graph where
  next := rT6Del6Next
  next_fst := fun _ => rfl
  cyclic := fun d e hfst => by
    have hadj_e : t6Del6AdjBool d.fst e.snd = true := by rw [hfst]; exact e.adj
    obtain ⟨k, hk⟩ := (t6Del6_rot_checks.1 d.fst d.snd d.adj).2.2.2.2.2.2 e.snd hadj_e
    refine ⟨k.val, ?_⟩
    apply Dart.ext; apply Prod.ext
    · have h1 := congrArg Prod.fst (rT6Del6Next_iter k.val d)
      exact h1.trans hfst
    · have h2 := congrArg Prod.snd (rT6Del6Next_iter k.val d)
      exact h2.trans hk

private theorem T6Del6_connected : T6Del6Graph.Connected := by
  have hreach : ∀ v : Fin 11, T6Del6Graph.Reachable v 0 := by
    intro v
    induction hd : t6Del6BfsDepth.getD v.val 0 using Nat.strong_induction_on generalizing v with
    | _ m ih =>
      by_cases hv : v = 0
      · rw [hv]
      · have hstep := t6Del6_rot_checks.2.2 v hv
        let p := t6Del6BfsParent.getD v.val 0
        have hp_lt : t6Del6BfsDepth.getD p.val 0 < m := by rw [← hd]; exact hstep.2
        exact (SimpleGraph.Adj.reachable hstep.1).trans (ih _ hp_lt p rfl)
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

private theorem R_T6Del6_faceNext_iter (k : ℕ) (d : T6Del6Graph.Dart) :
    ((R_T6Del6.faceNext^[k] d).fst, (R_T6Del6.faceNext^[k] d).snd) = t6Del6FaceStepN k (d.fst, d.snd) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (R_T6Del6.faceNext d)

private theorem R_T6Del6_face_inv (d e : T6Del6Graph.Dart) (h : R_T6Del6.FaceRelation d e) :
    t6Del6DartFace d.fst d.snd = t6Del6DartFace e.fst e.snd := by
  induction h with
  | refl => rfl
  | step d => exact ((t6Del6_rot_checks.1 d.fst d.snd d.adj).2.2.2.2.1).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def R_T6Del6_toFace : R_T6Del6.Face → Fin 13
  | .inl q => Quotient.lift (fun d : T6Del6Graph.Dart => t6Del6DartFace d.fst d.snd) R_T6Del6_face_inv q
  | .inr h => (h.property.false ⟨(0, 1), (t6Del6_rot_checks.2.1 0).1⟩).elim

private def R_T6Del6_faceEquiv : R_T6Del6.Face ≃ Fin 13 where
  toFun := R_T6Del6_toFace
  invFun f := R_T6Del6.faceOf ⟨t6Del6FaceReps.getD f.val (0, 1), (t6Del6_rot_checks.2.1 f).1⟩
  left_inv := by
    rintro (q | h)
    · induction q using Quotient.ind with
      | _ d =>
        change R_T6Del6.faceOf ⟨t6Del6FaceReps.getD (t6Del6DartFace d.fst d.snd).val (0, 1), _⟩ =
          R_T6Del6.faceOf d
        rw [R_T6Del6.face_of_eq_iff, R_T6Del6.face_relation_iff_iterate]
        obtain ⟨k, hk⟩ := (t6Del6_rot_checks.1 d.fst d.snd d.adj).2.2.2.2.2.1
        refine ⟨k.val, ?_⟩
        apply Dart.ext
        have hstep := R_T6Del6_faceNext_iter k.val
          ⟨t6Del6FaceReps.getD (t6Del6DartFace d.fst d.snd).val (0, 1),
           (t6Del6_rot_checks.2.1 (t6Del6DartFace d.fst d.snd)).1⟩
        exact hstep.trans hk
    · exact (h.property.false ⟨(0, 1), (t6Del6_rot_checks.2.1 0).1⟩).elim
  right_inv f := (t6Del6_rot_checks.2.1 f).2

private theorem T6Del6_card_edgeSet : Nat.card T6Del6Graph.edgeSet = 22 := by
  have h1 : T6Del6Graph.edgeFinset.card = 22 := by decide +kernel
  rw [← h1, ← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private theorem R_T6Del6_fills : R_T6Del6.Fills := by
  have hF : Nat.card R_T6Del6.Face = 13 := by
    rw [Nat.card_congr R_T6Del6_faceEquiv, Nat.card_fin]
  have heuler : 11 + Nat.card R_T6Del6.Face = Nat.card T6Del6Graph.edgeSet + 2 := by
    rw [hF, T6Del6_card_edgeSet]
  exact FourColor.Main.fills_of_euler_fin R_T6Del6 T6Del6_connected heuler

/-- The 11-vertex spherical map `T_6 \ {6}` (`13` faces: outer 6-ring `R_out`, inner 5-ring `R_in`,
and `11` triangular faces). -/
def T6Del6Map : SphericalMap 11 := ⟨T6Del6Graph, R_T6Del6, R_T6Del6_fills⟩

private def t6Del6_ρ_out (t : ℕ) : Fin 11 := ⟨t % 6, by omega⟩

private def t6Del6_ρ_in (t : ℕ) : Fin 11 :=
  (![10, 7, 6, 8, 0] : Fin 5 → Fin 11) ⟨t % 5, Nat.mod_lt t (by omega)⟩

private theorem t6Del6_ring_checks :
    (∀ t : Fin 6,
      t6Del6AdjBool (t6Del6_ρ_out t.val) (t6Del6_ρ_out (t.val + 1)) = true ∧
      t6Del6FaceStep (t6Del6_ρ_out t.val) (t6Del6_ρ_out (t.val + 1)) =
        (t6Del6_ρ_out (t.val + 1), t6Del6_ρ_out (t.val + 2))) ∧
    (∀ t : Fin 5,
      t6Del6AdjBool (t6Del6_ρ_in t.val) (t6Del6_ρ_in (t.val + 1)) = true ∧
      t6Del6FaceStep (t6Del6_ρ_in t.val) (t6Del6_ρ_in (t.val + 1)) =
        (t6Del6_ρ_in (t.val + 1), t6Del6_ρ_in (t.val + 2))) := by
  decide +kernel

private theorem t6Del6_R_out : RingFace T6Del6Map 6 t6Del6_ρ_out where
  pos := by omega
  per := fun t => by unfold t6Del6_ρ_out; simp [Nat.add_mod_right]
  adj := fun t => by
    have h := (t6Del6_ring_checks.1 ⟨t % 6, Nat.mod_lt t (by omega)⟩).1
    have h1 : t6Del6_ρ_out (t % 6) = t6Del6_ρ_out t := by unfold t6Del6_ρ_out; simp
    have h2 : t6Del6_ρ_out (t % 6 + 1) = t6Del6_ρ_out (t + 1) := by
      unfold t6Del6_ρ_out; simp [Nat.add_mod]
    rwa [h1, h2] at h
  step := fun t => by
    apply Dart.ext
    have h := (t6Del6_ring_checks.1 ⟨t % 6, Nat.mod_lt t (by omega)⟩).2
    have h1 : t6Del6_ρ_out (t % 6) = t6Del6_ρ_out t := by unfold t6Del6_ρ_out; simp
    have h2 : t6Del6_ρ_out (t % 6 + 1) = t6Del6_ρ_out (t + 1) := by
      unfold t6Del6_ρ_out; simp [Nat.add_mod]
    have h3 : t6Del6_ρ_out (t % 6 + 2) = t6Del6_ρ_out (t + 2) := by
      unfold t6Del6_ρ_out; simp [Nat.add_mod]
    rw [h1, h2, h3] at h
    exact h
  inj := fun s t hs ht hst => by
    unfold t6Del6_ρ_out at hst
    have hv := congrArg Fin.val hst
    dsimp only at hv
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at hv

private theorem t6Del6_R_in : RingFace T6Del6Map 5 t6Del6_ρ_in where
  pos := by omega
  per := fun t => by unfold t6Del6_ρ_in; simp [Nat.add_mod_right]
  adj := fun t => by
    have h := (t6Del6_ring_checks.2 ⟨t % 5, Nat.mod_lt t (by omega)⟩).1
    have h1 : t6Del6_ρ_in (t % 5) = t6Del6_ρ_in t := by unfold t6Del6_ρ_in; simp
    have h2 : t6Del6_ρ_in (t % 5 + 1) = t6Del6_ρ_in (t + 1) := by
      unfold t6Del6_ρ_in; simp [Nat.add_mod]
    rwa [h1, h2] at h
  step := fun t => by
    apply Dart.ext
    have h := (t6Del6_ring_checks.2 ⟨t % 5, Nat.mod_lt t (by omega)⟩).2
    have h1 : t6Del6_ρ_in (t % 5) = t6Del6_ρ_in t := by unfold t6Del6_ρ_in; simp
    have h2 : t6Del6_ρ_in (t % 5 + 1) = t6Del6_ρ_in (t + 1) := by
      unfold t6Del6_ρ_in; simp [Nat.add_mod]
    have h3 : t6Del6_ρ_in (t % 5 + 2) = t6Del6_ρ_in (t + 2) := by
      unfold t6Del6_ρ_in; simp [Nat.add_mod]
    rw [h1, h2, h3] at h
    exact h
  inj := fun s t hs ht hst => by
    have hfin : ∀ a b : Fin 5, t6Del6_ρ_in a.val = t6Del6_ρ_in b.val → a = b := by decide +kernel
    exact congrArg Fin.val (hfin ⟨s, hs⟩ ⟨t, ht⟩ hst)

private def t6Del6_toAnn : TileTree.Vert 1 → Fin 11
  | .inl i => ⟨i.val, by omega⟩
  | .inr (_, j) => if j.val = 0 then 0 else ⟨5 + j.val, by omega⟩

private def t6Del6_fromAnn (v : Fin 11) : TileTree.Vert 1 :=
  if hv : v.val < 6 then .inl ⟨v.val, hv⟩ else .inr (0, ⟨v.val - 5, by omega⟩)

private def t6Del6_from12 (x : Fin 12) : TileTree.Vert 1 :=
  if hx : x.val < 6 then .inl ⟨x.val, hx⟩ else .inr (0, ⟨x.val - 6, by omega⟩)

private theorem t6Del6_from12_surj (u : TileTree.Vert 1) : ∃ x : Fin 12, t6Del6_from12 x = u := by
  rcases u with i | ⟨t, j⟩
  · refine ⟨⟨i.val, by omega⟩, ?_⟩
    unfold t6Del6_from12; rw [dite_eq_left i.isLt]
  · have ht : t = 0 := Fin.ext (by omega); subst ht
    refine ⟨⟨6 + j.val, by omega⟩, ?_⟩
    unfold t6Del6_from12
    rw [dite_eq_right (by dsimp only; omega)]
    congr 1; apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only; omega

private theorem t6Del6_from12_ne_zero (x : Fin 12) (h : t6Del6_from12 x ≠ .inr (0, 0)) : x ≠ 6 := by
  intro hx; subst hx; apply h; unfold t6Del6_from12; simp

private theorem t6Del6_fromAnn_ne_zero (u : Fin 11) : t6Del6_fromAnn u ≠ .inr (0, 0) := by
  unfold t6Del6_fromAnn
  split_ifs with hu
  · intro h; cases h
  · intro h
    have h2 := congrArg (fun p : Fin 1 × Fin 6 => p.2.val) (Sum.inr.inj h)
    dsimp only at h2; omega

private theorem t6Del6_edge_bridge12 :
    (∀ x y : Fin 12,
      TileTree.adjBool TileTree.base (t6Del6_from12 x) (t6Del6_from12 y) = true →
      x ≠ 6 → y ≠ 6 →
      t6Del6AdjBool (t6Del6_toAnn (t6Del6_from12 x)) (t6Del6_toAnn (t6Del6_from12 y)) = true) ∧
    (∀ u v : Fin 11,
      t6Del6AdjBool u v = true →
      TileTree.adjBool TileTree.base (t6Del6_fromAnn u) (t6Del6_fromAnn v) = true) ∧
    (∀ x : Fin 12,
      TileTree.adjBool TileTree.base (.inr (0, 0)) (t6Del6_from12 x) = true →
      ∃ i : Fin 5, t6Del6_toAnn (t6Del6_from12 x) = t6Del6_ρ_in i.val) := by
  decide +kernel

/-- **Concrete Non-Vacuity Witness (`t6Del6Annulus`)**:
Deleting interior vertex `6` (`(0, 0)`) from a single `T_6` tile yields an explicit `11`-vertex
planar annulus (`T6Del6Map`) between outer 6-ring `0-1-2-3-4-5` and inner 5-ring `11-8-7-9-0`
(`t6Del6_ρ_in`), with `S0_patch` equal to exact 4-colourability of the deleted 5-wheel center `6`. -/
def t6Del6Annulus : TileTreeSubpatchAnnulus 1 11 5 TileTree.base where
  I := {(0, 0)}
  hits_every_tile := fun t => ⟨0, by have : t = 0 := Fin.ext (by omega); subst this; simp⟩
  M_ann := T6Del6Map
  H := T6Del6Graph
  H_le := le_rfl
  ρ_out := t6Del6_ρ_out
  ρ_in := t6Del6_ρ_in
  R_out := t6Del6_R_out
  R_in := t6Del6_R_in
  rings_distinct := by
    intro h
    have hf : t6Del6DartFace (t6Del6_ρ_out 0) (t6Del6_ρ_out 1) =
        t6Del6DartFace (t6Del6_ρ_in 0) (t6Del6_ρ_in 1) :=
      congrArg R_T6Del6_toFace h
    have hne : t6Del6DartFace (t6Del6_ρ_out 0) (t6Del6_ρ_out 1) ≠
        t6Del6DartFace (t6Del6_ρ_in 0) (t6Del6_ρ_in 1) := by decide +kernel
    exact hne hf
  toAnn := t6Del6_toAnn
  toAnn_out := fun j => by
    unfold t6Del6_toAnn t6Del6_ρ_out
    apply Fin.ext; dsimp only; exact (Nat.mod_eq_of_lt j.isLt).symm
  pullback_ann_edges := fun u v huv hu hv => by
    obtain ⟨x, rfl⟩ := t6Del6_from12_surj u
    obtain ⟨y, rfl⟩ := t6Del6_from12_surj v
    exact t6Del6_edge_bridge12.1 x y huv
      (t6Del6_from12_ne_zero x (hu (0, 0) (by simp)))
      (t6Del6_from12_ne_zero y (hv (0, 0) (by simp)))
  pushforward_witness := fun cT hcT => by
    refine ⟨fun v => cT (t6Del6_fromAnn v), ?_, ?_⟩
    · intro u v huv
      exact hcT _ _ (t6Del6_edge_bridge12.2.1 u v huv)
        (fun p hp => by simp at hp; subst hp; exact t6Del6_fromAnn_ne_zero u)
        (fun p hp => by simp at hp; subst hp; exact t6Del6_fromAnn_ne_zero v)
    · intro j
      dsimp only
      have hfrom : t6Del6_fromAnn (t6Del6_ρ_out j.val) = .inl j := by
        unfold t6Del6_fromAnn t6Del6_ρ_out
        rw [dite_eq_left (Nat.mod_lt j.val (by omega))]
        congr 1; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt j.isLt
      rw [hfrom]
  S0_patch := fun κ => ∃ col : Fin 4, ∀ i : Fin 5, col ≠ κ i
  paste_sound := fun κ ⟨col, hcol⟩ cH hcH hmatch => by
    let cT : TileTree.Vert 1 → Fin 4
      | .inl i => cH ⟨i.val, by omega⟩
      | .inr (_, j) => if j.val = 0 then col else cH ⟨5 + j.val, by omega⟩
    have hcT_non0 : ∀ u : TileTree.Vert 1, u ≠ .inr (0, 0) → cT u = cH (t6Del6_toAnn u) := by
      intro u hu
      rcases u with i | ⟨t, j⟩
      · rfl
      · have ht : t = 0 := Fin.ext (by omega); subst ht
        have hj0 : j.val ≠ 0 := fun h => hu (congrArg Sum.inr (Prod.ext rfl (Fin.ext h)))
        dsimp only [cT, t6Del6_toAnn]
        rw [ite_eq_right hj0, ite_eq_right hj0]
    refine ⟨cT, ?_, ?_⟩
    · intro u v huv
      by_cases hu : u = .inr (0, 0)
      · subst hu
        have hv : v ≠ .inr (0, 0) := fun h => by
          subst h; exact (TileTree.graph TileTree.base).loopless.irrefl _ huv
        obtain ⟨y, rfl⟩ := t6Del6_from12_surj v
        obtain ⟨i, hi⟩ := t6Del6_edge_bridge12.2.2 y huv
        rw [hcT_non0 _ hv, hi, hmatch i]
        exact hcol i
      · by_cases hv : v = .inr (0, 0)
        · subst hv
          obtain ⟨x, rfl⟩ := t6Del6_from12_surj u
          obtain ⟨i, hi⟩ := t6Del6_edge_bridge12.2.2 x ((TileTree.graph TileTree.base).symm.symm _ _ huv)
          rw [hcT_non0 _ hu, hi, hmatch i]
          exact (hcol i).symm
        · obtain ⟨x, rfl⟩ := t6Del6_from12_surj u
          obtain ⟨y, rfl⟩ := t6Del6_from12_surj v
          rw [hcT_non0 _ hu, hcT_non0 _ hv]
          exact hcH _ _ (t6Del6_edge_bridge12.1 x y huv (t6Del6_from12_ne_zero x hu) (t6Del6_from12_ne_zero y hv))
    · intro i
      dsimp only [cT]
      congr 1; unfold t6Del6_ρ_out; apply Fin.ext; dsimp only; exact (Nat.mod_eq_of_lt i.isLt).symm
  ring_in_edges := fun t => t6Del6_R_in.adj t

/-- **Concrete End-to-End Instantiation on `T_6 \ {6}` (`ℤ`, `ℚ`, `ℝ`)**:
Pushing `gTree TileTree.base` (`= g6`) inward across the explicit `11`-vertex annulus `T_6 \ {6}`
proves unconditionally that the `1`-vertex 5-wheel inside `T_6 ⊂ G132` admits no Zero-Kempe Farkas
certificate over any strictly ordered commutative ring `R` (`ℤ`, `ℚ`, `ℝ`). -/
theorem t6Del6_subpatch_no_zero_kempe_farkas
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ ∃ w : (Fin 5 → Fin 4) → R,
      (∀ κ, ¬ ProperRingColoring 5 4 κ → w κ = 0) ∧
      (∀ π : NCPartition 5, π.Proper →
        ∑ κ : Fin 5 → Fin 4, w κ * (ncBasisVec π κ : R) = 0) ∧
      (∀ κ : Fin 5 → Fin 4, ProperRingColoring 5 4 κ → ¬ t6Del6Annulus.S0_patch κ → 0 < w κ) :=
  (tileTree_subpatch_no_zero_kempe_farkas t6Del6Annulus (R := R)).2.2.2.2

/-! ## 5. Exact Degree/Ring-Size & Non-Embedding Clarifications (Gap #3) -/

/-- Exact interior degree of `T_6`: all `6` interior vertices `{6..11}` have degree `5`
(so `T_6` is a `[5^6]` tile on a `6`-ring, distinct from RSST `cf_2`, which is `[6, 5^6]` on an `8`-ring). -/
theorem T6Graph_interior_deg5 (v : Fin 12) (hv : 6 ≤ v.val) : T6Graph.degree v = 5 := by
  revert v hv; decide +kernel

/-- Exact degree dichotomy of `G132`: every vertex has degree `5` (`12..131`) or `15` (`0..11`). -/
theorem G132_degree_dichotomy (v : Fin 132) : G132.degree v = 5 ∨ G132.degree v = 15 := by
  by_cases hv : v.val < 12
  · exact Or.inr (G132_hub_degree v hv)
  · exact Or.inl (G132_tile_degree v (by omega))

/-- Maximum vertex degree of `G132` is `15`. -/
theorem G132_max_degree_15 (v : Fin 132) : G132.degree v ≤ 15 := by
  rcases G132_degree_dichotomy v with h5 | h15 <;> omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **Exact Boundary-Hub Degree of `deg14Tree` (`17`, NOT `14`!)**:
`TileTree.deg14Tree` (`K = 5` `T_6` tiles glued at bridge `0`) has a 14-vertex outer ring and 30
interior degree-5 vertices, while its boundary vertex `.inl 0` has degree **`17`** (`15` interior
spokes across the 5 tiles plus `2` ring edges). -/
theorem deg14Tree_boundary_hub0_degree :
    (TileTree.graph TileTree.deg14Tree).degree (.inl 0) = 17 := by
  decide +kernel

/-- **Non-Embedding of `deg14Tree` in `G132` (Gap #3 Clarification)**:
Because `.inl 0` has degree `17` in `deg14Tree` while every vertex of `G132` has degree `≤ 15`,
`deg14Tree` does **not** embed as a simple subgraph of `G132`. The true degree-`≤ 14` obstruction
is `G132` itself (`deg ∈ {5, 15}`, avoiding all vertices of degree `6..14`), paired with
`tileTree_subpatch_no_zero_kempe_farkas` and `G132_dual_cycle_separates_hubs`. -/
theorem deg14Tree_not_embed_in_G132 :
    ¬ ∃ f : TileTree.Vert 5 ↪ Fin 132,
      ∀ u v : TileTree.Vert 5, (TileTree.graph TileTree.deg14Tree).Adj u v → G132.Adj (f u) (f v) := by
  classical
  rintro ⟨f, hf⟩
  have hle : (TileTree.graph TileTree.deg14Tree).degree (.inl 0) ≤ G132.degree (f (.inl 0)) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn f ?_ (fun x _ y _ hxy => f.injective hxy)
    intro w hw
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hf (.inl 0) w hw
  have h17 : (TileTree.graph TileTree.deg14Tree).degree (.inl 0) = 17 := by
    convert deg14Tree_boundary_hub0_degree
  have h15 : G132.degree (f (.inl 0)) ≤ 15 := G132_max_degree_15 (f (.inl 0))
  omega

end FourColor.ZeroKempe.G132ZeroKempeBridge
