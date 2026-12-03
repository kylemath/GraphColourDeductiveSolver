import PlanarSpanFarkas
import TwoConeFarkas

/-!
# Goal2SymbolicFamilies: 6-Term Catalan Chromatic Syzygy & 1-Anchor 5-Matching Proofs (`cf_0`, `cf_1`, `cf_23`)

Connects directly to `FourColor/PlanarSpanFarkas.lean` and `FourColor/TwoConeFarkas.lean`
(`SphericalMap`, `RingFace`, `ExtendsPatch`, `exists_coloring_in_S0_of_farkas_cert`,
`exteriorCountVec_eq_planarSpan_mul`, and `exteriorCountVec_eq_sum_kempeCubes`) to prove:

1. **`six_ring_six_term_catalan_syzygy`**: The exact minimal support-6 chromatic nullspace
   identity on $C_6$ completing $\ker(P_6^\top)$ from dimension `15` (support $\le 5$) to `16`:
   $$X_E(0,1,0,1,0,1) - X_E(0,1,0,1,0,2) - X_E(0,1,0,1,2,1)
     + X_E(0,1,0,2,3,1) + X_E(0,1,2,1,2,3) - X_E(0,1,2,3,2,1) = 0.$$
2. **`one_anchor_chromatic_reducible`**: Master soundness bridge combining an integer chromatic
   nullspace vector $u \in \ker(P_r^\top)$ (`u(κ) > 0` for every non-extendable canonical colouring
   except a single $S_4$-anchor orbit $\mathrm{canon}(\kappa_*)$) with a single-cone ($\theta = 1$)
   Catalan matching check at $\kappa_*$.
3. **`cf0_reducible_one_anchor`**, **`cf1_reducible_one_anchor`**, and
   **`cf23_reducible_one_anchor`**: End-to-end kernel-verified (`by decide +kernel`, `0 native_decide`,
   `0 sorry`) 1-anchor 5-matching ($C_3 = 5$) reducibility proofs for RSST `cf_0` ($r = 6$),
   `cf_1` ($r = 7$), and `cf_23` ($r = 8$).
-/

namespace Goal2SymbolicFamilies

open SimpleGraph SimpleGraph.SphericalMap FourColor.PlanarSpanFarkas FourColor.TwoConeFarkas
open scoped BigOperators

/-! ## 1. Exact 6-Term Catalan Chromatic Syzygy on $C_6$ (`support = 6`) -/

/-- Support-6 integer vector in $\ker(P_6^\top)$ completing the 15-dimensional subspace of
support-$\le 5$ skein relations to all 16 dimensions of $\ker(P_6^\top)$. -/
def sixRingCatalanSyzygyU : List ℤ :=
  [1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0]

/-- Executable checker verifying $P_r^\top u = 0$ on every proper non-crossing partition of $C_r$. -/
def checkNullspaceCert (r : ℕ) (u : List ℤ) : Bool :=
  let cols := genCanonRingCols4 r
  let reps := genProperNCReps r
  let pairs := cols.zip u
  Nat.beq u.length cols.length &&
  (reps.all fun rep =>
    (((pairs.map fun (c, ui) => if repCompatCol r rep c then ui else 0).sum) == (0 : ℤ)))

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem sixRingCatalanSyzygy_null_ok :
    checkNullspaceCert 6 sixRingCatalanSyzygyU = true := by
  decide +kernel

private theorem six_ring_syzygy_of_rep_ok :
    (genProperNCReps 6).all (fun rep =>
      ((if repCompatCol 6 rep [0, 1, 0, 1, 0, 1] then (1 : ℤ) else 0) -
       (if repCompatCol 6 rep [0, 1, 0, 1, 0, 2] then (1 : ℤ) else 0) -
       (if repCompatCol 6 rep [0, 1, 0, 1, 2, 1] then (1 : ℤ) else 0) +
       (if repCompatCol 6 rep [0, 1, 0, 2, 3, 1] then (1 : ℤ) else 0) +
       (if repCompatCol 6 rep [0, 1, 2, 1, 2, 3] then (1 : ℤ) else 0) -
       (if repCompatCol 6 rep [0, 1, 2, 3, 2, 1] then (1 : ℤ) else 0)) == 0) = true := by
  decide +kernel

private theorem getD_eq_getElem_g2 {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

private theorem ncBasisVec_eq_ite_repCompatCol6 (π : NCPartition 6) (κ : Fin 6 → Fin 4) :
    ncBasisVec π κ =
      if repCompatCol 6 (List.ofFn fun i : Fin 6 => (π.rep i).val) (List.ofFn κ) then 1 else 0 := by
  have hiff :
      (∀ i : Fin 6, κ i = κ (π.rep i)) ↔
        repCompatCol 6 (List.ofFn fun i : Fin 6 => (π.rep i).val) (List.ofFn κ) = true := by
    unfold repCompatCol
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro hall i hi
      have hrep : (List.ofFn fun j : Fin 6 => (π.rep j).val).getD i 0 = (π.rep ⟨i, hi⟩).val := by
        rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]
      have hk1 : (List.ofFn κ).getD i 0 = κ ⟨i, hi⟩ := by
        rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]
      have hk2 : (List.ofFn κ).getD (π.rep ⟨i, hi⟩).val 0 = κ (π.rep ⟨i, hi⟩) := by
        rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact (π.rep ⟨i, hi⟩).isLt),
            List.getElem_ofFn]
      rw [hrep, hk1, hk2]
      exact hall ⟨i, hi⟩
    · intro hall i
      have h1 := hall i.val i.isLt
      have hrep : (List.ofFn fun j : Fin 6 => (π.rep j).val).getD i.val 0 = (π.rep i).val := by
        rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
      have hk1 : (List.ofFn κ).getD i.val 0 = κ i := by
        rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
      have hk2 : (List.ofFn κ).getD (π.rep i).val 0 = κ (π.rep i) := by
        rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact (π.rep i).isLt),
            List.getElem_ofFn]
      rw [hrep, hk1, hk2] at h1
      exact h1
  unfold ncBasisVec
  cases hb : repCompatCol 6 (List.ofFn fun i : Fin 6 => (π.rep i).val) (List.ofFn κ) with
  | true =>
    have ht : ∀ i : Fin 6, κ i = κ (π.rep i) := hiff.mpr hb
    rw [ite_eq_left ht]
    rfl
  | false =>
    have hf : ¬ ∀ i : Fin 6, κ i = κ (π.rep i) := fun h => by
      have := hiff.mp h; rw [hb] at this; cases this
    rw [ite_eq_right hf]
    rfl

/-- **Exact 6-Term Catalan Chromatic Syzygy on $C_6$ (`six_ring_six_term_catalan_syzygy`)**:
For every planar exterior `M : SphericalMap n` around a 6-ring face `R : RingFace M 6 ρ`,
the exterior 4-colouring count vector $X_E$ satisfies the support-6 identity encoding the
non-planarity of $K_{3,3}$ on $C_6$. -/
theorem six_ring_six_term_catalan_syzygy {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 6 ρ) :
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 ![0, 1, 0, 1, 0, 1] -
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 ![0, 1, 0, 1, 0, 2] -
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 ![0, 1, 0, 1, 2, 1] +
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 ![0, 1, 0, 2, 3, 1] +
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 ![0, 1, 2, 1, 2, 3] -
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 ![0, 1, 2, 3, 2, 1] = 0 := by
  let k0 : Fin 6 → Fin 4 := ![0, 1, 0, 1, 0, 1]
  let k1 : Fin 6 → Fin 4 := ![0, 1, 0, 1, 0, 2]
  let k2 : Fin 6 → Fin 4 := ![0, 1, 0, 1, 2, 1]
  let k3 : Fin 6 → Fin 4 := ![0, 1, 0, 2, 3, 1]
  let k4 : Fin 6 → Fin 4 := ![0, 1, 2, 1, 2, 3]
  let k5 : Fin 6 → Fin 4 := ![0, 1, 2, 3, 2, 1]
  obtain ⟨y, hy⟩ := exteriorCountVec_eq_planarSpan_mul (q := 4) M R M.graph le_rfl
  change exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 k0 -
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 k1 -
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 k2 +
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 k3 +
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 k4 -
    exteriorCountVec M.graph (fun i : Fin 6 => ρ i.val) 4 k5 = 0
  rw [hy k0, hy k1, hy k2, hy k3, hy k4, hy k5]
  have hcomb :
      (∑ π : NCPartition 6, y π * ncBasisVec π k0) -
      (∑ π : NCPartition 6, y π * ncBasisVec π k1) -
      (∑ π : NCPartition 6, y π * ncBasisVec π k2) +
      (∑ π : NCPartition 6, y π * ncBasisVec π k3) +
      (∑ π : NCPartition 6, y π * ncBasisVec π k4) -
      (∑ π : NCPartition 6, y π * ncBasisVec π k5) =
      ∑ π : NCPartition 6, y π * (
        ncBasisVec π k0 - ncBasisVec π k1 - ncBasisVec π k2 +
        ncBasisVec π k3 + ncBasisVec π k4 - ncBasisVec π k5) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    ring
  rw [hcomb]
  refine Finset.sum_eq_zero fun π _ => ?_
  by_cases hπ : π.Proper
  · have hmem := ofFn_rep_mem_genProperNCReps π hπ
    have h0 := List.all_eq_true.mp six_ring_syzygy_of_rep_ok _ hmem
    rw [beq_iff_eq] at h0
    have hl0 : List.ofFn k0 = [0, 1, 0, 1, 0, 1] := by decide
    have hl1 : List.ofFn k1 = [0, 1, 0, 1, 0, 2] := by decide
    have hl2 : List.ofFn k2 = [0, 1, 0, 1, 2, 1] := by decide
    have hl3 : List.ofFn k3 = [0, 1, 0, 2, 3, 1] := by decide
    have hl4 : List.ofFn k4 = [0, 1, 2, 1, 2, 3] := by decide
    have hl5 : List.ofFn k5 = [0, 1, 2, 3, 2, 1] := by decide
    rw [ncBasisVec_eq_ite_repCompatCol6 π k0, ncBasisVec_eq_ite_repCompatCol6 π k1,
        ncBasisVec_eq_ite_repCompatCol6 π k2, ncBasisVec_eq_ite_repCompatCol6 π k3,
        ncBasisVec_eq_ite_repCompatCol6 π k4, ncBasisVec_eq_ite_repCompatCol6 π k5,
        hl0, hl1, hl2, hl3, hl4, hl5, h0, mul_zero]
  · have hp0 : ProperRingColoring 6 4 k0 := by intro i; fin_cases i <;> decide
    have hp1 : ProperRingColoring 6 4 k1 := by intro i; fin_cases i <;> decide
    have hp2 : ProperRingColoring 6 4 k2 := by intro i; fin_cases i <;> decide
    have hp3 : ProperRingColoring 6 4 k3 := by intro i; fin_cases i <;> decide
    have hp4 : ProperRingColoring 6 4 k4 := by intro i; fin_cases i <;> decide
    have hp5 : ProperRingColoring 6 4 k5 := by intro i; fin_cases i <;> decide
    rw [ncBasisVec_eq_zero_of_not_proper hp0 hπ,
        ncBasisVec_eq_zero_of_not_proper hp1 hπ,
        ncBasisVec_eq_zero_of_not_proper hp2 hπ,
        ncBasisVec_eq_zero_of_not_proper hp3 hπ,
        ncBasisVec_eq_zero_of_not_proper hp4 hπ,
        ncBasisVec_eq_zero_of_not_proper hp5 hπ]
    simp

/-! ## 2. $S_3$ Anchor Canonicalization & Executable 1-Anchor Certificate Checker -/

/-- The 6 colour permutations of `Fin 4` fixing `0` (`S_3` on `{1, 2, 3}`). -/
def s3PermFun (idx : Fin 6) (x : Fin 4) : Fin 4 :=
  match idx.val, x.val with
  | 0, _ => x
  | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 2 | 1, _ => 0
  | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 3 | 2, _ => 0
  | 3, 1 => 3 | 3, 2 => 1 | 3, 3 => 2 | 3, _ => 0
  | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 1 | 4, _ => 0
  | _, 1 => 3 | _, 2 => 2 | _, 3 => 1 | _, _ => 0

def s3PermInvFun (idx : Fin 6) (x : Fin 4) : Fin 4 :=
  match idx.val with
  | 3 => s3PermFun ⟨4, by decide⟩ x
  | 4 => s3PermFun ⟨3, by decide⟩ x
  | _ => s3PermFun idx x

def s3Perm (idx : Fin 6) : Equiv.Perm (Fin 4) where
  toFun := s3PermFun idx
  invFun := s3PermInvFun idx
  left_inv := fun x => by revert idx x; decide
  right_inv := fun x => by revert idx x; decide

/-- Executable 1-Anchor Chromatic Nullspace + Single-Cone ($\theta = 1$) Catalan Matching Checker:
1. Checks `u.length = (genCanonRingCols4 r).length`, `anchorV4.length = r`, and `anchorV4[0] = 0`,
2. Checks $P_r^\top u = 0$ on every proper non-crossing partition of $C_r$,
3. Checks every canonical colouring $c$ either extends into `(ra, ia)`, equals the single anchor
   `anchorV4.map (s3PermFun pIdx)`, or has strictly positive weight `u(c) > 0`,
4. Checks every planar Catalan matching at the $\theta = 1$ transitions of `anchorV4` has at least
   one corner extending directly into `(ra, ia)`. -/
def checkOneAnchorChromaticCert (r m : ℕ) (ra ia : List (List ℕ))
    (anchorV4 : List (Fin 4)) (pIdx : Fin 6) (u : List ℤ) : Bool :=
  let cols := genCanonRingCols4 r
  let reps := genProperNCReps r
  let pairs := cols.zip u
  let anchorCan := anchorV4.map (s3PermFun pIdx)
  let T := listTransitions r 1 anchorV4
  let matchings := (precomputeMatchings (r / 2)).getD (T.length / 2) []
  Nat.beq u.length cols.length &&
  Nat.beq anchorV4.length r &&
  (anchorV4.getD 0 1 == 0) &&
  (reps.all fun rep =>
    (((pairs.map fun (c, ui) => if repCompatCol r rep c then ui else 0).sum) == (0 : ℤ))) &&
  (pairs.all fun (c, ui) =>
    extendsPatchList m ra ia c || (c == anchorCan) || decide ((0 : ℤ) < ui)) &&
  (matchings.all fun (lab, K) =>
    (List.range (2 ^ K)).any fun s =>
      extendsPatchList m ra ia (listCubeCorner r 1 anchorV4 T lab s))

/-! ## 3. Master Soundness Bridge: `one_anchor_chromatic_reducible` -/

section SoundnessBridge

private theorem mem_zip_fst_g2 {α β : Type*} {xs : List α} {ys : List β} {p : α × β}
    (hp : p ∈ xs.zip ys) : p.1 ∈ xs :=
  (List.of_mem_zip hp).1

private theorem list_sum_pos_of_nonneg_of_mem_g2 {α : Type*} {xs : List α} (f : α → ℤ)
    (hnonneg : ∀ x ∈ xs, 0 ≤ f x) {x₀ : α} (hx₀ : x₀ ∈ xs) (hpos : 0 < f x₀) :
    0 < (xs.map f).sum := by
  induction xs with
  | nil => cases hx₀
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hrest
    · have hrest_nn : 0 ≤ (tl.map f).sum :=
        List.sum_nonneg (by
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          exact hnonneg z (List.mem_cons_of_mem _ hz))
      omega
    · have ha_nn : 0 ≤ f hd := hnonneg hd List.mem_cons_self
      have hrest_pos : 0 < (tl.map f).sum :=
        ih (fun z hz => hnonneg z (List.mem_cons_of_mem _ hz)) hrest
      omega

/-- **MASTER 1-ANCHOR CHROMATIC REDUCIBILITY THEOREM**:
Whenever `checkOneAnchorChromaticCert r m ra ia anchorV4 pIdx u = true` (`2 ≤ r`), every
4-colourable planar exterior `M : SphericalMap n` around an `r`-ring face `R : RingFace M r ρ`
admits a proper 4-colouring extending into the patch `(ra, ia)`. -/
theorem one_anchor_chromatic_reducible {n r m : ℕ} (hr : 2 ≤ r)
    {ra ia : List (List ℕ)} {anchorV4 : List (Fin 4)} {pIdx : Fin 6} {u : List ℤ}
    (hcert : checkOneAnchorChromaticCert r m ra ia anchorV4 pIdx u = true)
    (M : SphericalMap n) {ρ : ℕ → Fin n} (R : RingFace M r ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ x y, M.Adj x y → c x ≠ c y) :
    ∃ c : Fin n → Fin 4,
      (∀ x y, M.Adj x y → c x ≠ c y) ∧
      ExtendsPatch r m ra ia (fun i : Fin r => c (ρ i.val)) := by
  let cols := genCanonRingCols4 r
  let reps := genProperNCReps r
  let pairs := cols.zip u
  let π₀ : Equiv.Perm (Fin 4) := s3Perm pIdx
  let anchorCan := anchorV4.map (s3PermFun pIdx)
  unfold checkOneAnchorChromaticCert at hcert
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨⟨hlen_eq, hanc_len_eq⟩, hanc0_eq⟩, hnull_list⟩, hpos_list⟩, hswap_list⟩ := hcert
  have hlen_u : u.length = cols.length := Nat.eq_of_beq_eq_true hlen_eq
  have hanc_len : anchorV4.length = r := Nat.eq_of_beq_eq_true hanc_len_eq
  let κStar : Fin r → Fin 4 := fun i => anchorV4.getD i.val 0
  have hofFn_anc : List.ofFn κStar = anchorV4 := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hanc_len]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      exact getD_eq_getElem_g2 anchorV4 0 hi2
  have hofFn_can : List.ofFn (fun i : Fin r => π₀ (κStar i)) = anchorCan := by
    change List.ofFn (fun i : Fin r => s3PermFun pIdx (κStar i)) = anchorV4.map (s3PermFun pIdx)
    rw [← hofFn_anc, List.map_ofFn]
    rfl
  have hanc0 : κStar ⟨0, R.pos⟩ = 0 := by
    have h0lt : 0 < anchorV4.length := by omega
    have h1 := getD_eq_getElem_g2 anchorV4 0 h0lt
    have h2 := getD_eq_getElem_g2 anchorV4 1 h0lt
    dsimp only [κStar]
    rw [h1, ← h2]
    exact hanc0_eq
  let S1 : (Fin r → Fin 4) → Prop := fun κ =>
    ExtendsPatch r m ra ia κ ∨ ∃ τ : Equiv.Perm (Fin 4), ∀ i : Fin r, τ (κ i) = κStar i
  let w := symFarkasWeight (r := r) pairs
  have hex_S1 : ∃ c₁ : Fin n → Fin 4,
      (∀ x y, M.Adj x y → c₁ x ≠ c₁ y) ∧ S1 (fun i : Fin r => c₁ (ρ i.val)) := by
    apply exists_coloring_in_S0_of_farkas_cert M R S1 w
    · -- 1) `hw_supp`: `w κ = 0` when `κ` is not a proper ring colouring
      intro κ hnot
      unfold w symFarkasWeight
      apply Finset.sum_eq_zero
      intro σ _
      suffices hall0 : ∀ p ∈ pairs,
          (if List.ofFn (fun i : Fin r => σ (κ i)) = p.1 then p.2 else (0 : ℤ)) = 0 by
        have hsum0 : ∀ ps : List (List (Fin 4) × ℤ),
            (∀ p ∈ ps, (if List.ofFn (fun i : Fin r => σ (κ i)) = p.1 then p.2 else (0 : ℤ)) = 0) →
            (ps.map fun p => if List.ofFn (fun i : Fin r => σ (κ i)) = p.1 then p.2 else 0).sum = 0 := by
          intro ps
          induction ps with
          | nil => intro _; rfl
          | cons hd tl ih =>
            intro hall
            simp only [List.map_cons, List.sum_cons]
            rw [hall hd List.mem_cons_self, zero_add]
            exact ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
        exact hsum0 pairs hall0
      intro ⟨c, ui⟩ hp
      have hc_mem : c ∈ cols := mem_zip_fst_g2 hp
      obtain ⟨hclen, hcprop⟩ := mem_genCanonRingCols4_props hc_mem
      dsimp only
      split_ifs with heq
      · exfalso
        apply hnot
        intro i hi
        have h1 : c.getD i.val 0 ≠ c.getD ((i.val + 1) % r) 0 := hcprop (by omega) i
        rw [← heq] at h1
        rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact i.isLt),
          getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact Nat.mod_lt _ (Fin.pos i)),
          List.getElem_ofFn, List.getElem_ofFn] at h1
        exact h1 (congrArg σ hi)
      · rfl
    · -- 2) `hnull`: `wᵀ P = 0` on every proper `π : NCPartition r`
      intro π hπ
      unfold w symFarkasWeight
      calc
        ∑ κ : Fin r → Fin 4,
            (∑ σ : Equiv.Perm (Fin 4),
              (pairs.map fun p => if List.ofFn (fun i : Fin r => σ (κ i)) = p.1 then p.2 else 0).sum) *
            ncBasisVec π κ
          = ∑ σ : Equiv.Perm (Fin 4),
              ∑ κ : Fin r → Fin 4,
                (pairs.map fun p => if List.ofFn (fun i : Fin r => σ (κ i)) = p.1 then p.2 else 0).sum *
                ncBasisVec π κ := by
              simp only [Finset.sum_mul]
              exact Finset.sum_comm
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro σ _
          let eqv : (Fin r → Fin 4) ≃ (Fin r → Fin 4) := Equiv.piCongrRight (fun _ => σ)
          have hreindex :
              (∑ κ : Fin r → Fin 4,
                (pairs.map fun p => if List.ofFn (fun i : Fin r => σ (κ i)) = p.1 then p.2 else 0).sum *
                ncBasisVec π κ) =
              ∑ κ' : Fin r → Fin 4,
                (pairs.map fun p => if List.ofFn κ' = p.1 then p.2 else 0).sum *
                ncBasisVec π κ' := by
            refine Fintype.sum_equiv eqv _ _ (fun κ => ?_)
            have hbasis : ncBasisVec π κ = ncBasisVec π (eqv κ) := by
              unfold ncBasisVec
              congr 1
              exact propext ⟨fun h i => congrArg σ (h i), fun h i => σ.injective (h i)⟩
            rw [hbasis]
            rfl
          rw [hreindex]
          let repL := List.ofFn (fun i : Fin r => (π.rep i).val)
          have hrep_mem : repL ∈ reps := ofFn_rep_mem_genProperNCReps π hπ
          have hzero := hnull_list repL hrep_mem
          have hcollapse :
              (∑ κ' : Fin r → Fin 4,
                (pairs.map fun p => if List.ofFn κ' = p.1 then p.2 else 0).sum *
                ncBasisVec π κ') =
              (pairs.map fun p => if repCompatCol r repL p.1 then p.2 else 0).sum := by
            have hlist_each : ∀ ps : List (List (Fin 4) × ℤ),
                (∀ p ∈ ps, p.1 ∈ cols) →
                (∑ κ' : Fin r → Fin 4,
                  (ps.map fun p => if List.ofFn κ' = p.1 then p.2 else 0).sum * ncBasisVec π κ') =
                (ps.map fun p => if repCompatCol r repL p.1 then p.2 else 0).sum := by
              intro ps
              induction ps with
              | nil => intro _; simp
              | cons hd tl ih =>
                intro hmem_ps
                rcases hd with ⟨c, ui⟩
                simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
                rw [ih (fun p hp => hmem_ps p (List.mem_cons_of_mem _ hp))]
                congr 1
                have hc_mem : c ∈ cols := hmem_ps (c, ui) List.mem_cons_self
                obtain ⟨hclen, _⟩ := mem_genCanonRingCols4_props hc_mem
                let κc : Fin r → Fin 4 := fun i => c.getD i.val 0
                have hofFn_κc : List.ofFn κc = c := by
                  apply List.ext_getElem
                  · rw [List.length_ofFn, hclen]
                  · intro i hi1 hi2
                    rw [List.getElem_ofFn]
                    exact getD_eq_getElem_g2 c 0 hi2
                have huniq : ∀ κ' : Fin r → Fin 4, List.ofFn κ' = c ↔ κ' = κc := by
                  intro κ'
                  constructor
                  · intro heq; funext i
                    have h1 : (List.ofFn κ').getD i.val 0 = c.getD i.val 0 :=
                      congrArg (fun l => l.getD i.val 0) heq
                    rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact i.isLt),
                        List.getElem_ofFn] at h1
                    exact h1
                  · rintro rfl; exact hofFn_κc
                simp_rw [huniq]
                have hsingle :
                    (∑ κ' : Fin r → Fin 4, (if κ' = κc then ui else 0) * ncBasisVec π κ') =
                    ui * ncBasisVec π κc := by
                  rw [Finset.sum_eq_single κc]
                  · simp
                  · intro b _ hb; simp [hb]
                  · intro habs; exact absurd (Finset.mem_univ κc) habs
                rw [hsingle]
                have hcompat_iff :
                    (∀ i : Fin r, κc i = κc (π.rep i)) ↔ repCompatCol r repL c = true := by
                  unfold repCompatCol
                  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
                  constructor
                  · intro hall i hi
                    have hrep_get : repL.getD i 0 = (π.rep ⟨i, hi⟩).val := by
                      rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact hi),
                          List.getElem_ofFn]
                    rw [hrep_get]
                    exact hall ⟨i, hi⟩
                  · intro hall i
                    have h1 := hall i.val i.isLt
                    have hrep_get : repL.getD i.val 0 = (π.rep i).val := by
                      rw [getD_eq_getElem_g2 _ 0 (by rw [List.length_ofFn]; exact i.isLt),
                          List.getElem_ofFn]
                    rw [hrep_get] at h1
                    exact h1
                unfold ncBasisVec
                cases hc_ok : repCompatCol r repL c with
                | true =>
                  have htrue : ∀ i : Fin r, κc i = κc (π.rep i) := hcompat_iff.mpr hc_ok
                  rw [ite_eq_left htrue, mul_one]
                  rfl
                | false =>
                  have hfalse : ¬ ∀ i : Fin r, κc i = κc (π.rep i) := by
                    intro h; have := hcompat_iff.mp h; rw [hc_ok] at this; cases this
                  rw [ite_eq_right hfalse, mul_zero]
                  rfl
            exact hlist_each pairs (fun p hp => mem_zip_fst_g2 hp)
          rw [hcollapse]
          exact hzero
    · -- 3) `hpos`: `0 < w κ` on every bad proper ring colouring `κ ∉ S1`
      intro κ hκ_prop hκ_bad
      unfold w symFarkasWeight
      have hcell_nn : ∀ (σ : Equiv.Perm (Fin 4)) (p : List (Fin 4) × ℤ), p ∈ pairs →
          0 ≤ (if List.ofFn (fun i : Fin r => σ (κ i)) = p.1 then p.2 else 0) := by
        intro σ ⟨c, ui⟩ hp
        dsimp only
        split_ifs with heq
        · rcases hpos_list (c, ui) hp with (hext | hcan_eq) | hui_pos
          · exfalso
            dsimp only at hext
            rw [← heq] at hext
            obtain ⟨cInt, hring, hint⟩ := extendsPatch_of_extendsPatchList hext
            apply hκ_bad; left
            refine ⟨fun a => σ.symm (cInt a), ?_, ?_⟩
            · intro a t ht hr_lt hcontra; exact hring a t ht hr_lt (by simpa using congrArg σ hcontra)
            · intro a b hba hmem hcontra; exact hint a b hba hmem (σ.symm.injective hcontra)
          · exfalso
            dsimp only at hcan_eq
            have hcan_eq' : List.ofFn (fun i : Fin r => σ (κ i)) =
                List.ofFn (fun i : Fin r => π₀ (κStar i)) :=
              (heq.trans hcan_eq).trans hofFn_can.symm
            have hfun := List.ofFn_injective hcan_eq'
            apply hκ_bad; right
            refine ⟨σ.trans π₀.symm, fun i => ?_⟩
            have hi : σ (κ i) = π₀ (κStar i) := congrFun hfun i
            simp only [Equiv.trans_apply]
            exact π₀.symm_apply_eq.mpr hi
          · exact le_of_lt hui_pos
        · exact le_rfl
      have hσ_nonneg : ∀ σ : Equiv.Perm (Fin 4),
          0 ≤ (pairs.map fun p => if List.ofFn (fun i : Fin r => σ (κ i)) = p.1 then p.2 else 0).sum := by
        intro σ
        apply List.sum_nonneg
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        exact hcell_nn σ p hp
      obtain ⟨σ₀, hσ₀_mem⟩ := exists_perm_mem_genCanonRingCols4 hr hκ_prop
      change List.ofFn (fun i : Fin r => σ₀ (κ i)) ∈ cols at hσ₀_mem
      obtain ⟨idx, hidx_lt, hget_c⟩ := List.mem_iff_getElem.mp hσ₀_mem
      have hidx_u : idx < u.length := by omega
      let p₀ : List (Fin 4) × ℤ := (cols[idx], u[idx])
      have hp₀_mem : p₀ ∈ pairs := by
        have hlen_pairs : idx < pairs.length := by
          simp [pairs, List.length_zip, hlen_u, hidx_lt]
        have hget_p : pairs[idx]'hlen_pairs = p₀ := by
          simp [pairs, p₀]
        rw [← hget_p]
        exact List.getElem_mem _
      have hp₀_pos : 0 < (if List.ofFn (fun i : Fin r => σ₀ (κ i)) = p₀.1 then p₀.2 else 0) := by
        have heq0 : List.ofFn (fun i : Fin r => σ₀ (κ i)) = p₀.1 := hget_c.symm
        split_ifs
        rcases hpos_list p₀ hp₀_mem with (hext | hcan_eq) | hui_pos
        · exfalso; dsimp only [p₀] at hext; rw [hget_c] at hext
          obtain ⟨cInt, hring, hint⟩ := extendsPatch_of_extendsPatchList hext
          apply hκ_bad; left
          refine ⟨fun a => σ₀.symm (cInt a), ?_, ?_⟩
          · intro a t ht hr_lt hcontra; exact hring a t ht hr_lt (by simpa using congrArg σ₀ hcontra)
          · intro a b hba hmem hcontra; exact hint a b hba hmem (σ₀.symm.injective hcontra)
        · exfalso; dsimp only [p₀] at hcan_eq
          have hcan_eq' : List.ofFn (fun i : Fin r => σ₀ (κ i)) =
              List.ofFn (fun i : Fin r => π₀ (κStar i)) :=
            (hget_c.symm.trans hcan_eq).trans hofFn_can.symm
          have hfun := List.ofFn_injective hcan_eq'
          apply hκ_bad; right
          refine ⟨σ₀.trans π₀.symm, fun i => ?_⟩
          have hi : σ₀ (κ i) = π₀ (κStar i) := congrFun hfun i
          simp only [Equiv.trans_apply]
          exact π₀.symm_apply_eq.mpr hi
        · exact hui_pos
      exact Finset.sum_pos' (fun σ _ => hσ_nonneg σ) ⟨σ₀, Finset.mem_univ σ₀,
        list_sum_pos_of_nonneg_of_mem_g2 _ (fun p hp => hcell_nn σ₀ p hp) hp₀_mem hp₀_pos⟩
    · exact hcol
  obtain ⟨c₁, hc₁, hS1⟩ := hex_S1
  rcases hS1 with hext | ⟨τ, hτ⟩
  · exact ⟨c₁, hc₁, hext⟩
  · by_contra hnone
    push Not at hnone
    let cStarCol : Fin n → Fin 4 := fun v => τ (c₁ v)
    have hcStar_prop : ∀ x y, M.Adj x y → cStarCol x ≠ cStarCol y :=
      fun x y hxy heq => hc₁ x y hxy (τ.injective heq)
    have hκStar_0 : κStar ⟨0, R.pos⟩ = 0 := hanc0
    have hX_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κStar := by
      unfold exteriorCountVec
      have hmem : cStarCol ∈ Finset.univ.filter (fun c : Fin n → Fin 4 =>
          (∀ u v, M.Adj u v → c u ≠ c v) ∧ (∀ i : Fin r, c (ρ i.val) = κStar i)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcStar_prop, fun i => hτ i⟩
      exact Int.natCast_pos.mpr (Finset.card_pos.mpr ⟨cStarCol, hmem⟩)
    obtain ⟨α, hα⟩ := exteriorCountVec_eq_sum_kempeCubes M R hr (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
    rw [hα κStar hκStar_0] at hX_pos
    have hex_Q : ∃ Q : KempeCube r 1, 0 < α Q ∧ κStar ∈ Q.corners := by
      by_contra hall0
      push Not at hall0
      have hz : (∑ Q : KempeCube r 1, (α Q : ℤ) * (cubeMult Q κStar : ℤ)) = 0 := by
        apply Finset.sum_eq_zero; intro Q _
        by_cases hpos : 0 < α Q
        · have hnot : κStar ∉ Q.corners := hall0 Q hpos
          unfold cubeMult; rw [ite_eq_right hnot]; simp
        · have h0 : α Q = 0 := by omega
          rw [h0]; simp
      omega
    obtain ⟨Q, hαQ_pos, hκStar_in⟩ := hex_Q
    obtain ⟨κ₀, hκ₀, M_cat, hM_mem, hQ_eq⟩ := Q.property
    have hκStar_img : κStar ∈ cubeCornerFinset κ₀ 1 M_cat := by
      rwa [← hQ_eq, ← KempeCube.corners]
    unfold cubeCornerFinset at hκStar_img
    dsimp only at hκStar_img
    rw [Finset.mem_image] at hκStar_img
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hκStar_img
    have hs₀_lt := Finset.mem_range.mp hs₀_mem
    have hT_eq : listTransitions r 1 anchorV4 = listTransitions r 1 (List.ofFn κ₀) := by
      rw [← hofFn_anc, ← hs₀_eq]
      exact listTransitions_cubeCorner (by decide : 1 < 4) κ₀ M_cat s₀
    have hcorners_eq : Q.corners = cubeCornerFinset κStar 1 M_cat := by
      rw [KempeCube.corners, hQ_eq, ← hs₀_eq]
      exact (cubeCornerFinset_shift (by decide : 1 < 4) κ₀ M_cat hs₀_lt).symm
    set T := listTransitions r 1 anchorV4
    have hT_even : T.length % 2 = 0 := by
      dsimp only [T]
      rw [← hofFn_anc, listTransitions_ofFn_eq_TL κStar]
      exact DCheck.R2.TL_even r 1 (ringNatSeq κStar) (ringNatSeq_lt κStar) (by decide) (by decide) (by omega)
    have hT_le : T.length ≤ r := by
      unfold T listTransitions; exact (List.length_filter_le _ _).trans (by simp)
    let p := T.length / 2
    have hp_eq : 2 * p = T.length := by omega
    let K := (DCheck.faceReps M_cat T.length).length - 1
    let lab := (DCheck.arcRegions T.length M_cat).toList
    have hm_in : (lab, K) ∈ (precomputeMatchings (r / 2)).getD p [] := by
      have hmt_len : p < (precomputeMatchings (r / 2)).length := by simp [precomputeMatchings]; omega
      rw [getD_eq_getElem_g2 _ [] hmt_len]
      simp only [precomputeMatchings, List.getElem_map, List.getElem_range]
      rw [List.mem_map]
      refine ⟨M_cat, ?_, ?_⟩
      · rw [hp_eq, hT_eq]; exact hM_mem
      · simp only [hp_eq]; rfl
    have hany := hswap_list (lab, K) hm_in
    rw [List.any_eq_true] at hany
    obtain ⟨s, hs_mem, hs_ext⟩ := hany
    have hs_lt : s < 2 ^ K := List.mem_range.mp hs_mem
    have hcorner_eq : listCubeCorner r 1 anchorV4 T lab s = List.ofFn (cubeCorner κStar 1 M_cat s) := by
      have h := (ofFn_cubeCorner_eq_listCubeCorner (θ := 1) κStar M_cat s).symm
      simpa [hofFn_anc, T, lab] using h
    rw [hcorner_eq] at hs_ext
    have hext_sem := extendsPatch_of_extendsPatchList hs_ext
    have hwin_in_Q : cubeCorner κStar 1 M_cat s ∈ Q.corners := by
      rw [hcorners_eq]
      unfold cubeCornerFinset; dsimp only
      rw [hofFn_anc]
      exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs_lt, rfl⟩
    let κWin := cubeCorner κStar 1 M_cat s
    have hκWin_0 : κWin ⟨0, R.pos⟩ = 0 := (mem_kempeCube_v4Proper (by decide) Q hwin_in_Q).2 R.pos
    have hXWin_pos : 0 < exteriorCountVec M.graph (fun i : Fin r => ρ i.val) 4 κWin := by
      rw [hα κWin hκWin_0]
      refine Finset.sum_pos' (fun Q' _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        ⟨Q, Finset.mem_univ Q, ?_⟩
      unfold cubeMult; rw [ite_eq_left hwin_in_Q, Nat.cast_one, mul_one]
      exact Int.natCast_pos.mpr hαQ_pos
    unfold exteriorCountVec at hXWin_pos
    obtain ⟨cWin, hcWin⟩ := Finset.card_pos.mp (Int.natCast_pos.mp hXWin_pos)
    obtain ⟨hcWin_prop, hcWin_bd⟩ := (Finset.mem_filter.mp hcWin).2
    exact hnone cWin hcWin_prop ((funext hcWin_bd).symm ▸ hext_sem)

end SoundnessBridge

/-! ## 4. End-to-End 1-Anchor 5-Matching Proofs of `cf_0`, `cf_1`, and `cf_23` -/

def cf0Anchor : List (Fin 4) := [0, 2, 0, 2, 0, 3]
def cf0OneAnchorU : List ℤ :=
  [1, -13, -3, 6, 4, 7, 1, -5, 1, 1, 0, 1, 1, -5, 1, 1,
   1, 1, 11, 0, 0, 3, 1, -7, -1, -7, -4, 1, 1, 0, 1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem cf0_one_anchor_cert_ok :
    checkOneAnchorChromaticCert 6 4 birkhoffRA birkhoffIA cf0Anchor ⟨3, by decide⟩ cf0OneAnchorU = true := by
  decide +kernel

theorem cf0_reducible_one_anchor {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 6 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 6 4 birkhoffRA birkhoffIA (fun i : Fin 6 => c (ρ i.val)) :=
  one_anchor_chromatic_reducible (by omega) cf0_one_anchor_cert_ok M R hcol

def cf1Anchor : List (Fin 4) := [0, 2, 3, 1, 3, 0, 3]
def cf1OneAnchorU : List ℤ :=
  [1, -8, 1, -8, -4, 1, -8, 1, 1, -10, 1, 1, 0, 0, 1, 3, 1, 1, 1, -8,
   -7, 1, 9, 1, 1, 6, 0, 0, -1, 22, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1,
   17, 0, -13, 1, 1, 4, -14, 1, 0, 1, -11, 1, 1, 1, 1, 1, 1, 3, 1, -5,
   1, 1, 9, 1, 0, -5, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1, -11, 1, 7, -14,
   1, 1, 1, -2, 3, -27, 19, 1, -23, 4, 1]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem cf1_one_anchor_cert_ok :
    checkOneAnchorChromaticCert 7 4 sevenRingRA sevenRingIA cf1Anchor ⟨3, by decide⟩ cf1OneAnchorU = true := by
  decide +kernel

theorem cf1_reducible_one_anchor {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 7 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 7 4 sevenRingRA sevenRingIA (fun i : Fin 7 => c (ρ i.val)) :=
  one_anchor_chromatic_reducible (by omega) cf1_one_anchor_cert_ok M R hcol

def cf23RA : List (List ℕ) := [[0, 1, 2], [2, 3, 4], [4, 5], [5, 6], [0, 6, 7]]
def cf23IA : List (List ℕ) := [[1, 2, 3, 4], [0, 2], [0, 1, 3], [0, 2, 4], [0, 3]]
def cf23Anchor : List (Fin 4) := [0, 1, 0, 2, 0, 3, 0, 2]
def cf23OneAnchorU : List ℤ :=
  [1, 1, 1, 1, 1, -12, 0, -30, -3, -12, 28, 1, 1, 1, -12, 1, 1, 1, 0, -23,
   1, 0, 1, 1, -4, 0, 1, -23, 1, -35, 28, 1, 1, 1, 0, 17, -29, 53, -12, 67,
   0, -7, 1, 1, -27, 0, -35, -14, -15, -7, 0, 28, 1, 1, 1, 1, 1, 1, -28, -15,
   -13, 1, 1, 1, 1, -11, -9, 1, 1, 1, -31, 1, 1, 1, 1, 1, -4, 1, 1, 55,
   23, 1, 33, 0, -7, 20, -27, 28, 1, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3,
   0, 1, 1, 1, -22, 54, 25, -27, 1, 1, 1, 1, 1, 1, 1, 1, -17, 1, 1, -22,
   -45, 1, 0, 11, -7, -24, 1, 8, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, -16, 1,
   1, 12, 1, 1, 1, 1, 1, 52, -48, 14, 44, 1, -6, 1, 1, 1, 1, 23, -9, 1,
   1, 1, 1, -20, -13, 19, 1, 1, 1, 1, -17, 15, -17, 1, 1, 1, 1, -15, -12, 0,
   1, 1, 1, 1, 1, 1, 1, -6, 1, -10, 1, 16, 1, -11, 1, 1, 1, 1, -17, 1,
   1, 1, 1, 1, 1, 1, 1, 46, 1, 0, 1, -17, 10, 18, 1, 1, 1, 1, 1, 0,
   18, 2, -43, 1, 1, 1, -31, -42, -35, 25, 1, -6, 1, -10]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
theorem cf23_one_anchor_cert_ok :
    checkOneAnchorChromaticCert 8 5 cf23RA cf23IA cf23Anchor ⟨0, by decide⟩ cf23OneAnchorU = true := by
  decide +kernel

theorem cf23_reducible_one_anchor {n : ℕ} (M : SphericalMap n) {ρ : ℕ → Fin n}
    (R : RingFace M 8 ρ)
    (hcol : ∃ c : Fin n → Fin 4, ∀ u v, M.Adj u v → c u ≠ c v) :
    ∃ c : Fin n → Fin 4,
      (∀ u v, M.Adj u v → c u ≠ c v) ∧
      ExtendsPatch 8 5 cf23RA cf23IA (fun i : Fin 8 => c (ρ i.val)) :=
  one_anchor_chromatic_reducible (by omega) cf23_one_anchor_cert_ok M R hcol

end Goal2SymbolicFamilies
