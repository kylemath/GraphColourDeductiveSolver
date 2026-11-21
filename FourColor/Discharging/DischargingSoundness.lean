import Window2BallRigidity
import SphericalKirchhoffKarp
import EmbWitnessB2Geometry
import DischargingWalkEval
import KarpPure66
import WildcardSoundness
import CertWild05
import CertWild06
import CertWild07
import CertWild08
import CertWild09
import CertWild10
import CertWild11
import CertWild12
import CertWild13
import CertWild14

/-!
# DischargingSoundness: Complete End-to-End Soundness of the 66-Rule / 633-Config Discharging Proof

Proves that every `ClaimGlue.Internally6` spherical triangulation `T` (with `Internally6 T.mirror`)
admits `T' ∈ {T, T.mirror}`, a starting dart `D0 : T'.Dart` with `5 ≤ deg(D0.fst) ≤ 14`, and an
embedding certificate `ec : EmbCert` accepted by BOTH `EmbWitnessPure.verifyEmbPure` and
`DischargingExec.verifyEmbWitness` against `activeCfgs633` whose 2-ball degree requirements all
hold in `T'` (`b2VarDeg T' D0 vc = degReq`).

Zero `sorry`, zero custom axioms, zero `@[extern]`.
-/

deriving instance DecidableEq for DischargingPure.InstPure

namespace SimpleGraph.SphericalMap

open scoped BigOperators
open Finset Window2BallRigidity DischargingExec DischargingPure EmbWitnessPure

/-! ## 1. Pure-Kernel Karp 3-Gram & Analytical `cp3125Data` Lemmas (Before `[local irreducible]`) -/

def emaxC10 : Array ℤ :=
  Array.ofFn (n := 10) fun ⟨c, _⟩ =>
    if 5 ≤ c && c ≤ 9 then DischargingPure.cpMaxAtCenter c else 0

private theorem cp3Nat_eq_cpVal (b c dd : Fin 5) (a e : Fin 5) :
    (KarpPure66.cp3Nat b.val c.val dd.val : ℤ) = cpVal a b c dd e := by
  unfold cpVal
  fin_cases b <;> fin_cases c <;> fin_cases dd <;> decide

private theorem cpVal_nonneg (b c dd : Fin 5) (a e : Fin 5) :
    0 ≤ cpVal a b c dd e := by
  unfold cpVal
  fin_cases b <;> fin_cases c <;> fin_cases dd <;> decide

private theorem cp3125_eq_cpVal (a b c dd e : Fin 5) :
    DischargingExec.cp3125Data.size = 3125 ∧
    DischargingExec.cp3125Data.getD
      (a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val) (-999999) =
      cpVal a b c dd e := by
  have hsz : DischargingExec.cp3125Data.size = 3125 := by simp [DischargingExec.cp3125Data]
  refine ⟨hsz, ?_⟩
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hdd := dd.isLt; have he := e.isLt
  set idx := a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val
  have hidx : idx < 3125 := by omega
  have hget : DischargingExec.cp3125Data.getD idx (-999999) =
      DischargingExec.cp3125Data[idx]'(by omega) := by
    unfold Array.getD; simp [hsz, hidx]
  rw [hget]
  simp only [DischargingExec.cp3125Data, Array.getElem_ofFn]
  have hb' : (idx / 125) % 5 = b.val := by omega
  have hc' : (idx / 25) % 5 = c.val := by omega
  have hdd' : (idx / 5) % 5 = dd.val := by omega
  rw [hb', hc', hdd']
  unfold cpVal
  fin_cases b <;> fin_cases c <;> fin_cases dd <;> decide

private theorem foldl_max_ge_init {α : Type*} (f : α → ℤ) (l : List α) (acc : ℤ) :
    acc ≤ l.foldl (fun a x => if f x > a then f x else a) acc := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have h1 : acc ≤ if f x > acc then f x else acc := by split_ifs <;> omega
    exact le_trans h1 (ih _)

private theorem foldl_max_ge_mem {α : Type*} (f : α → ℤ) (l : List α) (acc : ℤ)
    {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun a y => if f y > a then f y else a) acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · have h1 : f x ≤ if f x > acc then f x else acc := by split_ifs <;> omega
      exact le_trans h1 (foldl_max_ge_init f rest _)
    · exact ih _ hrest

private theorem foldl_max_mono {α : Type*} (f : α → ℤ) (l : List α) {a b : ℤ} (hab : a ≤ b) :
    l.foldl (fun acc x => if f x > acc then f x else acc) a ≤
    l.foldl (fun acc x => if f x > acc then f x else acc) b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (by split_ifs <;> omega)

private theorem foldl_nested_max_ge {α : Type*} (step : ℤ → α → ℤ)
    (hinit : ∀ a x, a ≤ step a x) (l : List α) (acc : ℤ) :
    acc ≤ l.foldl step acc := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (hinit acc x) (ih _)

private theorem foldl_nested_mono {α : Type*} (step : ℤ → α → ℤ)
    (hmono : ∀ {a b} x, a ≤ b → step a x ≤ step b x)
    (l : List α) {a b : ℤ} (hab : a ≤ b) :
    l.foldl step a ≤ l.foldl step b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (hmono x hab)

private theorem foldl_nested_mem {α : Type*} (step : ℤ → α → ℤ)
    (hinit : ∀ a x, a ≤ step a x)
    (l : List α) (acc : ℤ) {x : α} (hx : x ∈ l) {v : ℤ} (hv : ∀ a, v ≤ step a x) :
    v ≤ l.foldl step acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_trans (hv acc) (foldl_nested_max_ge step hinit rest _)
    · exact ih _ hrest

private theorem cpMax_bounds {a b c dd e : ℕ}
    (ha : a < 5) (hb : b < 5) (hc : c < 5) (hdd : dd < 5) (he : e < 5) :
    let idx := a * 625 + b * 125 + c * 25 + dd * 5 + e
    DischargingExec.cp3125Data.getD idx 0 ≤ emaxC10.getD (c + 5) 0 ∧
    emaxC10.getD (c + 5) 0 ≤ cpMaxGlobal := by
  dsimp only
  have hem : emaxC10.getD (c + 5) 0 = DischargingPure.cpMaxAtCenter (c + 5) := by
    unfold Array.getD emaxC10
    have hc10 : c + 5 < 10 := by omega
    have hc5 : 5 ≤ c + 5 ∧ c + 5 ≤ 9 := by omega
    simp [hc10, hc5.1, hc5.2]
  rw [hem]
  refine ⟨?_, ?_⟩
  · unfold DischargingPure.cpMaxAtCenter
    simp only [show c + 5 - 5 = c by omega]
    let f4 (a' b' dd' e' : ℕ) : ℤ :=
      DischargingExec.cp3125Data.getD (a' * 625 + b' * 125 + c * 25 + dd' * 5 + e') 0
    let s3 (a' b' : ℕ) (acc : ℤ) (dd' : ℕ) : ℤ :=
      (List.range 5).foldl (fun acc e' => if f4 a' b' dd' e' > acc then f4 a' b' dd' e' else acc) acc
    let s2 (a' : ℕ) (acc : ℤ) (b' : ℕ) : ℤ := (List.range 5).foldl (s3 a' b') acc
    let s1 (acc : ℤ) (a' : ℕ) : ℤ := (List.range 5).foldl (s2 a') acc
    have hs3_init : ∀ a' b' acc dd', acc ≤ s3 a' b' acc dd' :=
      fun a' b' acc dd' => foldl_max_ge_init (f4 a' b' dd') (List.range 5) acc
    have hs2_init : ∀ a' acc b', acc ≤ s2 a' acc b' :=
      fun a' acc b' => foldl_nested_max_ge (s3 a' b') (hs3_init a' b') (List.range 5) acc
    have hs1_init : ∀ acc a', acc ≤ s1 acc a' :=
      fun acc a' => foldl_nested_max_ge (s2 a') (hs2_init a') (List.range 5) acc
    exact foldl_nested_mem s1 hs1_init (List.range 5) _ (List.mem_range.mpr ha) fun acc1 =>
      foldl_nested_mem (s2 a) (hs2_init a) (List.range 5) acc1 (List.mem_range.mpr hb) fun acc2 =>
      foldl_nested_mem (s3 a b) (hs3_init a b) (List.range 5) acc2 (List.mem_range.mpr hdd) fun acc3 =>
      foldl_max_ge_mem (f4 a b dd) (List.range 5) acc3 (List.mem_range.mpr he)
  · unfold DischargingPure.cpMaxGlobal
    have hcM : c + 5 ∈ ([5, 6, 7, 8, 9] : List ℕ) := by simp; omega
    exact foldl_max_ge_mem DischargingPure.cpMaxAtCenter [5, 6, 7, 8, 9] (-1000000000) hcM

attribute [local irreducible]
  DischargingExec.rules66
  DischargingPure.mirrorPerm66
  DischargingExec.activeCfgs633
  DischargingExec.cp3125Data
  DischargingPure.cpMaxAtCenter
  DischargingPure.cpMaxGlobal
  DischargingExec.certHexD05
  DischargingExec.certHexD06
  DischargingExec.certHexD07
  DischargingExec.certHexD08
  DischargingExec.certHexD09
  DischargingExec.certHexD10
  DischargingExec.certHexD11
  DischargingExec.certHexD12
  DischargingExec.certHexD13
  DischargingExec.certHexD14

private theorem buildUbPure_eq_buildUbGen_of_mem_expected {d : ℕ} {w : List ℕ}
    (_hd5 : 5 ≤ d) (_hd15 : d ≤ 15) (_hw : w ∈ expectedWordsPure d) :
    buildUbPure d w = buildUbGen rules66.toList d w :=
  rfl

attribute [local irreducible] DischargingPure.buildUbPure

private theorem array_getD_congr_default {α : Type*} (arr : Array α) {i : ℕ}
    (hi : i < arr.size) (d1 d2 : α) : arr.getD i d1 = arr.getD i d2 := by
  unfold Array.getD; simp [hi]

/-! ## 2. Bitmask Algebra (`UInt64`, `Mask128`, `Mask256`, `sumBits64`, `sumMask256Pure`) -/

theorem testBit64_zero (i : ℕ) : testBit64 0 i = false := by
  unfold testBit64
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz]
  simp

theorem testBit64_and (a b : UInt64) (i : ℕ) :
    testBit64 (a &&& b) i = (testBit64 a i && testBit64 b i) := by
  simp [testBit64, UInt64.toNat_and, Nat.testBit_and]

theorem testBit128_and (a b : Mask128) (i : ℕ) :
    testBit128 (a.and b) i = (testBit128 a i && testBit128 b i) := by
  unfold testBit128 Mask128.and
  by_cases h : i < 64 <;> simp [h, testBit64_and]

theorem testBit256_and (a b : Mask256) (i : ℕ) :
    testBit256 (a.and b) i = (testBit256 a i && testBit256 b i) := by
  unfold testBit256 Mask256.and
  split_ifs <;> exact testBit64_and _ _ _

private theorem nat_eq_zero_of_testBit_false :
    ∀ (k n : ℕ), n < 2 ^ k → (∀ i < k, n.testBit i = false) → n = 0
  | 0, n, hn, _ => by omega
  | k + 1, n, hn, hall => by
    have h0 : n.testBit 0 = false := hall 0 (by omega)
    have hmod : n % 2 = 0 := by
      rw [Nat.testBit_zero] at h0
      simp at h0
      omega
    have hdiv_lt : n / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at hn; omega
    have hdiv_bits : ∀ i < k, (n / 2).testBit i = false := by
      intro i hi
      have hs := hall (i + 1) (by omega)
      rwa [Nat.testBit_succ] at hs
    have hdiv0 := nat_eq_zero_of_testBit_false k (n / 2) hdiv_lt hdiv_bits
    omega

theorem exists_testBit64_of_ne_zero {x : UInt64} (hx : (x != 0) = true) :
    ∃ i < 64, testBit64 x i = true := by
  by_contra hno
  have hall : ∀ i < 64, x.toNat.testBit i = false := by
    intro i hi
    cases hb : testBit64 x i
    · exact hb
    · exact (hno ⟨i, hi, hb⟩).elim
  have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hz := nat_eq_zero_of_testBit_false 64 x.toNat hlt hall
  have hx0 : x = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)
  subst hx0
  simp at hx

theorem isNonZero_iff_exists_testBit128 (m : Mask128) :
    m.isNonZero = true ↔ ∃ r < 128, testBit128 m r = true := by
  constructor
  · intro h
    unfold Mask128.isNonZero at h
    rcases Bool.or_eq_true _ _ |>.mp h with h0 | h1
    · obtain ⟨i, hi, hbit⟩ := exists_testBit64_of_ne_zero h0
      refine ⟨i, by omega, ?_⟩
      unfold testBit128; rw [if_pos hi]; exact hbit
    · obtain ⟨i, hi, hbit⟩ := exists_testBit64_of_ne_zero h1
      refine ⟨64 + i, by omega, ?_⟩
      unfold testBit128
      rw [if_neg (by omega), show 64 + i - 64 = i by omega]
      exact hbit
  · rintro ⟨r, hr, hbit⟩
    unfold Mask128.isNonZero
    unfold testBit128 at hbit
    by_cases h64 : r < 64
    · rw [if_pos h64] at hbit
      have hne : m.w0 ≠ 0 := by
        intro heq; rw [heq, testBit64_zero] at hbit; cases hbit
      simp [hne]
    · rw [if_neg h64] at hbit
      have hne : m.w1 ≠ 0 := by
        intro heq; rw [heq, testBit64_zero] at hbit; cases hbit
      simp [hne]

private theorem uint64_and_one_ne_zero (x : UInt64) :
    ((x &&& 1) != 0) = testBit64 x 0 := by
  have htoNat : (x &&& 1).toNat = x.toNat % 2 := by
    change (x.toNat &&& 1) = x.toNat % 2
    exact Nat.and_one_is_mod x.toNat
  unfold testBit64
  rw [Nat.testBit_zero]
  by_cases hm : x.toNat % 2 = 1
  · have hne : x &&& 1 ≠ 0 := by
      intro hz
      have : (x &&& 1).toNat = 0 := by rw [hz]; rfl
      omega
    simp [hm, hne]
  · have hm0 : x.toNat % 2 = 0 := by omega
    have hz : x &&& 1 = 0 := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (x &&& 1).toNat = 0
      omega
    simp [hm, hz]

private theorem testBit64_shiftRight_one (x : UInt64) (j : ℕ) :
    testBit64 (x >>> 1) j = testBit64 x (j + 1) := by
  unfold testBit64
  have hsh : (x >>> 1).toNat = x.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]
    change x.toNat >>> 1 = x.toNat / 2
    rw [Nat.shiftRight_eq_div_pow]
  rw [hsh, ← Nat.testBit_succ]

theorem sumBits64_eq :
    ∀ (k : ℕ) (x : UInt64) (ws : Array ℤ) (idx : ℕ) (acc : ℤ),
      sumBits64 k x ws idx acc =
        acc + ∑ j ∈ Finset.range k, if testBit64 x j then ws.getD (idx + j) 0 else 0
  | 0, _, _, _, acc => by simp [sumBits64]
  | k + 1, x, ws, idx, acc => by
    unfold sumBits64
    by_cases hx0 : (x == 0) = true
    · rw [if_pos hx0]
      have hx : x = 0 := beq_iff_eq.mp hx0
      subst hx
      simp [testBit64_zero]
    · rw [if_neg hx0]
      dsimp only
      rw [uint64_and_one_ne_zero, sumBits64_eq k (x >>> 1) ws (idx + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hcong :
          (∑ j ∈ Finset.range k,
            if testBit64 (x >>> 1) j then ws.getD (idx + 1 + j) 0 else 0) =
          (∑ j ∈ Finset.range k,
            if testBit64 x (j + 1) then ws.getD (idx + (j + 1)) 0 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [testBit64_shiftRight_one, show idx + 1 + j = idx + (j + 1) by omega]
      rw [hcong]
      cases testBit64 x 0
      · simp
      · simp; omega

theorem sumMask64Pure_eq (x : UInt64) (ws : Array ℤ) (off : ℕ) :
    sumMask64Pure x ws off =
      ∑ j ∈ Finset.range 64, if testBit64 x j then ws.getD (off + j) 0 else 0 := by
  unfold sumMask64Pure
  by_cases hx0 : (x == 0) = true
  · rw [if_pos hx0]
    have hx : x = 0 := beq_iff_eq.mp hx0
    subst hx
    simp [testBit64_zero]
  · rw [if_neg hx0, sumBits64_eq, zero_add]

private theorem testBit256_w0 (m : Mask256) {x : ℕ} (hx : x < 64) :
    testBit256 m x = testBit64 m.w0 x := by
  unfold testBit256; rw [if_pos hx]

private theorem testBit256_w1 (m : Mask256) {x : ℕ} (hx : x < 64) :
    testBit256 m (64 + x) = testBit64 m.w1 x := by
  unfold testBit256
  rw [if_neg (by omega), if_pos (by omega), show 64 + x - 64 = x by omega]

private theorem testBit256_w2 (m : Mask256) {x : ℕ} (hx : x < 64) :
    testBit256 m (64 + 64 + x) = testBit64 m.w2 x := by
  unfold testBit256
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 64 + 64 + x - 128 = x by omega]

private theorem testBit256_w3 (m : Mask256) {x : ℕ} (hx : x < 64) :
    testBit256 m (64 + 64 + 64 + x) = testBit64 m.w3 x := by
  unfold testBit256
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 64 + 64 + 64 + x - 192 = x by omega]

theorem sumMask256Pure_eq (m : Mask256) (ws : Array ℤ) :
    sumMask256Pure m ws =
      ∑ t ∈ Finset.range 256, if testBit256 m t then ws.getD t 0 else 0 := by
  unfold sumMask256Pure
  rw [sumMask64Pure_eq, sumMask64Pure_eq, sumMask64Pure_eq, sumMask64Pure_eq]
  rw [show (256 : ℕ) = 64 + 64 + 64 + 64 from rfl,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : (∑ x ∈ Finset.range 64, if testBit64 m.w0 x then ws.getD (0 + x) 0 else 0) =
      ∑ x ∈ Finset.range 64, if testBit256 m x then ws.getD x 0 else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [testBit256_w0 m (Finset.mem_range.mp hx), Nat.zero_add]
  have h1 : (∑ x ∈ Finset.range 64, if testBit64 m.w1 x then ws.getD (64 + x) 0 else 0) =
      ∑ x ∈ Finset.range 64, if testBit256 m (64 + x) then ws.getD (64 + x) 0 else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [testBit256_w1 m (Finset.mem_range.mp hx)]
  have h2 : (∑ x ∈ Finset.range 64, if testBit64 m.w2 x then ws.getD (128 + x) 0 else 0) =
      ∑ x ∈ Finset.range 64, if testBit256 m (64 + 64 + x) then ws.getD (64 + 64 + x) 0 else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [testBit256_w2 m (Finset.mem_range.mp hx), show 64 + 64 + x = 128 + x by omega]
  have h3 : (∑ x ∈ Finset.range 64, if testBit64 m.w3 x then ws.getD (192 + x) 0 else 0) =
      ∑ x ∈ Finset.range 64,
        if testBit256 m (64 + 64 + 64 + x) then ws.getD (64 + 64 + 64 + x) 0 else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [testBit256_w3 m (Finset.mem_range.mp hx), show 64 + 64 + 64 + x = 192 + x by omega]
  rw [h0, h1, h2, h3]

/-! ## 3. List Sum Conversions & `evalMaxsatChecked_sound` + Karp Degree Elimination -/

theorem sumIntList_map_weight_eq :
    ∀ (l : List InstPure),
      sumIntList (l.map (·.weight)) = ∑ t ∈ Finset.range l.length, (l.getD t default).weight
  | [] => by simp [sumIntList]
  | I :: rest => by
    simp only [List.map_cons, sumIntList, List.length_cons]
    rw [sumIntList_map_weight_eq rest, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

theorem sumIntList_filter_isEmpty_eq :
    ∀ (l : List InstPure),
      sumIntList ((l.filter (·.conds.isEmpty)).map (·.weight)) =
        ∑ t ∈ Finset.range l.length,
          if (l.getD t default).conds.isEmpty then (l.getD t default).weight else 0
  | [] => by simp [sumIntList]
  | I :: rest => by
    simp only [List.filter_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    cases h : I.conds.isEmpty
    · simp only [Bool.false_eq_true, ite_false]
      rw [sumIntList_filter_isEmpty_eq rest]; omega
    · simp only [ite_true, List.map_cons, sumIntList]
      rw [sumIntList_filter_isEmpty_eq rest]; omega

theorem evalInstList_eq_finSum (α : ℕ → ℕ) :
    ∀ (l : List InstPure),
      evalInstList α l =
        ∑ t ∈ Finset.range l.length,
          if condsSatPure α (l.getD t default).conds then (l.getD t default).weight else 0
  | [] => by simp [evalInstList]
  | I :: rest => by
    simp only [evalInstList, List.length_cons]
    rw [evalInstList_eq_finSum α rest, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

private theorem eq_of_mem_length_le_one {α : Type*} {l : List α} (hlen : l.length ≤ 1)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · cases ha
  · simp only [List.mem_singleton] at ha hb; rw [ha, hb]
  · simp only [List.length_cons] at hlen; omega

private def trajAliveP (initAliveP : Mask256) (keepP : Array (Array Mask256)) (idxAt : ℕ → ℕ) :
    ℕ → Mask256
  | 0 => initAliveP
  | k + 1 => (trajAliveP initAliveP keepP idxAt k).and ((keepP.getD k #[]).getD (idxAt k) Mask256.zero)

private def trajAliveM (initAliveM : UInt64) (keepM : Array (Array UInt64)) (idxAt : ℕ → ℕ) :
    ℕ → UInt64
  | 0 => initAliveM
  | k + 1 => trajAliveM initAliveM keepM idxAt k &&& ((keepM.getD k #[]).getD (idxAt k) 0)

private def trajAliveR (initAliveR : Mask128) (keepR : Array (Array Mask128)) (idxAt : ℕ → ℕ) :
    ℕ → Mask128
  | 0 => initAliveR
  | k + 1 => (trajAliveR initAliveR keepR idxAt k).and ((keepR.getD k #[]).getD (idxAt k) Mask128.zero)

private def trajCredM (minusL : List InstPure) (initAliveM : UInt64)
    (keepM : Array (Array UInt64)) (finishM : Array UInt64) (idxAt : ℕ → ℕ) :
    ℕ → ℕ → Bool
  | 0, t => (minusL.getD t default).conds.isEmpty
  | k + 1, t =>
    trajCredM minusL initAliveM keepM finishM idxAt k t ||
      testBit64 (trajAliveM initAliveM keepM idxAt (k + 1) &&& finishM.getD k 0) t

private theorem keep_kill_step_eq (w : ℤ) (a kp kl : Bool)
    (hpart : (!(kp && kl)) = true ∧ (kp || kl) = true) :
    (if a = true then w else 0) - (if (a && kl) = true then w else 0) =
      if (a && kp) = true then w else 0 := by
  cases a <;> cases kp <;> cases kl <;> simp_all

private theorem cred_step_eq (w : ℤ) (c s : Bool) (hdisj : s = true → c = false) :
    (if c = true then w else 0) + (if s = true then w else 0) =
      if (c || s) = true then w else 0 := by
  cases c <;> cases s <;> simp_all

/-! ### Pure-Kernel Karp 3-Gram Soundness (via `KarpPure66`) -/

private theorem sumWeightsNat_add (ps : List (Nat × List Cond)) (acc : Nat) :
    KarpPure66.sumWeightsNat ps acc = acc + KarpPure66.sumWeightsNat ps 0 := by
  induction ps generalizing acc with
  | nil => simp [KarpPure66.sumWeightsNat]
  | cons p rest ih =>
    simp only [KarpPure66.sumWeightsNat, Nat.zero_add]
    rw [ih (acc + p.1), ih p.1]
    omega

private def evalPosFast (α : Nat → Nat) : List (Nat × List Cond) → Nat
  | [] => 0
  | (w, cs) :: rest => (if condsSatPure α cs then w else 0) + evalPosFast α rest

private theorem evalPosFast_le_sum (α : Nat → Nat) (ps : List (Nat × List Cond)) :
    evalPosFast α ps ≤ KarpPure66.sumWeightsNat ps 0 := by
  induction ps with
  | nil => simp [evalPosFast, KarpPure66.sumWeightsNat]
  | cons p rest ih =>
    simp only [evalPosFast, KarpPure66.sumWeightsNat, Nat.zero_add]
    rw [sumWeightsNat_add rest p.1]
    split <;> omega

private theorem condAllowsVal_of_sat (α : Nat → Nat) (vc : Nat) (cs : List Cond)
    (hsat : condsSatPure α cs = true) :
    KarpPure66.condAllowsVal vc (α vc) cs = true := by
  induction cs with
  | nil => rfl
  | cons cd rest ih =>
    simp only [condsSatPure, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsat
    simp only [KarpPure66.condAllowsVal]
    by_cases h : Nat.beq cd.varCode vc = true
    · have heq : cd.varCode = vc := Nat.eq_of_beq_eq_true h
      simp only [h, ite_true]
      subst heq
      have h1 : Nat.ble cd.lo (α cd.varCode) = true := Nat.ble_eq.mpr hsat.1.1
      have h2 : Nat.ble (α cd.varCode) cd.hi = true := Nat.ble_eq.mpr hsat.1.2
      simp only [h1, h2, Bool.and_self, ite_true]
      exact ih hsat.2
    · have hf : Nat.beq cd.varCode vc = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      exact ih hsat.2

private theorem evalPosFast_le_filter (α : Nat → Nat) (vc : Nat) (ps : List (Nat × List Cond)) :
    evalPosFast α ps ≤ evalPosFast α (KarpPure66.filterKarpAt vc (α vc) ps) := by
  induction ps with
  | nil => simp [evalPosFast, KarpPure66.filterKarpAt]
  | cons p rest ih =>
    simp only [evalPosFast, KarpPure66.filterKarpAt]
    by_cases hsat : condsSatPure α p.2 = true
    · have hall := condAllowsVal_of_sat α vc p.2 hsat
      simp only [hsat, hall, ite_true, evalPosFast]
      omega
    · have hf : condsSatPure α p.2 = false := Bool.eq_false_iff.mpr hsat
      simp only [hf, Bool.false_eq_true, ite_false]
      by_cases hall : KarpPure66.condAllowsVal vc (α vc) p.2 = true
      · simp only [hall, ite_true, evalPosFast, hf, Bool.false_eq_true, ite_false]; omega
      · have hallf : KarpPure66.condAllowsVal vc (α vc) p.2 = false := Bool.eq_false_iff.mpr hall
        simp only [hallf, Bool.false_eq_true, ite_false]; omega

private theorem exceedsCapFast_false_le (cap : Nat) (vars : List Nat) (ps : List (Nat × List Cond))
    (h : KarpPure66.exceedsCapFast cap ps vars = false)
    (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    evalPosFast α ps ≤ cap := by
  induction vars generalizing ps with
  | nil =>
    simp only [KarpPure66.exceedsCapFast, Bool.not_eq_false'] at h
    exact le_trans (evalPosFast_le_sum α ps) (Nat.ble_eq.mp h)
  | cons vc rest ih =>
    simp only [KarpPure66.exceedsCapFast] at h
    by_cases hle : Nat.ble (KarpPure66.sumWeightsNat ps 0) cap = true
    · exact le_trans (evalPosFast_le_sum α ps) (Nat.ble_eq.mp hle)
    · have hlef : Nat.ble (KarpPure66.sumWeightsNat ps 0) cap = false := Bool.eq_false_iff.mpr hle
      simp only [hlef, Bool.false_eq_true, ite_false, Bool.or_eq_false_iff] at h
      have hdom := hα vc
      have hv : α vc = 5 ∨ α vc = 6 ∨ α vc = 7 ∨ α vc = 8 ∨ α vc = 9 := by omega
      rcases hv with h5 | h6 | h7 | h8 | h9
      · exact le_trans (evalPosFast_le_filter α vc ps) (h5 ▸ ih _ h.1.1.1.1)
      · exact le_trans (evalPosFast_le_filter α vc ps) (h6 ▸ ih _ h.1.1.1.2)
      · exact le_trans (evalPosFast_le_filter α vc ps) (h7 ▸ ih _ h.1.1.2)
      · exact le_trans (evalPosFast_le_filter α vc ps) (h8 ▸ ih _ h.1.2)
      · exact le_trans (evalPosFast_le_filter α vc ps) (h9 ▸ ih _ h.2)

private theorem buildInSectorPure_eq_fast (link : List Nat) (ps : List Part3B)
    (hpos : KarpPure66.hasNoNegRules ps = true) (α : Nat → Nat) :
    evalInstList α (buildInSectorPure 10 link 2 ps).1 =
      (evalPosFast α (KarpPure66.buildPosSectorFast link ps) : Int) ∧
    (buildInSectorPure 10 link 2 ps).2 = [] := by
  induction ps with
  | nil => simp [buildInSectorPure, KarpPure66.buildPosSectorFast, evalInstList, evalPosFast]
  | cons p rest ih =>
    simp only [KarpPure66.hasNoNegRules, Bool.and_eq_true, decide_eq_true_eq] at hpos
    obtain ⟨ih1, ih2⟩ := ih hpos.2
    simp only [buildInSectorPure, KarpPure66.buildPosSectorFast]
    cases hfit : fitRulePure 10 link false 2 p with
    | none => exact ⟨ih1, ih2⟩
    | some cs =>
      simp only [hpos.1, ite_true, evalInstList, evalPosFast]
      refine ⟨?_, ih2⟩
      have hw : (p.weight.toNat : Int) = p.weight := Int.toNat_of_nonneg (by omega)
      split_ifs <;> omega

private theorem foldl_add_range (f : ℕ → ℤ) (n : ℕ) (base : ℤ) :
    (List.range n).foldl (fun s i => s + f i) base = base + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing base with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Finset.sum_range_succ]
    omega

private theorem mod_shift_identities {d j : ℕ} (hd9 : 9 ≤ d) (hj : j < d) :
    ((j + 2) % d + d - 2) % d = j ∧
    ((j + 2) % d + d - 1) % d = (j + 1) % d ∧
    ((j + 2) % d + 1) % d = (j + 3) % d ∧
    ((j + 2) % d + 2) % d = (j + 4) % d := by
  have hmod : (j + 2) % d = if j + 2 < d then j + 2 else j + 2 - d := by
    by_cases h : j + 2 < d
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have heq : j + 2 = (j + 2 - d) + d := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmod]
    split_ifs with h
    · have heq : j + 2 + d - 2 = j + d := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have heq : j + 2 - d + d - 2 = j := by omega
      rw [heq, Nat.mod_eq_of_lt hj]
  · have heq : (j + 2) % d + d - 1 = (j + 2) % d + (d - 1) := by omega
    rw [heq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq2 : j + 2 + (d - 1) = (j + 1) + d := by omega
    rw [heq2, Nat.add_mod_right]
  · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem sector_bound_gen (ps : List Part3B)
    (hok : KarpPure66.checkKarpPure ps = true)
    (l0 l1 l2 l3 l4 : ℕ)
    (h0 : 5 ≤ l0 ∧ l0 ≤ 9) (h1 : 5 ≤ l1 ∧ l1 ≤ 9) (h2 : 5 ≤ l2 ∧ l2 ≤ 9)
    (h3 : 5 ≤ l3 ∧ l3 ≤ 9) (h4 : 5 ≤ l4 ∧ l4 ≤ 9)
    (α : ℕ → ℕ) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    (if l2 ≤ 8 then
       evalInstList α (buildInSectorPure 10 [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] 2 ps).1 -
       evalInstList α (buildInSectorPure 10 [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] 2 ps).2
     else 0) ≤
      cp3125Data.getD ((l0 - 5) * 625 + (l1 - 5) * 125 + (l2 - 5) * 25 + (l3 - 5) * 5 + (l4 - 5)) 0 := by
  set a := l0 - 5
  set b := l1 - 5
  set c := l2 - 5
  set dd := l3 - 5
  set e := l4 - 5
  have ha : a < 5 := by omega
  have hb : b < 5 := by omega
  have hc : c < 5 := by omega
  have hdd : dd < 5 := by omega
  have he : e < 5 := by omega
  have hl0 : a + 5 = l0 := by omega
  have hl1 : b + 5 = l1 := by omega
  have hl2 : c + 5 = l2 := by omega
  have hl3 : dd + 5 = l3 := by omega
  have hl4 : e + 5 = l4 := by omega
  have hcpEq := cp3125_eq_cpVal ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨dd, hdd⟩ ⟨e, he⟩
  have hidx : a * 625 + b * 125 + c * 25 + dd * 5 + e < cp3125Data.size := by
    have := hcpEq.1; omega
  have hget : cp3125Data.getD (a * 625 + b * 125 + c * 25 + dd * 5 + e) 0 =
      cpVal ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨dd, hdd⟩ ⟨e, he⟩ :=
    (array_getD_congr_default cp3125Data hidx 0 (-999999)).trans hcpEq.2
  rw [hget]
  by_cases hc8 : l2 ≤ 8
  · rw [if_pos hc8]
    have hc4 : c < 4 := by omega
    simp only [KarpPure66.checkKarpPure, Bool.and_eq_true, List.all_eq_true] at hok
    have hpos : KarpPure66.hasNoNegRules ps = true := hok.1
    have haM : a ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
    have hbM : b ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
    have hcM : c ∈ ([0, 1, 2, 3] : List ℕ) := by simp; omega
    have hdM : dd ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
    have heM : e ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
    have hrun := hok.2 a haM b hbM c hcM dd hdM e heM
    rw [hl0, hl1, hl2, hl3, hl4] at hrun
    obtain ⟨h1eq, h2eq⟩ := buildInSectorPure_eq_fast [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] ps hpos α
    rw [h1eq, h2eq, evalInstList, sub_zero, ← cp3Nat_eq_cpVal ⟨b, hb⟩ ⟨c, hc⟩ ⟨dd, hdd⟩ ⟨a, ha⟩ ⟨e, he⟩]
    dsimp only
    have hleNat : evalPosFast α (KarpPure66.buildPosSectorFast [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] ps) ≤
        KarpPure66.cp3Nat b c dd := by
      cases hsec : KarpPure66.buildPosSectorFast [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] ps with
      | nil => simp [evalPosFast]
      | cons hd tl =>
        rw [hsec] at hrun
        simp only [KarpPure66.runKarp5Gram, Bool.not_eq_true'] at hrun
        exact exceedsCapFast_false_le _ _ _ hrun α hα
    exact Int.ofNat_le.mpr hleNat
  · rw [if_neg hc8]
    exact cpVal_nonneg ⟨b, hb⟩ ⟨c, hc⟩ ⟨dd, hdd⟩ ⟨a, ha⟩ ⟨e, he⟩

private theorem cycSum_ge_of_sector_le (cpArr : Array ℤ) (d : ℕ) (link : List ℕ)
    (f : ℕ → ℤ)
    (hle : ∀ i < d, f i ≤ cpArr.getD
      ((link.getD ((i + d - 2) % d) 5 - 5) * 625 +
       (link.getD ((i + d - 1) % d) 5 - 5) * 125 +
       (link.getD i 5 - 5) * 25 +
       (link.getD ((i + 1) % d) 5 - 5) * 5 +
       (link.getD ((i + 2) % d) 5 - 5)) 0) :
    10 * (6 - (d : ℤ)) + ∑ i ∈ Finset.range d, f i ≤
      (List.range d).foldl (fun s i =>
        let idx := (link.getD ((i + d - 2) % d) 5 - 5) * 625 +
                   (link.getD ((i + d - 1) % d) 5 - 5) * 125 +
                   (link.getD i 5 - 5) * 25 +
                   (link.getD ((i + 1) % d) 5 - 5) * 5 +
                   (link.getD ((i + 2) % d) 5 - 5)
        s + cpArr.getD idx 0) (10 * (6 - (d : ℤ))) := by
  rw [foldl_add_range]
  have hs : ∑ i ∈ Finset.range d, f i ≤
      ∑ i ∈ Finset.range d, cpArr.getD
        ((link.getD ((i + d - 2) % d) 5 - 5) * 625 +
         (link.getD ((i + d - 1) % d) 5 - 5) * 125 +
         (link.getD i 5 - 5) * 25 +
         (link.getD ((i + 1) % d) 5 - 5) * 5 +
         (link.getD ((i + 2) % d) 5 - 5)) 0 :=
    Finset.sum_le_sum fun i hi => hle i (Finset.mem_range.mp hi)
  omega

/-- For any `d ≥ 9` on an `Internally6` map `T'`, `dartNet` is bounded above by the cyclic 5-gram
`cpVal` sum AND `10 * (6 - d) + dartNet ≤ cycSumPure d (linkListOf T' D0)`, eliminating all `d ≥ 15`. -/
theorem dartNet_le_cycSum_and_deg_le_14 {m : ℕ} {T' : SphericalMap m}
    (hI6 : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    (hPos : 0 < 10 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_66 T') D0.fst) :
    let d := T'.graph.degree D0.fst
    let linkL := linkListOf T' D0
    (5 ≤ d ∧ d ≤ 14) ∧ (9 ≤ d → 0 < cycSumPure d linkL) := by
  dsimp only
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  by_cases hd9 : 9 ≤ d
  · have hOut0 : (∑ i ∈ Finset.range d, outTransfer T' ((⇑T'.rotation.next)^[i] D0)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply outTransfer_eq_zero_of_deg_gt_8
      rw [iterate_next_fst]; omega
    have hNetIn : dartNet T' (φ_66 T') D0.fst =
        ∑ i ∈ Finset.range d, outTransfer T' (dartW T' D0 i) := by
      rw [dartNet_eq_sum_sectors T' D0, hOut0, sub_zero]
    let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
    have hlk59 : ∀ u, 5 ≤ lk u ∧ lk u ≤ 9 := fun u => clampedDeg_bounds hI6.minDeg _
    let Lfin (u : ℕ) : Fin 5 := ⟨lk (u % d) - 5, by have := hlk59 (u % d); omega⟩
    have hLper : ∀ u, Lfin (u + d) = Lfin u := fun u => by
      simp only [Lfin, Nat.add_mod_right]
    have hSectorRaw : ∀ i < d,
        outTransfer T' (dartW T' D0 i) ≤
          cp3125Data.getD
            ((lk ((i + d - 2) % d) - 5) * 625 +
             (lk ((i + d - 1) % d) - 5) * 125 +
             (lk i - 5) * 25 +
             (lk ((i + 1) % d) - 5) * 5 +
             (lk ((i + 2) % d) - 5)) 0 := by
      intro i hi
      have hSecEq := outTransfer_inSector_eq_w10 hI6.triangulated hI6.minDeg D0 hd9 hi
      dsimp only at hSecEq
      rw [hSecEq]
      exact sector_bound_gen rules66.toList KarpPure66.karp_pure_kernel_ok
        (lk ((i + d - 2) % d)) (lk ((i + d - 1) % d)) (lk i)
        (lk ((i + 1) % d)) (lk ((i + 2) % d))
        (hlk59 _) (hlk59 _) (hlk59 _) (hlk59 _) (hlk59 _)
        (T'.assignOf D0 _ 10 _)
        (assignOf_bounds hI6.minDeg D0 _ 10 _)
    have hLinkGet : ∀ u < d, (linkListOf T' D0).getD u 5 = lk u := by
      intro u hu
      unfold linkListOf List.getD
      have hu' : u < ((List.range d).map fun j => clampedDeg T' (oneRing T' D0 j)).length := by
        simp [hu]
      rw [List.getElem?_eq_getElem hu']
      simp [lk]
    have hCycBound : 10 * (6 - (d : ℤ)) + dartNet T' (φ_66 T') D0.fst ≤
        cycSumPure d (linkListOf T' D0) := by
      rw [hNetIn]
      exact cycSum_ge_of_sector_le cp3125Data d (linkListOf T' D0)
        (fun i => outTransfer T' (dartW T' D0 i))
        (fun i hi => by
          rw [hLinkGet ((i + d - 2) % d) (Nat.mod_lt _ (by omega)),
              hLinkGet ((i + d - 1) % d) (Nat.mod_lt _ (by omega)),
              hLinkGet i hi,
              hLinkGet ((i + 1) % d) (Nat.mod_lt _ (by omega)),
              hLinkGet ((i + 2) % d) (Nat.mod_lt _ (by omega))]
          exact hSectorRaw i hi)
    have hSectorCpVal : ∀ i < d,
        outTransfer T' (dartW T' D0 i) ≤
          cpVal (Lfin ((i + d - 2) % d)) (Lfin ((i + d - 1) % d))
            (Lfin i) (Lfin ((i + 1) % d)) (Lfin ((i + 2) % d)) := by
      intro i hi
      set a := Lfin ((i + d - 2) % d)
      set b := Lfin ((i + d - 1) % d)
      set c := Lfin i
      set dd := Lfin ((i + 1) % d)
      set e := Lfin ((i + 2) % d)
      have hcp := cp3125_eq_cpVal a b c dd e
      have hidx_lt : a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val < cp3125Data.size := by
        rw [hcp.1]; omega
      have hget0 : cp3125Data.getD (a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val) 0 =
          cpVal a b c dd e := by
        rw [array_getD_congr_default cp3125Data hidx_lt 0 (-999999), hcp.2]
      have hidx_eq :
          (lk ((i + d - 2) % d) - 5) * 625 +
          (lk ((i + d - 1) % d) - 5) * 125 +
          (lk i - 5) * 25 +
          (lk ((i + 1) % d) - 5) * 5 +
          (lk ((i + 2) % d) - 5) =
          a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val := by
        simp only [a, b, c, dd, e, Lfin, Nat.mod_mod, Nat.mod_eq_of_lt hi]
      have hraw := hSectorRaw i hi
      rw [hidx_eq, hget0] at hraw
      exact hraw
    have hNetLeCp : dartNet T' (φ_66 T') D0.fst ≤
        ∑ j ∈ Finset.range d,
          cpVal (Lfin j) (Lfin (j + 1)) (Lfin (j + 2)) (Lfin (j + 3)) (Lfin (j + 4)) := by
      rw [hNetIn]
      have h1 : (∑ i ∈ Finset.range d, outTransfer T' (dartW T' D0 i)) ≤
          ∑ i ∈ Finset.range d,
            cpVal (Lfin ((i + d - 2) % d)) (Lfin ((i + d - 1) % d))
              (Lfin i) (Lfin ((i + 1) % d)) (Lfin ((i + 2) % d)) :=
        Finset.sum_le_sum fun i hi => hSectorCpVal i (Finset.mem_range.mp hi)
      have hbij : (∑ j ∈ Finset.range d,
          cpVal (Lfin j) (Lfin (j + 1)) (Lfin (j + 2)) (Lfin (j + 3)) (Lfin (j + 4))) =
          ∑ i ∈ Finset.range d,
            cpVal (Lfin ((i + d - 2) % d)) (Lfin ((i + d - 1) % d))
              (Lfin i) (Lfin ((i + 1) % d)) (Lfin ((i + 2) % d)) := by
        refine Finset.sum_bij (fun j _ => (j + 2) % d) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro j1 hj1 j2 hj2 heq
          have hj1' : j1 < d := Finset.mem_range.mp hj1
          have hj2' : j2 < d := Finset.mem_range.mp hj2
          have := congrArg (fun x => (x + d - 2) % d) heq
          rwa [(mod_shift_identities hd9 hj1').1, (mod_shift_identities hd9 hj2').1] at this
        · intro i hi
          have hi' : i < d := Finset.mem_range.mp hi
          refine ⟨(i + d - 2) % d, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          have heq : i + d - 2 + 2 = i + d := by omega
          rw [Nat.add_mod ((i + d - 2) % d), Nat.mod_mod, ← Nat.add_mod,
              heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi']
        · intro j hj
          have hj' : j < d := Finset.mem_range.mp hj
          have hLmod : ∀ u, Lfin (u % d) = Lfin u := fun u => by simp [Lfin]
          obtain ⟨h0, h1', h3', h4'⟩ := mod_shift_identities hd9 hj'
          rw [h0, h1', h3', h4', hLmod (j + 1), hLmod (j + 2), hLmod (j + 3), hLmod (j + 4)]
      rwa [hbij]
    have hd14 : d ≤ 14 := by
      by_contra hgt
      have hd15 : 15 ≤ d := by omega
      have hnonpos := (karp_tail_eliminates_deg_ge_15 d hd15 Lfin hLper _ hNetLeCp).2
      omega
    exact ⟨⟨hd5, hd14⟩, fun _ => by omega⟩
  · exact ⟨⟨hd5, by omega⟩, fun h => absurd h hd9⟩

/-! ## 4. Canonical Word Completeness (`expectedWordsPure`) & Shard Extraction -/

private theorem list_take_succ_getD :
    ∀ (l : List ℕ) (k : ℕ), k < l.length →
      l.take (k + 1) = l.take k ++ [l.getD k 0]
  | [], _, hk => by simp at hk
  | x :: xs, 0, _ => by simp
  | x :: xs, k + 1, hk => by
    simp only [List.length_cons] at hk
    simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
    rw [list_take_succ_getD xs k (by omega)]

private theorem list_take_getD_eq :
    ∀ (l : List ℕ) (k j : ℕ), j < k → (l.take k).getD j 5 = l.getD j 5
  | [], _, _, _ => by simp
  | x :: xs, 0, _, hj => by omega
  | x :: xs, k + 1, 0, _ => by simp
  | x :: xs, k + 1, j + 1, hj => by
    simp only [List.take_succ_cons, List.getD_cons_succ]
    exact list_take_getD_eq xs k j (by omega)

private theorem canon_head_le_all {w : List ℕ} (hcan : isCanonLinkPure w = true)
    {k : ℕ} (hk : k < w.length) : w.getD 0 0 ≤ w.getD k 0 := by
  unfold isCanonLinkPure at hcan
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcan
  have hr := (hcan k hk).1
  rcases w with _ | ⟨w0, ws⟩
  · simp at hk
  · simp only [List.length_cons] at hk hr
    rw [List.range_succ_eq_map, List.map_cons] at hr
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hk] at hr
    by_contra hgt
    simp only [List.getD_cons_zero] at hgt
    have hlt : (w0 :: ws).getD k 0 < w0 := by omega
    have hcmp : compare ((w0 :: ws).getD k 0) w0 = .lt := Nat.compare_eq_lt.mpr hlt
    unfold cmpLexList at hr
    rw [hcmp] at hr
    simp at hr

theorem mem_genCanonLinksPure {d : ℕ} {w : List ℕ}
    (hd : 0 < d) (hlen : w.length = d)
    (h59 : ∀ u < d, 5 ≤ w.getD u 0 ∧ w.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure w = true) :
    w ∈ genCanonLinksPure d := by
  have hgo : ∀ rem k, k + rem = d → w ∈ genCanonLinksPure.go rem (w.take k) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk
      have hk_eq : k = w.length := by omega
      rw [hk_eq, List.take_length]
      unfold genCanonLinksPure.go
      simp [hcan]
    | succ rem ih =>
      intro k hk
      have hk_lt : k < d := by omega
      unfold genCanonLinksPure.go
      rw [List.mem_flatMap]
      refine ⟨w.getD k 0, ?_, ?_⟩
      · rw [List.mem_filter]
        have hvk := h59 k hk_lt
        have hmem59 : w.getD k 0 ∈ ([5, 6, 7, 8, 9] : List ℕ) := by
          rcases (show w.getD k 0 = 5 ∨ w.getD k 0 = 6 ∨ w.getD k 0 = 7 ∨
                  w.getD k 0 = 8 ∨ w.getD k 0 = 9 by omega) with h | h | h | h | h <;>
            (rw [h]; decide)
        refine ⟨hmem59, decide_eq_true_eq.mpr ?_⟩
        by_cases hk0 : k = 0
        · subst hk0
          dsimp only [List.take_zero, List.head?_nil]
          exact hvk.1
        · rcases hw : w with _ | ⟨w0, ws⟩
          · rw [hw] at hlen; simp at hlen; omega
          · rcases k with _ | k'
            · omega
            · simp only [List.take_succ_cons, List.head?_cons]
              have hle := canon_head_le_all (hw ▸ hcan) (by rw [hw] at hlen; omega : k' + 1 < (w0 :: ws).length)
              simpa [hw] using hle
      · rw [← list_take_succ_getD w k (by omega)]
        exact ih (k + 1) (by omega)
  simpa [genCanonLinksPure] using hgo d 0 (Nat.zero_add d)

theorem cycSumPure_le_partialBoundPure {d : ℕ} {w : List ℕ}
    (hd9 : 9 ≤ d) (hlen : w.length = d)
    (h59 : ∀ u < d, 5 ≤ w.getD u 5 ∧ w.getD u 5 ≤ 9)
    {k : ℕ} (hk : k ≤ d) :
    cycSumPure d w ≤ partialBoundPure d emaxC10 cpMaxGlobal (w.take k) := by
  delta cycSumPure partialBoundPure
  have htakeLen : (w.take k).length = k := by simp [hlen, hk]
  dsimp only
  rw [htakeLen, foldl_add_range, foldl_add_range]
  have hsum :
      (∑ i ∈ Finset.range d,
        cp3125Data.getD
          ((w.getD ((i + d - 2) % d) 5 - 5) * 625 +
           (w.getD ((i + d - 1) % d) 5 - 5) * 125 +
           (w.getD i 5 - 5) * 25 +
           (w.getD ((i + 1) % d) 5 - 5) * 5 +
           (w.getD ((i + 2) % d) 5 - 5)) 0) ≤
      ∑ i ∈ Finset.range d,
        (if (2 ≤ i && i + 2 < k) = true then
           cp3125Data.getD
             (((w.take k).getD (i - 2) 5 - 5) * 625 +
              ((w.take k).getD (i - 1) 5 - 5) * 125 +
              ((w.take k).getD i 5 - 5) * 25 +
              ((w.take k).getD (i + 1) 5 - 5) * 5 +
              ((w.take k).getD (i + 2) 5 - 5)) 0
         else if i < k then
           emaxC10.getD ((w.take k).getD i 5) 0
         else cpMaxGlobal) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i < d := Finset.mem_range.mp hi
    have ha : w.getD ((i + d - 2) % d) 5 - 5 < 5 := by
      have := h59 ((i + d - 2) % d) (Nat.mod_lt _ (by omega)); omega
    have hb : w.getD ((i + d - 1) % d) 5 - 5 < 5 := by
      have := h59 ((i + d - 1) % d) (Nat.mod_lt _ (by omega)); omega
    have hc : w.getD i 5 - 5 < 5 := by have := h59 i hi'; omega
    have hdd : w.getD ((i + 1) % d) 5 - 5 < 5 := by
      have := h59 ((i + 1) % d) (Nat.mod_lt _ (by omega)); omega
    have he : w.getD ((i + 2) % d) 5 - 5 < 5 := by
      have := h59 ((i + 2) % d) (Nat.mod_lt _ (by omega)); omega
    have hbds := cpMax_bounds ha hb hc hdd he
    by_cases hfull : (decide (2 ≤ i) && decide (i + 2 < k)) = true
    · rw [if_pos hfull]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfull
      have hm2 : (i + d - 2) % d = i - 2 := by
        rw [show i + d - 2 = (i - 2) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm1 : (i + d - 1) % d = i - 1 := by
        rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hp1 : (i + 1) % d = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hp2 : (i + 2) % d = i + 2 := Nat.mod_eq_of_lt (by omega)
      rw [hm2, hm1, hp1, hp2,
          list_take_getD_eq w k (i - 2) (by omega),
          list_take_getD_eq w k (i - 1) (by omega),
          list_take_getD_eq w k i (by omega),
          list_take_getD_eq w k (i + 1) (by omega),
          list_take_getD_eq w k (i + 2) (by omega)]
    · rw [if_neg hfull]
      by_cases hik : i < k
      · rw [if_pos hik, list_take_getD_eq w k i hik]
        have hc5 : (w.getD i 5 - 5) + 5 = w.getD i 5 := by have := h59 i hi'; omega
        rw [← hc5]; exact hbds.1
      · rw [if_neg hik]; exact le_trans hbds.1 hbds.2
  omega

theorem mem_genCplusWordsPure {d : ℕ} {w : List ℕ}
    (hd9 : 9 ≤ d) (hlen : w.length = d)
    (h59 : ∀ u < d, 5 ≤ w.getD u 0 ∧ w.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure w = true)
    (hcyc : 0 < cycSumPure d w) :
    w ∈ genCplusWordsPure d := by
  have h59_5 : ∀ u < d, 5 ≤ w.getD u 5 ∧ w.getD u 5 ≤ 9 := by
    intro u hu
    have hu' : u < w.length := by omega
    have heq : w.getD u 5 = w.getD u 0 := by unfold List.getD; simp [hu']
    rw [heq]; exact h59 u hu
  have hemaxEq : (Array.ofFn (n := 10) fun ⟨c, _⟩ =>
      if 5 ≤ c && c ≤ 9 then cpMaxAtCenter c else 0) = emaxC10 := by
    delta emaxC10; rfl
  have hgo : ∀ rem k, k + rem = d →
      w ∈ genCplusWordsPure.go d emaxC10 cpMaxGlobal rem (w.take k) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk
      have hk_eq : k = w.length := by omega
      rw [hk_eq, List.take_length]
      unfold genCplusWordsPure.go
      simp [hcan, hcyc]
    | succ rem ih =>
      intro k hk
      have hk_lt : k < d := by omega
      unfold genCplusWordsPure.go
      rw [List.mem_flatMap]
      refine ⟨w.getD k 0, ?_, ?_⟩
      · rw [List.mem_filter]
        have hvk := h59 k hk_lt
        have hmem59 : w.getD k 0 ∈ ([5, 6, 7, 8, 9] : List ℕ) := by
          rcases (show w.getD k 0 = 5 ∨ w.getD k 0 = 6 ∨ w.getD k 0 = 7 ∨
                  w.getD k 0 = 8 ∨ w.getD k 0 = 9 by omega) with h | h | h | h | h <;>
            (rw [h]; decide)
        refine ⟨hmem59, decide_eq_true_eq.mpr ?_⟩
        by_cases hk0 : k = 0
        · subst hk0
          dsimp only [List.take_zero, List.head?_nil]
          exact hvk.1
        · rcases hw : w with _ | ⟨w0, ws⟩
          · rw [hw] at hlen; simp at hlen; omega
          · rcases k with _ | k'
            · omega
            · simp only [List.take_succ_cons, List.head?_cons]
              have hle := canon_head_le_all (hw ▸ hcan) (by rw [hw] at hlen; omega : k' + 1 < (w0 :: ws).length)
              simpa [hw] using hle
      · rw [← list_take_succ_getD w k (by omega)]
        have hpb := cycSumPure_le_partialBoundPure hd9 hlen h59_5 (show k + 1 ≤ d by omega)
        have hpb0 : partialBoundPure d emaxC10 cpMaxGlobal (w.take (k + 1)) > 0 := by omega
        simp only [hpb0, decide_true, ite_true]
        exact ih (k + 1) (by omega)
  delta genCplusWordsPure
  dsimp only
  rw [hemaxEq]
  exact hgo d 0 (Nat.zero_add d)

theorem verifyWordsLoopPure_mem (d : ℕ) (bs : ByteArray) :
    ∀ (words : List (List ℕ)) (pos : ℕ),
      verifyWordsLoopPure d bs words pos = true →
      ∀ w ∈ words, ∃ embs, verifyWordPure d w embs = true
  | [], _, _, _, hw => by cases hw
  | expLink :: rest, pos, hok, w, hw => by
    unfold verifyWordsLoopPure at hok
    cases hr1 : readNatsPure d bs pos with
    | none => rw [hr1] at hok; cases hok
    | some p1 =>
      rcases p1 with ⟨lk, pos1⟩
      rw [hr1] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, hok2⟩ := hok
      cases hr2 : readHex3 bs pos1 with
      | none => rw [hr2] at hok2; cases hok2
      | some nEmbs =>
        rw [hr2] at hok2
        dsimp only at hok2
        cases hr3 : parseEmbsListPure nEmbs bs (pos1 + 3) with
        | none => rw [hr3] at hok2; cases hok2
        | some p2 =>
          rcases p2 with ⟨embs, pos2⟩
          rw [hr3] at hok2
          simp only [Bool.and_eq_true] at hok2
          rcases List.mem_cons.mp hw with rfl | hrest
          · exact ⟨embs, hok2.1⟩
          · exact verifyWordsLoopPure_mem d bs rest pos2 hok2.2 w hrest

private theorem verifyWordAutoPure_sound (d : ℕ) (w : List ℕ)
    (h : verifyWordAutoPure d w = true) :
    ∃ embs, verifyWordPure d w embs = true := by
  delta verifyWordAutoPure at h
  rcases hUb : buildUbPure d w with ⟨plusL, minusL⟩
  rw [hUb] at h
  dsimp only at h
  by_cases hEarly : (10 * (6 - (d : ℤ)) + sumIntList (plusL.map (·.weight)) -
      sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight)) ≤ 0)
  · refine ⟨[], ?_⟩
    delta verifyWordPure
    rw [hUb]
    dsimp only
    rw [if_pos hEarly]
  · rw [if_neg hEarly] at h
    exact ⟨find2BallEmbsPure d w, h⟩

theorem extractShardMode_of_ok (useCached : Bool) (d : ℕ) (hex : String) {w : List ℕ}
    (hw : w ∈ expectedWordsPure d) (hsh : verifyShardPureMode useCached d hex = true) :
    ∃ embs, verifyWordPure d w embs = true := by
  delta verifyShardPureMode at hsh
  dsimp only at hsh
  by_cases hc : (!useCached) = true
  · rw [if_pos hc] at hsh
    exact verifyWordAutoPure_sound d w (List.all_eq_true.mp hsh w hw)
  · rw [if_neg hc] at hsh
    cases hr : readHex6 hex.toUTF8 0 with
    | none => rw [hr] at hsh; cases hsh
    | some nWords =>
      rw [hr] at hsh
      simp only [Bool.and_eq_true] at hsh
      exact verifyWordsLoopPure_mem d hex.toUTF8 (expectedWordsPure d) 6 hsh.2 w hw

private theorem extractShard_of_ok (d : ℕ) (hex : String) {w : List ℕ}
    (hw : w ∈ expectedWordsPure d) (hsh : verifyShardPure d hex = true) :
    ∃ embs, verifyWordPure d w embs = true :=
  extractShardMode_of_ok useHardcodedShardCerts d hex hw hsh

theorem exists_embs_of_mem_expected {d : ℕ} {w : List ℕ}
    (hd5 : 5 ≤ d) (hd14 : d ≤ 14) (hw : w ∈ expectedWordsPure d) :
    ∃ embs, verifyWordPure d w embs = true := by
  rcases (show d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨
          d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact extractShard_of_ok 5 certHexD05 hw certPure_d05_ok
  · exact extractShard_of_ok 6 certHexD06 hw certPure_d06_ok
  · exact extractShard_of_ok 7 certHexD07 hw certPure_d07_ok
  · exact extractShard_of_ok 8 certHexD08 hw certPure_d08_ok
  · exact extractShard_of_ok 9 certHexD09 hw certPure_d09_ok
  · exact extractShard_of_ok 10 certHexD10 hw certPure_d10_ok
  · exact extractShard_of_ok 11 certHexD11 hw certPure_d11_ok
  · exact extractShard_of_ok 12 certHexD12 hw certPure_d12_ok
  · exact extractShard_of_ok 13 certHexD13 hw certPure_d13_ok
  · exact extractShard_of_ok 14 certHexD14 hw certPure_d14_ok

/-! ## 5. `verifyWordPure_sound` (`dfsPure` Induction) & Main Theorems -/

private theorem buildOutSectorPure_nonneg (d : ℕ) (link : List ℕ) (p : Part3B) :
    ∀ is, (∀ I ∈ (buildOutSectorPure d link p is).1, 0 ≤ I.weight) ∧
          (∀ I ∈ (buildOutSectorPure d link p is).2, 0 ≤ I.weight)
  | [] => by simp [buildOutSectorPure]
  | i :: is => by
    have ih := buildOutSectorPure_nonneg d link p is
    unfold buildOutSectorPure
    rcases h : buildOutSectorPure d link p is with ⟨pl, ml⟩
    rw [h] at ih
    cases fitRulePure d link true i p with
    | none => exact ih
    | some cs =>
      by_cases hw : p.weight > 0
      · simp only [hw, ite_true, List.mem_cons]
        exact ⟨ih.1, fun I hI => hI.elim (fun heq => by rw [heq]; dsimp only; omega) (ih.2 I)⟩
      · simp only [hw, ite_false, List.mem_cons]
        exact ⟨fun I hI => hI.elim (fun heq => by rw [heq]; dsimp only; omega) (ih.1 I), ih.2⟩

private theorem buildOutAllPure_nonneg (d : ℕ) (link : List ℕ) :
    ∀ ps, (∀ I ∈ (buildOutAllPure d link ps).1, 0 ≤ I.weight) ∧
          (∀ I ∈ (buildOutAllPure d link ps).2, 0 ≤ I.weight)
  | [] => by simp [buildOutAllPure]
  | p :: ps => by
    have h1 := buildOutSectorPure_nonneg d link p (List.range d)
    have h2 := buildOutAllPure_nonneg d link ps
    unfold buildOutAllPure
    rcases hb1 : buildOutSectorPure d link p (List.range d) with ⟨p1, m1⟩
    rcases hb2 : buildOutAllPure d link ps with ⟨p2, m2⟩
    rw [hb1] at h1; rw [hb2] at h2
    simp only [List.mem_append]
    exact ⟨fun I h => h.elim (h1.1 I) (h2.1 I), fun I h => h.elim (h1.2 I) (h2.2 I)⟩

private theorem buildInSectorPure_nonneg (d : ℕ) (link : List ℕ) (i : ℕ) :
    ∀ ps, (∀ I ∈ (buildInSectorPure d link i ps).1, 0 ≤ I.weight) ∧
          (∀ I ∈ (buildInSectorPure d link i ps).2, 0 ≤ I.weight)
  | [] => by simp [buildInSectorPure]
  | p :: ps => by
    have ih := buildInSectorPure_nonneg d link i ps
    unfold buildInSectorPure
    rcases h : buildInSectorPure d link i ps with ⟨pl, ml⟩
    rw [h] at ih
    cases fitRulePure d link false i p with
    | none => exact ih
    | some cs =>
      by_cases hw : p.weight > 0
      · simp only [hw, ite_true, List.mem_cons]
        exact ⟨fun I hI => hI.elim (fun heq => by rw [heq]; dsimp only; omega) (ih.1 I), ih.2⟩
      · simp only [hw, ite_false, List.mem_cons]
        exact ⟨ih.1, fun I hI => hI.elim (fun heq => by rw [heq]; dsimp only; omega) (ih.2 I)⟩

private theorem buildInAllGen_nonneg (ps : List Part3B) (d : ℕ) (link : List ℕ) :
    ∀ is, (∀ I ∈ (buildInAllGen ps d link is).1, 0 ≤ I.weight) ∧
          (∀ I ∈ (buildInAllGen ps d link is).2, 0 ≤ I.weight)
  | [] => by simp [buildInAllGen]
  | i :: is => by
    have h1 := buildInSectorPure_nonneg d link i ps
    have h2 := buildInAllGen_nonneg ps d link is
    unfold buildInAllGen
    rcases hb1 : buildInSectorPure d link i ps with ⟨p1, m1⟩
    rcases hb2 : buildInAllGen ps d link is with ⟨p2, m2⟩
    rw [hb1] at h1; rw [hb2] at h2
    simp only [List.mem_append]
    exact ⟨fun I h => h.elim (h1.1 I) (h2.1 I), fun I h => h.elim (h1.2 I) (h2.2 I)⟩

private theorem buildUbGen_nonneg (ps : List Part3B) (d : ℕ) (link : List ℕ) :
    (∀ I ∈ (buildUbGen ps d link).1, 0 ≤ I.weight) ∧
    (∀ I ∈ (buildUbGen ps d link).2, 0 ≤ I.weight) := by
  unfold buildUbGen
  have ho : (∀ I ∈ (if 5 ≤ d && d ≤ 8 then buildOutAllPure d link ps else ([], [])).1, 0 ≤ I.weight) ∧
            (∀ I ∈ (if 5 ≤ d && d ≤ 8 then buildOutAllPure d link ps else ([], [])).2, 0 ≤ I.weight) := by
    split_ifs
    · exact buildOutAllPure_nonneg d link ps
    · simp
  have hi := buildInAllGen_nonneg ps d link (List.range d)
  rcases hbo : (if 5 ≤ d && d ≤ 8 then buildOutAllPure d link ps else ([], [])) with ⟨po, mo⟩
  rcases hbi : buildInAllGen ps d link (List.range d) with ⟨pi, mi⟩
  rw [hbo] at ho; rw [hbi] at hi
  simp only [List.mem_append]
  exact ⟨fun I h => h.elim (ho.1 I) (hi.1 I), fun I h => h.elim (ho.2 I) (hi.2 I)⟩

private theorem evalInstList_le_sumIntList (α : ℕ → ℕ) :
    ∀ (l : List InstPure), (∀ I ∈ l, 0 ≤ I.weight) →
      evalInstList α l ≤ sumIntList (l.map (·.weight))
  | [], _ => by simp [evalInstList, sumIntList]
  | I :: rest, h => by
    have hI := h I List.mem_cons_self
    have hrest := evalInstList_le_sumIntList α rest (fun J hJ => h J (List.mem_cons_of_mem _ hJ))
    simp only [evalInstList, List.map_cons, sumIntList]
    split_ifs <;> omega

private theorem sumIntList_filter_isEmpty_le_evalInstList (α : ℕ → ℕ) :
    ∀ (l : List InstPure), (∀ I ∈ l, 0 ≤ I.weight) →
      sumIntList ((l.filter (·.conds.isEmpty)).map (·.weight)) ≤ evalInstList α l
  | [], _ => by simp [evalInstList, sumIntList]
  | I :: rest, h => by
    have hI := h I List.mem_cons_self
    have hrest := sumIntList_filter_isEmpty_le_evalInstList α rest
      (fun J hJ => h J (List.mem_cons_of_mem _ hJ))
    simp only [List.filter_cons, evalInstList]
    cases hemp : I.conds.isEmpty
    · simp only [Bool.false_eq_true, ite_false]
      split_ifs <;> omega
    · have hc : I.conds = [] := List.isEmpty_iff.mp hemp
      have hsat : condsSatPure α I.conds = true := by simp [hc, condsSatPure]
      simp only [ite_true, List.map_cons, sumIntList, hsat]
      omega

theorem verifyEmbPure_req_bounds {d : ℕ} {link : List ℕ}
    {cfgsById : Array (Option ConfigSpec)} {ec : EmbCert} {reqs : List (ℕ × ℕ)}
    (hd15 : d ≤ 15)
    (hemb : verifyEmbPure d link cfgsById ec = some reqs)
    {vc degReq : ℕ} (hmem : (vc, degReq) ∈ reqs) :
    ((100 ≤ vc ∧ vc < 200) ∨ (200 ≤ vc ∧ vc < 300)) ∧ (5 ≤ degReq ∧ degReq ≤ 8) := by
  unfold verifyEmbPure at hemb
  cases hcfg : cfgsById[ec.cfgId]? with
  | none => rw [hcfg] at hemb; cases hemb
  | some optCfg =>
    cases optCfg with
    | none => rw [hcfg] at hemb; cases hemb
    | some cfg =>
      rw [hcfg] at hemb
      dsimp only at hemb
      split_ifs at hemb with hok
      simp only [Option.some.injEq] at hemb
      rw [← hemb, List.mem_filterMap] at hmem
      obtain ⟨a, ha_range, hreq⟩ := hmem
      have ha_lt : a < cfg.m := List.mem_range.mp ha_range
      -- Extract (rfOpts.getD a none).isSome = true from hok
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
      have hrfSome : (((List.range cfg.m).map fun a' =>
          rfRowPure d (buildZPure d link).length link (buildZPure d link)
            (walkRightPure (buildZPure d link).length
              (isPinchPure d (buildZPure d link) ec.phi.toList cfg.deg.toList cfg.m)
              (buildZPure d link).length)
            a' (ec.phi.toList.getD a' 999999) (cfg.deg.toList.getD a' 0)).getD a none).isSome = true :=
        (hok.1.1.2 a ha_lt).1.1.1.1
      have hmapGet : ∀ (f : ℕ → Option (List ℕ)),
          ((List.range cfg.m).map f).getD a none = f a := by
        intro f
        unfold List.getD
        have ha' : a < ((List.range cfg.m).map f).length := by simp [ha_lt]
        rw [List.getElem?_eq_getElem ha']; simp
      rw [hmapGet] at hrfSome
      set hv := ec.phi.toList.getD a 999999
      set g := cfg.deg.toList.getD a 0
      unfold reqOfHvPure at hreq
      by_cases h1 : (decide (1 + d ≤ hv) && decide (hv < 1 + 2 * d)) = true
      · rw [if_pos h1] at hreq
        simp only [Option.some.injEq, Prod.mk.injEq] at hreq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        unfold rfRowPure at hrfSome
        rw [if_neg (by rw [beq_iff_eq]; omega),
            if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
            if_pos (by simp [h1.1, h1.2])] at hrfSome
        by_cases hg58 : (decide (5 ≤ g) && decide (g ≤ 8)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg58
          exact ⟨Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
        · rw [if_neg hg58] at hrfSome; simp at hrfSome
      · rw [if_neg h1] at hreq
        by_cases h2 : (decide (1 + 2 * d ≤ hv) && decide (hv < 1 + 5 * d)) = true
        · rw [if_pos h2] at hreq
          simp only [Option.some.injEq, Prod.mk.injEq] at hreq
          have h2Num := h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2Num
          unfold rfRowPure at hrfSome
          rw [if_neg (by rw [beq_iff_eq]; omega),
              if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
              if_neg h1, if_pos h2] at hrfSome
          by_cases hg58 : (decide (5 ≤ g) && decide (g ≤ 8)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg58
            exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
          · rw [if_neg hg58] at hrfSome; simp at hrfSome
        · rw [if_neg h2] at hreq; cases hreq

private theorem list_find?_eq_some_pred {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.find?_cons] at h
    cases hp : p x
    · rw [hp] at h; exact list_find?_eq_some_pred h
    · rw [hp, Option.some.injEq] at h; subst h; exact hp

set_option maxHeartbeats 600000 in
/-- Core soundness of `dfsPure` given `checkWordMasksSpec = true` and `0 < base + evalPlus - evalMinus`. -/
theorem dfsPure_sound_of_spec
    (d : ℕ) (linkL : List ℕ) (plusL minusL : List InstPure) (embs : List EmbCert)
    (vars : Array ℕ) (classes : Array (Array (Array ℕ)))
    (wPlus : Array ℤ) (initPlusSum : ℤ) (initAliveP : Mask256)
    (keepPlus killPlus : Array (Array Mask256))
    (wMinus : Array ℤ) (initSureMinus : ℤ) (initAliveM : UInt64)
    (finishM : Array UInt64) (keepMinus : Array (Array UInt64))
    (initAliveR : Mask128) (readyEmb : Array Mask128) (keepEmb : Array (Array Mask128))
    (base : ℤ) (α : ℕ → ℕ) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < base + evalInstList α plusL - evalInstList α minusL)
    (hSpec : checkWordMasksSpec d linkL plusL minusL embs vars classes
      wPlus initPlusSum initAliveP keepPlus killPlus
      wMinus initSureMinus initAliveM finishM keepMinus
      initAliveR readyEmb keepEmb = true)
    (hDfs : dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
      vars.size 0 initPlusSum initSureMinus initAliveP initAliveM initAliveR = true) :
    ∃ (ec : EmbCert) (reqPure : List (ℕ × ℕ)),
      verifyEmbPure d linkL activeCfgs633 ec = some reqPure ∧
      (∀ vc degReq, (vc, degReq) ∈ reqPure → α vc = degReq) := by
  have hS := hSpec
  unfold checkWordMasksSpec at hS
  have h19 := (Bool.and_eq_true _ _).mp hS
  have h1_18 := h19.1
  have hReadyAll := h19.2
  clear hS h19 hSpec
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h1_18
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnP256, hnM64⟩, hnR128⟩, hclsSz⟩, hwPsz⟩, hwMsz⟩,
    hkpSz⟩, hklSz⟩, hfinSz⟩, hkmSz⟩, hrdySz⟩, hkeSz⟩, hinitP⟩, hinitM⟩,
    hinitAliveP⟩, hwPlusSpec⟩, hStepCls⟩, hStepM⟩ := h1_18
  set nv := vars.size
  set nP := plusL.length
  set nM := minusL.length
  -- Choose branch b_k < nb containing α (vars.getD k 999999)
  let branchAt (k : ℕ) : ℕ :=
    ((List.range ((classes.getD k #[]).size)).find? fun b =>
      decide (α (vars.getD k 999999) ∈ ((classes.getD k #[]).getD b #[]).toList)).getD 0
  have hbranch : ∀ k < nv,
      branchAt k < (classes.getD k #[]).size ∧
      (classes.getD k #[]).size ≤ 5 ∧
      α (vars.getD k 999999) ∈ ((classes.getD k #[]).getD (branchAt k) #[]).toList := by
    intro k hk
    have hc := hStepCls k hk
    have hnb5 : (classes.getD k #[]).size ≤ 5 := hc.1.1.1.1.1.1.2
    have hcov := hc.1.1.1.1.1.2 (α (vars.getD k 999999)) (by
      have hb := hα (vars.getD k 999999)
      rcases (show α (vars.getD k 999999) = 5 ∨ α (vars.getD k 999999) = 6 ∨
              α (vars.getD k 999999) = 7 ∨ α (vars.getD k 999999) = 8 ∨
              α (vars.getD k 999999) = 9 by omega) with h | h | h | h | h <;> (rw [h]; decide))
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hcov
    have hexists : ((List.range ((classes.getD k #[]).size)).find? fun b =>
        decide (α (vars.getD k 999999) ∈ ((classes.getD k #[]).getD b #[]).toList)).isSome = true := by
      rw [List.find?_isSome]
      obtain ⟨b, hb_lt, hmem⟩ := hcov
      exact ⟨b, List.mem_range.mpr hb_lt, decide_eq_true_eq.mpr hmem⟩
    obtain ⟨b, hfind⟩ := Option.isSome_iff_exists.mp hexists
    have hb_mem : b ∈ List.range ((classes.getD k #[]).size) := List.mem_of_find?_eq_some hfind
    have hpred_b := list_find?_eq_some_pred hfind
    have hb_pred : α (vars.getD k 999999) ∈ ((classes.getD k #[]).getD b #[]).toList :=
      decide_eq_true_eq.mp hpred_b
    have hbr_eq : branchAt k = b := by dsimp only [branchAt]; rw [hfind]; rfl
    rw [hbr_eq]
    exact ⟨List.mem_range.mp hb_mem, hnb5, hb_pred⟩
  -- Deterministic trajectory along branchAt
  let alivePAt := trajAliveP initAliveP keepPlus branchAt
  let aliveMAt := trajAliveM initAliveM keepMinus branchAt
  let aliveRAt := trajAliveR initAliveR keepEmb branchAt
  let credMAt := trajCredM minusL initAliveM keepMinus finishM branchAt
  -- Propagate bits along alivePAt, aliveMAt, aliveRAt
  have haliveP_oob : ∀ k t, nP ≤ t → t < 256 → testBit256 (alivePAt k) t = false := by
    intro k
    induction k with
    | zero =>
      intro t hge hlt
      have h := hinitAliveP t hlt
      simp [show ¬ t < nP by omega] at h; exact h
    | succ k ih =>
      intro t hge hlt
      dsimp only [alivePAt, trajAliveP]
      rw [testBit256_and, ih t hge hlt, Bool.false_and]
  have haliveP_sat : ∀ k ≤ nv, ∀ t < nP,
      condsSatPure α (plusL.getD t default).conds = true →
      testBit256 (alivePAt k) t = true := by
    intro k
    induction k with
    | zero =>
      intro _ t ht _
      simp only [alivePAt, trajAliveP]
      simpa [ht] using hinitAliveP t (by omega)
    | succ k ih =>
      intro hk t ht hsat
      have hk_lt : k < nv := by omega
      have hprev := ih (by omega) t ht hsat
      dsimp only [alivePAt, trajAliveP]
      rw [testBit256_and, hprev, Bool.true_and]
      obtain ⟨hbk_lt, _, hval_mem⟩ := hbranch k hk_lt
      have hrow := (hStepCls k hk_lt).2 (branchAt k) hbk_lt t ht
      rcases hrow with ⟨⟨_, hOr⟩, hKillSound⟩
      cases hdt : testBit256 ((killPlus.getD k #[]).getD (branchAt k) Mask256.zero) t
      · rw [hdt, Bool.or_false] at hOr; exact hOr
      · rw [hdt] at hKillSound
        simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq, List.all_eq_true] at hKillSound
        obtain ⟨cd, hcd_mem, hvc_eq, hallS⟩ := hKillSound
        have hbad := hallS (α (vars.getD k 999999)) hval_mem
        simp only [condsSatPure, List.all_eq_true, decide_eq_true_eq] at hsat
        have hgood := hsat cd hcd_mem
        rw [hvc_eq] at hgood
        rw [decide_eq_true hgood.1, decide_eq_true hgood.2] at hbad
        cases hbad
  have haliveM_init : ∀ k t, testBit64 (aliveMAt k) t = true → testBit64 initAliveM t = true := by
    intro k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro t h
      dsimp only [aliveMAt, trajAliveM] at h
      rw [testBit64_and, Bool.and_eq_true] at h
      exact ih t h.1
  have haliveM_keep : ∀ k j t, j < k →
      testBit64 (aliveMAt k) t = true →
      testBit64 ((keepMinus.getD j #[]).getD (branchAt j) 0) t = true := by
    intro k
    induction k with
    | zero => intro _ _ hj; omega
    | succ k ih =>
      intro j t hj h
      dsimp only [aliveMAt, trajAliveM] at h
      rw [testBit64_and, Bool.and_eq_true] at h
      by_cases hjk : j = k
      · subst hjk; exact h.2
      · exact ih j t (by omega) h.1
  have haliveM_oob : ∀ k t, nM ≤ t → t < 64 → testBit64 (aliveMAt k) t = false := by
    intro k t hge hlt
    cases hb : testBit64 (aliveMAt k) t
    · rfl
    · have h0 := haliveM_init k t hb
      have hm := hStepM t hlt
      rw [if_pos hge] at hm
      simp [h0] at hm
  have haliveR_keep : ∀ k j r, j < k →
      testBit128 (aliveRAt k) r = true →
      testBit128 ((keepEmb.getD j #[]).getD (branchAt j) Mask128.zero) r = true := by
    intro k
    induction k with
    | zero => intro _ _ hj; omega
    | succ k ih =>
      intro j r hj h
      dsimp only [aliveRAt, trajAliveR] at h
      rw [testBit128_and, Bool.and_eq_true] at h
      by_cases hjk : j = k
      · subst hjk; exact h.2
      · exact ih j r (by omega) h.1
  have hcred_sat : ∀ k ≤ nv, ∀ t < nM,
      credMAt k t = true → condsSatPure α (minusL.getD t default).conds = true := by
    intro k
    induction k with
    | zero =>
      intro _ t _ h
      dsimp only [credMAt, trajCredM] at h
      rw [List.isEmpty_iff] at h
      unfold condsSatPure; rw [h]; rfl
    | succ k ih =>
      intro hk t ht h
      have hk_lt : k < nv := by omega
      dsimp only [credMAt, trajCredM] at h
      rw [Bool.or_eq_true, testBit64_and, Bool.and_eq_true] at h
      rcases h with hprev | ⟨haliveNext, hfinK⟩
      · exact ih (by omega) t ht hprev
      · have h0 := haliveM_init (k + 1) t haliveNext
        have hm := hStepM t (by omega)
        rw [if_neg (by omega)] at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
        have hmBranch := hm.2
        by_cases hemp : (minusL.getD t default).conds.isEmpty = true
        · rw [if_pos hemp] at hmBranch; simp [h0] at hmBranch
        · rw [if_neg hemp] at hmBranch
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq] at hmBranch
          have hfinSpec := hmBranch.2 k ⟨hk_lt, hfinK⟩
          simp only [condsSatPure, List.all_eq_true, decide_eq_true_eq]
          intro cd hcd
          obtain ⟨j, hj_lt, hvc_eq, hbSpec⟩ := hfinSpec.2 cd hcd
          have hj_nv : j < nv := by omega
          obtain ⟨hbj_lt, _, hval_mem⟩ := hbranch j hj_nv
          have hkeepJ := haliveM_keep (k + 1) j t hj_lt haliveNext
          have hv := hbSpec (branchAt j) hbj_lt
          rw [hkeepJ] at hv
          simp only [Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at hv
          have hgood := hv (α (vars.getD j 999999)) hval_mem
          rwa [hvc_eq]
  have hcred_fin_witness : ∀ k t,
      credMAt k t = true →
      (minusL.getD t default).conds.isEmpty = true ∨
      ∃ j < k, testBit64 (finishM.getD j 0) t = true := by
    intro k
    induction k with
    | zero => intro t h; exact Or.inl h
    | succ k ih =>
      intro t h
      dsimp only [credMAt, trajCredM] at h
      rw [Bool.or_eq_true, testBit64_and, Bool.and_eq_true] at h
      rcases h with hp | ⟨_, hfk⟩
      · rcases ih t hp with hemp | ⟨j, hj, hfj⟩
        · exact Or.inl hemp
        · exact Or.inr ⟨j, by omega, hfj⟩
      · exact Or.inr ⟨k, by omega, hfk⟩
  -- Weight sums curPAt and curMAt
  let curPAt (k : ℕ) : ℤ :=
    ∑ t ∈ Finset.range nP, if testBit256 (alivePAt k) t then (plusL.getD t default).weight else 0
  let curMAt (k : ℕ) : ℤ :=
    ∑ t ∈ Finset.range nM, if credMAt k t then (minusL.getD t default).weight else 0
  have hcurP_zero : initPlusSum = curPAt 0 := by
    rw [hinitP, sumIntList_map_weight_eq]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < nP := Finset.mem_range.mp ht
    have hb : testBit256 initAliveP t = true := by simpa [ht'] using hinitAliveP t (by omega)
    simp only [alivePAt, trajAliveP, hb, ite_true]
  have hcurM_zero : initSureMinus = curMAt 0 := by
    rw [hinitM, sumIntList_filter_isEmpty_eq]; rfl
  have hcurP_step : ∀ k < nv,
      curPAt k - sumMask256Pure
        ((alivePAt k).and ((killPlus.getD k #[]).getD (branchAt k) Mask256.zero)) wPlus =
        curPAt (k + 1) := by
    intro k hk
    obtain ⟨hbk_lt, _, _⟩ := hbranch k hk
    rw [sumMask256Pure_eq, show (256 : ℕ) = nP + (256 - nP) by omega, Finset.sum_range_add]
    have htail : (∑ x ∈ Finset.range (256 - nP),
        if testBit256 ((alivePAt k).and ((killPlus.getD k #[]).getD (branchAt k) Mask256.zero)) (nP + x)
        then wPlus.getD (nP + x) 0 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hxlt : nP + x < 256 := by have := Finset.mem_range.mp hx; omega
      rw [testBit256_and, haliveP_oob k (nP + x) (by omega) hxlt, Bool.false_and, if_neg (by decide)]
    rw [htail, add_zero]
    have hhead : (∑ t ∈ Finset.range nP,
        if testBit256 ((alivePAt k).and ((killPlus.getD k #[]).getD (branchAt k) Mask256.zero)) t
        then wPlus.getD t 0 else 0) =
        ∑ t ∈ Finset.range nP,
          if (testBit256 (alivePAt k) t &&
              testBit256 ((killPlus.getD k #[]).getD (branchAt k) Mask256.zero) t)
          then (plusL.getD t default).weight else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < nP := Finset.mem_range.mp ht
      have hw : wPlus.getD t 0 = (plusL.getD t default).weight := by
        rw [array_getD_congr_default wPlus (by omega) 0 (-1)]
        exact (hwPlusSpec t ht').2
      rw [testBit256_and, hw]
    rw [hhead]
    simp only [curPAt, alivePAt, trajAliveP, testBit256_and]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < nP := Finset.mem_range.mp ht
    exact keep_kill_step_eq _ _ _ _ ((hStepCls k hk).2 (branchAt k) hbk_lt t ht').1
  have hcurM_step : ∀ k < nv,
      curMAt k + sumMask64Pure (aliveMAt (k + 1) &&& finishM.getD k 0) wMinus 0 =
        curMAt (k + 1) := by
    intro k hk
    rw [sumMask64Pure_eq, show (64 : ℕ) = nM + (64 - nM) by omega, Finset.sum_range_add]
    have htail : (∑ x ∈ Finset.range (64 - nM),
        if testBit64 (aliveMAt (k + 1) &&& finishM.getD k 0) (nM + x)
        then wMinus.getD (0 + (nM + x)) 0 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hxlt : nM + x < 64 := by have := Finset.mem_range.mp hx; omega
      rw [testBit64_and, haliveM_oob (k + 1) (nM + x) (by omega) hxlt, Bool.false_and, if_neg (by decide)]
    rw [htail, add_zero]
    have hhead : (∑ t ∈ Finset.range nM,
        if testBit64 (aliveMAt (k + 1) &&& finishM.getD k 0) t
        then wMinus.getD (0 + t) 0 else 0) =
        ∑ t ∈ Finset.range nM,
          if testBit64 (aliveMAt (k + 1) &&& finishM.getD k 0) t
          then (minusL.getD t default).weight else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < nM := Finset.mem_range.mp ht
      have hm := hStepM t (by omega); rw [if_neg (by omega)] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      rw [Nat.zero_add, array_getD_congr_default wMinus (by omega) 0 (-1), hm.1.2]
    rw [hhead]
    simp only [curMAt, credMAt, aliveMAt, trajCredM]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < nM := Finset.mem_range.mp ht
    refine cred_step_eq _ _ _ fun hsatNow => ?_
    cases hc : trajCredM minusL initAliveM keepMinus finishM branchAt k t
    · rfl
    · rw [testBit64_and, Bool.and_eq_true] at hsatNow
      have h0 := haliveM_init (k + 1) t hsatNow.1
      have hm := hStepM t (by omega); rw [if_neg (by omega)] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      rcases hcred_fin_witness k t hc with hemp | ⟨j, hj_lt, hfj⟩
      · have hmB := hm.2; rw [if_pos hemp] at hmB; simp [h0] at hmB
      · by_cases hemp : (minusL.getD t default).conds.isEmpty = true
        · have hmB := hm.2; rw [if_pos hemp] at hmB; simp [h0] at hmB
        · have hmB := hm.2; rw [if_neg hemp] at hmB
          have hlen1 : ((List.range nv).filter (fun u => testBit64 (finishM.getD u 0) t)).length ≤ 1 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmB; exact hmB.1
          have hmemJ : j ∈ (List.range nv).filter (fun u => testBit64 (finishM.getD u 0) t) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hfj⟩
          have hmemK : k ∈ (List.range nv).filter (fun u => testBit64 (finishM.getD u 0) t) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hk, hsatNow.2⟩
          have heqJK := eq_of_mem_length_le_one hlen1 hmemJ hmemK
          omega
  have hPosAt : ∀ k ≤ nv, 0 < base + curPAt k - curMAt k := by
    intro k hk
    have hleP : evalInstList α plusL ≤ curPAt k := by
      rw [evalInstList_eq_finSum]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' : t < nP := Finset.mem_range.mp ht
      have hw0 : 0 ≤ (plusL.getD t default).weight := (hwPlusSpec t ht').1
      by_cases hs : condsSatPure α (plusL.getD t default).conds = true
      · rw [if_pos hs, if_pos (haliveP_sat k hk t ht' hs)]
      · rw [if_neg hs]; split_ifs <;> omega
    have hleM : curMAt k ≤ evalInstList α minusL := by
      rw [evalInstList_eq_finSum]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' : t < nM := Finset.mem_range.mp ht
      have hm := hStepM t (by omega); rw [if_neg (by omega)] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      have hw0 : 0 ≤ (minusL.getD t default).weight := hm.1.1
      by_cases hc : credMAt k t = true
      · rw [if_pos hc, if_pos (hcred_sat k hk t ht' hc)]
      · rw [if_neg hc]; split_ifs <;> omega
    omega
  -- Traverse dfsPure along branchAt until readyEmb hits!
  have hFindReady : ∀ rem depth, depth + rem = nv →
      dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
        rem depth (curPAt depth) (curMAt depth) (alivePAt depth) (aliveMAt depth) (aliveRAt depth) = true →
      ∃ dep ≤ nv, ((aliveRAt dep).and (readyEmb.getD dep Mask128.zero)).isNonZero = true := by
    intro rem
    induction rem with
    | zero =>
      intro depth hdep hD
      unfold dfsPure at hD
      have hp := hPosAt depth (by omega)
      rw [if_neg (by omega)] at hD
      by_cases hr : ((aliveRAt depth).and (readyEmb.getD depth Mask128.zero)).isNonZero = true
      · exact ⟨depth, by omega, hr⟩
      · rw [if_neg hr] at hD; cases hD
    | succ rem ih =>
      intro depth hdep hD
      have hdep_lt : depth < nv := by omega
      unfold dfsPure at hD
      have hp := hPosAt depth (by omega)
      rw [if_neg (by omega)] at hD
      by_cases hr : ((aliveRAt depth).and (readyEmb.getD depth Mask128.zero)).isNonZero = true
      · exact ⟨depth, by omega, hr⟩
      · rw [if_neg hr] at hD
        dsimp only at hD
        simp only [Bool.and_eq_true] at hD
        obtain ⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩ := hD
        obtain ⟨hb_lt, hnb5, _⟩ := hbranch depth hdep_lt
        have hbStep : (if branchAt depth ≥ (classes.getD depth #[]).size then true
            else
              let deadPNow := (alivePAt depth).and ((killPlus.getD depth #[]).getD (branchAt depth) Mask256.zero)
              let np := curPAt depth - sumMask256Pure deadPNow wPlus
              let nextAliveP := (alivePAt depth).and ((keepPlus.getD depth #[]).getD (branchAt depth) Mask256.zero)
              let nextAliveM := aliveMAt depth &&& ((keepMinus.getD depth #[]).getD (branchAt depth) 0)
              let satMNow := nextAliveM &&& (finishM.getD depth 0)
              let nm := curMAt depth + sumMask64Pure satMNow wMinus 0
              let nextAliveR := (aliveRAt depth).and ((keepEmb.getD depth #[]).getD (branchAt depth) Mask128.zero)
              dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
                rem (depth + 1) np nm nextAliveP nextAliveM nextAliveR) = true := by
          rcases (show branchAt depth = 0 ∨ branchAt depth = 1 ∨ branchAt depth = 2 ∨
                  branchAt depth = 3 ∨ branchAt depth = 4 by omega) with h | h | h | h | h
          · rw [h]; exact hs0
          · rw [h]; exact hs1
          · rw [h]; exact hs2
          · rw [h]; exact hs3
          · rw [h]; exact hs4
        rw [if_neg (by omega)] at hbStep
        dsimp only at hbStep
        have hpEq := hcurP_step depth hdep_lt
        have hmEq := hcurM_step depth hdep_lt
        change dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
          rem (depth + 1)
          (curPAt depth - sumMask256Pure ((alivePAt depth).and ((killPlus.getD depth #[]).getD (branchAt depth) Mask256.zero)) wPlus)
          (curMAt depth + sumMask64Pure (aliveMAt (depth + 1) &&& finishM.getD depth 0) wMinus 0)
          (alivePAt (depth + 1)) (aliveMAt (depth + 1)) (aliveRAt (depth + 1)) = true at hbStep
        rw [hpEq, hmEq] at hbStep
        exact ih (depth + 1) (by omega) hbStep
  rw [hcurP_zero, hcurM_zero] at hDfs
  obtain ⟨dep, hdep_le, hNonZero⟩ := hFindReady nv 0 (Nat.zero_add nv) hDfs
  obtain ⟨r, hr128, hbitBoth⟩ := (isNonZero_iff_exists_testBit128 _).mp hNonZero
  rw [testBit128_and, Bool.and_eq_true] at hbitBoth
  obtain ⟨haliveR_dep, hrdy_dep⟩ := hbitBoth
  have hr1 := (List.all_eq_true.mp hReadyAll) dep (List.mem_range.mpr (by omega))
  have hr2 := (List.all_eq_true.mp hr1) r (List.mem_range.mpr hr128)
  have hcondF : (!testBit128 (readyEmb.getD dep Mask128.zero) r) = false := by
    rw [hrdy_dep]; rfl
  rw [if_neg (by rw [hcondF]; decide)] at hr2
  have hr3 := (Bool.and_eq_true _ _).mp hr2 |>.2
  cases hpure : verifyEmbPure d linkL activeCfgs633 (embs.getD r default) with
  | none => rw [hpure] at hr3; cases hr3
  | some reqPure =>
    rw [hpure] at hr3
    dsimp only at hr3
    refine ⟨embs.getD r default, reqPure, hpure, ?_⟩
    intro vc degReq hmem
    have hrq := (List.all_eq_true.mp hr3) (vc, degReq) hmem
    dsimp only at hrq
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at hrq
    obtain ⟨k, hk_dep, hvc_eq, hbAll⟩ := hrq
    have hk_nv : k < nv := by omega
    obtain ⟨hbk_lt, _, hval_mem⟩ := hbranch k hk_nv
    have hkeepK := haliveR_keep dep k r hk_dep haliveR_dep
    have hclsEq := hbAll (branchAt k) hbk_lt
    rw [hkeepK] at hclsEq
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hclsEq
    rw [hclsEq] at hval_mem
    have hval_eq : α (vars.getD k 999999) = degReq := List.mem_singleton.mp hval_mem
    rwa [hvc_eq] at hval_eq

/-- **Main Pure 2-Ball Discharging Soundness Theorem (`verifyEmbPure`)**:
Directly matches `EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure`! -/
theorem exists_satisfied_embPure_of_internally6 {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        T'.graph.degree D0.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          verifyEmbPure (T'.graph.degree D0.fst)
            ((List.range (T'.graph.degree D0.fst)).map fun j =>
              min (T'.graph.degree (oneRing T' D0 j)) 9)
            activeCfgs633 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr := by
  obtain ⟨T', hT'Choice, hI6', D0, hCanon, hPos⟩ := exists_canon_pos_dart T hInt6 hInt6M
  obtain ⟨⟨hd5, hd14⟩, hCyc9⟩ := dartNet_le_cycSum_and_deg_le_14 hI6' D0 hPos
  have hd15 : T'.graph.degree D0.fst ≤ 15 := by omega
  set d := T'.graph.degree D0.fst
  set linkL := linkListOf T' D0
  have hlen : linkL.length = d := by simp [linkL, linkListOf, d]
  have h59 : ∀ u < d, 5 ≤ linkL.getD u 0 ∧ linkL.getD u 0 ≤ 9 := by
    intro u hu
    unfold linkL linkListOf List.getD
    have hu' : u < ((List.range d).map fun i => clampedDeg T' (oneRing T' D0 i)).length := by
      simp [hu]
    rw [List.getElem?_eq_getElem hu']
    simp only [List.getElem_map, List.getElem_range, Option.getD_some]
    exact clampedDeg_bounds hI6'.minDeg _
  have hMemExp : linkL ∈ expectedWordsPure d := by
    unfold expectedWordsPure
    by_cases hd8 : d ≤ 8
    · rw [if_pos hd8]; exact mem_genCanonLinksPure (by omega) hlen h59 hCanon
    · rw [if_neg hd8]; exact mem_genCplusWordsPure (by omega) hlen h59 hCanon (hCyc9 (by omega))
  obtain ⟨embs, hvWord⟩ := exists_embs_of_mem_expected hd5 hd14 hMemExp
  have hUbEqGen := buildUbPure_eq_buildUbGen_of_mem_expected hd5 hd15 hMemExp
  have hNetUbGen := dartNet_eq_buildUbGen hI6'.triangulated hI6'.minDeg D0
    (by show T'.graph.degree D0.fst ≤ 20; omega)
  dsimp only at hNetUbGen
  rcases hUbPair : buildUbPure d linkL with ⟨plusL, minusL⟩
  have hGenPair : buildUbGen rules66.toList d linkL = (plusL, minusL) :=
    hUbEqGen.symm.trans hUbPair
  rw [hGenPair] at hNetUbGen
  dsimp only at hNetUbGen
  have hNonneg := buildUbGen_nonneg rules66.toList d linkL
  rw [hGenPair] at hNonneg
  dsimp only at hNonneg
  set α := assignOf T' D0 linkL d id
  have hPosEval : 0 < 10 * (6 - (d : ℤ)) + evalInstList α plusL - evalInstList α minusL := by
    omega
  delta verifyWordPure at hvWord
  rw [hUbPair] at hvWord
  dsimp only at hvWord
  have hEarlyFalse : ¬ (10 * (6 - (d : ℤ)) + sumIntList (plusL.map (·.weight)) -
      sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight)) ≤ 0) := by
    have h1 := evalInstList_le_sumIntList α plusL hNonneg.1
    have h2 := sumIntList_filter_isEmpty_le_evalInstList α minusL hNonneg.2
    omega
  rw [if_neg hEarlyFalse] at hvWord
  simp only [Bool.and_eq_true] at hvWord
  obtain ⟨hSpec, hDfs⟩ := hvWord
  obtain ⟨ec, reqPure, hpure, hαSat⟩ :=
    dfsPure_sound_of_spec d linkL plusL minusL embs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (10 * (6 - (d : ℤ))) α (assignOf_bounds hI6'.minDeg D0 linkL d id) hPosEval hSpec hDfs
  have hSatPure : ∀ vc degReq, (vc, degReq) ∈ reqPure → b2VarDeg T' D0 vc = degReq := by
    intro vc degReq hmemP
    have hαEq : α vc = degReq := hαSat vc degReq hmemP
    obtain ⟨hvcRange, _, hdeg8⟩ := verifyEmbPure_req_bounds hd15 hpure hmemP
    have hminEq : α vc = min (walkB2VarDeg T' D0 vc) 9 :=
      assignOf_id_eq_walkB2VarDeg T' D0 linkL d hvcRange
    have hwEq : walkB2VarDeg T' D0 vc = b2VarDeg T' D0 vc := rfl
    rw [hminEq, hwEq] at hαEq
    omega
  exact ⟨T', hT'Choice, hI6', D0, hd14, ec, reqPure, hpure, hSatPure⟩

end SimpleGraph.SphericalMap


