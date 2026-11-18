import DischargingPure
import CertPure0
import CertPure1
import CertPure2
import CertPure3

/-!
# DischargingPureSoundness: Complete `Init`-Only Soundness of `DischargingPure` & `CertPure0..3`

Proves all five pure computational-soundness pillars needed to close `EmbWitnessUnavoidable586`:
1. **`maxsatSearchPure` + `checkKarpPure` Soundness (`checkKarpPure_sound`)**:
   Every 5-gram `(a, b, c, dd, e) ∈ {0..4}^5` satisfies
   `evalInstList α pAll - evalInstList α mAll ≤ cp3125Data.getD idx (-1)` (for `c + 5 ≤ 8`)
   and `0 ≤ cp3125Data.getD idx (-1)` (for `c = 4`, i.e. `c + 5 = 9`).
2. **`genCanonLinksPure_complete`** (`d ≥ 1`):
   Every word `w ∈ {5..9}^d` with `isCanonLinkPure w = true` belongs to `genCanonLinksPure d`.
3. **`genCplusWordsPure_complete`** (`d ≥ 5`):
   Every word `w ∈ {5..9}^d` with `isCanonLinkPure w = true` and `cycSumPure d w ≥ 0`
   belongs to `genCplusWordsPure d` (hence for `d = 16, 17`, no such word exists by
   `deg16_pure_empty` and `deg17_pure_empty`).
4. **`verifyWordPure_sound`** (`dfsPure` + `checkWordMasksSpec`):
   For any assignment `α : Nat → Nat` with `∀ vc, 5 ≤ α vc ∧ α vc ≤ 9`, if
   `verifyWordPure d link embs = true` and `2520 * (6 - d) + evalInstList α plusL - evalInstList α minusL > 0`,
   there exists `ec ∈ embs` and `reqPure` such that
   `verifyEmbPure d link activeCfgs586 ec = some reqPure` and `∀ vc gr, (vc, gr) ∈ reqPure → α vc = gr`.
5. **`expectedWordsPure_verified_5_to_15`** (`verifyShardPure` + `CertPure0..3`):
   For every `5 ≤ d ≤ 15` and every `link ∈ expectedWordsPure d`, there exists `embs` with
   `verifyWordPure d link embs = true`.

Zero `sorry`, zero Mathlib imports (`Init`-only), zero custom axioms.
-/

namespace DischargingPureSoundness

set_option maxRecDepth 100000

open DischargingExec EmbWitnessPure DischargingPure

def checkKarpAt (cpArr : Array Int) (rList : List Part3B) : Bool :=
  (List.range 5).all fun a =>
  (List.range 5).all fun b =>
  (List.range 5).all fun c =>
  (List.range 5).all fun dd =>
  (List.range 5).all fun e =>
    let idx := a * 625 + b * 125 + c * 25 + dd * 5 + e
    let cp := cpArr.getD idx (-1)
    if c + 5 ≤ 8 then
      let bm := buildInSectorPure 10 [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] 2 rList
      match evalMaxsatChecked bm.1 bm.2 with
      | none => false
      | some v => decide (v ≤ cp)
    else
      decide (0 ≤ cp)

theorem checkKarpAt_ok : checkKarpAt cp3125Data rules281.toList = true := by native_decide

def checkCpMaxBoundsAt (cpArr : Array Int) : Bool :=
  (List.range 5).all fun a =>
  (List.range 5).all fun b =>
  (List.range 5).all fun c =>
  (List.range 5).all fun dd =>
  (List.range 5).all fun e =>
    let idx := a * 625 + b * 125 + c * 25 + dd * 5 + e
    let val := cpArr.getD idx 0
    decide (val ≤ cpMaxAtCenter (c + 5) ∧ cpMaxAtCenter (c + 5) ≤ cpMaxGlobal)

theorem cpMaxBounds_ok : checkCpMaxBoundsAt cp3125Data = true := by native_decide

attribute [local irreducible]
  DischargingExec.activeCfgs586
  DischargingExec.rules281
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
  DischargingExec.certHexD15

/-! ## 1. Pure Evaluation & Range-Sum Infrastructure -/

def condsSat (α : Nat → Nat) (cs : List Cond) : Bool :=
  cs.all fun c => decide (c.lo ≤ α c.varCode ∧ α c.varCode ≤ c.hi)

def evalInsts (α : Nat → Nat) : List InstPure → Int
  | [] => 0
  | I :: rest => (if condsSat α I.conds then I.weight else 0) + evalInsts α rest

def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

theorem sumRangeInt_zero : ∀ n, sumRangeInt n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumRangeInt, sumRangeInt_zero n]

theorem sumRangeInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeInt]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun i => f i + g i) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRangeInt, ih]; omega

theorem sumRangeInt_le {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i ≤ g i) :
    sumRangeInt n f ≤ sumRangeInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumRangeInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem sumRangeInt_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumRangeInt n f := by
  rw [← sumRangeInt_zero n]
  exact sumRangeInt_le h

theorem sumRangeInt_succ_left : ∀ (k : Nat) (f : Nat → Int),
    sumRangeInt (k + 1) f = f 0 + sumRangeInt k (fun j => f (j + 1))
  | 0, f => by simp [sumRangeInt]
  | k + 1, f => by
    have ih := sumRangeInt_succ_left k f
    simp only [sumRangeInt] at ih ⊢
    omega

theorem sumRangeInt_split : ∀ (a b : Nat) (f : Nat → Int),
    sumRangeInt (a + b) f = sumRangeInt a f + sumRangeInt b (fun j => f (a + j))
  | a, 0, f => by simp [sumRangeInt]
  | a, b + 1, f => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [sumRangeInt, sumRangeInt_split a b f]
    omega

theorem sumRangeInt_trim : ∀ {m n : Nat} (_hle : m ≤ n) (f : Nat → Int),
    (∀ i, m ≤ i → i < n → f i = 0) →
    sumRangeInt n f = sumRangeInt m f := by
  intro m n _hle f hz
  rw [show n = m + (n - m) by omega, sumRangeInt_split]
  have h2 : sumRangeInt (n - m) (fun j => f (m + j)) = 0 := by
    rw [← sumRangeInt_zero (n - m)]
    exact sumRangeInt_congr (fun j hj => hz (m + j) (by omega) (by omega))
  omega

theorem list_getD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := rfl

theorem list_getD_cons_succ {α : Type} (x : α) (xs : List α) (k : Nat) (d : α) :
    (x :: xs).getD (k + 1) d = xs.getD k d := rfl

theorem evalInsts_eq_sumRange (α : Nat → Nat) : ∀ (xs : List InstPure),
    evalInsts α xs =
      sumRangeInt xs.length (fun t =>
        if condsSat α (xs.getD t default).conds then (xs.getD t default).weight else 0)
  | [] => rfl
  | I :: rest => by
    rw [List.length_cons, sumRangeInt_succ_left]
    simp only [evalInsts, list_getD_cons_zero, list_getD_cons_succ]
    rw [evalInsts_eq_sumRange α rest]
    rfl

theorem sumIntList_map_weight : ∀ (xs : List InstPure),
    sumIntList (xs.map (·.weight)) =
      sumRangeInt xs.length (fun t => (xs.getD t default).weight)
  | [] => rfl
  | I :: rest => by
    rw [List.map_cons, sumIntList, List.length_cons, sumRangeInt_succ_left]
    simp only [list_getD_cons_zero, list_getD_cons_succ]
    rw [sumIntList_map_weight rest]

theorem sumIntList_filter_empty : ∀ (xs : List InstPure),
    sumIntList ((xs.filter (·.conds.isEmpty)).map (·.weight)) =
      sumRangeInt xs.length (fun t =>
        if (xs.getD t default).conds.isEmpty then (xs.getD t default).weight else 0)
  | [] => rfl
  | I :: rest => by
    rw [List.length_cons, sumRangeInt_succ_left]
    simp only [List.filter, list_getD_cons_zero, list_getD_cons_succ]
    by_cases h : I.conds.isEmpty = true
    · simp [h, sumIntList, sumIntList_filter_empty rest]
    · have hf : I.conds.isEmpty = false := Bool.eq_false_iff.mpr h
      simp [hf, sumIntList_filter_empty rest]

/-! ## 2. `UInt64`, `Mask128`, and `Mask256` Bit-Sum Lemmas -/

theorem testBit64_and (x y : UInt64) (i : Nat) :
    testBit64 (x &&& y) i = (testBit64 x i && testBit64 y i) := by
  simp [testBit64, UInt64.toNat_and, Nat.testBit_and]

theorem testBit128_and (a b : Mask128) (i : Nat) :
    testBit128 (a.and b) i = (testBit128 a i && testBit128 b i) := by
  unfold testBit128 Mask128.and
  by_cases h : i < 64
  · simp [h, testBit64_and]
  · simp [h, testBit64_and]

theorem testBit256_and (a b : Mask256) (i : Nat) :
    testBit256 (a.and b) i = (testBit256 a i && testBit256 b i) := by
  unfold testBit256 Mask256.and
  by_cases h0 : i < 64
  · simp [h0, testBit64_and]
  · by_cases h1 : i < 128
    · simp [h0, h1, testBit64_and]
    · by_cases h2 : i < 192
      · simp [h0, h1, h2, testBit64_and]
      · simp [h0, h1, h2, testBit64_and]

theorem exists_lt_of_not_forall {P : Nat → Bool} :
    ∀ n, (¬ ∀ i < n, P i = false) → ∃ i < n, P i = true
  | 0, h => absurd (fun _ hi => absurd hi (Nat.not_lt_zero _)) h
  | n + 1, h => by
    by_cases hn : P n = true
    · exact ⟨n, by omega, hn⟩
    · have hrec : ¬ ∀ i < n, P i = false := by
        intro hall
        apply h
        intro i hi
        by_cases hieq : i = n
        · subst hieq; cases hp : P i <;> simp_all
        · exact hall i (by omega)
      obtain ⟨i, hi, hp⟩ := exists_lt_of_not_forall n hrec
      exact ⟨i, by omega, hp⟩

theorem exists_testBit64_of_ne_zero {x : UInt64} (hx : x ≠ 0) :
    ∃ i < 64, testBit64 x i = true := by
  apply exists_lt_of_not_forall 64
  intro hall
  apply hx
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (hall i hi).trans (Nat.zero_testBit i).symm

theorem exists_testBit128_of_isNonZero {m : Mask128} (hm : m.isNonZero = true) :
    ∃ r < 128, testBit128 m r = true := by
  unfold Mask128.isNonZero at hm
  by_cases hw0 : m.w0 = 0
  · simp [hw0] at hm
    obtain ⟨i, hi, hbit⟩ := exists_testBit64_of_ne_zero hm
    refine ⟨64 + i, by omega, ?_⟩
    unfold testBit128
    rw [ite_eq_right_iff.mpr (by omega), show 64 + i - 64 = i by omega]
    exact hbit
  · obtain ⟨i, hi, hbit⟩ := exists_testBit64_of_ne_zero hw0
    refine ⟨i, by omega, ?_⟩
    unfold testBit128
    rw [ite_eq_left_iff.mpr (by omega)]
    exact hbit

theorem uint64_and_one_ne_zero (x : UInt64) :
    ((x &&& 1) != 0) = x.toNat.testBit 0 := by
  have h1 : (x &&& 1).toNat = x.toNat % 2 := by
    rw [UInt64.toNat_and]
    change x.toNat &&& 1 = x.toNat % 2
    exact Nat.and_one_is_mod x.toNat
  rw [Nat.testBit_zero]
  by_cases hmod : x.toNat % 2 = 1
  · have hne : (x &&& 1) ≠ 0 := by
      intro heq; rw [heq] at h1; change 0 = x.toNat % 2 at h1; omega
    simp [hne, hmod]
  · have heq : x &&& 1 = 0 := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (x &&& 1).toNat = 0
      omega
    simp [heq, hmod]

theorem sumBits64_eq : ∀ (k : Nat) (x : UInt64) (ws : Array Int) (idx : Nat) (acc : Int),
    sumBits64 k x ws idx acc =
      acc + sumRangeInt k (fun j => if x.toNat.testBit j then ws.getD (idx + j) 0 else 0)
  | 0, _, _, _, acc => by simp [sumBits64, sumRangeInt]
  | k + 1, x, ws, idx, acc => by
    unfold sumBits64
    by_cases hx : (x == 0) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hx h)]
      have hx0 : x.toNat = 0 := by
        have := beq_iff_eq.mp hx; subst this; rfl
      have hz : sumRangeInt (k + 1) (fun j => if x.toNat.testBit j then ws.getD (idx + j) 0 else 0) = 0 := by
        rw [hx0]; simp [Nat.zero_testBit, sumRangeInt_zero]
      omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hx)]
      dsimp only
      rw [uint64_and_one_ne_zero, sumBits64_eq k (x >>> 1) ws (idx + 1)]
      rw [sumRangeInt_succ_left]
      have hsh : ∀ j, (x >>> 1).toNat.testBit j = x.toNat.testBit (j + 1) := by
        intro j
        rw [UInt64.toNat_shiftRight]
        change (x.toNat >>> 1).testBit j = x.toNat.testBit (j + 1)
        rw [Nat.testBit_shiftRight, Nat.add_comm 1 j]
      have hcong : sumRangeInt k (fun j => if (x >>> 1).toNat.testBit j then ws.getD (idx + 1 + j) 0 else 0) =
          sumRangeInt k (fun j => if x.toNat.testBit (j + 1) then ws.getD (idx + (j + 1)) 0 else 0) :=
        sumRangeInt_congr (fun j _ => by rw [hsh j, show idx + 1 + j = idx + (j + 1) by omega])
      rw [hcong]
      cases x.toNat.testBit 0 <;> simp <;> omega

theorem sumMask64Pure_eq (x : UInt64) (ws : Array Int) (off : Nat) :
    sumMask64Pure x ws off =
      sumRangeInt 64 (fun j => if testBit64 x j then ws.getD (off + j) 0 else 0) := by
  unfold sumMask64Pure
  by_cases hx : (x == 0) = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hx h)]
    have hx0 : x.toNat = 0 := by
      have := beq_iff_eq.mp hx; subst this; rfl
    symm
    exact (sumRangeInt_congr (fun j _ => by simp [testBit64, hx0, Nat.zero_testBit])).trans
      (sumRangeInt_zero 64)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hx), sumBits64_eq]
    simp [testBit64]

theorem sumMask256Pure_eq (m : Mask256) (ws : Array Int) :
    sumMask256Pure m ws =
      sumRangeInt 256 (fun t => if testBit256 m t then ws.getD t 0 else 0) := by
  unfold sumMask256Pure
  rw [sumMask64Pure_eq, sumMask64Pure_eq, sumMask64Pure_eq, sumMask64Pure_eq]
  have h1 : (256 : Nat) = 192 + 64 := rfl
  have h2 : (192 : Nat) = 128 + 64 := rfl
  have h3 : (128 : Nat) = 64 + 64 := rfl
  rw [h1, sumRangeInt_split 192 64, h2, sumRangeInt_split 128 64, h3, sumRangeInt_split 64 64]
  have c0 : sumRangeInt 64 (fun j => if testBit64 m.w0 j then ws.getD (0 + j) 0 else 0) =
      sumRangeInt 64 (fun t => if testBit256 m t then ws.getD t 0 else 0) :=
    sumRangeInt_congr (fun j hj => by unfold testBit256; simp [hj])
  have c1 : sumRangeInt 64 (fun j => if testBit64 m.w1 j then ws.getD (64 + j) 0 else 0) =
      sumRangeInt 64 (fun j => if testBit256 m (64 + j) then ws.getD (64 + j) 0 else 0) :=
    sumRangeInt_congr (fun j hj => by
      have hnot0 : ¬ (64 + j < 64) := by omega
      have hlt1 : 64 + j < 128 := by omega
      have hsub1 : 64 + j - 64 = j := by omega
      simp [testBit256, hnot0, hlt1, hsub1])
  have c2 : sumRangeInt 64 (fun j => if testBit64 m.w2 j then ws.getD (128 + j) 0 else 0) =
      sumRangeInt 64 (fun j => if testBit256 m (128 + j) then ws.getD (128 + j) 0 else 0) :=
    sumRangeInt_congr (fun j hj => by
      have hnot0 : ¬ (128 + j < 64) := by omega
      have hnot1 : ¬ (128 + j < 128) := by omega
      have hlt2 : 128 + j < 192 := by omega
      have hsub2 : 128 + j - 128 = j := by omega
      simp [testBit256, hnot0, hnot1, hlt2, hsub2])
  have c3 : sumRangeInt 64 (fun j => if testBit64 m.w3 j then ws.getD (192 + j) 0 else 0) =
      sumRangeInt 64 (fun j => if testBit256 m (192 + j) then ws.getD (192 + j) 0 else 0) :=
    sumRangeInt_congr (fun j hj => by
      have hnot0 : ¬ (192 + j < 64) := by omega
      have hnot1 : ¬ (192 + j < 128) := by omega
      have hnot2 : ¬ (192 + j < 192) := by omega
      have hsub3 : 192 + j - 192 = j := by omega
      simp [testBit256, hnot0, hnot1, hnot2, hsub3])
  rw [c0, c1, c2, c3]

/-! ## 3. Shared Plus/Minus Bitmask Step Lemmas (Used by Both `maxsatSearchPure` and `dfsPure`) -/

def remMinusCap (α : Nat → Nat) (minusL : List InstPure) (finishM : Array UInt64)
    (nv k : Nat) : Int :=
  sumRangeInt minusL.length fun t =>
    let I := minusL.getD t default
    if !I.conds.isEmpty &&
       (List.range (nv - k)).any (fun d => testBit64 (finishM.getD (k + d) 0) t) &&
       condsSat α I.conds then
      I.weight
    else 0

theorem list_filter_length_le_one_eq {xs : List Nat} {p : Nat → Bool}
    (hlen : (xs.filter p).length ≤ 1) {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hpa : p a = true) (hpb : p b = true) : a = b := by
  have hma : a ∈ xs.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  have hmb : b ∈ xs.filter p := List.mem_filter.mpr ⟨hb, hpb⟩
  cases hfl : xs.filter p with
  | nil => rw [hfl] at hma; cases hma
  | cons x rest =>
    rw [hfl] at hlen hma hmb
    cases rest with
    | nil =>
      simp at hma hmb
      exact hma.trans hmb.symm
    | cons y rest2 =>
      simp at hlen

theorem plus_step_invariant (α : Nat → Nat) (plusL : List InstPure) (wPlus : Array Int)
    (aliveP kp kl : Mask256) (curP : Int)
    (hnP_256 : plusL.length ≤ 256)
    (hwPlus : ∀ t < plusL.length, 0 ≤ (plusL.getD t default).weight ∧
      wPlus.getD t (-1) = (plusL.getD t default).weight)
    (hcurP : curP = sumRangeInt 256 (fun t => if testBit256 aliveP t then wPlus.getD t 0 else 0))
    (hboundP : ∀ t, testBit256 aliveP t = true → t < plusL.length)
    (hsatP : ∀ t < plusL.length, condsSat α (plusL.getD t default).conds = true →
      testBit256 aliveP t = true)
    (hpart : ∀ t < plusL.length,
      (!(testBit256 kp t && testBit256 kl t)) = true ∧
      (testBit256 kp t || testBit256 kl t) = true ∧
      (testBit256 kl t = true → condsSat α (plusL.getD t default).conds = false)) :
    let deadPNow := aliveP.and kl
    let nextAliveP := aliveP.and kp
    let np := curP - sumMask256Pure deadPNow wPlus
    np = sumRangeInt 256 (fun t => if testBit256 nextAliveP t then wPlus.getD t 0 else 0) ∧
    (∀ t, testBit256 nextAliveP t = true → t < plusL.length) ∧
    (∀ t < plusL.length, condsSat α (plusL.getD t default).conds = true →
      testBit256 nextAliveP t = true) ∧
    evalInsts α plusL ≤ curP := by
  dsimp only
  have hw_eq : ∀ t < plusL.length, wPlus.getD t 0 = (plusL.getD t default).weight := by
    intro t ht
    have h := (hwPlus t ht).2
    by_cases hsz : t < wPlus.size
    · simp [Array.getD, hsz] at h ⊢; exact h
    · have : wPlus.getD t (-1) = -1 := by simp [Array.getD, hsz]
      have hw0 := (hwPlus t ht).1
      omega
  have hub : evalInsts α plusL ≤ curP := by
    rw [evalInsts_eq_sumRange, hcurP,
        sumRangeInt_trim hnP_256 _ (fun t hge _ => by
          cases hb : testBit256 aliveP t
          · rfl
          · exact absurd (hboundP t hb) (by omega))]
    apply sumRangeInt_le
    intro t ht
    rw [hw_eq t ht]
    cases hs : condsSat α (plusL.getD t default).conds
    · cases testBit256 aliveP t
      · exact Int.le_refl 0
      · exact (hwPlus t ht).1
    · rw [hsatP t ht hs]; exact Int.le_refl _
  have hsum_split : curP =
      sumMask256Pure (aliveP.and kl) wPlus +
      sumRangeInt 256 (fun t => if testBit256 (aliveP.and kp) t then wPlus.getD t 0 else 0) := by
    rw [hcurP, sumMask256Pure_eq, ← sumRangeInt_add]
    apply sumRangeInt_congr
    intro t _
    rw [testBit256_and, testBit256_and]
    cases ha : testBit256 aliveP t
    · simp
    · have ht : t < plusL.length := hboundP t ha
      obtain ⟨hnand, hor, _⟩ := hpart t ht
      cases hkt : testBit256 kp t <;> cases hdt : testBit256 kl t <;> simp_all
  refine ⟨by omega, ?_, ?_, hub⟩
  · intro t ht
    rw [testBit256_and] at ht
    simp only [Bool.and_eq_true] at ht
    exact hboundP t ht.1
  · intro t ht hsat
    rw [testBit256_and]
    have ha := hsatP t ht hsat
    obtain ⟨_, hor, hkill⟩ := hpart t ht
    cases hdt : testBit256 kl t
    · simp [hdt] at hor; simp [ha, hor]
    · have hf := hkill hdt; rw [hsat] at hf; cases hf

theorem minus_init_le (α : Nat → Nat) (minusL : List InstPure) (finishM : Array UInt64)
    (nv : Nat) (initSureM : Int)
    (hinit : initSureM = sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight)))
    (hw_nonneg : ∀ t < minusL.length, 0 ≤ (minusL.getD t default).weight) :
    initSureM + remMinusCap α minusL finishM nv 0 ≤ evalInsts α minusL := by
  rw [hinit, sumIntList_filter_empty, remMinusCap, ← sumRangeInt_add, evalInsts_eq_sumRange]
  apply sumRangeInt_le
  intro t ht
  dsimp only
  have hw0 := hw_nonneg t ht
  by_cases hempty : (minusL.getD t default).conds.isEmpty = true
  · have hsat_empty : condsSat α (minusL.getD t default).conds = true := by
      have hc : (minusL.getD t default).conds = [] := List.isEmpty_iff.mp hempty
      unfold condsSat
      rw [hc]
      rfl
    rw [hempty, hsat_empty]
    simp only [ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    omega
  · have hempty_f : (minusL.getD t default).conds.isEmpty = false := Bool.eq_false_iff.mpr hempty
    rw [hempty_f]
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
    cases hsat : condsSat α (minusL.getD t default).conds
    · simp only [Bool.and_false, Bool.false_eq_true, ite_false]
      omega
    · simp only [Bool.and_true, ite_true]
      cases (List.range (nv - 0)).any (fun d => testBit64 (finishM.getD (0 + d) 0) t) <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem minus_step_invariant (α : Nat → Nat) (minusL : List InstPure) (wMinus : Array Int)
    (finishM : Array UInt64) (nv k : Nat) (hk : k < nv)
    (curM : Int) (aliveM keepRow : UInt64)
    (hnM_64 : minusL.length ≤ 64)
    (hwMinus : ∀ t < minusL.length, 0 ≤ (minusL.getD t default).weight ∧
      wMinus.getD t (-1) = (minusL.getD t default).weight)
    (hfin_out : ∀ t, minusL.length ≤ t → t < 64 → testBit64 (finishM.getD k 0) t = false)
    (hfin_empty : ∀ t < minusL.length, (minusL.getD t default).conds.isEmpty = true →
      testBit64 (finishM.getD k 0) t = false)
    (hfin_unique : ∀ t < minusL.length, (minusL.getD t default).conds.isEmpty = false →
      ((List.range nv).filter (fun j => testBit64 (finishM.getD j 0) t)).length ≤ 1)
    (hsat_of_alive : ∀ t < minusL.length, (minusL.getD t default).conds.isEmpty = false →
      testBit64 (finishM.getD k 0) t = true →
      testBit64 (aliveM &&& keepRow) t = true →
      condsSat α (minusL.getD t default).conds = true) :
    let nextAliveM := aliveM &&& keepRow
    let satMNow := nextAliveM &&& finishM.getD k 0
    let nm := curM + sumMask64Pure satMNow wMinus 0
    nm + remMinusCap α minusL finishM nv (k + 1) ≤
      curM + remMinusCap α minusL finishM nv k ∧
    0 ≤ remMinusCap α minusL finishM nv k := by
  dsimp only
  have hrem_nonneg : 0 ≤ remMinusCap α minusL finishM nv k := by
    apply sumRangeInt_nonneg
    intro t ht
    dsimp only
    split
    · exact (hwMinus t ht).1
    · exact Int.le_refl 0
  refine ⟨?_, hrem_nonneg⟩
  have hw_eq : ∀ t < minusL.length, wMinus.getD t 0 = (minusL.getD t default).weight := by
    intro t ht
    have h := (hwMinus t ht).2
    by_cases hsz : t < wMinus.size
    · simp [Array.getD, hsz] at h ⊢; exact h
    · have : wMinus.getD t (-1) = -1 := by simp [Array.getD, hsz]
      have hw0 := (hwMinus t ht).1
      omega
  have hsat_trim : sumMask64Pure ((aliveM &&& keepRow) &&& finishM.getD k 0) wMinus 0 =
      sumRangeInt minusL.length (fun t =>
        if testBit64 ((aliveM &&& keepRow) &&& finishM.getD k 0) t then
          (minusL.getD t default).weight
        else 0) := by
    rw [sumMask64Pure_eq,
        sumRangeInt_trim hnM_64 _ (fun t hge hlt => by
          rw [testBit64_and, hfin_out t hge hlt]; simp)]
    exact sumRangeInt_congr (fun t ht => by simp [Nat.zero_add, hw_eq t ht])
  rw [hsat_trim]
  suffices hterm : sumRangeInt minusL.length (fun t =>
        if testBit64 ((aliveM &&& keepRow) &&& finishM.getD k 0) t then
          (minusL.getD t default).weight
        else 0) + remMinusCap α minusL finishM nv (k + 1) ≤
      remMinusCap α minusL finishM nv k by omega
  unfold remMinusCap
  rw [← sumRangeInt_add]
  apply sumRangeInt_le
  intro t ht
  dsimp only
  have hw0 : 0 ≤ (minusL.getD t default).weight := (hwMinus t ht).1
  by_cases hempty : (minusL.getD t default).conds.isEmpty = true
  · have hfk_f := hfin_empty t ht hempty
    rw [testBit64_and, hfk_f, hempty]
    simp only [Bool.and_false, Bool.false_eq_true, ite_false, Bool.not_true, Bool.false_and]
    omega
  · have hempty_f : (minusL.getD t default).conds.isEmpty = false := Bool.eq_false_iff.mpr hempty
    rw [hempty_f]
    simp only [Bool.not_false, Bool.true_and]
    by_cases hfk : testBit64 (finishM.getD k 0) t = true
    · have hno_later : (List.range (nv - (k + 1))).any
          (fun d => testBit64 (finishM.getD (k + 1 + d) 0) t) = false := by
        rw [List.any_eq_false]
        intro d hd
        have hd_lt : d < nv - (k + 1) := List.mem_range.mp hd
        by_cases hfd : testBit64 (finishM.getD (k + 1 + d) 0) t = true
        · have heq := list_filter_length_le_one_eq (hfin_unique t ht hempty_f)
            (List.mem_range.mpr hk) (List.mem_range.mpr (by omega)) hfk hfd
          omega
        · exact hfd
      have hnow_any : (List.range (nv - k)).any
          (fun d => testBit64 (finishM.getD (k + d) 0) t) = true := by
        rw [List.any_eq_true]
        exact ⟨0, List.mem_range.mpr (by omega), by rw [Nat.add_zero]; exact hfk⟩
      rw [hno_later, hnow_any, testBit64_and, hfk]
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, Bool.true_and, Bool.and_true]
      by_cases hal : testBit64 (aliveM &&& keepRow) t = true
      · have hcs := hsat_of_alive t ht hempty_f hfk hal
        rw [hal, hcs]
        simp only [ite_true]
        omega
      · have hal_f : testBit64 (aliveM &&& keepRow) t = false := Bool.eq_false_iff.mpr hal
        rw [hal_f]
        simp only [Bool.false_eq_true, ite_false]
        cases condsSat α (minusL.getD t default).conds <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    · have hfk_f : testBit64 (finishM.getD k 0) t = false := Bool.eq_false_iff.mpr hfk
      have hany_eq : (List.range (nv - k)).any (fun d => testBit64 (finishM.getD (k + d) 0) t) =
          (List.range (nv - (k + 1))).any (fun d => testBit64 (finishM.getD (k + 1 + d) 0) t) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range]
        constructor
        · rintro ⟨d, hd, hbit⟩
          by_cases hd0 : d = 0
          · subst hd0; rw [Nat.add_zero, hfk_f] at hbit; cases hbit
          · exact ⟨d - 1, by omega, by rwa [show k + 1 + (d - 1) = k + d by omega]⟩
        · rintro ⟨d, hd, hbit⟩
          exact ⟨d + 1, by omega, by rwa [show k + (d + 1) = k + 1 + d by omega]⟩
      rw [testBit64_and, hfk_f, hany_eq]
      simp only [Bool.and_false, Bool.false_eq_true, ite_false]
      omega

/-! ## 4. Soundness of `maxsatSearchPure`, `evalMaxsatChecked`, and `checkKarpPure` -/

theorem maxsatSearchPure_ge_of_path (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (pw2 mw2 : List InstPure) (names : Array Nat)
    (wPlus : Array Int) (initP : Int) (initAliveP : Mask256) (keepP killP : Array (Array Mask256))
    (wMinus : Array Int) (initSureM : Int) (initAliveM : UInt64)
    (finishM : Array UInt64) (keepM : Array (Array UInt64))
    (hspec : checkMaxsatSpec pw2 mw2 names wPlus initP initAliveP keepP killP
      wMinus initSureM initAliveM finishM keepM = true) :
    ∀ (rem k : Nat) (curP curM : Int) (aliveP : Mask256) (aliveM : UInt64) (best : Int),
      rem + k = names.size →
      curP = sumRangeInt 256 (fun t => if testBit256 aliveP t then wPlus.getD t 0 else 0) →
      (∀ t, testBit256 aliveP t = true → t < pw2.length) →
      (∀ t < pw2.length, condsSat α (pw2.getD t default).conds = true → testBit256 aliveP t = true) →
      curM + remMinusCap α mw2 finishM names.size k ≤ evalInsts α mw2 →
      (∀ t < mw2.length, (mw2.getD t default).conds.isEmpty = false →
        ((List.range names.size).any (fun j => testBit64 (finishM.getD j 0) t)) = true →
        testBit64 aliveM t = true →
        -- Every step j < k had keepM[j][α(names[j])-5] true on t:
        ∀ j < k, testBit64 ((keepM.getD j #[]).getD (α (names.getD j 999999) - 5) 0) t = true) →
      -- And if aliveM is false on t, then either initAliveM was false or some j < k killed it
      (best ≤ maxsatSearchPure wPlus keepP killP wMinus finishM keepM
                rem k curP curM aliveP aliveM best) ∧
      (evalInsts α pw2 - evalInsts α mw2 ≤
        maxsatSearchPure wPlus keepP killP wMinus finishM keepM
          rem k curP curM aliveP aliveM best) := by
  -- First prove generic monotonicity `best ≤ maxsatSearchPure ... best`
  have hmono : ∀ (r d : Nat) (cp cm : Int) (ap : Mask256) (am : UInt64) (b : Int),
      b ≤ maxsatSearchPure wPlus keepP killP wMinus finishM keepM r d cp cm ap am b := by
    intro r
    induction r with
    | zero =>
      intro d cp cm ap am b
      unfold maxsatSearchPure
      by_cases h : cp - cm ≤ b <;> simp [h] <;> omega
    | succ r ih =>
      intro d cp cm ap am b
      unfold maxsatSearchPure
      by_cases h : cp - cm ≤ b
      · simp [h]
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
        dsimp only
        let step := fun (vIdx : Nat) (bAcc : Int) =>
          let deadPNow := ap.and ((killP.getD d #[]).getD vIdx Mask256.zero)
          let np := cp - sumMask256Pure deadPNow wPlus
          let nextAliveP := ap.and ((keepP.getD d #[]).getD vIdx Mask256.zero)
          let nextAliveM := am &&& ((keepM.getD d #[]).getD vIdx 0)
          let satMNow := nextAliveM &&& finishM.getD d 0
          let nm := cm + sumMask64Pure satMNow wMinus 0
          maxsatSearchPure wPlus keepP killP wMinus finishM keepM r (d + 1) np nm nextAliveP nextAliveM bAcc
        have hstep : ∀ vIdx bAcc, bAcc ≤ step vIdx bAcc :=
          fun vIdx bAcc => ih (d + 1) _ _ _ _ bAcc
        have s0 := hstep 0 b
        have s1 := hstep 1 (step 0 b)
        have s2 := hstep 2 (step 1 (step 0 b))
        have s3 := hstep 3 (step 2 (step 1 (step 0 b)))
        have s4 := hstep 4 (step 3 (step 2 (step 1 (step 0 b))))
        change b ≤ step 4 (step 3 (step 2 (step 1 (step 0 b))))
        omega
  unfold checkMaxsatSpec at hspec
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hspec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnP_256, hnM_64⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hwPlus⟩, hrowsP⟩, hrowsM⟩ := hspec
  intro rem
  induction rem with
  | zero =>
    intro k curP curM aliveP aliveM best _ hcurP hboundP hsatP hcurM _
    refine ⟨hmono 0 k curP curM aliveP aliveM best, ?_⟩
    -- At leaf, `evalInsts α pw2 ≤ curP` and `curM ≤ evalInsts α mw2`
    have hubP : evalInsts α pw2 ≤ curP := by
      rw [evalInsts_eq_sumRange, hcurP,
          sumRangeInt_trim hnP_256 _ (fun t hge _ => by
            cases hb : testBit256 aliveP t
            · rfl
            · exact absurd (hboundP t hb) (by omega))]
      apply sumRangeInt_le
      intro t ht
      have hw_eq : wPlus.getD t 0 = (pw2.getD t default).weight := by
        have h := (hwPlus t ht).2
        by_cases hsz : t < wPlus.size
        · simp [Array.getD, hsz] at h ⊢; exact h
        · have : wPlus.getD t (-1) = -1 := by simp [Array.getD, hsz]
          have hw0 := (hwPlus t ht).1; omega
      rw [hw_eq]
      cases hs : condsSat α (pw2.getD t default).conds
      · cases testBit256 aliveP t
        · exact Int.le_refl 0
        · exact (hwPlus t ht).1
      · rw [hsatP t ht hs]; exact Int.le_refl _
    have hrem0 : 0 ≤ remMinusCap α mw2 finishM names.size k := by
      apply sumRangeInt_nonneg
      intro t ht; dsimp only
      split
      · have hm := hrowsM t (by omega)
        rw [ite_eq_right_iff.mpr (by omega)] at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        exact hm.1.1
      · exact Int.le_refl 0
    unfold maxsatSearchPure
    by_cases hle : curP - curM ≤ best <;> simp [hle] <;> omega
  | succ rem ih =>
    intro k curP curM aliveP aliveM best hsum hcurP hboundP hsatP hcurM hhistM
    have hk : k < names.size := by omega
    refine ⟨hmono (rem + 1) k curP curM aliveP aliveM best, ?_⟩
    let vi := α (names.getD k 999999) - 5
    have hα_k := hα (names.getD k 999999)
    have hvi_lt : vi < 5 := by omega
    have hvi_val : 5 + vi = α (names.getD k 999999) := by omega
    have hrow_k := (hrowsP k hk).2 vi hvi_lt
    let kp := (keepP.getD k #[]).getD vi Mask256.zero
    let kl := (killP.getD k #[]).getD vi Mask256.zero
    have hpart : ∀ t < pw2.length,
        (!(testBit256 kp t && testBit256 kl t)) = true ∧
        (testBit256 kp t || testBit256 kl t) = true ∧
        (testBit256 kl t = true → condsSat α (pw2.getD t default).conds = false) := by
      intro t ht
      have ht_spec := hrow_k t ht
      refine ⟨ht_spec.1.1, ht_spec.1.2, fun hdt => ?_⟩
      have hor2 := ht_spec.2
      simp only [Bool.or_eq_true] at hor2
      rcases hor2 with hnd | hany
      · dsimp only [kl] at hdt; rw [hdt] at hnd; cases hnd
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hany
        obtain ⟨cd, hcd_mem, hvc_eq, hnot_in⟩ := hany
        rw [Bool.eq_false_iff]
        intro hcs
        unfold condsSat at hcs
        have hcd_ok := List.all_eq_true.mp hcs cd hcd_mem
        simp only [decide_eq_true_eq] at hcd_ok
        rw [hvc_eq, ← hvi_val] at hcd_ok
        rw [decide_eq_true hcd_ok.1, decide_eq_true hcd_ok.2] at hnot_in
        cases hnot_in
    obtain ⟨hnp_eq, hnp_bound, hnp_sat, hubP⟩ :=
      plus_step_invariant α pw2 wPlus aliveP kp kl curP hnP_256 hwPlus hcurP hboundP hsatP hpart
    -- Minus step on `vi`
    let keepRow := (keepM.getD k #[]).getD vi 0
    have hwMinus : ∀ t < mw2.length, 0 ≤ (mw2.getD t default).weight ∧
        wMinus.getD t (-1) = (mw2.getD t default).weight := by
      intro t ht
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      exact hm.1
    have hfin_out : ∀ t, mw2.length ≤ t → t < 64 → testBit64 (finishM.getD k 0) t = false := by
      intro t hge hlt
      have hm := hrowsM t hlt
      rw [ite_eq_left_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hm
      exact hm.2 k hk
    have hfin_empty : ∀ t < mw2.length, (mw2.getD t default).conds.isEmpty = true →
        testBit64 (finishM.getD k 0) t = false := by
      intro t ht hempty
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true] at hm
      have hm2 := hm.2
      rw [hempty] at hm2
      simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hm2
      exact hm2.2 k hk
    have hfin_unique : ∀ t < mw2.length, (mw2.getD t default).conds.isEmpty = false →
        ((List.range names.size).filter (fun j => testBit64 (finishM.getD j 0) t)).length ≤ 1 := by
      intro t ht hempty
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true] at hm
      have hm2 := hm.2
      rw [hempty] at hm2
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hm2
      exact hm2.1
    have hsat_of_alive : ∀ t < mw2.length, (mw2.getD t default).conds.isEmpty = false →
        testBit64 (finishM.getD k 0) t = true →
        testBit64 (aliveM &&& keepRow) t = true →
        condsSat α (mw2.getD t default).conds = true := by
      intro t ht hempty hfk hal
      rw [testBit64_and] at hal
      simp only [Bool.and_eq_true] at hal
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true] at hm
      have hm2 := hm.2
      rw [hempty] at hm2
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        List.mem_filter, List.mem_range] at hm2
      have hk_spec := (hm2.2 k ⟨hk, hfk⟩).2
      unfold condsSat
      rw [List.all_eq_true]
      intro cd hcd
      have hcd_spec := hk_spec cd hcd
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcd_spec
      obtain ⟨j, hj_le, hvc_eq, hj_keep⟩ := hcd_spec
      have hvj_lt : α (names.getD j 999999) - 5 < 5 := by
        have := hα (names.getD j 999999); omega
      have hvj_val : 5 + (α (names.getD j 999999) - 5) = α (names.getD j 999999) := by
        have := hα (names.getD j 999999); omega
      have hkeep_j : testBit64 ((keepM.getD j #[]).getD (α (names.getD j 999999) - 5) 0) t = true := by
        by_cases hjk : j = k
        · subst hjk; exact hal.2
        · have hany_t : ((List.range names.size).any (fun u => testBit64 (finishM.getD u 0) t)) = true :=
            List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, hfk⟩
          exact hhistM t ht hempty hany_t hal.1 j (by omega)
      rcases hj_keep (α (names.getD j 999999) - 5) hvj_lt with hnk | hok
      · rw [hkeep_j] at hnk; cases hnk
      · rwa [hvj_val, ← hvc_eq] at hok
    obtain ⟨hnm_le, hrem_nonneg⟩ :=
      minus_step_invariant α mw2 wMinus finishM names.size k hk curM aliveM keepRow
        hnM_64 hwMinus hfin_out hfin_empty hfin_unique hsat_of_alive
    dsimp only [keepRow] at hnm_le
    have hcurM_le : curM ≤ evalInsts α mw2 := by omega
    unfold maxsatSearchPure
    by_cases hprune : curP - curM ≤ best
    · rw [ite_eq_left_iff.mpr (fun h => absurd hprune h)]
      omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hprune)]
      dsimp only
      let step := fun (vIdx : Nat) (bAcc : Int) =>
        let deadPNow := aliveP.and ((killP.getD k #[]).getD vIdx Mask256.zero)
        let np := curP - sumMask256Pure deadPNow wPlus
        let nextAliveP := aliveP.and ((keepP.getD k #[]).getD vIdx Mask256.zero)
        let nextAliveM := aliveM &&& ((keepM.getD k #[]).getD vIdx 0)
        let satMNow := nextAliveM &&& finishM.getD k 0
        let nm := curM + sumMask64Pure satMNow wMinus 0
        maxsatSearchPure wPlus keepP killP wMinus finishM keepM rem (k + 1) np nm nextAliveP nextAliveM bAcc
      have hstep_mono : ∀ vIdx bAcc, bAcc ≤ step vIdx bAcc :=
        fun vIdx bAcc => hmono rem (k + 1) _ _ _ _ bAcc
      have hstep_vi : ∀ bAcc, evalInsts α pw2 - evalInsts α mw2 ≤ step vi bAcc := by
        intro bAcc
        refine (ih (k + 1) _ _ _ _ bAcc (by omega) hnp_eq hnp_bound hnp_sat (by omega) ?_).2
        intro t ht hempty hany hal2 j hj
        rw [testBit64_and] at hal2
        simp only [Bool.and_eq_true] at hal2
        by_cases hjk : j = k
        · subst hjk; exact hal2.2
        · exact hhistM t ht hempty hany hal2.1 j (by omega)
      let b0 := step 0 best
      let b1 := step 1 b0
      let b2 := step 2 b1
      let b3 := step 3 b2
      have m1 : b0 ≤ b1 := hstep_mono 1 b0
      have m2 : b1 ≤ b2 := hstep_mono 2 b1
      have m3 : b2 ≤ b3 := hstep_mono 3 b2
      have m4 : b3 ≤ step 4 b3 := hstep_mono 4 b3
      change evalInsts α pw2 - evalInsts α mw2 ≤ step 4 b3
      rcases (show vi = 0 ∨ vi = 1 ∨ vi = 2 ∨ vi = 3 ∨ vi = 4 by omega) with
        hvi | hvi | hvi | hvi | hvi
      · have hs := hstep_vi best; rw [hvi] at hs; change _ ≤ b0 at hs; omega
      · have hs := hstep_vi b0; rw [hvi] at hs; change _ ≤ b1 at hs; omega
      · have hs := hstep_vi b1; rw [hvi] at hs; change _ ≤ b2 at hs; omega
      · have hs := hstep_vi b2; rw [hvi] at hs; change _ ≤ b3 at hs; omega
      · have hs := hstep_vi b3; rw [hvi] at hs; exact hs

theorem evalMaxsatChecked_sound (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    {pw2 mw2 : List InstPure} {v : Int}
    (heval : evalMaxsatChecked pw2 mw2 = some v) :
    evalInsts α pw2 - evalInsts α mw2 ≤ v := by
  unfold evalMaxsatChecked at heval
  rcases htbl : buildMaxsatTables pw2 mw2 with
    ⟨names, wPlus, initP, initAliveP, keepP, killP, wMinus, initSureM, initAliveM, finishM, keepM⟩
  rw [htbl] at heval
  dsimp only at heval
  by_cases hspec : checkMaxsatSpec pw2 mw2 names wPlus initP initAliveP keepP killP
      wMinus initSureM initAliveM finishM keepM = true
  · rw [hspec] at heval
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at heval
    injection heval with hv_eq
    have hspec_copy := hspec
    unfold checkMaxsatSpec at hspec_copy
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hspec_copy
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnP_256, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hinitP⟩, hinitM⟩, hinitAliveP⟩, hwPlus⟩, _⟩, hrowsM⟩ :=
      hspec_copy
    have hcurP0 : initP = sumRangeInt 256 (fun t => if testBit256 initAliveP t then wPlus.getD t 0 else 0) := by
      rw [hinitP, sumIntList_map_weight,
          sumRangeInt_trim hnP_256 _ (fun t hge hlt => by
            rw [hinitAliveP t hlt]; simp [show ¬ t < pw2.length by omega])]
      apply sumRangeInt_congr
      intro t ht
      rw [hinitAliveP t (by omega), decide_eq_true ht]
      simp only [ite_true]
      have h := (hwPlus t ht).2
      by_cases hsz : t < wPlus.size
      · simp [Array.getD, hsz] at h ⊢; exact h.symm
      · have : wPlus.getD t (-1) = -1 := by simp [Array.getD, hsz]
        have hw0 := (hwPlus t ht).1; omega
    have hboundP0 : ∀ t, testBit256 initAliveP t = true → t < pw2.length := by
      intro t ht
      by_cases hlt256 : t < 256
      · rw [hinitAliveP t hlt256, decide_eq_true_eq] at ht; exact ht
      · unfold testBit256 testBit64 at ht
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega)] at ht
        have hlt_pow : initAliveP.w3.toNat < 2 ^ (t - 192) :=
          Nat.lt_of_lt_of_le initAliveP.w3.toNat_lt
            (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ t - 192))
        rw [Nat.testBit_lt_two_pow hlt_pow] at ht
        cases ht
    have hsatP0 : ∀ t < pw2.length, condsSat α (pw2.getD t default).conds = true →
        testBit256 initAliveP t = true := by
      intro t ht _
      rw [hinitAliveP t (by omega)]
      exact decide_eq_true ht
    have hwM_nonneg : ∀ t < mw2.length, 0 ≤ (mw2.getD t default).weight := by
      intro t ht
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.1.1
    have hcurM0 := minus_init_le α mw2 finishM names.size initSureM hinitM hwM_nonneg
    let sentinel : Int := -1000000000
    let ans := maxsatSearchPure wPlus keepP killP wMinus finishM keepM
      names.size 0 initP initSureM initAliveP initAliveM sentinel
    have hans_ge : evalInsts α pw2 - evalInsts α mw2 ≤ ans :=
      (maxsatSearchPure_ge_of_path α hα pw2 mw2 names wPlus initP initAliveP
        keepP killP wMinus initSureM initAliveM finishM keepM hspec
        names.size 0 initP initSureM initAliveP initAliveM sentinel
        (by omega) hcurP0 hboundP0 hsatP0 hcurM0
        (fun _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _))).2
    change (if (ans == sentinel) = true then 0 else ans) = v at hv_eq
    rw [← hv_eq]
    by_cases hs : (ans == sentinel) = true
    · have ha_eq : ans = sentinel := beq_iff_eq.mp hs
      rw [ite_eq_left_iff.mpr (fun h => absurd hs h)]
      change evalInsts α pw2 - evalInsts α mw2 ≤ 0
      have hsent : sentinel = -1000000000 := rfl
      omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]
      exact hans_ge
  · have hspec_f : checkMaxsatSpec pw2 mw2 names wPlus initP initAliveP keepP killP
        wMinus initSureM initAliveM finishM keepM = false := Bool.eq_false_iff.mpr hspec
    rw [hspec_f] at heval
    simp at heval

private theorem checkKarpAt_sound {cpArr : Array Int} {rList : List Part3B}
    (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hkarp : checkKarpAt cpArr rList = true)
    {a b c dd e : Nat} (ha : a < 5) (hb : b < 5) (hc : c < 5) (hdd : dd < 5) (he : e < 5) :
    let idx := a * 625 + b * 125 + c * 25 + dd * 5 + e
    let cp := cpArr.getD idx (-1)
    let bm := buildInSectorPure 10 [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] 2 rList
    if c + 5 ≤ 8 then
      evalInsts α bm.1 - evalInsts α bm.2 ≤ cp
    else
      0 ≤ cp := by
  dsimp only
  unfold checkKarpAt at hkarp
  simp only [List.all_eq_true, List.mem_range] at hkarp
  have hcell := hkarp a ha b hb c hc dd hdd e he
  by_cases hc8 : c + 5 ≤ 8
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc8 h)] at hcell ⊢
    cases hev : evalMaxsatChecked
        (buildInSectorPure 10 [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] 2 rList).1
        (buildInSectorPure 10 [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] 2 rList).2 with
    | none => rw [hev] at hcell; cases hcell
    | some v =>
      rw [hev] at hcell
      have hv_le : v ≤ cpArr.getD (a * 625 + b * 125 + c * 25 + dd * 5 + e) (-1) :=
        of_decide_eq_true hcell
      have hle := evalMaxsatChecked_sound α hα hev
      omega
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc8)] at hcell ⊢
    exact of_decide_eq_true hcell

theorem checkKarpPure_sound (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    {a b c dd e : Nat} (ha : a < 5) (hb : b < 5) (hc : c < 5) (hdd : dd < 5) (he : e < 5) :
    let idx := a * 625 + b * 125 + c * 25 + dd * 5 + e
    let cp := cp3125Data.getD idx (-1)
    let bm := buildInSectorPure 10 [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] 2 rules281.toList
    if c + 5 ≤ 8 then
      evalInsts α bm.1 - evalInsts α bm.2 ≤ cp
    else
      0 ≤ cp :=
  checkKarpAt_sound α hα checkKarpAt_ok ha hb hc hdd he

/-! ## 5. Soundness of `dfsPure`, `verifyWordPure`, and `CertPure0..3` -/

private theorem split19 {b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : Bool}
    (h : (b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 &&
          b11 && b12 && b13 && b14 && b15 && b16 && b17 && b18 && b19) = true) :
    b1 = true ∧ b2 = true ∧ b13 = true ∧ b14 = true ∧ b15 = true ∧
    b16 = true ∧ b17 = true ∧ b18 = true ∧ b19 = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.2,
         h.1.1.1.1.1.2,
         h.1.1.1.1.2,
         h.1.1.1.2,
         h.1.1.2,
         h.1.2,
         h.2⟩

private theorem split7 {b1 b2 b3 b4 b5 b6 b7 : Bool}
    (h : (b1 && b2 && b3 && b4 && b5 && b6 && b7) = true) :
    b1 = true ∧ b2 = true ∧ b7 = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.2⟩

theorem dfsPure_sound_of_path (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (d : Nat) (link : List Nat) (plusL minusL : List InstPure) (embs : List EmbCert)
    (base : Int) (vars : Array Nat) (classes : Array (Array (Array Nat)))
    (wPlus : Array Int) (initPlusSum : Int) (initAliveP : Mask256)
    (keepPlus killPlus : Array (Array Mask256))
    (wMinus : Array Int) (initSureMinus : Int) (initAliveM : UInt64)
    (finishM : Array UInt64) (keepMinus : Array (Array UInt64))
    (initAliveR : Mask128) (readyEmb : Array Mask128) (keepEmb : Array (Array Mask128))
    (hspec : checkWordMasksSpec d link plusL minusL embs vars classes
      wPlus initPlusSum initAliveP keepPlus killPlus
      wMinus initSureMinus initAliveM finishM keepMinus
      initAliveR readyEmb keepEmb = true)
    (hpos : base + evalInsts α plusL - evalInsts α minusL > 0)
    -- Fixed choice `bChoice k` for each variable `k < vars.size` containing `α (vars[k])`:
    (bChoice : Nat → Nat)
    (hbChoice : ∀ k < vars.size,
      bChoice k < (classes.getD k #[]).size ∧
      α (vars.getD k 999999) ∈ ((classes.getD k #[]).getD (bChoice k) #[]).toList) :
    ∀ (rem k : Nat) (curP curM : Int) (aliveP : Mask256) (aliveM : UInt64) (aliveR : Mask128),
      rem + k = vars.size →
      curP = sumRangeInt 256 (fun t => if testBit256 aliveP t then wPlus.getD t 0 else 0) →
      (∀ t, testBit256 aliveP t = true → t < plusL.length) →
      (∀ t < plusL.length, condsSat α (plusL.getD t default).conds = true → testBit256 aliveP t = true) →
      curM + remMinusCap α minusL finishM vars.size k ≤ evalInsts α minusL →
      (∀ t < minusL.length, (minusL.getD t default).conds.isEmpty = false →
        ((List.range vars.size).any (fun j => testBit64 (finishM.getD j 0) t)) = true →
        testBit64 aliveM t = true →
        ∀ j < k, testBit64 ((keepMinus.getD j #[]).getD (bChoice j) 0) t = true) →
      (∀ r < 128, testBit128 aliveR r = true →
        ∀ j < k, testBit128 ((keepEmb.getD j #[]).getD (bChoice j) Mask128.zero) r = true) →
      dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
        rem k curP curM aliveP aliveM aliveR = true →
      ∃ ec ∈ embs, ∃ reqPure,
        verifyEmbPure d link activeCfgs586 ec = some reqPure ∧
        ∀ vc gr, (vc, gr) ∈ reqPure → α vc = gr := by
  obtain ⟨hnP_256b, hnM_64b, _, _, _, hwPlusAll, hrowsPAll, hrowsMAll, hreadyAll⟩ := split19 hspec
  clear hspec
  have hnP_256 : plusL.length ≤ 256 := of_decide_eq_true hnP_256b
  have hnM_64 : minusL.length ≤ 64 := of_decide_eq_true hnM_64b
  have hwPlus : ∀ t < plusL.length,
      0 ≤ (plusL.getD t default).weight ∧ wPlus.getD t (-1) = (plusL.getD t default).weight := by
    intro t ht
    have h := List.all_eq_true.mp hwPlusAll t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h
  have hrowsP_raw : ∀ k < vars.size,
      (classes.getD k #[]).size ≤ 5 ∧
      ∀ b < (classes.getD k #[]).size, ∀ t < plusL.length,
        (!(testBit256 ((keepPlus.getD k #[]).getD b Mask256.zero) t &&
           testBit256 ((killPlus.getD k #[]).getD b Mask256.zero) t)) = true ∧
        (testBit256 ((keepPlus.getD k #[]).getD b Mask256.zero) t ||
         testBit256 ((killPlus.getD k #[]).getD b Mask256.zero) t) = true ∧
        ((!testBit256 ((killPlus.getD k #[]).getD b Mask256.zero) t ||
          (plusL.getD t default).conds.any fun cd =>
            cd.varCode == vars.getD k 999999 &&
            ((classes.getD k #[]).getD b #[]).toList.all
              (fun val => !(cd.lo ≤ val && val ≤ cd.hi))) = true) := by
    intro k hk
    obtain ⟨hk_nb, _, hk2⟩ := split7 (List.all_eq_true.mp hrowsPAll k (List.mem_range.mpr hk))
    have hnb5 : (classes.getD k #[]).size ≤ 5 := (of_decide_eq_true hk_nb).2
    refine ⟨hnb5, fun b hb t ht => ?_⟩
    have hb_all := List.all_eq_true.mp hk2 b (List.mem_range.mpr hb)
    have ht_all := List.all_eq_true.mp hb_all t (List.mem_range.mpr ht)
    rcases (Bool.and_eq_true _ _).mp ht_all with ⟨ht12, ht3⟩
    rcases (Bool.and_eq_true _ _).mp ht12 with ⟨ht1, ht2⟩
    exact ⟨ht1, ht2, ht3⟩
  clear hrowsPAll hwPlusAll
  have hrowsM := fun t (ht : t < 64) => List.all_eq_true.mp hrowsMAll t (List.mem_range.mpr ht)
  -- Helper extracting a witness whenever `(aliveR.and (readyEmb.getD k Mask128.zero)).isNonZero = true`
  have hextract : ∀ (k : Nat) (hk_le : k ≤ vars.size) (aliveR : Mask128),
      (∀ r < 128, testBit128 aliveR r = true →
        ∀ j < k, testBit128 ((keepEmb.getD j #[]).getD (bChoice j) Mask128.zero) r = true) →
      (aliveR.and (readyEmb.getD k Mask128.zero)).isNonZero = true →
      ∃ ec ∈ embs, ∃ reqPure,
        verifyEmbPure d link activeCfgs586 ec = some reqPure ∧
        ∀ vc gr, (vc, gr) ∈ reqPure → α vc = gr := by
    intro k hk_le aliveR hhistR hnz
    obtain ⟨r, hr128, hbit⟩ := exists_testBit128_of_isNonZero hnz
    rw [testBit128_and] at hbit
    simp only [Bool.and_eq_true] at hbit
    have hr_spec := List.all_eq_true.mp
      (List.all_eq_true.mp hreadyAll k (List.mem_range.mpr (by omega)))
      r (List.mem_range.mpr hr128)
    rw [hbit.2] at hr_spec
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hr_spec
    rcases (Bool.and_eq_true _ _).mp hr_spec with ⟨hr12, hmatch⟩
    rcases (Bool.and_eq_true _ _).mp hr12 with ⟨hr_lt_b, _⟩
    have hr_lt : r < embs.length := of_decide_eq_true hr_lt_b
    cases hwit : verifyEmbWitness d link.toArray vars activeCfgs586 (embs.getD r default) with
    | none => rw [hwit] at hmatch; cases hmatch
    | some reqArr =>
      rw [hwit] at hmatch
      cases hpure : verifyEmbPure d link activeCfgs586 (embs.getD r default) with
      | none => rw [hpure] at hmatch; cases hmatch
      | some reqPure =>
        rw [hpure] at hmatch
        dsimp only at hmatch
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmatch
        obtain ⟨⟨_, hpure_sub⟩, hreqs_ok⟩ := hmatch
        have hec_mem : embs.getD r default ∈ embs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
          exact List.getElem_mem hr_lt
        refine ⟨embs.getD r default, hec_mem, reqPure, hpure, ?_⟩
        intro vc gr hmem_pure
        have hmem_arr : (vc, gr) ∈ reqArr.toList := hpure_sub (vc, gr) hmem_pure
        have hok_pair := hreqs_ok (vc, gr) hmem_arr
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
          List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok_pair
        obtain ⟨j, hj_lt, hvc_eq, hj_cls⟩ := hok_pair
        have hj_vars : j < vars.size := by omega
        obtain ⟨hbj_lt, hα_mem⟩ := hbChoice j hj_vars
        have hkeep_jr := hhistR r hr128 hbit.1 j hj_lt
        rcases hj_cls (bChoice j) hbj_lt with hnk | hsingle
        · rw [hkeep_jr] at hnk; cases hnk
        · rw [hsingle] at hα_mem
          have hα_eq : α (vars.getD j 999999) = gr := by simpa using hα_mem
          rwa [hvc_eq] at hα_eq
  intro rem
  induction rem with
  | zero =>
    intro k curP curM aliveP aliveM aliveR hsum hcurP hboundP hsatP hcurM _ hhistR hdfs
    have hubP : evalInsts α plusL ≤ curP := by
      rw [evalInsts_eq_sumRange, hcurP,
          sumRangeInt_trim hnP_256 _ (fun t hge _ => by
            cases hb : testBit256 aliveP t
            · rfl
            · exact absurd (hboundP t hb) (by omega))]
      apply sumRangeInt_le
      intro t ht
      have hw_eq : wPlus.getD t 0 = (plusL.getD t default).weight := by
        have h := (hwPlus t ht).2
        by_cases hsz : t < wPlus.size
        · simp [Array.getD, hsz] at h ⊢; exact h
        · have : wPlus.getD t (-1) = -1 := by simp [Array.getD, hsz]
          have hw0 := (hwPlus t ht).1; omega
      rw [hw_eq]
      cases hs : condsSat α (plusL.getD t default).conds
      · cases testBit256 aliveP t
        · exact Int.le_refl 0
        · exact (hwPlus t ht).1
      · rw [hsatP t ht hs]; exact Int.le_refl _
    have hrem0 : 0 ≤ remMinusCap α minusL finishM vars.size k := by
      apply sumRangeInt_nonneg
      intro t ht; dsimp only
      split
      · have hm := hrowsM t (by omega)
        rw [ite_eq_right_iff.mpr (by omega)] at hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        exact hm.1.1
      · exact Int.le_refl 0
    have hnot_le : ¬ (base + curP - curM ≤ 0) := by omega
    unfold dfsPure at hdfs
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_le)] at hdfs
    by_cases hnz : (aliveR.and (readyEmb.getD k Mask128.zero)).isNonZero = true
    · exact hextract k (by omega) aliveR hhistR hnz
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)] at hdfs
      cases hdfs
  | succ rem ih =>
    intro k curP curM aliveP aliveM aliveR hsum hcurP hboundP hsatP hcurM hhistM hhistR hdfs
    have hk : k < vars.size := by omega
    let bk := bChoice k
    obtain ⟨hbk_lt, hα_mem_k⟩ := hbChoice k hk
    have hrow_k := (hrowsP_raw k hk).2 bk hbk_lt
    let kp := (keepPlus.getD k #[]).getD bk Mask256.zero
    let kl := (killPlus.getD k #[]).getD bk Mask256.zero
    have hpart : ∀ t < plusL.length,
        (!(testBit256 kp t && testBit256 kl t)) = true ∧
        (testBit256 kp t || testBit256 kl t) = true ∧
        (testBit256 kl t = true → condsSat α (plusL.getD t default).conds = false) := by
      intro t ht
      have ht_spec := hrow_k t ht
      refine ⟨ht_spec.1, ht_spec.2.1, fun hdt => ?_⟩
      have hor2 := ht_spec.2.2
      simp only [Bool.or_eq_true] at hor2
      rcases hor2 with hnd | hany
      · dsimp only [kl] at hdt; rw [hdt] at hnd; cases hnd
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          Bool.not_eq_true'] at hany
        obtain ⟨cd, hcd_mem, hvc_eq, hall_out⟩ := hany
        rw [Bool.eq_false_iff]
        intro hcs
        unfold condsSat at hcs
        have hcd_ok := List.all_eq_true.mp hcs cd hcd_mem
        simp only [decide_eq_true_eq] at hcd_ok
        rw [hvc_eq] at hcd_ok
        have hout := hall_out (α (vars.getD k 999999)) hα_mem_k
        rw [decide_eq_true hcd_ok.1, decide_eq_true hcd_ok.2] at hout
        cases hout
    obtain ⟨hnp_eq, hnp_bound, hnp_sat, hubP⟩ :=
      plus_step_invariant α plusL wPlus aliveP kp kl curP hnP_256 hwPlus hcurP hboundP hsatP hpart
    let keepRowM := (keepMinus.getD k #[]).getD bk 0
    have hwMinus : ∀ t < minusL.length, 0 ≤ (minusL.getD t default).weight ∧
        wMinus.getD t (-1) = (minusL.getD t default).weight := by
      intro t ht
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      exact hm.1
    have hfin_out : ∀ t, minusL.length ≤ t → t < 64 → testBit64 (finishM.getD k 0) t = false := by
      intro t hge hlt
      have hm := hrowsM t hlt
      rw [ite_eq_left_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hm
      exact hm.2 k hk
    have hfin_empty : ∀ t < minusL.length, (minusL.getD t default).conds.isEmpty = true →
        testBit64 (finishM.getD k 0) t = false := by
      intro t ht hempty
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true] at hm
      have hm2 := hm.2
      rw [hempty] at hm2
      simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hm2
      exact hm2.2 k hk
    have hfin_unique : ∀ t < minusL.length, (minusL.getD t default).conds.isEmpty = false →
        ((List.range vars.size).filter (fun j => testBit64 (finishM.getD j 0) t)).length ≤ 1 := by
      intro t ht hempty
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true] at hm
      have hm2 := hm.2
      rw [hempty] at hm2
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hm2
      exact hm2.1
    have hsat_of_alive : ∀ t < minusL.length, (minusL.getD t default).conds.isEmpty = false →
        testBit64 (finishM.getD k 0) t = true →
        testBit64 (aliveM &&& keepRowM) t = true →
        condsSat α (minusL.getD t default).conds = true := by
      intro t ht hempty hfk hal
      rw [testBit64_and] at hal
      simp only [Bool.and_eq_true] at hal
      have hm := hrowsM t (by omega)
      rw [ite_eq_right_iff.mpr (by omega)] at hm
      simp only [Bool.and_eq_true] at hm
      have hm2 := hm.2
      rw [hempty] at hm2
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        List.mem_filter, List.mem_range] at hm2
      have hk_spec := (hm2.2 k ⟨hk, hfk⟩).2
      unfold condsSat
      rw [List.all_eq_true]
      intro cd hcd
      have hcd_spec := hk_spec cd hcd
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcd_spec
      obtain ⟨j, hj_le, hvc_eq, hj_keep⟩ := hcd_spec
      have hj_vars : j < vars.size := by omega
      obtain ⟨hbj_lt, hα_mem_j⟩ := hbChoice j hj_vars
      have hkeep_j : testBit64 ((keepMinus.getD j #[]).getD (bChoice j) 0) t = true := by
        by_cases hjk : j = k
        · subst hjk; exact hal.2
        · have hany_t : ((List.range vars.size).any (fun u => testBit64 (finishM.getD u 0) t)) = true :=
            List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, hfk⟩
          exact hhistM t ht hempty hany_t hal.1 j (by omega)
      rcases hj_keep (bChoice j) hbj_lt with hnk | hall_in
      · rw [hkeep_j] at hnk; cases hnk
      · have hin := hall_in (α (vars.getD j 999999)) hα_mem_j
        rwa [← hvc_eq] at hin
    obtain ⟨hnm_le, hrem_nonneg⟩ :=
      minus_step_invariant α minusL wMinus finishM vars.size k hk curM aliveM keepRowM
        hnM_64 hwMinus hfin_out hfin_empty hfin_unique hsat_of_alive
    dsimp only [keepRowM] at hnm_le
    have hnot_le : ¬ (base + curP - curM ≤ 0) := by omega
    unfold dfsPure at hdfs
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_le)] at hdfs
    by_cases hnz : (aliveR.and (readyEmb.getD k Mask128.zero)).isNonZero = true
    · exact hextract k (by omega) aliveR hhistR hnz
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)] at hdfs
      dsimp only at hdfs
      simp only [Bool.and_eq_true] at hdfs
      obtain ⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩ := hdfs
      have hnb_le5 : (classes.getD k #[]).size ≤ 5 := (hrowsP_raw k hk).1
      have hbk_lt5 : bk < 5 := by omega
      have hstep_bk :
          (if bk ≥ (classes.getD k #[]).size then true
           else
             let deadPNow := aliveP.and ((killPlus.getD k #[]).getD bk Mask256.zero)
             let np := curP - sumMask256Pure deadPNow wPlus
             let nextAliveP := aliveP.and ((keepPlus.getD k #[]).getD bk Mask256.zero)
             let nextAliveM := aliveM &&& ((keepMinus.getD k #[]).getD bk 0)
             let satMNow := nextAliveM &&& finishM.getD k 0
             let nm := curM + sumMask64Pure satMNow wMinus 0
             let nextAliveR := aliveR.and ((keepEmb.getD k #[]).getD bk Mask128.zero)
             dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
               rem (k + 1) np nm nextAliveP nextAliveM nextAliveR) = true := by
        rcases (show bk = 0 ∨ bk = 1 ∨ bk = 2 ∨ bk = 3 ∨ bk = 4 by omega) with
          hbk | hbk | hbk | hbk | hbk
        · rw [hbk]; exact hs0
        · rw [hbk]; exact hs1
        · rw [hbk]; exact hs2
        · rw [hbk]; exact hs3
        · rw [hbk]; exact hs4
      have hnot_ge : ¬ bk ≥ (classes.getD k #[]).size := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_ge)] at hstep_bk
      dsimp only at hstep_bk
      refine ih (k + 1) _ _ _ _ _ (by omega) hnp_eq hnp_bound hnp_sat (by omega) ?_ ?_ hstep_bk
      · intro t ht hempty hany hal2 j hj
        rw [testBit64_and] at hal2
        simp only [Bool.and_eq_true] at hal2
        by_cases hjk : j = k
        · subst hjk; exact hal2.2
        · exact hhistM t ht hempty hany hal2.1 j (by omega)
      · intro r hr128 halR2 j hj
        rw [testBit128_and] at halR2
        simp only [Bool.and_eq_true] at halR2
        by_cases hjk : j = k
        · subst hjk; exact halR2.2
        · exact hhistR r hr128 halR2.1 j (by omega)

private theorem verifyWord_from_spec_and_dfs
    (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (d : Nat) (link : List Nat) (plusL minusL : List InstPure) (embs : List EmbCert)
    (base : Int) (vars : Array Nat) (classes : Array (Array (Array Nat)))
    (wPlus : Array Int) (initPlusSum : Int) (initAliveP : Mask256)
    (keepPlus killPlus : Array (Array Mask256))
    (wMinus : Array Int) (initSureMinus : Int) (initAliveM : UInt64)
    (finishM : Array UInt64) (keepMinus : Array (Array UInt64))
    (initAliveR : Mask128) (readyEmb : Array Mask128) (keepEmb : Array (Array Mask128))
    (hspec : checkWordMasksSpec d link plusL minusL embs vars classes
      wPlus initPlusSum initAliveP keepPlus killPlus
      wMinus initSureMinus initAliveM finishM keepMinus
      initAliveR readyEmb keepEmb = true)
    (hdfs : dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
      vars.size 0 initPlusSum initSureMinus initAliveP initAliveM initAliveR = true)
    (hpos : base + evalInsts α plusL - evalInsts α minusL > 0) :
    ∃ ec ∈ embs, ∃ reqPure,
      verifyEmbPure d link activeCfgs586 ec = some reqPure ∧
      ∀ vc gr, (vc, gr) ∈ reqPure → α vc = gr := by
  obtain ⟨hnP_256b, _, hinitPb, hinitMb, hinitAlivePAll, hwPlusAll, hrowsPAll, hrowsMAll, _⟩ :=
    split19 hspec
  have hnP_256 : plusL.length ≤ 256 := of_decide_eq_true hnP_256b
  have hinitP : initPlusSum = sumIntList (plusL.map (·.weight)) := beq_iff_eq.mp hinitPb
  have hinitM : initSureMinus = sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight)) :=
    beq_iff_eq.mp hinitMb
  have hinitAliveP : ∀ t < 256, testBit256 initAliveP t = decide (t < plusL.length) := by
    intro t ht
    exact beq_iff_eq.mp (List.all_eq_true.mp hinitAlivePAll t (List.mem_range.mpr ht))
  have hwPlus : ∀ t < plusL.length,
      0 ≤ (plusL.getD t default).weight ∧ wPlus.getD t (-1) = (plusL.getD t default).weight := by
    intro t ht
    have h := List.all_eq_true.mp hwPlusAll t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact h
  have hrowsM := fun t (ht : t < 64) => List.all_eq_true.mp hrowsMAll t (List.mem_range.mpr ht)
  let bChoice (k : Nat) : Nat :=
    let clsK := classes.getD k #[]
    ((List.range clsK.size).find? fun b =>
      decide (α (vars.getD k 999999) ∈ (clsK.getD b #[]).toList)).getD 0
  have hbChoice : ∀ k < vars.size,
      bChoice k < (classes.getD k #[]).size ∧
      α (vars.getD k 999999) ∈ ((classes.getD k #[]).getD (bChoice k) #[]).toList := by
    intro k hk
    obtain ⟨_, hcovAll, _⟩ := split7 (List.all_eq_true.mp hrowsPAll k (List.mem_range.mpr hk))
    have hcov := List.all_eq_true.mp hcovAll
    have hval_in : α (vars.getD k 999999) ∈ ([5, 6, 7, 8, 9] : List Nat) := by
      have := hα (vars.getD k 999999)
      rcases (show α (vars.getD k 999999) = 5 ∨ α (vars.getD k 999999) = 6 ∨
                   α (vars.getD k 999999) = 7 ∨ α (vars.getD k 999999) = 8 ∨
                   α (vars.getD k 999999) = 9 by omega) with h | h | h | h | h <;> (rw [h]; decide)
    have hany := hcov _ hval_in
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hany
    obtain ⟨b0, hb0_lt, hb0_mem⟩ := hany
    dsimp only [bChoice]
    cases hf : (List.range (classes.getD k #[]).size).find?
        (fun b => decide (α (vars.getD k 999999) ∈ ((classes.getD k #[]).getD b #[]).toList)) with
    | none =>
      have hall := List.find?_eq_none.mp hf b0 (List.mem_range.mpr hb0_lt)
      rw [decide_eq_true hb0_mem] at hall
      exact False.elim (hall rfl)
    | some b =>
      simp only [Option.getD_some]
      have hmem_r := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [decide_eq_true_eq] at hpred
      exact ⟨List.mem_range.mp hmem_r, hpred⟩
  have hcurP0 : initPlusSum = sumRangeInt 256 (fun t =>
      if testBit256 initAliveP t then wPlus.getD t 0 else 0) := by
    rw [hinitP, sumIntList_map_weight,
        sumRangeInt_trim hnP_256 _ (fun t hge hlt => by
          rw [hinitAliveP t hlt]; simp [show ¬ t < plusL.length by omega])]
    apply sumRangeInt_congr
    intro t ht
    rw [hinitAliveP t (by omega), decide_eq_true ht]
    simp only [ite_true]
    have h := (hwPlus t ht).2
    by_cases hsz : t < wPlus.size
    · simp [Array.getD, hsz] at h ⊢; exact h.symm
    · have : wPlus.getD t (-1) = -1 := by simp [Array.getD, hsz]
      have hw0 := (hwPlus t ht).1; omega
  have hboundP0 : ∀ t, testBit256 initAliveP t = true → t < plusL.length := by
    intro t ht
    by_cases hlt256 : t < 256
    · rw [hinitAliveP t hlt256, decide_eq_true_eq] at ht; exact ht
    · unfold testBit256 testBit64 at ht
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega)] at ht
      have hlt_pow : initAliveP.w3.toNat < 2 ^ (t - 192) :=
        Nat.lt_of_lt_of_le initAliveP.w3.toNat_lt
          (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ t - 192))
      rw [Nat.testBit_lt_two_pow hlt_pow] at ht
      cases ht
  have hsatP0 : ∀ t < plusL.length, condsSat α (plusL.getD t default).conds = true →
      testBit256 initAliveP t = true := by
    intro t ht _
    rw [hinitAliveP t (by omega)]
    exact decide_eq_true ht
  have hwM_nonneg : ∀ t < minusL.length, 0 ≤ (minusL.getD t default).weight := by
    intro t ht
    have hm := hrowsM t (by omega)
    rw [ite_eq_right_iff.mpr (by omega)] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1
  have hcurM0 := minus_init_le α minusL finishM vars.size initSureMinus hinitM hwM_nonneg
  exact dfsPure_sound_of_path α hα d link plusL minusL embs base vars classes
    wPlus initPlusSum initAliveP keepPlus killPlus
    wMinus initSureMinus initAliveM finishM keepMinus
    initAliveR readyEmb keepEmb hspec hpos bChoice hbChoice
    vars.size 0 initPlusSum initSureMinus initAliveP initAliveM initAliveR
    (by omega) hcurP0 hboundP0 hsatP0 hcurM0
    (fun _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    hdfs

private theorem verifyWordPure_peel (d : Nat) (link : List Nat) (embs : List EmbCert)
    (hver : verifyWordPure d link embs = true) :
    (2520 * (6 - (d : Int)) + sumIntList ((buildUbPure d link).1.map (·.weight)) -
      sumIntList (((buildUbPure d link).2.filter (·.conds.isEmpty)).map (·.weight)) ≤ 0) ∨
    ∃ vars classes wPlus initPlusSum initAliveP keepPlus killPlus
      wMinus initSureMinus initAliveM finishM keepMinus initAliveR readyEmb keepEmb,
      checkWordMasksSpec d link (buildUbPure d link).1 (buildUbPure d link).2 embs vars classes
        wPlus initPlusSum initAliveP keepPlus killPlus
        wMinus initSureMinus initAliveM finishM keepMinus
        initAliveR readyEmb keepEmb = true ∧
      dfsPure (2520 * (6 - (d : Int))) classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
        vars.size 0 initPlusSum initSureMinus initAliveP initAliveM initAliveR = true := by
  unfold verifyWordPure at hver
  generalize buildUbPure d link = ub at hver ⊢
  rcases ub with ⟨plusL, minusL⟩
  dsimp only at hver ⊢
  by_cases htriv : 2520 * (6 - (d : Int)) + sumIntList (plusL.map (·.weight)) -
      sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight)) ≤ 0
  · exact Or.inl htriv
  · rw [ite_eq_right_iff.mpr (fun h => absurd h htriv)] at hver
    exact Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ((Bool.and_eq_true _ _).mp hver).1, ((Bool.and_eq_true _ _).mp hver).2⟩

theorem verifyWordPure_sound (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    {d : Nat} {link : List Nat} {embs : List EmbCert}
    (hver : verifyWordPure d link embs = true)
    (hpos : 2520 * (6 - (d : Int)) + evalInsts α (buildUbPure d link).1 -
              evalInsts α (buildUbPure d link).2 > 0) :
    ∃ ec ∈ embs, ∃ reqPure,
      verifyEmbPure d link activeCfgs586 ec = some reqPure ∧
      ∀ vc gr, (vc, gr) ∈ reqPure → α vc = gr := by
  rcases verifyWordPure_peel d link embs hver with htriv |
    ⟨vars, classes, wPlus, initPlusSum, initAliveP, keepPlus, killPlus,
     wMinus, initSureMinus, initAliveM, finishM, keepMinus, initAliveR, readyEmb, keepEmb,
     hspec, hdfs⟩
  · rcases hub : buildUbPure d link with ⟨plusL, minusL⟩
    rw [hub] at htriv hpos
    dsimp only at htriv hpos
    exfalso
    have h_out_nonneg : ∀ (p : Part3B) (is : List Nat),
        (∀ I ∈ (buildOutSectorPure d link p is).1, 0 ≤ I.weight) ∧
        (∀ I ∈ (buildOutSectorPure d link p is).2, 0 ≤ I.weight) := by
      intro p is
      induction is with
      | nil => simp [buildOutSectorPure]
      | cons i rest ih =>
        unfold buildOutSectorPure
        rcases hrec : buildOutSectorPure d link p rest with ⟨pl, ml⟩
        rw [hrec] at ih
        dsimp only at ih ⊢
        cases fitRulePure d link true i p with
        | none => exact ih
        | some cs =>
          dsimp only
          by_cases hw : p.weight > 0
          · rw [ite_eq_left_iff.mpr (fun h => absurd hw h)]
            refine ⟨ih.1, ?_⟩
            intro I hI; rcases List.mem_cons.mp hI with rfl | hI
            · dsimp only; omega
            · exact ih.2 I hI
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hw)]
            refine ⟨?_, ih.2⟩
            intro I hI; rcases List.mem_cons.mp hI with rfl | hI
            · dsimp only; omega
            · exact ih.1 I hI
    have h_outAll_nonneg : ∀ (ps : List Part3B),
        (∀ I ∈ (buildOutAllPure d link ps).1, 0 ≤ I.weight) ∧
        (∀ I ∈ (buildOutAllPure d link ps).2, 0 ≤ I.weight) := by
      intro ps
      induction ps with
      | nil => simp [buildOutAllPure]
      | cons p rest ih =>
        unfold buildOutAllPure
        have h1 := h_out_nonneg p (List.range d)
        rcases h1p : buildOutSectorPure d link p (List.range d) with ⟨p1, m1⟩
        rcases h2p : buildOutAllPure d link rest with ⟨p2, m2⟩
        rw [h1p] at h1; rw [h2p] at ih
        dsimp only at h1 ih ⊢
        refine ⟨fun I hI => ?_, fun I hI => ?_⟩
        · rcases List.mem_append.mp hI with h | h
          · exact h1.1 I h
          · exact ih.1 I h
        · rcases List.mem_append.mp hI with h | h
          · exact h1.2 I h
          · exact ih.2 I h
    have h_in_nonneg : ∀ (i : Nat) (ps : List Part3B),
        (∀ I ∈ (buildInSectorPure d link i ps).1, 0 ≤ I.weight) ∧
        (∀ I ∈ (buildInSectorPure d link i ps).2, 0 ≤ I.weight) := by
      intro i ps
      induction ps with
      | nil => simp [buildInSectorPure]
      | cons p rest ih =>
        unfold buildInSectorPure
        rcases hrec : buildInSectorPure d link i rest with ⟨pl, ml⟩
        rw [hrec] at ih
        dsimp only at ih ⊢
        cases fitRulePure d link false i p with
        | none => exact ih
        | some cs =>
          dsimp only
          by_cases hw : p.weight > 0
          · rw [ite_eq_left_iff.mpr (fun h => absurd hw h)]
            refine ⟨?_, ih.2⟩
            intro I hI; rcases List.mem_cons.mp hI with rfl | hI
            · dsimp only; omega
            · exact ih.1 I hI
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hw)]
            refine ⟨ih.1, ?_⟩
            intro I hI; rcases List.mem_cons.mp hI with rfl | hI
            · dsimp only; omega
            · exact ih.2 I hI
    have h_inAll_nonneg : ∀ (is : List Nat),
        (∀ I ∈ (buildInAllPure d link is).1, 0 ≤ I.weight) ∧
        (∀ I ∈ (buildInAllPure d link is).2, 0 ≤ I.weight) := by
      intro is
      induction is with
      | nil => simp [buildInAllPure]
      | cons i rest ih =>
        unfold buildInAllPure
        have h1 := h_in_nonneg i rules281.toList
        rcases h1p : buildInSectorPure d link i rules281.toList with ⟨p1, m1⟩
        rcases h2p : buildInAllPure d link rest with ⟨p2, m2⟩
        rw [h1p] at h1; rw [h2p] at ih
        dsimp only at h1 ih ⊢
        refine ⟨fun I hI => ?_, fun I hI => ?_⟩
        · rcases List.mem_append.mp hI with h | h
          · exact h1.1 I h
          · exact ih.1 I h
        · rcases List.mem_append.mp hI with h | h
          · exact h1.2 I h
          · exact ih.2 I h
    have h_ub_nonneg : (∀ I ∈ plusL, 0 ≤ I.weight) ∧ (∀ I ∈ minusL, 0 ≤ I.weight) := by
      unfold buildUbPure at hub
      have hi := h_inAll_nonneg (List.range d)
      rcases hIn : buildInAllPure d link (List.range d) with ⟨pi, mi⟩
      rw [hIn] at hub hi
      by_cases hd58 : (5 ≤ d && d ≤ 8) = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hd58 h)] at hub
        have ho := h_outAll_nonneg rules281.toList
        rcases hOut : buildOutAllPure d link rules281.toList with ⟨po, mo⟩
        rw [hOut] at hub ho
        dsimp only at hub hi ho
        injection hub with hp_eq hm_eq
        rw [← hp_eq, ← hm_eq]
        refine ⟨fun I hI => ?_, fun I hI => ?_⟩
        · rcases List.mem_append.mp hI with h | h
          · exact ho.1 I h
          · exact hi.1 I h
        · rcases List.mem_append.mp hI with h | h
          · exact ho.2 I h
          · exact hi.2 I h
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hd58)] at hub
        dsimp only at hub hi
        injection hub with hp_eq hm_eq
        rw [← hp_eq, ← hm_eq]
        exact ⟨hi.1, hi.2⟩
    have hle_plus : evalInsts α plusL ≤ sumIntList (plusL.map (·.weight)) := by
      rw [evalInsts_eq_sumRange, sumIntList_map_weight]
      apply sumRangeInt_le
      intro t ht
      have hmem : plusL.getD t default ∈ plusL := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        exact List.getElem_mem ht
      have hw0 := h_ub_nonneg.1 _ hmem
      cases condsSat α (plusL.getD t default).conds <;> omega
    have hge_minus : sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight)) ≤ evalInsts α minusL := by
      rw [sumIntList_filter_empty, evalInsts_eq_sumRange]
      apply sumRangeInt_le
      intro t ht
      have hmem : minusL.getD t default ∈ minusL := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        exact List.getElem_mem ht
      have hw0 := h_ub_nonneg.2 _ hmem
      cases hempty : (minusL.getD t default).conds.isEmpty
      · simp only [Bool.false_eq_true, ite_false]
        cases condsSat α (minusL.getD t default).conds <;> omega
      · have hc : (minusL.getD t default).conds = [] := List.isEmpty_iff.mp hempty
        have hsat : condsSat α (minusL.getD t default).conds = true := by
          unfold condsSat; rw [hc]; rfl
        rw [hsat]
        simp only [ite_true]
        omega
    omega
  · generalize buildUbPure d link = ub at hspec hpos
    exact verifyWord_from_spec_and_dfs α hα d link
      ub.1 ub.2 embs (2520 * (6 - (d : Int)))
      vars classes wPlus initPlusSum initAliveP keepPlus killPlus
      wMinus initSureMinus initAliveM finishM keepMinus
      initAliveR readyEmb keepEmb hspec hdfs hpos

theorem verifyWordsLoopPure_lookup {d : Nat} {bs : ByteArray} :
    ∀ {expected : List (List Nat)} {pos : Nat} {link : List Nat},
      verifyWordsLoopPure d bs expected pos = true →
      link ∈ expected →
      ∃ embs, verifyWordPure d link embs = true
  | [], _, _, _, hmem => by cases hmem
  | expLink :: rest, pos, link, hloop, hmem => by
    unfold verifyWordsLoopPure at hloop
    cases hread : readNatsPure d bs pos with
    | none => rw [hread] at hloop; cases hloop
    | some lkPos =>
      rcases lkPos with ⟨lk, pos1⟩
      rw [hread] at hloop
      dsimp only at hloop
      simp only [Bool.and_eq_true] at hloop
      obtain ⟨_, hrest⟩ := hloop
      cases hhex : readHex3 bs pos1 with
      | none => rw [hhex] at hrest; cases hrest
      | some nEmbs =>
        rw [hhex] at hrest
        dsimp only at hrest
        cases hp : parseEmbsListPure nEmbs bs (pos1 + 3) with
        | none => rw [hp] at hrest; cases hrest
        | some embsPos =>
          rcases embsPos with ⟨embs, pos2⟩
          rw [hp] at hrest
          dsimp only at hrest
          simp only [Bool.and_eq_true] at hrest
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact ⟨embs, hrest.1⟩
          · exact verifyWordsLoopPure_lookup hrest.2 htail

theorem verifyShardPure_lookup {d : Nat} {hexCert : String} {link : List Nat}
    (hsh : verifyShardPure d hexCert = true)
    (hmem : link ∈ expectedWordsPure d) :
    ∃ embs, verifyWordPure d link embs = true := by
  unfold verifyShardPure at hsh
  dsimp only at hsh
  cases hh6 : readHex6 hexCert.toUTF8 0 with
  | none => rw [hh6] at hsh; cases hsh
  | some nWords =>
    rw [hh6] at hsh
    simp only [Bool.and_eq_true] at hsh
    exact verifyWordsLoopPure_lookup hsh.2 hmem

theorem expectedWordsPure_verified_5_to_15 {d : Nat} {link : List Nat}
    (hd5 : 5 ≤ d) (hd15 : d ≤ 15) (hmem : link ∈ expectedWordsPure d) :
    ∃ embs, verifyWordPure d link embs = true := by
  rcases (show d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨
               d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifyShardPure_lookup certPure_d05_ok hmem
  · exact verifyShardPure_lookup certPure_d06_ok hmem
  · exact verifyShardPure_lookup certPure_d07_ok hmem
  · exact verifyShardPure_lookup certPure_d08_ok hmem
  · exact verifyShardPure_lookup certPure_d09_ok hmem
  · exact verifyShardPure_lookup certPure_d10_ok hmem
  · exact verifyShardPure_lookup certPure_d11_ok hmem
  · exact verifyShardPure_lookup certPure_d12_ok hmem
  · exact verifyShardPure_lookup certPure_d13_ok hmem
  · exact verifyShardPure_lookup certPure_d14_ok hmem
  · exact verifyShardPure_lookup certPure_d15_ok hmem

/-! ## 6. Completeness of `genCanonLinksPure` and `genCplusWordsPure` -/

theorem head_le_of_isCanonLinkPure {w : List Nat} (hw : isCanonLinkPure w = true)
    {v0 : Nat} (hhd : w.head? = some v0) {r : Nat} (hr : r < w.length) :
    v0 ≤ w.getD r 0 := by
  cases w with
  | nil => simp at hhd
  | cons x xs =>
    simp at hhd; subst hhd
    unfold isCanonLinkPure at hw
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hw
    have hr_spec := (hw r hr).1
    let rot := (List.range (x :: xs).length).map fun i =>
      (x :: xs).getD ((i + r) % (x :: xs).length) 0
    change cmpLexList rot (x :: xs) ≠ .lt at hr_spec
    have hrot_len : 0 < rot.length := by simp [rot]
    cases hrot : rot with
    | nil => rw [hrot] at hrot_len; simp at hrot_len
    | cons y ys =>
      have hy : y = (x :: xs).getD r 0 := by
        have h0 : rot[0]'hrot_len = y := by simp [hrot]
        have h1 : rot[0]'hrot_len = (x :: xs).getD ((0 + r) % (x :: xs).length) 0 := by
          simp [rot]
        rw [Nat.zero_add, Nat.mod_eq_of_lt hr] at h1
        exact h0.symm.trans h1
      rw [hrot] at hr_spec
      simp only [cmpLexList] at hr_spec
      by_cases hlt : y < x
      · have hcmp : compare y x = .lt := by simp [compare, compareOfLessAndEq, hlt]
        rw [hcmp] at hr_spec
        exact absurd rfl hr_spec
      · omega

theorem genCanonLinksPure_go_complete : ∀ (sfx pref : List Nat),
    isCanonLinkPure (pref ++ sfx) = true →
    (∀ x ∈ sfx, 5 ≤ x ∧ x ≤ 9) →
    (∀ x ∈ sfx, (match pref.head? with | none => 5 | some v0 => v0) ≤ x) →
    (pref ++ sfx) ∈ genCanonLinksPure.go sfx.length pref
  | [], pref, hcan, _, _ => by
    simp only [List.append_nil] at hcan ⊢
    simp [genCanonLinksPure.go, hcan]
  | v :: rest, pref, hcan, h59, hlo => by
    simp only [List.length_cons]
    unfold genCanonLinksPure.go
    rw [List.mem_flatMap]
    have hv59 := h59 v List.mem_cons_self
    have hv_lo := hlo v List.mem_cons_self
    refine ⟨v, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, decide_eq_true hv_lo⟩
      rcases (show v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> simp
    · rw [show pref ++ (v :: rest) = (pref ++ [v]) ++ rest by simp] at hcan ⊢
      apply genCanonLinksPure_go_complete rest (pref ++ [v]) hcan
      · intro x hx; exact h59 x (List.mem_cons_of_mem _ hx)
      · intro x hx
        cases pref with
        | nil =>
          simp only [List.nil_append, List.head?_cons] at hcan ⊢
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have hget : (v :: rest).getD (i + 1) 0 = rest[i] := by
            rw [list_getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
                Option.getD_some]
          rw [← hget]
          exact head_le_of_isCanonLinkPure hcan rfl (by simp; omega)
        | cons v0 ps =>
          simpa using hlo x (List.mem_cons_of_mem _ hx)

theorem genCanonLinksPure_complete {d : Nat} {w : List Nat}
    (hlen : w.length = d) (h59 : ∀ x ∈ w, 5 ≤ x ∧ x ≤ 9) (hcan : isCanonLinkPure w = true) :
    w ∈ genCanonLinksPure d := by
  unfold genCanonLinksPure
  rw [← hlen]
  simpa using genCanonLinksPure_go_complete w [] (by simpa using hcan) h59 (fun x hx => (h59 x hx).1)

theorem foldl_add_le : ∀ (xs : List Nat) (f g : Nat → Int) (s1 s2 : Int),
    s1 ≤ s2 → (∀ x ∈ xs, f x ≤ g x) →
    xs.foldl (fun acc x => acc + f x) s1 ≤ xs.foldl (fun acc x => acc + g x) s2
  | [], _, _, s1, s2, hs, _ => hs
  | x :: xs, f, g, s1, s2, hs, hfg => by
    simp only [List.foldl_cons]
    have hx := hfg x List.mem_cons_self
    exact foldl_add_le xs f g (s1 + f x) (s2 + g x) (by omega)
      (fun y hy => hfg y (List.mem_cons_of_mem _ hy))

theorem cycSumPure_le_partialBoundPure {d : Nat} (hd5 : 5 ≤ d)
    {emaxC : Array Int}
    (hemaxC : ∀ c, 5 ≤ c → c ≤ 9 → cpMaxAtCenter c ≤ emaxC.getD c 0)
    {w pref sfx : List Nat}
    (hw_eq : w = pref ++ sfx) (hlen : w.length = d) (h59 : ∀ x ∈ w, 5 ≤ x ∧ x ≤ 9) :
    cycSumPure d w ≤ partialBoundPure d emaxC cpMaxGlobal pref := by
  unfold cycSumPure partialBoundPure
  have hbnds := cpMaxBounds_ok
  generalize cp3125Data = cpArr at hbnds ⊢
  dsimp only
  let k := pref.length
  have hk_le : k ≤ d := by
    have : w.length = pref.length + sfx.length := by rw [hw_eq, List.length_append]
    omega
  have hw_bounds : ∀ u < d, 5 ≤ w.getD u 5 ∧ w.getD u 5 ≤ 9 := by
    intro u hu
    have hu_w : u < w.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_w, Option.getD_some]
    exact h59 _ (List.getElem_mem hu_w)
  have hpref_eq : ∀ u < k, pref.getD u 5 = w.getD u 5 := by
    intro u hu
    rw [hw_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hu, List.getElem?_eq_getElem hu, Option.getD_some]
  unfold checkCpMaxBoundsAt at hbnds
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hbnds
  apply foldl_add_le (List.range d) _ _ _ _ (Int.le_refl _)
  intro i hi_mem
  have hi : i < d := List.mem_range.mp hi_mem
  let a := w.getD ((i + d - 2) % d) 5 - 5
  let b := w.getD ((i + d - 1) % d) 5 - 5
  let c := w.getD i 5 - 5
  let dd := w.getD ((i + 1) % d) 5 - 5
  let e := w.getD ((i + 2) % d) 5 - 5
  have ha5 : a < 5 := by have := hw_bounds ((i + d - 2) % d) (Nat.mod_lt _ (by omega)); omega
  have hb5 : b < 5 := by have := hw_bounds ((i + d - 1) % d) (Nat.mod_lt _ (by omega)); omega
  have hc_w := hw_bounds i hi
  have hc5 : c < 5 := by omega
  have hdd5 : dd < 5 := by have := hw_bounds ((i + 1) % d) (Nat.mod_lt _ (by omega)); omega
  have he5 : e < 5 := by have := hw_bounds ((i + 2) % d) (Nat.mod_lt _ (by omega)); omega
  have hcell := hbnds a ha5 b hb5 c hc5 dd hdd5 e he5
  by_cases hwin : (2 ≤ i && i + 2 < pref.length) = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hwin h)]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
    have hm2 : (i + d - 2) % d = i - 2 := by
      rw [show i + d - 2 = (i - 2) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm1 : (i + d - 1) % d = i - 1 := by
      rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hp1 : (i + 1) % d = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hp2 : (i + 2) % d = i + 2 := Nat.mod_eq_of_lt (by omega)
    rw [hpref_eq (i - 2) (by omega), hpref_eq (i - 1) (by omega), hpref_eq i (by omega),
        hpref_eq (i + 1) (by omega), hpref_eq (i + 2) (by omega)]
    rw [hm2, hm1, hp1, hp2]
    exact Int.le_refl _
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hwin)]
    by_cases hik : i < pref.length
    · rw [ite_eq_left_iff.mpr (fun h => absurd hik h), hpref_eq i hik]
      have hwi_eq : c + 5 = w.getD i 5 := by omega
      have hle1 : cpArr.getD (a * 625 + b * 125 + c * 25 + dd * 5 + e) 0 ≤ cpMaxAtCenter (w.getD i 5) := by
        rw [← hwi_eq]; exact hcell.1
      exact Int.le_trans hle1 (hemaxC (w.getD i 5) hc_w.1 hc_w.2)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hik)]
      exact Int.le_trans hcell.1 hcell.2

theorem genCplusWordsPure_go_complete {d : Nat} (hd5 : 5 ≤ d)
    {emaxC : Array Int}
    (hemaxC : ∀ c, 5 ≤ c → c ≤ 9 → cpMaxAtCenter c ≤ emaxC.getD c 0) :
    ∀ (sfx pref : List Nat),
      (pref ++ sfx).length = d →
      isCanonLinkPure (pref ++ sfx) = true →
      0 ≤ cycSumPure d (pref ++ sfx) →
      (∀ x ∈ pref ++ sfx, 5 ≤ x ∧ x ≤ 9) →
      (∀ x ∈ sfx, (match pref.head? with | none => 5 | some v0 => v0) ≤ x) →
      (pref ++ sfx) ∈ genCplusWordsPure.go d emaxC cpMaxGlobal sfx.length pref
  | [], pref, _, hcan, hcyc, _, _ => by
    simp only [List.append_nil] at hcan hcyc ⊢
    simp [genCplusWordsPure.go, hcan, hcyc]
  | v :: rest, pref, hlen, hcan, hcyc, h59, hlo => by
    simp only [List.length_cons]
    unfold genCplusWordsPure.go
    rw [List.mem_flatMap]
    have hv59 := h59 v (List.mem_append.mpr (Or.inr List.mem_cons_self))
    have hv_lo := hlo v List.mem_cons_self
    refine ⟨v, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, decide_eq_true hv_lo⟩
      rcases (show v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> simp
    · dsimp only
      have hassoc : pref ++ (v :: rest) = (pref ++ [v]) ++ rest := by simp
      have hpb := cycSumPure_le_partialBoundPure hd5 hemaxC hassoc hlen h59
      have hpb0 : 0 ≤ partialBoundPure d emaxC cpMaxGlobal (pref ++ [v]) := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hpb0) h)]
      rw [hassoc] at hlen hcan hcyc h59 ⊢
      apply genCplusWordsPure_go_complete hd5 hemaxC rest (pref ++ [v]) hlen hcan hcyc h59
      intro x hx
      cases pref with
      | nil =>
        simp only [List.nil_append, List.head?_cons] at hcan ⊢
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hget : (v :: rest).getD (i + 1) 0 = rest[i] := by
          rw [list_getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              Option.getD_some]
        rw [← hget]
        exact head_le_of_isCanonLinkPure hcan rfl (by simp; omega)
      | cons v0 ps =>
        simpa using hlo x (List.mem_cons_of_mem _ hx)

theorem genCplusWordsPure_complete {d : Nat} (hd5 : 5 ≤ d) {w : List Nat}
    (hlen : w.length = d) (h59 : ∀ x ∈ w, 5 ≤ x ∧ x ≤ 9)
    (hcan : isCanonLinkPure w = true) (hcyc : 0 ≤ cycSumPure d w) :
    w ∈ genCplusWordsPure d := by
  subst hlen
  unfold genCplusWordsPure
  dsimp only
  change ([] ++ w) ∈ _
  apply genCplusWordsPure_go_complete hd5 ?_ w [] rfl (by simpa using hcan)
    (by simpa using hcyc) (by simpa using h59) (fun x hx => (h59 x hx).1)
  intro c hc5 hc9
  have hlt10 : c < 10 := by omega
  have hcond : (decide (5 ≤ c) && decide (c ≤ 9)) = true := by
    rw [decide_eq_true hc5, decide_eq_true hc9]; rfl
  simp only [Array.getD, Array.size_ofFn, hlt10, dite_true, Array.getElem_ofFn, hcond, ite_true]
  exact Int.le_refl _

end DischargingPureSoundness
