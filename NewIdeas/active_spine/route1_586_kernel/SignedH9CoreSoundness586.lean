import H9CircularDPSoundness
import SignedH9DP586
import KarpPure281

/-!
# SignedH9CoreSoundness586: Pure-Kernel (`Init`-Only) Soundness of `SignedH9DP586` & `KarpPure281`

Proves, with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**:
1. `BEq` soundness for `PosSubTable`, `NegSubTable`, and `List InClique`, plus bucket metadata for `rules281`.
2. `collapseR2Rules_sound`: intra-sector `R2` mutex cliquing before stripping `k ≥ 5d` is a sound upper bound
   on exact 2-ball + `R2` incoming rules under `valAtR2`.
3. `narrowInSec3_sound`, `narrowShiftCliques_sound`, `narrowShiftNegToOut_sound`: 2-D `(L_prev, L_next)`
   sub-bucketing and narrow-before-shift instantiation preserve exact evaluation and `SecMutex`.
4. `outPos281_sound`, `outNegClq281_sound`, `posSubCell281_sound`, `negSubCell281_sound`:
   signed rule compilation (`w ∈ {-2, -1, +1, +2, +4}` at `SCALE = 20`) soundly bounds
   `DischargingPure.buildOutAllPure` and `DischargingPure.buildInSectorPure` over `rules281.toList`.
5. `mkLargeSecSigned_sound`, `narrowSSecsMaskT_sound`, `cancelOutInSigned_sound`, `solvePredBBSigned_sound`:
   exact `Nat`-shifted per-sector signed cap solver soundness.
6. `karp_281_sector_bound`: pure-kernel 5-gram Karp bound `≤ cp5Nat281 ≤ 12` for ALL `3,125` 5-grams.
7. `signedH9_extract`: master pure-kernel signed Circular FST DP extraction theorem (`5 ≤ d ≤ 14`),
   guaranteeing an active-`586` embedding hit (`isActive586 e.1 = true`).
-/

namespace SignedH9DP586

open DampedB2Core H9CircularDP DischargingExec DischargingPure Route1Proto586

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)

private theorem nat_ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.ble_eq.mp hc)

private theorem nat_blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.blt_eq.mp hc)

private theorem land_lor_left_ne_zero {a b c : Nat} (h : Nat.land a c ≠ 0) :
    Nat.land (Nat.lor a b) c ≠ 0 := by
  intro hz
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have hb := congrArg (fun n => n.testBit i) hz
  simp at hb ⊢
  exact fun ha => hb (Or.inl ha)

private theorem land_lor_right_ne_zero {a b c : Nat} (h : Nat.land b c ≠ 0) :
    Nat.land (Nat.lor a b) c ≠ 0 := by
  intro hz
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have hb := congrArg (fun n => n.testBit i) hz
  simp at hb ⊢
  exact fun hb' => hb (Or.inr hb')

private theorem all_rangeIsFullPure_eq :
    ∀ l : List Range, l.all rangeIsFullPure = l.all Range.isFull
  | [] => rfl
  | r :: rs => by simp [List.all_cons, rangeIsFullPure_eq r, all_rangeIsFullPure_eq rs]

private theorem evalCondIv_append (v : Nat → Nat) :
    ∀ a b : List CondIv, evalCondIv v (a ++ b) = (evalCondIv v a && evalCondIv v b)
  | [], _ => by simp [evalCondIv]
  | (k, lo, hi) :: rest, b => by
      simp only [List.cons_append, evalCondIv, evalCondIv_append v rest b]
      cases (Nat.ble lo (v k) && Nat.ble (v k) hi) <;> simp

private theorem evalOutList_append (v : Nat → Nat) :
    ∀ a b : List OutRule, evalOutList v (a ++ b) = evalOutList v a + evalOutList v b
  | [], _ => by simp [evalOutList]
  | (w, cs) :: rest, b => by
      simp only [List.cons_append, evalOutList, evalOutList_append v rest b]; omega

private theorem evalBrs_append (v : Nat → Nat) :
    ∀ a b : List (List CondIv), evalBrs v (a ++ b) = (evalBrs v a || evalBrs v b)
  | [], _ => by simp [evalBrs]
  | cs :: rest, b => by
      simp only [List.cons_append, evalBrs, evalBrs_append v rest b]
      cases evalCondIv v cs <;> simp

private theorem evalCliquesSum_append (v : Nat → Nat) :
    ∀ a b : List InClique, evalCliquesSum v (a ++ b) = evalCliquesSum v a + evalCliquesSum v b
  | [], _ => by simp [evalCliquesSum]
  | clq :: rest, b => by
      simp only [List.cons_append, evalCliquesSum, evalCliquesSum_append v rest b]; omega

private theorem divMod3Fast_spec (n : Nat) :
    (divMod3Fast n).1 = n / 3 ∧ (divMod3Fast n).2 = n % 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      unfold divMod3Fast
      have h := ih m (by omega)
      dsimp only
      omega

/-! ## 1. `BEq` Soundness & `rules281` Bucket Metadata -/

theorem eq_of_beq_vec5 {α : Type} {eq : α → α → Bool}
    (heq : ∀ {x y : α}, eq x y = true → x = y) {a b : Vec5 α}
    (h : beqVec5 eq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  rcases b with ⟨b1, b2, b3, b4, b5⟩
  unfold beqVec5 at h
  simp only [Bool.and_eq_true] at h
  rw [heq h.1.1.1.1, heq h.1.1.1.2, heq h.1.1.2, heq h.1.2, heq h.2]

theorem eq_of_beq_inClique_list {a b : List InClique} (h : (a == b) = true) : a = b :=
  eq_of_beq_list (eq_of_beq_list eq_of_beq_inRule) h

theorem eq_of_beq_posSubTable {a b : PosSubTable} (h : beqPosSubTable a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  unfold beqPosSubTable at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have hG : ∀ {x y : PosSubGrid},
      beqVec5 (beqVec5 fun (u v : List InClique) => u == v) x y = true → x = y :=
    fun hxy => eq_of_beq_vec5 (eq_of_beq_vec5 eq_of_beq_inClique_list) hxy
  rw [hG h.1.1.1, hG h.1.1.2, hG h.1.2, hG h.2]

theorem eq_of_beq_negSubTable {a b : NegSubTable} (h : beqNegSubTable a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  unfold beqNegSubTable at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have hG : ∀ {x y : NegSubGrid},
      beqVec5 (beqVec5 fun (u v : List InRule) => u == v) x y = true → x = y :=
    fun hxy => eq_of_beq_vec5 (eq_of_beq_vec5 (eq_of_beq_list eq_of_beq_inRule)) hxy
  rw [hG h.1.1.1, hG h.1.1.2, hG h.1.2, hG h.2]

def checkBuckets281Meta : Bool :=
  rulesPos5.all (fun p => Nat.beq p.nU 5 && isPosWeight p.weight && validRulePure p) &&
  rulesNeg5.all (fun p => Nat.beq p.nU 5 && isNegWeight p.weight && validRulePure p) &&
  rulesPos6.all (fun p => Nat.beq p.nU 6 && isPosWeight p.weight && validRulePure p) &&
  rulesNeg6.all (fun p => Nat.beq p.nU 6 && isNegWeight p.weight && validRulePure p) &&
  rulesPos7.all (fun p => Nat.beq p.nU 7 && isPosWeight p.weight && validRulePure p) &&
  rulesNeg7.all (fun p => Nat.beq p.nU 7 && isNegWeight p.weight && validRulePure p) &&
  rulesPos8.all (fun p => Nat.beq p.nU 8 && isPosWeight p.weight && validRulePure p)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem buckets281_meta_ok : checkBuckets281Meta = true := by decide +kernel

theorem rules281_mem_valid : ∀ p ∈ rules281.toList, validRulePure p = true := by
  rw [rules281_toList_eq_buckets]
  have hm := buckets281_meta_ok
  unfold checkBuckets281Meta at hm
  simp only [Bool.and_eq_true, List.all_eq_true] at hm
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with (((((h5p | h5n) | h6p) | h6n) | h7p) | h7n) | h8p
  · exact (hm.1.1.1.1.1.1 p h5p).2
  · exact (hm.1.1.1.1.1.2 p h5n).2
  · exact (hm.1.1.1.1.2 p h6p).2
  · exact (hm.1.1.1.2 p h6n).2
  · exact (hm.1.1.2 p h7p).2
  · exact (hm.1.2 p h7n).2
  · exact (hm.2 p h8p).2

theorem isPosWeight_spec {w : Int} (h : isPosWeight w = true) :
    w > 0 ∧ (absIntToNat w : Int) = w ∧ Nat.beq (absIntToNat w) 0 = false := by
  cases w with
  | ofNat n =>
    cases n with
    | zero => cases h
    | succ m => exact ⟨by change (0 : Int) < ((m + 1 : Nat) : Int); omega, rfl, rfl⟩
  | negSucc _ => cases h

theorem isNegWeight_spec {w : Int} (h : isNegWeight w = true) :
    w < 0 ∧ (absIntToNat w : Int) = -w ∧ Nat.beq (absIntToNat w) 0 = false := by
  cases w with
  | ofNat _ => cases h
  | negSucc n =>
    refine ⟨Int.negSucc_lt_zero n, ?_, rfl⟩
    simp [absIntToNat]

theorem isPosWeight_iff (w : Int) : isPosWeight w = true ↔ w > 0 := by
  cases w with
  | ofNat n => cases n <;> simp [isPosWeight]
  | negSucc _ => simp [isPosWeight]

theorem isNegWeight_iff (w : Int) : isNegWeight w = true ↔ w < 0 := by
  cases w with
  | ofNat _ => simp [isNegWeight]
  | negSucc _ => simp [isNegWeight]

/-! ## 2. `shiftVal`, `valAtR2`, `collapseR2Rules`, `narrowInSec3`, & `narrowShift*` Soundness -/

def shiftVal (d i : Nat) (v : Nat → Nat) (k : Nat) : Nat :=
  if k < d then v ((k + i) % d)
  else if k < 5 * d then v (shiftB2Only d i k)
  else v k

theorem shiftB2Only_hat {d i u : Nat} (hd : 0 < d) (hi : i < d) (hu : u < d) :
    shiftB2Only d i (d + u) = d + (u + i) % d := by
  unfold shiftB2Only
  have hlt2 : Nat.blt (d + u) (2 * d) = true := Nat.blt_eq.mpr (by omega)
  simp only [hlt2, ite_true, Nat.add_sub_cancel_left]
  congr 1
  by_cases hs : u + i < d
  · simp [Nat.blt_eq.mpr hs, Nat.mod_eq_of_lt hs]
  · have hsf : Nat.blt (u + i) d = false := nat_blt_false hs
    simp only [hsf, Bool.false_eq_true, ite_false]
    have hmod : (u + i) % d = ((u + i - d) + d) % d := congrArg (· % d) (by omega)
    rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem shiftB2Only_fan {d i u r : Nat} (hd : 0 < d) (hi : i < d) (hu : u < d) (hr : r < 3) :
    shiftB2Only d i (2 * d + 3 * u + r) = 2 * d + 3 * ((u + i) % d) + r := by
  unfold shiftB2Only
  have hge2 : Nat.blt (2 * d + 3 * u + r) (2 * d) = false := nat_blt_false (by omega)
  simp only [hge2, Bool.false_eq_true, ite_false]
  have hsub : 2 * d + 3 * u + r - 2 * d = 3 * u + r := by omega
  rw [hsub]
  have hdm := divMod3Fast_spec (3 * u + r)
  rcases heq : divMod3Fast (3 * u + r) with ⟨q, rem⟩
  rw [heq] at hdm
  dsimp only at hdm ⊢
  have hq : q = u := by omega
  have hrem : rem = r := by omega
  rw [hq, hrem]
  congr 2
  by_cases hs : u + i < d
  · simp [Nat.blt_eq.mpr hs, Nat.mod_eq_of_lt hs]
  · have hsf : Nat.blt (u + i) d = false := nat_blt_false hs
    simp only [hsf, Bool.false_eq_true, ite_false]
    have hmod : (u + i) % d = ((u + i - d) + d) % d := congrArg (· % d) (by omega)
    rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem shiftB2Only_zero {d k : Nat} (hd : 0 < d) (hkd : d ≤ k) (hk5 : k < 5 * d) :
    shiftB2Only d 0 k = k := by
  by_cases hk2 : k < 2 * d
  · obtain ⟨u, rfl⟩ : ∃ u, k = d + u := ⟨k - d, by omega⟩
    rw [shiftB2Only_hat hd hd (by omega), Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · have hkeq : k = 2 * d + 3 * ((k - 2 * d) / 3) + (k - 2 * d) % 3 := by omega
    have hqLt : (k - 2 * d) / 3 < d := by omega
    have h1 := shiftB2Only_fan (u := (k - 2 * d) / 3) (r := (k - 2 * d) % 3) hd hd hqLt (by omega)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hqLt] at h1
    rw [← hkeq] at h1
    exact h1

theorem shiftVal_spoke {d i : Nat} {v : Nat → Nat} {u : Nat} (hu : u < d) :
    shiftVal d i v u = v ((u + i) % d) := by
  unfold shiftVal; simp [hu]

theorem shiftVal_hat {d i : Nat} {v : Nat → Nat} {u : Nat} (hd : 0 < d) (hi : i < d) (hu : u < d) :
    shiftVal d i v (d + u) = v (d + (u + i) % d) := by
  unfold shiftVal
  have h1 : ¬ d + u < d := by omega
  have h2 : d + u < 5 * d := by omega
  simp only [h1, h2, ite_false, ite_true]
  rw [shiftB2Only_hat hd hi hu]

theorem shiftVal_fan {d i : Nat} {v : Nat → Nat} {u r : Nat}
    (hd : 0 < d) (hi : i < d) (hu : u < d) (hr : r < 3) :
    shiftVal d i v (2 * d + 3 * u + r) = v (2 * d + 3 * ((u + i) % d) + r) := by
  unfold shiftVal
  have h1 : ¬ 2 * d + 3 * u + r < d := by omega
  have h2 : 2 * d + 3 * u + r < 5 * d := by omega
  simp only [h1, h2, ite_false, ite_true]
  rw [shiftB2Only_fan hd hi hu hr]

theorem shiftVal_bounds {d i : Nat} {v : Nat → Nat} (hv : ∀ k, 5 ≤ v k ∧ v k ≤ 9) (k : Nat) :
    5 ≤ shiftVal d i v k ∧ shiftVal d i v k ≤ 9 := by
  unfold shiftVal
  split
  · exact hv _
  · split <;> exact hv _

/-- Sector-`i` extended valuation agreeing with `shiftVal d i (valAt d link α)` on all `k < 5 * d`
and evaluating sector-`0` R2 coordinates (`5*d + sj`, `5*d + 100 + 3*sj + fi`) directly to the exact
`α` codes used by `DischargingPure.symHat` and `DischargingPure.symFan` at sector `i`. -/
def valAtR2 (d : Nat) (link : List Nat) (i : Nat) (α : Nat → Nat) (k : Nat) : Nat :=
  if k < 5 * d then shiftVal d i (valAt d link α) k
  else if k < 5 * d + 10 then
    let sj := k - 5 * d
    α (300 + r2BaseAt link i + (sj - 3))
  else
    let q := k - (5 * d + 100)
    let sj := q / 3
    let fi := q % 3
    let L := link.getD i 0
    let mR2 := r2BaseAt link d
    if sj == 2 then
      let mCur := r2BaseAt link i
      let mPrev := (mCur + mR2 - 1) % mR2
      if fi == 0 then α (300 + mPrev) else α (400 + 3 * mCur + (fi - 1))
    else if sj == L - 2 then
      let mCur := r2BaseAt link ((i + 1) % d)
      let nf := α (100 + i) - 5
      if fi + 1 < nf then α (400 + 3 * mCur + fi) else α (300 + mCur)
    else
      let mCur := r2BaseAt link i + (sj - 2)
      α (400 + 3 * mCur + fi)

theorem valAtR2_lt_5d {d : Nat} {link : List Nat} {i : Nat} {α : Nat → Nat} {k : Nat}
    (hk : k < 5 * d) :
    valAtR2 d link i α k = shiftVal d i (valAt d link α) k := by
  unfold valAtR2; simp [hk]

theorem valAtR2_bounds {d : Nat} {link : List Nat} {i : Nat} {α : Nat → Nat}
    (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) (k : Nat) :
    5 ≤ valAtR2 d link i α k ∧ valAtR2 d link i α k ≤ 9 := by
  unfold valAtR2
  split
  · exact shiftVal_bounds (valAt_bounds hlen h59 hα) k
  · split
    · exact hα _
    · dsimp only
      split
      · split <;> exact hα _
      · split
        · split <;> exact hα _
        · exact hα _

/-! ### `stripR2Conds` & `collapseR2Rules` Soundness -/

theorem evalCondIv_congr_lt {d : Nat} {v1 v2 : Nat → Nat}
    (heq : ∀ k < 5 * d, v1 k = v2 k) :
    ∀ cs : List CondIv, (∀ c ∈ cs, c.1 < 5 * d) → evalCondIv v1 cs = evalCondIv v2 cs
  | [], _ => rfl
  | (k, lo, hi) :: rest, hlt => by
      have hk : k < 5 * d := hlt (k, lo, hi) List.mem_cons_self
      have hrest : ∀ c ∈ rest, c.1 < 5 * d := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      unfold evalCondIv
      rw [heq k hk, evalCondIv_congr_lt heq rest hrest]

theorem hasR2Cond_false_lt {d : Nat} :
    ∀ cs : List CondIv, hasR2Cond d cs = false → ∀ c ∈ cs, c.1 < 5 * d
  | [], _, _, hm => by cases hm
  | (k, lo, hi) :: rest, h, c, hm => by
      unfold hasR2Cond at h
      by_cases hge : Nat.ble (5 * d) k = true
      · simp [hge] at h
      · have hgeF : Nat.ble (5 * d) k = false := Bool.eq_false_iff.mpr hge
        simp only [hgeF, Bool.false_eq_true, ite_false] at h
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact Nat.lt_of_not_ge fun hc => hge (Nat.ble_eq.mpr hc)
        · exact hasR2Cond_false_lt rest h c hrest

theorem hasR2Rule_false_lt {d : Nat} {r : InRule} (h : hasR2Rule d r = false) :
    ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d := by
  unfold hasR2Rule at h
  intro cs hcs
  have h1 : hasR2Cond d cs = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hany : r.2.any (hasR2Cond d) = true := List.any_eq_true.mpr ⟨cs, hcs, ht⟩
    rw [hany] at h; cases h
  exact hasR2Cond_false_lt cs h1

theorem stripR2Conds_lt (d : Nat) :
    ∀ cs : List CondIv, ∀ c ∈ stripR2Conds d cs, c.1 < 5 * d
  | [], _, hm => by cases hm
  | (k, lo, hi) :: rest, c, hm => by
      unfold stripR2Conds at hm
      by_cases hlt : Nat.blt k (5 * d) = true
      · simp only [hlt, ite_true] at hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact Nat.blt_eq.mp hlt
        · exact stripR2Conds_lt d rest c hrest
      · simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ite_false] at hm
        exact stripR2Conds_lt d rest c hm

theorem stripR2Conds_sound {d : Nat} {v1 v2 : Nat → Nat}
    (heq : ∀ k < 5 * d, v1 k = v2 k) :
    ∀ cs : List CondIv, evalCondIv v1 cs = true → evalCondIv v2 (stripR2Conds d cs) = true
  | [], _ => rfl
  | (k, lo, hi) :: rest, h => by
      unfold evalCondIv at h
      by_cases hc : (Nat.ble lo (v1 k) && Nat.ble (v1 k) hi) = true
      · simp only [hc, ite_true] at h
        have ih := stripR2Conds_sound heq rest h
        unfold stripR2Conds
        by_cases hlt : Nat.blt k (5 * d) = true
        · simp only [hlt, ite_true, evalCondIv]
          rw [← heq k (Nat.blt_eq.mp hlt), hc]; exact ih
        · simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ite_false]; exact ih
      · simp [Bool.eq_false_iff.mpr hc] at h

theorem stripR2Brs_lt (d : Nat) :
    ∀ brs : List (List CondIv), ∀ cs ∈ stripR2Brs d brs, ∀ c ∈ cs, c.1 < 5 * d
  | [], _, hm => by cases hm
  | cs :: rest, x, hm => by
      unfold stripR2Brs at hm
      cases hs : stripR2Conds d cs with
      | nil =>
        rw [hs] at hm
        rcases List.mem_singleton.mp hm with rfl
        intro _ h; cases h
      | cons hd tl =>
        rw [hs] at hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · intro c hc; exact stripR2Conds_lt d cs c (hs ▸ hc)
        · exact stripR2Brs_lt d rest x hrest

theorem stripR2Brs_sound {d : Nat} {v1 v2 : Nat → Nat}
    (heq : ∀ k < 5 * d, v1 k = v2 k) :
    ∀ brs : List (List CondIv), evalBrs v1 brs = true → evalBrs v2 (stripR2Brs d brs) = true
  | [], h => by cases h
  | cs :: rest, h => by
      unfold evalBrs at h
      unfold stripR2Brs
      by_cases hcs : evalCondIv v1 cs = true
      · have hst := stripR2Conds_sound heq cs hcs
        cases hs : stripR2Conds d cs with
        | nil => simp [evalBrs, evalCondIv]
        | cons hd tl =>
          rw [hs] at hst
          simp [evalBrs, hst]
      · simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ite_false] at h
        have ih := stripR2Brs_sound heq rest h
        cases hs : stripR2Conds d cs with
        | nil => simp [evalBrs, evalCondIv]
        | cons hd tl =>
          simp only [evalBrs]
          cases evalCondIv v2 (hd :: tl) <;> simp [ih]

private theorem evalInSec_filter_split (v : Nat → Nat) (p : InRule → Bool) :
    ∀ rs : List InRule, evalInSec v rs = evalInSec v (rs.filter fun r => !p r) + evalInSec v (rs.filter p)
  | [] => rfl
  | (w, brs) :: rest => by
      have ih := evalInSec_filter_split v p rest
      cases hp : p (w, brs) <;> simp [List.filter, hp, evalInSec] <;> omega

private theorem evalBrs_flatMap_strip {d : Nat} {v1 v2 : Nat → Nat}
    (heq : ∀ k < 5 * d, v1 k = v2 k) :
    ∀ clq : List InRule, (∃ r ∈ clq, evalBrs v1 r.2 = true) →
      evalBrs v2 (clq.flatMap fun (_, brs) => stripR2Brs d brs) = true
  | [], ⟨_, hm, _⟩ => by cases hm
  | (w, brs) :: rest, ⟨r, hm, hfire⟩ => by
      simp only [List.flatMap_cons, evalBrs_append]
      rcases List.mem_cons.mp hm with rfl | hrest
      · rw [stripR2Brs_sound heq brs hfire]; rfl
      · rw [evalBrs_flatMap_strip heq rest ⟨r, hrest, hfire⟩, Bool.or_true]

private theorem evalInSec_pos_exists {v : Nat → Nat} :
    ∀ clq : List InRule, 0 < evalInSec v clq → ∃ r ∈ clq, evalBrs v r.2 = true
  | [], h => by simp [evalInSec] at h
  | (w, brs) :: rest, h => by
      simp only [evalInSec] at h
      by_cases hb : evalBrs v brs = true
      · exact ⟨(w, brs), List.mem_cons_self, hb⟩
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false, Nat.zero_add] at h
        obtain ⟨r, hm, hf⟩ := evalInSec_pos_exists rest h
        exact ⟨r, List.mem_cons_of_mem _ hm, hf⟩

private theorem evalCliquesSum_le_collapsed {d : Nat} {v1 v2 : Nat → Nat}
    (heq : ∀ k < 5 * d, v1 k = v2 k) :
    ∀ clqs : List InClique, SecMutex v1 clqs →
      evalCliquesSum v1 clqs ≤
        evalInSec v2 (clqs.map fun clq => (maxRuleW clq 0, clq.flatMap fun (_, brs) => stripR2Brs d brs))
  | [], _ => Nat.le_refl 0
  | clq :: rest, hmut => by
      have hhead := hmut clq List.mem_cons_self
      have ih := evalCliquesSum_le_collapsed heq rest (fun c hc => hmut c (List.mem_cons_of_mem _ hc))
      change evalInSec v1 clq + evalCliquesSum v1 rest ≤
        (if evalBrs v2 (clq.flatMap fun (_, brs) => stripR2Brs d brs) then maxRuleW clq 0 else 0) +
        evalInSec v2 (rest.map fun clq => (maxRuleW clq 0, clq.flatMap fun (_, brs) => stripR2Brs d brs))
      by_cases hpos : 0 < evalInSec v1 clq
      · have hex := evalInSec_pos_exists clq hpos
        rw [evalBrs_flatMap_strip heq clq hex]
        simp only [ite_true]
        have hle := evalInSec_le_maxRuleW clq 0 hhead
        exact Nat.add_le_add hle ih
      · have hz : evalInSec v1 clq = 0 := by omega
        rw [hz, Nat.zero_add]
        exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- **Bulletproof `collapseR2Rules` Soundness**:
Collapsing only R2-touching rules into their intra-sector R2 mutex cliques before stripping `k ≥ 5d`
soundly upper-bounds `evalInSec v1 rs` by `evalInSec v2 (collapseR2Rules d rs)` and eliminates all
coordinates `≥ 5 * d`. -/
theorem collapseR2Rules_sound {d : Nat} {v1 v2 : Nat → Nat}
    (heq : ∀ k < 5 * d, v1 k = v2 k) (rs : List InRule) :
    evalInSec v1 rs ≤ evalInSec v2 (collapseR2Rules d rs) ∧
    (∀ r ∈ collapseR2Rules d rs, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) := by
  have hpureEq : ∀ ps : List InRule, (∀ r ∈ ps, hasR2Rule d r = false) →
      evalInSec v1 ps = evalInSec v2 ps := by
    intro ps hno
    induction ps with
    | nil => rfl
    | cons r rest ih =>
      rcases r with ⟨w, brs⟩
      have hbrs : evalBrs v1 brs = evalBrs v2 brs := by
        have hlt := hasR2Rule_false_lt (hno (w, brs) List.mem_cons_self)
        clear ih hno
        induction brs with
        | nil => rfl
        | cons cs bs ihb =>
          simp only [evalBrs]
          rw [evalCondIv_congr_lt heq cs (hlt cs List.mem_cons_self),
              ihb (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
      simp only [evalInSec, hbrs, ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))]
  have hpureLt : ∀ r ∈ rs.filter (fun r => !hasR2Rule d r), ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d := by
    intro r hr
    rw [List.mem_filter] at hr
    have hnr : hasR2Rule d r = false := by cases h : hasR2Rule d r <;> simp [h] at hr ⊢
    exact hasR2Rule_false_lt hnr
  have hsplit := evalInSec_filter_split v1 (hasR2Rule d) rs
  unfold collapseR2Rules
  dsimp only
  cases hr2 : rs.filter (hasR2Rule d) with
  | nil =>
    rw [hr2] at hsplit
    simp only [evalInSec, Nat.add_zero] at hsplit
    refine ⟨?_, hpureLt⟩
    rw [hsplit, hpureEq _ (fun r hr => by
      rw [List.mem_filter] at hr; cases h : hasR2Rule d r <;> simp [h] at hr ⊢)]
    exact Nat.le_refl _
  | cons r0 rrest =>
    rw [hr2] at hsplit
    refine ⟨?_, ?_⟩
    · rw [DampedB2Core.evalInSec_append, hsplit,
          hpureEq _ (fun r hr => by
            rw [List.mem_filter] at hr; cases h : hasR2Rule d r <;> simp [h] at hr ⊢)]
      have hclq := evalCliquesSum_le_collapsed heq (buildMutexCliques (r0 :: rrest))
        (buildMutexCliques_mutex v1 (r0 :: rrest))
      rw [buildMutexCliques_eval] at hclq
      exact Nat.add_le_add_left hclq _
    · intro r hr
      rcases List.mem_append.mp hr with hp | hc
      · exact hpureLt r hp
      · rw [List.mem_map] at hc
        obtain ⟨clq, _, rfl⟩ := hc
        intro cs hcs
        rw [List.mem_flatMap] at hcs
        obtain ⟨⟨_, brs⟩, _, hcs'⟩ := hcs
        exact stripR2Brs_lt d brs cs hcs'

theorem buildMutexCliques_lt {d : Nat} {rs : List InRule}
    (hlt : ∀ r ∈ rs, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) :
    ∀ clq ∈ buildMutexCliques rs, ∀ r ∈ clq, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d := by
  have hinsSort : ∀ (r : InRule) (xs : List InRule) (y : InRule),
      y ∈ insertRuleDescW r xs → y = r ∨ y ∈ xs := by
    intro r xs
    induction xs with
    | nil => intro y hy; exact Or.inl (List.mem_singleton.mp hy)
    | cons x rest ih =>
      intro y hy
      unfold insertRuleDescW at hy
      by_cases hb : Nat.ble x.1 r.1 = true
      · simp only [hb, ite_true] at hy
        rcases List.mem_cons.mp hy with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr h1
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false] at hy
        rcases List.mem_cons.mp hy with rfl | h1
        · exact Or.inr List.mem_cons_self
        · rcases ih y h1 with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ h2)
  have hsort : ∀ (xs : List InRule) (y : InRule), y ∈ sortRulesDescW xs → y ∈ xs := by
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro y hy
      rcases hinsSort x (sortRulesDescW rest) y hy with rfl | h1
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih y h1)
  have hinsClq : ∀ (r : InRule) (clqs : List InClique) (clq : InClique) (y : InRule),
      clq ∈ insertIntoCliques r clqs → y ∈ clq → y = r ∨ ∃ c ∈ clqs, y ∈ c := by
    intro r clqs
    induction clqs with
    | nil =>
      intro clq y hclq hy
      simp only [insertIntoCliques, List.mem_singleton] at hclq
      subst hclq
      exact Or.inl (List.mem_singleton.mp hy)
    | cons c rest ih =>
      intro clq y hclq hy
      unfold insertIntoCliques at hclq
      by_cases ha : c.all (inRulesDisjoint r) = true
      · simp only [ha, ite_true] at hclq
        rcases List.mem_cons.mp hclq with rfl | hrest
        · rcases List.mem_cons.mp hy with rfl | hyc
          · exact Or.inl rfl
          · exact Or.inr ⟨c, List.mem_cons_self, hyc⟩
        · exact Or.inr ⟨clq, List.mem_cons_of_mem _ hrest, hy⟩
      · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ite_false] at hclq
        rcases List.mem_cons.mp hclq with rfl | hrest
        · exact Or.inr ⟨clq, List.mem_cons_self, hy⟩
        · rcases ih clq y hrest hy with rfl | ⟨c', hc', hyc'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hyc'⟩
  have haux : ∀ (xs : List InRule) (clq : InClique) (y : InRule),
      clq ∈ buildMutexCliquesAux xs → y ∈ clq → y ∈ xs := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
      intro clq y hclq hy
      rcases hinsClq x (buildMutexCliquesAux rest) clq y hclq hy with rfl | ⟨c, hc, hyc⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih c y hc hyc)
  intro clq hclq r hr
  exact hlt r (hsort rs r (haux (sortRulesDescW rs) clq r hclq hr))

/-! ### `narrowInSec3` & `narrowShift*` Soundness -/

theorem narrowConds3_sound {d lp L ln : Nat} {v : Nat → Nat}
    (h0 : v 0 = L) (h1 : v 1 = ln) (hm1 : v (d - 1) = lp) :
    ∀ cs : List CondIv,
      match narrowConds3 d lp L ln cs with
      | none => evalCondIv v cs = false
      | some cs2 => evalCondIv v cs2 = evalCondIv v cs ∧ ∀ c ∈ cs2, c ∈ cs
  | [] => ⟨rfl, fun _ h => h⟩
  | (k, clo, chi) :: rest => by
      have ih := narrowConds3_sound h0 h1 hm1 rest
      unfold narrowConds3
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.beq_refl, ite_true, evalCondIv, h0]
        by_cases hc : (Nat.ble clo L && Nat.ble L chi) = true
        · simp only [hc, ite_true]
          cases hr : narrowConds3 d lp L ln rest <;> rw [hr] at ih
          · exact ih
          · exact ⟨ih.1, fun c hcMem => List.mem_cons_of_mem _ (ih.2 c hcMem)⟩
        · simp [Bool.eq_false_iff.mpr hc]
      · simp only [nat_beq_false hk0, Bool.false_eq_true, ite_false]
        by_cases hk1 : k = 1
        · subst hk1
          simp only [Nat.beq_refl, ite_true, evalCondIv, h1]
          by_cases hc : (Nat.ble clo ln && Nat.ble ln chi) = true
          · simp only [hc, ite_true]
            cases hr : narrowConds3 d lp L ln rest <;> rw [hr] at ih
            · exact ih
            · exact ⟨ih.1, fun c hcMem => List.mem_cons_of_mem _ (ih.2 c hcMem)⟩
          · simp [Bool.eq_false_iff.mpr hc]
        · simp only [nat_beq_false hk1, Bool.false_eq_true, ite_false]
          by_cases hkm : k = d - 1
          · subst hkm
            simp only [Nat.beq_refl, ite_true, evalCondIv, hm1]
            by_cases hc : (Nat.ble clo lp && Nat.ble lp chi) = true
            · simp only [hc, ite_true]
              cases hr : narrowConds3 d lp L ln rest <;> rw [hr] at ih
              · exact ih
              · exact ⟨ih.1, fun c hcMem => List.mem_cons_of_mem _ (ih.2 c hcMem)⟩
            · simp [Bool.eq_false_iff.mpr hc]
          · simp only [nat_beq_false hkm, Bool.false_eq_true, ite_false]
            cases hr : narrowConds3 d lp L ln rest <;> rw [hr] at ih
            · dsimp only; unfold evalCondIv; cases (Nat.ble clo (v k) && Nat.ble (v k) chi) <;> simp [ih]
            · refine ⟨?_, fun c hcMem => ?_⟩
              · simp only [evalCondIv, ih.1]
              · rcases List.mem_cons.mp hcMem with rfl | hcr
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih.2 c hcr)

theorem narrowBrs3_sound {d lp L ln : Nat} {v : Nat → Nat}
    (h0 : v 0 = L) (h1 : v 1 = ln) (hm1 : v (d - 1) = lp) :
    ∀ brs : List (List CondIv),
      evalBrs v (narrowBrs3 d lp L ln brs) = evalBrs v brs ∧
      (∀ cs ∈ narrowBrs3 d lp L ln brs, ∀ c ∈ cs, ∃ cs0 ∈ brs, c ∈ cs0)
  | [] => ⟨rfl, fun _ h => by cases h⟩
  | cs :: rest => by
      have hc := narrowConds3_sound h0 h1 hm1 cs
      have ih := narrowBrs3_sound h0 h1 hm1 rest
      unfold narrowBrs3
      cases hn : narrowConds3 d lp L ln cs <;> rw [hn] at hc
      · refine ⟨by simp [evalBrs, hc, ih.1], fun x hx c hcm => ?_⟩
        obtain ⟨cs0, hcs0, hc0⟩ := ih.2 x hx c hcm
        exact ⟨cs0, List.mem_cons_of_mem _ hcs0, hc0⟩
      · rename_i cs2
        cases cs2 with
        | nil =>
          have htrue : evalCondIv v cs = true := by rw [← hc.1]; rfl
          refine ⟨by simp [evalBrs, evalCondIv, htrue], fun x hx c hcm => ?_⟩
          rcases List.mem_singleton.mp hx with rfl; cases hcm
        | cons hd tl =>
          refine ⟨by simp [evalBrs, hc.1, ih.1], fun x hx c hcm => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact ⟨cs, List.mem_cons_self, hc.2 c hcm⟩
          · obtain ⟨cs0, hcs0, hc0⟩ := ih.2 x hrest c hcm
            exact ⟨cs0, List.mem_cons_of_mem _ hcs0, hc0⟩

theorem narrowInSec3_sound {d lp L ln : Nat} {v : Nat → Nat}
    (h0 : v 0 = L) (h1 : v 1 = ln) (hm1 : v (d - 1) = lp) :
    ∀ rs : List InRule,
      evalInSec v (narrowInSec3 d lp L ln rs) = evalInSec v rs ∧
      (∀ r ∈ narrowInSec3 d lp L ln rs, ∀ cs ∈ r.2, ∀ c ∈ cs, ∃ r0 ∈ rs, ∃ cs0 ∈ r0.2, c ∈ cs0)
  | [] => ⟨rfl, fun _ h => by cases h⟩
  | (w, brs) :: rest => by
      have hb := narrowBrs3_sound h0 h1 hm1 brs
      have ih := narrowInSec3_sound h0 h1 hm1 rest
      unfold narrowInSec3
      cases hnb : narrowBrs3 d lp L ln brs <;> rw [hnb] at hb
      · refine ⟨?_, fun r hr cs hcs c hcm => ?_⟩
        · have hbf : evalBrs v brs = false := hb.1.symm
          simp [evalInSec, hbf, ih.1]
        · obtain ⟨r0, hr0, cs0, hcs0, hc0⟩ := ih.2 r hr cs hcs c hcm
          exact ⟨r0, List.mem_cons_of_mem _ hr0, cs0, hcs0, hc0⟩
      · refine ⟨by simp [evalInSec, hb.1, ih.1], fun r hr cs hcs c hcm => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hrest
        · obtain ⟨cs0, hcs0, hc0⟩ := hb.2 cs hcs c hcm
          exact ⟨(w, brs), List.mem_cons_self, cs0, hcs0, hc0⟩
        · obtain ⟨r0, hr0, cs0, hcs0, hc0⟩ := ih.2 r hrest cs hcs c hcm
          exact ⟨r0, List.mem_cons_of_mem _ hr0, cs0, hcs0, hc0⟩

theorem narrowShiftCondsAux_sound {d i : Nat} {link : List Nat} {v : Nat → Nat}
    (hd : 0 < d) (hi : i < d) (hvSp : ∀ u < d, v u = link.getD u 0) :
    ∀ cs : List CondIv, (∀ c ∈ cs, c.1 < 5 * d) →
      match narrowShiftCondsAux d i link cs with
      | none => evalCondIv (shiftVal d i v) cs = false
      | some cs2 => evalCondIv v cs2 = evalCondIv (shiftVal d i v) cs
  | [], _ => rfl
  | (k, clo, chi) :: rest, hlt => by
      have hk5 : k < 5 * d := hlt (k, clo, chi) List.mem_cons_self
      have hrest : ∀ c ∈ rest, c.1 < 5 * d := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      have ih := narrowShiftCondsAux_sound hd hi hvSp rest hrest
      unfold narrowShiftCondsAux
      cases hkd : Nat.blt k d with
      | true =>
        have hkLt : k < d := Nat.blt_eq.mp hkd
        have hki : (let s := k + i; if Nat.blt s d = true then s else s - d) = (k + i) % d := by
          dsimp only
          by_cases hs : k + i < d
          · simp [Nat.blt_eq.mpr hs, Nat.mod_eq_of_lt hs]
          · simp only [nat_blt_false hs, Bool.false_eq_true, ite_false]
            have hmod : (k + i) % d = ((k + i - d) + d) % d := congrArg (· % d) (by omega)
            rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlv : getNatD link (let s := k + i; if Nat.blt s d = true then s else s - d) 0 =
            shiftVal d i v k := by
          rw [getNatD_eq_getD, hki, shiftVal_spoke hkLt, hvSp _ (Nat.mod_lt _ hd)]
        dsimp only
        rw [hlv]
        cases hlo : Nat.ble clo (shiftVal d i v k) with
        | false => simp [evalCondIv, hlo]
        | true =>
          cases hhi : Nat.ble (shiftVal d i v k) chi with
          | false => simp [evalCondIv, hlo, hhi]
          | true =>
            cases hr : narrowShiftCondsAux d i link rest <;> rw [hr] at ih
            · simp [evalCondIv, hlo, hhi, ih]
            · simp [evalCondIv, hlo, hhi, ih]
      | false =>
        have hkGe : d ≤ k := Nat.le_of_not_lt fun hc => by rw [Nat.blt_eq.mpr hc] at hkd; cases hkd
        have htk : (if Nat.beq i 0 = true then k else shiftB2Only d i k) = shiftB2Only d i k := by
          by_cases hi0 : i = 0
          · subst hi0; simp [shiftB2Only_zero hd hkGe hk5]
          · simp [nat_beq_false hi0]
        have hsh : shiftVal d i v k = v (shiftB2Only d i k) := by
          unfold shiftVal; simp [show ¬ k < d by omega, hk5]
        cases hr : narrowShiftCondsAux d i link rest <;> rw [hr] at ih
        · dsimp only; unfold evalCondIv; cases (Nat.ble clo (shiftVal d i v k) && Nat.ble (shiftVal d i v k) chi) <;> simp [ih]
        · dsimp only
          rw [htk, H9CircularDP.evalCondIv_insCondIv, ih, ← hsh]
          change ((Nat.ble clo (shiftVal d i v k) && Nat.ble (shiftVal d i v k) chi) && evalCondIv (shiftVal d i v) rest) =
            (if (Nat.ble clo (shiftVal d i v k) && Nat.ble (shiftVal d i v k) chi) = true then evalCondIv (shiftVal d i v) rest else false)
          cases (Nat.ble clo (shiftVal d i v k) && Nat.ble (shiftVal d i v k) chi) <;> rfl

theorem narrowShiftBrs_sound {d i : Nat} {link : List Nat} {v : Nat → Nat}
    (hd : 0 < d) (hi : i < d) (hvSp : ∀ u < d, v u = link.getD u 0) :
    ∀ brs : List (List CondIv), (∀ cs ∈ brs, ∀ c ∈ cs, c.1 < 5 * d) →
      evalBrs v (narrowShiftBrs d i link brs) = evalBrs (shiftVal d i v) brs
  | [], _ => rfl
  | cs :: rest, hlt => by
      have hc := narrowShiftCondsAux_sound hd hi hvSp cs (hlt cs List.mem_cons_self)
      have ih := narrowShiftBrs_sound hd hi hvSp rest (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      unfold narrowShiftBrs
      cases hn : narrowShiftCondsAux d i link cs <;> rw [hn] at hc
      · simp [evalBrs, hc, ih]
      · rename_i cs2
        cases cs2 with
        | nil =>
          have htrue : evalCondIv (shiftVal d i v) cs = true := by rw [← hc]; rfl
          simp [evalBrs, evalCondIv, htrue]
        | cons hd2 tl2 => simp [evalBrs, hc, ih]

theorem narrowShiftCliqueAux_sound {d i : Nat} {link : List Nat} {v : Nat → Nat}
    (hd : 0 < d) (hi : i < d) (hvSp : ∀ u < d, v u = link.getD u 0) :
    ∀ (clq acc : List InRule),
      (∀ r ∈ clq, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) →
      AtMostOneFires (shiftVal d i v) clq →
      AtMostOneFires v acc →
      (∀ r ∈ clq, evalBrs (shiftVal d i v) r.2 = true → ∀ a ∈ acc, evalBrs v a.2 = false) →
      evalInSec v (narrowShiftCliqueAux d i link clq acc) =
        evalInSec (shiftVal d i v) clq + evalInSec v acc ∧
      AtMostOneFires v (narrowShiftCliqueAux d i link clq acc)
  | [], acc, _, _, hacc, _ => ⟨by simp [narrowShiftCliqueAux, evalInSec], hacc⟩
  | (w, brs) :: rest, acc, hlt, ⟨hhead, htail⟩, hacc, hdisj => by
      have hbrsLt := hlt (w, brs) List.mem_cons_self
      have hrestLt := fun r hr => hlt r (List.mem_cons_of_mem _ hr)
      have hdisjRest := fun r hr => hdisj r (List.mem_cons_of_mem _ hr)
      have hb := narrowShiftBrs_sound hd hi hvSp brs hbrsLt
      unfold narrowShiftCliqueAux
      have hkeep : ∀ b2, narrowShiftBrs d i link brs = b2 →
          evalInSec v (narrowShiftCliqueAux d i link rest ((w, b2) :: acc)) =
            evalInSec (shiftVal d i v) ((w, brs) :: rest) + evalInSec v acc ∧
          AtMostOneFires v (narrowShiftCliqueAux d i link rest ((w, b2) :: acc)) := by
        intro b2 hb2
        rw [hb2] at hb
        have hacc' : AtMostOneFires v ((w, b2) :: acc) :=
          ⟨fun hf a ha => hdisj (w, brs) List.mem_cons_self (hb ▸ hf) a ha, hacc⟩
        have hdisj' : ∀ r ∈ rest, evalBrs (shiftVal d i v) r.2 = true →
            ∀ a ∈ ((w, b2) :: acc), evalBrs v a.2 = false := by
          intro r hr hrf a ha
          rcases List.mem_cons.mp ha with rfl | haAcc
          · dsimp only; rw [hb]
            apply Bool.eq_false_iff.mpr; intro ht
            have := hhead ht r hr; rw [hrf] at this; cases this
          · exact hdisjRest r hr hrf a haAcc
        have ih := narrowShiftCliqueAux_sound hd hi hvSp rest ((w, b2) :: acc) hrestLt htail hacc' hdisj'
        refine ⟨?_, ih.2⟩
        rw [ih.1]; simp only [evalInSec, hb]; omega
      cases hnb : narrowShiftBrs d i link brs with
      | nil =>
        rw [hnb] at hb
        have hbf : evalBrs (shiftVal d i v) brs = false := hb.symm
        have ih := narrowShiftCliqueAux_sound hd hi hvSp rest acc hrestLt htail hacc hdisjRest
        simpa [evalInSec, hbf] using ih
      | cons b0 bs =>
        cases b0 with
        | cons _ _ => exact hkeep _ hnb
        | nil =>
          cases bs with
          | cons _ _ => exact hkeep _ hnb
          | nil =>
            rw [hnb] at hb
            have hbt : evalBrs (shiftVal d i v) brs = true := by rw [← hb]; rfl
            have hzR : evalInSec (shiftVal d i v) rest = 0 := evalInSec_eq_zero_of_all_false (hhead hbt)
            have hzA : evalInSec v acc = 0 :=
              evalInSec_eq_zero_of_all_false (hdisj (w, brs) List.mem_cons_self hbt)
            refine ⟨?_, ⟨(fun _ _ hm => by cases hm), trivial⟩⟩
            simp only [evalInSec, evalBrs, evalCondIv, ite_true, hbt, hzR, hzA, Nat.add_zero]

theorem narrowShiftCliques_sound {d i : Nat} {link : List Nat} {v : Nat → Nat}
    (hd : 0 < d) (hi : i < d) (hvSp : ∀ u < d, v u = link.getD u 0) :
    ∀ clqs : List InClique,
      (∀ clq ∈ clqs, ∀ r ∈ clq, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) →
      SecMutex (shiftVal d i v) clqs →
      evalCliquesSum v (narrowShiftCliques d i link clqs) = evalCliquesSum (shiftVal d i v) clqs ∧
      SecMutex v (narrowShiftCliques d i link clqs)
  | [], _, _ => ⟨rfl, fun _ hm => by cases hm⟩
  | clq :: rest, hlt, hmut => by
      have h1 := narrowShiftCliqueAux_sound hd hi hvSp clq []
        (hlt clq List.mem_cons_self) (hmut clq List.mem_cons_self) trivial (fun _ _ _ _ ha => by cases ha)
      simp only [evalInSec, Nat.add_zero] at h1
      have ih := narrowShiftCliques_sound hd hi hvSp rest
        (fun c hc => hlt c (List.mem_cons_of_mem _ hc))
        (fun c hc => hmut c (List.mem_cons_of_mem _ hc))
      unfold narrowShiftCliques
      cases hnc : narrowShiftCliqueAux d i link clq [] with
      | nil =>
        rw [hnc] at h1
        refine ⟨by simp [evalCliquesSum, ← h1.1, evalInSec, ih.1], ih.2⟩
      | cons r0 rs0 =>
        rw [hnc] at h1
        refine ⟨by simp [evalCliquesSum, h1.1, ih.1], fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hcrest
        · exact h1.2
        · exact ih.2 c hcrest

theorem narrowShiftNegToOut_sound {d i : Nat} {link : List Nat} {v : Nat → Nat}
    (hd : 0 < d) (hi : i < d) (hvSp : ∀ u < d, v u = link.getD u 0) :
    ∀ (rs : List InRule) (acc : Nat),
      (∀ r ∈ rs, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) →
      let p := narrowShiftNegToOut d i link rs acc
      p.2 + evalOutList v p.1 ≤ acc + evalInSec (shiftVal d i v) rs
  | [], acc, _ => by simp [narrowShiftNegToOut, evalOutList, evalInSec]
  | (w, brs) :: rest, acc, hlt => by
      have hb := narrowShiftBrs_sound hd hi hvSp brs (hlt (w, brs) List.mem_cons_self)
      have hrestLt := fun r hr => hlt r (List.mem_cons_of_mem _ hr)
      unfold narrowShiftNegToOut
      cases hnb : narrowShiftBrs d i link brs with
      | nil =>
        have ih := narrowShiftNegToOut_sound hd hi hvSp rest acc hrestLt
        dsimp only at ih ⊢; simp only [evalInSec]; omega
      | cons b0 bs =>
        cases bs with
        | cons b1 bs1 =>
          have ih := narrowShiftNegToOut_sound hd hi hvSp rest acc hrestLt
          dsimp only at ih ⊢; simp only [evalInSec]; omega
        | nil =>
          cases b0 with
          | nil =>
            rw [hnb] at hb
            have hbt : evalBrs (shiftVal d i v) brs = true := by rw [← hb]; rfl
            have ih := narrowShiftNegToOut_sound hd hi hvSp rest (acc + w) hrestLt
            dsimp only at ih ⊢; simp only [evalInSec, hbt, ite_true]; omega
          | cons c0 cs0 =>
            rw [hnb] at hb
            have hbeq : evalCondIv v (c0 :: cs0) = evalBrs (shiftVal d i v) brs := by
              rw [← hb]; unfold evalBrs; cases evalCondIv v (c0 :: cs0) <;> rfl
            have ih := narrowShiftNegToOut_sound hd hi hvSp rest acc hrestLt
            dsimp only at ih ⊢; simp only [evalOutList, evalInSec, hbeq]; omega

/-! ## 3. Signed Rule Compilation Soundness (`outPos281`, `outNegClq281`, `posSubCell281`, `negSubCell281`) -/

private theorem eval_fitSpoke_combine {α : Nat → Nat}
    (oSp oHat oFans oRest : Option (List Cond))
    (hR0 : (match oRest with | some rawC => condsSatPureLocal α rawC | none => false) = false) :
    (match
      match
        match oSp with
        | none => none
        | some cSp =>
          match oHat with
          | none => none
          | some cHat =>
            match oFans with
            | none => none
            | some cFans => some (cSp ++ cHat ++ cFans),
        oRest with
      | some c1, some c2 => some (c1 ++ c2)
      | _, _ => none with
     | some rawC => condsSatPureLocal α rawC
     | none => false) = false := by
  cases oSp <;> cases oHat <;> cases oFans <;> cases oRest <;> simp_all [condsSatPureLocal_append]

private theorem eval_fitSpoke_spFalse {α : Nat → Nat}
    (oSp oHat oFans oRest : Option (List Cond))
    (hSp0 : (match oSp with | some c => condsSatPureLocal α c | none => false) = false) :
    (match
      match
        match oSp with
        | none => none
        | some cSp =>
          match oHat with
          | none => none
          | some cHat =>
            match oFans with
            | none => none
            | some cFans => some (cSp ++ cHat ++ cFans),
        oRest with
      | some c1, some c2 => some (c1 ++ c2)
      | _, _ => none with
     | some rawC => condsSatPureLocal α rawC
     | none => false) = false := by
  cases oSp <;> cases oHat <;> cases oFans <;> cases oRest <;> simp_all [condsSatPureLocal_append]

private theorem goFans_outSigned_eq {d i sj nf : Nat} (hd : 0 < d) {link : List Nat} (hlen : link.length = d)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hnf : 1 ≤ nf ∧ nf ≤ 3) (hLk : link.getD ((i + sj) % d) 0 = nf + 5) :
    ∀ (rfs : List Range) (fi : Nat) (acc : List CondIv),
      fi + rfs.length = nf →
      evalCondIv (valAt d link α) (compileOutAtSigned.goSubs.goFans d ((i + sj) % d) rfs fi acc) =
        ((match fitFansListPure d link true i sj nf rfs fi with
          | some cs => condsSatPureLocal α cs
          | none => false) && evalCondIv (valAt d link α) acc)
  | [], _, acc, _ => by simp [compileOutAtSigned.goSubs.goFans, fitFansListPure, condsSatPureLocal]
  | rf :: rest, fi, acc, hsum => by
      have hfiLt : fi < nf := by simp at hsum; omega
      have hfi3 : fi < 3 := by omega
      have hk : (i + sj) % d < d := Nat.mod_lt _ hd
      unfold compileOutAtSigned.goSubs.goFans fitFansListPure
      rw [goFans_outSigned_eq hd hlen hα h59 hnf hLk rest (fi + 1) _ (by simp at hsum ⊢; omega)]
      rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_fan hk hfi3]
      have hsym : symFan d link true i sj nf fi = .var (200 + 3 * ((i + sj) % d) + fi) := by
        unfold symFan; dsimp only; rw [hLk]
        simp [hnf.1, hnf.2, hfiLt]
      have hts := testSymPure_eval (α := α) (symFan d link true i sj nf fi) rf
        (hα (200 + 3 * ((i + sj) % d) + fi)) (by rw [hsym])
      cases ht1 : testSymPure (symFan d link true i sj nf fi) rf <;> rw [ht1] at hts
      · dsimp only at hts ⊢; rw [← hts]; simp
      · rename_i c1
        dsimp only at hts ⊢
        cases fitFansListPure d link true i sj nf rest (fi + 1)
        · simp
        · rename_i c2
          simp only [condsSatPureLocal_append, hts]
          cases rf.contains (α (200 + 3 * ((i + sj) % d) + fi)) <;>
          cases condsSatPureLocal α c2 <;>
          cases evalCondIv (valAt d link α) acc <;> rfl

/-- Exact point-by-point outgoing equivalence for signed rules (`wantPos = true` or `false`),
without requiring `ruleNoR2` (since outgoing rules never touch R2!). -/
theorem compileOutAtSigned_eval_eq {d i : Nat} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (wantPos : Bool) {p : Part3B}
    (hsign : (if wantPos then isPosWeight p.weight else isNegWeight p.weight) = true) :
    (match compileOutAtSigned d i wantPos p with
     | some (wNat, cs) => if evalCondIv (valAt d link α) cs then (wNat : Int) else 0
     | none => 0) =
    (match fitRulePure d link true i p with
     | some fcs => if condsSatPureLocal α fcs then (if wantPos then p.weight else -p.weight) else 0
     | none => 0) := by
  have ⟨hwNe0, hwEq, hwAbsNe0⟩ : p.weight ≠ 0 ∧ (absIntToNat p.weight : Int) = (if wantPos then p.weight else -p.weight) ∧
      Nat.beq (absIntToNat p.weight) 0 = false := by
    cases wantPos with
    | true =>
      obtain ⟨h1, h2, h3⟩ := isPosWeight_spec hsign
      exact ⟨by omega, h2, h3⟩
    | false =>
      obtain ⟨h1, h2, h3⟩ := isNegWeight_spec hsign
      exact ⟨by omega, h2, h3⟩
  unfold compileOutAtSigned fitRulePure
  dsimp only
  rw [hsign]
  by_cases hguard : (Nat.beq p.nV 0 && Nat.beq p.nU d && Nat.beq p.subsU.size d) = true
  · rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at hguard
    obtain ⟨⟨hnV, hnU⟩, hsz⟩ := hguard
    have hg1 : (!true || !Nat.beq p.nV 0 || !Nat.beq p.nU d || !Nat.beq p.subsU.size d ||
        Nat.beq (absIntToNat p.weight) 0) = false := by
      simp [hnV, hnU, hsz, hwAbsNe0]
    have hg2 : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = false := by
      simp [hnV, hnU, hsz, hwNe0]
    have hg3 : (5 ≤ d && d ≤ 8 && p.nU == d) = true := by simp [hd5, hd8, hnU]
    simp only [hg1, hg2, hg3, Bool.false_eq_true, ite_false, ite_true]
    have hsubs : ∀ (sbs : List Sub) (j : Nat),
        (match compileOutAtSigned.goSubs d i sbs j with
         | some rawIv => evalCondIv (valAt d link α) rawIv
         | none => false) =
        (match fitSubsListPure d link true i d sbs j with
         | some rawC => condsSatPureLocal α rawC
         | none => false) := by
      intro sbs
      induction sbs with
      | nil => intro _; simp [compileOutAtSigned.goSubs, fitSubsListPure, evalCondIv, condsSatPureLocal]
      | cons sb rest ih =>
          intro j
          unfold compileOutAtSigned.goSubs fitSubsListPure fitSpokePure
          dsimp only
          let sj := (d - 2 + j) % d
          let k := (i + sj) % d
          have hk : k < d := Nat.mod_lt _ (by omega)
          have ihm := ih (j + 1)
          have hSpEval := testSymPure_eval (α := α) (symSpoke d link true i sj) sb.sp
            (h59 k hk) (by simp [symSpoke, k])
          let kh := (k + d - 1) % d
          have hkh : kh < d := Nat.mod_lt _ (by omega)
          have hHatEval : (match (if sb.hat.isFull = true then some [] else testSymPure (symHat d link true i sj) sb.hat) with
                           | some cs => condsSatPureLocal α cs | none => false) =
                          sb.hat.contains (α (100 + kh)) := by
            by_cases hhf : sb.hat.isFull = true
            · simp only [hhf, ite_true, condsSatPureLocal, List.all_nil]
              unfold Range.isFull at hhf
              rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hhf
              have hb := hα (100 + kh)
              symm; unfold Range.contains; simp; omega
            · simp only [Bool.eq_false_iff.mpr hhf, Bool.false_eq_true, ite_false]
              exact testSymPure_eval (α := α) (symHat d link true i sj) sb.hat (hα (100 + kh))
                (by simp [symHat, k, kh])
          let c1 := addRangeCond k sb.sp []
          let c2 := addRangeCond (d + kh) sb.hat c1
          have hc2Eval : evalCondIv (valAt d link α) c2 =
              (sb.hat.contains (α (100 + kh)) && sb.sp.contains (link.getD k 0)) := by
            dsimp only [c2, c1]
            rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _),
                addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _),
                valAt_hat hkh, valAt_spoke hlen hk]
            simp [evalCondIv]
          rw [all_rangeIsFullPure_eq sb.fans.toList]
          by_cases hfa : sb.fans.toList.all Range.isFull = true
          · simp only [hfa, ite_true]
            cases hgoR : compileOutAtSigned.goSubs d i rest (j + 1) <;> rw [hgoR] at ihm
            · dsimp only at ihm ⊢
              exact (eval_fitSpoke_combine _ _ (some []) _ ihm.symm).symm
            · rename_i cr
              dsimp only at ihm ⊢
              rw [evalCondIv_append, hc2Eval, ihm]
              cases htSp : testSymPure (symSpoke d link true i sj) sb.sp <;> rw [htSp] at hSpEval <;> dsimp only at hSpEval ⊢
              · rw [← hSpEval]; simp
              · cases htHat : (if sb.hat.isFull = true then some [] else testSymPure (symHat d link true i sj) sb.hat) <;>
                  rw [htHat] at hHatEval <;> dsimp only at hHatEval ⊢
                · rw [← hHatEval]; simp
                · cases fitSubsListPure d link true i d rest (j + 1) <;> dsimp only
                  · simp
                  · rename_i cRest
                    have hnil : condsSatPureLocal α [] = true := rfl
                    rw [condsSatPureLocal_append, condsSatPureLocal_append, condsSatPureLocal_append,
                        hSpEval, hHatEval, hnil, Bool.and_true]
                    cases sb.sp.contains (link.getD k 0) <;>
                    cases sb.hat.contains (α (100 + kh)) <;>
                    cases condsSatPureLocal α cRest <;> rfl
          · simp only [Bool.eq_false_iff.mpr hfa, Bool.false_eq_true, ite_false]
            have hguardEq : (Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) =
                (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                 sb.fans.toList.length == sb.sp.lo - 5) := by
              have e2 : Nat.ble 6 sb.sp.lo = decide (6 ≤ sb.sp.lo) := by
                by_cases h : 6 ≤ sb.sp.lo <;> simp [Nat.ble_eq.mpr, nat_ble_false, h]
              have e3 : Nat.ble sb.sp.lo 8 = decide (sb.sp.lo ≤ 8) := by
                by_cases h : sb.sp.lo ≤ 8 <;> simp [Nat.ble_eq.mpr, nat_ble_false, h]
              change (sb.sp.lo == sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                (sb.fans.toList.length == sb.sp.lo - 5)) = _
              rw [e2, e3]
            rw [hguardEq]
            by_cases hfg : (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                sb.fans.toList.length == sb.sp.lo - 5) = true
            · simp only [hfg, ite_true]
              have hfgP := hfg
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                  beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfgP
              obtain ⟨⟨⟨hloEq, hlo6⟩, hlo8⟩, hflen⟩ := hfgP
              cases hgoR : compileOutAtSigned.goSubs d i rest (j + 1) <;> rw [hgoR] at ihm
              · dsimp only at ihm ⊢
                exact (eval_fitSpoke_combine _ _ (fitFansListPure d link true i sj (sb.sp.lo - 5) sb.fans.toList 0) _ ihm.symm).symm
              · rename_i cr
                dsimp only at ihm ⊢
                rw [evalCondIv_append, ihm]
                by_cases hLkEq : link.getD k 0 = sb.sp.lo
                · have hgf := goFans_outSigned_eq (d := d) (i := i) (sj := sj) (nf := sb.sp.lo - 5)
                    (by omega) hlen hα h59 (by omega) (by dsimp [k] at hLkEq; omega)
                    sb.fans.toList 0 ((k, sb.sp.lo, sb.sp.lo) :: c2) (by omega)
                  rw [hgf]
                  have hspTrue : sb.sp.contains (link.getD k 0) = true := by
                    unfold Range.contains; rw [hLkEq, ← hloEq]; simp
                  have hheadTrue : evalCondIv (valAt d link α) ((k, sb.sp.lo, sb.sp.lo) :: c2) =
                      sb.hat.contains (α (100 + kh)) := by
                    unfold evalCondIv
                    rw [valAt_spoke hlen hk, hLkEq]
                    simp only [Nat.ble_eq.mpr (Nat.le_refl _), Bool.and_self, ite_true, hc2Eval, hspTrue, Bool.and_true]
                  rw [hheadTrue]
                  cases htSp : testSymPure (symSpoke d link true i sj) sb.sp <;> rw [htSp] at hSpEval <;> dsimp only at hSpEval ⊢
                  · rw [hspTrue] at hSpEval; cases hSpEval
                  · rw [hspTrue] at hSpEval
                    cases htHat : (if sb.hat.isFull = true then some [] else testSymPure (symHat d link true i sj) sb.hat) <;>
                      rw [htHat] at hHatEval <;> dsimp only at hHatEval ⊢
                    · rw [← hHatEval]; simp
                    · cases fitFansListPure d link true i sj (sb.sp.lo - 5) sb.fans.toList 0 <;> dsimp only
                      · simp
                      · rename_i cFans
                        cases fitSubsListPure d link true i d rest (j + 1) <;> dsimp only
                        · simp
                        · rename_i cRest
                          rw [condsSatPureLocal_append, condsSatPureLocal_append,
                              condsSatPureLocal_append, hSpEval, hHatEval, Bool.true_and]
                          cases condsSatPureLocal α cFans <;>
                          cases sb.hat.contains (α (100 + kh)) <;>
                          cases condsSatPureLocal α cRest <;> rfl
                · have hspFalse : sb.sp.contains (link.getD k 0) = false := by
                    unfold Range.contains; rw [← hloEq]
                    apply Bool.eq_false_iff.mpr; intro hc
                    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; omega
                  have haccFalse : ∀ (rfs : List Range) (fi : Nat) (ac : List CondIv),
                      evalCondIv (valAt d link α) ac = false →
                      evalCondIv (valAt d link α) (compileOutAtSigned.goSubs.goFans d k rfs fi ac) = false := by
                    intro rfs
                    induction rfs with
                    | nil => intros _ _ h; exact h
                    | cons rf rrest rih =>
                        intro fi ac h
                        unfold compileOutAtSigned.goSubs.goFans
                        apply rih
                        rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), h, Bool.and_false]
                  have hinitF : evalCondIv (valAt d link α) ((k, sb.sp.lo, sb.sp.lo) :: c2) = false := by
                    unfold evalCondIv
                    rw [valAt_spoke hlen hk]
                    have hf : (Nat.ble sb.sp.lo (link.getD k 0) && Nat.ble (link.getD k 0) sb.sp.lo) = false := by
                      apply Bool.eq_false_iff.mpr; intro hc
                      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc; omega
                    simp only [hf, Bool.false_eq_true, ite_false]
                  rw [haccFalse _ _ _ hinitF, Bool.false_and]
                  rw [hspFalse] at hSpEval
                  exact (eval_fitSpoke_spFalse _ _ _ _ hSpEval).symm
            · simp only [Bool.eq_false_iff.mpr hfg, Bool.false_eq_true, ite_false]
              have hnone : ∀ (o1 o2 o4 : Option (List Cond)),
                  (match
                    match
                      match o1 with
                      | none => none
                      | some cSp =>
                        match o2 with
                        | none => none
                        | some cHat =>
                          match (none : Option (List Cond)) with
                          | none => none
                          | some cFans => some (cSp ++ cHat ++ cFans),
                      o4 with
                    | some c1, some c2 => some (c1 ++ c2) | _, _ => none with
                   | some rawC => condsSatPureLocal α rawC | none => false) = false := by
                intro o1 o2 o4; cases o1 <;> cases o2 <;> rfl
              exact (hnone _ _ _).symm
    have h0 := hsubs p.subsU.toList 0
    have hlhs : ∀ (o : Option (List CondIv)),
        (match match o with
               | none => none
               | some raw => match normCondIv raw with | none => none | some cs => some (absIntToNat p.weight, cs) with
         | some (wNat, cs) => if evalCondIv (valAt d link α) cs then (wNat : Int) else 0
         | none => 0) =
        (if (match o with | some rawIv => evalCondIv (valAt d link α) rawIv | none => false) = true
         then (if wantPos then p.weight else -p.weight) else 0) := by
      intro o; cases o
      · rfl
      · rename_i rawIv
        dsimp only
        have hn := normCondIv_iff (valAt d link α) rawIv
        cases hnc : normCondIv rawIv <;> rw [hnc] at hn <;> dsimp only at hn ⊢
        · simp [← hn]
        · rename_i cs; simp [hn, hwEq]
    have hrhs : ∀ (o : Option (List Cond)),
        (match match o with | none => none | some raw => mergeCondsPure raw with
         | some fcs => if condsSatPureLocal α fcs then (if wantPos then p.weight else -p.weight) else 0
         | none => 0) =
        (if (match o with | some rawC => condsSatPureLocal α rawC | none => false) = true
         then (if wantPos then p.weight else -p.weight) else 0) := by
      intro o; cases o
      · rfl
      · rename_i rawC
        dsimp only
        have hm := mergeCondsPure_local_iff α rawC
        cases hmc : mergeCondsPure rawC <;> rw [hmc] at hm <;> dsimp only at hm ⊢
        · simp [← hm]
        · rename_i fcs; simp [hm]
    exact (hlhs _).trans ((congrArg (fun b : Bool => if b = true then (if wantPos then p.weight else -p.weight) else 0) h0).trans (hrhs _).symm)
  · have hg1 : (!true || !Nat.beq p.nV 0 || !Nat.beq p.nU d || !Nat.beq p.subsU.size d ||
        Nat.beq (absIntToNat p.weight) 0) = true := by
      by_cases h1 : Nat.beq p.nV 0 = true
      · by_cases h2 : Nat.beq p.nU d = true
        · by_cases h3 : Nat.beq p.subsU.size d = true
          · exfalso; apply hguard; simp [h1, h2, h3]
          · simp [Bool.eq_false_iff.mpr h3]
        · simp [Bool.eq_false_iff.mpr h2]
      · simp [Bool.eq_false_iff.mpr h1]
    simp only [hg1, ite_true]
    by_cases hg2 : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = true
    · simp only [hg2, ite_true]
    · simp only [Bool.eq_false_iff.mpr hg2, Bool.false_eq_true, ite_false]
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hg2
      have hneU : p.nU ≠ d := by
        intro heq; apply hguard
        rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq]
        exact ⟨⟨hg2.1.1, heq⟩, hg2.2.trans heq⟩
      have hg3F : (5 ≤ d && d ≤ 8 && p.nU == d) = false := by simp [hneU]
      simp only [hg3F, Bool.false_eq_true, ite_false]

private theorem buildOutAllPure_append (d : Nat) (link : List Nat) (a b : List Part3B) :
    buildOutAllPure d link (a ++ b) =
      ((buildOutAllPure d link a).1 ++ (buildOutAllPure d link b).1,
       (buildOutAllPure d link a).2 ++ (buildOutAllPure d link b).2) := by
  induction a with
  | nil => simp [buildOutAllPure]
  | cons p rest ih =>
    simp only [List.cons_append, buildOutAllPure, ih, List.append_assoc]

private theorem buildOutSectorPure_nil_of_ne_nU (d : Nat) (link : List Nat) (p : Part3B)
    (hne : p.nU ≠ d) : ∀ is : List Nat, buildOutSectorPure d link p is = ([], [])
  | [] => rfl
  | i :: rest => by
    unfold buildOutSectorPure
    rw [buildOutSectorPure_nil_of_ne_nU d link p hne rest]
    have hfit : fitRulePure d link true i p = none := by
      unfold fitRulePure
      split
      · rfl
      · simp [hne]
    simp [hfit]

private theorem buildOutAllPure_nil_of_ne_nU (d : Nat) (link : List Nat) (ps : List Part3B)
    (hne : ∀ p ∈ ps, p.nU ≠ d) : buildOutAllPure d link ps = ([], []) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    unfold buildOutAllPure
    rw [buildOutSectorPure_nil_of_ne_nU d link p (hne p List.mem_cons_self),
        ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
    rfl

private theorem compileOutBucket_sound {d : Nat} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (wantPos : Bool) (ps : List Part3B)
    (hsign : ∀ p ∈ ps, (if wantPos then isPosWeight p.weight else isNegWeight p.weight) = true) :
    (if wantPos then (buildOutAllPure d link ps).1 = [] else (buildOutAllPure d link ps).2 = []) ∧
    (evalOutList (valAt d link α) (ps.flatMap fun p => (List.range d).filterMap fun i => compileOutAtSigned d i wantPos p) : Int) =
      evalInstListLocal α (if wantPos then (buildOutAllPure d link ps).2 else (buildOutAllPure d link ps).1) := by
  induction ps with
  | nil => cases wantPos <;> simp [buildOutAllPure, evalOutList, evalInstListLocal]
  | cons p rest ih =>
    have hpS := hsign p List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hsign q (List.mem_cons_of_mem _ hq))
    have hsec : ∀ is : List Nat,
        (if wantPos then (buildOutSectorPure d link p is).1 = [] else (buildOutSectorPure d link p is).2 = []) ∧
        (evalOutList (valAt d link α) (is.filterMap fun i => compileOutAtSigned d i wantPos p) : Int) =
          evalInstListLocal α (if wantPos then (buildOutSectorPure d link p is).2 else (buildOutSectorPure d link p is).1) := by
      intro is
      induction is with
      | nil => cases wantPos <;> simp [buildOutSectorPure, evalOutList, evalInstListLocal]
      | cons i isRest ihS =>
        unfold buildOutSectorPure
        rcases hbs : buildOutSectorPure d link p isRest with ⟨pl, ml⟩
        rw [hbs] at ihS
        dsimp only at ihS ⊢
        have heq := compileOutAtSigned_eval_eq (α := α) hd5 hd8 hlen h59 hα wantPos hpS (i := i)
        simp only [List.filterMap_cons]
        cases wantPos with
        | true =>
          have hwPos : p.weight > 0 := (isPosWeight_spec hpS).1
          simp only [ite_true] at ihS heq ⊢
          cases hco : compileOutAtSigned d i true p <;> rw [hco] at heq <;>
            cases hfr : fitRulePure d link true i p <;> rw [hfr] at heq <;>
            dsimp only at heq ⊢
          · exact ihS
          · simp only [hwPos, ite_true, evalInstListLocal]; exact ⟨ihS.1, by omega⟩
          · rename_i outR; rcases outR with ⟨wNat, cs⟩
            simp only [evalOutList]
            by_cases hcs : evalCondIv (valAt d link α) cs = true
            · simp only [hcs, ite_true] at heq ⊢; exact ⟨ihS.1, by omega⟩
            · simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
          · rename_i outR fcs; rcases outR with ⟨wNat, cs⟩
            simp only [hwPos, ite_true, evalOutList, evalInstListLocal]
            by_cases hcs : evalCondIv (valAt d link α) cs = true <;>
              by_cases hfcs : condsSatPureLocal α fcs = true
            · simp only [hcs, hfcs, ite_true] at heq ⊢; exact ⟨ihS.1, by omega⟩
            · simp only [hcs, Bool.eq_false_iff.mpr hfcs, Bool.false_eq_true, ite_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
            · simp only [Bool.eq_false_iff.mpr hcs, hfcs, Bool.false_eq_true, ite_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
            · simp only [Bool.eq_false_iff.mpr hcs, Bool.eq_false_iff.mpr hfcs, Bool.false_eq_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
        | false =>
          have hwLt : p.weight < 0 := (isNegWeight_spec hpS).1
          have hwNeg : ¬ (p.weight > 0) := by omega
          simp only [Bool.false_eq_true, ite_false] at ihS heq ⊢
          cases hco : compileOutAtSigned d i false p <;> rw [hco] at heq <;>
            cases hfr : fitRulePure d link true i p <;> rw [hfr] at heq <;>
            dsimp only at heq ⊢
          · exact ihS
          · simp only [hwNeg, ite_false, evalInstListLocal]
            exact ⟨ihS.1, by rw [← heq, Int.zero_add]; exact ihS.2⟩
          · rename_i outR; rcases outR with ⟨wNat, cs⟩
            simp only [evalOutList]
            refine ⟨ihS.1, ?_⟩
            have hcast : (((if evalCondIv (valAt d link α) cs = true then wNat else 0) +
                evalOutList (valAt d link α) (isRest.filterMap fun i => compileOutAtSigned d i false p) : Nat) : Int) =
                (if evalCondIv (valAt d link α) cs = true then (wNat : Int) else 0) +
                (evalOutList (valAt d link α) (isRest.filterMap fun i => compileOutAtSigned d i false p) : Int) := by
              rw [Int.natCast_add]; cases evalCondIv (valAt d link α) cs <;> rfl
            rw [hcast, heq, Int.zero_add]; exact ihS.2
          · rename_i outR fcs; rcases outR with ⟨wNat, cs⟩
            simp only [hwNeg, ite_false, evalOutList, evalInstListLocal]
            refine ⟨ihS.1, ?_⟩
            have hcast : (((if evalCondIv (valAt d link α) cs = true then wNat else 0) +
                evalOutList (valAt d link α) (isRest.filterMap fun i => compileOutAtSigned d i false p) : Nat) : Int) =
                (if evalCondIv (valAt d link α) cs = true then (wNat : Int) else 0) +
                (evalOutList (valAt d link α) (isRest.filterMap fun i => compileOutAtSigned d i false p) : Int) := by
              rw [Int.natCast_add]; cases evalCondIv (valAt d link α) cs <;> rfl
            rw [hcast, heq, ihS.2]
    obtain ⟨hs1, hs2⟩ := hsec (List.range d)
    unfold buildOutAllPure
    rcases hb1 : buildOutSectorPure d link p (List.range d) with ⟨p1, m1⟩
    rcases hb2 : buildOutAllPure d link rest with ⟨p2, m2⟩
    rw [hb1] at hs1 hs2; rw [hb2] at ih1 ih2
    dsimp only at hs1 hs2 ih1 ih2 ⊢
    rw [List.flatMap_cons, evalOutList_append]
    cases wantPos with
    | true =>
      simp only [ite_true] at hs1 hs2 ih1 ih2 ⊢
      rw [evalInstListLocal_append, hs1, ih1]; exact ⟨rfl, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hs1 hs2 ih1 ih2 ⊢
      rw [evalInstListLocal_append, hs1, ih1]; exact ⟨rfl, by omega⟩

private theorem evalInSec_map_single (v : Nat → Nat) :
    ∀ rs : List OutRule, evalInSec v (rs.map fun (w, cs) => (w, [cs])) = evalOutList v rs
  | [] => rfl
  | (w, cs) :: rest => by
    simp only [List.map_cons, evalInSec, evalOutList, evalInSec_map_single v rest]
    have hbr : evalBrs v [cs] = evalCondIv v cs := by unfold evalBrs; cases evalCondIv v cs <;> rfl
    rw [hbr]

/-- Exact outgoing soundness for `outPos281 d` and `outNegClq281 d` over ALL `rules281` (`5 ≤ d ≤ 8`). -/
theorem out281_sound {d : Nat} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    (evalOutList (valAt d link α) (outPos281 d) : Int) =
      evalInstListLocal α (buildOutAllPure d link rules281.toList).2 ∧
    (evalCliquesSum (valAt d link α) (outNegClq281 d) : Int) =
      evalInstListLocal α (buildOutAllPure d link rules281.toList).1 ∧
    SecMutex (valAt d link α) (outNegClq281 d) := by
  have hm := buckets281_meta_ok
  unfold checkBuckets281Meta at hm
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hm
  rw [rules281_toList_eq_buckets]
  repeat rw [buildOutAllPure_append]
  have hdB : (!(Nat.ble 5 d && Nat.ble d 8)) = false := by
    simp [Nat.ble_eq.mpr hd5, Nat.ble_eq.mpr hd8]
  unfold outPos281 outNegClq281
  simp only [hdB, Bool.false_eq_true, ite_false]
  rw [buildMutexCliques_eval, evalInSec_map_single]
  refine ⟨?_, ?_, buildMutexCliques_mutex _ _⟩
  all_goals
    rcases (show d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 by omega) with rfl | rfl | rfl | rfl
  -- Goal 1 (outPos) for d = 5, 6, 7, 8:
  · have hP := compileOutBucket_sound (d := 5) hd5 hd8 hlen h59 hα true rulesPos5 (fun p hp => (hm.1.1.1.1.1.1 p hp).1.2)
    have hN := compileOutBucket_sound (d := 5) hd5 hd8 hlen h59 hα false rulesNeg5 (fun p hp => (hm.1.1.1.1.1.2 p hp).1.2)
    rw [buildOutAllPure_nil_of_ne_nU 5 link rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 5 link rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 5 link rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 5 link rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 5 link rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
    dsimp only at hP hN ⊢
    rw [hN.1]; simp only [List.append_nil, rulesPosAt]; exact hP.2
  · have hP := compileOutBucket_sound (d := 6) hd5 hd8 hlen h59 hα true rulesPos6 (fun p hp => (hm.1.1.1.1.2 p hp).1.2)
    have hN := compileOutBucket_sound (d := 6) hd5 hd8 hlen h59 hα false rulesNeg6 (fun p hp => (hm.1.1.1.2 p hp).1.2)
    rw [buildOutAllPure_nil_of_ne_nU 6 link rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 6 link rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 6 link rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 6 link rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 6 link rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
    dsimp only at hP hN ⊢
    rw [hN.1]; simp only [List.nil_append, List.append_nil, rulesPosAt]; exact hP.2
  · have hP := compileOutBucket_sound (d := 7) hd5 hd8 hlen h59 hα true rulesPos7 (fun p hp => (hm.1.1.2 p hp).1.2)
    have hN := compileOutBucket_sound (d := 7) hd5 hd8 hlen h59 hα false rulesNeg7 (fun p hp => (hm.1.2 p hp).1.2)
    rw [buildOutAllPure_nil_of_ne_nU 7 link rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 7 link rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 7 link rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 7 link rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 7 link rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
    dsimp only at hP hN ⊢
    rw [hN.1]; simp only [List.nil_append, List.append_nil, rulesPosAt]; exact hP.2
  · have hP := compileOutBucket_sound (d := 8) hd5 hd8 hlen h59 hα true rulesPos8 (fun p hp => (hm.2 p hp).1.2)
    rw [buildOutAllPure_nil_of_ne_nU 8 link rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; omega)]
    dsimp only at hP ⊢
    simp only [List.nil_append, List.append_nil, rulesPosAt]; exact hP.2
  -- Goal 2 (outNeg) for d = 5, 6, 7, 8:
  · have hP := compileOutBucket_sound (d := 5) hd5 hd8 hlen h59 hα true rulesPos5 (fun p hp => (hm.1.1.1.1.1.1 p hp).1.2)
    have hN := compileOutBucket_sound (d := 5) hd5 hd8 hlen h59 hα false rulesNeg5 (fun p hp => (hm.1.1.1.1.1.2 p hp).1.2)
    rw [buildOutAllPure_nil_of_ne_nU 5 link rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 5 link rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 5 link rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 5 link rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 5 link rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
    dsimp only at hP hN ⊢
    rw [hP.1]; simp only [List.nil_append, List.append_nil, rulesNegAt]; exact hN.2
  · have hP := compileOutBucket_sound (d := 6) hd5 hd8 hlen h59 hα true rulesPos6 (fun p hp => (hm.1.1.1.1.2 p hp).1.2)
    have hN := compileOutBucket_sound (d := 6) hd5 hd8 hlen h59 hα false rulesNeg6 (fun p hp => (hm.1.1.1.2 p hp).1.2)
    rw [buildOutAllPure_nil_of_ne_nU 6 link rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 6 link rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 6 link rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 6 link rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 6 link rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
    dsimp only at hP hN ⊢
    rw [hP.1]; simp only [List.nil_append, List.append_nil, rulesNegAt]; exact hN.2
  · have hP := compileOutBucket_sound (d := 7) hd5 hd8 hlen h59 hα true rulesPos7 (fun p hp => (hm.1.1.2 p hp).1.2)
    have hN := compileOutBucket_sound (d := 7) hd5 hd8 hlen h59 hα false rulesNeg7 (fun p hp => (hm.1.2 p hp).1.2)
    rw [buildOutAllPure_nil_of_ne_nU 7 link rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 7 link rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 7 link rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 7 link rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 7 link rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
    dsimp only at hP hN ⊢
    rw [hP.1]; simp only [List.nil_append, List.append_nil, rulesNegAt]; exact hN.2
  · have hP := compileOutBucket_sound (d := 8) hd5 hd8 hlen h59 hα true rulesPos8 (fun p hp => (hm.2 p hp).1.2)
    rw [buildOutAllPure_nil_of_ne_nU 8 link rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; omega),
        buildOutAllPure_nil_of_ne_nU 8 link rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; omega)]
    dsimp only at hP ⊢
    rw [hP.1]; simp [rulesNegAt, evalOutList, evalInstListLocal]

/-! ### Sector-0 Incoming Signed Compilation Soundness (`pos` forward & `neg` converse) -/

private theorem mod_shift0_identities {d i : Nat} (hd5 : 5 ≤ d) (hi : i < d) :
    ((0 + d - 1) % d + i) % d = (i + d - 1) % d ∧
    ((0 + d - 2) % d + i) % d = (i + d - 2) % d ∧
    ((0 + 1) % d + i) % d = (i + 1) % d ∧
    ((0 + 2) % d + i) % d = (i + 2) % d ∧
    (∀ fi, ((0 + 3 + fi) % d + i) % d = (i + 3 + fi) % d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega)]; congr 1; omega
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 2 < d by omega)]; congr 1; omega
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < d by omega)]; congr 1; omega
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (show 2 < d by omega)]; congr 1; omega
  · intro fi
    rw [Nat.zero_add, Nat.mod_add_mod]
    congr 1; omega

private theorem fitSubsListPure_mem_sat {d i L : Nat} {link : List Nat} {α : Nat → Nat} :
    ∀ (sbs : List Sub) (j0 k : Nat) (sb : Sub) (rawC : List Cond),
      fitSubsListPure d link false i L sbs j0 = some rawC →
      condsSatPureLocal α rawC = true →
      sbs[k]? = some sb →
      ∃ cSp cHat cFans,
        let sj := (L - 2 + (j0 + k)) % L
        testSymPure (symSpoke d link false i sj) sb.sp = some cSp ∧
        (if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat) = some cHat ∧
        (if sb.fans.toList.all Range.isFull then some []
         else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                 sb.fans.toList.length == sb.sp.lo - 5 then
           fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0
         else none) = some cFans ∧
        condsSatPureLocal α cSp = true ∧
        condsSatPureLocal α cHat = true ∧
        condsSatPureLocal α cFans = true
  | [], _, _, _, _, _, _, hget => by simp at hget
  | s0 :: rest, j0, k, sb, rawC, hfit, hsat, hget => by
      unfold fitSubsListPure at hfit
      cases h1 : fitSpokePure d link false i L j0 s0 with
      | none => rw [h1] at hfit; cases hfit
      | some c1 =>
        cases h2 : fitSubsListPure d link false i L rest (j0 + 1) with
        | none => rw [h1, h2] at hfit; cases hfit
        | some c2 =>
          rw [h1, h2] at hfit
          simp only [Option.some.injEq] at hfit
          subst hfit
          rw [condsSatPureLocal_append, Bool.and_eq_true] at hsat
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            unfold fitSpokePure at h1
            dsimp only at h1
            cases htSp : testSymPure (symSpoke d link false i ((L - 2 + j0) % L)) s0.sp with
            | none => rw [htSp] at h1; cases h1
            | some cSp =>
              rw [htSp] at h1; dsimp only at h1
              cases htHat : (if s0.hat.isFull then some [] else testSymPure (symHat d link false i ((L - 2 + j0) % L)) s0.hat) with
              | none => rw [htHat] at h1; cases h1
              | some cHat =>
                rw [htHat] at h1; dsimp only at h1
                cases htFans : (if s0.fans.toList.all Range.isFull then some []
                  else if s0.sp.lo == s0.sp.hi && 6 ≤ s0.sp.lo && s0.sp.lo ≤ 8 &&
                          s0.fans.toList.length == s0.sp.lo - 5 then
                    fitFansListPure d link false i ((L - 2 + j0) % L) (s0.sp.lo - 5) s0.fans.toList 0
                  else none) with
                | none => rw [htFans] at h1; cases h1
                | some cFans =>
                  rw [htFans] at h1
                  simp only [Option.some.injEq] at h1
                  subst h1
                  have hs1 := hsat.1
                  rw [condsSatPureLocal_append, condsSatPureLocal_append, Bool.and_eq_true, Bool.and_eq_true] at hs1
                  exact ⟨cSp, cHat, cFans, by simpa using htSp, by simpa using htHat, by simpa using htFans,
                    hs1.1.1, hs1.1.2, hs1.2⟩
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hget
            have ih := fitSubsListPure_mem_sat rest (j0 + 1) k' sb c2 h2 hsat.2 hget
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using ih

private theorem compileInFansSigned_pos_sound {d i L sj nf : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hLi : link.getD i 0 = L)
    (hsjLt : sj < L) (hnf3 : nf ≤ 3)
    (cpOpt cnOpt : Option (Nat × Nat × Nat))
    (hsj0 : sj = 0 → 6 ≤ d ∧ d ≤ 8 ∧ nf = d - 5)
    (hcpFan : sj = 1 → cpOpt = some (nf + 5, nf + 5, nf + 5) ∧ link.getD ((i + d - 1) % d) 0 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3)
    (hcnFan : sj = L - 1 → cnOpt = some (nf + 5, nf + 5, nf + 5) ∧ link.getD ((i + 1) % d) 0 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3)
    (hsjL2 : sj = L - 2 → α (100 + i) = nf + 5) :
    ∀ (rfs : List Range) (fi : Nat) (accF : List CondIv),
      fi + rfs.length = nf →
      (match fitFansListPure d link false i sj nf rfs fi with
       | some cs => condsSatPureLocal α cs | none => false) = true →
      evalCondIv (valAtR2 d link i α) accF = true →
      ∃ acc3,
        compileInFansSigned d 0 L cpOpt cnOpt true sj rfs fi accF = some acc3 ∧
        evalCondIv (valAtR2 d link i α) acc3 = true := by
  have hd0 : 0 < d := by omega
  have hmod := mod_shift0_identities hd5 hi
  have hvB := valAtR2_bounds (i := i) hlen h59 hα
  have h0d : (0 + d - 1) % d < d := Nat.mod_lt _ hd0
  have h0d2 : (0 + d - 2) % d < d := Nat.mod_lt _ hd0
  have h01 : (0 + 1) % d < d := Nat.mod_lt _ hd0
  have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
  have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
  have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
  intro rfs
  induction rfs with
  | nil => intro fi accF _ _ hacc; exact ⟨accF, rfl, hacc⟩
  | cons rf rest ih =>
    intro fi accF hsum hfit hacc
    have hfiNf : fi < nf := by simp at hsum; omega
    have hfi3 : fi < 3 := by omega
    unfold fitFansListPure at hfit
    cases hts : testSymPure (symFan d link false i sj nf fi) rf with
    | none => rw [hts] at hfit; cases hfit
    | some c1 =>
      cases hff : fitFansListPure d link false i sj nf rest (fi + 1) with
      | none => rw [hts, hff] at hfit; cases hfit
      | some c2 =>
        rw [hts, hff] at hfit; dsimp only at hfit
        rw [condsSatPureLocal_append, Bool.and_eq_true] at hfit
        obtain ⟨hc1, hc2⟩ := hfit
        unfold compileInFansSigned
        dsimp only
        by_cases hrff : rangeIsFullPure rf = true
        · simp only [hrff, ite_true]
          exact ih (fi + 1) accF (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc
        · simp only [Bool.eq_false_iff.mpr hrff, Bool.false_eq_true, ite_false]
          by_cases hs0 : sj = 0
          · subst hs0
            obtain ⟨hd6, hd8, hnfEq⟩ := hsj0 rfl
            have hfiD : fi < d - 5 := by omega
            have hcondB : (Nat.ble 6 d && Nat.ble d 8 && Nat.blt fi (d - 5)) = true := by
              simp [Nat.ble_eq.mpr hd6, Nat.ble_eq.mpr hd8, Nat.blt_eq.mpr hfiD]
            simp only [Nat.beq_eq.mpr rfl, hcondB, ite_true]
            let u0 := (0 + 3 + fi) % d
            have hu0 : u0 < d := Nat.mod_lt _ hd0
            let u := (i + 3 + fi) % d
            have hu : u < d := Nat.mod_lt _ hd0
            have hsym : symFan d link false i 0 nf fi = .const (link.getD u 0) := by
              unfold symFan; simp [hd6, hd8, hfiD, u]
            have hev := testSymPure_eval (α := α) (symFan d link false i 0 nf fi) rf (h59 u hu) (by rw [hsym])
            rw [hts] at hev; dsimp only at hev
            have hrfc : rf.contains (link.getD u 0) = true := hev.symm.trans hc1
            have hacc' : evalCondIv (valAtR2 d link i α) (addRangeCond u0 rf accF) = true := by
              rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_spoke hu0,
                  hmod.2.2.2.2 fi, valAt_spoke hlen hu, hrfc, hacc]; rfl
            exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
          · simp only [nat_beq_false hs0, Bool.false_eq_true, ite_false]
            by_cases hs1 : sj = 1
            · subst hs1
              obtain ⟨hcpEq, hLm1, hnf1, _⟩ := hcpFan rfl
              simp only [Nat.beq_eq.mpr rfl, hcpEq, ite_true]
              have b2 : Nat.ble 6 (nf + 5) = true := Nat.ble_eq.mpr (by omega)
              have b3 : Nat.ble (nf + 5) 8 = true := Nat.ble_eq.mpr (by omega)
              have b4 : Nat.blt fi (nf + 5 - 5) = true := Nat.blt_eq.mpr (by omega)
              simp only [b2, b3, b4, Bool.and_self, ite_true, ← hcpEq]
              by_cases hfi0 : fi = 0
              · subst hfi0
                simp only [Nat.beq_eq.mpr rfl, ite_true]
                have hsym : symFan d link false i 1 nf 0 = .var (100 + (i + d - 2) % d) := by
                  unfold symFan; dsimp only; rw [hLm1]
                  simp [show 6 ≤ nf + 5 by omega, show nf + 5 ≤ 8 by omega, show nf ≠ 0 by omega]
                have hev := testSymPure_eval (α := α) (symFan d link false i 1 nf 0) rf (hα _) (by rw [hsym])
                rw [hts] at hev; dsimp only at hev
                have hrfc := hev.symm.trans hc1
                have hacc' : evalCondIv (valAtR2 d link i α) (addRangeCond (d + (0 + d - 2) % d) rf accF) = true := by
                  rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_hat hd0 hi h0d2,
                      hmod.2.1, valAt_hat him2, hrfc, hacc]; rfl
                exact ih 1 _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
              · simp only [nat_beq_false hfi0, Bool.false_eq_true, ite_false]
                have hfiSub : fi - 1 < 3 := by omega
                have hsym : symFan d link false i 1 nf fi = .var (200 + 3 * ((i + d - 1) % d) + (fi - 1)) := by
                  unfold symFan; dsimp only; rw [hLm1]
                  simp [hfi0, hfiNf, show 6 ≤ nf + 5 by omega, show nf + 5 ≤ 8 by omega]
                have hev := testSymPure_eval (α := α) (symFan d link false i 1 nf fi) rf (hα _) (by rw [hsym])
                rw [hts] at hev; dsimp only at hev
                have hrfc := hev.symm.trans hc1
                have hacc' : evalCondIv (valAtR2 d link i α)
                    (addRangeCond (2 * d + 3 * ((0 + d - 1) % d) + (fi - 1)) rf accF) = true := by
                  rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_fan hd0 hi h0d hfiSub,
                      hmod.1, valAt_fan him1 hfiSub, hrfc, hacc]; rfl
                exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
            · simp only [nat_beq_false hs1, Bool.false_eq_true, ite_false]
              by_cases hsLast : sj = L - 1
              · subst hsLast
                obtain ⟨hcnEq, hLp1, hnf1, _⟩ := hcnFan rfl
                simp only [Nat.beq_eq.mpr rfl, hcnEq, ite_true]
                have b2 : Nat.ble 6 (nf + 5) = true := Nat.ble_eq.mpr (by omega)
                have b3 : Nat.ble (nf + 5) 8 = true := Nat.ble_eq.mpr (by omega)
                have b4 : Nat.blt fi (nf + 5 - 5) = true := Nat.blt_eq.mpr (by omega)
                simp only [b2, b3, b4, Bool.and_self, ite_true, ← hcnEq]
                by_cases hfiLt : fi + 1 < nf
                · have hbltT : Nat.blt (fi + 1) (nf + 5 - 5) = true := Nat.blt_eq.mpr (by omega)
                  simp only [hbltT, ite_true]
                  have hfi1_3 : fi + 1 < 3 := by omega
                  have hsym : symFan d link false i (L - 1) nf fi = .var (200 + 3 * ((i + 1) % d) + (fi + 1)) := by
                    unfold symFan; dsimp only; rw [hLi, hLp1]
                    simp [hfiNf, hfiLt, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega,
                          show 6 ≤ nf + 5 by omega, show nf + 5 ≤ 8 by omega]
                  have hev := testSymPure_eval (α := α) (symFan d link false i (L - 1) nf fi) rf (hα _) (by rw [hsym])
                  rw [hts] at hev; dsimp only at hev
                  have hrfc := hev.symm.trans hc1
                  have hacc' : evalCondIv (valAtR2 d link i α)
                      (addRangeCond (2 * d + 3 * ((0 + 1) % d) + (fi + 1)) rf accF) = true := by
                    rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_fan hd0 hi h01 hfi1_3,
                        hmod.2.2.1, valAt_fan hip1 hfi1_3, hrfc, hacc]; rfl
                  exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
                · have hbltF : Nat.blt (fi + 1) (nf + 5 - 5) = false := nat_blt_false (by omega)
                  simp only [hbltF, Bool.false_eq_true, ite_false]
                  have hsym : symFan d link false i (L - 1) nf fi = .var (100 + (i + 1) % d) := by
                    unfold symFan; dsimp only; rw [hLi, hLp1]
                    simp [hfiNf, hfiLt, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega,
                          show 6 ≤ nf + 5 by omega, show nf + 5 ≤ 8 by omega]
                  have hev := testSymPure_eval (α := α) (symFan d link false i (L - 1) nf fi) rf (hα _) (by rw [hsym])
                  rw [hts] at hev; dsimp only at hev
                  have hrfc := hev.symm.trans hc1
                  have hacc' : evalCondIv (valAtR2 d link i α) (addRangeCond (d + (0 + 1) % d) rf accF) = true := by
                    rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_hat hd0 hi h01,
                        hmod.2.2.1, valAt_hat hip1, hrfc, hacc]; rfl
                  exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
              · -- R2 fan case (`allowR2 = true`, `2 ≤ sj ≤ L - 2`)
                simp only [nat_beq_false hsLast, Bool.false_eq_true, ite_false, ite_true]
                let tgt := 5 * d + 100 + 30 * 0 + 3 * sj + fi
                have htgt_ge1 : ¬ tgt < 5 * d := by dsimp [tgt]; omega
                have htgt_ge2 : ¬ tgt < 5 * d + 10 := by dsimp [tgt]; omega
                have hq : tgt - (5 * d + 100) = 3 * sj + fi := by dsimp [tgt]; omega
                have hdiv : (3 * sj + fi) / 3 = sj := by omega
                have hrem : (3 * sj + fi) % 3 = fi := by omega
                have hvalR2 :
                    ∃ vc, symFan d link false i sj nf fi = .var vc ∧ valAtR2 d link i α tgt = α vc := by
                  unfold valAtR2 symFan
                  simp only [htgt_ge1, htgt_ge2, ite_false, hq, hdiv, hrem, hLi,
                    beq_false_of_ne hs0, beq_false_of_ne hs1, beq_false_of_ne hsLast, Bool.false_eq_true]
                  by_cases hs2 : sj = 2
                  · subst hs2
                    simp only [beq_self_eq_true, ite_true]
                    split <;> exact ⟨_, rfl, rfl⟩
                  · simp only [beq_false_of_ne hs2, Bool.false_eq_true, ite_false]
                    by_cases hsL2 : sj = L - 2
                    · subst hsL2
                      have hnfEq : α (100 + i) - 5 = nf := by have := hsjL2 rfl; omega
                      simp only [beq_self_eq_true, ite_true, hnfEq]
                      split <;> exact ⟨_, rfl, rfl⟩
                    · simp only [beq_false_of_ne hsL2, Bool.false_eq_true, ite_false]
                      exact ⟨_, rfl, rfl⟩
                obtain ⟨vc, hsym, hveq⟩ := hvalR2
                have hev := testSymPure_eval (α := α) (symFan d link false i sj nf fi) rf (hα vc) (by rw [hsym])
                rw [hts] at hev; dsimp only at hev
                have hrfc : rf.contains (α vc) = true := hev.symm.trans hc1
                have hacc' : evalCondIv (valAtR2 d link i α) (addRangeCond tgt rf accF) = true := by
                  rw [addRangeCond_eval _ _ _ (hvB _), hveq, hrfc, hacc]; rfl
                exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'

private theorem compileInSubsSigned_pos_sound {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hLi : link.getD i 0 = L)
    (cpOpt cnOpt : Option (Nat × Nat × Nat))
    (sbs : List Sub)
    (hcpFan : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      (L - 2 + j) % L = 1 → sb.fans.toList.all Range.isFull = false →
      ∃ nf, cpOpt = some (nf + 5, nf + 5, nf + 5) ∧
        link.getD ((i + d - 1) % d) 0 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3)
    (hcpHat : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      (L - 2 + j) % L = 2 → sb.hat.isFull = false →
      ∃ loP hiP valP, cpOpt = some (loP, hiP, valP) ∧
        (let Lm1 := link.getD ((i + d - 1) % d) 0
         (valP = 5 ∧ Lm1 = 5) ∨ (valP ≠ 5 ∧ Lm1 ≠ 5 ∧ npriv Lm1 - 1 = valP - 6 ∧ valP - 6 < 3)))
    (hcnFan : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      (L - 2 + j) % L = L - 1 → sb.fans.toList.all Range.isFull = false →
      ∃ nf, cnOpt = some (nf + 5, nf + 5, nf + 5) ∧
        link.getD ((i + 1) % d) 0 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3)
    (hcnHat : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      (L - 2 + j) % L = L - 1 → sb.hat.isFull = false →
      ∃ loN hiN valN, cnOpt = some (loN, hiN, valN) ∧
        (let Lp1 := link.getD ((i + 1) % d) 0
         (valN = 5 ∧ Lp1 = 5) ∨ (valN ≠ 5 ∧ Lp1 ≠ 5))) :
    ∀ (curSbs : List Sub) (j : Nat) (acc : List CondIv),
      (∀ (k : Nat) (sb : Sub), curSbs[k]? = some sb → sbs[j + k]? = some sb) →
      (match fitSubsListPure d link false i L curSbs j with
       | some cs => condsSatPureLocal α cs | none => false) = true →
      evalCondIv (valAtR2 d link i α) acc = true →
      ∃ csOut, compileInSubsSigned d 0 L cpOpt cnOpt true curSbs j acc = some csOut ∧
        evalCondIv (valAtR2 d link i α) csOut = true := by
  have hd0 : 0 < d := by omega
  have hmod := mod_shift0_identities hd5 hi
  have hvB := valAtR2_bounds (i := i) hlen h59 hα
  have h0d : (0 + d - 1) % d < d := Nat.mod_lt _ hd0
  have h0d2 : (0 + d - 2) % d < d := Nat.mod_lt _ hd0
  have h01 : (0 + 1) % d < d := Nat.mod_lt _ hd0
  have h02 : (0 + 2) % d < d := Nat.mod_lt _ hd0
  have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
  have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
  have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
  have hip2 : (i + 2) % d < d := Nat.mod_lt _ hd0
  intro curSbs
  induction curSbs with
  | nil =>
    intro j acc _ _ hacc
    unfold compileInSubsSigned
    have hn := normCondIv_iff (valAtR2 d link i α) acc
    cases hnc : normCondIv acc <;> rw [hnc] at hn <;> dsimp only at hn
    · rw [hacc] at hn; cases hn
    · rename_i csOut; exact ⟨csOut, rfl, hn.trans hacc⟩
  | cons sb rest ih =>
    intro j acc hsubIdx hfit hacc
    have hsbAt : sbs[j]? = some sb := by simpa using hsubIdx 0 sb (by simp)
    let sj := (L - 2 + j) % L
    have hsjLt : sj < L := Nat.mod_lt _ (by omega)
    unfold fitSubsListPure fitSpokePure at hfit
    dsimp only at hfit
    cases htSp : testSymPure (symSpoke d link false i sj) sb.sp with
    | none => rw [htSp] at hfit; cases hfit
    | some cSp =>
      let oHatP := if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat
      cases htHat : oHatP with
      | none => rw [htSp] at hfit; dsimp only [oHatP] at htHat; rw [htHat] at hfit; cases hfit
      | some cHat =>
        let oFansP :=
          if sb.fans.toList.all Range.isFull then some []
          else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                  sb.fans.toList.length == sb.sp.lo - 5 then
            fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0
          else none
        cases htFans : oFansP with
        | none =>
          rw [htSp] at hfit; dsimp only [oHatP] at htHat; rw [htHat] at hfit
          dsimp only [oFansP] at htFans; rw [htFans] at hfit; cases hfit
        | some cFans =>
          cases htRest : fitSubsListPure d link false i L rest (j + 1) with
          | none =>
            rw [htSp] at hfit; dsimp only [oHatP] at htHat; rw [htHat] at hfit
            dsimp only [oFansP] at htFans; rw [htFans, htRest] at hfit; cases hfit
          | some cRest =>
            rw [htSp] at hfit; dsimp only [oHatP] at htHat; rw [htHat] at hfit
            dsimp only [oFansP] at htFans; rw [htFans, htRest] at hfit
            dsimp only at hfit
            rw [condsSatPureLocal_append, condsSatPureLocal_append, condsSatPureLocal_append,
                Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hfit
            obtain ⟨⟨⟨hcSp, hcHat⟩, hcFans⟩, hcRest⟩ := hfit
            unfold compileInSubsSigned
            dsimp only
            -- 1. Spoke condition
            have hoSp : ∃ acc1,
                (if rangeIsFullPure sb.sp then some acc
                 else if Nat.beq sj 0 then
                   if Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) &&
                      Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi then some acc else none
                 else if Nat.beq sj 1 then some (addRangeCond ((0 + d - 1) % d) sb.sp acc)
                 else if Nat.beq sj (L - 1) then some (addRangeCond ((0 + 1) % d) sb.sp acc)
                 else if Nat.beq sj 2 then some (addRangeCond (d + (0 + d - 1) % d) sb.sp acc)
                 else if Nat.beq sj (L - 2) then some (addRangeCond (d + 0) sb.sp acc)
                 else some (addRangeCond (2 * d + 3 * 0 + (sj - 3)) sb.sp acc)) = some acc1 ∧
                evalCondIv (valAtR2 d link i α) acc1 = true := by
              rw [rangeIsFullPure_eq]
              by_cases hspf : sb.sp.isFull = true
              · simp [hspf, hacc]
              · simp only [Bool.eq_false_iff.mpr hspf, Bool.false_eq_true, ite_false]
                by_cases hs0 : sj = 0
                · simp only [hs0, Nat.beq_eq.mpr rfl, ite_true]
                  have hdClamp : (if Nat.ble d 9 then d else 9) = min d 9 := by
                    by_cases hd9 : d ≤ 9
                    · simp [Nat.ble_eq.mpr hd9, Nat.min_eq_left hd9]
                    · simp [nat_ble_false hd9, Nat.min_eq_right (show 9 ≤ d by omega)]
                  rw [hdClamp]
                  have hsym : symSpoke d link false i sj = .const (min d 9) := by unfold symSpoke; simp [hs0]
                  have hev := testSymPure_eval (α := α) (val := min d 9) (symSpoke d link false i sj) sb.sp
                    ⟨by omega, by omega⟩ (by rw [hsym])
                  rw [htSp] at hev; dsimp only at hev
                  have hrc : sb.sp.contains (min d 9) = true := hev.symm.trans hcSp
                  unfold Range.contains at hrc
                  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc
                  have hb : (Nat.ble sb.sp.lo (min d 9) && Nat.ble (min d 9) sb.sp.hi) = true := by
                    simp [Nat.ble_eq.mpr hrc.1, Nat.ble_eq.mpr hrc.2]
                  simp [hb, hacc]
                · simp only [nat_beq_false hs0, Bool.false_eq_true, ite_false]
                  by_cases hs1 : sj = 1
                  · simp only [hs1, Nat.beq_eq.mpr rfl, ite_true]
                    have hsym : symSpoke d link false i sj = .const (link.getD ((i + d - 1) % d) 0) := by
                      unfold symSpoke; simp [hs1]
                    have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (h59 _ him1) (by rw [hsym])
                    rw [htSp] at hev; dsimp only at hev
                    refine ⟨_, rfl, ?_⟩
                    rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_spoke h0d,
                        hmod.1, valAt_spoke hlen him1, hev.symm.trans hcSp, hacc]; rfl
                  · simp only [nat_beq_false hs1, Bool.false_eq_true, ite_false]
                    by_cases hsL1 : sj = L - 1
                    · simp only [hsL1, Nat.beq_eq.mpr rfl, ite_true]
                      have hsym : symSpoke d link false i sj = .const (link.getD ((i + 1) % d) 0) := by
                        unfold symSpoke; dsimp only; rw [hLi]
                        simp [show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega, hsL1]
                      have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (h59 _ hip1) (by rw [hsym])
                      rw [htSp] at hev; dsimp only at hev
                      refine ⟨_, rfl, ?_⟩
                      rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_spoke h01,
                          hmod.2.2.1, valAt_spoke hlen hip1, hev.symm.trans hcSp, hacc]; rfl
                    · simp only [nat_beq_false hsL1, Bool.false_eq_true, ite_false]
                      by_cases hs2 : sj = 2
                      · simp only [hs2, Nat.beq_eq.mpr rfl, ite_true]
                        have hsym : symSpoke d link false i sj = .var (100 + (i + d - 1) % d) := by
                          unfold symSpoke; dsimp only; rw [hLi]; simp [hs2, show 2 ≠ L - 1 by omega]
                        have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (hα _) (by rw [hsym])
                        rw [htSp] at hev; dsimp only at hev
                        refine ⟨_, rfl, ?_⟩
                        rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_hat hd0 hi h0d,
                            hmod.1, valAt_hat him1, hev.symm.trans hcSp, hacc]; rfl
                      · simp only [nat_beq_false hs2, Bool.false_eq_true, ite_false]
                        by_cases hsL2 : sj = L - 2
                        · simp only [hsL2, Nat.beq_eq.mpr rfl, ite_true]
                          have hsym : symSpoke d link false i sj = .var (100 + i) := by
                            unfold symSpoke; dsimp only; rw [hLi]
                            simp [hsL2, show L - 2 ≠ 0 by omega, show L - 2 ≠ 1 by omega,
                                  show L - 2 ≠ L - 1 by omega, show L - 2 ≠ 2 by omega]
                          have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (hα _) (by rw [hsym])
                          rw [htSp] at hev; dsimp only at hev
                          refine ⟨_, rfl, ?_⟩
                          rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_hat hd0 hi hd0,
                              Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_hat hi, hev.symm.trans hcSp, hacc]; rfl
                        · simp only [nat_beq_false hsL2, Bool.false_eq_true, ite_false]
                          have hsjSub : sj - 3 < 3 := by omega
                          have hsym : symSpoke d link false i sj = .var (200 + 3 * i + (sj - 3)) := by
                            unfold symSpoke; dsimp only; rw [hLi]; simp [hs0, hs1, hsL1, hs2, hsL2]
                          have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (hα _) (by rw [hsym])
                          rw [htSp] at hev; dsimp only at hev
                          refine ⟨_, rfl, ?_⟩
                          rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_fan hd0 hi hd0 hsjSub,
                              Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_fan hi hsjSub, hev.symm.trans hcSp, hacc]; rfl
            obtain ⟨acc1, hSpEq, hacc1⟩ := hoSp
            rw [hSpEq]; dsimp only
            -- 2. Hat condition
            have hoHat : ∃ acc2,
                (if rangeIsFullPure sb.hat then some acc1
                 else if Nat.beq sj 0 then some (addRangeCond ((0 + 2) % d) sb.hat acc1)
                 else if Nat.beq sj 1 then some (addRangeCond ((0 + d - 2) % d) sb.hat acc1)
                 else if Nat.beq sj (L - 1) then
                   match cnOpt with
                   | none => none
                   | some (_, _, valN) =>
                       some (addRangeCond (if Nat.beq valN 5 then d + (0 + 1) % d else 2 * d + 3 * ((0 + 1) % d)) sb.hat acc1)
                 else if Nat.beq sj 2 then
                   match cpOpt with
                   | none => none
                   | some (_, _, valP) =>
                       some (addRangeCond (if Nat.beq valP 5 then d + (0 + d - 2) % d else 2 * d + 3 * ((0 + d - 1) % d) + (valP - 6)) sb.hat acc1)
                 else some (addRangeCond (5 * d + 10 * 0 + sj) sb.hat acc1)) = some acc2 ∧
                evalCondIv (valAtR2 d link i α) acc2 = true := by
              rw [rangeIsFullPure_eq]
              by_cases hhf : sb.hat.isFull = true
              · simp [hhf, hacc1]
              · have hhfF : sb.hat.isFull = false := Bool.eq_false_iff.mpr hhf
                simp only [hhfF, Bool.false_eq_true, ite_false]
                have htHat' : testSymPure (symHat d link false i sj) sb.hat = some cHat := by
                  change (if sb.hat.isFull = true then some [] else testSymPure (symHat d link false i sj) sb.hat) = some cHat at htHat
                  simp only [hhfF, Bool.false_eq_true, ite_false] at htHat; exact htHat
                by_cases hs0 : sj = 0
                · simp only [hs0, Nat.beq_eq.mpr rfl, ite_true]
                  have hsym : symHat d link false i sj = .const (link.getD ((i + 2) % d) 0) := by unfold symHat; simp [hs0]
                  have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (h59 _ hip2) (by rw [hsym])
                  rw [htHat'] at hev; dsimp only at hev
                  refine ⟨_, rfl, ?_⟩
                  rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_spoke h02,
                      hmod.2.2.2.1, valAt_spoke hlen hip2, hev.symm.trans hcHat, hacc1]; rfl
                · simp only [nat_beq_false hs0, Bool.false_eq_true, ite_false]
                  by_cases hs1 : sj = 1
                  · simp only [hs1, Nat.beq_eq.mpr rfl, ite_true]
                    have hsym : symHat d link false i sj = .const (link.getD ((i + d - 2) % d) 0) := by unfold symHat; simp [hs1]
                    have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (h59 _ him2) (by rw [hsym])
                    rw [htHat'] at hev; dsimp only at hev
                    refine ⟨_, rfl, ?_⟩
                    rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_spoke h0d2,
                        hmod.2.1, valAt_spoke hlen him2, hev.symm.trans hcHat, hacc1]; rfl
                  · simp only [nat_beq_false hs1, Bool.false_eq_true, ite_false]
                    by_cases hsL1 : sj = L - 1
                    · simp only [hsL1, Nat.beq_eq.mpr rfl, ite_true]
                      obtain ⟨loN, hiN, valN, hcnEq, hcnProp⟩ := hcnHat j sb hsbAt hsL1 hhfF
                      rw [hcnEq]; dsimp only
                      rcases hcnProp with ⟨hv5, hLp5⟩ | ⟨hvNe5, hLpNe5⟩
                      · subst hv5
                        simp only [Nat.beq_eq.mpr rfl, ite_true]
                        have hsym : symHat d link false i sj = .var (100 + (i + 1) % d) := by
                          unfold symHat; dsimp only; rw [hLi, hLp5]
                          simp [hsL1, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega]
                        have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])
                        rw [htHat'] at hev; dsimp only at hev
                        refine ⟨_, rfl, ?_⟩
                        rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_hat hd0 hi h01,
                            hmod.2.2.1, valAt_hat hip1, hev.symm.trans hcHat, hacc1]; rfl
                      · simp only [nat_beq_false hvNe5, Bool.false_eq_true, ite_false]
                        have hLpNe5B : (link.getD ((i + 1) % d) 0 == 5) = false := beq_false_of_ne hLpNe5
                        have hsym : symHat d link false i sj = .var (200 + 3 * ((i + 1) % d)) := by
                          unfold symHat; dsimp only; rw [hLi, hLpNe5B]
                          simp [hsL1, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega]
                        have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])
                        rw [htHat'] at hev; dsimp only at hev
                        refine ⟨_, rfl, ?_⟩
                        have hsh0 := shiftVal_fan (d := d) (i := i) (v := valAt d link α) hd0 hi h01 (show 0 < 3 by omega)
                        have hfn0 := valAt_fan (d := d) (link := link) (α := α) hip1 (show 0 < 3 by omega)
                        simp only [Nat.add_zero] at hsh0 hfn0
                        rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), hsh0,
                            hmod.2.2.1, hfn0, hev.symm.trans hcHat, hacc1]; rfl
                    · simp only [nat_beq_false hsL1, Bool.false_eq_true, ite_false]
                      by_cases hs2 : sj = 2
                      · simp only [hs2, Nat.beq_eq.mpr rfl, ite_true]
                        obtain ⟨loP, hiP, valP, hcpEq, hcpProp⟩ := hcpHat j sb hsbAt hs2 hhfF
                        rw [hcpEq]; dsimp only
                        rcases hcpProp with ⟨hv5, hLm5⟩ | ⟨hvNe5, hLmNe5, hnprivEq, hvSubLt⟩
                        · subst hv5
                          simp only [Nat.beq_eq.mpr rfl, ite_true]
                          have hsym : symHat d link false i sj = .var (100 + (i + d - 2) % d) := by
                            unfold symHat; dsimp only; rw [hLi, hLm5]
                            simp [hs2, show 2 ≠ L - 1 by omega]
                          have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])
                          rw [htHat'] at hev; dsimp only at hev
                          refine ⟨_, rfl, ?_⟩
                          rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_hat hd0 hi h0d2,
                              hmod.2.1, valAt_hat him2, hev.symm.trans hcHat, hacc1]; rfl
                        · simp only [nat_beq_false hvNe5, Bool.false_eq_true, ite_false]
                          have hLmNe5B : (link.getD ((i + d - 1) % d) 0 == 5) = false := beq_false_of_ne hLmNe5
                          have hsym : symHat d link false i sj = .var (200 + 3 * ((i + d - 1) % d) + (valP - 6)) := by
                            unfold symHat; dsimp only; rw [hLi, hLmNe5B, hnprivEq]
                            simp [hs2, show 2 ≠ L - 1 by omega]
                          have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])
                          rw [htHat'] at hev; dsimp only at hev
                          refine ⟨_, rfl, ?_⟩
                          rw [addRangeCond_eval _ _ _ (hvB _), valAtR2_lt_5d (by omega), shiftVal_fan hd0 hi h0d hvSubLt,
                              hmod.1, valAt_fan him1 hvSubLt, hev.symm.trans hcHat, hacc1]; rfl
                      · -- R2 hat (`3 ≤ sj ≤ L - 2`)
                        simp only [nat_beq_false hs2, Bool.false_eq_true, ite_false]
                        have hsym : symHat d link false i sj = .var (300 + r2BaseAt link i + (sj - 3)) := by
                          unfold symHat; dsimp only; rw [hLi]
                          simp [hs0, hs1, hsL1, hs2]
                        have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])
                        rw [htHat'] at hev; dsimp only at hev
                        refine ⟨_, rfl, ?_⟩
                        have hvalHatR2 : valAtR2 d link i α (5 * d + 10 * 0 + sj) =
                            α (300 + r2BaseAt link i + (sj - 3)) := by
                          unfold valAtR2
                          have h1 : ¬ (5 * d + 10 * 0 + sj < 5 * d) := by omega
                          have h2 : 5 * d + 10 * 0 + sj < 5 * d + 10 := by omega
                          simp only [h1, h2, ite_false, ite_true]
                          congr 2; omega
                        rw [addRangeCond_eval _ _ _ (hvB _), hvalHatR2, hev.symm.trans hcHat, hacc1]; rfl
            obtain ⟨acc2, hHatEq, hacc2⟩ := hoHat
            simp only [sj] at hHatEq
            simp only [ite_true]
            suffices hTail : ∃ csOut,
                (if sb.fans.toList.all rangeIsFullPure = true then
                   compileInSubsSigned d 0 L cpOpt cnOpt true rest (j + 1) acc2
                 else if !(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                           Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) then none
                 else match compileInFansSigned d 0 L cpOpt cnOpt true ((L - 2 + j) % L) sb.fans.toList 0 acc2 with
                      | none => none
                      | some acc3 => compileInSubsSigned d 0 L cpOpt cnOpt true rest (j + 1) acc3) = some csOut ∧
                evalCondIv (valAtR2 d link i α) csOut = true by
              obtain ⟨csOut, hcs, hev⟩ := hTail
              refine ⟨csOut, ?_, hev⟩
              split
              · rename_i hnone
                exfalso
                have : (none : Option (List CondIv)) = some acc2 := by
                  rw [← hnone, ← hHatEq]; cases cnOpt <;> cases cpOpt <;> rfl
                cases this
              · rename_i acc2' hsome
                have hEq : acc2' = acc2 := Option.some.inj (by rw [← hsome, ← hHatEq]; cases cnOpt <;> cases cpOpt <;> rfl)
                subst hEq; exact hcs
            -- 3. Fans condition
            rw [all_rangeIsFullPure_eq sb.fans.toList]
            by_cases hfa : sb.fans.toList.all Range.isFull = true
            · simp only [hfa, ite_true]
              exact ih (j + 1) acc2 (fun k s hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsubIdx (k + 1) s hk)
                (by rw [htRest]; exact hcRest) hacc2
            · have hfaF : sb.fans.toList.all Range.isFull = false := Bool.eq_false_iff.mpr hfa
              simp only [hfaF, Bool.false_eq_true, ite_false]
              have hfg : (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                  sb.fans.toList.length == sb.sp.lo - 5) = true := by
                by_cases h : (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                    sb.fans.toList.length == sb.sp.lo - 5) = true
                · exact h
                · exfalso
                  rw [hfaF] at htFans; simp only [Bool.false_eq_true, ite_false] at htFans
                  rw [Bool.eq_false_iff.mpr h] at htFans; cases htFans
              have hfgP := hfg
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                  beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfgP
              obtain ⟨⟨⟨hloEq, hlo6⟩, hlo8⟩, hflen⟩ := hfgP
              have hbadF : (!(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                  Nat.beq sb.fans.toList.length (sb.sp.lo - 5))) = false := by
                rw [Nat.beq_eq.mpr hloEq, Nat.ble_eq.mpr hlo6, Nat.ble_eq.mpr hlo8, Nat.beq_eq.mpr hflen]; rfl
              simp only [hbadF, Bool.false_eq_true, ite_false]
              have hffSat : (match fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0 with
                  | some cs => condsSatPureLocal α cs | none => false) = true := by
                simp only [hfaF, Bool.false_eq_true, ite_false, hfg, ite_true] at htFans
                rw [htFans]; exact hcFans
              have hsj0Prop : sj = 0 → 6 ≤ d ∧ d ≤ 8 ∧ sb.sp.lo - 5 = d - 5 := by
                intro hs0
                have hsym : symSpoke d link false i sj = .const (min d 9) := by unfold symSpoke; simp [hs0]
                have hev := testSymPure_eval (α := α) (val := min d 9) (symSpoke d link false i sj) sb.sp
                  ⟨by omega, by omega⟩ (by rw [hsym])
                rw [htSp] at hev; dsimp only at hev
                have hrc := hev.symm.trans hcSp
                unfold Range.contains at hrc
                rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc
                omega
              have hcpFanProp : sj = 1 → cpOpt = some (sb.sp.lo - 5 + 5, sb.sp.lo - 5 + 5, sb.sp.lo - 5 + 5) ∧
                  link.getD ((i + d - 1) % d) 0 = sb.sp.lo - 5 + 5 ∧ 1 ≤ sb.sp.lo - 5 ∧ sb.sp.lo - 5 ≤ 3 := by
                intro hs1
                obtain ⟨nf, hcpEq, hLm1, hnf1, hnf3⟩ := hcpFan j sb hsbAt hs1 hfaF
                have hsym : symSpoke d link false i sj = .const (link.getD ((i + d - 1) % d) 0) := by
                  unfold symSpoke; simp [hs1]
                have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (h59 _ him1) (by rw [hsym])
                rw [htSp] at hev; dsimp only at hev
                have hrc := hev.symm.trans hcSp
                unfold Range.contains at hrc
                rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc
                have hnfEq : sb.sp.lo - 5 = nf := by omega
                rw [hnfEq]; exact ⟨hcpEq, hLm1, hnf1, hnf3⟩
              have hcnFanProp : sj = L - 1 → cnOpt = some (sb.sp.lo - 5 + 5, sb.sp.lo - 5 + 5, sb.sp.lo - 5 + 5) ∧
                  link.getD ((i + 1) % d) 0 = sb.sp.lo - 5 + 5 ∧ 1 ≤ sb.sp.lo - 5 ∧ sb.sp.lo - 5 ≤ 3 := by
                intro hsL1
                obtain ⟨nf, hcnEq, hLp1, hnf1, hnf3⟩ := hcnFan j sb hsbAt hsL1 hfaF
                have hsym : symSpoke d link false i sj = .const (link.getD ((i + 1) % d) 0) := by
                  unfold symSpoke; dsimp only; rw [hLi]
                  simp [show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega, hsL1]
                have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (h59 _ hip1) (by rw [hsym])
                rw [htSp] at hev; dsimp only at hev
                have hrc := hev.symm.trans hcSp
                unfold Range.contains at hrc
                rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc
                have hnfEq : sb.sp.lo - 5 = nf := by omega
                rw [hnfEq]; exact ⟨hcnEq, hLp1, hnf1, hnf3⟩
              have hsjL2Prop : sj = L - 2 → α (100 + i) = (sb.sp.lo - 5) + 5 := by
                intro hsL2
                have hsym : symSpoke d link false i sj = .var (100 + i) := by
                  unfold symSpoke; dsimp only; rw [hLi]
                  simp [hsL2, show L - 2 ≠ 0 by omega, show L - 2 ≠ 1 by omega,
                        show L - 2 ≠ L - 1 by omega, show L - 2 ≠ 2 by omega]
                have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (hα _) (by rw [hsym])
                rw [htSp] at hev; dsimp only at hev
                have hrc := hev.symm.trans hcSp
                unfold Range.contains at hrc
                rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc
                omega
              obtain ⟨acc3, hFansEq, hacc3⟩ := compileInFansSigned_pos_sound hd5 hlen h59 hα hi hL5 hL8 hLi
                hsjLt (by omega) cpOpt cnOpt hsj0Prop hcpFanProp hcnFanProp hsjL2Prop
                sb.fans.toList 0 acc2 (by omega) hffSat hacc2
              rw [hFansEq]
              exact ih (j + 1) acc3 (fun k s hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsubIdx (k + 1) s hk)
                (by rw [htRest]; exact hcRest) hacc3

private theorem evalBrs_filterMap_true {α : Type} {v : Nat → Nat} {f : α → Option (List CondIv)} {xs : List α}
    {x : α} {cs : List CondIv} (hx : x ∈ xs) (hf : f x = some cs) (hcs : evalCondIv v cs = true) :
    evalBrs v (xs.filterMap f) = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp [hf, evalBrs, hcs]
      · simp only [List.filterMap_cons]
        cases f y with
        | none => exact ih hmem
        | some cy =>
            simp only [evalBrs]
            by_cases hcy : evalCondIv v cy = true <;> simp [hcy, ih hmem]

private theorem evalBrs_flatMap_true {α : Type} {v : Nat → Nat} {f : α → List (List CondIv)} {xs : List α}
    {x : α} (hx : x ∈ xs) (hf : evalBrs v (f x) = true) :
    evalBrs v (xs.flatMap f) = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.flatMap_cons, evalBrs_append]
      rcases List.mem_cons.mp hx with rfl | hmem
      · rw [hf]; rfl
      · rw [ih hmem, Bool.or_true]

/-- Forward positive incoming compilation soundness (including ALL 8 R2-touching rules via `valAtR2`). -/
theorem compileInAtDegSigned_pos_sound {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hLi : link.getD i 0 = L)
    {p : Part3B} (hvalid : validRulePure p = true) (hpos : isPosWeight p.weight = true)
    {fcs : List Cond}
    (hfit : fitRulePure d link false i p = some fcs)
    (hsat : condsSatPureLocal α fcs = true) :
    5 ≤ L ∧ L ≤ 8 ∧
    ∃ brs, compileInAtDegSigned d 0 L true p = some (absIntToNat p.weight, brs) ∧
      (absIntToNat p.weight : Int) = p.weight ∧
      evalBrs (valAtR2 d link i α) brs = true := by
  obtain ⟨hwPos, hwEq, hwNe0⟩ := isPosWeight_spec hpos
  have hvCopy := hvalid
  unfold validRulePure at hvCopy
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvCopy
  obtain ⟨⟨⟨⟨⟨hnV0, _⟩, hL58⟩, hszU⟩, _⟩, _⟩ := hvCopy
  unfold fitRulePure at hfit
  have hgF : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = false := by
    simp [hnV0, hszU, show p.weight ≠ 0 by omega]
  simp only [hgF, Bool.false_eq_true, ite_false] at hfit
  rw [hLi] at hfit
  by_cases hLU : (L ≤ 8 && p.nU == L) = true
  · simp only [hLU, ite_true] at hfit
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLU
    have hnUL : p.nU = L := hLU.2
    have hL5 : 5 ≤ L := by omega
    have hL8 : L ≤ 8 := hLU.1
    refine ⟨hL5, hL8, ?_⟩
    cases hfsAll : fitSubsListPure d link false i L p.subsU.toList 0 with
    | none => rw [hfsAll] at hfit; cases hfit
    | some rawC =>
      rw [hfsAll] at hfit; dsimp only at hfit
      have hm := mergeCondsPure_local_iff α rawC
      rw [hfit] at hm; dsimp only at hm
      have hrawSat : condsSatPureLocal α rawC = true := hm.symm.trans hsat
      unfold compileInAtDegSigned
      dsimp only
      have hguardIn : (!isPosWeight p.weight || !Nat.beq p.nU L || !Nat.beq p.nV 0 || !Nat.ble p.nU 8 ||
          !Nat.beq p.subsU.size p.nU || Nat.beq (absIntToNat p.weight) 0) = false := by
        rw [hpos, Nat.beq_eq.mpr hnUL, Nat.beq_eq.mpr hnV0, Nat.ble_eq.mpr hL58.2,
            Nat.beq_eq.mpr hszU, hwNe0]; rfl
      simp only [hguardIn, Bool.false_eq_true, ite_false]
      subst hnUL
      let subsL := p.subsU.toList
      have hsubsLen : subsL.length = p.nU := by simp [subsL, hszU]
      have hd0 : 0 < d := by omega
      have hmod := mod_shift0_identities hd5 hi
      have h0d : (0 + d - 1) % d < d := Nat.mod_lt _ hd0
      have h01 : (0 + 1) % d < d := Nat.mod_lt _ hd0
      let im1 := (i + d - 1) % d
      let ip1 := (i + 1) % d
      have him1 : im1 < d := Nat.mod_lt _ hd0
      have hip1 : ip1 < d := Nat.mod_lt _ hd0
      let Lm1 := link.getD im1 0
      let Lp1 := link.getD ip1 0
      have hLm1_59 : 5 ≤ Lm1 ∧ Lm1 ≤ 9 := h59 im1 him1
      have hLp1_59 : 5 ≤ Lp1 ∧ Lp1 ≤ 9 := h59 ip1 hip1
      let needPrevFan := (List.range p.nU).any fun j =>
        Nat.beq ((p.nU - 2 + j) % p.nU) 1 && !(subsL.getD j fullSub).fans.toList.all rangeIsFullPure
      let needPrevHat := (List.range p.nU).any fun j =>
        Nat.beq ((p.nU - 2 + j) % p.nU) 2 && !rangeIsFullPure (subsL.getD j fullSub).hat
      let needNextFan := (List.range p.nU).any fun j =>
        Nat.beq ((p.nU - 2 + j) % p.nU) (p.nU - 1) && !(subsL.getD j fullSub).fans.toList.all rangeIsFullPure
      let needNextHat := (List.range p.nU).any fun j =>
        Nat.beq ((p.nU - 2 + j) % p.nU) (p.nU - 1) && !rangeIsFullPure (subsL.getD j fullSub).hat
      let casesPrev : List (Option (Nat × Nat × Nat)) :=
        if needPrevFan then [some (6, 6, 6), some (7, 7, 7), some (8, 8, 8)]
        else if needPrevHat then [some (5, 5, 5), some (6, 6, 6), some (7, 7, 7), some (8, 9, 8)]
        else [none]
      let casesNext : List (Option (Nat × Nat × Nat)) :=
        if needNextFan then [some (6, 6, 6), some (7, 7, 7), some (8, 8, 8)]
        else if needNextHat then [some (5, 5, 5), some (6, 9, 6)]
        else [none]
      have hPrevFanDeg : needPrevFan = true → 6 ≤ Lm1 ∧ Lm1 ≤ 8 := by
        intro hnpf
        obtain ⟨j, hjMem, hjProp⟩ := List.any_eq_true.mp hnpf
        have hjLt : j < subsL.length := by rw [hsubsLen]; exact List.mem_range.mp hjMem
        rw [Bool.and_eq_true, Nat.beq_eq] at hjProp
        let sb := subsL[j]
        have hget : subsL.getD j fullSub = sb := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
        rw [hget, all_rangeIsFullPure_eq] at hjProp
        have hfaF : sb.fans.toList.all Range.isFull = false := by
          cases h : sb.fans.toList.all Range.isFull with
          | false => rfl
          | true => rw [h] at hjProp; cases hjProp.2
        obtain ⟨cSp, _, _, htSp, _, htFans, hcSp, _, _⟩ :=
          fitSubsListPure_mem_sat subsL 0 j sb rawC hfsAll hrawSat (List.getElem?_eq_getElem hjLt)
        simp only [Nat.zero_add] at htSp htFans
        rw [hjProp.1, hfaF] at htFans; simp only [Bool.false_eq_true, ite_false] at htFans
        by_cases hfg : (sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5) = true
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
              beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfg
          have hsymS : symSpoke d link false i ((p.nU - 2 + j) % p.nU) = .const Lm1 := by
            unfold symSpoke; dsimp only; rw [hjProp.1]; simp [Lm1, im1]
          have hev := testSymPure_eval (α := α) (symSpoke d link false i ((p.nU - 2 + j) % p.nU)) sb.sp hLm1_59 (by rw [hsymS])
          rw [htSp] at hev; dsimp only at hev
          have hrc := hev.symm.trans hcSp
          unfold Range.contains at hrc
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc; omega
        · rw [Bool.eq_false_iff.mpr hfg] at htFans; cases htFans
      have hNextFanDeg : needNextFan = true → 6 ≤ Lp1 ∧ Lp1 ≤ 8 := by
        intro hnnf
        obtain ⟨j, hjMem, hjProp⟩ := List.any_eq_true.mp hnnf
        have hjLt : j < subsL.length := by rw [hsubsLen]; exact List.mem_range.mp hjMem
        rw [Bool.and_eq_true, Nat.beq_eq] at hjProp
        let sb := subsL[j]
        have hget : subsL.getD j fullSub = sb := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
        rw [hget, all_rangeIsFullPure_eq] at hjProp
        have hfaF : sb.fans.toList.all Range.isFull = false := by
          cases h : sb.fans.toList.all Range.isFull with
          | false => rfl
          | true => rw [h] at hjProp; cases hjProp.2
        obtain ⟨cSp, _, _, htSp, _, htFans, hcSp, _, _⟩ :=
          fitSubsListPure_mem_sat subsL 0 j sb rawC hfsAll hrawSat (List.getElem?_eq_getElem hjLt)
        simp only [Nat.zero_add] at htSp htFans
        rw [hjProp.1, hfaF] at htFans; simp only [Bool.false_eq_true, ite_false] at htFans
        by_cases hfg : (sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5) = true
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
              beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfg
          have hsymS : symSpoke d link false i ((p.nU - 2 + j) % p.nU) = .const Lp1 := by
            unfold symSpoke; dsimp only; rw [hLi, hjProp.1]
            simp [Lp1, ip1, show p.nU - 1 ≠ 0 by omega, show p.nU - 1 ≠ 1 by omega]
          have hev := testSymPure_eval (α := α) (symSpoke d link false i ((p.nU - 2 + j) % p.nU)) sb.sp hLp1_59 (by rw [hsymS])
          rw [htSp] at hev; dsimp only at hev
          have hrc := hev.symm.trans hcSp
          unfold Range.contains at hrc
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc; omega
        · rw [Bool.eq_false_iff.mpr hfg] at htFans; cases htFans
      have hChoosePrev : ∃ cpOpt ∈ casesPrev,
          (match cpOpt with | none => True | some (loP, hiP, _) => loP ≤ Lm1 ∧ Lm1 ≤ hiP) ∧
          (∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
            (p.nU - 2 + j) % p.nU = 1 → sb.fans.toList.all Range.isFull = false →
            ∃ nf, cpOpt = some (nf + 5, nf + 5, nf + 5) ∧ Lm1 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3) ∧
          (∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
            (p.nU - 2 + j) % p.nU = 2 → sb.hat.isFull = false →
            ∃ loP hiP valP, cpOpt = some (loP, hiP, valP) ∧
              ((valP = 5 ∧ Lm1 = 5) ∨ (valP ≠ 5 ∧ Lm1 ≠ 5 ∧ npriv Lm1 - 1 = valP - 6 ∧ valP - 6 < 3))) := by
        by_cases hnpf : needPrevFan = true
        · have hdLm := hPrevFanDeg hnpf
          refine ⟨some (Lm1, Lm1, Lm1), ?_, ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ?_⟩
          · dsimp only [casesPrev]; simp only [hnpf, ite_true]
            rcases (show Lm1 = 6 ∨ Lm1 = 7 ∨ Lm1 = 8 by omega) with h | h | h <;> simp [h]
          · intro _ _ _ _ _; refine ⟨Lm1 - 5, ?_, by omega, by omega, by omega⟩
            rw [show (Lm1 - 5) + 5 = Lm1 by omega]
          · intro _ _ _ _ _
            refine ⟨Lm1, Lm1, Lm1, rfl, Or.inr ⟨by omega, by omega, ?_, by omega⟩⟩
            rcases (show Lm1 = 6 ∨ Lm1 = 7 ∨ Lm1 = 8 by omega) with h | h | h <;> (rw [h]; rfl)
        · have hnpfF : needPrevFan = false := Bool.eq_false_iff.mpr hnpf
          have hNoFan1 : ∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
              (p.nU - 2 + j) % p.nU = 1 → sb.fans.toList.all Range.isFull = false → False := by
            intro j sb hsb hs1 hfaF
            apply hnpf; apply List.any_eq_true.mpr
            have hjLt : j < subsL.length := Classical.byContradiction fun hc => by rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
            refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
            have hget : subsL.getD j fullSub = sb := by rw [List.getD_eq_getElem?_getD, hsb]; rfl
            rw [Bool.and_eq_true, Nat.beq_eq, hget, all_rangeIsFullPure_eq, hfaF]; exact ⟨hs1, rfl⟩
          by_cases hnph : needPrevHat = true
          · let cpW : Option (Nat × Nat × Nat) :=
              if Lm1 = 5 then some (5, 5, 5) else if Lm1 = 6 then some (6, 6, 6)
              else if Lm1 = 7 then some (7, 7, 7) else some (8, 9, 8)
            refine ⟨cpW, ?_, ?_, (fun j sb h1 h2 h3 => (hNoFan1 j sb h1 h2 h3).elim), ?_⟩
            · dsimp only [casesPrev, cpW]; simp only [hnpfF, Bool.false_eq_true, ite_false, hnph, ite_true]
              rcases (show Lm1 = 5 ∨ Lm1 = 6 ∨ Lm1 = 7 ∨ (Lm1 ≠ 5 ∧ Lm1 ≠ 6 ∧ Lm1 ≠ 7) by omega) with h | h | h | ⟨a, b, c⟩
              · simp [h]
              · simp [h]
              · simp [h]
              · simp [a, b, c]
            · dsimp only [cpW]
              rcases (show Lm1 = 5 ∨ Lm1 = 6 ∨ Lm1 = 7 ∨ Lm1 = 8 ∨ Lm1 = 9 by omega) with h | h | h | h | h <;> simp [h]
            · intro _ _ _ _ _; dsimp only [cpW]
              rcases (show Lm1 = 5 ∨ Lm1 = 6 ∨ Lm1 = 7 ∨ Lm1 = 8 ∨ Lm1 = 9 by omega) with h | h | h | h | h
              · rw [h]; exact ⟨5, 5, 5, rfl, Or.inl ⟨rfl, rfl⟩⟩
              · rw [h]; exact ⟨6, 6, 6, rfl, Or.inr ⟨by decide, by decide, rfl, by decide⟩⟩
              · rw [h]; exact ⟨7, 7, 7, rfl, Or.inr ⟨by decide, by decide, rfl, by decide⟩⟩
              · rw [h]; exact ⟨8, 9, 8, rfl, Or.inr ⟨by decide, by decide, rfl, by decide⟩⟩
              · rw [h]; exact ⟨8, 9, 8, rfl, Or.inr ⟨by decide, by decide, rfl, by decide⟩⟩
          · have hnphF : needPrevHat = false := Bool.eq_false_iff.mpr hnph
            refine ⟨none, by dsimp [casesPrev]; simp [hnpfF, hnphF], trivial,
              (fun j sb h1 h2 h3 => (hNoFan1 j sb h1 h2 h3).elim), ?_⟩
            intro j sb hsb hs2 hhfF
            exfalso; apply hnph; apply List.any_eq_true.mpr
            have hjLt : j < subsL.length := Classical.byContradiction fun hc => by rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
            refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
            have hget : subsL.getD j fullSub = sb := by rw [List.getD_eq_getElem?_getD, hsb]; rfl
            rw [Bool.and_eq_true, Nat.beq_eq, hget, rangeIsFullPure_eq, hhfF]; exact ⟨hs2, rfl⟩
      have hChooseNext : ∃ cnOpt ∈ casesNext,
          (match cnOpt with | none => True | some (loN, hiN, _) => loN ≤ Lp1 ∧ Lp1 ≤ hiN) ∧
          (∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
            (p.nU - 2 + j) % p.nU = p.nU - 1 → sb.fans.toList.all Range.isFull = false →
            ∃ nf, cnOpt = some (nf + 5, nf + 5, nf + 5) ∧ Lp1 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3) ∧
          (∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
            (p.nU - 2 + j) % p.nU = p.nU - 1 → sb.hat.isFull = false →
            ∃ loN hiN valN, cnOpt = some (loN, hiN, valN) ∧
              ((valN = 5 ∧ Lp1 = 5) ∨ (valN ≠ 5 ∧ Lp1 ≠ 5))) := by
        by_cases hnnf : needNextFan = true
        · have hdLp := hNextFanDeg hnnf
          refine ⟨some (Lp1, Lp1, Lp1), ?_, ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ?_⟩
          · dsimp only [casesNext]; simp only [hnnf, ite_true]
            rcases (show Lp1 = 6 ∨ Lp1 = 7 ∨ Lp1 = 8 by omega) with h | h | h <;> simp [h]
          · intro _ _ _ _ _; refine ⟨Lp1 - 5, ?_, by omega, by omega, by omega⟩
            rw [show (Lp1 - 5) + 5 = Lp1 by omega]
          · intro _ _ _ _ _; exact ⟨Lp1, Lp1, Lp1, rfl, Or.inr ⟨by omega, by omega⟩⟩
        · have hnnfF : needNextFan = false := Bool.eq_false_iff.mpr hnnf
          have hNoFanN : ∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
              (p.nU - 2 + j) % p.nU = p.nU - 1 → sb.fans.toList.all Range.isFull = false → False := by
            intro j sb hsb hsL1 hfaF
            apply hnnf; apply List.any_eq_true.mpr
            have hjLt : j < subsL.length := Classical.byContradiction fun hc => by rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
            refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
            have hget : subsL.getD j fullSub = sb := by rw [List.getD_eq_getElem?_getD, hsb]; rfl
            rw [Bool.and_eq_true, Nat.beq_eq, hget, all_rangeIsFullPure_eq, hfaF]; exact ⟨hsL1, rfl⟩
          by_cases hnnh : needNextHat = true
          · let cnW : Option (Nat × Nat × Nat) := if Lp1 = 5 then some (5, 5, 5) else some (6, 9, 6)
            refine ⟨cnW, ?_, ?_, (fun j sb h1 h2 h3 => (hNoFanN j sb h1 h2 h3).elim), ?_⟩
            · dsimp only [casesNext, cnW]; simp only [hnnfF, Bool.false_eq_true, ite_false, hnnh, ite_true]
              by_cases h5 : Lp1 = 5 <;> simp [h5]
            · dsimp only [cnW]; by_cases h5 : Lp1 = 5 <;> simp [h5] <;> omega
            · intro _ _ _ _ _; dsimp only [cnW]
              by_cases h5 : Lp1 = 5
              · rw [if_pos h5]; exact ⟨5, 5, 5, rfl, Or.inl ⟨rfl, h5⟩⟩
              · rw [if_neg h5]; exact ⟨6, 9, 6, rfl, Or.inr ⟨by decide, h5⟩⟩
          · have hnnhF : needNextHat = false := Bool.eq_false_iff.mpr hnnh
            refine ⟨none, by dsimp [casesNext]; simp [hnnfF, hnnhF], trivial,
              (fun j sb h1 h2 h3 => (hNoFanN j sb h1 h2 h3).elim), ?_⟩
            intro j sb hsb hsL1 hhfF
            exfalso; apply hnnh; apply List.any_eq_true.mpr
            have hjLt : j < subsL.length := Classical.byContradiction fun hc => by rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
            refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
            have hget : subsL.getD j fullSub = sb := by rw [List.getD_eq_getElem?_getD, hsb]; rfl
            rw [Bool.and_eq_true, Nat.beq_eq, hget, rangeIsFullPure_eq, hhfF]; exact ⟨hsL1, rfl⟩
      obtain ⟨cpOpt, hcpMem, hcpSat, hcpFan, hcpHat⟩ := hChoosePrev
      obtain ⟨cnOpt, hcnMem, hcnSat, hcnFan, hcnHat⟩ := hChooseNext
      let initC : List CondIv :=
        let c0 := [(0, p.nU, p.nU)]
        let c1 := match cpOpt with | none => c0 | some (loP, hiP, _) => ((0 + d - 1) % d, loP, hiP) :: c0
        match cnOpt with | none => c1 | some (loN, hiN, _) => ((0 + 1) % d, loN, hiN) :: c1
      have hinitSat : evalCondIv (valAtR2 d link i α) initC = true := by
        dsimp only [initC]
        have hv0 : valAtR2 d link i α 0 = p.nU := by
          rw [valAtR2_lt_5d (by omega), shiftVal_spoke hd0, Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_spoke hlen hi, hLi]
        have hvm1 : valAtR2 d link i α ((0 + d - 1) % d) = Lm1 := by
          rw [valAtR2_lt_5d (by omega), shiftVal_spoke h0d, hmod.1, valAt_spoke hlen him1]
        have hvp1 : valAtR2 d link i α ((0 + 1) % d) = Lp1 := by
          rw [valAtR2_lt_5d (by omega), shiftVal_spoke h01, hmod.2.2.1, valAt_spoke hlen hip1]
        have h0ok : evalCondIv (valAtR2 d link i α) [(0, p.nU, p.nU)] = true := by
          simp [evalCondIv, hv0, Nat.ble_eq.mpr (Nat.le_refl _)]
        have h1ok : evalCondIv (valAtR2 d link i α)
            (match cpOpt with | none => [(0, p.nU, p.nU)] | some (loP, hiP, _) => ((0 + d - 1) % d, loP, hiP) :: [(0, p.nU, p.nU)]) = true := by
          cases cpOpt with
          | none => exact h0ok
          | some t =>
            rcases t with ⟨loP, hiP, _⟩
            simp only [evalCondIv, hvm1, Nat.ble_eq.mpr hcpSat.1, Nat.ble_eq.mpr hcpSat.2, Bool.and_self, ite_true]
            exact h0ok
        cases cnOpt with
        | none => exact h1ok
        | some t =>
          rcases t with ⟨loN, hiN, _⟩
          simp only [evalCondIv, hvp1, Nat.ble_eq.mpr hcnSat.1, Nat.ble_eq.mpr hcnSat.2, Bool.and_self, ite_true]
          exact h1ok
      obtain ⟨csOut, hbrEq, hcsSat⟩ := compileInSubsSigned_pos_sound hd5 hlen h59 hα hi hL5 hL8 hLi
        cpOpt cnOpt subsL hcpFan hcpHat hcnFan hcnHat subsL 0 initC
        (fun k sb hk => by simpa using hk) (by rw [hfsAll]; exact hrawSat) hinitSat
      have hbrEq' : compileInBranchSigned d 0 p.nU subsL cpOpt cnOpt true = some csOut := by
        unfold compileInBranchSigned; dsimp only [initC] at hbrEq; cases cpOpt <;> cases cnOpt <;> exact hbrEq
      have hbrsTrue : evalBrs (valAtR2 d link i α)
          (casesPrev.flatMap fun cp => casesNext.filterMap fun cn =>
            compileInBranchSigned d 0 p.nU subsL cp cn true) = true :=
        evalBrs_flatMap_true hcpMem (evalBrs_filterMap_true hcnMem hbrEq' hcsSat)
      generalize hbrsDef : (casesPrev.flatMap fun cp => casesNext.filterMap fun cn =>
        compileInBranchSigned d 0 p.nU subsL cp cn true) = brs at hbrsTrue ⊢
      cases brs with
      | nil => cases hbrsTrue
      | cons b0 bs =>
        refine ⟨b0 :: bs, ?_, hwEq, hbrsTrue⟩
        simp only [ite_true]
        have hguardIn' : (!isPosWeight p.weight || !Nat.beq p.nU p.nU || !Nat.beq p.nV 0 || !Nat.ble p.nU 8 ||
            !Nat.beq p.subsU.size p.nU || Nat.beq (absIntToNat p.weight) 0) = false := hguardIn
        rw [hguardIn']; rfl
  · rw [Bool.eq_false_iff.mpr hLU] at hfit; cases hfit

/-! ### Converse Negative Incoming Compilation Soundness (`allowR2 = false`) -/

private theorem compileInFansSigned_neg_lt {d L sj : Nat} (hd5 : 5 ≤ d)
    (cpOpt cnOpt : Option (Nat × Nat × Nat)) :
    ∀ (rfs : List Range) (fi : Nat) (accF res : List CondIv),
      (∀ c ∈ accF, c.1 < 5 * d) →
      compileInFansSigned d 0 L cpOpt cnOpt false sj rfs fi accF = some res →
      ∀ c ∈ res, c.1 < 5 * d
  | [], _, accF, res, hacc, h => by simp only [compileInFansSigned, Option.some.injEq] at h; subst h; exact hacc
  | rf :: rest, fi, accF, res, hacc, h => by
      have hd0 : 0 < d := by omega
      have hadd : ∀ {k : Nat}, k < 5 * d → ∀ c ∈ addRangeCond k rf accF, c.1 < 5 * d := by
        intro k hk c hc; unfold addRangeCond at hc
        split at hc
        · exact hacc c hc
        · rcases List.mem_cons.mp hc with rfl | hr
          · exact hk
          · exact hacc c hr
      unfold compileInFansSigned at h
      dsimp only at h
      by_cases hf : rangeIsFullPure rf = true
      · simp only [hf, ite_true] at h
        exact compileInFansSigned_neg_lt hd5 cpOpt cnOpt rest (fi + 1) accF res hacc h
      · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ite_false] at h
        by_cases h0 : Nat.beq sj 0 = true
        · simp only [h0, ite_true] at h
          split at h
          · exact compileInFansSigned_neg_lt hd5 cpOpt cnOpt rest (fi + 1) _ res
              (hadd (by have := Nat.mod_lt (0 + 3 + fi) hd0; omega)) h
          · cases h
        · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ite_false] at h
          by_cases h1 : Nat.beq sj 1 = true
          · simp only [h1, ite_true] at h
            cases cpOpt with
            | none => cases h
            | some t =>
              rcases t with ⟨loP, hiP, valP⟩
              by_cases hc : (Nat.beq loP hiP && Nat.ble 6 valP && Nat.ble valP 8 && Nat.blt fi (valP - 5)) = true
              · simp only [hc, ite_true] at h
                simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
                have htgt : (if Nat.beq fi 0 = true then d + (0 + d - 2) % d else 2 * d + 3 * ((0 + d - 1) % d) + (fi - 1)) < 5 * d := by
                  have := Nat.mod_lt (0 + d - 2) hd0; have := Nat.mod_lt (0 + d - 1) hd0
                  split <;> omega
                exact compileInFansSigned_neg_lt hd5 (some (loP, hiP, valP)) cnOpt rest (fi + 1) _ res (hadd htgt) h
              · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false] at h; cases h
          · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ite_false] at h
            by_cases h2 : Nat.beq sj (L - 1) = true
            · simp only [h2, ite_true] at h
              cases cnOpt with
              | none => cases h
              | some t =>
                rcases t with ⟨loN, hiN, valN⟩
                by_cases hc : (Nat.beq loN hiN && Nat.ble 6 valN && Nat.ble valN 8 && Nat.blt fi (valN - 5)) = true
                · simp only [hc, ite_true] at h
                  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
                  have htgt : (if Nat.blt (fi + 1) (valN - 5) = true then 2 * d + 3 * ((0 + 1) % d) + (fi + 1) else d + (0 + 1) % d) < 5 * d := by
                    have h01 := Nat.mod_lt (0 + 1) hd0
                    by_cases hlt : Nat.blt (fi + 1) (valN - 5) = true
                    · simp only [hlt, ite_true]; have := Nat.blt_eq.mp hlt; omega
                    · simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ite_false]; omega
                  exact compileInFansSigned_neg_lt hd5 cpOpt (some (loN, hiN, valN)) rest (fi + 1) _ res (hadd htgt) h
                · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false] at h; cases h
            · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ite_false] at h; cases h

private theorem normCondIv_lt {d : Nat} {raw cs : List CondIv}
    (hlt : ∀ c ∈ raw, c.1 < 5 * d) (h : normCondIv raw = some cs) :
    ∀ c ∈ cs, c.1 < 5 * d := by
  have hmerge : ∀ (cur : CondIv) (rest out : List CondIv),
      cur.1 < 5 * d → (∀ c ∈ rest, c.1 < 5 * d) →
      mergeCondIvAux cur rest = some out → ∀ c ∈ out, c.1 < 5 * d := by
    intro cur rest
    induction rest generalizing cur with
    | nil =>
      intro out hcur _ hm
      rcases cur with ⟨k1, lo1, hi1⟩
      unfold mergeCondIvAux at hm
      dsimp only at hm
      by_cases hle : Nat.ble lo1 hi1 = true
      · simp only [hle, ite_true, Option.some.injEq] at hm; subst hm
        intro c hc; rcases List.mem_singleton.mp hc with rfl; exact hcur
      · simp only [Bool.eq_false_iff.mpr hle, Bool.false_eq_true, ite_false] at hm; cases hm
    | cons c2 rest ih =>
      intro out hcur hrest hm
      rcases cur with ⟨k1, lo1, hi1⟩
      rcases c2 with ⟨k2, lo2, hi2⟩
      unfold mergeCondIvAux at hm
      by_cases hk : Nat.beq k1 k2 = true
      · simp only [hk, ite_true] at hm
        by_cases hlt : Nat.blt (if Nat.ble hi1 hi2 = true then hi1 else hi2) (if Nat.ble lo1 lo2 = true then lo2 else lo1) = true
        · simp only [hlt, ite_true] at hm; cases hm
        · simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ite_false] at hm
          exact ih (k1, if Nat.ble lo1 lo2 = true then lo2 else lo1, if Nat.ble hi1 hi2 = true then hi1 else hi2)
            out hcur (fun c hc => hrest c (List.mem_cons_of_mem _ hc)) hm
      · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ite_false] at hm
        by_cases hlt : Nat.blt hi1 lo1 = true
        · simp only [hlt, ite_true] at hm; cases hm
        · simp only [Bool.eq_false_iff.mpr hlt, Bool.false_eq_true, ite_false] at hm
          cases hrec : mergeCondIvAux (k2, lo2, hi2) rest with
          | none => rw [hrec] at hm; cases hm
          | some r =>
            rw [hrec] at hm; simp only [Option.some.injEq] at hm; subst hm
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hcr
            · exact hcur
            · exact ih _ r (hrest _ List.mem_cons_self) (fun x hx => hrest x (List.mem_cons_of_mem _ hx)) hrec c hcr
  unfold normCondIv at h
  have hsortLt : ∀ c ∈ sortCondIv raw, c.1 < 5 * d := fun c hc => hlt c (mem_sortCondIv.mp hc)
  cases hs : sortCondIv raw with
  | nil => rw [hs] at h; simp only [Option.some.injEq] at h; subst h; intro _ hm; cases hm
  | cons c0 rest =>
    rw [hs] at h
    exact hmerge c0 rest cs (hsortLt c0 (hs ▸ List.mem_cons_self))
      (fun c hc => hsortLt c (hs ▸ List.mem_cons_of_mem _ hc)) h

private theorem compileInSubsSigned_neg_lt {d L : Nat} (hd5 : 5 ≤ d) (hL1 : 1 ≤ L) (hL8 : L ≤ 8)
    (cpOpt cnOpt : Option (Nat × Nat × Nat))
    (hcpVal : ∀ loP hiP valP, cpOpt = some (loP, hiP, valP) → valP ≤ 8) :
    ∀ (sbs : List Sub) (j : Nat) (acc cs : List CondIv),
      (∀ c ∈ acc, c.1 < 5 * d) →
      compileInSubsSigned d 0 L cpOpt cnOpt false sbs j acc = some cs →
      ∀ c ∈ cs, c.1 < 5 * d
  | [], _, acc, cs, hacc, h => normCondIv_lt hacc h
  | sb :: rest, j, acc, cs, hacc, h => by
      have hd0 : 0 < d := by omega
      have hadd : ∀ {ac : List CondIv} {k : Nat} {r : Range},
          (∀ c ∈ ac, c.1 < 5 * d) → k < 5 * d → ∀ c ∈ addRangeCond k r ac, c.1 < 5 * d := by
        intro ac k r hac hk c hc; unfold addRangeCond at hc
        split at hc
        · exact hac c hc
        · rcases List.mem_cons.mp hc with rfl | hr
          · exact hk
          · exact hac c hr
      unfold compileInSubsSigned at h; dsimp only at h
      have hspLt : ∀ acc1,
          (if rangeIsFullPure sb.sp then some acc
           else if Nat.beq ((L - 2 + j) % L) 0 then
             if Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) && Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi then some acc else none
           else if Nat.beq ((L - 2 + j) % L) 1 then some (addRangeCond ((0 + d - 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) (L - 1) then some (addRangeCond ((0 + 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) 2 then some (addRangeCond (d + (0 + d - 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) (L - 2) then some (addRangeCond (d + 0) sb.sp acc)
           else some (addRangeCond (2 * d + 3 * 0 + ((L - 2 + j) % L - 3)) sb.sp acc)) = some acc1 →
          ∀ c ∈ acc1, c.1 < 5 * d := by
        intro acc1 hs
        have h0d := Nat.mod_lt (0 + d - 1) hd0
        have h01 := Nat.mod_lt (0 + 1) hd0
        have hsjLt : (L - 2 + j) % L ≤ 8 := by
          have hlt := Nat.mod_lt (L - 2 + j) (show 0 < L by omega)
          omega
        by_cases c1 : rangeIsFullPure sb.sp = true
        · simp only [c1, ite_true, Option.some.injEq] at hs; subst hs; exact hacc
        · simp only [Bool.eq_false_iff.mpr c1, Bool.false_eq_true, ite_false] at hs
          by_cases c2 : Nat.beq ((L - 2 + j) % L) 0 = true
          · simp only [c2, ite_true] at hs
            by_cases c2b : (Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) && Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi) = true
            · simp only [c2b, ite_true, Option.some.injEq] at hs; subst hs; exact hacc
            · simp only [Bool.eq_false_iff.mpr c2b, Bool.false_eq_true, ite_false] at hs; cases hs
          · simp only [Bool.eq_false_iff.mpr c2, Bool.false_eq_true, ite_false] at hs
            by_cases c3 : Nat.beq ((L - 2 + j) % L) 1 = true
            · simp only [c3, ite_true, Option.some.injEq] at hs; subst hs; exact hadd hacc (by omega)
            · simp only [Bool.eq_false_iff.mpr c3, Bool.false_eq_true, ite_false] at hs
              by_cases c4 : Nat.beq ((L - 2 + j) % L) (L - 1) = true
              · simp only [c4, ite_true, Option.some.injEq] at hs; subst hs; exact hadd hacc (by omega)
              · simp only [Bool.eq_false_iff.mpr c4, Bool.false_eq_true, ite_false] at hs
                by_cases c5 : Nat.beq ((L - 2 + j) % L) 2 = true
                · simp only [c5, ite_true, Option.some.injEq] at hs; subst hs; exact hadd hacc (by omega)
                · simp only [Bool.eq_false_iff.mpr c5, Bool.false_eq_true, ite_false] at hs
                  by_cases c6 : Nat.beq ((L - 2 + j) % L) (L - 2) = true
                  · simp only [c6, ite_true, Option.some.injEq] at hs; subst hs; exact hadd hacc (by omega)
                  · simp only [Bool.eq_false_iff.mpr c6, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
                    subst hs; exact hadd hacc (by omega)
      have hhatLt : ∀ acc1 acc2, (∀ c ∈ acc1, c.1 < 5 * d) →
          (if rangeIsFullPure sb.hat then some acc1
           else if Nat.beq ((L - 2 + j) % L) 0 then some (addRangeCond ((0 + 2) % d) sb.hat acc1)
           else if Nat.beq ((L - 2 + j) % L) 1 then some (addRangeCond ((0 + d - 2) % d) sb.hat acc1)
           else if Nat.beq ((L - 2 + j) % L) (L - 1) then
             match cnOpt with
             | none => none
             | some (_, _, valN) =>
                 some (addRangeCond (if Nat.beq valN 5 then d + (0 + 1) % d else 2 * d + 3 * ((0 + 1) % d)) sb.hat acc1)
           else if Nat.beq ((L - 2 + j) % L) 2 then
             match cpOpt with
             | none => none
             | some (_, _, valP) =>
                 some (addRangeCond (if Nat.beq valP 5 then d + (0 + d - 2) % d else 2 * d + 3 * ((0 + d - 1) % d) + (valP - 6)) sb.hat acc1)
           else if false then some (addRangeCond (5 * d + 10 * 0 + (L - 2 + j) % L) sb.hat acc1)
           else none) = some acc2 →
          ∀ c ∈ acc2, c.1 < 5 * d := by
        intro acc1 acc2 ha1 hh
        have h02 := Nat.mod_lt (0 + 2) hd0
        have h0d2 := Nat.mod_lt (0 + d - 2) hd0
        have h01 := Nat.mod_lt (0 + 1) hd0
        have h0d1 := Nat.mod_lt (0 + d - 1) hd0
        by_cases c1 : rangeIsFullPure sb.hat = true
        · simp only [c1, ite_true, Option.some.injEq] at hh; subst hh; exact ha1
        · simp only [Bool.eq_false_iff.mpr c1, Bool.false_eq_true, ite_false] at hh
          by_cases c2 : Nat.beq ((L - 2 + j) % L) 0 = true
          · simp only [c2, ite_true, Option.some.injEq] at hh; subst hh; exact hadd ha1 (by omega)
          · simp only [Bool.eq_false_iff.mpr c2, Bool.false_eq_true, ite_false] at hh
            by_cases c3 : Nat.beq ((L - 2 + j) % L) 1 = true
            · simp only [c3, ite_true, Option.some.injEq] at hh; subst hh; exact hadd ha1 (by omega)
            · simp only [Bool.eq_false_iff.mpr c3, Bool.false_eq_true, ite_false] at hh
              by_cases c4 : Nat.beq ((L - 2 + j) % L) (L - 1) = true
              · simp only [c4, ite_true] at hh
                cases cnOpt with
                | none => cases hh
                | some t =>
                  rcases t with ⟨_, _, valN⟩; simp only [Option.some.injEq] at hh; subst hh
                  exact hadd ha1 (by split <;> omega)
              · simp only [Bool.eq_false_iff.mpr c4, Bool.false_eq_true, ite_false] at hh
                by_cases c5 : Nat.beq ((L - 2 + j) % L) 2 = true
                · simp only [c5, ite_true] at hh
                  cases hcp : cpOpt with
                  | none => rw [hcp] at hh; cases hh
                  | some t =>
                    rcases t with ⟨loP, hiP, valP⟩
                    have hv8 : valP ≤ 8 := hcpVal loP hiP valP hcp
                    rw [hcp] at hh; simp only [Option.some.injEq] at hh; subst hh
                    exact hadd ha1 (by split <;> omega)
                · simp only [Bool.eq_false_iff.mpr c5, Bool.false_eq_true, ite_false] at hh; cases hh
      split at h
      · cases h
      · rename_i acc1 h1
        split at h
        · cases h
        · rename_i acc2 h2
          have ha2 := hhatLt acc1 acc2 (hspLt acc1 h1) h2
          by_cases hf : sb.fans.toList.all rangeIsFullPure = true
          · simp only [hf, ite_true] at h
            exact compileInSubsSigned_neg_lt hd5 hL1 hL8 cpOpt cnOpt hcpVal rest (j + 1) acc2 cs ha2 h
          · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ite_false] at h
            split at h
            · cases h
            · cases hcf : compileInFansSigned d 0 L cpOpt cnOpt false ((L - 2 + j) % L) sb.fans.toList 0 acc2 with
              | none => rw [hcf] at h; cases h
              | some acc3 =>
                rw [hcf] at h
                exact compileInSubsSigned_neg_lt hd5 hL1 hL8 cpOpt cnOpt hcpVal rest (j + 1) acc3 cs
                  (compileInFansSigned_neg_lt hd5 cpOpt cnOpt _ 0 acc2 acc3 ha2 hcf) h

theorem compileInAtDegSigned_neg_lt {d L : Nat} (hd5 : 5 ≤ d) (hL1 : 1 ≤ L) (p : Part3B) {r : InRule}
    (h : compileInAtDegSigned d 0 L false p = some r) :
    ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d := by
  unfold compileInAtDegSigned at h; dsimp only at h
  by_cases hbad : (!isNegWeight p.weight || !Nat.beq p.nU L || !Nat.beq p.nV 0 || !Nat.ble p.nU 8 ||
      !Nat.beq p.subsU.size p.nU || Nat.beq (absIntToNat p.weight) 0) = true
  · simp [hbad] at h
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ite_false] at h
    have hnUL : p.nU = L := by
      cases hb : Nat.beq p.nU L
      · exfalso; apply hbad; simp [hb]
      · exact Nat.eq_of_beq_eq_true hb
    have hL8 : p.nU ≤ 8 := by
      cases hb : Nat.ble p.nU 8
      · exfalso; apply hbad; simp [hb]
      · exact Nat.ble_eq.mp hb
    generalize hbrs : (List.flatMap (fun cp => List.filterMap (fun cn =>
      compileInBranchSigned d 0 p.nU p.subsU.toList cp cn false) _) _) = brs at h
    cases brs with
    | nil => cases h
    | cons b0 bs =>
      simp only [Option.some.injEq] at h
      subst h; dsimp only
      intro cs hcs
      rw [← hbrs, List.mem_flatMap] at hcs
      obtain ⟨cp, hcpMem, hfm⟩ := hcs
      rw [List.mem_filterMap] at hfm
      obtain ⟨cn, _, hbr⟩ := hfm
      have hcpVal : ∀ loP hiP valP, cp = some (loP, hiP, valP) → valP ≤ 8 := by
        intro loP hiP valP heq
        split at hcpMem
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcpMem
          rcases hcpMem with h1 | h1 | h1 <;> (rw [heq] at h1; injection h1 with h'; injection h' with _ h''; injection h'' with _ h'''; omega)
        · split at hcpMem
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcpMem
            rcases hcpMem with h1 | h1 | h1 | h1 <;> (rw [heq] at h1; injection h1 with h'; injection h' with _ h''; injection h'' with _ h'''; omega)
          · simp only [List.mem_singleton] at hcpMem; rw [heq] at hcpMem; cases hcpMem
      have hinitLt : ∀ c ∈ (match cn with
          | none => match cp with | none => [(0, p.nU, p.nU)] | some (loP, hiP, _) => ((0 + d - 1) % d, loP, hiP) :: [(0, p.nU, p.nU)]
          | some (loN, hiN, _) => ((0 + 1) % d, loN, hiN) ::
              match cp with | none => [(0, p.nU, p.nU)] | some (loP, hiP, _) => ((0 + d - 1) % d, loP, hiP) :: [(0, p.nU, p.nU)]),
          c.1 < 5 * d := by
        have hd0 : 0 < d := by omega
        have h0d := Nat.mod_lt (0 + d - 1) hd0
        have h01 := Nat.mod_lt (0 + 1) hd0
        cases cn <;> cases cp <;> (intro c hc; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl | rfl | rfl <;> omega)
      exact compileInSubsSigned_neg_lt hd5 (by omega) hL8 cp cn hcpVal p.subsU.toList 0 _ cs hinitLt hbr

private theorem compileInFansSigned_neg_sound {d i L sj nf : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hLi : link.getD i 0 = L)
    (cpOpt cnOpt : Option (Nat × Nat × Nat))
    (hcpSat : ∀ loP hiP valP, cpOpt = some (loP, hiP, valP) → loP ≤ link.getD ((i + d - 1) % d) 0 ∧ link.getD ((i + d - 1) % d) 0 ≤ hiP ∧ (loP = hiP → valP = loP))
    (hcnSat : ∀ loN hiN valN, cnOpt = some (loN, hiN, valN) → loN ≤ link.getD ((i + 1) % d) 0 ∧ link.getD ((i + 1) % d) 0 ≤ hiN ∧ (loN = hiN → valN = loN)) :
    ∀ (rfs : List Range) (fi : Nat) (accF res : List CondIv),
      compileInFansSigned d 0 L cpOpt cnOpt false sj rfs fi accF = some res →
      evalCondIv (shiftVal d i (valAt d link α)) res = true →
      evalCondIv (shiftVal d i (valAt d link α)) accF = true ∧
      (match fitFansListPure d link false i sj nf rfs fi with
       | some cs => condsSatPureLocal α cs | none => false) = true := by
  have hd0 : 0 < d := by omega
  have hmod := mod_shift0_identities hd5 hi
  have hvB := shiftVal_bounds (d := d) (i := i) (valAt_bounds hlen h59 hα)
  have h0d : (0 + d - 1) % d < d := Nat.mod_lt _ hd0
  have h0d2 : (0 + d - 2) % d < d := Nat.mod_lt _ hd0
  have h01 : (0 + 1) % d < d := Nat.mod_lt _ hd0
  have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
  have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
  have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
  intro rfs
  induction rfs with
  | nil =>
    intro fi accF res h hev
    simp only [compileInFansSigned, Option.some.injEq] at h; subst h
    exact ⟨hev, rfl⟩
  | cons rf rest ih =>
    intro fi accF res h hev
    unfold compileInFansSigned at h; dsimp only at h
    unfold fitFansListPure
    by_cases hrff : rangeIsFullPure rf = true
    · simp only [hrff, ite_true] at h
      obtain ⟨hacc, hrest⟩ := ih (fi + 1) accF res h hev
      refine ⟨hacc, ?_⟩
      have hrfFull : rf.isFull = true := (rangeIsFullPure_eq rf).symm.trans hrff
      simp only [testSymPure, hrfFull, ite_true]
      cases hff : fitFansListPure d link false i sj nf rest (fi + 1) <;> rw [hff] at hrest
      · cases hrest
      · simpa [condsSatPureLocal_append, condsSatPureLocal] using hrest
    · simp only [Bool.eq_false_iff.mpr hrff, Bool.false_eq_true, ite_false] at h
      by_cases hs0 : Nat.beq sj 0 = true
      · have hs0Eq : sj = 0 := Nat.eq_of_beq_eq_true hs0
        subst hs0Eq
        simp only [hs0, ite_true] at h
        by_cases hcond : (Nat.ble 6 d && Nat.ble d 8 && Nat.blt fi (d - 5)) = true
        · simp only [hcond, ite_true] at h
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
          obtain ⟨⟨hd6, hd8⟩, hfiD⟩ := hcond
          obtain ⟨hacc1, hrest⟩ := ih (fi + 1) _ res h hev
          rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at hacc1
          refine ⟨hacc1.2, ?_⟩
          let u0 := (0 + 3 + fi) % d
          have hu0 : u0 < d := Nat.mod_lt _ hd0
          let u := (i + 3 + fi) % d
          have hu : u < d := Nat.mod_lt _ hd0
          have hvalEq : shiftVal d i (valAt d link α) u0 = link.getD u 0 := by
            rw [shiftVal_spoke hu0, hmod.2.2.2.2 fi, valAt_spoke hlen hu]
          have hrc : rf.contains (link.getD u 0) = true := hvalEq ▸ hacc1.1
          have hsym : symFan d link false i 0 nf fi = .const (link.getD u 0) := by
            unfold symFan; simp [hd6, hd8, hfiD, u]
          have hts := testSymPure_eval (α := α) (symFan d link false i 0 nf fi) rf (h59 u hu) (by rw [hsym])
          rw [hrc] at hts
          cases h1 : testSymPure (symFan d link false i 0 nf fi) rf <;> rw [h1] at hts
          · cases hts
          · cases h2 : fitFansListPure d link false i 0 nf rest (fi + 1) <;> rw [h2] at hrest
            · cases hrest
            · simp [condsSatPureLocal_append, hts, hrest]
        · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ite_false] at h; cases h
      · simp only [Bool.eq_false_iff.mpr hs0, Bool.false_eq_true, ite_false] at h
        have hs0Ne : sj ≠ 0 := fun hc => hs0 (Nat.beq_eq.mpr hc)
        by_cases hs1 : Nat.beq sj 1 = true
        · have hs1Eq : sj = 1 := Nat.eq_of_beq_eq_true hs1
          subst hs1Eq
          simp only [hs1, ite_true] at h
          cases hcp : cpOpt with
          | none => rw [hcp] at h; cases h
          | some t =>
            rcases t with ⟨loP, hiP, valP⟩
            rw [hcp] at h; dsimp only at h
            by_cases hcond : (Nat.beq loP hiP && Nat.ble 6 valP && Nat.ble valP 8 && Nat.blt fi (valP - 5)) = true
            · simp only [hcond, ite_true] at h
              simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hcond
              obtain ⟨⟨⟨hlh, hv6⟩, hv8⟩, hfiV⟩ := hcond
              obtain ⟨hloL, hhiL, hvalEqL⟩ := hcpSat loP hiP valP hcp
              have hLm1 : link.getD ((i + d - 1) % d) 0 = valP := by have := hvalEqL hlh; omega
              obtain ⟨hacc1, hrest⟩ := ih (fi + 1) _ res (by rwa [← hcp] at h) hev
              rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at hacc1
              refine ⟨hacc1.2, ?_⟩
              by_cases hfi0 : fi = 0
              · subst hfi0
                have htgt := hacc1.1
                simp only [Nat.beq_refl, ite_true] at htgt
                rw [shiftVal_hat hd0 hi h0d2, hmod.2.1, valAt_hat him2] at htgt
                have hsym : symFan d link false i 1 nf 0 = .var (100 + (i + d - 2) % d) := by
                  unfold symFan; dsimp only; rw [hLm1]; simp [hv6, hv8, show 0 < valP - 5 by omega]
                have hts := testSymPure_eval (α := α) (symFan d link false i 1 nf 0) rf (hα _) (by rw [hsym])
                rw [htgt] at hts
                cases h1 : testSymPure (symFan d link false i 1 nf 0) rf <;> rw [h1] at hts
                · cases hts
                · cases h2 : fitFansListPure d link false i 1 nf rest 1 <;> rw [h2] at hrest
                  · cases hrest
                  · simp [condsSatPureLocal_append, hts, hrest]
              · have htgt := hacc1.1
                simp only [nat_beq_false hfi0, Bool.false_eq_true, ite_false] at htgt
                have hfiSub : fi - 1 < 3 := by omega
                rw [shiftVal_fan hd0 hi h0d hfiSub, hmod.1, valAt_fan him1 hfiSub] at htgt
                have hsym : symFan d link false i 1 nf fi = .var (200 + 3 * ((i + d - 1) % d) + (fi - 1)) := by
                  unfold symFan; dsimp only; rw [hLm1]; simp [hv6, hv8, hfiV, hfi0]
                have hts := testSymPure_eval (α := α) (symFan d link false i 1 nf fi) rf (hα _) (by rw [hsym])
                rw [htgt] at hts
                cases h1 : testSymPure (symFan d link false i 1 nf fi) rf <;> rw [h1] at hts
                · cases hts
                · cases h2 : fitFansListPure d link false i 1 nf rest (fi + 1) <;> rw [h2] at hrest
                  · cases hrest
                  · simp [condsSatPureLocal_append, hts, hrest]
            · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ite_false] at h; cases h
        · simp only [Bool.eq_false_iff.mpr hs1, Bool.false_eq_true, ite_false] at h
          have hs1Ne : sj ≠ 1 := fun hc => hs1 (Nat.beq_eq.mpr hc)
          by_cases hsL1 : Nat.beq sj (L - 1) = true
          · have hsL1Eq : sj = L - 1 := Nat.eq_of_beq_eq_true hsL1
            subst hsL1Eq
            simp only [hsL1, ite_true] at h
            cases hcn : cnOpt with
            | none => rw [hcn] at h; cases h
            | some t =>
              rcases t with ⟨loN, hiN, valN⟩
              rw [hcn] at h; dsimp only at h
              by_cases hcond : (Nat.beq loN hiN && Nat.ble 6 valN && Nat.ble valN 8 && Nat.blt fi (valN - 5)) = true
              · simp only [hcond, ite_true] at h
                simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hcond
                obtain ⟨⟨⟨hlh, hv6⟩, hv8⟩, hfiV⟩ := hcond
                obtain ⟨hloL, hhiL, hvalEqL⟩ := hcnSat loN hiN valN hcn
                have hLp1 : link.getD ((i + 1) % d) 0 = valN := by have := hvalEqL hlh; omega
                obtain ⟨hacc1, hrest⟩ := ih (fi + 1) _ res (by rwa [← hcn] at h) hev
                rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at hacc1
                refine ⟨hacc1.2, ?_⟩
                by_cases hfiLt : fi + 1 < valN - 5
                · have htgt := hacc1.1
                  simp only [Nat.blt_eq.mpr hfiLt, ite_true] at htgt
                  have hfi1_3 : fi + 1 < 3 := by omega
                  rw [shiftVal_fan hd0 hi h01 hfi1_3, hmod.2.2.1, valAt_fan hip1 hfi1_3] at htgt
                  have hsym : symFan d link false i (L - 1) nf fi = .var (200 + 3 * ((i + 1) % d) + (fi + 1)) := by
                    unfold symFan; dsimp only; rw [hLi, hLp1]
                    simp [hs0Ne, hs1Ne, hv6, hv8, hfiV, hfiLt]
                  have hts := testSymPure_eval (α := α) (symFan d link false i (L - 1) nf fi) rf (hα _) (by rw [hsym])
                  rw [htgt] at hts
                  cases h1 : testSymPure (symFan d link false i (L - 1) nf fi) rf <;> rw [h1] at hts
                  · cases hts
                  · cases h2 : fitFansListPure d link false i (L - 1) nf rest (fi + 1) <;> rw [h2] at hrest
                    · cases hrest
                    · simp [condsSatPureLocal_append, hts, hrest]
                · have htgt := hacc1.1
                  simp only [nat_blt_false hfiLt, Bool.false_eq_true, ite_false] at htgt
                  rw [shiftVal_hat hd0 hi h01, hmod.2.2.1, valAt_hat hip1] at htgt
                  have hsym : symFan d link false i (L - 1) nf fi = .var (100 + (i + 1) % d) := by
                    unfold symFan; dsimp only; rw [hLi, hLp1]
                    simp [hs0Ne, hs1Ne, hv6, hv8, hfiV, hfiLt]
                  have hts := testSymPure_eval (α := α) (symFan d link false i (L - 1) nf fi) rf (hα _) (by rw [hsym])
                  rw [htgt] at hts
                  cases h1 : testSymPure (symFan d link false i (L - 1) nf fi) rf <;> rw [h1] at hts
                  · cases hts
                  · cases h2 : fitFansListPure d link false i (L - 1) nf rest (fi + 1) <;> rw [h2] at hrest
                    · cases hrest
                    · simp [condsSatPureLocal_append, hts, hrest]
              · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ite_false] at h; cases h
          · simp only [Bool.eq_false_iff.mpr hsL1, Bool.false_eq_true, ite_false] at h; cases h

private theorem compileInSubsSigned_neg_sound {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hLi : link.getD i 0 = L)
    (cpOpt cnOpt : Option (Nat × Nat × Nat))
    (hcpSpec : ∀ loP hiP valP, cpOpt = some (loP, hiP, valP) →
      let Lm1 := link.getD ((i + d - 1) % d) 0
      loP ≤ Lm1 ∧ Lm1 ≤ hiP ∧ (loP = hiP → valP = loP) ∧
      ((valP = 5 ∧ Lm1 = 5) ∨ (valP ≠ 5 ∧ Lm1 ≠ 5 ∧ npriv Lm1 - 1 = valP - 6 ∧ valP - 6 < 3)))
    (hcnSpec : ∀ loN hiN valN, cnOpt = some (loN, hiN, valN) →
      let Lp1 := link.getD ((i + 1) % d) 0
      loN ≤ Lp1 ∧ Lp1 ≤ hiN ∧ (loN = hiN → valN = loN) ∧
      ((valN = 5 ∧ Lp1 = 5) ∨ (valN ≠ 5 ∧ Lp1 ≠ 5))) :
    ∀ (sbs : List Sub) (j : Nat) (acc cs : List CondIv),
      compileInSubsSigned d 0 L cpOpt cnOpt false sbs j acc = some cs →
      evalCondIv (shiftVal d i (valAt d link α)) cs = true →
      evalCondIv (shiftVal d i (valAt d link α)) acc = true ∧
      (match fitSubsListPure d link false i L sbs j with
       | some rawC => condsSatPureLocal α rawC | none => false) = true := by
  have hd0 : 0 < d := by omega
  have hmod := mod_shift0_identities hd5 hi
  let v0 := shiftVal d i (valAt d link α)
  have hvB : ∀ k, 5 ≤ v0 k ∧ v0 k ≤ 9 := shiftVal_bounds (valAt_bounds hlen h59 hα)
  have h0d : (0 + d - 1) % d < d := Nat.mod_lt _ hd0
  have h0d2 : (0 + d - 2) % d < d := Nat.mod_lt _ hd0
  have h01 : (0 + 1) % d < d := Nat.mod_lt _ hd0
  have h02 : (0 + 2) % d < d := Nat.mod_lt _ hd0
  have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
  have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
  have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
  have hip2 : (i + 2) % d < d := Nat.mod_lt _ hd0
  intro sbs
  induction sbs with
  | nil =>
    intro j acc cs h hev
    unfold compileInSubsSigned at h
    have hn := normCondIv_iff v0 acc
    rw [h] at hn
    exact ⟨hn.symm.trans hev, rfl⟩
  | cons sb rest ih =>
    intro j acc cs h hev
    let sj := (L - 2 + j) % L
    have hsjLt : sj < L := Nat.mod_lt _ (by omega)
    unfold compileInSubsSigned at h; dsimp only at h
    -- Case split on oSp, oHat, fans
    cases hoSp : (if rangeIsFullPure sb.sp then some acc
        else if Nat.beq sj 0 then
          if Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) && Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi then some acc else none
        else if Nat.beq sj 1 then some (addRangeCond ((0 + d - 1) % d) sb.sp acc)
        else if Nat.beq sj (L - 1) then some (addRangeCond ((0 + 1) % d) sb.sp acc)
        else if Nat.beq sj 2 then some (addRangeCond (d + (0 + d - 1) % d) sb.sp acc)
        else if Nat.beq sj (L - 2) then some (addRangeCond (d + 0) sb.sp acc)
        else some (addRangeCond (2 * d + 3 * 0 + (sj - 3)) sb.sp acc)) with
    | none => simp only [sj] at hoSp; rw [hoSp] at h; cases h
    | some acc1 =>
      simp only [sj] at hoSp; rw [hoSp] at h; dsimp only at h
      split at h
      · cases h
      · rename_i acc2 hoHat
        have hsjDef : (L - 2 + j) % L = sj := rfl
        rw [hsjDef] at hoHat hoSp
        -- 3. Fans + rest
        have hFansAndRest : evalCondIv v0 acc2 = true ∧
            (match (if sb.fans.toList.all Range.isFull then some []
                    else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                            sb.fans.toList.length == sb.sp.lo - 5 then
                      fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0
                    else none) with
             | some cFans => condsSatPureLocal α cFans | none => false) = true ∧
            (match fitSubsListPure d link false i L rest (j + 1) with
             | some cRest => condsSatPureLocal α cRest | none => false) = true := by
          by_cases hfa : sb.fans.toList.all rangeIsFullPure = true
          · simp only [hfa, ite_true] at h
            obtain ⟨ha2, hrest⟩ := ih (j + 1) acc2 cs h hev
            have hfa' : sb.fans.toList.all Range.isFull = true := (all_rangeIsFullPure_eq _).symm.trans hfa
            exact ⟨ha2, by simp [hfa', condsSatPureLocal], hrest⟩
          · simp only [Bool.eq_false_iff.mpr hfa, Bool.false_eq_true, ite_false] at h
            have hfa' : sb.fans.toList.all Range.isFull = false := by rw [← all_rangeIsFullPure_eq]; exact Bool.eq_false_iff.mpr hfa
            by_cases hbad : (!(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                Nat.beq sb.fans.toList.length (sb.sp.lo - 5))) = true
            · simp only [hbad, ite_true] at h; cases h
            · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ite_false] at h
              have hgood : (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                  sb.fans.toList.length == sb.sp.lo - 5) = true := by
                have hg0 : (Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                    Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) = true := by
                  cases hx : (Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                    Nat.beq sb.fans.toList.length (sb.sp.lo - 5))
                  · exfalso; apply hbad; rw [hx]; rfl
                  · rfl
                simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq, decide_eq_true_eq] at hg0 ⊢
                exact hg0
              cases hcf : compileInFansSigned d 0 L cpOpt cnOpt false sj sb.fans.toList 0 acc2 with
              | none => simp only [sj] at hcf; rw [hcf] at h; cases h
              | some acc3 =>
                simp only [sj] at hcf; rw [hcf] at h
                obtain ⟨ha3, hrest⟩ := ih (j + 1) acc3 cs h hev
                obtain ⟨ha2, hfans⟩ := compileInFansSigned_neg_sound (nf := sb.sp.lo - 5) hd5 hlen h59 hα hi hL5 hL8 hLi
                  cpOpt cnOpt
                  (fun loP hiP valP heq => let t := hcpSpec loP hiP valP heq; ⟨t.1, t.2.1, t.2.2.1⟩)
                  (fun loN hiN valN heq => let t := hcnSpec loN hiN valN heq; ⟨t.1, t.2.1, t.2.2.1⟩)
                  sb.fans.toList 0 acc2 acc3 hcf ha3
                exact ⟨ha2, by simp only [hfa', Bool.false_eq_true, ite_false, hgood, ite_true]; exact hfans, hrest⟩
        obtain ⟨ha2, hfansOk, hrestOk⟩ := hFansAndRest
        -- 2. Hat check
        have hHatOk : evalCondIv v0 acc1 = true ∧
            (match (if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat) with
             | some cHat => condsSatPureLocal α cHat | none => false) = true := by
          rw [rangeIsFullPure_eq] at hoHat
          by_cases hhf : sb.hat.isFull = true
          · simp only [hhf, ite_true, Option.some.injEq] at hoHat; subst hoHat
            exact ⟨ha2, by simp [hhf, condsSatPureLocal]⟩
          · simp only [Bool.eq_false_iff.mpr hhf, Bool.false_eq_true, ite_false] at hoHat ⊢
            by_cases hs0 : sj = 0
            · simp only [hs0, Nat.beq_refl, ite_true, Option.some.injEq] at hoHat; subst hoHat
              rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha2
              refine ⟨ha2.2, ?_⟩
              have hval : v0 ((0 + 2) % d) = link.getD ((i + 2) % d) 0 := by
                dsimp [v0]; rw [shiftVal_spoke h02, hmod.2.2.2.1, valAt_spoke hlen hip2]
              have hsym : symHat d link false i sj = .const (link.getD ((i + 2) % d) 0) := by unfold symHat; simp [hs0]
              exact (testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (h59 _ hip2) (by rw [hsym])).trans (hval ▸ ha2.1)
            · simp only [nat_beq_false hs0, Bool.false_eq_true, ite_false] at hoHat
              by_cases hs1 : sj = 1
              · simp only [hs1, Nat.beq_refl, ite_true, Option.some.injEq] at hoHat; subst hoHat
                rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha2
                refine ⟨ha2.2, ?_⟩
                have hval : v0 ((0 + d - 2) % d) = link.getD ((i + d - 2) % d) 0 := by
                  dsimp [v0]; rw [shiftVal_spoke h0d2, hmod.2.1, valAt_spoke hlen him2]
                have hsym : symHat d link false i sj = .const (link.getD ((i + d - 2) % d) 0) := by unfold symHat; simp [hs1]
                exact (testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (h59 _ him2) (by rw [hsym])).trans (hval ▸ ha2.1)
              · simp only [nat_beq_false hs1, Bool.false_eq_true, ite_false] at hoHat
                by_cases hsL1 : sj = L - 1
                · simp only [hsL1, Nat.beq_refl, ite_true] at hoHat
                  cases hcn : cnOpt with
                  | none => rw [hcn] at hoHat; cases hoHat
                  | some t =>
                    rcases t with ⟨loN, hiN, valN⟩
                    rw [hcn] at hoHat; simp only [Option.some.injEq] at hoHat; subst hoHat
                    rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha2
                    refine ⟨ha2.2, ?_⟩
                    obtain ⟨_, _, _, hvalN⟩ := hcnSpec loN hiN valN hcn
                    rcases hvalN with ⟨hv5, hLp5⟩ | ⟨hvNe5, hLpNe5⟩
                    · subst hv5
                      have h1 := ha2.1; simp only [Nat.beq_refl, ite_true] at h1
                      dsimp [v0] at h1; rw [shiftVal_hat hd0 hi h01, hmod.2.2.1, valAt_hat hip1] at h1
                      have hsym : symHat d link false i sj = .var (100 + (i + 1) % d) := by
                        unfold symHat; dsimp only; rw [hLi, hLp5]; simp [hsL1, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega]
                      exact (testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])).trans h1
                    · have h1 := ha2.1; simp only [nat_beq_false hvNe5, Bool.false_eq_true, ite_false] at h1
                      have hsh0 := shiftVal_fan (d := d) (i := i) (v := valAt d link α) hd0 hi h01 (show 0 < 3 by omega)
                      have hfn0 := valAt_fan (d := d) (link := link) (α := α) hip1 (show 0 < 3 by omega)
                      simp only [Nat.add_zero] at hsh0 hfn0
                      dsimp [v0] at h1; rw [hsh0, hmod.2.2.1, hfn0] at h1
                      have hLpNe5B : (link.getD ((i + 1) % d) 0 == 5) = false := beq_false_of_ne hLpNe5
                      have hsym : symHat d link false i sj = .var (200 + 3 * ((i + 1) % d)) := by
                        unfold symHat; dsimp only; rw [hLi, hLpNe5B]; simp [hsL1, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega]
                      exact (testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])).trans h1
                · simp only [nat_beq_false hsL1, Bool.false_eq_true, ite_false] at hoHat
                  by_cases hs2 : sj = 2
                  · simp only [hs2, Nat.beq_refl, ite_true] at hoHat
                    cases hcp : cpOpt with
                    | none => rw [hcp] at hoHat; cases hoHat
                    | some t =>
                      rcases t with ⟨loP, hiP, valP⟩
                      rw [hcp] at hoHat; simp only [Option.some.injEq] at hoHat; subst hoHat
                      rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha2
                      refine ⟨ha2.2, ?_⟩
                      obtain ⟨_, _, _, hvalP⟩ := hcpSpec loP hiP valP hcp
                      rcases hvalP with ⟨hv5, hLm5⟩ | ⟨hvNe5, hLmNe5, hnprivEq, hvSubLt⟩
                      · subst hv5
                        have h1 := ha2.1; simp only [Nat.beq_refl, ite_true] at h1
                        dsimp [v0] at h1; rw [shiftVal_hat hd0 hi h0d2, hmod.2.1, valAt_hat him2] at h1
                        have hsym : symHat d link false i sj = .var (100 + (i + d - 2) % d) := by
                          unfold symHat; dsimp only; rw [hLi, hLm5]; simp [hs2, show 2 ≠ L - 1 by omega]
                        exact (testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])).trans h1
                      · have h1 := ha2.1; simp only [nat_beq_false hvNe5, Bool.false_eq_true, ite_false] at h1
                        dsimp [v0] at h1; rw [shiftVal_fan hd0 hi h0d hvSubLt, hmod.1, valAt_fan him1 hvSubLt] at h1
                        have hLmNe5B : (link.getD ((i + d - 1) % d) 0 == 5) = false := beq_false_of_ne hLmNe5
                        have hsym : symHat d link false i sj = .var (200 + 3 * ((i + d - 1) % d) + (valP - 6)) := by
                          unfold symHat; dsimp only; rw [hLi, hLmNe5B, hnprivEq]; simp [hs2, show 2 ≠ L - 1 by omega]
                        exact (testSymPure_eval (α := α) (symHat d link false i sj) sb.hat (hα _) (by rw [hsym])).trans h1
                  · simp only [nat_beq_false hs2, Bool.false_eq_true, ite_false] at hoHat; cases hoHat
        obtain ⟨ha1, hhatSat⟩ := hHatOk
        -- 1. Spoke check
        have hSpOk : evalCondIv v0 acc = true ∧
            (match testSymPure (symSpoke d link false i sj) sb.sp with
             | some cSp => condsSatPureLocal α cSp | none => false) = true := by
          rw [rangeIsFullPure_eq] at hoSp
          by_cases hspf : sb.sp.isFull = true
          · simp only [hspf, ite_true, Option.some.injEq] at hoSp; subst hoSp
            exact ⟨ha1, by simp [testSymPure, hspf, condsSatPureLocal]⟩
          · simp only [Bool.eq_false_iff.mpr hspf, Bool.false_eq_true, ite_false] at hoSp
            by_cases hs0 : sj = 0
            · simp only [hs0, Nat.beq_refl, ite_true] at hoSp
              by_cases hcl : (Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) &&
                  Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi) = true
              · simp only [hcl, ite_true, Option.some.injEq] at hoSp; subst hoSp
                refine ⟨ha1, ?_⟩
                have hcl' : sb.sp.lo ≤ min d 9 ∧ min d 9 ≤ sb.sp.hi := by
                  by_cases hd9 : d ≤ 9
                  · have hcl2 : (Nat.ble sb.sp.lo d && Nat.ble d sb.sp.hi) = true := by
                      simpa [Nat.ble_eq.mpr hd9] using hcl
                    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hcl2; omega
                  · have hcl2 : (Nat.ble sb.sp.lo 9 && Nat.ble 9 sb.sp.hi) = true := by
                      simpa [nat_ble_false hd9] using hcl
                    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hcl2; omega
                have hsym : symSpoke d link false i sj = .const (min d 9) := by unfold symSpoke; simp [hs0]
                exact (testSymPure_eval (α := α) (val := min d 9) (symSpoke d link false i sj) sb.sp
                  ⟨Nat.le_min.mpr ⟨hd5, by omega⟩, Nat.min_le_right d 9⟩ (by rw [hsym])).trans
                  (by unfold Range.contains; simp [hcl'.1, hcl'.2])
              · simp only [Bool.eq_false_iff.mpr hcl, Bool.false_eq_true, ite_false] at hoSp; cases hoSp
            · simp only [nat_beq_false hs0, Bool.false_eq_true, ite_false] at hoSp
              by_cases hs1 : sj = 1
              · simp only [hs1, Nat.beq_refl, ite_true, Option.some.injEq] at hoSp; subst hoSp
                rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha1
                refine ⟨ha1.2, ?_⟩
                have hval : v0 ((0 + d - 1) % d) = link.getD ((i + d - 1) % d) 0 := by
                  dsimp [v0]; rw [shiftVal_spoke h0d, hmod.1, valAt_spoke hlen him1]
                have hsym : symSpoke d link false i sj = .const (link.getD ((i + d - 1) % d) 0) := by unfold symSpoke; simp [hs1]
                exact (testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (h59 _ him1) (by rw [hsym])).trans (hval ▸ ha1.1)
              · simp only [nat_beq_false hs1, Bool.false_eq_true, ite_false] at hoSp
                by_cases hsL1 : sj = L - 1
                · simp only [hsL1, Nat.beq_refl, ite_true, Option.some.injEq] at hoSp; subst hoSp
                  rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha1
                  refine ⟨ha1.2, ?_⟩
                  have hval : v0 ((0 + 1) % d) = link.getD ((i + 1) % d) 0 := by
                    dsimp [v0]; rw [shiftVal_spoke h01, hmod.2.2.1, valAt_spoke hlen hip1]
                  have hsym : symSpoke d link false i sj = .const (link.getD ((i + 1) % d) 0) := by
                    unfold symSpoke; dsimp only; rw [hLi]; simp [hsL1, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega]
                  exact (testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (h59 _ hip1) (by rw [hsym])).trans (hval ▸ ha1.1)
                · simp only [nat_beq_false hsL1, Bool.false_eq_true, ite_false] at hoSp
                  by_cases hs2 : sj = 2
                  · simp only [hs2, Nat.beq_refl, ite_true, Option.some.injEq] at hoSp; subst hoSp
                    rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha1
                    refine ⟨ha1.2, ?_⟩
                    have hval : v0 (d + (0 + d - 1) % d) = α (100 + (i + d - 1) % d) := by
                      dsimp [v0]; rw [shiftVal_hat hd0 hi h0d, hmod.1, valAt_hat him1]
                    have hsym : symSpoke d link false i sj = .var (100 + (i + d - 1) % d) := by
                      unfold symSpoke; dsimp only; rw [hLi]; simp [hs2, show 2 ≠ L - 1 by omega]
                    exact (testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (hα _) (by rw [hsym])).trans (hval ▸ ha1.1)
                  · simp only [nat_beq_false hs2, Bool.false_eq_true, ite_false] at hoSp
                    by_cases hsL2 : sj = L - 2
                    · simp only [hsL2, Nat.beq_refl, ite_true, Option.some.injEq] at hoSp; subst hoSp
                      rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha1
                      refine ⟨ha1.2, ?_⟩
                      have hval : v0 (d + 0) = α (100 + i) := by
                        have hsh := shiftVal_hat (d := d) (i := i) (v := valAt d link α) hd0 hi hd0
                        rw [Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_hat hi] at hsh
                        exact hsh
                      have hsym : symSpoke d link false i sj = .var (100 + i) := by
                        unfold symSpoke; dsimp only; rw [hLi]
                        simp [hsL2, show L - 2 ≠ 0 by omega, show L - 2 ≠ 1 by omega, show L - 2 ≠ L - 1 by omega, show L - 2 ≠ 2 by omega]
                      exact (testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (hα _) (by rw [hsym])).trans (hval ▸ ha1.1)
                    · simp only [nat_beq_false hsL2, Bool.false_eq_true, ite_false, Option.some.injEq] at hoSp; subst hoSp
                      rw [addRangeCond_eval _ _ _ (hvB _), Bool.and_eq_true] at ha1
                      refine ⟨ha1.2, ?_⟩
                      have hsjSub : sj - 3 < 3 := by omega
                      have hval : v0 (2 * d + 3 * 0 + (sj - 3)) = α (200 + 3 * i + (sj - 3)) := by
                        have hsh := shiftVal_fan (d := d) (i := i) (v := valAt d link α) hd0 hi hd0 hsjSub
                        rw [Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_fan hi hsjSub] at hsh
                        exact hsh
                      have hsym : symSpoke d link false i sj = .var (200 + 3 * i + (sj - 3)) := by
                        unfold symSpoke; dsimp only; rw [hLi]; simp [hs0, hs1, hsL1, hs2, hsL2]
                      exact (testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp (hα _) (by rw [hsym])).trans (hval ▸ ha1.1)
        obtain ⟨haccOk, hspSat⟩ := hSpOk
        refine ⟨haccOk, ?_⟩
        unfold fitSubsListPure fitSpokePure; dsimp only
        cases h1 : testSymPure (symSpoke d link false i sj) sb.sp <;> rw [h1] at hspSat
        · cases hspSat
        · cases h2 : (if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat) <;> rw [h2] at hhatSat
          · cases hhatSat
          · cases h3 : (if sb.fans.toList.all Range.isFull then some []
              else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                      sb.fans.toList.length == sb.sp.lo - 5 then
                fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0
              else none) <;> rw [h3] at hfansOk
            · cases hfansOk
            · cases h4 : fitSubsListPure d link false i L rest (j + 1) <;> rw [h4] at hrestOk
              · cases hrestOk
              · simp [condsSatPureLocal_append, hspSat, hhatSat, hfansOk, hrestOk]

private def mkInitC (d L : Nat) (cp cn : Option (Nat × Nat × Nat)) : List CondIv :=
  let c0 := [(0, L, L)]
  let c1 := match cp with | none => c0 | some (loP, hiP, _) => ((0 + d - 1) % d, loP, hiP) :: c0
  match cn with | none => c1 | some (loN, hiN, _) => ((0 + 1) % d, loN, hiN) :: c1

private theorem compileInBranchSigned_eq_mkInitC (d L : Nat) (subsL : List Sub)
    (cp cn : Option (Nat × Nat × Nat)) (allowR2 : Bool) :
    compileInBranchSigned d 0 L subsL cp cn allowR2 =
      compileInSubsSigned d 0 L cp cn allowR2 subsL 0 (mkInitC d L cp cn) := by
  unfold compileInBranchSigned mkInitC; cases cp <;> cases cn <;> rfl

private theorem addRangeCond_eval_imp (v : Nat → Nat) (k : Nat) (r : Range) (acc : List CondIv) :
    evalCondIv v (addRangeCond k r acc) = true → evalCondIv v acc = true := by
  intro h; unfold addRangeCond at h; split at h
  · exact h
  · unfold evalCondIv at h; split at h
    · exact h
    · cases h

private theorem compileInFansSigned_eval_imp (v : Nat → Nat) (d L : Nat)
    (cpOpt cnOpt : Option (Nat × Nat × Nat)) (sj : Nat) :
    ∀ (rfs : List Range) (fi : Nat) (accF res : List CondIv),
      compileInFansSigned d 0 L cpOpt cnOpt false sj rfs fi accF = some res →
      evalCondIv v res = true → evalCondIv v accF = true
  | [], _, accF, res, h, hev => by
      simp only [compileInFansSigned, Option.some.injEq] at h; subst h; exact hev
  | rf :: rfs, fi, accF, res, h, hev => by
      unfold compileInFansSigned at h; dsimp only at h
      by_cases hf : rangeIsFullPure rf = true
      · simp only [hf, ite_true] at h
        exact compileInFansSigned_eval_imp v d L cpOpt cnOpt sj rfs (fi + 1) accF res h hev
      · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ite_false] at h
        by_cases h0 : Nat.beq sj 0 = true
        · simp only [h0, ite_true] at h
          by_cases hc : (Nat.ble 6 d && Nat.ble d 8 && Nat.blt fi (d - 5)) = true
          · simp only [hc, ite_true] at h
            exact addRangeCond_eval_imp v _ rf accF (compileInFansSigned_eval_imp v d L cpOpt cnOpt sj rfs (fi + 1) _ res h hev)
          · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false] at h; cases h
        · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ite_false] at h
          by_cases h1 : Nat.beq sj 1 = true
          · simp only [h1, ite_true] at h
            cases cpOpt with
            | none => cases h
            | some t =>
              rcases t with ⟨loP, hiP, valP⟩
              by_cases hc : (Nat.beq loP hiP && Nat.ble 6 valP && Nat.ble valP 8 && Nat.blt fi (valP - 5)) = true
              · simp only [hc, ite_true] at h
                exact addRangeCond_eval_imp v _ rf accF (compileInFansSigned_eval_imp v d L (some (loP, hiP, valP)) cnOpt sj rfs (fi + 1) _ res h hev)
              · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false] at h; cases h
          · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ite_false] at h
            by_cases h2 : Nat.beq sj (L - 1) = true
            · simp only [h2, ite_true] at h
              cases cnOpt with
              | none => cases h
              | some t =>
                rcases t with ⟨loN, hiN, valN⟩
                by_cases hc : (Nat.beq loN hiN && Nat.ble 6 valN && Nat.ble valN 8 && Nat.blt fi (valN - 5)) = true
                · simp only [hc, ite_true] at h
                  exact addRangeCond_eval_imp v _ rf accF (compileInFansSigned_eval_imp v d L cpOpt (some (loN, hiN, valN)) sj rfs (fi + 1) _ res h hev)
                · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false] at h; cases h
            · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ite_false] at h; cases h

private theorem compileInSubsSigned_eval_imp (v : Nat → Nat) (d L : Nat)
    (cpOpt cnOpt : Option (Nat × Nat × Nat)) :
    ∀ (sbs : List Sub) (j : Nat) (acc cs : List CondIv),
      compileInSubsSigned d 0 L cpOpt cnOpt false sbs j acc = some cs →
      evalCondIv v cs = true → evalCondIv v acc = true
  | [], _, acc, cs, h, hev => by
      unfold compileInSubsSigned at h
      have hn := normCondIv_iff v acc; rw [h] at hn; exact hn.symm.trans hev
  | sb :: rest, j, acc, cs, h, hev => by
      unfold compileInSubsSigned at h; dsimp only at h
      have hsp : ∀ acc1,
          (if rangeIsFullPure sb.sp = true then some acc
           else if Nat.beq ((L - 2 + j) % L) 0 = true then
             if (Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) && Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi) = true then some acc else none
           else if Nat.beq ((L - 2 + j) % L) 1 = true then some (addRangeCond ((0 + d - 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) (L - 1) = true then some (addRangeCond ((0 + 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) 2 = true then some (addRangeCond (d + (0 + d - 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) (L - 2) = true then some (addRangeCond (d + 0) sb.sp acc)
           else some (addRangeCond (2 * d + 3 * 0 + ((L - 2 + j) % L - 3)) sb.sp acc)) = some acc1 →
          evalCondIv v acc1 = true → evalCondIv v acc = true := by
        intro acc1 hs h1
        by_cases c1 : rangeIsFullPure sb.sp = true
        · simp only [c1, ite_true, Option.some.injEq] at hs; subst hs; exact h1
        · simp only [Bool.eq_false_iff.mpr c1, Bool.false_eq_true, ite_false] at hs
          by_cases c2 : Nat.beq ((L - 2 + j) % L) 0 = true
          · simp only [c2, ite_true] at hs
            by_cases c2b : (Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) && Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi) = true
            · simp only [c2b, ite_true, Option.some.injEq] at hs; subst hs; exact h1
            · simp only [Bool.eq_false_iff.mpr c2b, Bool.false_eq_true, ite_false] at hs; cases hs
          · simp only [Bool.eq_false_iff.mpr c2, Bool.false_eq_true, ite_false] at hs
            by_cases c3 : Nat.beq ((L - 2 + j) % L) 1 = true
            · simp only [c3, ite_true, Option.some.injEq] at hs; subst hs; exact addRangeCond_eval_imp v _ _ _ h1
            · simp only [Bool.eq_false_iff.mpr c3, Bool.false_eq_true, ite_false] at hs
              by_cases c4 : Nat.beq ((L - 2 + j) % L) (L - 1) = true
              · simp only [c4, ite_true, Option.some.injEq] at hs; subst hs; exact addRangeCond_eval_imp v _ _ _ h1
              · simp only [Bool.eq_false_iff.mpr c4, Bool.false_eq_true, ite_false] at hs
                by_cases c5 : Nat.beq ((L - 2 + j) % L) 2 = true
                · simp only [c5, ite_true, Option.some.injEq] at hs; subst hs; exact addRangeCond_eval_imp v _ _ _ h1
                · simp only [Bool.eq_false_iff.mpr c5, Bool.false_eq_true, ite_false] at hs
                  by_cases c6 : Nat.beq ((L - 2 + j) % L) (L - 2) = true
                  · simp only [c6, ite_true, Option.some.injEq] at hs; subst hs; exact addRangeCond_eval_imp v _ _ _ h1
                  · simp only [Bool.eq_false_iff.mpr c6, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
                    subst hs; exact addRangeCond_eval_imp v _ _ _ h1
      have hhat : ∀ acc1 acc2,
          (if rangeIsFullPure sb.hat = true then some acc1
           else if Nat.beq ((L - 2 + j) % L) 0 = true then some (addRangeCond ((0 + 2) % d) sb.hat acc1)
           else if Nat.beq ((L - 2 + j) % L) 1 = true then some (addRangeCond ((0 + d - 2) % d) sb.hat acc1)
           else if Nat.beq ((L - 2 + j) % L) (L - 1) = true then
             (match cnOpt with
              | none => none
              | some (_, _, valN) =>
                some (addRangeCond (if Nat.beq valN 5 then d + (0 + 1) % d else 2 * d + 3 * ((0 + 1) % d)) sb.hat acc1))
           else if Nat.beq ((L - 2 + j) % L) 2 = true then
             (match cpOpt with
              | none => none
              | some (_, _, valP) =>
                some (addRangeCond (if Nat.beq valP 5 then d + (0 + d - 2) % d else 2 * d + 3 * ((0 + d - 1) % d) + (valP - 6)) sb.hat acc1))
           else if false = true then some (addRangeCond (5 * d + 10 * 0 + (L - 2 + j) % L) sb.hat acc1)
           else none) = some acc2 →
          evalCondIv v acc2 = true → evalCondIv v acc1 = true := by
        intro acc1 acc2 hh h2
        by_cases c1 : rangeIsFullPure sb.hat = true
        · simp only [c1, ite_true, Option.some.injEq] at hh; subst hh; exact h2
        · simp only [Bool.eq_false_iff.mpr c1, Bool.false_eq_true, ite_false] at hh
          by_cases c2 : Nat.beq ((L - 2 + j) % L) 0 = true
          · simp only [c2, ite_true, Option.some.injEq] at hh; subst hh; exact addRangeCond_eval_imp v _ _ _ h2
          · simp only [Bool.eq_false_iff.mpr c2, Bool.false_eq_true, ite_false] at hh
            by_cases c3 : Nat.beq ((L - 2 + j) % L) 1 = true
            · simp only [c3, ite_true, Option.some.injEq] at hh; subst hh; exact addRangeCond_eval_imp v _ _ _ h2
            · simp only [Bool.eq_false_iff.mpr c3, Bool.false_eq_true, ite_false] at hh
              by_cases c4 : Nat.beq ((L - 2 + j) % L) (L - 1) = true
              · simp only [c4, ite_true] at hh
                cases cnOpt with
                | none => cases hh
                | some t => rcases t with ⟨_, _, valN⟩; simp only [Option.some.injEq] at hh; subst hh; exact addRangeCond_eval_imp v _ _ _ h2
              · simp only [Bool.eq_false_iff.mpr c4, Bool.false_eq_true, ite_false] at hh
                by_cases c5 : Nat.beq ((L - 2 + j) % L) 2 = true
                · simp only [c5, ite_true] at hh
                  cases cpOpt with
                  | none => cases hh
                  | some t => rcases t with ⟨_, _, valP⟩; simp only [Option.some.injEq] at hh; subst hh; exact addRangeCond_eval_imp v _ _ _ h2
                · simp only [Bool.eq_false_iff.mpr c5, Bool.false_eq_true, ite_false] at hh; cases hh
      split at h
      · cases h
      · rename_i acc1 h1
        split at h
        · cases h
        · rename_i acc2 h2
          apply hsp acc1 h1
          apply hhat acc1 acc2 (by rw [← h2]; cases cnOpt <;> cases cpOpt <;> rfl)
          by_cases hfAll : sb.fans.toList.all rangeIsFullPure = true
          · simp only [hfAll, ite_true] at h
            exact compileInSubsSigned_eval_imp v d L cpOpt cnOpt rest (j + 1) acc2 cs h hev
          · simp only [Bool.eq_false_iff.mpr hfAll, Bool.false_eq_true, ite_false] at h
            by_cases hbad : (!(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                Nat.beq sb.fans.toList.length (sb.sp.lo - 5))) = true
            · simp only [hbad, ite_true] at h; cases h
            · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ite_false] at h
              cases hf : compileInFansSigned d 0 L cpOpt cnOpt false ((L - 2 + j) % L) sb.fans.toList 0 acc2 with
              | none => rw [hf] at h; cases h
              | some acc3 =>
                rw [hf] at h
                exact compileInFansSigned_eval_imp v d L cpOpt cnOpt _ _ 0 acc2 acc3 hf
                  (compileInSubsSigned_eval_imp v d L cpOpt cnOpt rest (j + 1) acc3 cs h hev)

/-- Converse soundness for negative incoming rules (`allowR2 = false`): whenever `compileInAtDegSigned d 0 L false p`
fires under `shiftVal d i (valAt d link α)`, the original `fitRulePure d link false i p` ALSO fires with `-p.weight`. -/
theorem compileInAtDegSigned_neg_sound {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) {p : Part3B} {wNat : Nat} {brs : List (List CondIv)}
    (hcomp : compileInAtDegSigned d 0 L false p = some (wNat, brs))
    (hev : evalBrs (shiftVal d i (valAt d link α)) brs = true) :
    isNegWeight p.weight = true ∧
    (wNat : Int) = -p.weight ∧
    ∃ fcs, fitRulePure d link false i p = some fcs ∧ condsSatPureLocal α fcs = true := by
  have hd0 : 0 < d := by omega
  have hmod := mod_shift0_identities hd5 hi
  have h0d : (0 + d - 1) % d < d := Nat.mod_lt _ hd0
  have h01 : (0 + 1) % d < d := Nat.mod_lt _ hd0
  have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
  have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
  unfold compileInAtDegSigned at hcomp; dsimp only at hcomp
  by_cases hbad : (!isNegWeight p.weight || !Nat.beq p.nU L || !Nat.beq p.nV 0 || !Nat.ble p.nU 8 ||
      !Nat.beq p.subsU.size p.nU || Nat.beq (absIntToNat p.weight) 0) = true
  · simp [hbad] at hcomp
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ite_false] at hcomp
    have hneg : isNegWeight p.weight = true := by
      cases h : isNegWeight p.weight with
      | false => exfalso; apply hbad; simp [h]
      | true => rfl
    have hnUL : p.nU = L := by
      cases h : Nat.beq p.nU L with
      | false => exfalso; apply hbad; simp [h]
      | true => exact Nat.eq_of_beq_eq_true h
    have hnV0 : p.nV = 0 := by
      cases h : Nat.beq p.nV 0 with
      | false => exfalso; apply hbad; simp [h]
      | true => exact Nat.eq_of_beq_eq_true h
    have hL8 : p.nU ≤ 8 := by
      cases h : Nat.ble p.nU 8 with
      | false => exfalso; apply hbad; simp [h]
      | true => exact Nat.ble_eq.mp h
    have hszU : p.subsU.size = p.nU := by
      cases h : Nat.beq p.subsU.size p.nU with
      | false => exfalso; apply hbad; simp [h]
      | true => exact Nat.eq_of_beq_eq_true h
    obtain ⟨hwNeg, hwEq, _⟩ := isNegWeight_spec hneg
    generalize hbrs : (List.flatMap (fun cp => List.filterMap (fun cn =>
      compileInBranchSigned d 0 p.nU p.subsU.toList cp cn false) _) _) = brs0 at hcomp
    cases brs0 with
    | nil => cases hcomp
    | cons b0 bs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hcomp
      obtain ⟨rfl, rfl⟩ := hcomp
      obtain ⟨cs, hcsMem, hcsSat⟩ := evalBrs_mem hev
      rw [← hbrs, List.mem_flatMap] at hcsMem
      obtain ⟨cp, hcpMem, hfm⟩ := hcsMem
      rw [List.mem_filterMap] at hfm
      obtain ⟨cn, hcnMem, hbr⟩ := hfm
      rw [compileInBranchSigned_eq_mkInitC] at hbr
      have hinitSat : evalCondIv (shiftVal d i (valAt d link α)) (mkInitC d p.nU cp cn) = true :=
        compileInSubsSigned_eval_imp _ d p.nU cp cn p.subsU.toList 0 _ cs hbr hcsSat
      have hLi : link.getD i 0 = p.nU := by
        have hmem0 : (0, p.nU, p.nU) ∈ mkInitC d p.nU cp cn := by
          unfold mkInitC; cases cn <;> cases cp <;> simp
        have hb := evalCondIv_mem hinitSat _ hmem0
        dsimp only at hb
        rw [shiftVal_spoke hd0, Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_spoke hlen hi] at hb
        omega
      have hL5 : 5 ≤ p.nU := by have := (h59 i hi).1; omega
      have hcpSpec : ∀ loP hiP valP, cp = some (loP, hiP, valP) →
          let Lm1 := link.getD ((i + d - 1) % d) 0
          loP ≤ Lm1 ∧ Lm1 ≤ hiP ∧ (loP = hiP → valP = loP) ∧
          ((valP = 5 ∧ Lm1 = 5) ∨ (valP ≠ 5 ∧ Lm1 ≠ 5 ∧ npriv Lm1 - 1 = valP - 6 ∧ valP - 6 < 3)) := by
        intro loP hiP valP hcpEq
        have hmemP : ((0 + d - 1) % d, loP, hiP) ∈ mkInitC d p.nU cp cn := by
          unfold mkInitC; rw [hcpEq]; cases cn <;> simp
        have hb := evalCondIv_mem hinitSat _ hmemP
        dsimp only at hb
        rw [shiftVal_spoke h0d, hmod.1, valAt_spoke hlen him1] at hb
        dsimp only
        have hLm1_59 := h59 _ him1
        split at hcpMem
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcpMem
          rcases hcpMem with h | h | h
          · rw [hcpEq] at h; cases h
            have h6 : link.getD ((i + d - 1) % d) 0 = 6 := by omega
            exact ⟨hb.1, hb.2, fun _ => rfl, Or.inr ⟨by decide, by omega, by rw [h6]; rfl, by decide⟩⟩
          · rw [hcpEq] at h; cases h
            have h7 : link.getD ((i + d - 1) % d) 0 = 7 := by omega
            exact ⟨hb.1, hb.2, fun _ => rfl, Or.inr ⟨by decide, by omega, by rw [h7]; rfl, by decide⟩⟩
          · rw [hcpEq] at h; cases h
            have h8 : link.getD ((i + d - 1) % d) 0 = 8 := by omega
            exact ⟨hb.1, hb.2, fun _ => rfl, Or.inr ⟨by decide, by omega, by rw [h8]; rfl, by decide⟩⟩
        · split at hcpMem
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcpMem
            rcases hcpMem with h | h | h | h
            · rw [hcpEq] at h; cases h
              exact ⟨hb.1, hb.2, fun _ => rfl, Or.inl ⟨rfl, by omega⟩⟩
            · rw [hcpEq] at h; cases h
              have h6 : link.getD ((i + d - 1) % d) 0 = 6 := by omega
              exact ⟨hb.1, hb.2, fun _ => rfl, Or.inr ⟨by decide, by omega, by rw [h6]; rfl, by decide⟩⟩
            · rw [hcpEq] at h; cases h
              have h7 : link.getD ((i + d - 1) % d) 0 = 7 := by omega
              exact ⟨hb.1, hb.2, fun _ => rfl, Or.inr ⟨by decide, by omega, by rw [h7]; rfl, by decide⟩⟩
            · rw [hcpEq] at h; cases h
              refine ⟨hb.1, hb.2, fun he => by omega, Or.inr ⟨by decide, by omega, ?_, by decide⟩⟩
              rcases (show link.getD ((i + d - 1) % d) 0 = 8 ∨ link.getD ((i + d - 1) % d) 0 = 9 by omega) with h8 | h9
              · rw [h8]; rfl
              · rw [h9]; rfl
          · simp only [List.mem_singleton] at hcpMem; rw [hcpEq] at hcpMem; cases hcpMem
      have hcnSpec : ∀ loN hiN valN, cn = some (loN, hiN, valN) →
          let Lp1 := link.getD ((i + 1) % d) 0
          loN ≤ Lp1 ∧ Lp1 ≤ hiN ∧ (loN = hiN → valN = loN) ∧
          ((valN = 5 ∧ Lp1 = 5) ∨ (valN ≠ 5 ∧ Lp1 ≠ 5)) := by
        intro loN hiN valN hcnEq
        have hmemN : ((0 + 1) % d, loN, hiN) ∈ mkInitC d p.nU cp cn := by
          unfold mkInitC; rw [hcnEq]; simp
        have hb := evalCondIv_mem hinitSat _ hmemN
        dsimp only at hb
        rw [shiftVal_spoke h01, hmod.2.2.1, valAt_spoke hlen hip1] at hb
        dsimp only
        split at hcnMem
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcnMem
          rcases hcnMem with h | h | h
          · rw [hcnEq] at h; cases h
            exact ⟨hb.1, hb.2, fun _ => rfl, Or.inr ⟨by decide, by omega⟩⟩
          · rw [hcnEq] at h; cases h
            exact ⟨hb.1, hb.2, fun _ => rfl, Or.inr ⟨by decide, by omega⟩⟩
          · rw [hcnEq] at h; cases h
            exact ⟨hb.1, hb.2, fun _ => rfl, Or.inr ⟨by decide, by omega⟩⟩
        · split at hcnMem
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcnMem
            rcases hcnMem with h | h
            · rw [hcnEq] at h; cases h
              exact ⟨hb.1, hb.2, fun _ => rfl, Or.inl ⟨rfl, by omega⟩⟩
            · rw [hcnEq] at h; cases h
              exact ⟨hb.1, hb.2, fun he => by omega, Or.inr ⟨by decide, by omega⟩⟩
          · simp only [List.mem_singleton] at hcnMem; rw [hcnEq] at hcnMem; cases hcnMem
      obtain ⟨_, hfitSubs⟩ := compileInSubsSigned_neg_sound hd5 hlen h59 hα hi hL5 hL8 hLi
        cp cn hcpSpec hcnSpec p.subsU.toList 0 _ cs hbr hcsSat
      refine ⟨hneg, hwEq, ?_⟩
      cases hfs : fitSubsListPure d link false i p.nU p.subsU.toList 0 with
      | none => rw [hfs] at hfitSubs; cases hfitSubs
      | some rawC =>
        rw [hfs] at hfitSubs
        dsimp only at hfitSubs
        have hm := mergeCondsPure_local_iff α rawC
        cases hmc : mergeCondsPure rawC with
        | none => rw [hmc] at hm; dsimp only at hm; rw [hfitSubs] at hm; cases hm
        | some fcs =>
          rw [hmc] at hm; dsimp only at hm
          refine ⟨fcs, ?_, hm.trans hfitSubs⟩
          unfold fitRulePure
          have hgF : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = false := by
            simp [hnV0, hszU, show p.weight ≠ 0 by omega]
          simp only [hgF, Bool.false_eq_true, ite_false, hLi, hL8, beq_self_eq_true, decide_true, Bool.and_self, ite_true, hfs, hmc]

/-! ### Sector Table Soundness (`posSubCell281_sound` & `negSubCell281_sound`) -/

private theorem buildInSectorPure_cons (d : Nat) (link : List Nat) (i : Nat) (p : Part3B) (ps : List Part3B) :
    buildInSectorPure d link i (p :: ps) =
      let (pl, ml) := buildInSectorPure d link i ps
      match fitRulePure d link false i p with
      | none => (pl, ml)
      | some cs =>
        if p.weight > 0 then ({ conds := cs, hubW := (i : Int), weight := p.weight } :: pl, ml)
        else (pl, { conds := cs, hubW := (i : Int), weight := -p.weight } :: ml) := rfl

private theorem buildInSectorPure_append (d : Nat) (link : List Nat) (i : Nat) (a b : List Part3B) :
    buildInSectorPure d link i (a ++ b) =
      ((buildInSectorPure d link i a).1 ++ (buildInSectorPure d link i b).1,
       (buildInSectorPure d link i a).2 ++ (buildInSectorPure d link i b).2) := by
  induction a with
  | nil => simp [buildInSectorPure]
  | cons p rest ih =>
    rw [List.cons_append, buildInSectorPure_cons, buildInSectorPure_cons, ih]
    cases fitRulePure d link false i p with
    | none => simp
    | some cs => by_cases hp : p.weight > 0 <;> simp [hp]

private theorem buildInSectorPure_nil_of_ne_nU (d : Nat) (link : List Nat) (i : Nat) (ps : List Part3B)
    (hne : ∀ p ∈ ps, p.nU ≠ link.getD i 0) :
    buildInSectorPure d link i ps = ([], []) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [buildInSectorPure_cons, ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
    have hf : fitRulePure d link false i p = none := by
      have hne' : p.nU ≠ link.getD i 0 := hne p List.mem_cons_self
      unfold fitRulePure; split
      · rfl
      · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_eq_right_iff]
        intro ⟨_, hEq⟩
        exact absurd hEq hne'
    simp [hf]

private theorem buildInSectorPure_pos_le_raw {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hLi : link.getD i 0 = L) (ps : List Part3B)
    (hval : ∀ p ∈ ps, validRulePure p = true)
    (hpos : ∀ p ∈ ps, isPosWeight p.weight = true) :
    (buildInSectorPure d link i ps).2 = [] ∧
    evalInstListLocal α (buildInSectorPure d link i ps).1 ≤
      (evalInSec (valAtR2 d link i α) (ps.filterMap (compileInAtDegSigned d 0 L true)) : Int) := by
  induction ps with
  | nil => simp [buildInSectorPure, evalInstListLocal, evalInSec]
  | cons p rest ih =>
    have hpV := hval p List.mem_cons_self
    have hpP := hpos p List.mem_cons_self
    obtain ⟨hwPos, _, _⟩ := isPosWeight_spec hpP
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hval q (List.mem_cons_of_mem _ hq))
                            (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    unfold buildInSectorPure
    rcases hbs : buildInSectorPure d link i rest with ⟨pl, ml⟩
    rw [hbs] at ih1 ih2; dsimp only at ih1 ih2 ⊢
    simp only [List.filterMap_cons]
    cases hfit : fitRulePure d link false i p with
    | none =>
      refine ⟨ih1, ?_⟩
      cases compileInAtDegSigned d 0 L true p with
      | none => exact ih2
      | some r => simp only [evalInSec]; omega
    | some fcs =>
      simp only [hwPos, ite_true, evalInstListLocal]
      refine ⟨ih1, ?_⟩
      by_cases hsat : condsSatPureLocal α fcs = true
      · obtain ⟨_, _, brs, hcomp, hwEq, hbrs⟩ :=
          compileInAtDegSigned_pos_sound hd5 hlen h59 hα hi hLi hpV hpP hfit hsat
        rw [hcomp]; simp only [evalInSec, hsat, hbrs, ite_true]; omega
      · simp only [Bool.eq_false_iff.mpr hsat, Bool.false_eq_true, ite_false]
        cases compileInAtDegSigned d 0 L true p with
        | none => dsimp only; omega
        | some r => simp only [evalInSec]; omega

private theorem buildInSectorPure_neg_ge_raw {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (ps : List Part3B)
    (hneg : ∀ p ∈ ps, isNegWeight p.weight = true) :
    (buildInSectorPure d link i ps).1 = [] ∧
    (evalInSec (shiftVal d i (valAt d link α)) (ps.filterMap (compileInAtDegSigned d 0 L false)) : Int) ≤
      evalInstListLocal α (buildInSectorPure d link i ps).2 := by
  induction ps with
  | nil => simp [buildInSectorPure, evalInstListLocal, evalInSec]
  | cons p rest ih =>
    have hpN := hneg p List.mem_cons_self
    have hwNeg : ¬ (p.weight > 0) := by have := (isNegWeight_spec hpN).1; omega
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hneg q (List.mem_cons_of_mem _ hq))
    unfold buildInSectorPure
    rcases hbs : buildInSectorPure d link i rest with ⟨pl, ml⟩
    rw [hbs] at ih1 ih2; dsimp only at ih1 ih2 ⊢
    simp only [List.filterMap_cons]
    cases hcomp : compileInAtDegSigned d 0 L false p with
    | none =>
      cases hfit : fitRulePure d link false i p with
      | none => exact ⟨ih1, ih2⟩
      | some fcs =>
        simp only [hwNeg, ite_false, evalInstListLocal]
        have hposW : 0 ≤ -p.weight := by have := (isNegWeight_spec hpN).1; omega
        refine ⟨ih1, ?_⟩
        split <;> omega
    | some r =>
      rcases r with ⟨wNat, brs⟩
      by_cases hev : evalBrs (shiftVal d i (valAt d link α)) brs = true
      · obtain ⟨_, hwEq, fcs, hfit, hsat⟩ :=
          compileInAtDegSigned_neg_sound hd5 hlen h59 hα hi hcomp hev
        rw [hfit]
        simp only [hwNeg, ite_false, evalInSec, hev, evalInstListLocal, hsat, ite_true]
        exact ⟨ih1, by omega⟩
      · simp only [evalInSec, Bool.eq_false_iff.mpr hev, Bool.false_eq_true, ite_false, Nat.zero_add]
        cases hfit : fitRulePure d link false i p with
        | none => exact ⟨ih1, ih2⟩
        | some fcs =>
          simp only [hwNeg, ite_false, evalInstListLocal]
          have hposW : 0 ≤ -p.weight := by have := (isNegWeight_spec hpN).1; omega
          refine ⟨ih1, ?_⟩
          split <;> omega

private theorem getVec5_mkVec5 {α : Type} (f : Nat → α) {x : Nat} (h5 : 5 ≤ x) (h9 : x ≤ 9) :
    getVec5 (mkVec5 f) x = f x := by
  rcases (show x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem getPosSub_buildPosSubTable281 {d L lp ln : Nat} (hL5 : 5 ≤ L) (hL8 : L ≤ 8)
    (hlp : 5 ≤ lp ∧ lp ≤ 9) (hln : 5 ≤ ln ∧ ln ≤ 9) :
    getPosSub (buildPosSubTable281 d) L lp ln = posSubCell281 d L lp ln := by
  rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 by omega) with rfl | rfl | rfl | rfl <;>
    simp [getPosSub, buildPosSubTable281, buildPosSubGrid281, getVec5_mkVec5 _ hlp.1 hlp.2,
          getVec5_mkVec5 _ hln.1 hln.2]

theorem getNegSub_buildNegSubTable281 {d L lp ln : Nat} (hL5 : 5 ≤ L) (hL8 : L ≤ 8)
    (hlp : 5 ≤ lp ∧ lp ≤ 9) (hln : 5 ≤ ln ∧ ln ≤ 9) :
    getNegSub (buildNegSubTable281 d) L lp ln = negSubCell281 d L lp ln := by
  rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 by omega) with rfl | rfl | rfl | rfl <;>
    simp [getNegSub, buildNegSubTable281, buildNegSubGrid281, getVec5_mkVec5 _ hlp.1 hlp.2,
          getVec5_mkVec5 _ hln.1 hln.2]

/-- **Master Sector-Table Soundness (`posSubCell281` & `negSubCell281`)**:
For ANY `5 ≤ d`, `i < d`, valid `link`, and `α`:
1. `evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 ≤ evalCliquesSum v (narrowShiftCliques d i link posCell)`
   with `SecMutex v (narrowShiftCliques d i link posCell)` AND `≤ sumCliquesMax posCell 0`,
2. `negLB + evalOutList v negOut ≤ evalInstListLocal α (buildInSectorPure d link i rules281.toList).2`. -/
theorem sector281_tables_sound {d i : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) :
    let v := valAt d link α
    let lp := link.getD ((i + d - 1) % d) 5
    let L := link.getD i 5
    let ln := link.getD ((i + 1) % d) 5
    let posCell := getPosSub (buildPosSubTable281 d) L lp ln
    let negCell := getNegSub (buildNegSubTable281 d) L lp ln
    let posNar := narrowShiftCliques d i link posCell
    let negP := match negCell with | [] => ([], 0) | _ => narrowShiftNegToOut d i link negCell 0
    let bm := buildInSectorPure d link i rules281.toList
    evalInstListLocal α bm.1 ≤ (evalCliquesSum v posNar : Int) ∧
    SecMutex v posNar ∧
    evalInstListLocal α bm.1 ≤ (sumCliquesMax posCell 0 : Int) ∧
    ((negP.2 + evalOutList v negP.1) : Int) ≤ evalInstListLocal α bm.2 := by
  dsimp only
  have hd0 : 0 < d := by omega
  have hmod := mod_shift0_identities hd5 hi
  have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
  have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  rw [hget5 _ him1, hget5 i hi, hget5 _ hip1]
  have hL59 := h59 i hi
  have hlp59 := h59 _ him1
  have hln59 := h59 _ hip1
  generalize hlpEq : link.getD ((i + d - 1) % d) 0 = lp at hlp59 ⊢
  generalize hLEq : link.getD i 0 = L at hL59 ⊢
  generalize hlnEq : link.getD ((i + 1) % d) 0 = ln at hln59 ⊢
  have hvSp : ∀ u < d, valAt d link α u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
  have hm := buckets281_meta_ok
  unfold checkBuckets281Meta at hm
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hm
  by_cases hL9 : L = 9
  · -- L = 9: no rule fires in buildInSectorPure, posCell = [], negCell = []
    have hbmNil : buildInSectorPure d link i rules281.toList = ([], []) := by
      apply buildInSectorPure_nil_of_ne_nU
      intro p hp
      have hv := rules281_mem_valid p hp
      simp only [validRulePure, Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [hLEq]; omega
    rw [hbmNil, hL9]
    simp [getPosSub, getNegSub, narrowShiftCliques, evalCliquesSum, sumCliquesMax, evalOutList, evalInstListLocal, SecMutex]
  · have hL8 : L ≤ 8 := by omega
    rw [getPosSub_buildPosSubTable281 hL59.1 hL8 hlp59 hln59,
        getNegSub_buildNegSubTable281 hL59.1 hL8 hlp59 hln59]
    -- Show `bm` reduces to `(rulesPosAt L, rulesNegAt L)`
    have hbmSplit :
        evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 =
          evalInstListLocal α (buildInSectorPure d link i (rulesPosAt L)).1 ∧
        evalInstListLocal α (buildInSectorPure d link i rules281.toList).2 =
          evalInstListLocal α (buildInSectorPure d link i (rulesNegAt L)).2 ∧
        (∀ p ∈ rulesPosAt L, validRulePure p = true ∧ isPosWeight p.weight = true) ∧
        (∀ p ∈ rulesNegAt L, isNegWeight p.weight = true) := by
      rw [rules281_toList_eq_buckets]
      repeat rw [buildInSectorPure_append]
      rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 by omega) with hL | hL | hL | hL
      · have hP := buildInSectorPure_pos_le_raw (L := 5) hd5 hlen h59 hα hi (hLEq.trans hL) rulesPos5
          (fun p hp => (hm.1.1.1.1.1.1 p hp).2) (fun p hp => (hm.1.1.1.1.1.1 p hp).1.2)
        have hN := buildInSectorPure_neg_ge_raw (L := 5) hd5 hlen h59 hα hi rulesNeg5
          (fun p hp => (hm.1.1.1.1.1.2 p hp).1.2)
        rw [buildInSectorPure_nil_of_ne_nU d link i rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; rw [hLEq]; omega)]
        rw [hL, rulesPosAt, rulesNegAt]
        exact ⟨by simp [hP.1, hN.1], by simp [hP.1, hN.1],
               fun p hp => ⟨(hm.1.1.1.1.1.1 p hp).2, (hm.1.1.1.1.1.1 p hp).1.2⟩,
               fun p hp => (hm.1.1.1.1.1.2 p hp).1.2⟩
      · have hP := buildInSectorPure_pos_le_raw (L := 6) hd5 hlen h59 hα hi (hLEq.trans hL) rulesPos6
          (fun p hp => (hm.1.1.1.1.2 p hp).2) (fun p hp => (hm.1.1.1.1.2 p hp).1.2)
        have hN := buildInSectorPure_neg_ge_raw (L := 6) hd5 hlen h59 hα hi rulesNeg6
          (fun p hp => (hm.1.1.1.2 p hp).1.2)
        rw [buildInSectorPure_nil_of_ne_nU d link i rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; rw [hLEq]; omega)]
        rw [hL, rulesPosAt, rulesNegAt]
        exact ⟨by simp [hP.1, hN.1], by simp [hP.1, hN.1],
               fun p hp => ⟨(hm.1.1.1.1.2 p hp).2, (hm.1.1.1.1.2 p hp).1.2⟩,
               fun p hp => (hm.1.1.1.2 p hp).1.2⟩
      · have hP := buildInSectorPure_pos_le_raw (L := 7) hd5 hlen h59 hα hi (hLEq.trans hL) rulesPos7
          (fun p hp => (hm.1.1.2 p hp).2) (fun p hp => (hm.1.1.2 p hp).1.2)
        have hN := buildInSectorPure_neg_ge_raw (L := 7) hd5 hlen h59 hα hi rulesNeg7
          (fun p hp => (hm.1.2 p hp).1.2)
        rw [buildInSectorPure_nil_of_ne_nU d link i rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; rw [hLEq]; omega)]
        rw [hL, rulesPosAt, rulesNegAt]
        exact ⟨by simp [hP.1, hN.1], by simp [hP.1, hN.1],
               fun p hp => ⟨(hm.1.1.2 p hp).2, (hm.1.1.2 p hp).1.2⟩,
               fun p hp => (hm.1.2 p hp).1.2⟩
      · have hP := buildInSectorPure_pos_le_raw (L := 8) hd5 hlen h59 hα hi (hLEq.trans hL) rulesPos8
          (fun p hp => (hm.2 p hp).2) (fun p hp => (hm.2 p hp).1.2)
        rw [buildInSectorPure_nil_of_ne_nU d link i rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesPos7 (fun p hp => by have := (hm.1.1.2 p hp).1.1; rw [hLEq]; omega),
            buildInSectorPure_nil_of_ne_nU d link i rulesNeg7 (fun p hp => by have := (hm.1.2 p hp).1.1; rw [hLEq]; omega)]
        rw [hL]; simp only [rulesPosAt, rulesNegAt]
        exact ⟨by simp [buildInSectorPure], by simp [hP.1, buildInSectorPure],
               fun p hp => ⟨(hm.2 p hp).2, (hm.2 p hp).1.2⟩,
               fun _ hp => by cases hp⟩
    obtain ⟨hbm1, hbm2, hPosMeta, hNegMeta⟩ := hbmSplit
    have hv0_0 : shiftVal d i (valAt d link α) 0 = L := by
      rw [shiftVal_spoke hd0, Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_spoke hlen hi, hLEq]
    have hv0_1 : shiftVal d i (valAt d link α) 1 = ln := by
      rw [shiftVal_spoke (show 1 < d by omega), show 1 + i = i + 1 by omega, valAt_spoke hlen hip1, hlnEq]
    have hv0_m1 : shiftVal d i (valAt d link α) (d - 1) = lp := by
      rw [shiftVal_spoke (show d - 1 < d by omega), show d - 1 + i = i + d - 1 by omega, valAt_spoke hlen him1, hlpEq]
    have hr2_0 : valAtR2 d link i α 0 = L := (valAtR2_lt_5d (by omega)).trans hv0_0
    have hr2_1 : valAtR2 d link i α 1 = ln := (valAtR2_lt_5d (by omega)).trans hv0_1
    have hr2_m1 : valAtR2 d link i α (d - 1) = lp := (valAtR2_lt_5d (by omega)).trans hv0_m1
    -- Positive side
    have hposRaw : evalInstListLocal α (buildInSectorPure d link i (rulesPosAt L)).1 ≤
        (evalInSec (valAtR2 d link i α) (rawPos281 d L) : Int) :=
      (buildInSectorPure_pos_le_raw hd5 hlen h59 hα hi hLEq (rulesPosAt L)
        (fun p hp => (hPosMeta p hp).1) (fun p hp => (hPosMeta p hp).2)).2
    have hnar3P := (narrowInSec3_sound hr2_0 hr2_1 hr2_m1 (rawPos281 d L)).1
    have hcol := collapseR2Rules_sound (v1 := valAtR2 d link i α) (v2 := shiftVal d i (valAt d link α))
      (fun k hk => valAtR2_lt_5d hk) (narrowInSec3 d lp L ln (rawPos281 d L))
    have hclqEval := buildMutexCliques_eval (shiftVal d i (valAt d link α)) (collapseR2Rules d (narrowInSec3 d lp L ln (rawPos281 d L)))
    have hclqMut := buildMutexCliques_mutex (shiftVal d i (valAt d link α)) (collapseR2Rules d (narrowInSec3 d lp L ln (rawPos281 d L)))
    have hclqLt := buildMutexCliques_lt hcol.2
    have hnarSh := narrowShiftCliques_sound hd0 hi hvSp (posSubCell281 d L lp ln) hclqLt hclqMut
    have hclqMax := evalCliquesSum_le_sumCliquesMax (v := shiftVal d i (valAt d link α)) hclqMut
    -- Negative side
    have hnegRaw : (evalInSec (shiftVal d i (valAt d link α)) (rawNeg281 d L) : Int) ≤
        evalInstListLocal α (buildInSectorPure d link i (rulesNegAt L)).2 :=
      (buildInSectorPure_neg_ge_raw (L := L) hd5 hlen h59 hα hi (rulesNegAt L) hNegMeta).2
    have hnar3N := narrowInSec3_sound hv0_0 hv0_1 hv0_m1 (rawNeg281 d L)
    have hnegLt : ∀ r ∈ negSubCell281 d L lp ln, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d := by
      intro r hr cs hcs c hc
      obtain ⟨r0, hr0, cs0, hcs0, hc0⟩ := hnar3N.2 r hr cs hcs c hc
      rw [rawNeg281, List.mem_filterMap] at hr0
      obtain ⟨p, _, hcomp⟩ := hr0
      exact compileInAtDegSigned_neg_lt hd5 (by omega) p hcomp cs0 hcs0 c hc0
    have hnegSh : ((match negSubCell281 d L lp ln with | [] => ([], 0) | _ => narrowShiftNegToOut d i link (negSubCell281 d L lp ln) 0).2 +
        evalOutList (valAt d link α) (match negSubCell281 d L lp ln with | [] => ([], 0) | _ => narrowShiftNegToOut d i link (negSubCell281 d L lp ln) 0).1) ≤
        evalInSec (shiftVal d i (valAt d link α)) (negSubCell281 d L lp ln) := by
      cases hn : negSubCell281 d L lp ln with
      | nil => simp [evalOutList, evalInSec]
      | cons r0 rs0 =>
        have hns := narrowShiftNegToOut_sound hd0 hi hvSp (r0 :: rs0) 0 (hn ▸ hnegLt)
        simpa [Nat.zero_add] using hns
    have hnegEq : evalInSec (shiftVal d i (valAt d link α)) (negSubCell281 d L lp ln) =
        evalInSec (shiftVal d i (valAt d link α)) (rawNeg281 d L) := hnar3N.1
    rw [hbm1, hbm2]
    refine ⟨?_, hnarSh.2, ?_, ?_⟩
    · rw [hnarSh.1]; unfold posSubCell281; rw [hclqEval]; omega
    · have h1 : evalCliquesSum (shiftVal d i (valAt d link α)) (posSubCell281 d L lp ln) ≤
          sumCliquesMax (posSubCell281 d L lp ln) 0 := hclqMax
      unfold posSubCell281 at h1 ⊢; rw [hclqEval] at h1; omega
    · omega

/-! ## 4. `Nat`-Shifted Signed Sector Solver Soundness (`mkLargeSecSigned`, `solvePredBBSigned`) -/

def evalSSecT (isLarge : Bool) (v : Nat → Nat) : SSecT → Nat
  | (capS, _, _, clqs, negRem, negRs) =>
      if isLarge then min (evalClqsT v clqs + (negRem - evalOutListT v negRs)) capS
      else evalClqsT v clqs

def evalSSecsT (isLarge : Bool) (v : Nat → Nat) : List SSecT → Nat
  | [] => 0
  | s :: rest => evalSSecT isLarge v s + evalSSecsT isLarge v rest

def ssecUB (isLarge : Bool) (capS : Nat) (clqs : List ClqT) (negRem : Nat) : Nat :=
  if isLarge then
    let raw := sumClqsMaxT clqs 0 + negRem
    if Nat.ble raw capS then raw else capS
  else sumClqsMaxT clqs 0

private theorem ssecUB_forced (capS : Nat) :
    ssecUB true capS [(0, [(capS, [[]])])] 0 = capS := by
  cases capS with
  | zero => rfl
  | succ c' =>
    have h1 : Nat.blt 0 (c' + 1) = true := Nat.blt_eq.mpr (Nat.zero_lt_succ c')
    have h2 : Nat.ble (c' + 1) (c' + 1) = true := Nat.ble_eq.mpr (Nat.le_refl _)
    simp [ssecUB, sumClqsMaxT, maxRuleW, h1, h2]

def SSecOk (d : Nat) (isLarge : Bool) (v : Nat → Nat) (s : SSecT) : Prop :=
  let (capS, sm, ub, clqs, negRem, negRs) := s
  ClqsTOk d sm v clqs ∧
  AllOutMaskOk d negRs ∧
  (∀ p ∈ negRs, varMaskOk d sm p.2.2) ∧
  (isLarge = true → evalOutListT v negRs ≤ negRem) ∧
  (isLarge = false → negRem = 0 ∧ negRs = []) ∧
  ub = ssecUB isLarge capS clqs negRem

def AllSSecsOk (d : Nat) (isLarge : Bool) (v : Nat → Nat) (secs : List SSecT) : Prop :=
  ∀ s ∈ secs, SSecOk d isLarge v s

theorem sumOutWeights_add :
    ∀ (ao : List OutRuleT) (acc : Nat), sumOutWeights ao acc = acc + sumOutWeights ao 0
  | [], acc => by simp [sumOutWeights]
  | (_, w, _) :: rest, acc => by
      simp only [sumOutWeights, Nat.zero_add]
      rw [sumOutWeights_add rest (acc + w), sumOutWeights_add rest w]; omega

theorem evalOutListT_le_sumOutWeights (v : Nat → Nat) :
    ∀ ao : List OutRuleT, evalOutListT v ao ≤ sumOutWeights ao 0
  | [] => Nat.le_refl 0
  | (_, w, cs) :: rest => by
      have ih := evalOutListT_le_sumOutWeights v rest
      simp only [evalOutListT, sumOutWeights, Nat.zero_add]
      rw [sumOutWeights_add rest w]
      cases evalCondIv v cs <;> simp <;> omega

theorem orOutMasks_mono :
    ∀ (ao : List OutRuleT) (acc c : Nat),
      Nat.land acc c ≠ 0 → Nat.land (orOutMasks ao acc) c ≠ 0
  | [], _, _, h => h
  | (om, _, _) :: rest, acc, c, h =>
      orOutMasks_mono rest (Nat.lor acc om) c (land_lor_left_ne_zero h)

theorem orOutMasks_ok {d : Nat} :
    ∀ (ao : List OutRuleT) (acc : Nat),
      AllOutMaskOk d ao →
      ∀ p ∈ ao, varMaskOk d (orOutMasks ao acc) p.2.2
  | [], _, _, _, hm => by cases hm
  | (om, w, cs) :: rest, acc, hok, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hpr
      · intro c hc
        exact orOutMasks_mono rest (Nat.lor acc om) (bitOf d c.1)
          (land_lor_right_ne_zero (hok (om, w, cs) List.mem_cons_self c hc))
      · exact orOutMasks_ok rest (Nat.lor acc om)
          (fun q hq => hok q (List.mem_cons_of_mem _ hq)) p hpr

theorem cancelInSecSigned_sound {d sm : Nat} (v : Nat → Nat) :
    ∀ (negR : List OutRuleT) (clqs : List ClqT),
      AllOutMaskOk d negR →
      ClqsTOk d sm v clqs →
      let p := cancelInSecSigned negR clqs
      AllOutMaskOk d p.1 ∧
      ClqsTOk d sm v p.2 ∧
      evalClqsT v p.2 + evalOutListT v negR = evalClqsT v clqs + evalOutListT v p.1
  | [], clqs, _, hclqs => ⟨(fun _ h => by cases h), hclqs, rfl⟩
  | (om, wOut, cs) :: rest, clqs, hneg, hclqs => by
      have h1 := cancelInClqsT_sound v cs om wOut clqs hclqs
      unfold cancelInSecSigned
      rcases hc1 : cancelInClqsT cs om wOut clqs with ⟨rem, clqs1⟩
      rw [hc1] at h1
      have h1a := h1.1; have h1c := h1.2.2
      dsimp only at h1a h1c ⊢
      have ih := cancelInSecSigned_sound v rest clqs1
        (fun p hp => hneg p (List.mem_cons_of_mem _ hp)) h1.2.1
      rcases hc2 : cancelInSecSigned rest clqs1 with ⟨rest2, clqs2⟩
      rw [hc2] at ih
      have ih3 := ih.2.2
      dsimp only at ih3 ⊢
      cases hrz : Nat.beq rem 0 with
      | true =>
        have hr0 : rem = 0 := Nat.eq_of_beq_eq_true hrz
        dsimp only
        refine ⟨ih.1, ih.2.1, ?_⟩
        simp only [evalOutListT]
        cases hev : evalCondIv v cs <;> simp only [hev, ite_true, Bool.false_eq_true, ite_false] at h1c ⊢ <;> omega
      | false =>
        dsimp only
        refine ⟨fun p hp => ?_, ih.2.1, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hpr
          · exact hneg (om, wOut, cs) List.mem_cons_self
          · exact ih.1 p hpr
        · simp only [evalOutListT]
          cases hev : evalCondIv v cs <;> simp only [hev, ite_true, Bool.false_eq_true, ite_false] at h1c ⊢ <;> omega

private theorem cancelOutInSigned_goSecs_sound {d : Nat} (v : Nat → Nat) (cs : List CondIv) (om : Nat) :
    ∀ (rem : Nat) (secs : List SSecT),
      AllSSecsOk d false v secs →
      let p := cancelOutInSigned.goSecs om cs rem secs
      p.1 ≤ rem ∧
      AllSSecsOk d false v p.2 ∧
      evalSSecsT false v p.2 + (if evalCondIv v cs then rem - p.1 else 0) = evalSSecsT false v secs
  | 0, secs, hok => by
      simp only [cancelOutInSigned.goSecs, Nat.sub_self, ite_self, Nat.add_zero]
      exact ⟨Nat.le_refl 0, hok, trivial⟩
  | rem + 1, [], _ => by
      simp only [cancelOutInSigned.goSecs, Nat.sub_self, ite_self, Nat.add_zero]
      exact ⟨Nat.le_refl _, (fun _ h => by cases h), trivial⟩
  | rem + 1, (cap, sm, ub, clqs, nr, nrs) :: rest, hok => by
      have hhead := hok (cap, sm, ub, clqs, nr, nrs) List.mem_cons_self
      have htail : AllSSecsOk d false v rest := fun s hs => hok s (List.mem_cons_of_mem _ hs)
      simp only [cancelOutInSigned.goSecs]
      cases hmask : Nat.beq (Nat.land sm om) om with
      | false =>
        dsimp only
        have ih := cancelOutInSigned_goSecs_sound v cs om (rem + 1) rest htail
        rcases hc2 : cancelOutInSigned.goSecs om cs (rem + 1) rest with ⟨rem2, rest2⟩
        rw [hc2] at ih
        have iha := ih.1; have ihc := ih.2.2
        dsimp only at iha ihc ⊢
        refine ⟨iha, fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hsr
          · exact hhead
          · exact ih.2.1 s hsr
        · simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false] at ihc ⊢; omega
      | true =>
        dsimp only
        have h1 := cancelInClqsT_sound v cs om (rem + 1) clqs hhead.1
        rcases hc1 : cancelInClqsT cs om (rem + 1) clqs with ⟨rem1, clqs1⟩
        rw [hc1] at h1
        have h1a := h1.1; have h1c := h1.2.2
        dsimp only at h1a h1c ⊢
        have ih := cancelOutInSigned_goSecs_sound v cs om rem1 rest htail
        rcases hc2 : cancelOutInSigned.goSecs om cs rem1 rest with ⟨rem2, rest2⟩
        rw [hc2] at ih
        have iha := ih.1; have ihc := ih.2.2
        dsimp only at iha ihc ⊢
        refine ⟨by omega, fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨h1.2.1, hhead.2.1, hhead.2.2.1, hhead.2.2.2.1, hhead.2.2.2.2.1, by unfold ssecUB; rfl⟩
          · exact ih.2.1 s hsr
        · simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false] at ihc ⊢
          cases hev : evalCondIv v cs <;> simp only [hev, ite_true, Bool.false_eq_true, ite_false] at h1c ihc ⊢ <;> omega

theorem cancelOutInSigned_sound {d : Nat} (v : Nat → Nat) :
    ∀ (ao : List OutRuleT) (secs : List SSecT),
      AllOutMaskOk d ao →
      AllSSecsOk d false v secs →
      let p := cancelOutInSigned ao secs
      AllOutMaskOk d p.1 ∧
      AllSSecsOk d false v p.2 ∧
      evalSSecsT false v p.2 + evalOutListT v ao = evalSSecsT false v secs + evalOutListT v p.1
  | [], secs, _, hok => ⟨(fun _ h => by cases h), hok, rfl⟩
  | (om, wOut, cs) :: rest, secs, haoOk, hsecsOk => by
      have h1 := cancelOutInSigned_goSecs_sound v cs om wOut secs hsecsOk
      unfold cancelOutInSigned
      rcases hc1 : cancelOutInSigned.goSecs om cs wOut secs with ⟨rem, secs1⟩
      rw [hc1] at h1
      have h1a := h1.1; have h1c := h1.2.2
      dsimp only at h1a h1c ⊢
      have ih := cancelOutInSigned_sound v rest secs1
        (fun p hp => haoOk p (List.mem_cons_of_mem _ hp)) h1.2.1
      rcases hc2 : cancelOutInSigned rest secs1 with ⟨rest2, secs2⟩
      rw [hc2] at ih
      have ih3 := ih.2.2
      dsimp only at ih3 ⊢
      cases hrz : Nat.beq rem 0 with
      | true =>
        have hr0 : rem = 0 := Nat.eq_of_beq_eq_true hrz
        dsimp only
        refine ⟨ih.1, ih.2.1, ?_⟩
        simp only [evalOutListT]
        cases hev : evalCondIv v cs <;> simp only [hev, ite_true, Bool.false_eq_true, ite_false] at h1c ⊢ <;> omega
      | false =>
        dsimp only
        refine ⟨fun p hp => ?_, ih.2.1, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hpr
          · exact haoOk (om, wOut, cs) List.mem_cons_self
          · exact ih.1 p hpr
        · simp only [evalOutListT]
          cases hev : evalCondIv v cs <;> simp only [hev, ite_true, Bool.false_eq_true, ite_false] at h1c ⊢ <;> omega

theorem mkLargeSecSigned_sound {d i : Nat} (hd0 : 0 < d) (hi : i < d)
    {link : List Nat} (hlen : link.length = d)
    {α : Nat → Nat} (cap : Nat) (posSub : List InClique) (negSub : List InRule)
    (hposLt : ∀ clq ∈ posSub, ∀ r ∈ clq, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d)
    (hposMut : SecMutex (shiftVal d i (valAt d link α)) posSub)
    (hnegLt : ∀ r ∈ negSub, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) :
    let v := valAt d link α
    let p := mkLargeSecSigned d i link cap posSub negSub
    let posNar := narrowShiftCliques d i link posSub
    let negP := match negSub with | [] => ([], 0) | _ => narrowShiftNegToOut d i link negSub 0
    SSecOk d true v p.1 ∧
    min ((evalCliquesSum v posNar : Int) - ((negP.2 + evalOutList v negP.1) : Int)) (cap : Int) + (p.2 : Int) ≤
      (evalSSecT true v p.1 : Int) := by
  dsimp only
  let v := valAt d link α
  have hvSp : ∀ u < d, v u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
  have hnsP := narrowShiftCliques_sound hd0 hi hvSp posSub hposLt hposMut
  unfold mkLargeSecSigned
  have hbody : ∀ (negOutR : List OutRule) (negInitLB : Nat),
      let res :=
        if (Nat.beq cap 0 && negOutR.isEmpty && Nat.beq negInitLB 0) = true then
          ((0, 0, 0, [], 0, []), 0)
        else
          let posClqs := narrowShiftCliques d i link posSub
          let (pm, posT) := tagClqs d posClqs
          let negT := tagOut d negOutR
          let (negT1, posT1) := match negT with | [] => (negT, posT) | _ => cancelInSecSigned negT posT
          let negRem1 := sumOutWeights negT1 0
          let sm := orOutMasks negT1 pm
          let negShift := negInitLB + negRem1
          let capShift := cap + negShift
          let sec : SSecT :=
            if Nat.ble capShift (sumForcedT posT1 0) then
              (capShift, 0, capShift, [(0, [(capShift, [[]])])], 0, [])
            else
              let raw := sumClqsMaxT posT1 0 + negRem1
              let ub := if Nat.ble raw capShift then raw else capShift
              (capShift, sm, ub, posT1, negRem1, negT1)
          (sec, negShift)
      SSecOk d true v res.1 ∧
      min ((evalCliquesSum v (narrowShiftCliques d i link posSub) : Int) -
        ((negInitLB + evalOutList v negOutR) : Int)) (cap : Int) + (res.2 : Int) ≤
        (evalSSecT true v res.1 : Int) := by
    intro negOutR negInitLB
    dsimp only
    by_cases htriv : (Nat.beq cap 0 && negOutR.isEmpty && Nat.beq negInitLB 0) = true
    · simp only [htriv, ite_true]
      rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at htriv
      obtain ⟨⟨hc0, hemp⟩, hlb0⟩ := htriv
      have hnoNil : negOutR = [] := by cases negOutR with | nil => rfl | cons _ _ => cases hemp
      subst hc0; subst hlb0; subst hnoNil
      refine ⟨?_, ?_⟩
      · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
                (fun _ => by simp [evalOutListT]), (fun h => by cases h), ?_⟩
        unfold ssecUB sumClqsMaxT; rfl
      · simp only [evalSSecT, evalClqsT, evalOutListT, evalOutList, ite_true, Nat.add_zero, Nat.min_self]
        omega
    · simp only [Bool.eq_false_iff.mpr htriv, Bool.false_eq_true, ite_false]
      have htP := tagClqs_sound d v (narrowShiftCliques d i link posSub) hnsP.2
      rcases htpEq : tagClqs d (narrowShiftCliques d i link posSub) with ⟨pm, posT⟩
      rw [htpEq] at htP; dsimp only at htP ⊢
      have htN := tagOut_sound d v negOutR
      let negT := tagOut d negOutR
      have hcan : AllOutMaskOk d (match negT with | [] => (negT, posT) | _ => cancelInSecSigned negT posT).1 ∧
          ClqsTOk d pm v (match negT with | [] => (negT, posT) | _ => cancelInSecSigned negT posT).2 ∧
          evalClqsT v (match negT with | [] => (negT, posT) | _ => cancelInSecSigned negT posT).2 + evalOutListT v negT =
            evalClqsT v posT + evalOutListT v (match negT with | [] => (negT, posT) | _ => cancelInSecSigned negT posT).1 := by
        cases hn : negT with
        | nil => exact ⟨(fun _ h => by cases h), htP.2, rfl⟩
        | cons r0 rs0 =>
          have hc := cancelInSecSigned_sound v (r0 :: rs0) posT (hn ▸ htN.2) htP.2
          exact hc
      rcases hcanEq : (match negT with | [] => (negT, posT) | _ => cancelInSecSigned negT posT) with ⟨negT1, posT1⟩
      have hcanEq' : (match tagOut d negOutR with | [] => (tagOut d negOutR, posT) | _ => cancelInSecSigned (tagOut d negOutR) posT) = (negT1, posT1) := hcanEq
      rw [hcanEq] at hcan; rw [hcanEq'] at ⊢; dsimp only at hcan ⊢
      obtain ⟨hnegT1Ok, hposT1Ok, hcanId⟩ := hcan
      have hnegLe : evalOutListT v negT1 ≤ sumOutWeights negT1 0 := evalOutListT_le_sumOutWeights v negT1
      let negRem1 := sumOutWeights negT1 0
      let sm := orOutMasks negT1 pm
      have hposT1Sm : ClqsTOk d sm v posT1 := by
        intro p hp
        obtain ⟨h1, h2, h3⟩ := hposT1Ok p hp
        exact ⟨h1, h2, fun r hr cs hcs c hc => orOutMasks_mono negT1 pm (bitOf d c.1) (h3 r hr cs hcs c hc)⟩
      have hnegT1Sm : ∀ p ∈ negT1, varMaskOk d sm p.2.2 := orOutMasks_ok negT1 pm hnegT1Ok
      let negShift := negInitLB + negRem1
      let capShift := cap + negShift
      have hvalShift : min ((evalCliquesSum v (narrowShiftCliques d i link posSub) : Int) -
          ((negInitLB + evalOutList v negOutR) : Int)) (cap : Int) + (negShift : Int) =
          (min (evalClqsT v posT1 + (negRem1 - evalOutListT v negT1)) capShift : Int) := by
        have h1 : (evalCliquesSum v (narrowShiftCliques d i link posSub) : Int) = (evalClqsT v posT : Int) := by
          rw [htP.1]
        have h2 : (evalOutList v negOutR : Int) = (evalOutListT v negT : Int) := by
          rw [htN.1]
        rw [h1, h2]
        dsimp only [negShift, capShift, negRem1]
        omega
      by_cases hfc : Nat.ble capShift (sumForcedT posT1 0) = true
      · have hfc' : Nat.ble (cap + (negInitLB + sumOutWeights negT1 0)) (sumForcedT posT1 0) = true := hfc
        simp only [hfc', ite_true]
        refine ⟨?_, ?_⟩
        · refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ => Nat.zero_le 0), (fun h => by cases h), (ssecUB_forced capShift).symm⟩
          intro p hp; rcases List.mem_singleton.mp hp with rfl
          refine ⟨⟨(fun _ _ h => by cases h), trivial⟩, ?_, ?_⟩
          · intro r hr cs hcs c hc; rcases List.mem_singleton.mp hr with rfl; rcases List.mem_singleton.mp hcs with rfl; cases hc
          · intro r hr cs hcs c hc; rcases List.mem_singleton.mp hr with rfl; rcases List.mem_singleton.mp hcs with rfl; cases hc
        · change min ((evalCliquesSum v (narrowShiftCliques d i link posSub) : Int) -
              ((negInitLB + evalOutList v negOutR) : Int)) (cap : Int) + (negShift : Int) ≤ _
          rw [hvalShift]
          simp only [evalSSecT, evalClqsT, evalInSec, evalBrs, evalCondIv, evalOutListT, ite_true, Nat.add_zero, Nat.sub_zero, Nat.min_self]
          omega
      · have hfc' : Nat.ble (cap + (negInitLB + sumOutWeights negT1 0)) (sumForcedT posT1 0) = false := Bool.eq_false_iff.mpr hfc
        simp only [hfc', Bool.false_eq_true, ite_false]
        refine ⟨?_, ?_⟩
        · exact ⟨hposT1Sm, hnegT1Ok, hnegT1Sm, (fun _ => hnegLe), (fun h => by cases h), rfl⟩
        · change min ((evalCliquesSum v (narrowShiftCliques d i link posSub) : Int) -
              ((negInitLB + evalOutList v negOutR) : Int)) (cap : Int) + (negShift : Int) ≤ _
          rw [hvalShift]
          simp only [evalSSecT, ite_true]
          dsimp only [negShift, capShift, negRem1]
          omega
  cases negSub with
  | nil => exact hbody [] 0
  | cons r0 rs0 =>
    dsimp only
    rcases narrowShiftNegToOut d i link (r0 :: rs0) 0 with ⟨a, b⟩
    exact hbody a b

private theorem narrowOutMaskT_varMask {d : Nat} {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) (sm : Nat) :
    ∀ (ao : List OutRuleT) (acc : Nat),
      (∀ p ∈ ao, varMaskOk d sm p.2.2) →
      ∀ p ∈ (narrowOutMaskT x (bitOf d x) nm ao acc).1, varMaskOk d sm p.2.2
  | [], _, _, _, hm => by cases hm
  | (om, w, cs) :: rest, acc, hok, p, hp => by
      have hhead : varMaskOk d sm cs := hok (om, w, cs) List.mem_cons_self
      have htail := fun q hq => hok q (List.mem_cons_of_mem _ hq)
      unfold narrowOutMaskT at hp
      cases hz : Nat.beq (Nat.land om (bitOf d x)) 0 with
      | true =>
        rw [hz] at hp; dsimp only at hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact hhead
        · exact narrowOutMaskT_varMask hvx hnm31 hnm sm rest acc htail p hpr
      | false =>
        rw [hz] at hp; dsimp only at hp
        have hc := narrowCondsMask_sound hvx hnm31 hnm cs
        cases hnr : narrowCondsMask x nm cs <;> rw [hnr] at hc hp
        · exact narrowOutMaskT_varMask hvx hnm31 hnm sm rest acc htail p hp
        · rename_i cs2
          cases cs2 with
          | nil => exact narrowOutMaskT_varMask hvx hnm31 hnm sm rest (acc + w) htail p hp
          | cons hd tl =>
            dsimp only at hp
            rcases List.mem_cons.mp hp with rfl | hpr
            · intro c hcMem; exact hhead c (hc.2 c hcMem)
            · exact narrowOutMaskT_varMask hvx hnm31 hnm sm rest acc htail p hpr

theorem narrowSSecsMaskT_sound {d : Nat} {isLarge : Bool} {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) :
    ∀ secs : List SSecT, AllSSecsOk d isLarge v secs →
      (if isLarge then evalSSecsT true v secs ≤ evalSSecsT true v (narrowSSecsMaskT true x (bitOf d x) nm secs)
       else evalSSecsT false v (narrowSSecsMaskT false x (bitOf d x) nm secs) = evalSSecsT false v secs) ∧
      AllSSecsOk d isLarge v (narrowSSecsMaskT isLarge x (bitOf d x) nm secs)
  | [], _ => ⟨by cases isLarge <;> simp [narrowSSecsMaskT, evalSSecsT], fun _ h => by cases h⟩
  | (capS, sm, ub, clqs, negRem, negRs) :: rest, hok => by
      have hhead := hok (capS, sm, ub, clqs, negRem, negRs) List.mem_cons_self
      obtain ⟨hclqsOk, hnegOk, hnegSm, hnegLe, hsmallEmpty, hubEq⟩ := hhead
      have ih := narrowSSecsMaskT_sound (isLarge := isLarge) hvx hnm31 hnm rest
        (fun s hs => hok s (List.mem_cons_of_mem _ hs))
      unfold narrowSSecsMaskT
      cases hz : Nat.beq (Nat.land sm (bitOf d x)) 0 with
      | true =>
        dsimp only
        refine ⟨?_, fun s hs => ?_⟩
        · cases isLarge with
          | true => simp only [ite_true] at ih ⊢; simp only [evalSSecsT]; omega
          | false => simp only [Bool.false_eq_true, ite_false] at ih ⊢; simp only [evalSSecsT, ih.1]
        · rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨hclqsOk, hnegOk, hnegSm, hnegLe, hsmallEmpty, hubEq⟩
          · exact ih.2 s hsr
      | false =>
        dsimp only
        have hnc := narrowClqsT_sound hvx hnm31 hnm clqs hclqsOk
        cases isLarge with
        | false =>
          dsimp only at ih ⊢
          refine ⟨?_, fun s hs => ?_⟩
          · simp only [Bool.false_eq_true, ite_false] at ih ⊢
            simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false, hnc.1, ih.1]
          · rcases List.mem_cons.mp hs with rfl | hsr
            · exact ⟨hnc.2, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h),
                     (fun _ => ⟨rfl, rfl⟩), (by unfold ssecUB; rfl)⟩
            · exact ih.2 s hsr
        | true =>
          dsimp only at ih ⊢
          have hnegLeT : evalOutListT v negRs ≤ negRem := hnegLe rfl
          have hstepTrue : ∀ (negRs' : List OutRuleT) (newlyForced : Nat),
              newlyForced + evalOutListT v negRs' = evalOutListT v negRs →
              AllOutMaskOk d negRs' →
              (∀ q ∈ negRs', varMaskOk d sm q.2.2) →
              (evalSSecsT true v ((capS, sm, ub, clqs, negRem, negRs) :: rest) ≤
                evalSSecsT true v
                  ((match Nat.ble capS (sumForcedT (narrowClqsT x (bitOf d x) nm clqs) 0) with
                    | true => (capS, 0, capS, [(0, [(capS, [[]])])], 0, [])
                    | false =>
                        let raw := sumClqsMaxT (narrowClqsT x (bitOf d x) nm clqs) 0 + (negRem - newlyForced)
                        let ub' := if Nat.ble raw capS then raw else capS
                        (capS, sm, ub', narrowClqsT x (bitOf d x) nm clqs, negRem - newlyForced, negRs')) ::
                   narrowSSecsMaskT true x (bitOf d x) nm rest)) ∧
              AllSSecsOk d true v
                ((match Nat.ble capS (sumForcedT (narrowClqsT x (bitOf d x) nm clqs) 0) with
                  | true => (capS, 0, capS, [(0, [(capS, [[]])])], 0, [])
                  | false =>
                      let raw := sumClqsMaxT (narrowClqsT x (bitOf d x) nm clqs) 0 + (negRem - newlyForced)
                      let ub' := if Nat.ble raw capS then raw else capS
                      (capS, sm, ub', narrowClqsT x (bitOf d x) nm clqs, negRem - newlyForced, negRs')) ::
                 narrowSSecsMaskT true x (bitOf d x) nm rest) := by
            intro negRs' newlyForced hno1 hno2 hno3
            cases hcap : Nat.ble capS (sumForcedT (narrowClqsT x (bitOf d x) nm clqs) 0) with
            | true =>
              dsimp only
              refine ⟨?_, fun s hs => ?_⟩
              · simp only [ite_true] at ih
                simp only [evalSSecsT, evalSSecT, ite_true, evalClqsT, evalInSec, evalBrs, evalCondIv, evalOutListT, Nat.add_zero, Nat.sub_zero, Nat.min_self]
                have hmin : min (evalClqsT v clqs + (negRem - evalOutListT v negRs)) capS ≤ capS := Nat.min_le_right _ _
                omega
              · rcases List.mem_cons.mp hs with rfl | hsr
                · refine ⟨?_, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ => Nat.zero_le 0), (fun h => by cases h), (ssecUB_forced capS).symm⟩
                  intro p hp; rcases List.mem_singleton.mp hp with rfl
                  refine ⟨⟨(fun _ _ h => by cases h), trivial⟩, ?_, ?_⟩
                  · intro r hr cs hcs c hc; rcases List.mem_singleton.mp hr with rfl; rcases List.mem_singleton.mp hcs with rfl; cases hc
                  · intro r hr cs hcs c hc; rcases List.mem_singleton.mp hr with rfl; rcases List.mem_singleton.mp hcs with rfl; cases hc
                · exact ih.2 s hsr
            | false =>
              dsimp only
              refine ⟨?_, fun s hs => ?_⟩
              · simp only [ite_true] at ih
                simp only [evalSSecsT, evalSSecT, ite_true, hnc.1]
                have hsubEq : negRem - newlyForced - evalOutListT v negRs' = negRem - evalOutListT v negRs := by omega
                rw [hsubEq]; omega
              · rcases List.mem_cons.mp hs with rfl | hsr
                · exact ⟨hnc.2, hno2, hno3, (fun _ => by omega), (fun h => by cases h), rfl⟩
                · exact ih.2 s hsr
          cases hn : negRs with
          | nil =>
            simp only [ite_true]
            have hres := hstepTrue [] 0 (by rw [hn]; simp [evalOutListT]) (fun _ h => by cases h) (fun _ h => by cases h)
            rwa [hn] at hres
          | cons r0 rs0 =>
            simp only [ite_true]
            have h1 := narrowOutMaskT_sound (d := d) hvx hnm31 hnm (r0 :: rs0) 0 (hn ▸ hnegOk)
            have h2 := narrowOutMaskT_varMask (d := d) hvx hnm31 hnm sm (r0 :: rs0) 0 (hn ▸ hnegSm)
            simp only [Nat.zero_add] at h1
            rcases hne : narrowOutMaskT x (bitOf d x) nm (r0 :: rs0) 0 with ⟨nr', nf⟩
            rw [hne] at h1 h2; dsimp only at h1 h2 ⊢
            have hres := hstepTrue nr' nf (hn.symm ▸ h1.1) h1.2 h2
            rwa [hn] at hres

theorem sumSSecUBs_add :
    ∀ (secs : List SSecT) (acc : Nat), sumSSecUBs secs acc = acc + sumSSecUBs secs 0
  | [], acc => by simp [sumSSecUBs]
  | (_, _, ub, _, _, _) :: rest, acc => by
      simp only [sumSSecUBs, Nat.zero_add]
      rw [sumSSecUBs_add rest (acc + ub), sumSSecUBs_add rest ub]; omega

theorem evalSSecsT_le_sumSSecUBs {d : Nat} (isLarge : Bool) (v : Nat → Nat) :
    ∀ secs : List SSecT, AllSSecsOk d isLarge v secs → evalSSecsT isLarge v secs ≤ sumSSecUBs secs 0
  | [], _ => Nat.le_refl 0
  | (capS, sm, ub, clqs, negRem, negRs) :: rest, hok => by
      obtain ⟨hclqsOk, _, _, _, _, hubEq⟩ := hok (capS, sm, ub, clqs, negRem, negRs) List.mem_cons_self
      have h1 := evalClqsT_le_sumClqsMaxT clqs hclqsOk
      have ih := evalSSecsT_le_sumSSecUBs isLarge v rest (fun s hs => hok s (List.mem_cons_of_mem _ hs))
      simp only [evalSSecsT, evalSSecT, sumSSecUBs, Nat.zero_add]
      rw [sumSSecUBs_add rest, hubEq]
      unfold ssecUB
      cases isLarge with
      | false => simp only [Bool.false_eq_true, ite_false]; omega
      | true =>
        simp only [ite_true]
        have hml := Nat.min_le_left (evalClqsT v clqs + (negRem - evalOutListT v negRs)) capS
        have hmr := Nat.min_le_right (evalClqsT v clqs + (negRem - evalOutListT v negRs)) capS
        cases hb : Nat.ble (sumClqsMaxT clqs 0 + negRem) capS with
        | true => simp only [ite_true]; have := Nat.ble_eq.mp hb; omega
        | false => simp only [Bool.false_eq_true, ite_false]; omega

theorem solvePredBBSigned_sound {v : Nat → Nat} (hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9)
    (d : Nat) (isLarge : Bool) (needBonus threshBase : Nat) :
    ∀ (fuel : Nat) (dom : List (Nat × Nat)) (outLB : Nat)
      (ao : List OutRuleT) (secs : List SSecT) (fbs : List FbT),
      domSat v dom →
      AllOutMaskOk d ao →
      AllSSecsOk d isLarge v secs →
      FbsTOk d v fbs →
      solvePredBBSigned d isLarge needBonus threshBase fuel dom outLB ao secs fbs = true →
      needBonus + evalSSecsT isLarge v secs ≤ threshBase + outLB + evalOutListT v ao
  | 0, _, _, _, _, _, _, _, _, _, hOk => by cases hOk
  | fuel + 1, dom, outLB, ao, secs, fbs, hDom, hAoOk, hSecsOk, hFbsOk, hOk => by
      unfold solvePredBBSigned at hOk
      cases hleaf : Nat.ble (needBonus + sumSSecUBs secs 0) (threshBase + outLB) with
      | true =>
        have hle := evalSSecsT_le_sumSSecUBs isLarge v secs hSecsOk
        have hbl := Nat.ble_eq.mp hleaf
        omega
      | false =>
        rw [hleaf] at hOk
        dsimp only at hOk
        have hStep : ∀ (x nm : Nat), nm ≤ 31 → inMask nm (v x) = true →
            (match Nat.beq nm 0 with
             | true => true
             | false =>
                 let xBit := bitOf d x
                 match narrowFbsMaskT x xBit nm fbs [] with
                 | none => true
                 | some nfbs =>
                     let ndom := setDom x nm dom
                     let (nao, noutLB) :=
                       match ao with
                       | [] => ([], outLB)
                       | _ => narrowOutMaskT x xBit nm ao outLB
                     let nsecs := narrowSSecsMaskT isLarge x xBit nm secs
                     let (nao2, nsecs2) :=
                       match isLarge with
                       | true => (nao, nsecs)
                       | false =>
                           match nao with
                           | [] => (nao, nsecs)
                           | _ => cancelOutInSigned nao nsecs
                     solvePredBBSigned d isLarge needBonus threshBase fuel ndom noutLB nao2 nsecs2 nfbs) = true →
            needBonus + evalSSecsT isLarge v secs ≤ threshBase + outLB + evalOutListT v ao := by
          intro x nm hnm31 hnmT hS
          cases hnz : Nat.beq nm 0 with
          | true =>
            have h0 : nm = 0 := Nat.eq_of_beq_eq_true hnz
            subst h0; rw [inMask_zero] at hnmT; cases hnmT
          | false =>
            rw [hnz] at hS; dsimp only at hS
            have hnf := narrowFbsMaskT_sound (d := d) (hv59 x) hnm31 hnmT fbs [] hFbsOk (fun _ h => by cases h)
            cases hfb : narrowFbsMaskT x (bitOf d x) nm fbs [] with
            | none => rw [hfb] at hnf; exact False.elim hnf
            | some nfbs =>
              rw [hfb] at hnf hS; dsimp only at hS
              have hndom := domSat_setDom hDom hnmT hnm31
              have hno : let p := match ao with | [] => ([], outLB) | _ => narrowOutMaskT x (bitOf d x) nm ao outLB
                  p.2 + evalOutListT v p.1 = outLB + evalOutListT v ao ∧ AllOutMaskOk d p.1 := by
                cases hao : ao with
                | nil => exact ⟨rfl, fun _ h => by cases h⟩
                | cons r0 rs0 => exact narrowOutMaskT_sound (d := d) (hv59 x) hnm31 hnmT (r0 :: rs0) outLB (hao ▸ hAoOk)
              rcases hnoEq : (match ao with | [] => ([], outLB) | _ => narrowOutMaskT x (bitOf d x) nm ao outLB) with ⟨nao, noutLB⟩
              rw [hnoEq] at hno hS; dsimp only at hno hS
              have hns := narrowSSecsMaskT_sound (d := d) (isLarge := isLarge) (hv59 x) hnm31 hnmT secs hSecsOk
              let nsecs := narrowSSecsMaskT isLarge x (bitOf d x) nm secs
              cases isLarge with
              | true =>
                simp only [ite_true] at hns; dsimp only at hS
                have hrec := solvePredBBSigned_sound hv59 d true needBonus threshBase fuel
                  (setDom x nm dom) noutLB nao nsecs nfbs hndom hno.2 hns.2 hnf hS
                have hns1 := hns.1; have hno1 := hno.1
                dsimp only [nsecs] at hrec; omega
              | false =>
                simp only [Bool.false_eq_true, ite_false] at hns; dsimp only at hS
                have hns1 := hns.1; have hno1 := hno.1
                cases nao with
                | nil =>
                  dsimp only at hS
                  have hrec := solvePredBBSigned_sound hv59 d false needBonus threshBase fuel
                    (setDom x nm dom) noutLB [] nsecs nfbs hndom hno.2 hns.2 hnf hS
                  dsimp only [nsecs] at hrec; omega
                | cons r0 rs0 =>
                  dsimp only at hS
                  have hco := cancelOutInSigned_sound v (r0 :: rs0) nsecs hno.2 hns.2
                  rcases hcoEq : cancelOutInSigned (r0 :: rs0) nsecs with ⟨nao2, nsecs2⟩
                  rw [hcoEq] at hco hS
                  have hco3 := hco.2.2
                  dsimp only [nsecs] at hco3 hS
                  have hrec := solvePredBBSigned_sound hv59 d false needBonus threshBase fuel
                    (setDom x nm dom) noutLB nao2 nsecs2 nfbs hndom hco.1 hco.2.1 hnf hS
                  omega
        cases hu : findUnitFbT fbs with
        | some c =>
          rcases c with ⟨x, lo, hi⟩
          rw [hu] at hOk; dsimp only at hOk
          obtain ⟨fm, hmem⟩ := findUnitFbT_mem hu
          have hfbF : evalCondIv v [(x, lo, hi)] = false := (hFbsOk _ hmem).2
          have hcondF : (Nat.ble lo (v x) && Nat.ble (v x) hi) = false := by
            unfold evalCondIv at hfbF
            cases hb : (Nat.ble lo (v x) && Nat.ble (v x) hi) with
            | true => simp [hb, evalCondIv] at hfbF
            | false => rfl
          have hcmF : inMask (ivMask lo hi) (v x) = false := by
            rw [ivMask_spec (hv59 x).1 (hv59 x).2]; exact hcondF
          have hmp := mask_props (hDom x).2 (ivMask_le_31 lo hi) (hv59 x).1 (hv59 x).2
          have hnmT : inMask (Nat.land (getDom dom x) (31 - ivMask lo hi)) (v x) = true := by
            rw [hmp.2.2.2.1, (hDom x).1, hcmF]; rfl
          exact hStep x _ hmp.2.1 hnmT hOk
        | none =>
          rw [hu] at hOk; dsimp only at hOk
          cases hpc : pickBranchCandSigned d isLarge ao secs fbs with
          | none => rw [hpc] at hOk; cases hOk
          | some c =>
            rcases c with ⟨x, lo, hi⟩
            rw [hpc] at hOk; dsimp only at hOk
            have hmp := mask_props (hDom x).2 (ivMask_le_31 lo hi) (hv59 x).1 (hv59 x).2
            split at hOk
            · rename_i h1
              cases hcm : inMask (ivMask lo hi) (v x) with
              | true =>
                have hnm1 : inMask (Nat.land (getDom dom x) (ivMask lo hi)) (v x) = true := by
                  rw [hmp.2.2.1, (hDom x).1, hcm]; rfl
                exact hStep x _ hmp.1 hnm1 h1
              | false =>
                have hnm2 : inMask (Nat.land (getDom dom x) (31 - ivMask lo hi)) (v x) = true := by
                  rw [hmp.2.2.2.1, (hDom x).1, hcm]; rfl
                exact hStep x _ hmp.2.1 hnm2 hOk
            · cases hOk

/-! ## 5. `KarpPure281` Sector Bound, Canonical Prefix Enumerator, & `signedH9_extract` -/

/-- Exact 5-gram signed sector bound on the canonical 10-gon window (`KarpPure281.karp_c0..c3_ok`). -/
theorem karp_281_sector_bound_10 {a b c dd e : Nat}
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : dd ≤ 4) (he : e ≤ 4)
    {α10 : Nat → Nat} (hα : ∀ vc, 5 ≤ α10 vc ∧ α10 vc ≤ 9) :
    let link10 : List Nat := [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
    let bm := buildInSectorPure 10 link10 2 rules281.toList
    evalInstListLocal α10 bm.1 - evalInstListLocal α10 bm.2 ≤ (cp5Nat281 a b c dd e : Int) := by
  dsimp only
  let link10 : List Nat := [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
  have hlen10 : link10.length = 10 := rfl
  have h59_10 : ∀ u < 10, 5 ≤ link10.getD u 0 ∧ link10.getD u 0 ≤ 9 := by
    intro u hu
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [link10]; try omega)
  by_cases hc4 : c = 4
  · subst hc4
    have hnil : buildInSectorPure 10 link10 2 rules281.toList = ([], []) := by
      apply buildInSectorPure_nil_of_ne_nU
      intro p hp
      have hv := rules281_mem_valid p hp
      simp only [validRulePure, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h2 : link10.getD 2 0 = 9 := rfl
      rw [h2]; omega
    rw [hnil]; simp [evalInstListLocal]
  · have hchk : KarpPure281.checkOne5Gram (posSubCell281 10 (c + 5) (b + 5) (dd + 5))
        (negSubCell281 10 (c + 5) (b + 5) (dd + 5)) a b c dd e = true := by
      have haM : a ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hbM : b ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hdM : dd ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have heM : e ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hkc : KarpPure281.checkKarpAtC c = true := by
        rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
        · exact KarpPure281.karp_c0_ok
        · exact KarpPure281.karp_c1_ok
        · exact KarpPure281.karp_c2_ok
        · exact KarpPure281.karp_c3_ok
      unfold KarpPure281.checkKarpAtC at hkc
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hkc b hbM) dd hdM) a haM) e heM
    have hsec := sector281_tables_sound (d := 10) (i := 2) (by omega) hlen10 h59_10 hα (by omega)
    have hget1 : link10.getD ((2 + 10 - 1) % 10) 5 = b + 5 := rfl
    have hget2 : link10.getD 2 5 = c + 5 := rfl
    have hget3 : link10.getD ((2 + 1) % 10) 5 = dd + 5 := rfl
    dsimp only at hsec
    rw [hget1, hget2, hget3,
        getPosSub_buildPosSubTable281 (by omega) (by omega) (by omega) (by omega),
        getNegSub_buildNegSubTable281 (by omega) (by omega) (by omega) (by omega)] at hsec
    obtain ⟨hPosLe, hPosMut, _, hNegGe⟩ := hsec
    let v := valAt 10 link10 α10
    have hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9 := valAt_bounds hlen10 h59_10 hα
    have hdom0 : domSat v [] := fun k => ⟨inMask_31 (hv59 k).1 (hv59 k).2, Nat.le_refl 31⟩
    unfold KarpPure281.checkOne5Gram at hchk
    dsimp only at hchk
    have htP := tagClqs_sound 10 v (narrowShiftCliques 10 2 link10 (posSubCell281 10 (c + 5) (b + 5) (dd + 5))) hPosMut
    rcases htpEq : tagClqs 10 (narrowShiftCliques 10 2 link10 (posSubCell281 10 (c + 5) (b + 5) (dd + 5))) with ⟨smP, tcP⟩
    rw [htpEq] at htP hchk; dsimp only at htP hchk
    have hnegShift : ∀ (negOut : List OutRule) (negLB : Nat),
        (negLB : Int) + (evalOutList v negOut : Int) ≤
          evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules281.toList).2 →
        (if Nat.ble (sumClqsMaxT tcP 0) (cp5Nat281 a b c dd e + negLB) = true then true
         else
           let sec0 : SSecT := (0, smP, sumClqsMaxT tcP 0, tcP, 0, [])
           let ao0 := tagOut 10 negOut
           let (ao1, secs1) := match ao0 with | [] => (ao0, [sec0]) | _ => cancelOutInSigned ao0 [sec0]
           if Nat.ble (sumSSecUBs secs1 0) (cp5Nat281 a b c dd e + negLB) = true then true
           else solvePredBBSigned 10 false 0 (cp5Nat281 a b c dd e) 40 [] negLB ao1 secs1 []) = true →
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules281.toList).1 -
          evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules281.toList).2 ≤
          (cp5Nat281 a b c dd e : Int) := by
      intro negOut negLB hNegGe' hchk'
      have hPosLeV : evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules281.toList).1 ≤
          (evalCliquesSum v (narrowShiftCliques 10 2 link10 (posSubCell281 10 (c + 5) (b + 5) (dd + 5))) : Int) := hPosLe
      have hclqLe : evalClqsT v tcP ≤ sumClqsMaxT tcP 0 := evalClqsT_le_sumClqsMaxT tcP htP.2
      by_cases hfast1 : Nat.ble (sumClqsMaxT tcP 0) (cp5Nat281 a b c dd e + negLB) = true
      · have hle := Nat.ble_eq.mp hfast1
        rw [htP.1] at hclqLe; omega
      · simp only [Bool.eq_false_iff.mpr hfast1, Bool.false_eq_true, ite_false] at hchk'
        let sec0 : SSecT := (0, smP, sumClqsMaxT tcP 0, tcP, 0, [])
        have hsec0Ok : AllSSecsOk 10 false v [sec0] := by
          intro s hs; rcases List.mem_singleton.mp hs with rfl
          exact ⟨htP.2, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), rfl⟩
        have htN := tagOut_sound 10 v negOut
        let ao0 := tagOut 10 negOut
        have hco : let p := match ao0 with | [] => (ao0, [sec0]) | _ => cancelOutInSigned ao0 [sec0]
            AllOutMaskOk 10 p.1 ∧ AllSSecsOk 10 false v p.2 ∧
            evalSSecsT false v p.2 + evalOutListT v ao0 = evalSSecsT false v [sec0] + evalOutListT v p.1 := by
          cases ha0 : ao0 with
          | nil => exact ⟨(fun _ h => by cases h), hsec0Ok, rfl⟩
          | cons r0 rs0 => exact cancelOutInSigned_sound v (r0 :: rs0) [sec0] (ha0 ▸ htN.2) hsec0Ok
        rcases hcoEq : (match ao0 with | [] => (ao0, [sec0]) | _ => cancelOutInSigned ao0 [sec0]) with ⟨ao1, secs1⟩
        rw [hcoEq] at hco hchk'; dsimp only at hco hchk'
        have hcoEqEval : evalSSecsT false v secs1 + evalOutList v negOut =
            evalCliquesSum v (narrowShiftCliques 10 2 link10 (posSubCell281 10 (c + 5) (b + 5) (dd + 5))) + evalOutListT v ao1 := by
          have h3 := hco.2.2
          dsimp only [sec0, ao0] at h3
          simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false, Nat.add_zero] at h3
          rw [htP.1, htN.1] at h3
          exact h3
        by_cases hfast2 : Nat.ble (sumSSecUBs secs1 0) (cp5Nat281 a b c dd e + negLB) = true
        · have hle := Nat.ble_eq.mp hfast2
          have hss := evalSSecsT_le_sumSSecUBs false v secs1 hco.2.1
          omega
        · simp only [Bool.eq_false_iff.mpr hfast2, Bool.false_eq_true, ite_false] at hchk'
          have hbb := solvePredBBSigned_sound hv59 10 false 0 (cp5Nat281 a b c dd e) 40 [] negLB ao1 secs1 []
            hdom0 hco.1 hco.2.1 (fun _ h => by cases h) hchk'
          omega
    cases hnc : negSubCell281 10 (c + 5) (b + 5) (dd + 5) with
    | nil =>
      rw [hnc] at hNegGe hchk; dsimp only at hNegGe hchk
      exact hnegShift [] 0 hNegGe hchk
    | cons r0 rs0 =>
      rw [hnc] at hNegGe hchk; dsimp only at hNegGe hchk
      rcases hnp : narrowShiftNegToOut 10 2 link10 (r0 :: rs0) 0 with ⟨no, nlb⟩
      have hnp' : narrowShiftNegToOut 10 2 [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] (r0 :: rs0) 0 = (no, nlb) := hnp
      rw [hnp] at hNegGe; rw [hnp'] at hchk; dsimp only at hNegGe hchk
      exact hnegShift no nlb hNegGe hchk

/-- Local 5-gram transport: for ANY `d ≥ 9` and sector `i < d`, `buildInSectorPure d link i rules281.toList`
evaluates identically to the canonical 10-gon window at sector `2` under a bijective 5-slot + R2 reindexing `α10`. -/
theorem buildInSectorPure_transfer_10 {d i : Nat} (hd9 : 9 ≤ d) (hi : i < d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    let l0 := link.getD ((i + d - 2) % d) 0
    let l1 := link.getD ((i + d - 1) % d) 0
    let l2 := link.getD i 0
    let l3 := link.getD ((i + 1) % d) 0
    let l4 := link.getD ((i + 2) % d) 0
    let link10 : List Nat := [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5]
    ∃ α10 : Nat → Nat, (∀ vc, 5 ≤ α10 vc ∧ α10 vc ≤ 9) ∧
      evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 =
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules281.toList).1 ∧
      evalInstListLocal α (buildInSectorPure d link i rules281.toList).2 =
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules281.toList).2 := by
  dsimp only
  let l0 := link.getD ((i + d - 2) % d) 0
  let l1 := link.getD ((i + d - 1) % d) 0
  let l2 := link.getD i 0
  let l3 := link.getD ((i + 1) % d) 0
  let l4 := link.getD ((i + 2) % d) 0
  let link10 : List Nat := [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5]
  let mapSlot : Nat → Nat
    | 0 => (i + d - 2) % d
    | 1 => (i + d - 1) % d
    | 2 => i
    | 3 => (i + 1) % d
    | _ => (i + 2) % d
  let b10 := r2BaseAt link10 2
  let b10_next := r2BaseAt link10 3
  let mR2_10 := r2BaseAt link10 10
  let mPrev10 := (b10 + mR2_10 - 1) % mR2_10
  let bd := r2BaseAt link i
  let bd_next := r2BaseAt link ((i + 1) % d)
  let mR2_d := r2BaseAt link d
  let mPrevD := (bd + mR2_d - 1) % mR2_d
  have hnpriv_le : ∀ x, npriv x ≤ 3 := fun x => by
    unfold npriv; split; · omega
    · split <;> omega
  have hb10_bounds : 2 ≤ b10 ∧ b10 ≤ 8 := by
    have h0 := hnpriv_le l0; have h1 := hnpriv_le l1
    have heq : b10 = (0 + npriv l0 + 1) + npriv l1 + 1 := rfl
    omega
  have hb10_next_eq : b10_next = b10 + npriv l2 + 1 := rfl
  have hb10_next_le : b10_next ≤ 12 := by have h2 := hnpriv_le l2; omega
  have hmR2_10_ge : b10_next + 7 ≤ mR2_10 := by
    have heq : mR2_10 = b10_next + npriv l3 + 1 + npriv l4 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
    omega
  have hmPrev10_eq : mPrev10 = b10 - 1 := by
    dsimp only [mPrev10]
    have h1 : b10 + mR2_10 - 1 = (b10 - 1) + mR2_10 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let mapR2 : Nat → Nat := fun m =>
    if m = mPrev10 then mPrevD
    else if m = b10_next then bd_next
    else if b10 ≤ m ∧ m < b10_next then bd + (m - b10)
    else 0
  have hmapR2_prev : mapR2 mPrev10 = mPrevD := by dsimp only [mapR2]; rw [if_pos rfl]
  have hmapR2_next : mapR2 b10_next = bd_next := by
    dsimp only [mapR2]; rw [if_neg (by omega), if_pos rfl]
  have hmapR2_mid : ∀ off, off < npriv l2 + 1 → mapR2 (b10 + off) = bd + off := by
    intro off hoff; dsimp only [mapR2]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  let α10 : Nat → Nat := fun vc =>
    if 100 ≤ vc ∧ vc < 105 then α (100 + mapSlot (vc - 100))
    else if 200 ≤ vc ∧ vc < 215 then α (200 + 3 * mapSlot ((vc - 200) / 3) + (vc - 200) % 3)
    else if 300 ≤ vc ∧ vc < 400 then α (300 + mapR2 (vc - 300))
    else if 400 ≤ vc then α (400 + 3 * mapR2 ((vc - 400) / 3) + (vc - 400) % 3)
    else 5
  have hα10 : ∀ vc, 5 ≤ α10 vc ∧ α10 vc ≤ 9 := by
    intro vc; dsimp only [α10]
    split
    · exact hα _
    · split
      · exact hα _
      · split
        · exact hα _
        · split
          · exact hα _
          · omega
  have hα10_hat : ∀ k < 5, α10 (100 + k) = α (100 + mapSlot k) := by
    intro k hk; dsimp only [α10]
    have h1 : 100 ≤ 100 + k ∧ 100 + k < 105 := by omega
    simp only [h1, and_self, ite_true, Nat.add_sub_cancel_left]
  have hα10_fan : ∀ k < 5, ∀ r < 3, α10 (200 + 3 * k + r) = α (200 + 3 * mapSlot k + r) := by
    intro k hk r hr; dsimp only [α10]
    have h1 : ¬ (100 ≤ 200 + 3 * k + r ∧ 200 + 3 * k + r < 105) := by omega
    have h2 : 200 ≤ 200 + 3 * k + r ∧ 200 + 3 * k + r < 215 := by omega
    simp only [h1, h2, and_self, ite_false, ite_true]
    have hsub : 200 + 3 * k + r - 200 = 3 * k + r := by omega
    rw [hsub, show (3 * k + r) / 3 = k by omega, show (3 * k + r) % 3 = r by omega]
  have hα10_r2_300 : ∀ m < 100, α10 (300 + m) = α (300 + mapR2 m) := by
    intro m hm; dsimp only [α10]
    have h1 : ¬ (100 ≤ 300 + m ∧ 300 + m < 105) := by omega
    have h2 : ¬ (200 ≤ 300 + m ∧ 300 + m < 215) := by omega
    have h3 : 300 ≤ 300 + m ∧ 300 + m < 400 := by omega
    simp only [h1, h2, h3, and_self, ite_false, ite_true, Nat.add_sub_cancel_left]
  have hα10_r2_400 : ∀ m r, r < 3 → α10 (400 + 3 * m + r) = α (400 + 3 * mapR2 m + r) := by
    intro m r hr; dsimp only [α10]
    have h1 : ¬ (100 ≤ 400 + 3 * m + r ∧ 400 + 3 * m + r < 105) := by omega
    have h2 : ¬ (200 ≤ 400 + 3 * m + r ∧ 400 + 3 * m + r < 215) := by omega
    have h3 : ¬ (300 ≤ 400 + 3 * m + r ∧ 400 + 3 * m + r < 400) := by omega
    have h4 : 400 ≤ 400 + 3 * m + r := by omega
    simp only [h1, h2, h3, h4, ite_false, ite_true]
    have hsub : 400 + 3 * m + r - 400 = 3 * m + r := by omega
    rw [hsub, show (3 * m + r) / 3 = m by omega, show (3 * m + r) % 3 = r by omega]
  have hnpriv_l2 : l2 ≤ 8 → npriv l2 = l2 - 5 := by
    intro hl2_8
    have h5 := (h59 i hi).1; change 5 ≤ l2 at h5
    rcases (show l2 = 5 ∨ l2 = 6 ∨ l2 = 7 ∨ l2 = 8 by omega) with h | h | h | h <;> (rw [h]; decide)
  have htestEq : ∀ (s1 s2 : SymDeg) (r : Range),
      ((∃ c, s1 = .const c ∧ s2 = .const c) ∨
       (∃ v1 v2, s1 = .var v1 ∧ s2 = .var v2 ∧ α v1 = α10 v2) ∨
       (s1 = .invalid ∧ s2 = .invalid)) →
      (match testSymPure s1 r with | some cs => condsSatPureLocal α cs | none => false) =
      (match testSymPure s2 r with | some cs => condsSatPureLocal α10 cs | none => false) := by
    intro s1 s2 r hrel
    rcases hrel with ⟨c, rfl, rfl⟩ | ⟨v1, v2, rfl, rfl, hveq⟩ | ⟨rfl, rfl⟩
    · cases h1 : r.isFull <;> cases h2 : r.contains c <;> simp [testSymPure, h1, h2, condsSatPureLocal]
    · cases h1 : r.isFull <;> simp [testSymPure, h1, condsSatPureLocal, hveq]
    · cases h1 : r.isFull <;> simp [testSymPure, h1, condsSatPureLocal]
  have hspRel : l2 ≤ 8 → ∀ sj, sj < l2 →
      ((∃ c, symSpoke d link false i sj = .const c ∧ symSpoke 10 link10 false 2 sj = .const c) ∨
       (∃ v1 v2, symSpoke d link false i sj = .var v1 ∧ symSpoke 10 link10 false 2 sj = .var v2 ∧ α v1 = α10 v2) ∨
       (symSpoke d link false i sj = .invalid ∧ symSpoke 10 link10 false 2 sj = .invalid)) := by
    intro hl2_8 sj hsj
    unfold symSpoke; dsimp only
    have hl2_10 : link10.getD 2 0 = l2 := rfl
    have hl1_10 : link10.getD ((2 + 10 - 1) % 10) 0 = l1 := rfl
    have hl3_10 : link10.getD ((2 + 1) % 10) 0 = l3 := rfl
    rw [hl2_10, hl1_10, hl3_10]
    simp only [Bool.false_eq_true, ite_false]
    cases h0 : (sj == 0)
    · simp only [Bool.false_eq_true, ite_false]
      cases h1 : (sj == 1)
      · simp only [Bool.false_eq_true, ite_false]
        cases hL1 : (sj == l2 - 1)
        · have hL1' : (sj == link.getD i 0 - 1) = false := hL1
          simp only [hL1', Bool.false_eq_true, ite_false]
          cases h2 : (sj == 2)
          · simp only [Bool.false_eq_true, ite_false]
            cases hL2 : (sj == l2 - 2)
            · have hL2' : (sj == link.getD i 0 - 2) = false := hL2
              simp only [hL2', Bool.false_eq_true, ite_false]
              have hne0 : sj ≠ 0 := fun h => by simp [h] at h0
              have hne1 : sj ≠ 1 := fun h => by simp [h] at h1
              have hne2 : sj ≠ 2 := fun h => by simp [h] at h2
              have hneL1 : sj ≠ l2 - 1 := fun h => by simp [h] at hL1
              have hneL2 : sj ≠ l2 - 2 := fun h => by simp [h] at hL2
              right; left
              refine ⟨200 + 3 * i + (sj - 3), 200 + 3 * 2 + (sj - 3), rfl, rfl, ?_⟩
              rw [hα10_fan 2 (by omega) (sj - 3) (by omega)]; rfl
            · have hL2' : (sj == link.getD i 0 - 2) = true := hL2
              simp only [hL2', ite_true]
              right; left; refine ⟨100 + i, 100 + 2, rfl, rfl, ?_⟩
              rw [hα10_hat 2 (by omega)]; rfl
          · simp only [ite_true]
            right; left; refine ⟨100 + (i + d - 1) % d, 100 + 1, rfl, rfl, ?_⟩
            rw [hα10_hat 1 (by omega)]; rfl
        · have hL1' : (sj == link.getD i 0 - 1) = true := hL1
          simp only [hL1', ite_true]
          left; exact ⟨l3, rfl, rfl⟩
      · simp only [ite_true]
        left; exact ⟨l1, rfl, rfl⟩
    · simp only [ite_true]
      left; exact ⟨9, by rw [Nat.min_eq_right (by omega : 9 ≤ d)], rfl⟩
  have hhatRel : l2 ≤ 8 → ∀ sj, sj < l2 →
      ((∃ c, symHat d link false i sj = .const c ∧ symHat 10 link10 false 2 sj = .const c) ∨
       (∃ v1 v2, symHat d link false i sj = .var v1 ∧ symHat 10 link10 false 2 sj = .var v2 ∧ α v1 = α10 v2) ∨
       (symHat d link false i sj = .invalid ∧ symHat 10 link10 false 2 sj = .invalid)) := by
    intro hl2_8 sj hsj
    have hnp2 : npriv l2 = l2 - 5 := hnpriv_l2 hl2_8
    unfold symHat; dsimp only
    have hl0_10 : link10.getD ((2 + 10 - 2) % 10) 0 = l0 := rfl
    have hl1_10 : link10.getD ((2 + 10 - 1) % 10) 0 = l1 := rfl
    have hl2_10 : link10.getD 2 0 = l2 := rfl
    have hl3_10 : link10.getD ((2 + 1) % 10) 0 = l3 := rfl
    have hl4_10 : link10.getD ((2 + 2) % 10) 0 = l4 := rfl
    rw [hl0_10, hl1_10, hl2_10, hl3_10, hl4_10]
    simp only [Bool.false_eq_true, ite_false]
    cases h0 : (sj == 0)
    · simp only [Bool.false_eq_true, ite_false]
      cases h1 : (sj == 1)
      · simp only [Bool.false_eq_true, ite_false]
        cases hL1 : (sj == l2 - 1)
        · have hL1' : (sj == link.getD i 0 - 1) = false := hL1
          simp only [hL1', Bool.false_eq_true, ite_false]
          cases h2 : (sj == 2)
          · simp only [Bool.false_eq_true, ite_false]
            have hneL1 : sj ≠ l2 - 1 := fun h => by simp [h] at hL1
            right; left
            refine ⟨300 + bd + (sj - 3), 300 + b10 + (sj - 3), rfl, rfl, ?_⟩
            have h1e : 300 + bd + (sj - 3) = 300 + (bd + (sj - 3)) := by omega
            have h2e : 300 + b10 + (sj - 3) = 300 + (b10 + (sj - 3)) := by omega
            rw [h1e, h2e, hα10_r2_300 (b10 + (sj - 3)) (by omega), hmapR2_mid (sj - 3) (by omega)]
          · simp only [ite_true]
            right; left
            cases hl1_5 : (l1 == 5)
            · have hl1_5' : (link.getD ((i + d - 1) % d) 0 == 5) = false := hl1_5
              simp only [hl1_5', Bool.false_eq_true, ite_false]
              have hne : l1 ≠ 5 := fun h => by simp [h] at hl1_5
              have hnp : npriv l1 - 1 < 3 := by
                have := h59 ((i + d - 1) % d) (Nat.mod_lt _ (by omega))
                change 5 ≤ l1 ∧ l1 ≤ 9 at this
                rcases (show l1 = 6 ∨ l1 = 7 ∨ l1 = 8 ∨ l1 = 9 by omega) with h | h | h | h <;> (rw [h]; decide)
              refine ⟨200 + 3 * ((i + d - 1) % d) + (npriv l1 - 1), 200 + 3 * 1 + (npriv l1 - 1), rfl, rfl, ?_⟩
              rw [hα10_fan 1 (by omega) (npriv l1 - 1) hnp]; rfl
            · have hl1_5' : (link.getD ((i + d - 1) % d) 0 == 5) = true := hl1_5
              simp only [hl1_5', ite_true]
              refine ⟨100 + (i + d - 2) % d, 100 + 0, rfl, rfl, ?_⟩
              rw [hα10_hat 0 (by omega)]; rfl
        · have hL1' : (sj == link.getD i 0 - 1) = true := hL1
          simp only [hL1', ite_true]
          right; left
          cases hl3_5 : (l3 == 5)
          · have hl3_5' : (link.getD ((i + 1) % d) 0 == 5) = false := hl3_5
            simp only [hl3_5', Bool.false_eq_true, ite_false]
            refine ⟨200 + 3 * ((i + 1) % d), 200 + 3 * 3, rfl, rfl, ?_⟩
            have h0f := hα10_fan 3 (by omega) 0 (by omega)
            simpa [Nat.add_zero, mapSlot] using h0f.symm
          · have hl3_5' : (link.getD ((i + 1) % d) 0 == 5) = true := hl3_5
            simp only [hl3_5', ite_true]
            refine ⟨100 + (i + 1) % d, 100 + 3, rfl, rfl, ?_⟩
            rw [hα10_hat 3 (by omega)]; rfl
      · simp only [ite_true]
        left; exact ⟨l0, rfl, rfl⟩
    · simp only [ite_true]
      left; exact ⟨l4, rfl, rfl⟩
  have hfanRel : l2 ≤ 8 → ∀ sj nf fi, sj < l2 → 1 ≤ nf → nf ≤ 3 → fi < nf →
      ((∃ c, symFan d link false i sj nf fi = .const c ∧ symFan 10 link10 false 2 sj nf fi = .const c) ∨
       (∃ v1 v2, symFan d link false i sj nf fi = .var v1 ∧ symFan 10 link10 false 2 sj nf fi = .var v2 ∧ α v1 = α10 v2) ∨
       (symFan d link false i sj nf fi = .invalid ∧ symFan 10 link10 false 2 sj nf fi = .invalid)) := by
    intro hl2_8 sj nf fi hsj hnf1 hnf3 hfi
    have hnp2 : npriv l2 = l2 - 5 := hnpriv_l2 hl2_8
    unfold symFan; dsimp only
    have hl1_10 : link10.getD ((2 + 10 - 1) % 10) 0 = l1 := rfl
    have hl2_10 : link10.getD 2 0 = l2 := rfl
    have hl3_10 : link10.getD ((2 + 1) % 10) 0 = l3 := rfl
    rw [hl1_10, hl2_10, hl3_10]
    simp only [Bool.false_eq_true, ite_false]
    cases h0 : (sj == 0)
    · simp only [Bool.false_eq_true, ite_false]
      cases h1 : (sj == 1)
      · simp only [Bool.false_eq_true, ite_false]
        cases hL1 : (sj == l2 - 1)
        · have hL1' : (sj == link.getD i 0 - 1) = false := hL1
          simp only [hL1', Bool.false_eq_true, ite_false]
          cases h2 : (sj == 2)
          · simp only [Bool.false_eq_true, ite_false]
            cases hL2 : (sj == l2 - 2)
            · have hL2' : (sj == link.getD i 0 - 2) = false := hL2
              simp only [hL2', Bool.false_eq_true, ite_false]
              have hneL1 : sj ≠ l2 - 1 := fun h => by simp [h] at hL1
              have hneL2 : sj ≠ l2 - 2 := fun h => by simp [h] at hL2
              right; left
              refine ⟨400 + 3 * (bd + (sj - 2)) + fi, 400 + 3 * (b10 + (sj - 2)) + fi, rfl, rfl, ?_⟩
              rw [hα10_r2_400 (b10 + (sj - 2)) fi (by omega), hmapR2_mid (sj - 2) (by omega)]
            · have hL2' : (sj == link.getD i 0 - 2) = true := hL2
              simp only [hL2', ite_true]
              right; left
              by_cases hlt : fi + 1 < nf
              · simp only [hlt, ite_true]
                refine ⟨400 + 3 * bd_next + fi, 400 + 3 * b10_next + fi, rfl, rfl, ?_⟩
                rw [hα10_r2_400 b10_next fi (by omega), hmapR2_next]
              · simp only [hlt, ite_false]
                refine ⟨300 + bd_next, 300 + b10_next, rfl, rfl, ?_⟩
                rw [hα10_r2_300 b10_next (by omega), hmapR2_next]
          · simp only [ite_true]
            right; left
            cases hf0 : (fi == 0)
            · simp only [Bool.false_eq_true, ite_false]
              refine ⟨400 + 3 * bd + (fi - 1), 400 + 3 * b10 + (fi - 1), rfl, rfl, ?_⟩
              have hb0 := hmapR2_mid 0 (by omega)
              simp only [Nat.add_zero] at hb0
              rw [hα10_r2_400 b10 (fi - 1) (by omega), hb0]
            · simp only [ite_true]
              refine ⟨300 + mPrevD, 300 + mPrev10, rfl, rfl, ?_⟩
              rw [hα10_r2_300 mPrev10 (by omega), hmapR2_prev]
        · have hL1' : (sj == link.getD i 0 - 1) = true := hL1
          simp only [hL1', ite_true]
          cases hc3 : (decide (6 ≤ l3) && decide (l3 ≤ 8) && decide (fi < l3 - 5))
          · have hc3' : (decide (6 ≤ link.getD ((i + 1) % d) 0) && decide (link.getD ((i + 1) % d) 0 ≤ 8) &&
                decide (fi < link.getD ((i + 1) % d) 0 - 5)) = false := hc3
            simp only [hc3', Bool.false_eq_true, ite_false]
            right; right; exact ⟨trivial, trivial⟩
          · have hc3' : (decide (6 ≤ link.getD ((i + 1) % d) 0) && decide (link.getD ((i + 1) % d) 0 ≤ 8) &&
                decide (fi < link.getD ((i + 1) % d) 0 - 5)) = true := hc3
            simp only [hc3', ite_true]
            right; left
            by_cases hlt : fi + 1 < l3 - 5
            · have hlt' : fi + 1 < link.getD ((i + 1) % d) 0 - 5 := hlt
              simp only [hlt, hlt', ite_true]
              refine ⟨200 + 3 * ((i + 1) % d) + (fi + 1), 200 + 3 * 3 + (fi + 1), rfl, rfl, ?_⟩
              have hc3P := hc3; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3P
              rw [hα10_fan 3 (by omega) (fi + 1) (by omega)]; rfl
            · have hlt' : ¬ (fi + 1 < link.getD ((i + 1) % d) 0 - 5) := hlt
              simp only [hlt, hlt', ite_false]
              refine ⟨100 + (i + 1) % d, 100 + 3, rfl, rfl, ?_⟩
              rw [hα10_hat 3 (by omega)]; rfl
      · simp only [ite_true]
        cases hc1 : (decide (6 ≤ l1) && decide (l1 ≤ 8) && decide (fi < l1 - 5))
        · have hc1' : (decide (6 ≤ link.getD ((i + d - 1) % d) 0) && decide (link.getD ((i + d - 1) % d) 0 ≤ 8) &&
              decide (fi < link.getD ((i + d - 1) % d) 0 - 5)) = false := hc1
          simp only [hc1', Bool.false_eq_true, ite_false]
          right; right; exact ⟨trivial, trivial⟩
        · have hc1' : (decide (6 ≤ link.getD ((i + d - 1) % d) 0) && decide (link.getD ((i + d - 1) % d) 0 ≤ 8) &&
              decide (fi < link.getD ((i + d - 1) % d) 0 - 5)) = true := hc1
          simp only [hc1', ite_true]
          right; left
          cases hf0 : (fi == 0)
          · simp only [Bool.false_eq_true, ite_false]
            refine ⟨200 + 3 * ((i + d - 1) % d) + (fi - 1), 200 + 3 * 1 + (fi - 1), rfl, rfl, ?_⟩
            rw [hα10_fan 1 (by omega) (fi - 1) (by omega)]; rfl
          · simp only [ite_true]
            refine ⟨100 + (i + d - 2) % d, 100 + 0, rfl, rfl, ?_⟩
            rw [hα10_hat 0 (by omega)]; rfl
    · simp only [ite_true]
      right; right
      have hnd : (decide (6 ≤ d) && decide (d ≤ 8) && decide (fi < d - 5)) = false := by
        simp [show ¬ d ≤ 8 by omega]
      have hn10 : (decide (6 ≤ 10) && decide (10 ≤ 8) && decide (fi < 10 - 5)) = false := by
        simp
      exact ⟨by simp [hnd], by simp [hn10]⟩
  have hruleEq : ∀ p : Part3B,
      (match fitRulePure d link false i p with | some cs => condsSatPureLocal α cs | none => false) =
      (match fitRulePure 10 link10 false 2 p with | some cs => condsSatPureLocal α10 cs | none => false) := by
    intro p
    unfold fitRulePure; dsimp only
    by_cases hbad : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = true
    · simp [hbad]
    · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ite_false]
      have hl2_10 : link10.getD 2 0 = l2 := rfl
      rw [hl2_10]
      by_cases hLU : (decide (l2 ≤ 8) && p.nU == l2) = true
      · have hLU' : (decide (link.getD i 0 ≤ 8) && p.nU == link.getD i 0) = true := hLU
        simp only [hLU, hLU', ite_true]
        rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLU
        have hl2_8 : l2 ≤ 8 := hLU.1
        have hl2_5 : 5 ≤ l2 := (h59 i hi).1
        have hmerge : ∀ (o1 o2 : Option (List Cond)),
            (match o1 with | some cs => condsSatPureLocal α cs | none => false) =
            (match o2 with | some cs => condsSatPureLocal α10 cs | none => false) →
            (match match o1 with | none => none | some raw => mergeCondsPure raw with
             | some cs => condsSatPureLocal α cs | none => false) =
            (match match o2 with | none => none | some raw => mergeCondsPure raw with
             | some cs => condsSatPureLocal α10 cs | none => false) := by
          intro o1 o2 hEq
          have hl : ∀ (o : Option (List Cond)) (β : Nat → Nat),
              (match match o with | none => none | some raw => mergeCondsPure raw with
               | some cs => condsSatPureLocal β cs | none => false) =
              (match o with | some raw => condsSatPureLocal β raw | none => false) := by
            intro o β; cases o with | none => rfl | some raw => exact mergeCondsPure_local_iff β raw
          rw [hl o1 α, hl o2 α10, hEq]
        apply hmerge
        have hsubs : ∀ (sbs : List Sub) (j : Nat),
            (match fitSubsListPure d link false i l2 sbs j with | some cs => condsSatPureLocal α cs | none => false) =
            (match fitSubsListPure 10 link10 false 2 l2 sbs j with | some cs => condsSatPureLocal α10 cs | none => false) := by
          intro sbs; induction sbs with
          | nil => intro _; rfl
          | cons sb rest ih =>
            intro j
            let sj := (l2 - 2 + j) % l2
            have hsj : sj < l2 := Nat.mod_lt _ (by omega)
            have h1 := htestEq _ _ sb.sp (hspRel hl2_8 sj hsj)
            have h2 : (match (if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat) with
                | some cs => condsSatPureLocal α cs | none => false) =
                (match (if sb.hat.isFull then some [] else testSymPure (symHat 10 link10 false 2 sj) sb.hat) with
                | some cs => condsSatPureLocal α10 cs | none => false) := by
              cases sb.hat.isFull
              · exact htestEq _ _ sb.hat (hhatRel hl2_8 sj hsj)
              · rfl
            have h3 : (match (if sb.fans.toList.all Range.isFull then some []
                  else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                    fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0 else none) with
                | some cs => condsSatPureLocal α cs | none => false) =
                (match (if sb.fans.toList.all Range.isFull then some []
                  else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                    fitFansListPure 10 link10 false 2 sj (sb.sp.lo - 5) sb.fans.toList 0 else none) with
                | some cs => condsSatPureLocal α10 cs | none => false) := by
              cases sb.fans.toList.all Range.isFull
              · simp only [Bool.false_eq_true, ite_false]
                cases hfg : (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                    sb.fans.toList.length == sb.sp.lo - 5)
                · simp only [Bool.false_eq_true, ite_false]
                · simp only [ite_true]
                  have hfgP := hfg
                  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                      beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfgP
                  have hff : ∀ (rfs : List Range) (fi : Nat), fi + rfs.length = sb.sp.lo - 5 →
                      (match fitFansListPure d link false i sj (sb.sp.lo - 5) rfs fi with
                       | some cs => condsSatPureLocal α cs | none => false) =
                      (match fitFansListPure 10 link10 false 2 sj (sb.sp.lo - 5) rfs fi with
                       | some cs => condsSatPureLocal α10 cs | none => false) := by
                    intro rfs; induction rfs with
                    | nil => intro _ _; rfl
                    | cons rf rrest rih =>
                      intro fi hsum; unfold fitFansListPure
                      have hf1 := htestEq _ _ rf (hfanRel hl2_8 sj (sb.sp.lo - 5) fi hsj (by omega) (by omega) (by simp at hsum; omega))
                      have hf2 := rih (fi + 1) (by simp at hsum ⊢; omega)
                      cases hta : testSymPure (symFan d link false i sj (sb.sp.lo - 5) fi) rf <;>
                      cases htb : testSymPure (symFan 10 link10 false 2 sj (sb.sp.lo - 5) fi) rf <;>
                      cases hfa : fitFansListPure d link false i sj (sb.sp.lo - 5) rrest (fi + 1) <;>
                      cases hfb : fitFansListPure 10 link10 false 2 sj (sb.sp.lo - 5) rrest (fi + 1) <;>
                      rw [hta, htb] at hf1 <;> rw [hfa, hfb] at hf2 <;>
                      simp_all [condsSatPureLocal_append]
                  exact hff sb.fans.toList 0 (by omega)
              · rfl
            have hfsEq : (match fitSpokePure d link false i l2 j sb with | some cs => condsSatPureLocal α cs | none => false) =
                (match fitSpokePure 10 link10 false 2 l2 j sb with | some cs => condsSatPureLocal α10 cs | none => false) := by
              unfold fitSpokePure; dsimp only
              have h1' : (match testSymPure (symSpoke d link false i sj) sb.sp with | some cs => condsSatPureLocal α cs | none => false) =
                  (match testSymPure (symSpoke 10 link10 false 2 sj) sb.sp with | some cs => condsSatPureLocal α10 cs | none => false) := h1
              have hL : (match
                  (match testSymPure (symSpoke d link false i sj) sb.sp with
                   | none => none
                   | some cSp =>
                     match (if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat) with
                     | none => none
                     | some cHat =>
                       match (if sb.fans.toList.all Range.isFull then some []
                              else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                                fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0 else none) with
                       | none => none
                       | some cFans => some (cSp ++ cHat ++ cFans)) with
                   | some cs => condsSatPureLocal α cs | none => false) =
                  (((match testSymPure (symSpoke d link false i sj) sb.sp with | some cs => condsSatPureLocal α cs | none => false) &&
                    (match (if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat) with | some cs => condsSatPureLocal α cs | none => false)) &&
                   (match (if sb.fans.toList.all Range.isFull then some []
                           else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                             fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0 else none) with | some cs => condsSatPureLocal α cs | none => false)) := by
                cases testSymPure (symSpoke d link false i sj) sb.sp <;>
                cases (if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat) <;>
                cases (if sb.fans.toList.all Range.isFull then some []
                       else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                         fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0 else none) <;>
                simp [condsSatPureLocal_append, Bool.and_assoc]
              have hR : (match
                  (match testSymPure (symSpoke 10 link10 false 2 sj) sb.sp with
                   | none => none
                   | some cSp =>
                     match (if sb.hat.isFull then some [] else testSymPure (symHat 10 link10 false 2 sj) sb.hat) with
                     | none => none
                     | some cHat =>
                       match (if sb.fans.toList.all Range.isFull then some []
                              else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                                fitFansListPure 10 link10 false 2 sj (sb.sp.lo - 5) sb.fans.toList 0 else none) with
                       | none => none
                       | some cFans => some (cSp ++ cHat ++ cFans)) with
                   | some cs => condsSatPureLocal α10 cs | none => false) =
                  (((match testSymPure (symSpoke 10 link10 false 2 sj) sb.sp with | some cs => condsSatPureLocal α10 cs | none => false) &&
                    (match (if sb.hat.isFull then some [] else testSymPure (symHat 10 link10 false 2 sj) sb.hat) with | some cs => condsSatPureLocal α10 cs | none => false)) &&
                   (match (if sb.fans.toList.all Range.isFull then some []
                           else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                             fitFansListPure 10 link10 false 2 sj (sb.sp.lo - 5) sb.fans.toList 0 else none) with | some cs => condsSatPureLocal α10 cs | none => false)) := by
                cases testSymPure (symSpoke 10 link10 false 2 sj) sb.sp <;>
                cases (if sb.hat.isFull then some [] else testSymPure (symHat 10 link10 false 2 sj) sb.hat) <;>
                cases (if sb.fans.toList.all Range.isFull then some []
                       else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                         fitFansListPure 10 link10 false 2 sj (sb.sp.lo - 5) sb.fans.toList 0 else none) <;>
                simp [condsSatPureLocal_append, Bool.and_assoc]
              have hmid : (((match testSymPure (symSpoke d link false i sj) sb.sp with | some cs => condsSatPureLocal α cs | none => false) &&
                    (match (if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat) with | some cs => condsSatPureLocal α cs | none => false)) &&
                   (match (if sb.fans.toList.all Range.isFull then some []
                           else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                             fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0 else none) with | some cs => condsSatPureLocal α cs | none => false)) =
                  (((match testSymPure (symSpoke 10 link10 false 2 sj) sb.sp with | some cs => condsSatPureLocal α10 cs | none => false) &&
                    (match (if sb.hat.isFull then some [] else testSymPure (symHat 10 link10 false 2 sj) sb.hat) with | some cs => condsSatPureLocal α10 cs | none => false)) &&
                   (match (if sb.fans.toList.all Range.isFull then some []
                           else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 && sb.fans.toList.length == sb.sp.lo - 5 then
                             fitFansListPure 10 link10 false 2 sj (sb.sp.lo - 5) sb.fans.toList 0 else none) with | some cs => condsSatPureLocal α10 cs | none => false)) := by
                rw [h1', h2, h3]
              exact hL.trans (hmid.trans hR.symm)
            have h4 := ih (j + 1)
            unfold fitSubsListPure
            cases ha1 : fitSpokePure d link false i l2 j sb <;>
            cases hb1 : fitSpokePure 10 link10 false 2 l2 j sb <;>
            cases ha2 : fitSubsListPure d link false i l2 rest (j + 1) <;>
            cases hb2 : fitSubsListPure 10 link10 false 2 l2 rest (j + 1) <;>
            rw [ha1, hb1] at hfsEq <;> rw [ha2, hb2] at h4 <;>
            simp_all [condsSatPureLocal_append]
        exact hsubs p.subsU.toList 0
      · have hLU' : (decide (link.getD i 0 ≤ 8) && p.nU == link.getD i 0) = false := Bool.eq_false_iff.mpr hLU
        simp only [Bool.eq_false_iff.mpr hLU, hLU', Bool.false_eq_true, ite_false]
  refine ⟨α10, hα10, ?_⟩
  have hlist : ∀ ps : List Part3B,
      evalInstListLocal α (buildInSectorPure d link i ps).1 =
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 ps).1 ∧
      evalInstListLocal α (buildInSectorPure d link i ps).2 =
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 ps).2 := by
    intro ps; induction ps with
    | nil => exact ⟨rfl, rfl⟩
    | cons p rest ih =>
      rw [buildInSectorPure_cons, buildInSectorPure_cons]
      have hr := hruleEq p
      cases hfa : fitRulePure d link false i p <;>
      cases hfb : fitRulePure 10 link10 false 2 p <;>
      rw [hfa, hfb] at hr <;> dsimp only at hr ⊢
      · exact ih
      · by_cases hw : p.weight > 0 <;> simp [hw, evalInstListLocal, ← hr, ih.1, ih.2]
      · by_cases hw : p.weight > 0 <;> simp [hw, evalInstListLocal, hr, ih.1, ih.2]
      · by_cases hw : p.weight > 0 <;> simp [hw, evalInstListLocal, hr, ih.1, ih.2]
  exact hlist rules281.toList

/-- **Universal Signed 5-Gram Karp Sector Bound (`d ≥ 9`, including `d ≥ 15`!)**:
For EVERY `d ≥ 9` and sector `i < d`, the exact signed sector transfer of `rules281` is bounded
above by `cp5Nat281 (l0-5) (l1-5) (l2-5) (l3-5) (l4-5)`! -/
theorem karp_281_sector_bound {d i : Nat} (hd9 : 9 ≤ d) (hi : i < d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    let bm := buildInSectorPure d link i rules281.toList
    evalInstListLocal α bm.1 - evalInstListLocal α bm.2 ≤
      (cp5Nat281
        (link.getD ((i + d - 2) % d) 0 - 5)
        (link.getD ((i + d - 1) % d) 0 - 5)
        (link.getD i 0 - 5)
        (link.getD ((i + 1) % d) 0 - 5)
        (link.getD ((i + 2) % d) 0 - 5) : Int) := by
  obtain ⟨α10, hα10, h1, h2⟩ := buildInSectorPure_transfer_10 hd9 hi hlen h59 hα
  have hd0 : 0 < d := by omega
  have h0 := h59 ((i + d - 2) % d) (Nat.mod_lt _ hd0)
  have h1' := h59 ((i + d - 1) % d) (Nat.mod_lt _ hd0)
  have h2' := h59 i hi
  have h3 := h59 ((i + 1) % d) (Nat.mod_lt _ hd0)
  have h4 := h59 ((i + 2) % d) (Nat.mod_lt _ hd0)
  have hk := karp_281_sector_bound_10 (a := link.getD ((i + d - 2) % d) 0 - 5)
    (b := link.getD ((i + d - 1) % d) 0 - 5) (c := link.getD i 0 - 5)
    (dd := link.getD ((i + 1) % d) 0 - 5) (e := link.getD ((i + 2) % d) 0 - 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) hα10
  have heqL : [link.getD ((i + d - 2) % d) 0 - 5 + 5, link.getD ((i + d - 1) % d) 0 - 5 + 5,
      link.getD i 0 - 5 + 5, link.getD ((i + 1) % d) 0 - 5 + 5, link.getD ((i + 2) % d) 0 - 5 + 5,
      5, 5, 5, 5, 5] =
      [link.getD ((i + d - 2) % d) 0, link.getD ((i + d - 1) % d) 0,
       link.getD i 0, link.getD ((i + 1) % d) 0, link.getD ((i + 2) % d) 0,
       5, 5, 5, 5, 5] := by
    simp only [Nat.sub_add_cancel h0.1, Nat.sub_add_cancel h1'.1, Nat.sub_add_cancel h2'.1,
               Nat.sub_add_cancel h3.1, Nat.sub_add_cancel h4.1]
  dsimp only at hk ⊢
  rw [heqL] at hk
  rw [h1, h2]; exact hk

/-- Pure-kernel proof that `cp5Nat281 ≤ 12` for ALL `3,125` 5-grams (eliminating ALL `d ≥ 15`!). -/
private def checkCp5Le12 : Bool :=
  [0, 1, 2, 3, 4].all fun a =>
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3, 4].all fun c =>
  [0, 1, 2, 3, 4].all fun dd =>
  [0, 1, 2, 3, 4].all fun e =>
    Nat.ble (cp5Nat281 a b c dd e) 12

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
private theorem checkCp5Le12_ok : checkCp5Le12 = true := by decide +kernel

theorem cp5Nat281_le_12 {a b c dd e : Nat} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : dd ≤ 4) (he : e ≤ 4) :
    cp5Nat281 a b c dd e ≤ 12 := by
  have hok := checkCp5Le12_ok; unfold checkCp5Le12 at hok
  have haM : a ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hbM : b ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hcM : c ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hdM : dd ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have heM : e ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  exact Nat.ble_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hok a haM) b hbM) c hcM) dd hdM) e heM)

/-! ### `cp3ForDeg281` Symmetry/Bounds & Canonical Prefix Enumerator Soundness -/

private def checkCp3Extra281 : Bool :=
  [8, 9].all fun d =>
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3, 4].all fun c =>
  [0, 1, 2, 3, 4].all fun dd =>
    Nat.beq (cp3ForDeg281 d b c dd) (cp3ForDeg281 d dd c b) &&
    Nat.ble (cp3ForDeg281 d b c dd) (maxCpBCForDeg281 d b c) &&
    [0, 1, 2, 3, 4].all fun m =>
      !Nat.ble m b || !Nat.ble m c || !Nat.ble m dd ||
      Nat.ble (cp3ForDeg281 d b c dd) (maxCpMinForDeg281 d m)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 40000000 in
private theorem checkCp3Extra281_ok : checkCp3Extra281 = true := by decide +kernel

theorem cp3ForDeg281_bounds_all {d b c dd : Nat} (hb : b ≤ 4) (hc : c ≤ 4) (hd : dd ≤ 4) :
    cp3ForDeg281 d b c dd = cp3ForDeg281 d dd c b ∧
    cp3ForDeg281 d b c dd ≤ maxCpBCForDeg281 d b c ∧
    (∀ m, m ≤ b → m ≤ c → m ≤ dd → cp3ForDeg281 d b c dd ≤ maxCpMinForDeg281 d m) := by
  have hok := checkCp3Extra281_ok; unfold checkCp3Extra281 at hok
  simp only [List.all_eq_true] at hok
  have hbM : b ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hcM : c ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hdM : dd ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hcase : ∀ d', d' ∈ ([8, 9] : List Nat) →
      cp3ForDeg281 d' b c dd = cp3ForDeg281 d' dd c b ∧
      cp3ForDeg281 d' b c dd ≤ maxCpBCForDeg281 d' b c ∧
      (∀ m, m ≤ b → m ≤ c → m ≤ dd → cp3ForDeg281 d' b c dd ≤ maxCpMinForDeg281 d' m) := by
    intro d' hd'
    have h := hok d' hd' b hbM c hcM dd hdM
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    refine ⟨h.1.1, h.1.2, fun m hmb hmc hmd => ?_⟩
    have hmM : m ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
    have hm := List.all_eq_true.mp h.2 m hmM
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hm
    rcases hm with ((h1 | h2) | h3) | h4
    · rw [Nat.ble_eq.mpr hmb] at h1; cases h1
    · rw [Nat.ble_eq.mpr hmc] at h2; cases h2
    · rw [Nat.ble_eq.mpr hmd] at h3; cases h3
    · exact h4
  by_cases hd8 : d = 8
  · subst hd8; exact hcase 8 (by simp)
  · have h9 := hcase 9 (by simp)
    have hne : Nat.beq d 8 = false := nat_beq_false hd8
    have hne9 : Nat.beq 9 8 = false := rfl
    simpa [cp3ForDeg281, maxCpBCForDeg281, maxCpMinForDeg281, hne, hne9] using h9

theorem cp5Nat281_le_cp3Upper281 {a b c dd e : Nat} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : dd ≤ 4) (he : e ≤ 4) :
    cp5Nat281 a b c dd e ≤ cp3Upper281 b c dd := by
  have hok := cp3_bounds_281_ok; unfold checkCp3Bounds281 at hok
  have haM : a ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hbM : b ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hcM : c ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hdM : dd ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have heM : e ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hok a haM) b hbM) c hcM) dd hdM) e heM
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1.1.1.1

def cp3Term281 (d : Nat) (link : List Nat) (i : Nat) : Nat :=
  cp3ForDeg281 d (link.getD ((i + d - 1) % d) 5 - 5) (link.getD i 5 - 5) (link.getD ((i + 1) % d) 5 - 5)

def cp3PrefixSum281 (d : Nat) (link : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cp3PrefixSum281 d link n + cp3Term281 d link n

def cp3MidSum281 (d : Nat) (link : List Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | k + 3 => cp3MidSum281 d link (k + 2) + cp3Term281 d link (k + 1)

private theorem list_take_getD_281 {xs : List Nat} {k i : Nat} (hi : i < k) (dflt : Nat) :
    (xs.take k).getD i dflt = xs.getD i dflt := by
  induction xs generalizing k i with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => omega
    | succ k' => cases i with | zero => rfl | succ i' => exact ih (by omega)

private theorem getNatD_eq_getD_281 (xs : List Nat) (i dflt : Nat) :
    getNatD xs i dflt = xs.getD i dflt := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with | zero => rfl | succ i' => exact ih i'

private theorem cp3PrefixSum281_tail_le_min {d : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true) (hd : 0 < d) :
    ∀ rem ≤ d, cp3PrefixSum281 d link d ≤
      cp3PrefixSum281 d link (d - rem) + rem * maxCpMinForDeg281 d (link.getD 0 0 - 5)
  | 0, _ => by simp
  | rem + 1, hle => by
      have ih := cp3PrefixSum281_tail_le_min hlen h59 hcan hd rem (by omega)
      have heq : d - rem = (d - (rem + 1)) + 1 := by omega
      rw [heq, cp3PrefixSum281] at ih
      let i := d - (rem + 1)
      have hi : i < d := by omega
      have hterm : cp3Term281 d link i ≤ maxCpMinForDeg281 d (link.getD 0 0 - 5) := by
        unfold cp3Term281
        have hget : ∀ u < d, link.getD u 5 = link.getD u 0 := by
          intro u hu; have hu' : u < link.length := by omega
          simp [List.getD, List.getElem?_eq_getElem hu']
        have h1 := h59 ((i + d - 1) % d) (Nat.mod_lt _ hd)
        have h2 := h59 i hi
        have h3 := h59 ((i + 1) % d) (Nat.mod_lt _ hd)
        have hf1 := isCanonLinkPure_first_le hd hlen hcan (Nat.mod_lt (i + d - 1) hd)
        have hf2 := isCanonLinkPure_first_le hd hlen hcan hi
        have hf3 := isCanonLinkPure_first_le hd hlen hcan (Nat.mod_lt (i + 1) hd)
        rw [hget _ (Nat.mod_lt _ hd), hget _ hi, hget _ (Nat.mod_lt _ hd)]
        exact (cp3ForDeg281_bounds_all (d := d) (by omega) (by omega) (by omega)).2.2 _ (by omega) (by omega) (by omega)
      dsimp only [i] at hterm
      have hmul : (rem + 1) * maxCpMinForDeg281 d (link.getD 0 0 - 5) =
          rem * maxCpMinForDeg281 d (link.getD 0 0 - 5) + maxCpMinForDeg281 d (link.getD 0 0 - 5) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem cp3Term281_zero_le_maxCpBC {d : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) (hd2 : 2 ≤ d) :
    cp3Term281 d link 0 ≤ maxCpBCForDeg281 d (link.getD 1 5 - 5) (link.getD 0 5 - 5) := by
  unfold cp3Term281
  have hget : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have h1 := h59 ((d - 1) % d) (Nat.mod_lt _ (by omega))
  have h2 := h59 0 (by omega)
  have h3 := h59 1 (by omega)
  rw [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < d by omega),
      hget _ (Nat.mod_lt _ (by omega)), hget 0 (by omega), hget 1 (by omega)]
  have hb := cp3ForDeg281_bounds_all (d := d) (b := link.getD ((d - 1) % d) 0 - 5) (c := link.getD 0 0 - 5)
    (dd := link.getD 1 0 - 5) (by omega) (by omega) (by omega)
  rw [hb.1]
  exact (cp3ForDeg281_bounds_all (d := d) (by omega) (by omega) (by omega)).2.1

private theorem cp3Term281_mid_le_maxCpBC {d k : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    cp3Term281 d link (k - 1) ≤ maxCpBCForDeg281 d (link.getD (k - 2) 5 - 5) (link.getD (k - 1) 5 - 5) := by
  unfold cp3Term281
  have hd : 0 < d := by omega
  have hget : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have hprev : (k - 1 + d - 1) % d = k - 2 := by
    have : k - 1 + d - 1 = (k - 2) + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hprev]
  have h1 := h59 (k - 2) (by omega)
  have h2 := h59 (k - 1) (by omega)
  have h3 := h59 ((k - 1 + 1) % d) (Nat.mod_lt _ hd)
  rw [hget (k - 2) (by omega), hget (k - 1) (by omega), hget _ (Nat.mod_lt _ hd)]
  exact (cp3ForDeg281_bounds_all (d := d) (by omega) (by omega) (by omega)).2.1

private theorem cp3PrefixSum281_eq_zero_add_mid {d : Nat} (link : List Nat) :
    ∀ k, 2 ≤ k → cp3PrefixSum281 d link k = cp3Term281 d link 0 + cp3MidSum281 d link k + cp3Term281 d link (k - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp [cp3PrefixSum281, cp3MidSum281]
  | k + 3, _ => by
      have ih := cp3PrefixSum281_eq_zero_add_mid (d := d) link (k + 2) (by omega)
      simp only [cp3PrefixSum281, cp3MidSum281] at ih ⊢
      have heq1 : k + 3 - 1 = k + 2 := by omega
      have heq2 : k + 2 - 1 = k + 1 := by omega
      rw [heq1]; rw [heq2] at ih; omega

private theorem cp3PrefixSum281_prefix_ub {d k : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true) (hd2 : 2 ≤ d) (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    cp3PrefixSum281 d link d ≤
      cp3MidSum281 d link k +
      maxCpBCForDeg281 d (link.getD 1 5 - 5) (link.getD 0 5 - 5) +
      maxCpBCForDeg281 d (link.getD (k - 2) 5 - 5) (link.getD (k - 1) 5 - 5) +
      (d - k) * maxCpMinForDeg281 d (link.getD 0 0 - 5) := by
  have htail := cp3PrefixSum281_tail_le_min hlen h59 hcan (by omega) (d - k) (by omega)
  rw [show d - (d - k) = k by omega] at htail
  have hmid := cp3PrefixSum281_eq_zero_add_mid (d := d) link k hk2
  have h0 := cp3Term281_zero_le_maxCpBC hlen h59 hd2
  have hm := cp3Term281_mid_le_maxCpBC hlen h59 hk2 hkd
  omega

theorem enumDegSignedDPAux_sound {d : Nat} {outPos : List OutRule} {outNegClqs : List InClique}
    {posTbl : PosSubTable} {negTbl : NegSubTable}
    {embEntries : List EmbEntry} {threshNat : Nat}
    {link : List Nat} (hd2 : 2 ≤ d) (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    (hcp : 8 ≤ d → threshNat < cp3PrefixSum281 d link d) :
    ∀ (rem : Nat), rem ≤ d →
      enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat rem
        (link.take (d - rem)) (if 8 ≤ d then cp3MidSum281 d link (d - rem) else 0) = true →
      checkWordSignedDP d outPos outNegClqs posTbl negTbl embEntries link = true
  | 0, _, h => by
      rw [Nat.sub_zero, show link.take d = link by rw [← hlen, List.take_length]] at h
      unfold enumDegSignedDPAux at h
      rw [isCanonLinkPure_imp_fast (by omega) hlen hcan] at h
      exact h
  | rem + 1, hle, h => by
      let k := d - 1 - rem
      have hkEq : d - (rem + 1) = k := by omega
      have hkLt : k < d := by omega
      rw [hkEq] at h
      unfold enumDegSignedDPAux at h; dsimp only at h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      let v := link.getD k 0
      have hv59 := h59 k hkLt
      have hvTry : enumTryValSigned d threshNat rem (link.take k)
          (if 8 ≤ d then cp3MidSum281 d link k else 0) v
          (enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat rem) = true := by
        rcases (show v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 by omega) with hv | hv | hv | hv | hv
        · rw [hv]; exact h.1.1.1.1
        · rw [hv]; exact h.1.1.1.2
        · rw [hv]; exact h.1.1.2
        · rw [hv]; exact h.1.2
        · rw [hv]; exact h.2
      unfold enumTryValSigned at hvTry; dsimp only at hvTry
      have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
        intro u hu; have hu' : u < link.length := by omega
        simp [List.getD, List.getElem?_eq_getElem hu']
      have hgeLo : ¬ v < (if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) := by
        by_cases hk0 : k = 0
        · simp [Nat.beq_eq.mpr hk0]; omega
        · simp only [nat_beq_false hk0, Bool.false_eq_true, ite_false, getNatD_eq_getD_281,
            list_take_getD_281 (show 0 < k by omega), hget5 0 (by omega)]
          have hfl := isCanonLinkPure_first_le (by omega) hlen hcan hkLt; omega
      rw [nat_blt_false hgeLo] at hvTry; simp only [Bool.false_eq_true, ite_false] at hvTry
      have hNotLastBad : (Nat.beq rem 0 && Nat.ble 2 k && Nat.blt v (getNatD (link.take k) 1 5)) = false := by
        by_cases hr0 : rem = 0
        · by_cases hk2 : 2 ≤ k
          · have hkd1 : k = d - 1 := by omega
            rw [getNatD_eq_getD_281, list_take_getD_281 (show 1 < k by omega), hget5 1 (by omega)]
            have hlast := isCanonLinkPure_last_ge_snd hd2 hlen hcan
            have hblt : Nat.blt v (link.getD 1 0) = false := nat_blt_false (by dsimp [v]; rw [hkd1]; omega)
            simp only [Nat.beq_eq.mpr hr0, Nat.ble_eq.mpr hk2, hblt, Bool.and_false]
          · simp [nat_ble_false hk2]
        · simp [nat_beq_false hr0]
      rw [hNotLastBad] at hvTry; simp only [Bool.false_eq_true, ite_false] at hvTry
      have hmidSucc : (if (Nat.ble 8 d && Nat.ble 2 k) = true then
          (if 8 ≤ d then cp3MidSum281 d link k else 0) +
            cp3ForDeg281 d (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
        else if 8 ≤ d then cp3MidSum281 d link k else 0) =
          (if 8 ≤ d then cp3MidSum281 d link (d - rem) else 0) := by
        by_cases hd8 : 8 ≤ d
        · simp only [hd8, ite_true, Nat.ble_eq.mpr hd8, Bool.true_and]
          by_cases hk2 : 2 ≤ k
          · simp only [Nat.ble_eq.mpr hk2, ite_true, getNatD_eq_getD_281,
              list_take_getD_281 (show k - 2 < k by omega), list_take_getD_281 (show k - 1 < k by omega)]
            have hk3 : d - rem = (k - 2) + 3 := by omega
            have hk2' : k = (k - 2) + 2 := by omega
            rw [hk3, cp3MidSum281, ← hk2']
            congr 1; unfold cp3Term281
            have h1 : (k - 2 + 1 + d - 1) % d = k - 2 := by
              have : k - 2 + 1 + d - 1 = (k - 2) + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : k - 2 + 1 = k - 1 := by omega
            have h3 : (k - 1 + 1) % d = k := by rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hkLt]
            rw [h1, h2, h3, hget5 k hkLt]
          · simp only [nat_ble_false hk2, Bool.false_eq_true, ite_false]
            rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
            · rw [show d - rem = 1 by omega, hk0]; rfl
            · rw [show d - rem = 2 by omega, hk1]; rfl
        · simp [hd8, nat_ble_false hd8]
      have hNotPruned : (if Nat.ble 8 d = true then
          Nat.ble (if Nat.beq k 0 = true then d * maxCpMinForDeg281 d (v - 5)
            else if Nat.beq k 1 = true then
              maxCpBCForDeg281 d (v - 5) ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
                (d - 1) * maxCpMinForDeg281 d ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)
            else if Nat.beq rem 0 = true then
              (if (Nat.ble 8 d && Nat.ble 2 k) = true then
                (if 8 ≤ d then cp3MidSum281 d link k else 0) +
                  cp3ForDeg281 d (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
              else if 8 ≤ d then cp3MidSum281 d link k else 0) +
              cp3ForDeg281 d (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
              cp3ForDeg281 d (v - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)
                (getNatD (link.take k) 1 5 - 5)
            else
              (if (Nat.ble 8 d && Nat.ble 2 k) = true then
                (if 8 ≤ d then cp3MidSum281 d link k else 0) +
                  cp3ForDeg281 d (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
              else if 8 ≤ d then cp3MidSum281 d link k else 0) +
              maxCpBCForDeg281 d (getNatD (link.take k) 1 5 - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
              maxCpBCForDeg281 d (getNatD (link.take k) (k - 1) 5 - 5) (v - 5) +
              rem * maxCpMinForDeg281 d ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)) threshNat
        else false) = false := by
        by_cases hd8 : 8 ≤ d
        · simp only [Nat.ble_eq.mpr hd8, ite_true]
          have hgt := hcp hd8
          apply nat_ble_false
          by_cases hk0 : k = 0
          · simp only [Nat.beq_eq.mpr hk0, ite_true]
            have h0 := cp3PrefixSum281_tail_le_min hlen h59 hcan (by omega) d (Nat.le_refl d)
            rw [Nat.sub_self, cp3PrefixSum281, Nat.zero_add] at h0
            have hv0 : v = link.getD 0 0 := by dsimp [v]; rw [hk0]
            rw [hv0]; omega
          · simp only [nat_beq_false hk0, Bool.false_eq_true, ite_false]
            by_cases hk1 : k = 1
            · simp only [Nat.beq_eq.mpr hk1, ite_true, getNatD_eq_getD_281, list_take_getD_281 (show 0 < k by omega)]
              have ht := cp3PrefixSum281_tail_le_min hlen h59 hcan (by omega) (d - 1) (by omega)
              rw [show d - (d - 1) = 1 by omega, cp3PrefixSum281, cp3PrefixSum281, Nat.zero_add] at ht
              have h0 := cp3Term281_zero_le_maxCpBC hlen h59 hd2
              have hv1 : v = link.getD 1 5 := by dsimp [v]; rw [hk1, hget5 1 (by omega)]
              rw [hv1, hget5 0 (by omega)]; rw [hget5 0 (by omega)] at h0; omega
            · simp only [nat_beq_false hk1, Bool.false_eq_true, ite_false]
              have hmid8 := hmidSucc
              rw [Nat.ble_eq.mpr hd8] at hmid8
              rw [hmid8]
              simp only [hd8, ite_true, getNatD_eq_getD_281,
                list_take_getD_281 (show 0 < k by omega),
                list_take_getD_281 (show 1 < k by omega),
                list_take_getD_281 (show k - 1 < k by omega)]
              by_cases hr0 : rem = 0
              · simp only [Nat.beq_eq.mpr hr0, ite_true]
                have hkd : d - rem = d := by omega
                have hkd1 : k = d - 1 := by omega
                rw [hkd]
                have hfull := cp3PrefixSum281_eq_zero_add_mid (d := d) link d hd2
                have ht0 : cp3Term281 d link 0 = cp3ForDeg281 d (v - 5) (link.getD 0 5 - 5) (link.getD 1 5 - 5) := by
                  unfold cp3Term281
                  rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega),
                      Nat.mod_eq_of_lt (show 1 < d by omega), hget5 (d - 1) (by omega)]
                  dsimp [v]; rw [hkd1]
                have htl : cp3Term281 d link (d - 1) = cp3ForDeg281 d (link.getD (k - 1) 5 - 5) (v - 5) (link.getD 0 5 - 5) := by
                  unfold cp3Term281
                  have h1 : (d - 1 + d - 1) % d = k - 1 := by
                    have : d - 1 + d - 1 = (k - 1) + d := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  have h2 : (d - 1 + 1) % d = 0 := by rw [show d - 1 + 1 = d by omega, Nat.mod_self]
                  rw [h1, h2, hget5 (d - 1) (by omega)]
                  dsimp [v]; rw [hkd1]
                omega
              · simp only [nat_beq_false hr0, Bool.false_eq_true, ite_false]
                have hub := cp3PrefixSum281_prefix_ub (k := d - rem) hlen h59 hcan hd2 (by omega) (by omega)
                have hkm2 : d - rem - 2 = k - 1 := by omega
                have hkm1 : d - rem - 1 = k := by omega
                have hdrem : d - (d - rem) = rem := by omega
                rw [hkm2, hkm1, hdrem, hget5 k hkLt, hget5 0 (by omega)] at hub
                rw [hget5 0 (by omega)]
                dsimp [v]; omega
        · simp [nat_ble_false hd8]
      rw [hNotPruned] at hvTry; simp only [Bool.false_eq_true, ite_false] at hvTry
      rw [isCanonLinkPure_canonPrefixOk hlen hcan hkLt] at hvTry
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hvTry
      have htakeSucc : link.take k ++ [v] = link.take (d - rem) := by
        have hkltL : k < link.length := by omega
        have heq1 : d - rem = k + 1 := by omega
        rw [heq1, List.take_add_one, List.getElem?_eq_getElem hkltL]
        simp only [Option.toList_some, v, List.getD, List.getElem?_eq_getElem hkltL, Option.getD_some]
      rw [htakeSucc, hmidSucc] at hvTry
      exact enumDegSignedDPAux_sound hd2 hlen h59 hcan hcp rem (by omega) hvTry

/-! ### `checkWordSignedDP_sound` & Master Theorem `signedH9_extract` -/

private theorem evalBuildInAllGen_split (α : Nat → Nat) (d : Nat) (link : List Nat) :
    ∀ is : List Nat,
      evalInstListLocal α (buildInAllGen rules281.toList d link is).1 =
        (is.map fun i => evalInstListLocal α (buildInSectorPure d link i rules281.toList).1).foldl (· + ·) 0 ∧
      evalInstListLocal α (buildInAllGen rules281.toList d link is).2 =
        (is.map fun i => evalInstListLocal α (buildInSectorPure d link i rules281.toList).2).foldl (· + ·) 0 := by
  have hfold : ∀ (l : List Int) (init : Int), l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + x), ih x]; omega
  intro is; induction is with
  | nil => exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    unfold buildInAllGen
    simp only [evalInstListLocal_append, List.map_cons, List.foldl_cons, Int.zero_add]
    rw [hfold _ (evalInstListLocal α (buildInSectorPure d link i rules281.toList).1),
        hfold _ (evalInstListLocal α (buildInSectorPure d link i rules281.toList).2), ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem buildInAllGen_append (ps : List Part3B) (d : Nat) (link : List Nat) (a b : List Nat) :
    buildInAllGen ps d link (a ++ b) =
      ((buildInAllGen ps d link a).1 ++ (buildInAllGen ps d link b).1,
       (buildInAllGen ps d link a).2 ++ (buildInAllGen ps d link b).2) := by
  induction a with
  | nil => simp [buildInAllGen]
  | cons i rest ih =>
    simp only [List.cons_append, buildInAllGen, ih, List.append_assoc]

theorem checkWordSignedDP_sound {d : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (embs : List EmbWildItem)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < 20 * (6 - (d : Int)) +
      (evalInstListLocal α (buildUbGen rules281.toList d link).1 -
       evalInstListLocal α (buildUbGen rules281.toList d link).2))
    (hWord : checkWordSignedDP d (outPos281 d) (outNegClq281 d)
      (buildPosSubTable281 d) (buildNegSubTable281 d) (embs.map entryOfEmbItem) link = true) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  let v := valAt d link α
  let spBox := link.map fun x => (x, x)
  have hd0 : 0 < d := by omega
  have hvSp : ∀ u < d, v u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
  have hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9 := valAt_bounds hlen h59 hα
  have hdom0 : domSat v [] := fun k => ⟨inMask_31 (hv59 k).1 (hv59 k).2, Nat.le_refl 31⟩
  have hspV : ∀ u < d, (getIv spBox u).1 ≤ v u ∧ v u ≤ (getIv spBox u).2 := by
    intro u hu
    have hu' : u < link.length := by omega
    rw [getIv_eq_getD]
    simp only [spBox, List.getD, List.getElem?_map, List.getElem?_eq_getElem hu', Option.map_some, Option.getD_some]
    rw [hvSp u hu]; simp [List.getD, List.getElem?_eq_getElem hu']
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have hExtractEmb : (∃ e ∈ embs.map entryOfEmbItem, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev v e.2 = true) →
      ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
        evalCondIvDihV d rot isRev v (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
    rintro ⟨e, heMem, rot, hrot, isRev, hev⟩
    rw [List.mem_map] at heMem
    obtain ⟨item, hitemMem, rfl⟩ := heMem
    obtain ⟨eid, heid, rfl⟩ := List.getElem_of_mem hitemMem
    refine ⟨eid, heid, rot, hrot, isRev, ?_⟩
    have hget : embs.getD eid (0, [], false, [], [], []) = embs[eid] := by
      simp [List.getD, List.getElem?_eq_getElem heid]
    rw [hget]; exact hev
  unfold checkWordSignedDP at hWord
  dsimp only at hWord
  by_cases hd9 : 9 ≤ d
  · -- Large degree: `9 ≤ d ≤ 14`
    have hL : Nat.ble 9 d = true := Nat.ble_eq.mpr hd9
    have h6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    have h5f : Nat.beq d 5 = false := nat_beq_false (by omega)
    simp only [hL, h6, h5f, ite_true, Bool.false_eq_true, ite_false] at hWord
    have hfbS := collectForbidsLoop_sound (v := v) hd0 hlen hvSp
      (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) []
    cases hfb : collectForbidsLoop d spBox link (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) [] with
    | none =>
      rw [hfb] at hfbS; exact hExtractEmb hfbS
    | some fbs =>
      rw [hfb] at hfbS hWord; dsimp only at hWord
      apply Classical.byContradiction; intro hNoHit
      have hNoFb : ∀ fb ∈ fbs, evalCondIv v fb = false := by
        intro fb hfbMem
        apply Bool.eq_false_iff.mpr; intro ht
        rcases hfbS fb hfbMem with hm | ⟨_, himp⟩
        · cases hm
        · exact hNoHit (hExtractEmb (himp ht))
      -- Verify `buildLargeSecs` invariant:
      have hbuild : ∀ (rem : Nat) (accS : List SSecT) (accOff : Nat), rem ≤ d →
          AllSSecsOk d true v accS →
          let p := checkWordSignedDP.buildLargeSecs d (buildPosSubTable281 d) (buildNegSubTable281 d) link rem accS accOff
          AllSSecsOk d true v p.1 ∧
          (evalInstListLocal α (buildInAllGen rules281.toList d link ((List.range d).drop (d - rem))).1 -
           evalInstListLocal α (buildInAllGen rules281.toList d link ((List.range d).drop (d - rem))).2) +
           (p.2 : Int) + (evalSSecsT true v accS : Int) ≤
          (accOff : Int) + (evalSSecsT true v p.1 : Int) := by
        intro rem
        induction rem with
        | zero =>
          intro accS accOff _ haccOk
          have hdrop : (List.range d).drop (d - 0) = [] := List.drop_eq_nil_iff.mpr (by simp)
          rw [hdrop]; simp only [checkWordSignedDP.buildLargeSecs, buildInAllGen, evalInstListLocal]
          exact ⟨haccOk, by omega⟩
        | succ r ih =>
          intro accS accOff hrle haccOk
          let i := d - 1 - r
          have hi : i < d := by omega
          have hdrop : (List.range d).drop (d - (r + 1)) = i :: (List.range d).drop (d - r) := by
            have h1 : d - (r + 1) = i := by omega
            have h2 : i + 1 = d - r := by omega
            rw [h1, List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range, h2]
          unfold checkWordSignedDP.buildLargeSecs
          dsimp only
          have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
          have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
          have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
          have hip2 : (i + 2) % d < d := Nat.mod_lt _ hd0
          have hsec := sector281_tables_sound hd5 hlen h59 hα hi
          have hkarp := karp_281_sector_bound hd9 hi hlen h59 hα
          -- Need `posSub` lt & mutex, `negSub` lt
          let lp := link.getD ((i + d - 1) % d) 0
          let L := link.getD i 0
          let ln := link.getD ((i + 1) % d) 0
          have hPosProps : (∀ clq ∈ getPosSub (buildPosSubTable281 d) L lp ln, ∀ r ∈ clq, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) ∧
              SecMutex (shiftVal d i v) (getPosSub (buildPosSubTable281 d) L lp ln) ∧
              (∀ r ∈ getNegSub (buildNegSubTable281 d) L lp ln, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) := by
            have hL59 := h59 i hi; have hlp59 := h59 _ him1; have hln59 := h59 _ hip1
            by_cases hL9 : L = 9
            · rw [hL9]; simp [getPosSub, getNegSub, SecMutex]
            · have hL8 : L ≤ 8 := by omega
              rw [getPosSub_buildPosSubTable281 hL59.1 hL8 hlp59 hln59,
                  getNegSub_buildNegSubTable281 hL59.1 hL8 hlp59 hln59]
              have hv0_0 : shiftVal d i v 0 = L := by rw [shiftVal_spoke hd0, Nat.zero_add, Nat.mod_eq_of_lt hi, hvSp i hi]
              have hv0_1 : shiftVal d i v 1 = ln := by rw [shiftVal_spoke (by omega), show 1 + i = i + 1 by omega, hvSp _ hip1]
              have hv0_m1 : shiftVal d i v (d - 1) = lp := by rw [shiftVal_spoke (by omega), show d - 1 + i = i + d - 1 by omega, hvSp _ him1]
              have hcol := collapseR2Rules_sound (v1 := valAtR2 d link i α) (v2 := shiftVal d i v)
                (fun k hk => valAtR2_lt_5d hk) (narrowInSec3 d lp L ln (rawPos281 d L))
              have hnarN := narrowInSec3_sound hv0_0 hv0_1 hv0_m1 (rawNeg281 d L)
              refine ⟨buildMutexCliques_lt hcol.2, buildMutexCliques_mutex _ _, ?_⟩
              intro r hr cs hcs c hc
              obtain ⟨r0, hr0, cs0, hcs0, hc0⟩ := hnarN.2 r hr cs hcs c hc
              rw [rawNeg281, List.mem_filterMap] at hr0
              obtain ⟨p, _, hcomp⟩ := hr0
              exact compileInAtDegSigned_neg_lt hd5 (by omega) p hcomp cs0 hcs0 c hc0
          let capI := cp5Nat281 (link.getD ((i + d - 2) % d) 0 - 5) (lp - 5) (L - 5) (ln - 5) (link.getD ((i + 2) % d) 0 - 5)
          have hmk := mkLargeSecSigned_sound hd0 hi hlen capI
            (getPosSub (buildPosSubTable281 d) L lp ln) (getNegSub (buildNegSubTable281 d) L lp ln)
            hPosProps.1 hPosProps.2.1 hPosProps.2.2
          have hgetEqs : getNatD link ((i + d - 2) % d) 5 = link.getD ((i + d - 2) % d) 0 ∧
              getNatD link ((i + d - 1) % d) 5 = lp ∧ getNatD link i 5 = L ∧
              getNatD link ((i + 1) % d) 5 = ln ∧ getNatD link ((i + 2) % d) 5 = link.getD ((i + 2) % d) 0 := by
            refine ⟨by rw [getNatD_eq_getD_281, hget5 _ him2],
                    by rw [getNatD_eq_getD_281, hget5 _ him1],
                    by rw [getNatD_eq_getD_281, hget5 i hi],
                    by rw [getNatD_eq_getD_281, hget5 _ hip1],
                    by rw [getNatD_eq_getD_281, hget5 _ hip2]⟩
          rw [hgetEqs.1, hgetEqs.2.1, hgetEqs.2.2.1, hgetEqs.2.2.2.1, hgetEqs.2.2.2.2]
          rcases hmkEq : mkLargeSecSigned d i link capI
              (getPosSub (buildPosSubTable281 d) L lp ln) (getNegSub (buildNegSubTable281 d) L lp ln) with ⟨sI, offI⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          have haccOk' : AllSSecsOk d true v (sI :: accS) := by
            intro s hs; rcases List.mem_cons.mp hs with rfl | hsr
            · exact hmk.1
            · exact haccOk s hsr
          have ihRec := ih (sI :: accS) (accOff + offI) (by omega) haccOk'
          dsimp only at ihRec ⊢
          refine ⟨ihRec.1, ?_⟩
          rw [hdrop]
          unfold buildInAllGen
          simp only [evalInstListLocal_append]
          have hsec' : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 ≤
              (evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable281 d) L lp ln)) : Int) ∧
              ((match getNegSub (buildNegSubTable281 d) L lp ln with
                | [] => ([], 0)
                | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
               evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                | [] => ([], 0)
                | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int) ≤
              evalInstListLocal α (buildInSectorPure d link i rules281.toList).2 := by
            dsimp only at hsec
            rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at hsec
            exact ⟨hsec.1, hsec.2.2.2⟩
          have hcapI : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 -
              evalInstListLocal α (buildInSectorPure d link i rules281.toList).2 ≤ (capI : Int) :=
            karp_281_sector_bound hd9 hi hlen h59 hα
          have hnetI : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 -
              evalInstListLocal α (buildInSectorPure d link i rules281.toList).2 + (offI : Int) ≤
              (evalSSecT true v sI : Int) := by
            have hle1 : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 -
                evalInstListLocal α (buildInSectorPure d link i rules281.toList).2 ≤
                min ((evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable281 d) L lp ln)) : Int) -
                     ((match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
                      evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int))
                    (capI : Int) := by
              have h1 := hsec'.1; have h2 := hsec'.2
              exact Int.le_min.mpr ⟨by omega, hcapI⟩
            have h3 : min ((evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable281 d) L lp ln)) : Int) -
                     ((match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
                      evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int))
                    (capI : Int) + (offI : Int) ≤ (evalSSecT true v sI : Int) := by
              simpa only [Int.natCast_add] using hmk.2
            omega
          have hrec2 := ihRec.2
          simp only [evalSSecsT] at hrec2
          omega
      have hb0 := hbuild d [] 0 (Nat.le_refl d) (fun _ h => by cases h)
      rcases hbe : checkWordSignedDP.buildLargeSecs d (buildPosSubTable281 d) (buildNegSubTable281 d) link d [] 0 with ⟨secs0, totShift⟩
      rw [hbe] at hb0 hWord; dsimp only at hb0 hWord
      have hubLarge : evalInstListLocal α (buildUbGen rules281.toList d link).1 -
          evalInstListLocal α (buildUbGen rules281.toList d link).2 + (totShift : Int) ≤
          (evalSSecsT true v secs0 : Int) := by
        unfold buildUbGen
        have hcondF : (5 ≤ d && d ≤ 8) = false := by simp [show ¬ d ≤ 8 by omega]
        simp only [hcondF, Bool.false_eq_true, ite_false, List.nil_append]
        have hb0' := hb0.2
        simp only [Nat.sub_self, List.drop_zero, evalSSecsT] at hb0'
        omega
      cases hfast : Nat.ble (sumSSecUBs secs0 0) (20 * (d - 6) + totShift) with
      | true =>
        have hle := Nat.ble_eq.mp hfast
        have hss := evalSSecsT_le_sumSSecUBs true v secs0 hb0.1
        omega
      | false =>
        rw [hfast] at hWord; dsimp only at hWord
        have hbb := solvePredBBSigned_sound hv59 d true 0 (20 * (d - 6) + totShift) 60 [] 0 [] secs0 (tagFbs d fbs)
          hdom0 (fun _ h => by cases h) hb0.1 (tagFbs_ok d v fbs hNoFb) hWord
        simp only [evalOutListT] at hbb
        omega
  · -- Small degree: `5 ≤ d ≤ 8`
    have hd8 : d ≤ 8 := by omega
    have hL : Nat.ble 9 d = false := nat_ble_false hd9
    simp only [hL, Bool.false_eq_true, ite_false] at hWord
    have houtS := out281_sound hd5 hd8 hlen h59 hα
    have hnarO := initNarrowOut_sound hspV (outPos281 d) 0
    rcases hnoEq : initNarrowOut d spBox (outPos281 d) 0 with ⟨aoP0, accP0⟩
    rw [hnoEq] at hnarO hWord; dsimp only at hnarO hWord
    -- Verify `buildSmallSecs` invariant
    have hbuildS : ∀ (rem : Nat) (aoAcc : List OutRule) (lbAcc : Nat) (secAcc : List SSecT), rem ≤ d →
        AllSSecsOk d false v secAcc →
        let p := checkWordSignedDP.buildSmallSecs d (buildPosSubTable281 d) (buildNegSubTable281 d) link rem aoAcc lbAcc secAcc
        AllSSecsOk d false v p.2.2 ∧
        evalInstListLocal α (buildInAllGen rules281.toList d link ((List.range d).drop (d - rem))).1 +
          (evalSSecsT false v secAcc : Int) ≤ (evalSSecsT false v p.2.2 : Int) ∧
        (p.2.1 : Int) + (evalOutList v p.1 : Int) ≤
          (lbAcc : Int) + (evalOutList v aoAcc : Int) +
          evalInstListLocal α (buildInAllGen rules281.toList d link ((List.range d).drop (d - rem))).2 := by
      intro rem
      induction rem with
      | zero =>
        intro aoAcc lbAcc secAcc _ haccOk
        have hdrop : (List.range d).drop (d - 0) = [] := List.drop_eq_nil_iff.mpr (by simp)
        rw [hdrop]; simp only [checkWordSignedDP.buildSmallSecs, buildInAllGen, evalInstListLocal]
        exact ⟨haccOk, by omega, by omega⟩
      | succ r ih =>
        intro aoAcc lbAcc secAcc hrle haccOk
        let i := d - 1 - r
        have hi : i < d := by omega
        have hdrop : (List.range d).drop (d - (r + 1)) = i :: (List.range d).drop (d - r) := by
          have h1 : d - (r + 1) = i := by omega
          have h2 : i + 1 = d - r := by omega
          rw [h1, List.drop_eq_getElem_cons (by simp [hi]), List.getElem_range, h2]
        unfold checkWordSignedDP.buildSmallSecs; dsimp only
        have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
        have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
        have hgetEqs : getNatD link ((i + d - 1) % d) 5 = link.getD ((i + d - 1) % d) 0 ∧
            getNatD link i 5 = link.getD i 0 ∧ getNatD link ((i + 1) % d) 5 = link.getD ((i + 1) % d) 0 := by
          refine ⟨by rw [getNatD_eq_getD_281, hget5 _ him1],
                  by rw [getNatD_eq_getD_281, hget5 i hi],
                  by rw [getNatD_eq_getD_281, hget5 _ hip1]⟩
        rw [hgetEqs.1, hgetEqs.2.1, hgetEqs.2.2]
        have hsec := sector281_tables_sound hd5 hlen h59 hα hi
        dsimp only at hsec; rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at hsec
        have hnegShiftAdd : ∀ (nr : List InRule) (acc : Nat),
            (narrowShiftNegToOut d i link nr acc).1 = (narrowShiftNegToOut d i link nr 0).1 ∧
            (narrowShiftNegToOut d i link nr acc).2 = acc + (narrowShiftNegToOut d i link nr 0).2 := by
          intro nr; induction nr with
          | nil => intro acc; simp [narrowShiftNegToOut]
          | cons r0 rs0 rih =>
            intro acc; rcases r0 with ⟨w, brs⟩
            simp only [narrowShiftNegToOut, Nat.zero_add]
            cases narrowShiftBrs d i link brs with
            | nil => exact rih acc
            | cons b0 bs =>
              cases bs with
              | cons _ _ => simpa using rih acc
              | nil =>
                cases b0 with
                | nil =>
                  dsimp only
                  have h1 := rih (acc + w); have h2 := rih w
                  exact ⟨h1.1.trans h2.1.symm, by omega⟩
                | cons _ _ =>
                  have h1 := rih acc
                  exact ⟨by simp [h1.1], h1.2⟩
        have htP := tagClqs_sound d v (narrowShiftCliques d (d - 1 - r) link (getPosSub (buildPosSubTable281 d) (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0))) hsec.2.1
        rcases htpEq : tagClqs d (narrowShiftCliques d (d - 1 - r) link (getPosSub (buildPosSubTable281 d) (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0))) with ⟨sm, tc⟩
        rw [htpEq] at htP; dsimp only at htP ⊢
        let secI : SSecT := (0, sm, sumClqsMaxT tc 0, tc, 0, [])
        have haccOk' : AllSSecsOk d false v (secI :: secAcc) := by
          intro s hs; rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨htP.2, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), rfl⟩
          · exact haccOk s hsr
        have hfinishStep : ∀ (o1 : List OutRule) (lb1 : Nat),
            (lb1 : Int) + (evalOutList v o1 : Int) ≤
              (lbAcc : Int) + evalInstListLocal α (buildInSectorPure d link i rules281.toList).2 →
            let p := checkWordSignedDP.buildSmallSecs d (buildPosSubTable281 d) (buildNegSubTable281 d) link r (o1 ++ aoAcc) lb1 (secI :: secAcc)
            AllSSecsOk d false v p.2.2 ∧
            evalInstListLocal α (buildInAllGen rules281.toList d link ((List.range d).drop (d - (r + 1)))).1 +
              (evalSSecsT false v secAcc : Int) ≤ (evalSSecsT false v p.2.2 : Int) ∧
            (p.2.1 : Int) + (evalOutList v p.1 : Int) ≤
              (lbAcc : Int) + (evalOutList v aoAcc : Int) +
              evalInstListLocal α (buildInAllGen rules281.toList d link ((List.range d).drop (d - (r + 1)))).2 := by
          intro o1 lb1 ho1Bound
          have ihRec := ih (o1 ++ aoAcc) lb1 (secI :: secAcc) (by omega) haccOk'
          dsimp only at ihRec ⊢
          refine ⟨ihRec.1, ?_, ?_⟩
          · rw [hdrop]; unfold buildInAllGen; simp only [evalInstListLocal_append]
            have h1 := ihRec.2.1
            have h2 : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 ≤ (evalClqsT v tc : Int) := by
              rw [htP.1]; exact hsec.1
            dsimp only [secI] at h1 ⊢
            simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false] at h1
            omega
          · rw [hdrop]; unfold buildInAllGen; simp only [evalInstListLocal_append]
            have h1 := ihRec.2.2; simp only [evalOutList_append] at h1; omega
        have hsecNeg := hsec.2.2.2
        cases hn : getNegSub (buildNegSubTable281 d) (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0) with
        | nil =>
          dsimp only
          have hn' : getNegSub (buildNegSubTable281 d) (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) = [] := hn
          rw [hn'] at hsecNeg; dsimp only at hsecNeg
          simp only [evalOutList] at hsecNeg
          exact hfinishStep [] lbAcc (by simp only [evalOutList]; omega)
        | cons r0 rs0 =>
          dsimp only
          have hn' : getNegSub (buildNegSubTable281 d) (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) = r0 :: rs0 := hn
          rw [hn'] at hsecNeg; dsimp only at hsecNeg
          have hadd := hnegShiftAdd (r0 :: rs0) lbAcc
          have h4 : (((narrowShiftNegToOut d i link (r0 :: rs0) 0).2 + evalOutList v (narrowShiftNegToOut d i link (r0 :: rs0) 0).1 : Nat) : Int) ≤
              evalInstListLocal α (buildInSectorPure d link i rules281.toList).2 := hsecNeg
          rcases hns : narrowShiftNegToOut d (d - 1 - r) link (r0 :: rs0) lbAcc with ⟨o1, lb1⟩
          rw [hns] at hadd; dsimp only at hadd ⊢
          exact hfinishStep o1 lb1 (by rw [hadd.1, hadd.2]; omega)
    have hbS := hbuildS d aoP0 accP0 [] (Nat.le_refl d) (fun _ h => by cases h)
    rcases hbsEq : checkWordSignedDP.buildSmallSecs d (buildPosSubTable281 d) (buildNegSubTable281 d) link d aoP0 accP0 [] with ⟨ao0, acc0, secsPos⟩
    rw [hbsEq] at hbS hWord; dsimp only at hbS hWord
    -- Account for `outNegClqs`
    have hnarNegOut := initNarrowCliquesInSec_sound hspV (outNegClq281 d)
    have hmutNegRaw : SecMutex v (outNegClq281 d) := by
      unfold outNegClq281
      split
      · intro _ hm; cases hm
      · exact buildMutexCliques_mutex v _
    have hmutNegOut := initNarrowCliquesInSec_mutex hspV hmutNegRaw
    let outNegNar := initNarrowCliquesInSec d spBox (outNegClq281 d)
    let secs0 : List SSecT :=
      match outNegNar with
      | [] => secsPos
      | _ =>
          let (smN, tcN) := tagClqs d outNegNar
          (0, smN, sumClqsMaxT tcN 0, tcN, 0, []) :: secsPos
    have hsecs0Ok : AllSSecsOk d false v secs0 ∧
        (evalSSecsT false v secs0 : Int) = (evalSSecsT false v secsPos : Int) + (evalCliquesSum v outNegNar : Int) := by
      dsimp only [secs0]
      cases hne : outNegNar with
      | nil => exact ⟨hbS.1, by simp [evalCliquesSum]⟩
      | cons c0 cs0 =>
        have htN := tagClqs_sound d v (c0 :: cs0) (hne ▸ hmutNegOut)
        rcases htEq : tagClqs d (c0 :: cs0) with ⟨smN, tcN⟩
        rw [htEq] at htN; dsimp only at htN
        refine ⟨fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨htN.2, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), rfl⟩
          · exact hbS.1 s hsr
        · simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false, htN.1]; omega
    -- Relate `buildUbGen` net charge to `evalSSecsT false v secs0 - (acc0 + evalOutList v ao0)`:
    have hnetSmall : evalInstListLocal α (buildUbGen rules281.toList d link).1 -
        evalInstListLocal α (buildUbGen rules281.toList d link).2 ≤
        (evalSSecsT false v secs0 : Int) - ((acc0 + evalOutList v ao0) : Int) := by
      unfold buildUbGen
      have hcondT : (5 ≤ d && d ≤ 8) = true := by simp [hd5, hd8]
      simp only [hcondT, ite_true, evalInstListLocal_append]
      have h1 : (evalOutList v (outPos281 d) : Int) = evalInstListLocal α (buildOutAllPure d link rules281.toList).2 := houtS.1
      have h2 : (evalCliquesSum v (outNegClq281 d) : Int) = evalInstListLocal α (buildOutAllPure d link rules281.toList).1 := houtS.2.1
      have hdd : (List.range d).drop (d - d) = List.range d := by simp
      have h3a : evalInstListLocal α (buildInAllGen rules281.toList d link (List.range d)).1 ≤ (evalSSecsT false v secsPos : Int) := by
        have h := hbS.2.1; rw [hdd] at h; have h0 : evalSSecsT false v [] = 0 := rfl; rw [h0] at h; omega
      have h3b : (acc0 : Int) + (evalOutList v ao0 : Int) ≤
          (accP0 : Int) + (evalOutList v aoP0 : Int) + evalInstListLocal α (buildInAllGen rules281.toList d link (List.range d)).2 := by
        have h := hbS.2.2; rw [hdd] at h; exact h
      have h4 : (evalSSecsT false v secs0 : Int) = (evalSSecsT false v secsPos : Int) + (evalCliquesSum v (initNarrowCliquesInSec d spBox (outNegClq281 d)) : Int) := hsecs0Ok.2
      have h5 : evalInstListLocal α (buildOutAllPure d link rules281.toList).1 ≤ (evalCliquesSum v (initNarrowCliquesInSec d spBox (outNegClq281 d)) : Int) := by
        omega
      have h6 : (accP0 : Int) + (evalOutList v aoP0 : Int) = evalInstListLocal α (buildOutAllPure d link rules281.toList).2 := by
        omega
      omega
    let needBonus := if Nat.beq d 5 then 20 else 0
    let threshBase := if Nat.ble 6 d then 20 * (d - 6) else 0
    have hPosNat : (threshBase : Int) + ((acc0 + evalOutList v ao0) : Int) <
        (needBonus : Int) + (evalSSecsT false v secs0 : Int) := by
      by_cases hd5eq : d = 5
      · subst hd5eq; dsimp [needBonus, threshBase]; omega
      · have h5f : Nat.beq d 5 = false := nat_beq_false hd5eq
        have h6t : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
        dsimp [needBonus, threshBase]; simp only [h5f, h6t, Bool.false_eq_true, ite_false, ite_true]; omega
    change (match Nat.ble (needBonus + sumSSecUBs secs0 0) (threshBase + acc0) with
      | true => true
      | false =>
          let aoT0 := tagOut d ao0
          let (ao1, secs1) :=
            match aoT0 with
            | [] => (aoT0, secs0)
            | _ => cancelOutInSigned aoT0 secs0
          match Nat.ble (needBonus + sumSSecUBs secs1 0) (threshBase + acc0) with
          | true => true
          | false =>
              let linkCnts := degCountsLinkAux link 0 0 0 0 0
              match collectForbidsLoop d spBox link linkCnts (embs.map entryOfEmbItem) [] with
              | none => true
              | some fbs => solvePredBBSigned d false needBonus threshBase 60 [] acc0 ao1 secs1 (tagFbs d fbs)) = true at hWord
    cases hfast1 : Nat.ble (needBonus + sumSSecUBs secs0 0) (threshBase + acc0) with
    | true =>
      exfalso
      have hle := Nat.ble_eq.mp hfast1
      have hss := evalSSecsT_le_sumSSecUBs false v secs0 hsecs0Ok.1
      omega
    | false =>
      rw [hfast1] at hWord; dsimp only at hWord
      have htO := tagOut_sound d v ao0
      let aoT0 := tagOut d ao0
      have hco : let p := match aoT0 with | [] => (aoT0, secs0) | _ => cancelOutInSigned aoT0 secs0
          AllOutMaskOk d p.1 ∧ AllSSecsOk d false v p.2 ∧
          evalSSecsT false v p.2 + evalOutListT v aoT0 = evalSSecsT false v secs0 + evalOutListT v p.1 := by
        cases ha : aoT0 with
        | nil => exact ⟨(fun _ h => by cases h), hsecs0Ok.1, rfl⟩
        | cons r0 rs0 => exact cancelOutInSigned_sound v (r0 :: rs0) secs0 (ha ▸ htO.2) hsecs0Ok.1
      rcases hcoEq : (match aoT0 with | [] => (aoT0, secs0) | _ => cancelOutInSigned aoT0 secs0) with ⟨ao1, secs1⟩
      have hcoEq' : (match tagOut d ao0 with | [] => (tagOut d ao0, secs0) | _ => cancelOutInSigned (tagOut d ao0) secs0) = (ao1, secs1) := hcoEq
      rw [hcoEq] at hco; rw [hcoEq'] at hWord; dsimp only at hco hWord
      have hcoEval := hco.2.2; rw [htO.1] at hcoEval
      cases hfast2 : Nat.ble (needBonus + sumSSecUBs secs1 0) (threshBase + acc0) with
      | true =>
        exfalso
        have hle := Nat.ble_eq.mp hfast2
        have hss := evalSSecsT_le_sumSSecUBs false v secs1 hco.2.1
        omega
      | false =>
        rw [hfast2] at hWord; dsimp only at hWord
        have hfbS := collectForbidsLoop_sound (v := v) hd0 hlen hvSp
          (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) []
        cases hfb : collectForbidsLoop d spBox link (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) [] with
        | none => rw [hfb] at hfbS; exact hExtractEmb hfbS
        | some fbs =>
          rw [hfb] at hfbS hWord; dsimp only at hWord
          apply Classical.byContradiction; intro hNoHit
          have hNoFb : ∀ fb ∈ fbs, evalCondIv v fb = false := by
            intro fb hfbMem
            apply Bool.eq_false_iff.mpr; intro ht
            rcases hfbS fb hfbMem with hm | ⟨_, himp⟩
            · cases hm
            · exact hNoHit (hExtractEmb (himp ht))
          have hbb := solvePredBBSigned_sound hv59 d false needBonus threshBase 60 [] acc0 ao1 secs1 (tagFbs d fbs)
            hdom0 hco.1 hco.2.1 (tagFbs_ok d v fbs hNoFb) hWord
          omega

/-- Helper: `checkEmbsActive586` implies both trie verification and `isActive586 = true` for every item. -/
theorem checkEmbsActive586_sound {d : Nat} {embs : List EmbWildItem}
    (h : checkEmbsActive586 d embs = true) :
    (∀ e ∈ embs, isActive586 e.1 = true) ∧ checkEmbListTrie d cfgTrie10 embs = true := by
  unfold checkEmbsActive586 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h

/-- **Master Pure-Kernel Signed Circular FST DP Extraction Theorem (`5 ≤ d ≤ 14`, `586` Configs)**:
Given a per-degree `SignedH9DP586` certificate (`posTbl_ok`, `negTbl_ok`, `outPos_ok`, `outNegClq_ok`,
`ok_dp`), EVERY canonical positive-charge `(link, α)` at `SCALE = 20` under `rules281` matches an
embedding item in `embs` at some dihedral orientation `(rot, isRev)`. -/
theorem signedH9_extract {d : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable) (embs : List EmbWildItem)
    (hOutPos : (outPos281 d == outPos) = true)
    (hOutNeg : (outNegClq281 d == outNegClqs) = true)
    (hPosTbl : beqPosSubTable (buildPosSubTable281 d) posTbl = true)
    (hNegTbl : beqNegSubTable (buildNegSubTable281 d) negTbl = true)
    (hDP : checkDegSignedDP d outPos outNegClqs posTbl negTbl embs = true)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < 20 * (6 - (d : Int)) +
      (evalInstListLocal α (buildUbGen rules281.toList d link).1 -
       evalInstListLocal α (buildUbGen rules281.toList d link).2)) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have h1 : outPos281 d = outPos := beq_iff_eq.mp hOutPos
  have h2 : outNegClq281 d = outNegClqs := eq_of_beq_inClique_list hOutNeg
  have h3 : buildPosSubTable281 d = posTbl := eq_of_beq_posSubTable hPosTbl
  have h4 : buildNegSubTable281 d = negTbl := eq_of_beq_negSubTable hNegTbl
  subst h1; subst h2; subst h3; subst h4
  have hd0 : 0 < d := by omega
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have hcp : 8 ≤ d → (if Nat.ble 6 d then 20 * (d - 6) else 0) < cp3PrefixSum281 d link d := by
    intro hd8
    have hb6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    simp only [hb6, ite_true]
    -- Show `evalInstListLocal (buildUbGen).1 - (buildUbGen).2 ≤ cp3PrefixSum281 d link d`!
    have hsecSum : ∀ n ≤ d,
        evalInstListLocal α (buildInAllGen rules281.toList d link (List.range n)).1 -
        evalInstListLocal α (buildInAllGen rules281.toList d link (List.range n)).2 ≤
          (cp3PrefixSum281 d link n : Int) := by
      intro n; induction n with
      | zero => intro _; simp [buildInAllGen, evalInstListLocal, cp3PrefixSum281]
      | succ k ih =>
        intro hk
        rw [List.range_succ, buildInAllGen_append]
        simp only [evalInstListLocal_append, buildInAllGen, List.append_nil, cp3PrefixSum281]
        have hkLt : k < d := by omega
        have him1 : (k + d - 1) % d < d := Nat.mod_lt _ hd0
        have hip1 : (k + 1) % d < d := Nat.mod_lt _ hd0
        have hterm : evalInstListLocal α (buildInSectorPure d link k rules281.toList).1 -
            evalInstListLocal α (buildInSectorPure d link k rules281.toList).2 ≤
            (cp3Term281 d link k : Int) := by
          unfold cp3Term281
          rw [hget5 _ him1, hget5 k hkLt, hget5 _ hip1]
          by_cases hd9 : 9 ≤ d
          · have hne8 : Nat.beq d 8 = false := nat_beq_false (by omega)
            unfold cp3ForDeg281; simp only [hne8, Bool.false_eq_true, ite_false]
            have hkp := karp_281_sector_bound hd9 hkLt hlen h59 hα
            have h0 := h59 ((k + d - 2) % d) (Nat.mod_lt _ hd0)
            have h1' := h59 ((k + d - 1) % d) him1
            have h2' := h59 k hkLt
            have h3' := h59 ((k + 1) % d) hip1
            have h4' := h59 ((k + 2) % d) (Nat.mod_lt _ hd0)
            have hle3 := cp5Nat281_le_cp3Upper281 (a := link.getD ((k + d - 2) % d) 0 - 5)
              (b := link.getD ((k + d - 1) % d) 0 - 5) (c := link.getD k 0 - 5)
              (dd := link.getD ((k + 1) % d) 0 - 5) (e := link.getD ((k + 2) % d) 0 - 5)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            omega
          · have hd8eq : d = 8 := by omega
            subst hd8eq
            unfold cp3ForDeg281; simp only [Nat.beq_refl, ite_true]
            have hsec := sector281_tables_sound (d := 8) (i := k) (by omega) hlen h59 hα hkLt
            dsimp only at hsec
            rw [hget5 _ him1, hget5 k hkLt, hget5 _ hip1] at hsec
            have hneg0 : 0 ≤ evalInstListLocal α (buildInSectorPure 8 link k rules281.toList).2 := by
              have h4 := hsec.2.2.2; omega
            have htab := cp3_deg8_table_ok
            unfold checkCp3Deg8TableOk at htab
            rw [Bool.and_eq_true] at htab
            have hL59 := h59 k hkLt; have hlp59 := h59 _ him1; have hln59 := h59 _ hip1
            by_cases hL9 : link.getD k 0 = 9
            · rw [hL9] at hsec; simp only [getPosSub, sumCliquesMax] at hsec; omega
            · have hbM : link.getD ((k + 8 - 1) % 8) 0 - 5 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
              have hcM : link.getD k 0 - 5 ∈ ([0, 1, 2, 3] : List Nat) := by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
              have hdM : link.getD ((k + 1) % 8) 0 - 5 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
              have hle8 := Nat.ble_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp htab.2 _ hbM) _ hcM) _ hdM)
              rw [Nat.sub_add_cancel hL59.1, Nat.sub_add_cancel hlp59.1, Nat.sub_add_cancel hln59.1] at hle8
              have h3 := hsec.2.2.1; omega
        have ih' := ih (by omega); omega
    have hsumAll := hsecSum d (Nat.le_refl d)
    by_cases hd9 : 9 ≤ d
    · unfold buildUbGen at hPos
      have hf : (5 ≤ d && d ≤ 8) = false := by simp [show ¬ d ≤ 8 by omega]
      simp only [hf, Bool.false_eq_true, ite_false, List.nil_append] at hPos
      omega
    · have hd8eq : d = 8 := by omega
      subst hd8eq
      unfold buildUbGen at hPos
      simp only [show (5 ≤ 8 && 8 ≤ 8) = true from rfl, ite_true, evalInstListLocal_append] at hPos
      have hout := out281_sound (d := 8) (by omega) (by omega) hlen h59 hα
      have htab := cp3_deg8_table_ok
      unfold checkCp3Deg8TableOk at htab
      rw [Bool.and_eq_true] at htab
      have hnegOutNil : outNegClq281 8 = [] := by
        cases h : outNegClq281 8 with | nil => rfl | cons _ _ => rw [h] at htab; cases htab.1
      rw [hnegOutNil] at hout
      simp only [evalCliquesSum] at hout
      have hposOut0 : 0 ≤ evalInstListLocal α (buildOutAllPure 8 link rules281.toList).2 := by omega
      have hnegOut0 : evalInstListLocal α (buildOutAllPure 8 link rules281.toList).1 ≤ 0 := by omega
      omega
  have hWord : checkWordSignedDP d (outPos281 d) (outNegClq281 d)
      (buildPosSubTable281 d) (buildNegSubTable281 d) (embs.map entryOfEmbItem) link = true := by
    unfold checkDegSignedDP at hDP
    have h0 := enumDegSignedDPAux_sound (outPos := outPos281 d) (outNegClqs := outNegClq281 d)
      (posTbl := buildPosSubTable281 d) (negTbl := buildNegSubTable281 d)
      (embEntries := embs.map entryOfEmbItem) (by omega : 2 ≤ d) hlen h59 hcan hcp d (Nat.le_refl d)
    simp only [Nat.sub_self, List.take_zero, cp3MidSum281, ite_self] at h0
    exact h0 hDP
  exact checkWordSignedDP_sound hd5 hd14 embs hlen h59 hα hPos hWord

#print axioms karp_281_sector_bound
#print axioms signedH9_extract

end SignedH9DP586

