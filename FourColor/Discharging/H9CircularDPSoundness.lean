import H9CircularDP
import DampedB2Soundness

/-!
# H9CircularDPSoundness: Complete Deductive Soundness of `H9CircularDP` (`5 ≤ d ≤ 14`)

Connects the unified pure-kernel witness-free Circular FST DP verifier (`H9CircularDP.checkDegDP`)
100% deductively to `DampedB2Core.evalCondIvDihV`, closing ALL `10 / 10` degrees `d = 5..14` with
**zero `B2Node` trees** and **zero gauge checkpoints**.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace H9CircularDP

open DampedB2Core DischargingExec DischargingPure

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)

private theorem nat_ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.ble_eq.mp hc)

private theorem nat_blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.blt_eq.mp hc)

private theorem memNat_iff (x : Nat) : ∀ xs : List Nat, memNat x xs = true ↔ x ∈ xs
  | [] => by simp [memNat]
  | y :: ys => by
      unfold memNat
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · simp [nat_beq_false h, memNat_iff x ys, h]

private theorem getNatD_eq_getD (xs : List Nat) (i dflt : Nat) :
    getNatD xs i dflt = xs.getD i dflt := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i'

/-! ## 2. Dihedral Pattern Instantiation Soundness -/

theorem evalCondIv_insCondIv (v : Nat → Nat) (c : CondIv) :
    ∀ cs : List CondIv,
      evalCondIv v (insCondIv c cs) =
        ((Nat.ble c.2.1 (v c.1) && Nat.ble (v c.1) c.2.2) && evalCondIv v cs)
  | [] => by rcases c with ⟨k, lo, hi⟩; simp only [insCondIv, evalCondIv, Bool.and_true]; cases (Nat.ble lo (v k) && Nat.ble (v k) hi) <;> rfl
  | x :: xs => by
      rcases c with ⟨k1, lo1, hi1⟩
      rcases x with ⟨k2, lo2, hi2⟩
      unfold insCondIv
      by_cases hle : Nat.ble k1 k2 = true
      · simp only [hle, ite_true, evalCondIv]
        cases (Nat.ble lo1 (v k1) && Nat.ble (v k1) hi1) <;>
        cases (Nat.ble lo2 (v k2) && Nat.ble (v k2) hi2) <;> simp
      · have hf : Nat.ble k1 k2 = false := Bool.eq_false_iff.mpr hle
        simp only [hf, Bool.false_eq_true, ite_false, evalCondIv]
        rw [evalCondIv_insCondIv v (k1, lo1, hi1) xs]
        cases (Nat.ble lo1 (v k1) && Nat.ble (v k1) hi1) <;>
        cases (Nat.ble lo2 (v k2) && Nat.ble (v k2) hi2) <;> simp

theorem evalCondIv_sortCondIv (v : Nat → Nat) :
    ∀ cs : List CondIv, evalCondIv v (sortCondIv cs) = evalCondIv v cs
  | [] => rfl
  | (k, lo, hi) :: rest => by
      simp only [sortCondIv, evalCondIv_insCondIv, evalCondIv_sortCondIv v rest, evalCondIv]
      cases (Nat.ble lo (v k) && Nat.ble (v k) hi) <;> simp

theorem mem_insCondIv {c x : CondIv} :
    ∀ {cs : List CondIv}, x ∈ insCondIv c cs ↔ x = c ∨ x ∈ cs
  | [] => by simp [insCondIv]
  | y :: ys => by
      unfold insCondIv
      by_cases hle : Nat.ble c.1 y.1 = true
      · simp [hle]
      · have hf : Nat.ble c.1 y.1 = false := Bool.eq_false_iff.mpr hle
        simp only [hf, Bool.false_eq_true, ite_false, List.mem_cons, mem_insCondIv]
        constructor
        · rintro (rfl | rfl | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm)
        · rintro (rfl | rfl | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm)

theorem mem_sortCondIv {x : CondIv} :
    ∀ {cs : List CondIv}, x ∈ sortCondIv cs ↔ x ∈ cs
  | [] => by simp [sortCondIv]
  | c :: rest => by
      simp only [sortCondIv, mem_insCondIv, List.mem_cons, mem_sortCondIv]

theorem dihB2Coord_ge_d {d rot : Nat} {isRev : Bool} {box : List Iv} {k tk : Nat}
    (hk : ¬ Nat.blt k d = true) (h : dihB2Coord d rot isRev box k = some tk) : d ≤ tk := by
  unfold dihB2Coord at h
  have hkf : Nat.blt k d = false := Bool.eq_false_iff.mpr hk
  simp only [hkf, Bool.false_eq_true, ite_false] at h
  by_cases h2 : Nat.blt k (2 * d) = true
  · simp only [h2, ite_true, Option.some.injEq] at h; omega
  · have h2f : Nat.blt k (2 * d) = false := Bool.eq_false_iff.mpr h2
    simp only [h2f, Bool.false_eq_true, ite_false] at h
    by_cases h3 : Nat.blt k (5 * d) = true
    · simp only [h3, ite_true] at h
      cases isRev <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at h
      · cases h; omega
      · by_cases hc :
            ((getIv box (dihIdxFast d rot true (divMod3Fast (k - 2 * d)).1)).1.beq
                (getIv box (dihIdxFast d rot true (divMod3Fast (k - 2 * d)).1)).2 &&
              Nat.ble 6 (getIv box (dihIdxFast d rot true (divMod3Fast (k - 2 * d)).1)).1 &&
              (getIv box (dihIdxFast d rot true (divMod3Fast (k - 2 * d)).1)).1.ble 8 &&
              ((divMod3Fast (k - 2 * d)).2 + 5).blt
                (getIv box (dihIdxFast d rot true (divMod3Fast (k - 2 * d)).1)).1) = true
        · simp only [hc, ite_true, Option.some.injEq] at h; omega
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false] at h; cases h
    · have h3f : Nat.blt k (5 * d) = false := Bool.eq_false_iff.mpr h3
      simp only [h3f, Bool.false_eq_true, ite_false] at h
      cases h

theorem instantiateEmbDih_sound {d rot : Nat} {isRev : Bool} {link : List Nat} {v : Nat → Nat}
    (hd : 0 < d) (hrot : rot < d) (hlen : link.length = d)
    (hvSp : ∀ k < d, v k = link.getD k 0) :
    ∀ (cs b2 : List CondIv),
      instantiateEmbDih d rot isRev (link.map fun x => (x, x)) link cs = some b2 →
      (∀ c ∈ b2, d ≤ c.1) ∧
      (evalCondIv v b2 = true → evalCondIvDihV d rot isRev v cs = true)
  | [], b2, h => by
      simp only [instantiateEmbDih, Option.some.injEq] at h
      subst h
      exact ⟨fun _ hm => (by cases hm), fun _ => rfl⟩
  | (k, clo, chi) :: rest, b2, h => by
      have hspBox : ∀ u < d,
          (getIv (link.map fun x => (x, x)) u).1 ≤ v u ∧
          v u ≤ (getIv (link.map fun x => (x, x)) u).2 := by
        intro u hu
        have hu' : u < link.length := by omega
        have hget : getIv (link.map fun x => (x, x)) u = (link.getD u 0, link.getD u 0) := by
          rw [getIv_eq_getD]
          simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hu', Option.map_some, Option.getD_some]
        rw [hget, hvSp u hu]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      have hgetNat : ∀ u < d, getNatD link u 0 = link.getD u 0 := fun u _ => getNatD_eq_getD link u 0
      unfold instantiateEmbDih at h
      by_cases hkd : Nat.blt k d = true
      · simp only [hkd] at h
        have hkl : k < d := Nat.blt_eq.mp hkd
        have htk : dihIdxFast d rot isRev k < d := dihIdxFast_lt hd hrot isRev hkl
        cases hlo : Nat.ble clo (getNatD link (dihIdxFast d rot isRev k) 0) with
        | false => rw [hlo] at h; cases h
        | true =>
          rw [hlo] at h
          cases hhi : Nat.ble (getNatD link (dihIdxFast d rot isRev k) 0) chi with
          | false => rw [hhi] at h; cases h
          | true =>
            rw [hhi] at h
            obtain ⟨hge, hrec⟩ := instantiateEmbDih_sound hd hrot hlen hvSp rest b2 h
            refine ⟨hge, fun hev => ?_⟩
            unfold evalCondIvDihV dihB2CoordV
            simp only [hkd, ite_true]
            rw [hvSp _ htk, ← hgetNat _ htk, hlo, hhi]
            simp only [Bool.and_self, ite_true]
            exact hrec hev
      · have hkdf : Nat.blt k d = false := Bool.eq_false_iff.mpr hkd
        simp only [hkdf] at h
        cases hcd : dihB2Coord d rot isRev (link.map fun x => (x, x)) k with
        | none => rw [hcd] at h; cases h
        | some tk =>
          rw [hcd] at h
          cases hinst : instantiateEmbDih d rot isRev (link.map fun x => (x, x)) link rest with
          | none => rw [hinst] at h; cases h
          | some r =>
            rw [hinst] at h
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hgeR, hrec⟩ := instantiateEmbDih_sound hd hrot hlen hvSp rest r hinst
            refine ⟨?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hcr
              · exact dihB2Coord_ge_d hkd hcd
              · exact hgeR c hcr
            · intro hev
              unfold evalCondIv at hev
              by_cases hsat : (Nat.ble clo (v tk) && Nat.ble (v tk) chi) = true
              · simp only [hsat, ite_true] at hev
                unfold evalCondIvDihV
                rw [dihB2Coord_eq_V hspBox hrot hd hcd]
                simp only [hsat, ite_true]
                exact hrec hev
              · have hf : (Nat.ble clo (v tk) && Nat.ble (v tk) chi) = false :=
                  Bool.eq_false_iff.mpr hsat
                simp [hf] at hev

theorem mem_insertDedupFb {fb x : List CondIv} :
    ∀ {xs : List (List CondIv)}, x ∈ insertDedupFb fb xs → x = fb ∨ x ∈ xs
  | [], h => by
      simp only [insertDedupFb, List.mem_singleton] at h
      exact Or.inl h
  | y :: ys, h => by
      unfold insertDedupFb at h
      cases heq : (fb == y) with
      | true =>
        rw [heq] at h
        exact Or.inr h
      | false =>
        rw [heq] at h
        rcases List.mem_cons.mp h with rfl | hrest
        · exact Or.inr List.mem_cons_self
        · rcases mem_insertDedupFb hrest with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hm)

theorem collectForbidsAtRot_sound {d : Nat} {link : List Nat} {v : Nat → Nat}
    (hd : 0 < d) (hlen : link.length = d) (hvSp : ∀ k < d, v k = link.getD k 0)
    (reqs : List CondIv) :
    ∀ (rRem : Nat) (acc : List (List CondIv)), rRem ≤ d →
      match collectForbidsAtRot d (link.map fun x => (x, x)) link reqs rRem acc with
      | none => ∃ rot < d, ∃ isRev : Bool, evalCondIvDihV d rot isRev v reqs = true
      | some fbs =>
          ∀ fb ∈ fbs, fb ∈ acc ∨
            ((∀ c ∈ fb, d ≤ c.1) ∧
             (evalCondIv v fb = true → ∃ rot < d, ∃ isRev : Bool, evalCondIvDihV d rot isRev v reqs = true))
  | 0, acc, _ => fun _ h => Or.inl h
  | rRem + 1, acc, hrle => by
      unfold collectForbidsAtRot
      have hrot : d - 1 - rRem < d := by omega
      dsimp only
      -- Analyze step false and step true
      have stepSound : ∀ (isRev : Bool) (cur : List (List CondIv)),
          match (match instantiateEmbDih d (d - 1 - rRem) isRev (link.map fun x => (x, x)) link reqs with
                 | none => some cur
                 | some [] => none
                 | some b2 => some (insertDedupFb (sortCondIv b2) cur)) with
          | none => ∃ rot < d, ∃ ir : Bool, evalCondIvDihV d rot ir v reqs = true
          | some cur' =>
              ∀ fb ∈ cur', fb ∈ cur ∨
                ((∀ c ∈ fb, d ≤ c.1) ∧
                 (evalCondIv v fb = true → ∃ rot < d, ∃ ir : Bool, evalCondIvDihV d rot ir v reqs = true)) := by
        intro isRev cur
        cases hinst : instantiateEmbDih d (d - 1 - rRem) isRev (link.map fun x => (x, x)) link reqs with
        | none => intro fb hfb; exact Or.inl hfb
        | some b2 =>
          obtain ⟨hge, hsound⟩ := instantiateEmbDih_sound hd hrot hlen hvSp reqs b2 hinst
          cases b2 with
          | nil => exact ⟨d - 1 - rRem, hrot, isRev, hsound rfl⟩
          | cons hdB tlB =>
            intro fb hfb
            rcases mem_insertDedupFb hfb with rfl | hcur
            · right
              refine ⟨fun c hc => hge c (mem_sortCondIv.mp hc), fun hev => ?_⟩
              rw [evalCondIv_sortCondIv] at hev
              exact ⟨d - 1 - rRem, hrot, isRev, hsound hev⟩
            · exact Or.inl hcur
      have hstep : ∀ (isRev : Bool) (cur : List (List CondIv)),
          (match instantiateEmbDih d (d - 1 - rRem) isRev (link.map fun x => (x, x)) link reqs with
           | none => some cur
           | some [] => none
           | some b2 => some (insertDedupFb (sortCondIv b2) cur)) = none →
          ∃ rot < d, ∃ ir : Bool, evalCondIvDihV d rot ir v reqs = true := by
        intro isRev cur hnone
        have hs := stepSound isRev cur
        rw [hnone] at hs; exact hs
      have hstepS : ∀ (isRev : Bool) (cur cur' : List (List CondIv)),
          (match instantiateEmbDih d (d - 1 - rRem) isRev (link.map fun x => (x, x)) link reqs with
           | none => some cur
           | some [] => none
           | some b2 => some (insertDedupFb (sortCondIv b2) cur)) = some cur' →
          ∀ fb ∈ cur', fb ∈ cur ∨
            ((∀ c ∈ fb, d ≤ c.1) ∧
             (evalCondIv v fb = true → ∃ rot < d, ∃ ir : Bool, evalCondIvDihV d rot ir v reqs = true)) := by
        intro isRev cur cur' hsome
        have hs := stepSound isRev cur
        rw [hsome] at hs; exact hs
      cases hF : instantiateEmbDih d (d - 1 - rRem) false (link.map fun x => (x, x)) link reqs with
      | none =>
        dsimp only
        cases hT : instantiateEmbDih d (d - 1 - rRem) true (link.map fun x => (x, x)) link reqs with
        | none =>
          dsimp only
          exact collectForbidsAtRot_sound hd hlen hvSp reqs rRem acc (by omega)
        | some bT =>
          cases bT with
          | nil =>
            dsimp only
            exact hstep true acc (by simp [hT])
          | cons hdT tlT =>
            dsimp only
            have ih := collectForbidsAtRot_sound hd hlen hvSp reqs rRem (insertDedupFb (sortCondIv (hdT :: tlT)) acc) (by omega)
            cases hrec : collectForbidsAtRot d (link.map fun x => (x, x)) link reqs rRem (insertDedupFb (sortCondIv (hdT :: tlT)) acc) with
            | none => simp only [hrec] at ih ⊢; exact ih
            | some fbs =>
              simp only [hrec] at ih ⊢
              intro fb hfb
              rcases ih fb hfb with hc2 | hnew
              · exact hstepS true acc _ (by simp [hT]) fb hc2
              · exact Or.inr hnew
      | some bF =>
        cases bF with
        | nil =>
          dsimp only
          exact hstep false acc (by simp [hF])
        | cons hdF tlF =>
          dsimp only
          let c1 := insertDedupFb (sortCondIv (hdF :: tlF)) acc
          have hS1 := hstepS false acc c1 (by simp [hF, c1])
          cases hT : instantiateEmbDih d (d - 1 - rRem) true (link.map fun x => (x, x)) link reqs with
          | none =>
            dsimp only
            have ih := collectForbidsAtRot_sound hd hlen hvSp reqs rRem c1 (by omega)
            cases hrec : collectForbidsAtRot d (link.map fun x => (x, x)) link reqs rRem c1 with
            | none => simp only [hrec] at ih ⊢; exact ih
            | some fbs =>
              simp only [hrec] at ih ⊢
              intro fb hfb
              rcases ih fb hfb with hc1 | hnew
              · exact hS1 fb hc1
              · exact Or.inr hnew
          | some bT =>
            cases bT with
            | nil =>
              dsimp only
              exact hstep true c1 (by simp [hT])
            | cons hdT tlT =>
              dsimp only
              let c2 := insertDedupFb (sortCondIv (hdT :: tlT)) c1
              have hS2 := hstepS true c1 c2 (by simp [hT, c2])
              have ih := collectForbidsAtRot_sound hd hlen hvSp reqs rRem c2 (by omega)
              cases hrec : collectForbidsAtRot d (link.map fun x => (x, x)) link reqs rRem c2 with
              | none => simp only [hrec] at ih ⊢; exact ih
              | some fbs =>
                simp only [hrec] at ih ⊢
                intro fb hfb
                rcases ih fb hfb with hc2 | hnew
                · rcases hS2 fb hc2 with hc1 | hnew2
                  · exact hS1 fb hc1
                  · exact Or.inr hnew2
                · exact Or.inr hnew

theorem collectForbidsLoop_sound {d : Nat} {link : List Nat} {v : Nat → Nat}
    (hd : 0 < d) (hlen : link.length = d) (hvSp : ∀ k < d, v k = link.getD k 0)
    (linkCnts : DegCounts) :
    ∀ (entries : List EmbEntry) (acc : List (List CondIv)),
      match collectForbidsLoop d (link.map fun x => (x, x)) link linkCnts entries acc with
      | none => ∃ e ∈ entries, ∃ rot < d, ∃ isRev : Bool, evalCondIvDihV d rot isRev v e.2 = true
      | some fbs =>
          ∀ fb ∈ fbs, fb ∈ acc ∨
            ((∀ c ∈ fb, d ≤ c.1) ∧
             (evalCondIv v fb = true →
               ∃ e ∈ entries, ∃ rot < d, ∃ isRev : Bool, evalCondIvDihV d rot isRev v e.2 = true))
  | [], acc => fun _ h => Or.inl h
  | (ec, reqs) :: rest, acc => by
      unfold collectForbidsLoop
      cases hle : degCountsLe ec linkCnts with
      | false =>
        dsimp only
        have ih := collectForbidsLoop_sound hd hlen hvSp linkCnts rest acc
        cases hrec : collectForbidsLoop d (link.map fun x => (x, x)) link linkCnts rest acc with
        | none =>
          simp only [hrec] at ih ⊢
          obtain ⟨e, heMem, rot, hrot, isRev, hev⟩ := ih
          exact ⟨e, List.mem_cons_of_mem _ heMem, rot, hrot, isRev, hev⟩
        | some fbs =>
          simp only [hrec] at ih ⊢
          intro fb hfb
          rcases ih fb hfb with hacc | ⟨hge, himp⟩
          · exact Or.inl hacc
          · right
            refine ⟨hge, fun hev => ?_⟩
            obtain ⟨e, heMem, rot, hrot, isRev, hevD⟩ := himp hev
            exact ⟨e, List.mem_cons_of_mem _ heMem, rot, hrot, isRev, hevD⟩
      | true =>
        dsimp only
        have h1 := collectForbidsAtRot_sound hd hlen hvSp reqs d acc (Nat.le_refl d)
        cases hr : collectForbidsAtRot d (link.map fun x => (x, x)) link reqs d acc with
        | none =>
          simp only [hr] at h1 ⊢
          obtain ⟨rot, hrot, isRev, hev⟩ := h1
          exact ⟨(ec, reqs), List.mem_cons_self, rot, hrot, isRev, hev⟩
        | some acc' =>
          simp only [hr] at h1 ⊢
          have ih := collectForbidsLoop_sound hd hlen hvSp linkCnts rest acc'
          cases hrec : collectForbidsLoop d (link.map fun x => (x, x)) link linkCnts rest acc' with
          | none =>
            simp only [hrec] at ih ⊢
            obtain ⟨e, heMem, rot, hrot, isRev, hev⟩ := ih
            exact ⟨e, List.mem_cons_of_mem _ heMem, rot, hrot, isRev, hev⟩
          | some fbs =>
            simp only [hrec] at ih ⊢
            intro fb hfb
            rcases ih fb hfb with hacc' | ⟨hge, himp⟩
            · rcases h1 fb hacc' with hacc | ⟨hge1, himp1⟩
              · exact Or.inl hacc
              · right
                refine ⟨hge1, fun hev => ?_⟩
                obtain ⟨rot, hrot, isRev, hevD⟩ := himp1 hev
                exact ⟨(ec, reqs), List.mem_cons_self, rot, hrot, isRev, hevD⟩
            · right
              refine ⟨hge, fun hev => ?_⟩
              obtain ⟨e, heMem, rot, hrot, isRev, hevD⟩ := himp hev
              exact ⟨e, List.mem_cons_of_mem _ heMem, rot, hrot, isRev, hevD⟩

theorem evalInSec_append (v : Nat → Nat) :
    ∀ (a b : List InRule), evalInSec v (a ++ b) = evalInSec v a + evalInSec v b
  | [], _ => by simp [evalInSec]
  | (w, brs) :: rest, b => by
      simp only [List.cons_append, evalInSec, evalInSec_append v rest b]
      omega

/-! ## 3. Pre-Cliqued Buckets, 5-Bit Domain Masks, Mutex-Clique Narrowing, `cancelOutIn`, & `solvePredBB_sound` -/

theorem selectClqBucket_eq_buildMutexCliques {v : Nat} (hv5 : 5 ≤ v) (hv9 : v ≤ 9) (b : SecBuckets) :
    selectClqBucket v (buildMutexCliques b.1, buildMutexCliques b.2.1,
      buildMutexCliques b.2.2.1, buildMutexCliques b.2.2.2) =
    buildMutexCliques (selectBuckets v v b) := by
  rcases b with ⟨r5, r6, r7, r8⟩
  rcases (show v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 by omega) with rfl | rfl | rfl | rfl | rfl
  · simp [selectClqBucket, selectBuckets]
  · simp [selectClqBucket, selectBuckets]
  · simp [selectClqBucket, selectBuckets]
  · simp [selectClqBucket, selectBuckets]
  · simp [selectClqBucket, selectBuckets, buildMutexCliques, sortRulesDescW, buildMutexCliquesAux]

theorem initSelectClq_eq (d : Nat) (spFull : List Iv) :
    ∀ (vs : List Nat) (bs : List SecBuckets),
      (∀ v ∈ vs, 5 ≤ v ∧ v ≤ 9) →
      initSelectClq d spFull vs (preCliqueInB bs) =
        initSelectAndClique d spFull (vs.map fun v => (v, v)) bs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | v :: vs, b :: bs, h59 => by
      have hv := h59 v List.mem_cons_self
      have hrest : ∀ u ∈ vs, 5 ≤ u ∧ u ≤ 9 := fun u hu => h59 u (List.mem_cons_of_mem _ hu)
      change initSelectClq d spFull (v :: vs)
          ((buildMutexCliques b.1, buildMutexCliques b.2.1, buildMutexCliques b.2.2.1, buildMutexCliques b.2.2.2) ::
            preCliqueInB bs) =
        initSelectAndClique d spFull ((v, v) :: vs.map fun v => (v, v)) (b :: bs)
      simp only [initSelectClq, initSelectAndClique]
      rw [selectClqBucket_eq_buildMutexCliques hv.1 hv.2 b, initSelectClq_eq d spFull vs bs hrest]

def valBit (v : Nat) : Nat :=
  if v = 5 then 1 else if v = 6 then 2 else if v = 7 then 4
  else if v = 8 then 8 else if v = 9 then 16 else 0

def inMask (m v : Nat) : Bool :=
  !Nat.beq (Nat.land m (valBit v)) 0

def domSat (v : Nat → Nat) (dom : List (Nat × Nat)) : Prop :=
  ∀ k, inMask (getDom dom k) (v k) = true ∧ getDom dom k ≤ 31

private theorem ivMask_eq_formula (lo hi : Nat) :
    ivMask lo hi =
      (if Nat.ble lo 5 && Nat.ble 5 hi then 1 else 0) +
      (if Nat.ble lo 6 && Nat.ble 6 hi then 2 else 0) +
      (if Nat.ble lo 7 && Nat.ble 7 hi then 4 else 0) +
      (if Nat.ble lo 8 && Nat.ble 8 hi then 8 else 0) +
      (if Nat.ble lo 9 && Nat.ble 9 hi then 16 else 0) := by
  unfold ivMask
  split <;> first | decide | rfl

theorem ivMask_le_31 (lo hi : Nat) : ivMask lo hi ≤ 31 := by
  rw [ivMask_eq_formula]
  have h1 : (if (Nat.ble lo 5 && Nat.ble 5 hi) = true then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if (Nat.ble lo 6 && Nat.ble 6 hi) = true then 2 else 0) ≤ 2 := by split <;> omega
  have h3 : (if (Nat.ble lo 7 && Nat.ble 7 hi) = true then 4 else 0) ≤ 4 := by split <;> omega
  have h4 : (if (Nat.ble lo 8 && Nat.ble 8 hi) = true then 8 else 0) ≤ 8 := by split <;> omega
  have h5 : (if (Nat.ble lo 9 && Nat.ble 9 hi) = true then 16 else 0) ≤ 16 := by split <;> omega
  omega

private theorem inMask_formula_aux (b5 b6 b7 b8 b9 : Bool) :
    inMask ((if b5 then 1 else 0) + (if b6 then 2 else 0) + (if b7 then 4 else 0) +
      (if b8 then 8 else 0) + (if b9 then 16 else 0)) 5 = b5 ∧
    inMask ((if b5 then 1 else 0) + (if b6 then 2 else 0) + (if b7 then 4 else 0) +
      (if b8 then 8 else 0) + (if b9 then 16 else 0)) 6 = b6 ∧
    inMask ((if b5 then 1 else 0) + (if b6 then 2 else 0) + (if b7 then 4 else 0) +
      (if b8 then 8 else 0) + (if b9 then 16 else 0)) 7 = b7 ∧
    inMask ((if b5 then 1 else 0) + (if b6 then 2 else 0) + (if b7 then 4 else 0) +
      (if b8 then 8 else 0) + (if b9 then 16 else 0)) 8 = b8 ∧
    inMask ((if b5 then 1 else 0) + (if b6 then 2 else 0) + (if b7 then 4 else 0) +
      (if b8 then 8 else 0) + (if b9 then 16 else 0)) 9 = b9 := by
  cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> cases b9 <;> decide

theorem ivMask_spec {lo hi v : Nat} (hv5 : 5 ≤ v) (hv9 : v ≤ 9) :
    inMask (ivMask lo hi) v = (Nat.ble lo v && Nat.ble v hi) := by
  rw [ivMask_eq_formula]
  have h := inMask_formula_aux
    (Nat.ble lo 5 && Nat.ble 5 hi) (Nat.ble lo 6 && Nat.ble 6 hi)
    (Nat.ble lo 7 && Nat.ble 7 hi) (Nat.ble lo 8 && Nat.ble 8 hi)
    (Nat.ble lo 9 && Nat.ble 9 hi)
  rcases (show v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

theorem inMask_31 {v : Nat} (hv5 : 5 ≤ v) (hv9 : v ≤ 9) : inMask 31 v = true := by
  rcases (show v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem inMask_zero (v : Nat) : inMask 0 v = false := by
  unfold inMask; simp

private def checkMaskTable : Bool :=
  (List.range 32).all fun m =>
    (List.range 32).all fun cm =>
      Nat.ble (Nat.land m cm) 31 &&
      Nat.ble (Nat.land m (31 - cm)) 31 &&
      ([5, 6, 7, 8, 9] : List Nat).all fun v =>
        let bM := inMask m v
        let bC := inMask cm v
        let bAnd := inMask (Nat.land m cm) v
        let bSub := inMask (Nat.land m (31 - cm)) v
        (bAnd == (bM && bC)) &&
        (bSub == (bM && !bC)) &&
        (!Nat.beq (Nat.land m cm) 0 || !bM || !bC) &&
        (!Nat.beq (Nat.land m cm) m || !bM || bC)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 40000000 in
private theorem checkMaskTable_ok : checkMaskTable = true := by decide +kernel

theorem mask_props {m cm v : Nat} (hm : m ≤ 31) (hcm : cm ≤ 31) (hv5 : 5 ≤ v) (hv9 : v ≤ 9) :
    Nat.land m cm ≤ 31 ∧
    Nat.land m (31 - cm) ≤ 31 ∧
    inMask (Nat.land m cm) v = (inMask m v && inMask cm v) ∧
    inMask (Nat.land m (31 - cm)) v = (inMask m v && !inMask cm v) ∧
    (Nat.beq (Nat.land m cm) 0 = true → inMask m v = true → inMask cm v = false) ∧
    (Nat.beq (Nat.land m cm) m = true → inMask m v = true → inMask cm v = true) := by
  have hok := checkMaskTable_ok
  unfold checkMaskTable at hok
  have hmMem : m ∈ List.range 32 := List.mem_range.mpr (by omega)
  have hcmMem : cm ∈ List.range 32 := List.mem_range.mpr (by omega)
  have hvMem : v ∈ ([5, 6, 7, 8, 9] : List Nat) := by simp; omega
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hok m hmMem) cm hcmMem
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  have h2 := List.all_eq_true.mp h1.2 v hvMem
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h2
  refine ⟨h1.1.1, h1.1.2, h2.1.1.1, h2.1.1.2, ?_, ?_⟩
  · intro hz hmv
    rcases h2.1.2 with (h | h) | h
    · rw [hz] at h; cases h
    · rw [hmv] at h; cases h
    · exact h
  · intro heq hmv
    rcases h2.2 with (h | h) | h
    · rw [heq] at h; cases h
    · rw [hmv] at h; cases h
    · exact h

theorem getDom_setDom (x nm : Nat) :
    ∀ (dom : List (Nat × Nat)) (k : Nat),
      getDom (setDom x nm dom) k = if k = x then nm else getDom dom k
  | [], k => by
      unfold setDom getDom
      by_cases h : k = x
      · subst h; simp [Nat.beq_refl]
      · simp [getDom, nat_beq_false (Ne.symm h), h]
  | (k0, m0) :: rest, k => by
      unfold setDom
      by_cases hkx : k0 = x
      · subst hkx
        simp only [Nat.beq_refl, getDom]
        by_cases hk : k = k0
        · subst hk; simp [Nat.beq_refl]
        · simp [nat_beq_false (Ne.symm hk), hk]
      · simp only [nat_beq_false hkx, getDom]
        by_cases hk0 : k0 = k
        · subst hk0
          simp only [Nat.beq_refl]
          have : k0 ≠ x := hkx
          simp [this]
        · simp only [nat_beq_false hk0]
          exact getDom_setDom x nm rest k

theorem domSat_setDom {v : Nat → Nat} {dom : List (Nat × Nat)} {x nm : Nat}
    (hdom : domSat v dom) (hnm : inMask nm (v x) = true) (hnm31 : nm ≤ 31) :
    domSat v (setDom x nm dom) := by
  intro k
  rw [getDom_setDom]
  split
  · subst_vars; exact ⟨hnm, hnm31⟩
  · exact hdom k

/-! ### Bitmask-Tagging Soundness (`varMaskOk`) -/

private theorem land_lor_two_pow_ne_zero (a i : Nat) : Nat.land (Nat.lor a (2 ^ i)) (2 ^ i) ≠ 0 := by
  intro h
  have hb := congrArg (fun n => n.testBit i) h
  simp [Nat.testBit_two_pow_self] at hb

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

def varMaskOk (d m : Nat) (cs : List CondIv) : Prop :=
  ∀ c ∈ cs, Nat.land m (bitOf d c.1) ≠ 0

def varMaskOkBrs (d m : Nat) (brs : List (List CondIv)) : Prop :=
  ∀ cs ∈ brs, varMaskOk d m cs

def varMaskOkClq (d m : Nat) (clq : InClique) : Prop :=
  ∀ r ∈ clq, varMaskOkBrs d m r.2

theorem maskOfConds_mono (d : Nat) :
    ∀ (cs : List CondIv) (acc c : Nat),
      Nat.land acc c ≠ 0 → Nat.land (maskOfConds d cs acc) c ≠ 0
  | [], _, _, h => h
  | x :: rest, acc, c, h =>
      maskOfConds_mono d rest (Nat.lor acc (bitOf d x.1)) c (land_lor_left_ne_zero h)

theorem maskOfConds_ok (d : Nat) :
    ∀ (cs : List CondIv) (acc : Nat), varMaskOk d (maskOfConds d cs acc) cs
  | [], _ => fun _ hm => by cases hm
  | x :: rest, acc => by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact maskOfConds_mono d rest (Nat.lor acc (bitOf d c.1)) (bitOf d c.1)
          (land_lor_two_pow_ne_zero acc (c.1 - d))
      · exact maskOfConds_ok d rest (Nat.lor acc (bitOf d x.1)) c hrest

theorem maskOfBrs_mono (d : Nat) :
    ∀ (brs : List (List CondIv)) (acc c : Nat),
      Nat.land acc c ≠ 0 → Nat.land (maskOfBrs d brs acc) c ≠ 0
  | [], _, _, h => h
  | cs :: rest, acc, c, h =>
      maskOfBrs_mono d rest (maskOfConds d cs acc) c (maskOfConds_mono d cs acc c h)

theorem maskOfBrs_ok (d : Nat) :
    ∀ (brs : List (List CondIv)) (acc : Nat), varMaskOkBrs d (maskOfBrs d brs acc) brs
  | [], _ => fun _ hm => by cases hm
  | cs :: rest, acc => by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · intro c hc
        exact maskOfBrs_mono d rest (maskOfConds d x acc) (bitOf d c.1) (maskOfConds_ok d x acc c hc)
      · exact maskOfBrs_ok d rest (maskOfConds d cs acc) x hrest

theorem maskOfClq_mono (d : Nat) :
    ∀ (clq : InClique) (acc c : Nat),
      Nat.land acc c ≠ 0 → Nat.land (maskOfClq d clq acc) c ≠ 0
  | [], _, _, h => h
  | (_, brs) :: rest, acc, c, h =>
      maskOfClq_mono d rest (maskOfBrs d brs acc) c (maskOfBrs_mono d brs acc c h)

theorem maskOfClq_ok (d : Nat) :
    ∀ (clq : InClique) (acc : Nat), varMaskOkClq d (maskOfClq d clq acc) clq
  | [], _ => fun _ hm => by cases hm
  | (w, brs) :: rest, acc => by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrest
      · intro cs hcs c hc
        exact maskOfClq_mono d rest (maskOfBrs d brs acc) (bitOf d c.1) (maskOfBrs_ok d brs acc cs hcs c hc)
      · exact maskOfClq_ok d rest (maskOfBrs d brs acc) r hrest

theorem narrowCondsMask_sound {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) :
    ∀ cs : List CondIv,
      match narrowCondsMask x nm cs with
      | none => evalCondIv v cs = false
      | some r => evalCondIv v r = evalCondIv v cs ∧ (∀ c ∈ r, c ∈ cs)
  | [] => ⟨rfl, fun _ h => h⟩
  | (k, clo, chi) :: rest => by
      have ih := narrowCondsMask_sound hvx hnm31 hnm rest
      unfold narrowCondsMask
      dsimp only
      by_cases hkx : Nat.beq k x = true
      · have hkxEq : k = x := Nat.eq_of_beq_eq_true hkx
        subst hkxEq
        simp only [Nat.beq_refl]
        have hmp := mask_props hnm31 (ivMask_le_31 clo chi) hvx.1 hvx.2
        have hiv := ivMask_spec (lo := clo) (hi := chi) hvx.1 hvx.2
        cases hz : Nat.beq (Nat.land nm (ivMask clo chi)) 0 with
        | true =>
          dsimp only
          have hcmF : inMask (ivMask clo chi) (v k) = false := hmp.2.2.2.2.1 hz hnm
          rw [hiv] at hcmF
          simp [evalCondIv, hcmF]
        | false =>
          dsimp only
          cases hsub : Nat.beq (Nat.land nm (ivMask clo chi)) nm with
          | true =>
            dsimp only
            have hcmT : inMask (ivMask clo chi) (v k) = true := hmp.2.2.2.2.2 hsub hnm
            rw [hiv] at hcmT
            cases hr : narrowCondsMask k nm rest <;> rw [hr] at ih
            · simp only [evalCondIv, hcmT, ite_true]; exact ih
            · refine ⟨?_, fun c hc => List.mem_cons_of_mem _ (ih.2 c hc)⟩
              simp only [evalCondIv, hcmT, ite_true]; exact ih.1
          | false =>
            dsimp only
            cases hr : narrowCondsMask k nm rest <;> rw [hr] at ih
            · simp only [evalCondIv, ih, ite_self]
            · refine ⟨?_, fun c hc => ?_⟩
              · simp only [evalCondIv, ih.1]
              · rcases List.mem_cons.mp hc with rfl | hcr
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih.2 c hcr)
      · simp only [Bool.eq_false_iff.mpr hkx]
        cases hr : narrowCondsMask x nm rest <;> rw [hr] at ih
        · simp only [evalCondIv, ih, ite_self]
        · refine ⟨?_, fun c hc => ?_⟩
          · simp only [evalCondIv, ih.1]
          · rcases List.mem_cons.mp hc with rfl | hcr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih.2 c hcr)

def evalOutListT (v : Nat → Nat) : List OutRuleT → Nat
  | [] => 0
  | (_, w, cs) :: rest => (if evalCondIv v cs then w else 0) + evalOutListT v rest

def AllOutMaskOk (d : Nat) (ao : List OutRuleT) : Prop :=
  ∀ p ∈ ao, varMaskOk d p.1 p.2.2

theorem tagOut_sound (d : Nat) (v : Nat → Nat) :
    ∀ ao : List OutRule,
      evalOutListT v (tagOut d ao) = evalOutList v ao ∧ AllOutMaskOk d (tagOut d ao)
  | [] => ⟨rfl, fun _ h => by cases h⟩
  | (w, cs) :: rest => by
      obtain ⟨ih1, ih2⟩ := tagOut_sound d v rest
      refine ⟨?_, ?_⟩
      · simp only [tagOut, evalOutListT, evalOutList, ih1]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact maskOfConds_ok d cs 0
        · exact ih2 p hpr

theorem narrowOutMaskT_sound {d : Nat} {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) :
    ∀ (ao : List OutRuleT) (acc : Nat),
      AllOutMaskOk d ao →
      let p := narrowOutMaskT x (bitOf d x) nm ao acc
      p.2 + evalOutListT v p.1 = acc + evalOutListT v ao ∧ AllOutMaskOk d p.1
  | [], acc, _ => ⟨by simp [narrowOutMaskT, evalOutListT], fun _ h => by cases h⟩
  | (om, w, cs) :: rest, acc, hok => by
      have hhead : varMaskOk d om cs := hok (om, w, cs) List.mem_cons_self
      have htail : AllOutMaskOk d rest := fun p hp => hok p (List.mem_cons_of_mem _ hp)
      unfold narrowOutMaskT
      cases hz : Nat.beq (Nat.land om (bitOf d x)) 0 with
      | true =>
        dsimp only
        have ih := narrowOutMaskT_sound hvx hnm31 hnm rest acc htail
        dsimp only at ih
        refine ⟨?_, ?_⟩
        · simp only [evalOutListT]; omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpr
          · exact hhead
          · exact ih.2 p hpr
      | false =>
        dsimp only
        have hc := narrowCondsMask_sound hvx hnm31 hnm cs
        cases hnr : narrowCondsMask x nm cs <;> rw [hnr] at hc
        · dsimp only
          have ih := narrowOutMaskT_sound hvx hnm31 hnm rest acc htail
          dsimp only at ih
          refine ⟨?_, ih.2⟩
          simp only [evalOutListT, hc, Bool.false_eq_true, ite_false]; omega
        · rename_i cs2
          cases cs2 with
          | nil =>
            dsimp only
            have ih := narrowOutMaskT_sound hvx hnm31 hnm rest (acc + w) htail
            dsimp only at ih
            refine ⟨?_, ih.2⟩
            have htrue : evalCondIv v cs = true := by rw [← hc.1]; rfl
            simp only [evalOutListT, htrue, ite_true]; omega
          | cons hd tl =>
            dsimp only
            have ih := narrowOutMaskT_sound hvx hnm31 hnm rest acc htail
            dsimp only at ih
            refine ⟨?_, ?_⟩
            · simp only [evalOutListT, hc.1]; omega
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hpr
              · intro c hcMem; exact hhead c (hc.2 c hcMem)
              · exact ih.2 p hpr

theorem narrowBrsMask_sound {d : Nat} {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) :
    ∀ (m : Nat) (brs acc : List (List CondIv)),
      varMaskOkBrs d m brs →
      varMaskOkBrs d m acc →
      match narrowBrsMask x nm brs acc with
      | none => evalBrs v brs = true
      | some res => evalBrs v res = (evalBrs v brs || evalBrs v acc) ∧ varMaskOkBrs d m res
  | _, [], acc, _, hacc => ⟨by simp [evalBrs], hacc⟩
  | m, cs :: rest, acc, hbrs, hacc => by
      have hcsM : varMaskOk d m cs := hbrs cs List.mem_cons_self
      have hrestM : varMaskOkBrs d m rest := fun x hx => hbrs x (List.mem_cons_of_mem _ hx)
      have hc := narrowCondsMask_sound hvx hnm31 hnm cs
      unfold narrowBrsMask
      cases hnc : narrowCondsMask x nm cs with
      | none =>
        rw [hnc] at hc
        have ih := narrowBrsMask_sound hvx hnm31 hnm m rest acc hrestM hacc
        cases hrec : narrowBrsMask x nm rest acc <;> rw [hrec] at ih <;>
          simp only [evalBrs, hc, Bool.false_eq_true, ite_false] <;> exact ih
      | some r =>
        rw [hnc] at hc
        cases r with
        | nil =>
          simp only [evalCondIv] at hc
          simp only [evalBrs, ← hc.1, ite_true]
        | cons hd tl =>
          dsimp only
          have hacc' : varMaskOkBrs d m ((hd :: tl) :: acc) := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hyA
            · intro c hcMem; exact hcsM c (hc.2 c hcMem)
            · exact hacc y hyA
          have ih := narrowBrsMask_sound hvx hnm31 hnm m rest ((hd :: tl) :: acc) hrestM hacc'
          cases hrec : narrowBrsMask x nm rest ((hd :: tl) :: acc) with
          | none =>
            rw [hrec] at ih
            dsimp only at ih ⊢
            simp only [evalBrs, ih]
            cases evalCondIv v cs <;> rfl
          | some res =>
            rw [hrec] at ih
            dsimp only at ih hc ⊢
            refine ⟨?_, ih.2⟩
            simp only [evalBrs] at ih ⊢
            rw [ih.1, hc.1]
            cases evalCondIv v cs <;> cases evalBrs v rest <;> cases evalBrs v acc <;> rfl

theorem narrowCliqueMaskAux_sound {d : Nat} {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) :
    ∀ (m : Nat) (clq acc : List InRule),
      AtMostOneFires v clq →
      AtMostOneFires v acc →
      (∀ r ∈ clq, evalBrs v r.2 = true → ∀ a ∈ acc, evalBrs v a.2 = false) →
      varMaskOkClq d m clq →
      varMaskOkClq d m acc →
      evalInSec v (narrowCliqueMaskAux x nm clq acc) = evalInSec v clq + evalInSec v acc ∧
      AtMostOneFires v (narrowCliqueMaskAux x nm clq acc) ∧
      varMaskOkClq d m (narrowCliqueMaskAux x nm clq acc)
  | _, [], acc, _, hacc, _, _, haccM => ⟨by simp [narrowCliqueMaskAux, evalInSec], hacc, haccM⟩
  | m, (w, brs) :: rest, acc, ⟨hhead, htail⟩, hacc, hdisj, hclqM, haccM => by
      have hdisjRest : ∀ r ∈ rest, evalBrs v r.2 = true → ∀ a ∈ acc, evalBrs v a.2 = false :=
        fun r hr => hdisj r (List.mem_cons_of_mem _ hr)
      have hbrsM : varMaskOkBrs d m brs := hclqM (w, brs) List.mem_cons_self
      have hrestM : varMaskOkClq d m rest := fun r hr => hclqM r (List.mem_cons_of_mem _ hr)
      have hforcedM : varMaskOkClq d m [(w, [[]])] := by
        intro r hr cs hcs c hc
        rcases List.mem_singleton.mp hr with rfl
        rcases List.mem_singleton.mp hcs with rfl
        cases hc
      have hforced : evalBrs v brs = true →
          evalInSec v [(w, [[]])] = evalInSec v ((w, brs) :: rest) + evalInSec v acc ∧
          AtMostOneFires v [(w, [[]])] ∧
          varMaskOkClq d m [(w, [[]])] := by
        intro hbrT
        have hzRest : evalInSec v rest = 0 := evalInSec_eq_zero_of_all_false (hhead hbrT)
        have hzAcc : evalInSec v acc = 0 :=
          evalInSec_eq_zero_of_all_false (hdisj (w, brs) List.mem_cons_self hbrT)
        refine ⟨?_, ⟨(fun _ _ hm => by cases hm), trivial⟩, hforcedM⟩
        simp only [evalInSec, evalBrs, evalCondIv, ite_true, hbrT, hzRest, hzAcc, Nat.add_zero]
      have hgeneral :
          evalInSec v (match narrowBrsMask x nm brs [] with
            | none => [(w, [[]])]
            | some [] => narrowCliqueMaskAux x nm rest acc
            | some nbrs => narrowCliqueMaskAux x nm rest ((w, nbrs) :: acc)) =
          evalInSec v ((w, brs) :: rest) + evalInSec v acc ∧
          AtMostOneFires v (match narrowBrsMask x nm brs [] with
            | none => [(w, [[]])]
            | some [] => narrowCliqueMaskAux x nm rest acc
            | some nbrs => narrowCliqueMaskAux x nm rest ((w, nbrs) :: acc)) ∧
          varMaskOkClq d m (match narrowBrsMask x nm brs [] with
            | none => [(w, [[]])]
            | some [] => narrowCliqueMaskAux x nm rest acc
            | some nbrs => narrowCliqueMaskAux x nm rest ((w, nbrs) :: acc)) := by
        have hb := narrowBrsMask_sound hvx hnm31 hnm m brs [] hbrsM (fun _ h => by cases h)
        cases hnb : narrowBrsMask x nm brs [] with
        | none =>
          rw [hnb] at hb
          exact hforced hb
        | some nbrs =>
          rw [hnb] at hb
          have hbEq : evalBrs v nbrs = evalBrs v brs := by simpa [evalBrs] using hb.1
          cases nbrs with
          | nil =>
            have hbf : evalBrs v brs = false := hbEq.symm
            have ih := narrowCliqueMaskAux_sound hvx hnm31 hnm m rest acc htail hacc hdisjRest hrestM haccM
            simpa [evalInSec, hbf] using ih
          | cons n0 ns =>
            have hacc' : AtMostOneFires v ((w, n0 :: ns) :: acc) :=
              ⟨fun hfire a ha => hdisj (w, brs) List.mem_cons_self (hbEq ▸ hfire) a ha, hacc⟩
            have hdisj' : ∀ r ∈ rest, evalBrs v r.2 = true → ∀ a ∈ ((w, n0 :: ns) :: acc), evalBrs v a.2 = false := by
              intro r hr hrT a ha
              rcases List.mem_cons.mp ha with rfl | haAcc
              · dsimp only
                rw [hbEq]
                apply Bool.eq_false_iff.mpr
                intro hbrT
                have := hhead hbrT r hr
                rw [hrT] at this; cases this
              · exact hdisjRest r hr hrT a haAcc
            have haccM' : varMaskOkClq d m ((w, n0 :: ns) :: acc) := by
              intro r hr
              rcases List.mem_cons.mp hr with rfl | haccMem
              · exact hb.2
              · exact haccM r haccMem
            have ih := narrowCliqueMaskAux_sound hvx hnm31 hnm m rest ((w, n0 :: ns) :: acc) htail hacc' hdisj' hrestM haccM'
            refine ⟨?_, ih.2.1, ih.2.2⟩
            rw [ih.1]
            simp only [evalInSec, hbEq]
            omega
      unfold narrowCliqueMaskAux
      cases brs with
      | nil => exact hgeneral
      | cons b0 bs =>
        cases b0 with
        | nil =>
          cases bs with
          | nil => exact hforced (by simp [evalBrs, evalCondIv])
          | cons _ _ => exact hgeneral
        | cons _ _ => exact hgeneral

def evalClqsT (v : Nat → Nat) : List ClqT → Nat
  | [] => 0
  | (_, clq) :: rest => evalInSec v clq + evalClqsT v rest

def ClqsTOk (d sm : Nat) (v : Nat → Nat) (clqs : List ClqT) : Prop :=
  ∀ p ∈ clqs, AtMostOneFires v p.2 ∧ varMaskOkClq d p.1 p.2 ∧ varMaskOkClq d sm p.2

theorem tagClqs_sound (d : Nat) (v : Nat → Nat) :
    ∀ clqs : List InClique,
      SecMutex v clqs →
      let p := tagClqs d clqs
      evalClqsT v p.2 = evalCliquesSum v clqs ∧ ClqsTOk d p.1 v p.2
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | clq :: rest, hmut => by
      have hhead : AtMostOneFires v clq := hmut clq List.mem_cons_self
      have htail : SecMutex v rest := fun c hc => hmut c (List.mem_cons_of_mem _ hc)
      have ih := tagClqs_sound d v rest htail
      unfold tagClqs
      rcases hrec : tagClqs d rest with ⟨mr, rs⟩
      rw [hrec] at ih
      dsimp only at ih ⊢
      refine ⟨?_, ?_⟩
      · simp only [evalClqsT, evalCliquesSum, ih.1]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpr
        · refine ⟨hhead, maskOfClq_ok d clq 0, fun r hr cs hcs c hc => ?_⟩
          exact land_lor_left_ne_zero (maskOfClq_ok d clq 0 r hr cs hcs c hc)
        · obtain ⟨h1, h2, h3⟩ := ih.2 p hpr
          refine ⟨h1, h2, fun r hr cs hcs c hc => ?_⟩
          exact land_lor_right_ne_zero (h3 r hr cs hcs c hc)

theorem sumClqsMaxT_add :
    ∀ (clqs : List ClqT) (acc : Nat), sumClqsMaxT clqs acc = acc + sumClqsMaxT clqs 0
  | [], acc => by simp [sumClqsMaxT]
  | (_, clq) :: rest, acc => by
      simp only [sumClqsMaxT, Nat.zero_add]
      rw [sumClqsMaxT_add rest (acc + maxRuleW clq 0), sumClqsMaxT_add rest (maxRuleW clq 0)]
      omega

theorem evalClqsT_le_sumClqsMaxT {d sm : Nat} {v : Nat → Nat} :
    ∀ clqs : List ClqT, ClqsTOk d sm v clqs → evalClqsT v clqs ≤ sumClqsMaxT clqs 0
  | [], _ => Nat.le_refl 0
  | (cm, clq) :: rest, hok => by
      have h1 : evalInSec v clq ≤ maxRuleW clq 0 := by
        have h := evalCliquesSum_le_sumCliquesMax (v := v) (s := [clq])
          (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact (hok (cm, c) List.mem_cons_self).1)
        simpa [evalCliquesSum, sumCliquesMax] using h
      have ih := evalClqsT_le_sumClqsMaxT rest (fun p hp => hok p (List.mem_cons_of_mem _ hp))
      simp only [evalClqsT, sumClqsMaxT, Nat.zero_add]
      rw [sumClqsMaxT_add rest]
      omega

theorem narrowClqsT_sound {d sm : Nat} {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) :
    ∀ clqs : List ClqT, ClqsTOk d sm v clqs →
      evalClqsT v (narrowClqsT x (bitOf d x) nm clqs) = evalClqsT v clqs ∧
      ClqsTOk d sm v (narrowClqsT x (bitOf d x) nm clqs)
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | (cm, clq) :: rest, hok => by
      obtain ⟨hheadMut, hheadCm, hheadSm⟩ := hok (cm, clq) List.mem_cons_self
      have ih := narrowClqsT_sound hvx hnm31 hnm rest (fun p hp => hok p (List.mem_cons_of_mem _ hp))
      unfold narrowClqsT
      cases hz : Nat.beq (Nat.land cm (bitOf d x)) 0 with
      | true =>
        dsimp only
        refine ⟨by simp only [evalClqsT, ih.1], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hpr
        · exact ⟨hheadMut, hheadCm, hheadSm⟩
        · exact ih.2 p hpr
      | false =>
        dsimp only
        have h1 := narrowCliqueMaskAux_sound hvx hnm31 hnm cm clq []
          hheadMut trivial (fun _ _ _ _ ha => by cases ha) hheadCm (fun _ h => by cases h)
        have h1s := narrowCliqueMaskAux_sound hvx hnm31 hnm sm clq []
          hheadMut trivial (fun _ _ _ _ ha => by cases ha) hheadSm (fun _ h => by cases h)
        simp only [evalInSec, Nat.add_zero] at h1
        have hkeep : ∀ clq2, narrowCliqueMaskAux x nm clq [] = clq2 →
            evalClqsT v ((cm, clq2) :: narrowClqsT x (bitOf d x) nm rest) = evalClqsT v ((cm, clq) :: rest) ∧
            ClqsTOk d sm v ((cm, clq2) :: narrowClqsT x (bitOf d x) nm rest) := by
          intro clq2 heq
          rw [heq] at h1 h1s
          refine ⟨by simp only [evalClqsT, h1.1, ih.1], fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hpr
          · exact ⟨h1.2.1, h1.2.2, h1s.2.2⟩
          · exact ih.2 p hpr
        cases hnc : narrowCliqueMaskAux x nm clq [] with
        | nil =>
          rw [hnc] at h1
          refine ⟨?_, ih.2⟩
          simp only [evalClqsT, ih.1, ← h1.1, evalInSec, Nat.zero_add]
        | cons r0 rs0 =>
          cases rs0 with
          | cons r1 rs1 => simp only; exact hkeep _ hnc
          | nil =>
            rcases r0 with ⟨w0, brs0⟩
            cases brs0 with
            | nil => simp only; exact hkeep _ hnc
            | cons b0 bs0 =>
              cases b0 with
              | cons _ _ => simp only; exact hkeep _ hnc
              | nil =>
                cases bs0 with
                | cons _ _ => simp only; exact hkeep _ hnc
                | nil =>
                  rw [hnc] at h1 h1s
                  dsimp only
                  refine ⟨by simp only [evalClqsT, h1.1, ih.1], fun p hp => ?_⟩
                  rcases List.mem_cons.mp hp with rfl | hpr
                  · refine ⟨h1.2.1, ?_, h1s.2.2⟩
                    intro r hr cs hcs c hc
                    rcases List.mem_singleton.mp hr with rfl
                    rcases List.mem_singleton.mp hcs with rfl
                    cases hc
                  · exact ih.2 p hpr

def evalSecsT (isLarge : Bool) (v : Nat → Nat) : List SecT → Nat
  | [] => 0
  | (cap, _, _, clqs) :: rest =>
      (if isLarge then min (evalClqsT v clqs) cap else evalClqsT v clqs) +
        evalSecsT isLarge v rest

def AllSecsOk (d : Nat) (isLarge : Bool) (v : Nat → Nat) (secs : List SecT) : Prop :=
  ∀ s ∈ secs, ClqsTOk d s.2.1 v s.2.2.2 ∧ s.2.2.1 = secUB isLarge s.1 s.2.2.2

theorem mkSecT_sound (d : Nat) (isLarge : Bool) (v : Nat → Nat) (cap : Nat) (clqs : List InClique)
    (hmut : SecMutex v clqs) :
    let s := mkSecT d isLarge cap clqs
    (if isLarge then min (evalCliquesSum v clqs) cap else evalCliquesSum v clqs) ≤
      (if isLarge then min (evalClqsT v s.2.2.2) s.1 else evalClqsT v s.2.2.2) ∧
    ClqsTOk d s.2.1 v s.2.2.2 ∧
    s.2.2.1 = secUB isLarge s.1 s.2.2.2 := by
  have ht := tagClqs_sound d v clqs hmut
  unfold mkSecT
  cases isLarge with
  | false =>
    rcases htc : tagClqs d clqs with ⟨sm, tc⟩
    rw [htc] at ht
    dsimp only at ht ⊢
    refine ⟨by simp [ht.1], ht.2, by unfold secUB; rfl⟩
  | true =>
    cases hz : Nat.beq cap 0 with
    | true =>
      have hc0 : cap = 0 := Nat.eq_of_beq_eq_true hz
      subst hc0
      dsimp only
      refine ⟨by simp [evalClqsT], (fun _ h => by cases h), ?_⟩
      unfold secUB sumClqsMaxT; rfl
    | false =>
      rcases htc : tagClqs d clqs with ⟨sm, tc⟩
      rw [htc] at ht
      dsimp only at ht ⊢
      cases hcap : Nat.ble cap (sumForcedT tc 0) with
      | true =>
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · simp only [ite_true, evalClqsT, evalInSec, evalBrs, evalCondIv, Nat.add_zero]
          rw [Nat.min_self]; exact Nat.min_le_right _ _
        · intro p hp
          rcases List.mem_singleton.mp hp with rfl
          refine ⟨⟨(fun _ _ h => by cases h), trivial⟩, ?_, ?_⟩
          · intro r hr cs hcs c hc
            rcases List.mem_singleton.mp hr with rfl
            rcases List.mem_singleton.mp hcs with rfl
            cases hc
          · intro r hr cs hcs c hc
            rcases List.mem_singleton.mp hr with rfl
            rcases List.mem_singleton.mp hcs with rfl
            cases hc
        · cases cap with
          | zero => rfl
          | succ c' => simp only [secUB, sumClqsMaxT, maxRuleW, Nat.zero_add]; split <;> cases Nat.ble (c' + 1) (c' + 1) <;> rfl
      | false =>
        dsimp only
        refine ⟨by simp [ht.1], ht.2, rfl⟩

theorem narrowSecsMaskT_sound {d : Nat} {isLarge : Bool} {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) :
    ∀ secs : List SecT, AllSecsOk d isLarge v secs →
      (if isLarge then evalSecsT true v secs ≤ evalSecsT true v (narrowSecsMaskT true x (bitOf d x) nm secs)
       else evalSecsT false v (narrowSecsMaskT false x (bitOf d x) nm secs) = evalSecsT false v secs) ∧
      AllSecsOk d isLarge v (narrowSecsMaskT isLarge x (bitOf d x) nm secs)
  | [], _ => ⟨by cases isLarge <;> simp [narrowSecsMaskT, evalSecsT], fun _ h => by cases h⟩
  | (cap, sm, ub, clqs) :: rest, hok => by
      obtain ⟨hclqsOk, hubEq⟩ := hok (cap, sm, ub, clqs) List.mem_cons_self
      have ih := narrowSecsMaskT_sound (isLarge := isLarge) hvx hnm31 hnm rest
        (fun s hs => hok s (List.mem_cons_of_mem _ hs))
      unfold narrowSecsMaskT
      cases hz : Nat.beq (Nat.land sm (bitOf d x)) 0 with
      | true =>
        dsimp only
        refine ⟨?_, fun s hs => ?_⟩
        · cases isLarge with
          | true =>
            simp only [ite_true] at ih ⊢
            simp only [evalSecsT, ite_true]; omega
          | false =>
            simp only [Bool.false_eq_true, ite_false] at ih ⊢
            simp only [evalSecsT, Bool.false_eq_true, ite_false, ih.1]
        · rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨hclqsOk, hubEq⟩
          · exact ih.2 s hsr
      | false =>
        dsimp only
        have hnc := narrowClqsT_sound hvx hnm31 hnm clqs hclqsOk
        cases isLarge with
        | false =>
          dsimp only at ih ⊢
          refine ⟨?_, fun s hs => ?_⟩
          · simp only [Bool.false_eq_true, ite_false] at ih ⊢
            simp only [evalSecsT, Bool.false_eq_true, ite_false, hnc.1, ih.1]
          · rcases List.mem_cons.mp hs with rfl | hsr
            · exact ⟨hnc.2, by unfold secUB; rfl⟩
            · exact ih.2 s hsr
        | true =>
          dsimp only at ih ⊢
          cases hcap : Nat.ble cap (sumForcedT (narrowClqsT x (bitOf d x) nm clqs) 0) with
          | true =>
            dsimp only
            refine ⟨?_, fun s hs => ?_⟩
            · simp only [ite_true] at ih ⊢
              simp only [evalSecsT, ite_true, evalClqsT, evalInSec, evalBrs, evalCondIv, Nat.add_zero]
              have hmin : min (evalClqsT v clqs) cap ≤ cap := Nat.min_le_right _ _
              have hmin2 : min cap cap = cap := Nat.min_self cap
              omega
            · rcases List.mem_cons.mp hs with rfl | hsr
              · refine ⟨?_, ?_⟩
                · intro p hp
                  rcases List.mem_singleton.mp hp with rfl
                  refine ⟨⟨(fun _ _ h => by cases h), trivial⟩, ?_, ?_⟩
                  · intro r hr cs hcs c hc
                    rcases List.mem_singleton.mp hr with rfl
                    rcases List.mem_singleton.mp hcs with rfl
                    cases hc
                  · intro r hr cs hcs c hc
                    rcases List.mem_singleton.mp hr with rfl
                    rcases List.mem_singleton.mp hcs with rfl
                    cases hc
                · cases cap with
                  | zero => rfl
                  | succ c' => simp only [secUB, sumClqsMaxT, maxRuleW, Nat.zero_add]; split <;> cases Nat.ble (c' + 1) (c' + 1) <;> rfl
              · exact ih.2 s hsr
          | false =>
            dsimp only
            refine ⟨?_, fun s hs => ?_⟩
            · simp only [ite_true] at ih ⊢
              simp only [evalSecsT, ite_true, hnc.1]; omega
            · rcases List.mem_cons.mp hs with rfl | hsr
              · exact ⟨hnc.2, rfl⟩
              · exact ih.2 s hsr

def FbsTOk (d : Nat) (v : Nat → Nat) (fbs : List FbT) : Prop :=
  ∀ p ∈ fbs, varMaskOk d p.1 p.2 ∧ evalCondIv v p.2 = false

theorem tagFbs_ok (d : Nat) (v : Nat → Nat) :
    ∀ fbs : List (List CondIv),
      (∀ fb ∈ fbs, evalCondIv v fb = false) → FbsTOk d v (tagFbs d fbs)
  | [], _ => fun _ h => by cases h
  | fb :: rest, hno => by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpr
      · exact ⟨maskOfConds_ok d fb 0, hno fb List.mem_cons_self⟩
      · exact tagFbs_ok d v rest (fun f hf => hno f (List.mem_cons_of_mem _ hf)) p hpr

theorem narrowFbsMaskT_sound {d : Nat} {v : Nat → Nat} {x nm : Nat}
    (hvx : 5 ≤ v x ∧ v x ≤ 9) (hnm31 : nm ≤ 31) (hnm : inMask nm (v x) = true) :
    ∀ (fbs acc : List FbT),
      FbsTOk d v fbs →
      FbsTOk d v acc →
      match narrowFbsMaskT x (bitOf d x) nm fbs acc with
      | none => False
      | some nfbs => FbsTOk d v nfbs
  | [], acc, _, hAcc => hAcc
  | (fm, fb) :: rest, acc, hFbs, hAcc => by
      obtain ⟨hfmOk, hfbF⟩ := hFbs (fm, fb) List.mem_cons_self
      have hrest : FbsTOk d v rest := fun p hp => hFbs p (List.mem_cons_of_mem _ hp)
      unfold narrowFbsMaskT
      cases hz : Nat.beq (Nat.land fm (bitOf d x)) 0 with
      | true =>
        dsimp only
        refine narrowFbsMaskT_sound hvx hnm31 hnm rest ((fm, fb) :: acc) hrest fun p hp => ?_
        rcases List.mem_cons.mp hp with rfl | hpa
        · exact ⟨hfmOk, hfbF⟩
        · exact hAcc p hpa
      | false =>
        dsimp only
        have hc := narrowCondsMask_sound hvx hnm31 hnm fb
        cases hnc : narrowCondsMask x nm fb with
        | none => exact narrowFbsMaskT_sound hvx hnm31 hnm rest acc hrest hAcc
        | some r =>
          rw [hnc] at hc
          cases r with
          | nil =>
            simp only [evalCondIv] at hc
            rw [hfbF] at hc; cases hc.1
          | cons hd tl =>
            refine narrowFbsMaskT_sound hvx hnm31 hnm rest ((fm, hd :: tl) :: acc) hrest fun p hp => ?_
            rcases List.mem_cons.mp hp with rfl | hpa
            · exact ⟨fun c hcMem => hfmOk c (hc.2 c hcMem), hc.1.trans hfbF⟩
            · exact hAcc p hpa

/-! ### Exact Singleton `in - out` Cancellation Soundness (`cancelOutInT_sound`) -/

theorem cancelInClqsT_sound {d sm : Nat} (v : Nat → Nat) (cs : List CondIv) (om : Nat) :
    ∀ (rem : Nat) (clqs : List ClqT),
      ClqsTOk d sm v clqs →
      let p := cancelInClqsT cs om rem clqs
      p.1 ≤ rem ∧
      ClqsTOk d sm v p.2 ∧
      evalClqsT v p.2 + (if evalCondIv v cs then rem - p.1 else 0) = evalClqsT v clqs
  | 0, clqs, hok => by
      simp only [cancelInClqsT, Nat.sub_self, ite_self, Nat.add_zero]
      exact ⟨Nat.le_refl 0, hok, trivial⟩
  | rem + 1, [], _ => by
      simp only [cancelInClqsT, Nat.sub_self, ite_self, Nat.add_zero]
      exact ⟨Nat.le_refl _, (fun _ hm => by cases hm), trivial⟩
  | rem + 1, (cm, clq) :: rest, hok => by
      have hhead := hok (cm, clq) List.mem_cons_self
      have htail : ClqsTOk d sm v rest := fun p hp => hok p (List.mem_cons_of_mem _ hp)
      have hskip :
          let p := cancelInClqsT cs om (rem + 1) rest
          p.1 ≤ rem + 1 ∧
          ClqsTOk d sm v ((cm, clq) :: p.2) ∧
          evalClqsT v ((cm, clq) :: p.2) + (if evalCondIv v cs then rem + 1 - p.1 else 0) =
            evalClqsT v ((cm, clq) :: rest) := by
        have ih := cancelInClqsT_sound v cs om (rem + 1) rest htail
        have ih1 := ih.1
        have ih3 := ih.2.2
        dsimp only at ih1 ih3 ⊢
        refine ⟨ih1, fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hpr
          · exact hhead
          · exact ih.2.1 p hpr
        · simp only [evalClqsT]; omega
      cases clq with
      | nil => simp only [cancelInClqsT]; exact hskip
      | cons r0 rs0 =>
        cases rs0 with
        | cons _ _ => simp only [cancelInClqsT]; exact hskip
        | nil =>
          rcases r0 with ⟨wIn, brs⟩
          cases brs with
          | nil => simp only [cancelInClqsT]; exact hskip
          | cons csIn brsRest =>
            cases brsRest with
            | cons _ _ => simp only [cancelInClqsT]; exact hskip
            | nil =>
              simp only [cancelInClqsT]
              cases hmask : Nat.beq (Nat.land cm om) om with
              | false => exact hskip
              | true =>
                dsimp only
                cases heq : (cs == csIn) with
                | false => exact hskip
                | true =>
                  dsimp only
                  have hcsEq : cs = csIn := eq_of_beq_list eq_of_beq_condiv heq
                  subst hcsEq
                  have hstep : ∀ m : Nat, m ≤ rem + 1 → m ≤ wIn →
                      let r := cancelInClqsT cs om (rem + 1 - m) rest
                      let p := match Nat.beq wIn m with
                               | true => (r.1, r.2)
                               | false => (r.1, (cm, [(wIn - m, [cs])]) :: r.2)
                      p.1 ≤ rem + 1 ∧
                      ClqsTOk d sm v p.2 ∧
                      evalClqsT v p.2 + (if evalCondIv v cs then rem + 1 - p.1 else 0) =
                        evalClqsT v ((cm, [(wIn, [cs])]) :: rest) := by
                    intro m hmLe1 hmLe2
                    have ih := cancelInClqsT_sound v cs om (rem + 1 - m) rest htail
                    rcases hrec : cancelInClqsT cs om (rem + 1 - m) rest with ⟨rem2, rest2⟩
                    rw [hrec] at ih
                    have ih1 := ih.1
                    have ih3 := ih.2.2
                    dsimp only at ih1 ih3 ⊢
                    have hremLe : rem2 ≤ rem + 1 := by omega
                    have hbrEq : evalBrs v [cs] = evalCondIv v cs := by
                      unfold evalBrs; cases evalCondIv v cs <;> rfl
                    cases hwm : Nat.beq wIn m with
                    | true =>
                      dsimp only
                      have hwEq : wIn = m := Nat.eq_of_beq_eq_true hwm
                      refine ⟨hremLe, ih.2.1, ?_⟩
                      simp only [evalClqsT, evalInSec, hbrEq, Nat.add_zero]
                      cases hev : evalCondIv v cs <;> simp only [hev, ite_true, Bool.false_eq_true, ite_false] at ih3 ⊢ <;> omega
                    | false =>
                      dsimp only
                      refine ⟨hremLe, fun p hp => ?_, ?_⟩
                      · rcases List.mem_cons.mp hp with rfl | hpr
                        · refine ⟨⟨(fun _ _ h => by cases h), trivial⟩, ?_, ?_⟩
                          · intro r hr; rcases List.mem_singleton.mp hr with rfl
                            exact hhead.2.1 (wIn, [cs]) List.mem_cons_self
                          · intro r hr; rcases List.mem_singleton.mp hr with rfl
                            exact hhead.2.2 (wIn, [cs]) List.mem_cons_self
                        · exact ih.2.1 p hpr
                      · simp only [evalClqsT, evalInSec, hbrEq, Nat.add_zero]
                        cases hev : evalCondIv v cs <;> simp only [hev, ite_true, Bool.false_eq_true, ite_false] at ih3 ⊢ <;> omega
                  apply hstep (match Nat.ble (rem + 1) wIn with | true => rem + 1 | false => wIn)
                  · cases h : Nat.ble (rem + 1) wIn with
                    | true => exact Nat.le_refl _
                    | false => exact Nat.le_of_not_ge fun hc => by rw [Nat.ble_eq.mpr hc] at h; cases h
                  · cases h : Nat.ble (rem + 1) wIn with
                    | true => exact Nat.ble_eq.mp h
                    | false => exact Nat.le_refl _

theorem cancelInSecsT_sound {d : Nat} (v : Nat → Nat) (cs : List CondIv) (om : Nat) :
    ∀ (rem : Nat) (secs : List SecT),
      AllSecsOk d false v secs →
      let p := cancelInSecsT cs om rem secs
      p.1 ≤ rem ∧
      AllSecsOk d false v p.2 ∧
      evalSecsT false v p.2 + (if evalCondIv v cs then rem - p.1 else 0) = evalSecsT false v secs
  | 0, secs, hok => by
      simp only [cancelInSecsT, Nat.sub_self, ite_self, Nat.add_zero]
      exact ⟨Nat.le_refl 0, hok, trivial⟩
  | rem + 1, [], _ => by
      simp only [cancelInSecsT, Nat.sub_self, ite_self, Nat.add_zero]
      exact ⟨Nat.le_refl _, (fun _ hm => by cases hm), trivial⟩
  | rem + 1, (cap, sm, ub, clqs) :: rest, hok => by
      obtain ⟨hheadClqs, hheadUb⟩ := hok (cap, sm, ub, clqs) List.mem_cons_self
      have htail : AllSecsOk d false v rest := fun s hs => hok s (List.mem_cons_of_mem _ hs)
      simp only [cancelInSecsT]
      cases hmask : Nat.beq (Nat.land sm om) om with
      | false =>
        dsimp only
        have ih := cancelInSecsT_sound v cs om (rem + 1) rest htail
        rcases hc2 : cancelInSecsT cs om (rem + 1) rest with ⟨rem2, rest2⟩
        rw [hc2] at ih
        have iha := ih.1; have ihc := ih.2.2
        dsimp only at iha ihc ⊢
        refine ⟨iha, fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨hheadClqs, hheadUb⟩
          · exact ih.2.1 s hsr
        · simp only [evalSecsT, Bool.false_eq_true, ite_false] at ihc ⊢
          omega
      | true =>
        dsimp only
        have h1 := cancelInClqsT_sound v cs om (rem + 1) clqs hheadClqs
        rcases hc1 : cancelInClqsT cs om (rem + 1) clqs with ⟨rem1, clqs1⟩
        rw [hc1] at h1
        have h1a := h1.1; have h1c := h1.2.2
        dsimp only at h1a h1c ⊢
        have ih := cancelInSecsT_sound v cs om rem1 rest htail
        rcases hc2 : cancelInSecsT cs om rem1 rest with ⟨rem2, rest2⟩
        rw [hc2] at ih
        have iha := ih.1; have ihc := ih.2.2
        dsimp only at iha ihc ⊢
        refine ⟨by omega, fun s hs => ?_, ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨h1.2.1, by unfold secUB; rfl⟩
          · exact ih.2.1 s hsr
        · simp only [evalSecsT, Bool.false_eq_true, ite_false] at ihc ⊢
          cases hev : evalCondIv v cs <;> simp only [hev, ite_true, Bool.false_eq_true, ite_false] at h1c ihc ⊢ <;> omega

theorem cancelOutInT_sound {d : Nat} (v : Nat → Nat) :
    ∀ (ao : List OutRuleT) (secs : List SecT),
      AllOutMaskOk d ao →
      AllSecsOk d false v secs →
      let p := cancelOutInT ao secs
      AllOutMaskOk d p.1 ∧
      AllSecsOk d false v p.2 ∧
      evalSecsT false v p.2 + evalOutListT v ao = evalSecsT false v secs + evalOutListT v p.1
  | [], secs, _, hok => ⟨(fun _ h => by cases h), hok, rfl⟩
  | (om, wOut, cs) :: rest, secs, haoOk, hsecsOk => by
      have h1 := cancelInSecsT_sound v cs om wOut secs hsecsOk
      simp only [cancelOutInT]
      rcases hc1 : cancelInSecsT cs om wOut secs with ⟨rem, secs1⟩
      rw [hc1] at h1
      have h1a := h1.1; have h1c := h1.2.2
      dsimp only at h1a h1c ⊢
      have ih := cancelOutInT_sound v rest secs1 (fun p hp => haoOk p (List.mem_cons_of_mem _ hp)) h1.2.1
      rcases hc2 : cancelOutInT rest secs1 with ⟨rest2, secs2⟩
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

/-! ### `sumSecUBsT` Upper Bound & Unified `solvePredBB_sound` -/

theorem sumSecUBsT_add :
    ∀ (secs : List SecT) (acc : Nat), sumSecUBsT secs acc = acc + sumSecUBsT secs 0
  | [], acc => by simp [sumSecUBsT]
  | (_, _, ub, _) :: rest, acc => by
      simp only [sumSecUBsT, Nat.zero_add]
      rw [sumSecUBsT_add rest (acc + ub), sumSecUBsT_add rest ub]
      omega

theorem evalSecsT_le_sumSecUBsT {d : Nat} (isLarge : Bool) (v : Nat → Nat) :
    ∀ secs : List SecT, AllSecsOk d isLarge v secs → evalSecsT isLarge v secs ≤ sumSecUBsT secs 0
  | [], _ => Nat.le_refl 0
  | (cap, sm, ub, clqs) :: rest, hok => by
      obtain ⟨hclqsOk, hubEq⟩ := hok (cap, sm, ub, clqs) List.mem_cons_self
      dsimp only at hclqsOk hubEq
      have h1 := evalClqsT_le_sumClqsMaxT clqs hclqsOk
      have ih := evalSecsT_le_sumSecUBsT isLarge v rest (fun s hs => hok s (List.mem_cons_of_mem _ hs))
      simp only [evalSecsT, sumSecUBsT, Nat.zero_add]
      rw [sumSecUBsT_add rest, hubEq]
      unfold secUB
      cases isLarge with
      | false =>
        simp only [Bool.false_eq_true, ite_false]; omega
      | true =>
        simp only [ite_true]
        cases hb : Nat.ble (sumClqsMaxT clqs 0) cap with
        | true => dsimp only; have := Nat.ble_eq.mp hb; omega
        | false => dsimp only; omega

theorem findUnitFbT_mem : ∀ {fbs : List FbT} {c : CondIv},
    findUnitFbT fbs = some c → ∃ fm, (fm, [c]) ∈ fbs
  | [], _, h => by cases h
  | (_, []) :: rest, c, h =>
      let ⟨fm, hm⟩ := findUnitFbT_mem (fbs := rest) h; ⟨fm, List.mem_cons_of_mem _ hm⟩
  | (fm0, [c0]) :: rest, c, h => by
      simp only [findUnitFbT, Option.some.injEq] at h
      subst h; exact ⟨fm0, List.mem_cons_self⟩
  | (_, _ :: _ :: _) :: rest, c, h =>
      let ⟨fm, hm⟩ := findUnitFbT_mem (fbs := rest) h; ⟨fm, List.mem_cons_of_mem _ hm⟩

theorem solvePredBB_sound {v : Nat → Nat} (hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9)
    (d : Nat) (isLarge : Bool) (needBonus threshBase : Nat) :
    ∀ (fuel : Nat) (dom : List (Nat × Nat)) (outLB : Nat)
      (ao : List OutRuleT) (secs : List SecT) (fbs : List FbT),
      domSat v dom →
      AllOutMaskOk d ao →
      AllSecsOk d isLarge v secs →
      FbsTOk d v fbs →
      solvePredBB d isLarge needBonus threshBase fuel dom outLB ao secs fbs = true →
      needBonus + evalSecsT isLarge v secs ≤ threshBase + outLB + evalOutListT v ao
  | 0, _, _, _, _, _, _, _, _, _, hOk => by cases hOk
  | fuel + 1, dom, outLB, ao, secs, fbs, hDom, hAoOk, hSecsOk, hFbsOk, hOk => by
      unfold solvePredBB at hOk
      cases hleaf : Nat.ble (needBonus + sumSecUBsT secs 0) (threshBase + outLB) with
      | true =>
        have hle := evalSecsT_le_sumSecUBsT isLarge v secs hSecsOk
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
                     let (nao, noutLB) := narrowOutMaskT x xBit nm ao outLB
                     let nsecs := narrowSecsMaskT isLarge x xBit nm secs
                     let (nao2, nsecs2) :=
                       match isLarge with
                       | true => (nao, nsecs)
                       | false =>
                           match nao with
                           | [] => (nao, nsecs)
                           | _ => cancelOutInT nao nsecs
                     solvePredBB d isLarge needBonus threshBase fuel ndom noutLB nao2 nsecs2 nfbs) = true →
            needBonus + evalSecsT isLarge v secs ≤ threshBase + outLB + evalOutListT v ao := by
          intro x nm hnm31 hnmT hS
          cases hnz : Nat.beq nm 0 with
          | true =>
            have h0 : nm = 0 := Nat.eq_of_beq_eq_true hnz
            subst h0; rw [inMask_zero] at hnmT; cases hnmT
          | false =>
            rw [hnz] at hS
            dsimp only at hS
            have hnf := narrowFbsMaskT_sound (d := d) (hv59 x) hnm31 hnmT fbs [] hFbsOk (fun _ h => by cases h)
            cases hfb : narrowFbsMaskT x (bitOf d x) nm fbs [] with
            | none => rw [hfb] at hnf; exact False.elim hnf
            | some nfbs =>
              rw [hfb] at hnf hS
              dsimp only at hS
              have hndom := domSat_setDom hDom hnmT hnm31
              have hno := narrowOutMaskT_sound (d := d) (hv59 x) hnm31 hnmT ao outLB hAoOk
              rcases hnoEq : narrowOutMaskT x (bitOf d x) nm ao outLB with ⟨nao, noutLB⟩
              rw [hnoEq] at hno hS
              dsimp only at hno hS
              have hns := narrowSecsMaskT_sound (d := d) (isLarge := isLarge) (hv59 x) hnm31 hnmT secs hSecsOk
              let nsecs := narrowSecsMaskT isLarge x (bitOf d x) nm secs
              cases isLarge with
              | true =>
                simp only [ite_true] at hns
                dsimp only at hS
                have hrec := solvePredBB_sound hv59 d true needBonus threshBase fuel
                  (setDom x nm dom) noutLB nao nsecs nfbs hndom hno.2 hns.2 hnf hS
                have hns1 := hns.1; have hno1 := hno.1
                dsimp only [nsecs] at hrec
                omega
              | false =>
                simp only [Bool.false_eq_true, ite_false] at hns
                dsimp only at hS
                have hns1 := hns.1; have hno1 := hno.1
                cases nao with
                | nil =>
                  dsimp only at hS
                  have hrec := solvePredBB_sound hv59 d false needBonus threshBase fuel
                    (setDom x nm dom) noutLB [] nsecs nfbs hndom hno.2 hns.2 hnf hS
                  dsimp only [nsecs] at hrec
                  omega
                | cons r0 rs0 =>
                  dsimp only at hS
                  have hco := cancelOutInT_sound v (r0 :: rs0) nsecs hno.2 hns.2
                  rcases hcoEq : cancelOutInT (r0 :: rs0) nsecs with ⟨nao2, nsecs2⟩
                  rw [hcoEq] at hco hS
                  have hco3 := hco.2.2
                  dsimp only [nsecs] at hco3 hS
                  have hrec := solvePredBB_sound hv59 d false needBonus threshBase fuel
                    (setDom x nm dom) noutLB nao2 nsecs2 nfbs hndom hco.1 hco.2.1 hnf hS
                  omega
        cases hu : findUnitFbT fbs with
        | some c =>
          rcases c with ⟨x, lo, hi⟩
          rw [hu] at hOk
          dsimp only at hOk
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
          rw [hu] at hOk
          dsimp only at hOk
          cases hpc : pickBranchCand d isLarge ao secs fbs with
          | none => rw [hpc] at hOk; cases hOk
          | some c =>
            rcases c with ⟨x, lo, hi⟩
            rw [hpc] at hOk
            dsimp only at hOk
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

private theorem evalLargeSuffix_le_evalSecsT {d : Nat} (hd : 0 < d) (link : List Nat) (v : Nat → Nat)
    (hvSp : ∀ u < d, v u = link.getD u 5)
    (inRules : List (List InRule)) (ai : List (List InClique))
    (hmut : AllSecMutex v ai) (haiLen : ai.length = d)
    (hpt : ∀ i < d, evalInSec v (inRules.getD i []) ≤ evalCliquesSum v (ai.getD i [])) :
    evalLargeSuffix d v inRules d 0 ≤
      evalSecsT true v ((List.range d).map fun i =>
        mkSecT d true (cp3Nat (getNatD link ((i + d - 1) % d) 5 - 5) (getNatD link i 5 - 5)
          (getNatD link ((i + 1) % d) 5 - 5)) (ai.getD i [])) := by
  have hgen : ∀ rem j, j + rem = d →
      evalLargeSuffix d v inRules rem j ≤
        evalSecsT true v (((List.range d).drop j).map fun i =>
          mkSecT d true (cp3Nat (getNatD link ((i + d - 1) % d) 5 - 5) (getNatD link i 5 - 5)
            (getNatD link ((i + 1) % d) 5 - 5)) (ai.getD i [])) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hjd : j = d := by omega
      subst hjd
      have hdrop : (List.range j).drop j = [] := List.drop_eq_nil_iff.mpr (by simp)
      rw [hdrop]; exact Nat.le_refl 0
    | succ r ih =>
      intro j hj
      have hjLt : j < d := by omega
      have hdrop : (List.range d).drop j = j :: (List.range d).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; exact hjLt)]; simp
      rw [hdrop, List.map_cons, evalSecsT, evalLargeSuffix]
      have hmemAi : ai.getD j [] ∈ ai := by
        have hlt : j < ai.length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      let capJ := cp3Nat (getNatD link ((j + d - 1) % d) 5 - 5) (getNatD link j 5 - 5)
        (getNatD link ((j + 1) % d) 5 - 5)
      have hmk := (mkSecT_sound d true v capJ (ai.getD j []) (hmut _ hmemAi)).1
      rcases hmkEq : mkSecT d true capJ (ai.getD j []) with ⟨c0, s0, u0, q0⟩
      rw [hmkEq] at hmk
      simp only [ite_true] at hmk ⊢
      have hcapEq : cp3Nat (v ((j + d - 1) % d) - 5) (v j - 5) (v ((j + 1) % d) - 5) = capJ := by
        dsimp only [capJ]
        rw [getNatD_eq_getD, getNatD_eq_getD, getNatD_eq_getD,
            hvSp _ (Nat.mod_lt _ hd), hvSp j hjLt, hvSp _ (Nat.mod_lt _ hd)]
      rw [hcapEq]
      have h1 := hpt j hjLt
      have h2 := ih (j + 1) (by omega)
      omega
  simpa using hgen d 0 (Nat.zero_add d)

private theorem evalAllInSmall_le_evalSecsT (d : Nat) (v : Nat → Nat) :
    ∀ (l1 : List (List InRule)) (l2 : List (List InClique)),
      l1.length = l2.length →
      AllSecMutex v l2 →
      (∀ j < l1.length, evalInSec v (l1.getD j []) ≤ evalCliquesSum v (l2.getD j [])) →
      evalAllInSmall v l1 ≤ evalSecsT false v (l2.map fun clqs => mkSecT d false 1 clqs)
  | [], [], _, _, _ => Nat.le_refl 0
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, hlen, hmut, hpt => by
      simp only [List.map_cons, evalAllInSmall, evalSecsT, Bool.false_eq_true, ite_false]
      have h0 := hpt 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      have hmk := (mkSecT_sound d false v 1 y (hmut y List.mem_cons_self)).1
      rcases hmkEq : mkSecT d false 1 y with ⟨c0, s0, u0, q0⟩
      rw [hmkEq] at hmk
      simp only [Bool.false_eq_true, ite_false] at hmk
      dsimp only at hmk ⊢
      have hs := evalAllInSmall_le_evalSecsT d v xs ys (Nat.succ.inj hlen)
        (fun c hc => hmut c (List.mem_cons_of_mem _ hc))
        (fun j hj => by simpa [List.getD_cons_succ] using hpt (j + 1) (by simp; omega))
      omega

/-! ## 5. Exact Canonical-Link & `cp3ForDeg` Prefix Lemmas (`7 ≤ d ≤ 14`) -/

def checkCp3BoundsTable : Bool :=
  let rng := [0, 1, 2, 3, 4]
  [7, 8].all fun d =>
    rng.all fun b => rng.all fun c => rng.all fun dd =>
      Nat.ble (cp3ForDeg d b c dd) 6 &&
      Nat.ble (cp3ForDeg d b c dd) (maxCpBCForDeg d b c) &&
      Nat.beq (cp3ForDeg d b c dd) (cp3ForDeg d dd c b) &&
      rng.all fun m => !Nat.ble m b || !Nat.ble m c || !Nat.ble m dd ||
        Nat.ble (cp3ForDeg d b c dd) (maxCpMinForDeg d m)

theorem checkCp3BoundsTable_ok : checkCp3BoundsTable = true := by decide +kernel

theorem cp3ForDeg_bounds_all {d b c dd : Nat} (hb : b ≤ 4) (hc : c ≤ 4) (hd : dd ≤ 4) :
    cp3ForDeg d b c dd ≤ 6 ∧
    cp3ForDeg d b c dd ≤ maxCpBCForDeg d b c ∧
    cp3ForDeg d b c dd = cp3ForDeg d dd c b ∧
    ∀ m, m ≤ b → m ≤ c → m ≤ dd → cp3ForDeg d b c dd ≤ maxCpMinForDeg d m := by
  have hok := checkCp3BoundsTable_ok
  unfold checkCp3BoundsTable at hok
  simp only [List.all_eq_true] at hok
  have hB : b ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hC : c ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hD : dd ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hcase : ∀ d', d' ∈ ([7, 8] : List Nat) →
      cp3ForDeg d' b c dd ≤ 6 ∧
      cp3ForDeg d' b c dd ≤ maxCpBCForDeg d' b c ∧
      cp3ForDeg d' b c dd = cp3ForDeg d' dd c b ∧
      ∀ m, m ≤ b → m ≤ c → m ≤ dd → cp3ForDeg d' b c dd ≤ maxCpMinForDeg d' m := by
    intro d' hd'
    have h := hok d' hd' b hB c hC dd hD
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun m hmb hmc hmd => ?_⟩
    have hM : m ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
    have hm := List.all_eq_true.mp h.2 m hM
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hm
    rcases hm with ((h1 | h2) | h3) | h4
    · rw [Nat.ble_eq.mpr hmb] at h1; cases h1
    · rw [Nat.ble_eq.mpr hmc] at h2; cases h2
    · rw [Nat.ble_eq.mpr hmd] at h3; cases h3
    · exact h4
  by_cases hd7 : d = 7
  · subst hd7; exact hcase 7 (by simp)
  · have h8 := hcase 8 (by simp)
    have hne : Nat.beq d 7 = false := nat_beq_false hd7
    have hne8 : Nat.beq 8 7 = false := rfl
    simpa [cp3ForDeg, maxCpBCForDeg, maxCpMinForDeg, hne, hne8] using h8

private theorem list_take_getD {xs : List Nat} {k i : Nat} (hi : i < k) (dflt : Nat) :
    (xs.take k).getD i dflt = xs.getD i dflt := by
  induction xs generalizing k i with
  | nil => simp
  | cons x xs ih =>
      cases k with
      | zero => omega
      | succ k' =>
          cases i with
          | zero => rfl
          | succ i' => exact ih (by omega)

private theorem isCanonLinkPure_not_lt {d : Nat} {link : List Nat}
    (hlen : link.length = d) (hcan : isCanonLinkPure link = true)
    {s : Nat} (hs : s < d) :
    cmpLexList ((List.range d).map fun i => link.getD ((i + s) % d) 0) link ≠ .lt ∧
    cmpLexList ((List.range d).map fun i => link.getD ((s + d - (i % d)) % d) 0) link ≠ .lt := by
  unfold isCanonLinkPure at hcan
  rw [hlen] at hcan
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcan
  exact hcan s hs

private theorem list_map_range_getD0 {d i : Nat} (f : Nat → Nat) (hi : i < d) :
    ((List.range d).map f).getD i 0 = f i := by
  unfold List.getD
  have hi' : i < ((List.range d).map f).length := by simp [hi]
  rw [List.getElem?_eq_getElem hi']; simp

theorem isCanonLinkPure_first_le {d : Nat} {link : List Nat} (hd : 0 < d)
    (hlen : link.length = d) (hcan : isCanonLinkPure link = true) {s : Nat} (hs : s < d) :
    link.getD 0 0 ≤ link.getD s 0 := by
  apply Nat.le_of_not_lt
  intro hlt
  have hnot := (isCanonLinkPure_not_lt hlen hcan hs).1
  apply hnot
  apply cmpLexList_lt_of_prefix (k := 0) (by simp [hlen]) (by simp [hd]) (fun _ h => by omega)
  rw [list_map_range_getD0 _ hd]
  simpa [Nat.zero_add, Nat.mod_eq_of_lt hs] using hlt

theorem isCanonLinkPure_last_ge_snd {d : Nat} {link : List Nat} (hd2 : 2 ≤ d)
    (hlen : link.length = d) (hcan : isCanonLinkPure link = true) :
    link.getD 1 0 ≤ link.getD (d - 1) 0 := by
  apply Nat.le_of_not_lt
  intro hlt
  have hnot := (isCanonLinkPure_not_lt hlen hcan (show 0 < d by omega)).2
  apply hnot
  apply cmpLexList_lt_of_prefix (k := 1) (by simp [hlen]) (by simp; omega)
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [list_map_range_getD0 _ (by omega)]
    simp
  · rw [list_map_range_getD0 _ (by omega)]
    have h1 : (0 + d - 1 % d) % d = d - 1 := by
      rw [Nat.mod_eq_of_lt (show 1 < d by omega), Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega)]
    rwa [h1]

theorem isCanonLinkPure_canonPrefixOk {d : Nat} {link : List Nat}
    (hlen : link.length = d) (hcan : isCanonLinkPure link = true)
    {k : Nat} (hk : k < d) :
    canonPrefixOk (link.take k) k (link.getD k 0) = true := by
  unfold canonPrefixOk
  cases htk : link.take k with
  | nil => rfl
  | cons w0 tl =>
    have hkPos : 0 < k := by
      cases k with
      | zero => simp at htk
      | succ _ => exact Nat.succ_pos _
    have hw0 : w0 = link.getD 0 0 := by
      have h0 := list_take_getD (xs := link) (k := k) (i := 0) hkPos 0
      rw [htk] at h0; exact h0
    have hge0 : w0 ≤ link.getD k 0 := hw0 ▸ isCanonLinkPure_first_le (by omega) hlen hcan hk
    simp only [nat_blt_false (show ¬ link.getD k 0 < w0 by omega)]
    cases hk1 : Nat.ble k 1 with
    | true => rfl
    | false =>
      have hkg1 : 1 < k := Nat.lt_of_not_ge fun h => by rw [Nat.ble_eq.mpr h] at hk1; cases hk1
      have hcmp : ∀ (s : Nat) (hs1 : 1 ≤ s) (hsk : s < k) (jRem : Nat),
          jRem ≤ k - s - 1 →
          (∀ j < (k - s) - jRem, link.getD (s + j) 0 = link.getD j 0) →
          canonPrefixCmp (w0 :: tl) k s (link.getD k 0) jRem = true := by
        intro s hs1 hsk jRem
        induction jRem with
        | zero =>
          intro _ hpre
          unfold canonPrefixCmp
          rw [getNatD_eq_getD, ← htk, list_take_getD (show k - s < k by omega)]
          apply Nat.ble_eq.mpr
          apply Nat.le_of_not_lt
          intro hlt
          have hnot := (isCanonLinkPure_not_lt hlen hcan (show s < d by omega)).1
          apply hnot
          apply cmpLexList_lt_of_prefix (k := k - s) (by simp [hlen]) (by simp; omega)
          · intro j hj
            rw [list_map_range_getD0 _ (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
            exact hpre j (by omega)
          · rw [list_map_range_getD0 _ (by omega), show k - s + s = k by omega, Nat.mod_eq_of_lt hk]
            exact hlt
        | succ jRem' ih =>
          intro hle hpre
          unfold canonPrefixCmp
          dsimp only
          let j := (k - s) - (jRem' + 1)
          have hjLt : j < k - s := by omega
          have hsjLt : s + j < k := by omega
          change (match Nat.blt (getNatD (w0 :: tl) (s + j) 0) (getNatD (w0 :: tl) j 0) with
                  | true => false
                  | false => match Nat.blt (getNatD (w0 :: tl) j 0) (getNatD (w0 :: tl) (s + j) 0) with
                             | true => true
                             | false => canonPrefixCmp (w0 :: tl) k s (link.getD k 0) jRem') = true
          have hgetSJ : getNatD (w0 :: tl) (s + j) 0 = link.getD (s + j) 0 := by
            rw [getNatD_eq_getD, ← htk, list_take_getD hsjLt]
          have hgetJ : getNatD (w0 :: tl) j 0 = link.getD j 0 := by
            rw [getNatD_eq_getD, ← htk, list_take_getD (show j < k by omega)]
          rw [hgetSJ, hgetJ]
          by_cases hab : link.getD (s + j) 0 < link.getD j 0
          · exfalso
            have hnot := (isCanonLinkPure_not_lt hlen hcan (show s < d by omega)).1
            apply hnot
            apply cmpLexList_lt_of_prefix (k := j) (by simp [hlen]) (by simp; omega)
            · intro i hi
              rw [list_map_range_getD0 _ (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
              exact hpre i (by omega)
            · rw [list_map_range_getD0 _ (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
              exact hab
          · simp only [nat_blt_false hab]
            by_cases hba : link.getD j 0 < link.getD (s + j) 0
            · simp only [Nat.blt_eq.mpr hba]
            · simp only [nat_blt_false hba]
              have heq : link.getD (s + j) 0 = link.getD j 0 := by omega
              exact ih (by omega) fun i hi => by
                by_cases hij : i < j
                · exact hpre i hij
                · have : i = j := by omega
                  subst this; exact heq
      have hstart : ∀ rem, rem ≤ k - 1 → canonPrefixCheckStart (w0 :: tl) k (link.getD k 0) w0 rem = true := by
        intro rem
        induction rem with
        | zero => intro _; rfl
        | succ r' ih =>
          intro hr
          unfold canonPrefixCheckStart
          dsimp only
          let s := k - (r' + 1)
          have hs1 : 1 ≤ s := by omega
          have hsk : s < k := by omega
          change (match Nat.beq (getNatD (w0 :: tl) s 0) w0 with
                  | true => match canonPrefixCmp (w0 :: tl) k s (link.getD k 0) (k - s - 1) with
                            | true => canonPrefixCheckStart (w0 :: tl) k (link.getD k 0) w0 r'
                            | false => false
                  | false => canonPrefixCheckStart (w0 :: tl) k (link.getD k 0) w0 r') = true
          cases hsw : Nat.beq (getNatD (w0 :: tl) s 0) w0 with
          | true =>
            have hEq0 : link.getD s 0 = link.getD 0 0 := by
              rw [getNatD_eq_getD, ← htk, list_take_getD hsk, hw0] at hsw
              exact Nat.eq_of_beq_eq_true hsw
            have hc := hcmp s hs1 hsk (k - s - 1) (Nat.le_refl _) fun j hj => by
              have hj0 : j = 0 := by omega
              subst hj0; simpa using hEq0
            rw [hc]; exact ih (by omega)
          | false => exact ih (by omega)
      exact hstart (k - 1) (Nat.le_refl _)

theorem cmpDihFast_of_not_lt {d r : Nat} {isRev : Bool} {link : List Nat}
    (hd : 0 < d) (hr : r < d) (hlen : link.length = d)
    (hnot : cmpLexList ((List.range d).map fun i => link.getD (dihIdxFast d r isRev i) 0) link ≠ .lt) :
    ∀ rem i, i + rem = d →
      (∀ j < i, link.getD (dihIdxFast d r isRev j) 0 = link.getD j 0) →
      cmpDihFast d r isRev link rem i = true
  | 0, _, _, _ => rfl
  | rem + 1, i, hsum, hpre => by
      unfold cmpDihFast
      rw [getNatD_eq_getD, getNatD_eq_getD]
      have hiLt : i < d := by omega
      by_cases hab : link.getD (dihIdxFast d r isRev i) 0 < link.getD i 0
      · exfalso
        apply hnot
        apply cmpLexList_lt_of_prefix (k := i) (by simp [hlen]) (by simp [hiLt])
        · intro j hj
          rw [list_map_range_getD0 _ (by omega)]
          exact hpre j hj
        · rw [list_map_range_getD0 _ hiLt]
          exact hab
      · simp only [nat_blt_false hab]
        by_cases hba : link.getD i 0 < link.getD (dihIdxFast d r isRev i) 0
        · simp only [Nat.blt_eq.mpr hba]
        · simp only [nat_blt_false hba]
          have heq : link.getD (dihIdxFast d r isRev i) 0 = link.getD i 0 := by omega
          exact cmpDihFast_of_not_lt hd hr hlen hnot rem (i + 1) (by omega) fun j hj => by
            by_cases hji : j < i
            · exact hpre j hji
            · have : j = i := by omega
              subst this; exact heq

theorem isCanonLinkPure_imp_fast {d : Nat} {link : List Nat}
    (hd : 0 < d) (hlen : link.length = d) (hcan : isCanonLinkPure link = true) :
    isCanonLinkFast d link = true := by
  have hloop : ∀ rem, rem ≤ d → isCanonLinkFastLoop d (getNatD link 0 0) link rem = true := by
    intro rem
    induction rem with
    | zero => intro _; rfl
    | succ r' ih =>
      intro hrle
      unfold isCanonLinkFastLoop
      dsimp only
      let r := d - 1 - r'
      have hrLt : r < d := by omega
      change (match Nat.beq (getNatD link r 0) (getNatD link 0 0) with
              | true => match cmpDihFast d r false link d 0 with
                        | false => false
                        | true => match cmpDihFast d r true link d 0 with
                                  | false => false
                                  | true => isCanonLinkFastLoop d (getNatD link 0 0) link r'
              | false => isCanonLinkFastLoop d (getNatD link 0 0) link r') = true
      cases heq : Nat.beq (getNatD link r 0) (getNatD link 0 0) with
      | true =>
        have hnot := isCanonLinkPure_not_lt hlen hcan hrLt
        have hFlist : ((List.range d).map fun i => link.getD (dihIdxFast d r false i) 0) =
            ((List.range d).map fun i => link.getD ((i + r) % d) 0) :=
          List.map_congr_left fun i hi => by
            rw [dihIdxFast_eq_mod hd hrLt false (List.mem_range.mp hi)]; rfl
        have hTlist : ((List.range d).map fun i => link.getD (dihIdxFast d r true i) 0) =
            ((List.range d).map fun i => link.getD ((r + d - (i % d)) % d) 0) :=
          List.map_congr_left fun i hi => by
            rw [dihIdxFast_eq_mod hd hrLt true (List.mem_range.mp hi)]; rfl
        have hF := cmpDihFast_of_not_lt hd hrLt hlen (hFlist ▸ hnot.1) d 0 (Nat.zero_add d) (fun _ h => by omega)
        have hT := cmpDihFast_of_not_lt hd hrLt hlen (hTlist ▸ hnot.2) d 0 (Nat.zero_add d) (fun _ h => by omega)
        simp only [hF, hT]
        exact ih (by omega)
      | false => exact ih (by omega)
  exact hloop d (Nat.le_refl d)

def cp3Term (d : Nat) (link : List Nat) (i : Nat) : Nat :=
  cp3ForDeg d (link.getD ((i + d - 1) % d) 5 - 5) (link.getD i 5 - 5) (link.getD ((i + 1) % d) 5 - 5)

def cp3PrefixSum (d : Nat) (link : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cp3PrefixSum d link n + cp3Term d link n

theorem cp3PrefixSum_tail_le_min {d : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true) (hd : 0 < d) :
    ∀ rem ≤ d, cp3PrefixSum d link d ≤
      cp3PrefixSum d link (d - rem) + rem * maxCpMinForDeg d (link.getD 0 0 - 5)
  | 0, _ => by simp
  | rem + 1, hle => by
      have ih := cp3PrefixSum_tail_le_min hlen h59 hcan hd rem (by omega)
      have heq : d - rem = (d - (rem + 1)) + 1 := by omega
      rw [heq, cp3PrefixSum] at ih
      let i := d - (rem + 1)
      have hi : i < d := by omega
      have hterm : cp3Term d link i ≤ maxCpMinForDeg d (link.getD 0 0 - 5) := by
        unfold cp3Term
        have hget : ∀ u < d, link.getD u 5 = link.getD u 0 := by
          intro u hu
          have hu' : u < link.length := by omega
          simp [List.getD, List.getElem?_eq_getElem hu']
        have h1 := h59 ((i + d - 1) % d) (Nat.mod_lt _ hd)
        have h2 := h59 i hi
        have h3 := h59 ((i + 1) % d) (Nat.mod_lt _ hd)
        have hf1 := isCanonLinkPure_first_le hd hlen hcan (Nat.mod_lt (i + d - 1) hd)
        have hf2 := isCanonLinkPure_first_le hd hlen hcan hi
        have hf3 := isCanonLinkPure_first_le hd hlen hcan (Nat.mod_lt (i + 1) hd)
        rw [hget _ (Nat.mod_lt _ hd), hget _ hi, hget _ (Nat.mod_lt _ hd)]
        exact (cp3ForDeg_bounds_all (d := d) (by omega) (by omega) (by omega)).2.2.2 _ (by omega) (by omega) (by omega)
      dsimp only [i] at hterm
      have hmul : (rem + 1) * maxCpMinForDeg d (link.getD 0 0 - 5) =
          rem * maxCpMinForDeg d (link.getD 0 0 - 5) + maxCpMinForDeg d (link.getD 0 0 - 5) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

theorem cp3Term_zero_le_maxCpBC {d : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) (hd2 : 2 ≤ d) :
    cp3Term d link 0 ≤ maxCpBCForDeg d (link.getD 1 5 - 5) (link.getD 0 5 - 5) := by
  unfold cp3Term
  have hget : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have h1 := h59 ((d - 1) % d) (Nat.mod_lt _ (by omega))
  have h2 := h59 0 (by omega)
  have h3 := h59 1 (by omega)
  rw [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < d by omega),
      hget _ (Nat.mod_lt _ (by omega)), hget 0 (by omega), hget 1 (by omega)]
  have hb := cp3ForDeg_bounds_all (d := d) (b := link.getD ((d - 1) % d) 0 - 5) (c := link.getD 0 0 - 5)
    (dd := link.getD 1 0 - 5) (by omega) (by omega) (by omega)
  rw [hb.2.2.1]
  exact (cp3ForDeg_bounds_all (d := d) (by omega) (by omega) (by omega)).2.1

theorem cp3Term_mid_le_maxCpBC {d k : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    cp3Term d link (k - 1) ≤ maxCpBCForDeg d (link.getD (k - 2) 5 - 5) (link.getD (k - 1) 5 - 5) := by
  unfold cp3Term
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
  exact (cp3ForDeg_bounds_all (d := d) (by omega) (by omega) (by omega)).2.1

def cp3MidSum (d : Nat) (link : List Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | k + 3 => cp3MidSum d link (k + 2) + cp3Term d link (k + 1)

theorem cp3PrefixSum_eq_zero_add_mid {d : Nat} (link : List Nat) :
    ∀ k, 2 ≤ k → cp3PrefixSum d link k = cp3Term d link 0 + cp3MidSum d link k + cp3Term d link (k - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp [cp3PrefixSum, cp3MidSum]
  | k + 3, _ => by
      have ih := cp3PrefixSum_eq_zero_add_mid (d := d) link (k + 2) (by omega)
      simp only [cp3PrefixSum, cp3MidSum] at ih ⊢
      have heq1 : k + 3 - 1 = k + 2 := by omega
      have heq2 : k + 2 - 1 = k + 1 := by omega
      rw [heq1]; rw [heq2] at ih
      omega

theorem cp3PrefixSum_prefix_ub {d k : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true) (hd2 : 2 ≤ d) (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    cp3PrefixSum d link d ≤
      cp3MidSum d link k +
      maxCpBCForDeg d (link.getD 1 5 - 5) (link.getD 0 5 - 5) +
      maxCpBCForDeg d (link.getD (k - 2) 5 - 5) (link.getD (k - 1) 5 - 5) +
      (d - k) * maxCpMinForDeg d (link.getD 0 0 - 5) := by
  have htail := cp3PrefixSum_tail_le_min hlen h59 hcan (by omega) (d - k) (by omega)
  rw [show d - (d - k) = k by omega] at htail
  have hmid := cp3PrefixSum_eq_zero_add_mid (d := d) link k hk2
  have h0 := cp3Term_zero_le_maxCpBC hlen h59 hd2
  have hm := cp3Term_mid_le_maxCpBC hlen h59 hk2 hkd
  omega

theorem enumDegDPAux_sound {d : Nat} {outR : List OutRule} {inBClq : List SecClqBuckets}
    {embEntries : List EmbEntry} {threshNat : Nat}
    {link : List Nat} (hd2 : 2 ≤ d) (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    (hcp : 7 ≤ d → threshNat < cp3PrefixSum d link d) :
    ∀ (rem : Nat), rem ≤ d →
      enumDegDPAux d outR inBClq embEntries threshNat rem (link.take (d - rem))
        (if 7 ≤ d then cp3MidSum d link (d - rem) else 0) = true →
      checkWordDP d outR inBClq embEntries link = true
  | 0, _, h => by
      rw [Nat.sub_zero, show link.take d = link by rw [← hlen, List.take_length]] at h
      unfold enumDegDPAux at h
      rw [isCanonLinkPure_imp_fast (by omega) hlen hcan] at h
      exact h
  | rem + 1, hle, h => by
      let k := d - 1 - rem
      have hkEq : d - (rem + 1) = k := by omega
      have hkLt : k < d := by omega
      rw [hkEq] at h
      unfold enumDegDPAux at h
      dsimp only at h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      let v := link.getD k 0
      have hv59 := h59 k hkLt
      have hvTry : enumTryVal d threshNat rem (link.take k)
          (if 7 ≤ d then cp3MidSum d link k else 0) v
          (enumDegDPAux d outR inBClq embEntries threshNat rem) = true := by
        rcases (show v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 by omega) with hv | hv | hv | hv | hv
        · rw [hv]; exact h.1.1.1.1
        · rw [hv]; exact h.1.1.1.2
        · rw [hv]; exact h.1.1.2
        · rw [hv]; exact h.1.2
        · rw [hv]; exact h.2
      unfold enumTryVal at hvTry
      dsimp only at hvTry
      have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
        intro u hu
        have hu' : u < link.length := by omega
        simp [List.getD, List.getElem?_eq_getElem hu']
      have hgeLo : ¬ v < (if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) := by
        by_cases hk0 : k = 0
        · simp [Nat.beq_eq.mpr hk0]; omega
        · simp only [nat_beq_false hk0, Bool.false_eq_true, ite_false, getNatD_eq_getD,
            list_take_getD (show 0 < k by omega), hget5 0 (by omega)]
          have hfl := isCanonLinkPure_first_le (by omega) hlen hcan hkLt
          omega
      rw [nat_blt_false hgeLo] at hvTry
      simp only [Bool.false_eq_true, ite_false] at hvTry
      have hNotLastBad : (Nat.beq rem 0 && Nat.ble 2 k && Nat.blt v (getNatD (link.take k) 1 5)) = false := by
        by_cases hr0 : rem = 0
        · by_cases hk2 : 2 ≤ k
          · have hkd1 : k = d - 1 := by omega
            have h1lt : 1 < k := by omega
            rw [getNatD_eq_getD, list_take_getD h1lt, hget5 1 (by omega)]
            have hlast := isCanonLinkPure_last_ge_snd hd2 hlen hcan
            have hblt : Nat.blt v (link.getD 1 0) = false := nat_blt_false (by dsimp [v]; rw [hkd1]; omega)
            simp only [Nat.beq_eq.mpr hr0, Nat.ble_eq.mpr hk2, hblt, Bool.and_false]
          · simp [nat_ble_false hk2]
        · simp [nat_beq_false hr0]
      rw [hNotLastBad] at hvTry
      simp only [Bool.false_eq_true, ite_false] at hvTry
      have hmidSucc : (if (Nat.ble 7 d && Nat.ble 2 k) = true then
          (if 7 ≤ d then cp3MidSum d link k else 0) +
            cp3ForDeg d (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
        else if 7 ≤ d then cp3MidSum d link k else 0) =
          (if 7 ≤ d then cp3MidSum d link (d - rem) else 0) := by
        by_cases hd7 : 7 ≤ d
        · simp only [hd7, ite_true, Nat.ble_eq.mpr hd7, Bool.true_and]
          by_cases hk2 : 2 ≤ k
          · simp only [Nat.ble_eq.mpr hk2, ite_true, getNatD_eq_getD,
              list_take_getD (show k - 2 < k by omega), list_take_getD (show k - 1 < k by omega)]
            have hk3 : d - rem = (k - 2) + 3 := by omega
            have hk2' : k = (k - 2) + 2 := by omega
            rw [hk3, cp3MidSum, ← hk2']
            congr 1
            unfold cp3Term
            have h1 : (k - 2 + 1 + d - 1) % d = k - 2 := by
              have : k - 2 + 1 + d - 1 = (k - 2) + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : k - 2 + 1 = k - 1 := by omega
            have h3 : (k - 1 + 1) % d = k := by
              rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hkLt]
            rw [h1, h2, h3, hget5 k hkLt]
          · simp only [nat_ble_false hk2, Bool.false_eq_true, ite_false]
            rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
            · rw [show d - rem = 1 by omega, hk0]; rfl
            · rw [show d - rem = 2 by omega, hk1]; rfl
        · simp [hd7, nat_ble_false hd7]
      -- Prove the early cp3 pruning branch is false!
      have hNotPruned : (if Nat.ble 7 d = true then
          Nat.ble (if Nat.beq k 0 = true then d * maxCpMinForDeg d (v - 5)
            else if Nat.beq k 1 = true then
              maxCpBCForDeg d (v - 5) ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
                (d - 1) * maxCpMinForDeg d ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)
            else if Nat.beq rem 0 = true then
              (if (Nat.ble 7 d && Nat.ble 2 k) = true then
                (if 7 ≤ d then cp3MidSum d link k else 0) +
                  cp3ForDeg d (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
              else if 7 ≤ d then cp3MidSum d link k else 0) +
              cp3ForDeg d (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
              cp3ForDeg d (v - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)
                (getNatD (link.take k) 1 5 - 5)
            else
              (if (Nat.ble 7 d && Nat.ble 2 k) = true then
                (if 7 ≤ d then cp3MidSum d link k else 0) +
                  cp3ForDeg d (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
              else if 7 ≤ d then cp3MidSum d link k else 0) +
              maxCpBCForDeg d (getNatD (link.take k) 1 5 - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
              maxCpBCForDeg d (getNatD (link.take k) (k - 1) 5 - 5) (v - 5) +
              rem * maxCpMinForDeg d ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)) threshNat
        else false) = false := by
        by_cases hd7 : 7 ≤ d
        · simp only [Nat.ble_eq.mpr hd7, ite_true]
          have hgt := hcp hd7
          apply nat_ble_false
          by_cases hk0 : k = 0
          · simp only [Nat.beq_eq.mpr hk0, ite_true]
            have h0 := cp3PrefixSum_tail_le_min hlen h59 hcan (by omega) d (Nat.le_refl d)
            rw [Nat.sub_self, cp3PrefixSum, Nat.zero_add] at h0
            have hv0 : v = link.getD 0 0 := by dsimp [v]; rw [hk0]
            rw [hv0]; omega
          · simp only [nat_beq_false hk0, Bool.false_eq_true, ite_false]
            by_cases hk1 : k = 1
            · simp only [Nat.beq_eq.mpr hk1, ite_true, getNatD_eq_getD,
                list_take_getD (show 0 < k by omega)]
              have ht := cp3PrefixSum_tail_le_min hlen h59 hcan (by omega) (d - 1) (by omega)
              rw [show d - (d - 1) = 1 by omega, cp3PrefixSum, cp3PrefixSum, Nat.zero_add] at ht
              have h0 := cp3Term_zero_le_maxCpBC hlen h59 hd2
              have hv1 : v = link.getD 1 5 := by dsimp [v]; rw [hk1, hget5 1 (by omega)]
              rw [hv1, hget5 0 (by omega)]; rw [hget5 0 (by omega)] at h0; omega
            · simp only [nat_beq_false hk1, Bool.false_eq_true, ite_false]
              have hmid7 := hmidSucc
              rw [Nat.ble_eq.mpr hd7] at hmid7
              rw [hmid7]
              simp only [hd7, ite_true, getNatD_eq_getD,
                list_take_getD (show 0 < k by omega),
                list_take_getD (show 1 < k by omega),
                list_take_getD (show k - 1 < k by omega)]
              by_cases hr0 : rem = 0
              · simp only [Nat.beq_eq.mpr hr0, ite_true]
                have hkd : d - rem = d := by omega
                have hkd1 : k = d - 1 := by omega
                rw [hkd]
                have hfull := cp3PrefixSum_eq_zero_add_mid (d := d) link d hd2
                have ht0 : cp3Term d link 0 = cp3ForDeg d (v - 5) (link.getD 0 5 - 5) (link.getD 1 5 - 5) := by
                  unfold cp3Term
                  rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega),
                      Nat.mod_eq_of_lt (show 1 < d by omega), hget5 (d - 1) (by omega)]
                  dsimp [v]; rw [hkd1]
                have htl : cp3Term d link (d - 1) = cp3ForDeg d (link.getD (k - 1) 5 - 5) (v - 5) (link.getD 0 5 - 5) := by
                  unfold cp3Term
                  have h1 : (d - 1 + d - 1) % d = k - 1 := by
                    have : d - 1 + d - 1 = (k - 1) + d := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  have h2 : (d - 1 + 1) % d = 0 := by rw [show d - 1 + 1 = d by omega, Nat.mod_self]
                  rw [h1, h2, hget5 (d - 1) (by omega)]
                  dsimp [v]; rw [hkd1]
                omega
              · simp only [nat_beq_false hr0, Bool.false_eq_true, ite_false]
                have hub := cp3PrefixSum_prefix_ub (k := d - rem) hlen h59 hcan hd2 (by omega) (by omega)
                have hkm2 : d - rem - 2 = k - 1 := by omega
                have hkm1 : d - rem - 1 = k := by omega
                have hdrem : d - (d - rem) = rem := by omega
                rw [hkm2, hkm1, hdrem, hget5 k hkLt, hget5 0 (by omega)] at hub
                rw [hget5 0 (by omega)]
                dsimp [v]; omega
        · simp [nat_ble_false hd7]
      rw [hNotPruned] at hvTry
      simp only [Bool.false_eq_true, ite_false] at hvTry
      rw [isCanonLinkPure_canonPrefixOk hlen hcan hkLt] at hvTry
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hvTry
      have htakeSucc : link.take k ++ [v] = link.take (d - rem) := by
        have hkltL : k < link.length := by omega
        have heq1 : d - rem = k + 1 := by omega
        rw [heq1, List.take_add_one, List.getElem?_eq_getElem hkltL]
        simp only [Option.toList_some, v, List.getD, List.getElem?_eq_getElem hkltL, Option.getD_some]
      rw [htakeSucc, hmidSucc] at hvTry
      exact enumDegDPAux_sound hd2 hlen h59 hcan hcp rem (by omega) hvTry


/-! ## 6. Complete `checkWordDP_sound` & Master Theorem `h9_circularDP_extract` -/

private theorem addRangeCond_eval_imp (v : Nat → Nat) (k : Nat) (r : Range) (acc : List CondIv) :
    evalCondIv v (addRangeCond k r acc) = true → evalCondIv v acc = true := by
  unfold addRangeCond
  by_cases hf : rangeIsFullPure r = true
  · simp only [hf, ite_true]; exact id
  · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ite_false, evalCondIv]
    intro h
    by_cases hc : (Nat.ble r.lo (v k) && Nat.ble (v k) r.hi) = true
    · simp only [hc, ite_true] at h; exact h
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false] at h

private theorem compileInFans_eval_imp (v : Nat → Nat) (d i L : Nat) (cpOpt cnOpt : Option (Nat × Nat × Nat)) (sj : Nat) :
    ∀ (rfs : List Range) (fi : Nat) (accF res : List CondIv),
      compileInFans d i L cpOpt cnOpt sj rfs fi accF = some res →
      evalCondIv v res = true → evalCondIv v accF = true
  | [], _, accF, res, h, hev => by
      simp only [compileInFans, Option.some.injEq] at h; subst h; exact hev
  | rf :: rfs, fi, accF, res, h, hev => by
      unfold compileInFans at h
      by_cases h0 : Nat.beq sj 0 = true
      · simp only [h0, ite_true] at h
        by_cases hc : (Nat.ble 6 d && Nat.ble d 8 && Nat.blt fi (d - 5)) = true
        · simp only [hc, ite_true] at h
          exact addRangeCond_eval_imp v _ rf accF (compileInFans_eval_imp v d i L cpOpt cnOpt sj rfs (fi + 1) _ res h hev)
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
              exact addRangeCond_eval_imp v _ rf accF (compileInFans_eval_imp v d i L (some (loP, hiP, valP)) cnOpt sj rfs (fi + 1) _ res h hev)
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
                exact addRangeCond_eval_imp v _ rf accF (compileInFans_eval_imp v d i L cpOpt (some (loN, hiN, valN)) sj rfs (fi + 1) _ res h hev)
              · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false] at h; cases h
          · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ite_false] at h; cases h

private theorem compileInSubs_eval_imp (v : Nat → Nat) (d i L : Nat) (cpOpt cnOpt : Option (Nat × Nat × Nat)) :
    ∀ (subs : List Sub) (j : Nat) (acc cs : List CondIv),
      compileInSubs d i L cpOpt cnOpt subs j acc = some cs →
      evalCondIv v cs = true → evalCondIv v acc = true
  | [], _, acc, cs, h, hev => by
      unfold compileInSubs at h
      have hiff := normCondIv_iff v acc
      rw [h] at hiff
      rw [← hiff]; exact hev
  | sb :: rest, j, acc, cs, h, hev => by
      unfold compileInSubs at h
      dsimp only at h
      have hsp : ∀ acc1,
          (if rangeIsFullPure sb.sp = true then some acc
           else if Nat.beq ((L - 2 + j) % L) 0 = true then
             if (Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) && Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi) = true then some acc else none
           else if Nat.beq ((L - 2 + j) % L) 1 = true then some (addRangeCond ((i + d - 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) (L - 1) = true then some (addRangeCond ((i + 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) 2 = true then some (addRangeCond (d + (i + d - 1) % d) sb.sp acc)
           else if Nat.beq ((L - 2 + j) % L) (L - 2) = true then some (addRangeCond (d + i) sb.sp acc)
           else some (addRangeCond (2 * d + 3 * i + ((L - 2 + j) % L - 3)) sb.sp acc)) = some acc1 →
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
           else if Nat.beq ((L - 2 + j) % L) 0 = true then some (addRangeCond ((i + 2) % d) sb.hat acc1)
           else if Nat.beq ((L - 2 + j) % L) 1 = true then some (addRangeCond ((i + d - 2) % d) sb.hat acc1)
           else if Nat.beq ((L - 2 + j) % L) (L - 1) = true then
             (match cnOpt with
              | none => none
              | some (_, _, valN) =>
                some (addRangeCond (if Nat.beq valN 5 then d + (i + 1) % d else 2 * d + 3 * ((i + 1) % d)) sb.hat acc1))
           else if Nat.beq ((L - 2 + j) % L) 2 = true then
             (match cpOpt with
              | none => none
              | some (_, _, valP) =>
                some (addRangeCond (if Nat.beq valP 5 then d + (i + d - 2) % d else 2 * d + 3 * ((i + d - 1) % d) + (valP - 6)) sb.hat acc1))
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
          apply hhat acc1 acc2 h2
          by_cases hfAll : sb.fans.toList.all rangeIsFullPure = true
          · simp only [hfAll, ite_true] at h
            exact compileInSubs_eval_imp v d i L cpOpt cnOpt rest (j + 1) acc2 cs h hev
          · simp only [Bool.eq_false_iff.mpr hfAll, Bool.false_eq_true, ite_false] at h
            by_cases hbad : (!(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                Nat.beq sb.fans.toList.length (sb.sp.lo - 5))) = true
            · simp only [hbad, ite_true] at h; cases h
            · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ite_false] at h
              cases hf : compileInFans d i L cpOpt cnOpt ((L - 2 + j) % L) sb.fans.toList 0 acc2 with
              | none => rw [hf] at h; cases h
              | some acc3 =>
                rw [hf] at h
                exact compileInFans_eval_imp v d i L cpOpt cnOpt _ _ 0 acc2 acc3 hf
                  (compileInSubs_eval_imp v d i L cpOpt cnOpt rest (j + 1) acc3 cs h hev)

private theorem compileInBranch_eval_eq (v : Nat → Nat) (d i L : Nat) (subsL : List Sub)
    (cp cn : Option (Nat × Nat × Nat)) {cs : List CondIv}
    (hbr : compileInBranch d i L subsL cp cn = some cs) (hev : evalCondIv v cs = true) :
    v i = L := by
  unfold compileInBranch at hbr
  have hinit := compileInSubs_eval_imp v d i L cp cn subsL 0 _ cs hbr hev
  dsimp only at hinit
  cases cn <;> cases cp
  · have hb := evalCondIv_mem hinit (i, L, L) (by simp); dsimp only at hb; omega
  · have hb := evalCondIv_mem hinit (i, L, L) (by simp); dsimp only at hb; omega
  · have hb := evalCondIv_mem hinit (i, L, L) (by simp); dsimp only at hb; omega
  · have hb := evalCondIv_mem hinit (i, L, L) (by simp); dsimp only at hb; omega

private theorem compileInAtDeg_evalBrs_false_of_ne (v : Nat → Nat) (d i targetDeg : Nat) (p : Part3B)
    {r : InRule} (hc : compileInAtDeg d i targetDeg p = some r) (hne : v i ≠ targetDeg) :
    evalBrs v r.2 = false := by
  unfold compileInAtDeg at hc
  dsimp only at hc
  by_cases hbad : (!Nat.beq p.nU targetDeg || !Nat.beq p.nV 0 || !Nat.ble p.nU 8 ||
      !Nat.beq p.subsU.size p.nU || Nat.beq (intPosToNat p.weight) 0) = true
  · simp only [hbad, ite_true] at hc; cases hc
  · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ite_false] at hc
    have hL : p.nU = targetDeg := by
      have hf : (!Nat.beq p.nU targetDeg) = false := by
        cases h0 : Nat.beq p.nU targetDeg
        · exfalso; apply hbad; simp [h0]
        · rfl
      cases h0 : Nat.beq p.nU targetDeg
      · rw [h0] at hf; cases hf
      · exact Nat.eq_of_beq_eq_true h0
    have hallF : ∀ cs ∈ r.2, evalCondIv v cs = false := by
      intro cs hcs
      apply Bool.eq_false_iff.mpr; intro ht
      generalize hbrs : (List.flatMap (fun cp => List.filterMap (fun cn => compileInBranch d i p.nU p.subsU.toList cp cn) _) _) = brs at hc
      cases brs with
      | nil => cases hc
      | cons b0 bs =>
        simp only [Option.some.injEq] at hc
        rw [← hc] at hcs
        dsimp only at hcs
        rw [← hbrs, List.mem_flatMap] at hcs
        rcases hcs with ⟨cp, _, hfm⟩
        rw [List.mem_filterMap] at hfm
        rcases hfm with ⟨cn, _, hbr⟩
        have hEq := compileInBranch_eval_eq v d i p.nU p.subsU.toList cp cn hbr ht
        exact hne (hL ▸ hEq)
    rcases r with ⟨w, brs⟩
    dsimp only at hallF ⊢
    clear hc hbad hL
    induction brs with
    | nil => rfl
    | cons cs rest ih =>
      unfold evalBrs
      rw [hallF cs List.mem_cons_self]
      exact ih (fun c hcm => hallF c (List.mem_cons_of_mem _ hcm))

private theorem evalInSec_filterMap_compileInAtDeg_zero_of_ne (v : Nat → Nat) (d i targetDeg : Nat)
    (hne : v i ≠ targetDeg) :
    ∀ ps : List Part3B, evalInSec v (ps.filterMap (compileInAtDeg d i targetDeg)) = 0
  | [] => rfl
  | p :: ps => by
      simp only [List.filterMap_cons]
      cases hc : compileInAtDeg d i targetDeg p with
      | none => exact evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i targetDeg hne ps
      | some r =>
        rcases r with ⟨w, brs⟩
        simp only [evalInSec, compileInAtDeg_evalBrs_false_of_ne v d i targetDeg p hc hne, Bool.false_eq_true, ite_false, Nat.zero_add]
        exact evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i targetDeg hne ps

private theorem selectBuckets_singleton (b : SecBuckets) :
    selectBuckets 5 5 b = b.1 ∧
    selectBuckets 6 6 b = b.2.1 ∧
    selectBuckets 7 7 b = b.2.2.1 ∧
    selectBuckets 8 8 b = b.2.2.2 ∧
    selectBuckets 9 9 b = [] := by
  rcases b with ⟨r5, r6, r7, r8⟩
  refine ⟨by simp [selectBuckets], by simp [selectBuckets], by simp [selectBuckets],
          by simp [selectBuckets], by simp [selectBuckets]⟩

private theorem evalInSec_selectBuckets_singleton_eq (v : Nat → Nat) {d i : Nat} (hi : i < d)
    (hvi : 5 ≤ v i ∧ v i ≤ 9) (ps : List Part3B) :
    evalInSec v (selectBuckets 5 9 ((compileInBuckets d ps).getD i ([], [], [], []))) =
    evalInSec v (selectBuckets (v i) (v i) ((compileInBuckets d ps).getD i ([], [], [], []))) := by
  have hget : (compileInBuckets d ps).getD i ([], [], [], []) =
      (ps.filterMap (compileInAtDeg d i 5),
       ps.filterMap (compileInAtDeg d i 6),
       ps.filterMap (compileInAtDeg d i 7),
       ps.filterMap (compileInAtDeg d i 8)) := by
    have hlt : i < (compileInBuckets d ps).length := by simp [compileInBuckets, hi]
    unfold List.getD; rw [List.getElem?_eq_getElem hlt]; simp [compileInBuckets]
  rw [hget]
  have hsb := selectBuckets_singleton
    (ps.filterMap (compileInAtDeg d i 5), ps.filterMap (compileInAtDeg d i 6),
     ps.filterMap (compileInAtDeg d i 7), ps.filterMap (compileInAtDeg d i 8))
  dsimp only at hsb
  have h59 : selectBuckets 5 9
      (ps.filterMap (compileInAtDeg d i 5), ps.filterMap (compileInAtDeg d i 6),
       ps.filterMap (compileInAtDeg d i 7), ps.filterMap (compileInAtDeg d i 8)) =
      ps.filterMap (compileInAtDeg d i 5) ++ ps.filterMap (compileInAtDeg d i 6) ++
      ps.filterMap (compileInAtDeg d i 7) ++ ps.filterMap (compileInAtDeg d i 8) := by
    simp [selectBuckets, List.append_assoc]
  rw [h59, evalInSec_append, evalInSec_append, evalInSec_append]
  rcases (show v i = 5 ∨ v i = 6 ∨ v i = 7 ∨ v i = 8 ∨ v i = 9 by omega) with hv | hv | hv | hv | hv
  · have z6 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 6 (by omega) ps
    have z7 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 7 (by omega) ps
    have z8 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 8 (by omega) ps
    rw [hv, hsb.1, z6, z7, z8]; omega
  · have z5 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 5 (by omega) ps
    have z7 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 7 (by omega) ps
    have z8 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 8 (by omega) ps
    rw [hv, hsb.2.1, z5, z7, z8]; omega
  · have z5 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 5 (by omega) ps
    have z6 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 6 (by omega) ps
    have z8 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 8 (by omega) ps
    rw [hv, hsb.2.2.1, z5, z6, z8]; omega
  · have z5 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 5 (by omega) ps
    have z6 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 6 (by omega) ps
    have z7 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 7 (by omega) ps
    rw [hv, hsb.2.2.2.1, z5, z6, z7]; omega
  · have z5 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 5 (by omega) ps
    have z6 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 6 (by omega) ps
    have z7 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 7 (by omega) ps
    have z8 := evalInSec_filterMap_compileInAtDeg_zero_of_ne v d i 8 (by omega) ps
    rw [hv, hsb.2.2.2.2, z5, z6, z7, z8]; rfl


theorem checkWordDP_sound {d : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (outR : List OutRule) (inB : List SecBuckets) (embs : List EmbWildItem)
    (hOutR : (compileOutRules d DischargingExec.rules66.toList == outR) = true)
    (hInB : (compileInBuckets d DischargingExec.rules66.toList == inB) = true)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα59 : ∀ x, 5 ≤ α x ∧ α x ≤ 9)
    (hPosSmall : d ≤ 8 → 0 < 10 * (6 - (d : Int)) +
      (evalAllInSmall (valAt d link α) ((List.range d).map fun i =>
        selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) : Int) -
      (evalOutList (valAt d link α) (compileOutRules d DischargingExec.rules66.toList) : Int))
    (hPosLarge : 9 ≤ d → 0 < 10 * (6 - (d : Int)) +
      (evalLargeSuffix d (valAt d link α) ((List.range d).map fun i =>
        selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) d 0 : Int))
    (hWord : checkWordDP d outR (preCliqueInB inB) (embs.map entryOfEmbItem) link = true) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have houtEq : compileOutRules d DischargingExec.rules66.toList = outR := beq_iff_eq.mp hOutR
  have hinEq : compileInBuckets d DischargingExec.rules66.toList = inB := beq_iff_eq.mp hInB
  subst houtEq; subst hinEq
  let v := valAt d link α
  let spBox := link.map fun x => (x, x)
  have hspLen : spBox.length = d := by simp [spBox, hlen]
  have hspGet : ∀ u < d, getIv spBox u = (link.getD u 0, link.getD u 0) := by
    intro u hu
    have hu' : u < link.length := by omega
    rw [getIv_eq_getD]
    simp only [spBox, List.getD, List.getElem?_map, List.getElem?_eq_getElem hu', Option.map_some, Option.getD_some]
  have hvSp : ∀ u < d, v u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
  have hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9 := valAt_bounds hlen h59 hα59
  have hdom0 : domSat v [] := fun k => ⟨inMask_31 (hv59 k).1 (hv59 k).2, Nat.le_refl 31⟩
  have hspV : ∀ u < d, (getIv spBox u).1 ≤ v u ∧ v u ≤ (getIv spBox u).2 := by
    intro u hu; rw [hspGet u hu, hvSp u hu]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hlinkMem59 : ∀ x ∈ link, 5 ≤ x ∧ x ≤ 9 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    have hgu : link.getD u 0 = link[u] := by
      simp [List.getD, List.getElem?_eq_getElem hu]
    rw [← hgu]; exact h59 u (by omega)
  have hSecLen := compileInBuckets_length d DischargingExec.rules66.toList
  have hrep59 : ∀ n j, j < n → getIv (List.replicate n (5, 9)) j = (5, 9) := by
    intro n; induction n with
    | zero => intro _ hj; cases hj
    | succ n ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  have haiEq : initSelectClq d spBox link (preCliqueInB (compileInBuckets d DischargingExec.rules66.toList)) =
      initSelectAndClique d spBox spBox (compileInBuckets d DischargingExec.rules66.toList) :=
    initSelectClq_eq d spBox link _ hlinkMem59
  let ai0 := initSelectAndClique d spBox spBox (compileInBuckets d DischargingExec.rules66.toList)
  have hai0Len : ai0.length = d := by
    dsimp only [ai0]; rw [initSelectAndClique_length d spBox spBox _ (by omega), hspLen]
  have hmut0 : AllSecMutex v ai0 := initSelectAndClique_mutex hspV spBox _
  have hselectEq : ∀ i < d,
      evalInSec v (selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
        ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) ≤
      evalCliquesSum v (ai0.getD i []) := by
    intro i hi
    rw [hrep59 d i hi]
    have h2 : ai0.getD i [] =
        initNarrowCliquesInSec d spBox
          (buildMutexCliques (selectBuckets (getIv spBox i).1 (getIv spBox i).2
            ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], [])))) :=
      initSelectAndClique_getD d spBox spBox _ i (by omega) (by omega)
    rw [h2]
    have hnarrow := initNarrowCliquesInSec_sound hspV (buildMutexCliques (selectBuckets (getIv spBox i).1 (getIv spBox i).2
      ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))))
    rw [buildMutexCliques_eval] at hnarrow
    have hvi : 5 ≤ v i ∧ v i ≤ 9 := by rw [hvSp i hi]; exact h59 i hi
    rw [evalInSec_selectBuckets_singleton_eq v hi hvi DischargingExec.rules66.toList]
    rw [hspGet i hi, ← hvSp i hi] at hnarrow ⊢
    exact hnarrow
  have hExtractEmb : ∀ entry ∈ embs.map entryOfEmbItem, ∀ rot < d, ∀ isRev : Bool,
      evalCondIvDihV d rot isRev v entry.2 = true →
      ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
        evalCondIvDihV d rot isRev v (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
    intro entry hentryMem rot hrot isRev hev
    rw [List.mem_map] at hentryMem
    obtain ⟨e, heMem, rfl⟩ := hentryMem
    obtain ⟨eid, heid, heEq⟩ := List.getElem_of_mem heMem
    refine ⟨eid, heid, rot, hrot, isRev, ?_⟩
    have hgetE : embs.getD eid (0, [], false, [], [], []) = e := by
      simp only [List.getD, List.getElem?_eq_getElem heid, Option.getD_some]; exact heEq
    rw [hgetE]
    simpa [entryOfEmbItem] using hev
  unfold checkWordDP at hWord
  dsimp only at hWord
  by_cases hd9 : 9 ≤ d
  · have hb9 : Nat.ble 9 d = true := Nat.ble_eq.mpr hd9
    have hb6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    simp only [hb9, hb6, ite_true] at hWord
    have hfbSpec := collectForbidsLoop_sound (v := v) (by omega) hlen hvSp
      (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) []
    cases hcf : collectForbidsLoop d spBox link (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) [] with
    | none =>
      rw [hcf] at hfbSpec
      obtain ⟨entry, heMem, rot, hrot, isRev, hev⟩ := hfbSpec
      exact hExtractEmb entry heMem rot hrot isRev hev
    | some fbs =>
      rw [hcf] at hfbSpec hWord
      dsimp only at hWord
      by_cases hAnyFb : ∃ fb ∈ fbs, evalCondIv v fb = true
      · obtain ⟨fb, hfbMem, hfbTrue⟩ := hAnyFb
        rcases hfbSpec fb hfbMem with hnil | ⟨_, himp⟩
        · cases hnil
        · obtain ⟨entry, heMem, rot, hrot, isRev, hev⟩ := himp hfbTrue
          exact hExtractEmb entry heMem rot hrot isRev hev
      · exfalso
        have hNoFb : ∀ fb ∈ fbs, evalCondIv v fb = false := fun fb hfb =>
          Bool.eq_false_iff.mpr fun ht => hAnyFb ⟨fb, hfb, ht⟩
        rw [haiEq] at hWord
        have hpos := hPosLarge hd9
        let secs0 : List SecT :=
          (List.range d).map fun i =>
            mkSecT d true (cp3Nat (getNatD link ((i + d - 1) % d) 5 - 5) (getNatD link i 5 - 5)
              (getNatD link ((i + 1) % d) 5 - 5)) (ai0.getD i [])
        have hSecsOk : AllSecsOk d true v secs0 := by
          intro s hs
          rw [List.mem_map] at hs
          obtain ⟨i, hi, rfl⟩ := hs
          have hiLt : i < ai0.length := by rw [hai0Len]; exact List.mem_range.mp hi
          have hmem : ai0.getD i [] ∈ ai0 := by
            simp only [List.getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            exact List.getElem_mem hiLt
          exact (mkSecT_sound d true v _ (ai0.getD i []) (hmut0 _ hmem)).2
        have hv5 : ∀ u < d, v u = link.getD u 5 := fun u hu => by unfold v valAt; simp [hu]
        have hleLarge := evalLargeSuffix_le_evalSecsT (by omega : 0 < d) link v hv5
          ((List.range d).map fun i =>
            selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
              ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], [])))
          ai0 hmut0 hai0Len (fun i hi => by
            have hget : ((List.range d).map fun j =>
              selectBuckets (getIv (List.replicate d (5, 9)) j).1 (getIv (List.replicate d (5, 9)) j).2
                ((compileInBuckets d DischargingExec.rules66.toList).getD j ([], [], [], []))).getD i [] =
              selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
                ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], [])) := by
              unfold List.getD; rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; exact hi)]; simp
            rw [hget]; exact hselectEq i hi)
        have hLe := solvePredBB_sound hv59 d true 0 (10 * (d - 6)) 60 [] 0 [] secs0 (tagFbs d fbs)
          hdom0 (fun _ h => by cases h) hSecsOk (tagFbs_ok d v fbs hNoFb) hWord
        simp only [evalOutListT, Nat.zero_add, Nat.add_zero] at hLe
        dsimp only [v, secs0] at hleLarge hLe
        omega
  · have hb9F : Nat.ble 9 d = false := nat_ble_false hd9
    simp only [hb9F] at hWord
    have hd8 : d ≤ 8 := by omega
    have hpos := hPosSmall hd8
    rcases hino : initNarrowOut d spBox (compileOutRules d DischargingExec.rules66.toList) 0 with ⟨ao0, acc0⟩
    rw [hino, haiEq] at hWord
    dsimp only at hWord
    have hout0 := initNarrowOut_sound hspV (compileOutRules d DischargingExec.rules66.toList) 0
    rw [hino, Nat.zero_add] at hout0
    let secs0 : List SecT := ai0.map fun clqs => mkSecT d false 1 clqs
    have hSecsOk0 : AllSecsOk d false v secs0 := by
      intro s hs
      rw [List.mem_map] at hs
      obtain ⟨clqs, hclqs, rfl⟩ := hs
      exact (mkSecT_sound d false v 1 clqs (hmut0 clqs hclqs)).2
    have hleSmall : evalAllInSmall v ((List.range d).map fun i =>
        selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) ≤
        evalSecsT false v secs0 := by
      apply evalAllInSmall_le_evalSecsT d v _ ai0 (by simp [hai0Len]) hmut0
      intro j hj
      have hj' : j < d := by simp at hj; exact hj
      have hget : ((List.range d).map fun i =>
        selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))).getD j [] =
        selectBuckets (getIv (List.replicate d (5, 9)) j).1 (getIv (List.replicate d (5, 9)) j).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD j ([], [], [], [])) := by
        unfold List.getD; rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; exact hj')]; simp
      rw [hget]; exact hselectEq j hj'
    let needBonus := if Nat.beq d 5 then 10 else 0
    let threshBase := if Nat.ble 6 d then 10 * (d - 6) else 0
    have hContraBound : needBonus + evalSecsT false v secs0 ≤ threshBase + (acc0 + evalOutList v ao0) → False := by
      intro hB
      rw [hout0] at hB
      dsimp only [needBonus, threshBase, v] at hB hleSmall hpos
      by_cases hd5Eq : d = 5
      · subst hd5Eq; simp at hB hpos; omega
      · have hge6 : 6 ≤ d := by omega
        simp [nat_beq_false hd5Eq, Nat.ble_eq.mpr hge6] at hB
        omega
    cases hfp1 : Nat.ble (needBonus + sumSecUBsT secs0 0) (threshBase + acc0) with
    | true =>
      exfalso
      have h1 := evalSecsT_le_sumSecUBsT false v secs0 hSecsOk0
      have h2 := Nat.ble_eq.mp hfp1
      exact hContraBound (by omega)
    | false =>
      change (match Nat.ble (needBonus + sumSecUBsT secs0 0) (threshBase + acc0) with
        | true => true
        | false =>
          let aoT0 := tagOut d ao0
          let (ao1, secs1) := match aoT0 with | [] => (aoT0, secs0) | _ => cancelOutInT aoT0 secs0
          match Nat.ble (needBonus + sumSecUBsT secs1 0) (threshBase + acc0) with
          | true => true
          | false =>
              let linkCnts := degCountsLinkAux link 0 0 0 0 0
              match collectForbidsLoop d spBox link linkCnts (embs.map entryOfEmbItem) [] with
              | none => true
              | some fbs => solvePredBB d false needBonus threshBase 60 [] acc0 ao1 secs1 (tagFbs d fbs)) = true at hWord
      rw [hfp1] at hWord
      dsimp only at hWord
      have htag0 := tagOut_sound d v ao0
      let aoT0 := tagOut d ao0
      have hCancel1 :
          let (ao1, secs1) := match aoT0 with | [] => (aoT0, secs0) | _ => cancelOutInT aoT0 secs0
          AllOutMaskOk d ao1 ∧
          AllSecsOk d false v secs1 ∧
          evalSecsT false v secs1 + evalOutListT v aoT0 = evalSecsT false v secs0 + evalOutListT v ao1 := by
        cases haoT : aoT0 with
        | nil => exact ⟨(fun _ h => by cases h), hSecsOk0, rfl⟩
        | cons r0 rs0 =>
          have hok' : AllOutMaskOk d (r0 :: rs0) := haoT ▸ htag0.2
          exact cancelOutInT_sound v (r0 :: rs0) secs0 hok' hSecsOk0
      rcases hc1 : (match aoT0 with | [] => (aoT0, secs0) | _ => cancelOutInT aoT0 secs0) with ⟨ao1, secs1⟩
      rw [hc1] at hCancel1 hWord
      have hCancel1_3 := hCancel1.2.2
      dsimp only [aoT0] at hCancel1_3 hWord
      rw [htag0.1] at hCancel1_3
      cases hfp2 : Nat.ble (needBonus + sumSecUBsT secs1 0) (threshBase + acc0) with
      | true =>
        exfalso
        have h1 := evalSecsT_le_sumSecUBsT false v secs1 hCancel1.2.1
        have h2 := Nat.ble_eq.mp hfp2
        exact hContraBound (by omega)
      | false =>
        rw [hfp2] at hWord
        dsimp only at hWord
        have hfbSpec := collectForbidsLoop_sound (v := v) (by omega) hlen hvSp
          (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) []
        cases hcf : collectForbidsLoop d spBox link (degCountsLinkAux link 0 0 0 0 0) (embs.map entryOfEmbItem) [] with
        | none =>
          rw [hcf] at hfbSpec
          obtain ⟨entry, heMem, rot, hrot, isRev, hev⟩ := hfbSpec
          exact hExtractEmb entry heMem rot hrot isRev hev
        | some fbs =>
          rw [hcf] at hfbSpec hWord
          by_cases hAnyFb : ∃ fb ∈ fbs, evalCondIv v fb = true
          · obtain ⟨fb, hfbMem, hfbTrue⟩ := hAnyFb
            rcases hfbSpec fb hfbMem with hnil | ⟨_, himp⟩
            · cases hnil
            · obtain ⟨entry, heMem, rot, hrot, isRev, hev⟩ := himp hfbTrue
              exact hExtractEmb entry heMem rot hrot isRev hev
          · exfalso
            have hNoFb : ∀ fb ∈ fbs, evalCondIv v fb = false := fun fb hfb =>
              Bool.eq_false_iff.mpr fun ht => hAnyFb ⟨fb, hfb, ht⟩
            have hLe := solvePredBB_sound hv59 d false needBonus threshBase 60 [] acc0 ao1 secs1 (tagFbs d fbs)
              hdom0 hCancel1.1 hCancel1.2.1 (tagFbs_ok d v fbs hNoFb) hWord
            exact hContraBound (by omega)

/-! ### Pure-Kernel 3-Gram Sector Ceilings for `d = 7` (`cp3Deg7`) and `d = 8` (`cp3Nat`) -/

private def insertVarCap (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if Nat.beq x y then y :: ys else y :: insertVarCap x ys

private def collectVarsCondsCap : List CondIv → List Nat → List Nat
  | [], acc => acc
  | (k, _, _) :: rest, acc => collectVarsCondsCap rest (insertVarCap k acc)

private def collectVarsInRulesCap : List InRule → List Nat → List Nat
  | [], acc => acc
  | (_, brs) :: rest, acc =>
      collectVarsInRulesCap rest (brs.foldl (fun a cs => collectVarsCondsCap cs a) acc)

private def narrowCondsVal (x val : Nat) : List CondIv → Option (List CondIv)
  | [] => some []
  | (k, lo, hi) :: rest =>
      if Nat.beq k x then
        if Nat.ble lo val && Nat.ble val hi then narrowCondsVal x val rest else none
      else
        match narrowCondsVal x val rest with
        | none => none
        | some r => some ((k, lo, hi) :: r)

private def narrowBrsVal (x val : Nat) : List (List CondIv) → List (List CondIv) → Option (List (List CondIv))
  | [], acc => some acc
  | cs :: rest, acc =>
      match narrowCondsVal x val cs with
      | none => narrowBrsVal x val rest acc
      | some [] => none
      | some r => narrowBrsVal x val rest (r :: acc)

private def narrowInRulesVal (x val : Nat) : List InRule → Nat → List InRule × Nat
  | [], acc => ([], acc)
  | (w, brs) :: rest, acc =>
      match brs with
      | [[]] => narrowInRulesVal x val rest (acc + w)
      | _ =>
          match narrowBrsVal x val brs [] with
          | none => narrowInRulesVal x val rest (acc + w)
          | some [] => narrowInRulesVal x val rest acc
          | some nbrs =>
              let p := narrowInRulesVal x val rest acc
              ((w, nbrs) :: p.1, p.2)

private def sumInWCap : List InRule → Nat → Nat
  | [], acc => acc
  | (w, _) :: rest, acc => sumInWCap rest (acc + w)

private def exceedsInCap (cap : Nat) : Nat → List InRule → List Nat → Bool
  | forced, rs, [] => !Nat.ble (forced + sumInWCap rs 0) cap
  | forced, rs, x :: rest =>
      if Nat.ble (forced + sumInWCap rs 0) cap then false
      else
        let chk (v : Nat) : Bool :=
          let (rs', f') := narrowInRulesVal x v rs forced
          exceedsInCap cap f' rs' rest
        chk 5 || chk 6 || chk 7 || chk 8 || chk 9

private def checkSecCap (d i : Nat) (capFn : Nat → Nat → Nat → Nat) (bkt : SecBuckets) : Bool :=
  let im1 := (i + d - 1) % d
  let ip1 := (i + 1) % d
  let (r5, r6, r7, r8) := bkt
  let checkC (c : Nat) (rs : List InRule) : Bool :=
    [0, 1, 2, 3, 4].all fun b =>
    [0, 1, 2, 3, 4].all fun dd =>
      let (rs1, f1) := narrowInRulesVal i (c + 5) rs 0
      let (rs2, f2) := narrowInRulesVal im1 (b + 5) rs1 f1
      let (rs3, f3) := narrowInRulesVal ip1 (dd + 5) rs2 f2
      !exceedsInCap (capFn b c dd) f3 rs3 (collectVarsInRulesCap rs3 [])
  checkC 0 r5 && checkC 1 r6 && checkC 2 r7 && checkC 3 r8

private def checkAllSecsCap (d : Nat) (capFn : Nat → Nat → Nat → Nat) : Bool :=
  let inB := compileInBuckets d DischargingExec.rules66.toList
  (List.range d).all fun i => checkSecCap d i capFn (inB.getD i ([], [], [], []))

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem ok_deg7_cap : checkAllSecsCap 7 cp3Deg7 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem ok_deg8_cap : checkAllSecsCap 8 cp3Nat = true := by decide +kernel

private theorem narrowCondsVal_sound (v : Nat → Nat) (x : Nat) :
    ∀ (cs : List CondIv),
      match narrowCondsVal x (v x) cs with
      | none => evalCondIv v cs = false
      | some r => evalCondIv v r = evalCondIv v cs
  | [] => rfl
  | (k, lo, hi) :: rest => by
      unfold narrowCondsVal
      by_cases hkx : k = x
      · subst hkx
        simp only [Nat.beq_refl, ite_true]
        by_cases hc : (Nat.ble lo (v k) && Nat.ble (v k) hi) = true
        · simp only [hc, ite_true, evalCondIv]
          exact narrowCondsVal_sound v k rest
        · have hf : (Nat.ble lo (v k) && Nat.ble (v k) hi) = false := Bool.eq_false_iff.mpr hc
          simp [hf, evalCondIv]
      · simp only [nat_beq_false hkx, Bool.false_eq_true, ite_false]
        have ih := narrowCondsVal_sound v x rest
        cases hn : narrowCondsVal x (v x) rest with
        | none =>
          rw [hn] at ih
          dsimp only
          unfold evalCondIv
          cases (Nat.ble lo (v k) && Nat.ble (v k) hi) <;> simp [ih]
        | some r =>
          rw [hn] at ih
          dsimp only
          unfold evalCondIv
          cases (Nat.ble lo (v k) && Nat.ble (v k) hi) <;> simp [ih]

private theorem narrowBrsVal_sound (v : Nat → Nat) (x : Nat) :
    ∀ (brs acc : List (List CondIv)),
      match narrowBrsVal x (v x) brs acc with
      | none => evalBrs v brs = true
      | some r => evalBrs v r = (evalBrs v brs || evalBrs v acc)
  | [], acc => by simp [narrowBrsVal, evalBrs]
  | cs :: rest, acc => by
      unfold narrowBrsVal
      have hc := narrowCondsVal_sound v x cs
      cases hn : narrowCondsVal x (v x) cs with
      | none =>
        rw [hn] at hc
        dsimp only
        have ih := narrowBrsVal_sound v x rest acc
        cases hrest : narrowBrsVal x (v x) rest acc with
        | none => rw [hrest] at ih; dsimp only at ih ⊢; simp [evalBrs, hc, ih]
        | some r => rw [hrest] at ih; dsimp only at ih ⊢; simp [evalBrs, hc, ih]
      | some r =>
        rw [hn] at hc
        cases r with
        | nil =>
          dsimp only
          simp only [evalCondIv] at hc
          simp [evalBrs, hc.symm]
        | cons c1 cs1 =>
          dsimp only
          have ih := narrowBrsVal_sound v x rest ((c1 :: cs1) :: acc)
          cases hrest : narrowBrsVal x (v x) rest ((c1 :: cs1) :: acc) with
          | none =>
            rw [hrest] at ih
            dsimp only at ih ⊢
            simp [evalBrs, ih]
          | some r' =>
            rw [hrest] at ih
            dsimp only at ih ⊢
            simp only [evalBrs] at ih ⊢
            rw [ih, hc]
            cases evalCondIv v cs <;> cases evalBrs v rest <;> cases evalBrs v acc <;> rfl

private theorem narrowInRulesVal_sound (v : Nat → Nat) (x : Nat) :
    ∀ (rs : List InRule) (acc : Nat),
      let p := narrowInRulesVal x (v x) rs acc
      acc + evalInSec v rs = p.2 + evalInSec v p.1
  | [], acc => by simp [narrowInRulesVal, evalInSec]
  | (w, brs) :: rest, acc => by
      have ih1 := narrowInRulesVal_sound v x rest (acc + w)
      have ih0 := narrowInRulesVal_sound v x rest acc
      dsimp only at ih1 ih0 ⊢
      have hgen : brs ≠ [[]] →
          acc + ((if evalBrs v brs = true then w else 0) + evalInSec v rest) =
            (match narrowBrsVal x (v x) brs [] with
             | none => narrowInRulesVal x (v x) rest (acc + w)
             | some [] => narrowInRulesVal x (v x) rest acc
             | some nbrs =>
                 let p := narrowInRulesVal x (v x) rest acc
                 ((w, nbrs) :: p.1, p.2)).2 +
            evalInSec v
              (match narrowBrsVal x (v x) brs [] with
               | none => narrowInRulesVal x (v x) rest (acc + w)
               | some [] => narrowInRulesVal x (v x) rest acc
               | some nbrs =>
                   let p := narrowInRulesVal x (v x) rest acc
                   ((w, nbrs) :: p.1, p.2)).1 := by
        intro _
        have hb := narrowBrsVal_sound v x brs []
        cases hn : narrowBrsVal x (v x) brs [] with
        | none =>
          rw [hn] at hb
          simp only [hb, ite_true]
          omega
        | some r =>
          rw [hn] at hb
          simp only [evalBrs, Bool.or_false] at hb
          cases r with
          | nil =>
            simp only [evalBrs] at hb
            simp only [hb.symm, Bool.false_eq_true, ite_false, Nat.zero_add]
            exact ih0
          | cons r0 rs0 =>
            simp only [evalInSec, hb.symm]
            omega
      unfold narrowInRulesVal
      cases brs with
      | nil => exact hgen (by decide)
      | cons b0 bs0 =>
        cases b0 with
        | nil =>
          cases bs0 with
          | nil =>
            simp only [evalInSec, evalBrs, evalCondIv, ite_true]
            omega
          | cons b1 bs1 =>
            exact hgen (by intro h; cases h)
        | cons c0 cs0 =>
          exact hgen (by intro h; cases h)

private theorem sumInWCap_add : ∀ (rs : List InRule) (acc : Nat),
    sumInWCap rs acc = acc + sumInWCap rs 0
  | [], acc => by simp [sumInWCap]
  | (w, _) :: rest, acc => by
      simp only [sumInWCap, Nat.zero_add]
      rw [sumInWCap_add rest (acc + w), sumInWCap_add rest w]
      omega

private theorem evalInSec_le_sumInWCap (v : Nat → Nat) :
    ∀ (rs : List InRule), evalInSec v rs ≤ sumInWCap rs 0
  | [] => Nat.le_refl 0
  | (w, brs) :: rest => by
      simp only [evalInSec, sumInWCap, Nat.zero_add]
      rw [sumInWCap_add rest w]
      have ih := evalInSec_le_sumInWCap v rest
      split <;> omega

private theorem exceedsInCap_sound {v : Nat → Nat} (hv59 : ∀ x, 5 ≤ v x ∧ v x ≤ 9) (cap : Nat) :
    ∀ (xs : List Nat) (forced : Nat) (rs : List InRule),
      exceedsInCap cap forced rs xs = false → forced + evalInSec v rs ≤ cap
  | [], forced, rs, h => by
      unfold exceedsInCap at h
      have hble : Nat.ble (forced + sumInWCap rs 0) cap = true := by
        cases hb : Nat.ble (forced + sumInWCap rs 0) cap <;> simp [hb] at h ⊢
      have hle := Nat.ble_eq.mp hble
      have h2 := evalInSec_le_sumInWCap v rs
      omega
  | x :: rest, forced, rs, h => by
      unfold exceedsInCap at h
      by_cases hle : Nat.ble (forced + sumInWCap rs 0) cap = true
      · have h1 := Nat.ble_eq.mp hle
        have h2 := evalInSec_le_sumInWCap v rs
        omega
      · have hlef : Nat.ble (forced + sumInWCap rs 0) cap = false := Bool.eq_false_iff.mpr hle
        simp only [hlef, Bool.false_eq_true, ite_false, Bool.or_eq_false_iff] at h
        have hvx := hv59 x
        have hvxOk : exceedsInCap cap (narrowInRulesVal x (v x) rs forced).2
            (narrowInRulesVal x (v x) rs forced).1 rest = false := by
          rcases (show v x = 5 ∨ v x = 6 ∨ v x = 7 ∨ v x = 8 ∨ v x = 9 by omega) with h5 | h6 | h7 | h8 | h9
          · rw [h5]; exact h.1.1.1.1
          · rw [h6]; exact h.1.1.1.2
          · rw [h7]; exact h.1.1.2
          · rw [h8]; exact h.1.2
          · rw [h9]; exact h.2
        have ih := exceedsInCap_sound hv59 cap rest _ _ hvxOk
        have heq := narrowInRulesVal_sound v x rs forced
        omega

private theorem evalInSec_le_cp3_of_checkAllSecsCap {d : Nat} (hd : 0 < d)
    (capFn : Nat → Nat → Nat → Nat) (hok : checkAllSecsCap d capFn = true)
    {v : Nat → Nat} (hv59 : ∀ x, 5 ≤ v x ∧ v x ≤ 9) {i : Nat} (hi : i < d) :
    evalInSec v (selectBuckets (v i) (v i) ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) ≤
      capFn (v ((i + d - 1) % d) - 5) (v i - 5) (v ((i + 1) % d) - 5) := by
  unfold checkAllSecsCap at hok
  rw [List.all_eq_true] at hok
  have hsec := hok i (List.mem_range.mpr hi)
  unfold checkSecCap at hsec
  rcases hbkt : ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], [])) with ⟨r5, r6, r7, r8⟩
  rw [hbkt] at hsec
  simp only [Bool.and_eq_true] at hsec
  have hvi := hv59 i
  have hvb := hv59 ((i + d - 1) % d)
  have hvd := hv59 ((i + 1) % d)
  have hbMem : v ((i + d - 1) % d) - 5 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hdMem : v ((i + 1) % d) - 5 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hrun : ∀ (c : Nat) (rs : List InRule), v i = c + 5 →
      ([0, 1, 2, 3, 4].all fun b => [0, 1, 2, 3, 4].all fun dd =>
        let (rs1, f1) := narrowInRulesVal i (c + 5) rs 0
        let (rs2, f2) := narrowInRulesVal ((i + d - 1) % d) (b + 5) rs1 f1
        let (rs3, f3) := narrowInRulesVal ((i + 1) % d) (dd + 5) rs2 f2
        !exceedsInCap (capFn b c dd) f3 rs3 (collectVarsInRulesCap rs3 [])) = true →
      evalInSec v rs ≤ capFn (v ((i + d - 1) % d) - 5) (v i - 5) (v ((i + 1) % d) - 5) := by
    intro c rs hvc hall
    rw [List.all_eq_true] at hall
    have h1 := List.all_eq_true.mp (hall _ hbMem) _ hdMem
    dsimp only at h1
    let p1 := narrowInRulesVal i (c + 5) rs 0
    let p2 := narrowInRulesVal ((i + d - 1) % d) (v ((i + d - 1) % d) - 5 + 5) p1.1 p1.2
    let p3 := narrowInRulesVal ((i + 1) % d) (v ((i + 1) % d) - 5 + 5) p2.1 p2.2
    have hnot : exceedsInCap (capFn (v ((i + d - 1) % d) - 5) c (v ((i + 1) % d) - 5))
        p3.2 p3.1 (collectVarsInRulesCap p3.1 []) = false := by
      simpa [p1, p2, p3] using h1
    have hbd := exceedsInCap_sound hv59 _ _ _ _ hnot
    have he1 := narrowInRulesVal_sound v i rs 0
    have he2 := narrowInRulesVal_sound v ((i + d - 1) % d) p1.1 p1.2
    have he3 := narrowInRulesVal_sound v ((i + 1) % d) p2.1 p2.2
    have hp1 : narrowInRulesVal i (v i) rs 0 = p1 := by simp [p1, hvc]
    have hp2 : narrowInRulesVal ((i + d - 1) % d) (v ((i + d - 1) % d)) p1.1 p1.2 = p2 := by
      have : v ((i + d - 1) % d) - 5 + 5 = v ((i + d - 1) % d) := by omega
      simp [p2, this]
    have hp3 : narrowInRulesVal ((i + 1) % d) (v ((i + 1) % d)) p2.1 p2.2 = p3 := by
      have : v ((i + 1) % d) - 5 + 5 = v ((i + 1) % d) := by omega
      simp [p3, this]
    rw [hp1] at he1
    rw [hp2] at he2
    rw [hp3] at he3
    have hcEq : v i - 5 = c := by omega
    rw [hcEq]
    omega
  rcases (show v i = 5 ∨ v i = 6 ∨ v i = 7 ∨ v i = 8 ∨ v i = 9 by omega) with h5 | h6 | h7 | h8 | h9
  · rw [h5]; simpa [selectBuckets, h5] using hrun 0 r5 h5 hsec.1.1.1
  · rw [h6]; simpa [selectBuckets, h6] using hrun 1 r6 h6 hsec.1.1.2
  · rw [h7]; simpa [selectBuckets, h7] using hrun 2 r7 h7 hsec.1.2
  · rw [h8]; simpa [selectBuckets, h8] using hrun 3 r8 h8 hsec.2
  · rw [h9]; simp [selectBuckets, evalInSec]

private theorem evalAllInSmall_map_le_cp3PrefixSum {d : Nat}
    (link : List Nat) (v : Nat → Nat) (f : Nat → List InRule)
    (hpt : ∀ i < d, evalInSec v (f i) ≤ cp3Term d link i) :
    evalAllInSmall v ((List.range d).map f) ≤ cp3PrefixSum d link d := by
  have hgen : ∀ n ≤ d, evalAllInSmall v ((List.range n).map f) ≤ cp3PrefixSum d link n := by
    intro n
    induction n with
    | zero => intro _; simp [evalAllInSmall, cp3PrefixSum]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton]
      have happ : ∀ (xs ys : List (List InRule)),
          evalAllInSmall v (xs ++ ys) = evalAllInSmall v xs + evalAllInSmall v ys := by
        intro xs ys; induction xs with
        | nil => simp [evalAllInSmall]
        | cons x xs ihx => simp [evalAllInSmall, ihx]; omega
      rw [happ, evalAllInSmall, evalAllInSmall, Nat.add_zero, cp3PrefixSum]
      have ih' := ih (by omega)
      have hk' := hpt k (by omega)
      omega
  exact hgen d (Nat.le_refl d)

/-- **Master Pure-Kernel Circular FST DP Extraction Theorem**:
Given `checkDegDP d outR inB embs = true` (proved via `by decide +kernel`, with ZERO `B2Node` trees
and ZERO gauges across all `5 ≤ d ≤ 14`!), every canonical positive-charge `(link, α)` satisfies
one of the `embs` patterns at some dihedral orientation `(rot, isRev)`. -/
theorem h9_circularDP_extract {d : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (outR : List OutRule) (inB : List SecBuckets) (embs : List EmbWildItem)
    (hOutR : (compileOutRules d DischargingExec.rules66.toList == outR) = true)
    (hInB : (compileInBuckets d DischargingExec.rules66.toList == inB) = true)
    (hDP : checkDegDP d outR inB embs = true)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    {α : Nat → Nat} (hα59 : ∀ x, 5 ≤ α x ∧ α x ≤ 9)
    (hPosSmall : d ≤ 8 → 0 < 10 * (6 - (d : Int)) +
      (evalAllInSmall (valAt d link α) ((List.range d).map fun i =>
        selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) : Int) -
      (evalOutList (valAt d link α) (compileOutRules d DischargingExec.rules66.toList) : Int))
    (hPosLarge : 9 ≤ d → 0 < 10 * (6 - (d : Int)) +
      (evalLargeSuffix d (valAt d link α) ((List.range d).map fun i =>
        selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) d 0 : Int)) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have hcp : 7 ≤ d → (if Nat.ble 6 d then 10 * (d - 6) else 0) < cp3PrefixSum d link d := by
    intro hd7
    have hb6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    simp only [hb6, ite_true]
    by_cases hd9 : 9 ≤ d
    · have hpos := hPosLarge hd9
      have hle : evalLargeSuffix d (valAt d link α) ((List.range d).map fun i =>
          selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
            ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) d 0 ≤
          cp3PrefixSum d link d := by
        have hgen : ∀ rem, rem ≤ d →
            evalLargeSuffix d (valAt d link α) ((List.range d).map fun i =>
              selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
                ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) rem (d - rem) ≤
            cp3PrefixSum d link d - cp3PrefixSum d link (d - rem) := by
          intro rem
          induction rem with
          | zero => intro _; simp [evalLargeSuffix]
          | succ r ih =>
            intro hr
            unfold evalLargeSuffix
            have ih' := ih (by omega)
            rw [show d - (r + 1) + 1 = d - r by omega]
            let j := d - (r + 1)
            have hterm : min (evalInSec (valAt d link α)
                (((List.range d).map fun i =>
                  selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
                    ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))).getD j []))
                (cp3Nat (valAt d link α ((j + d - 1) % d) - 5) (valAt d link α j - 5)
                  (valAt d link α ((j + 1) % d) - 5)) ≤ cp3Term d link j := by
              have h1 : valAt d link α ((j + d - 1) % d) = link.getD ((j + d - 1) % d) 5 := by
                unfold valAt; simp [Nat.mod_lt _ (by omega : 0 < d)]
              have h2 : valAt d link α j = link.getD j 5 := by unfold valAt; simp [show j < d by omega]
              have h3 : valAt d link α ((j + 1) % d) = link.getD ((j + 1) % d) 5 := by
                unfold valAt; simp [Nat.mod_lt _ (by omega : 0 < d)]
              have hne7 : Nat.beq d 7 = false := nat_beq_false (by omega)
              rw [h1, h2, h3]; unfold cp3Term cp3ForDeg; simp only [hne7, Bool.false_eq_true, ite_false]
              exact Nat.min_le_right _ _
            have hmono : ∀ a b, a ≤ b → cp3PrefixSum d link a ≤ cp3PrefixSum d link b := by
              intro a b hab; induction hab with | refl => exact Nat.le_refl _ | step _ i => simp only [cp3PrefixSum]; omega
            have hle1 := hmono (j + 1) d (by omega)
            rw [cp3PrefixSum] at hle1
            have hsub : cp3PrefixSum d link (d - r) = cp3PrefixSum d link j + cp3Term d link j := by
              rw [show d - r = j + 1 by omega, cp3PrefixSum]
            rw [hsub] at ih'
            have harg : (j + 1) % d = (d - r) % d := by congr 1; omega
            rw [harg] at hterm
            dsimp only [j] at hterm ih' hle1
            omega
        have h0 := hgen d (Nat.le_refl d)
        simp only [Nat.sub_self, cp3PrefixSum, Nat.sub_zero] at h0
        exact h0
      omega
    · have hd8 : d ≤ 8 := by omega
      have hpos := hPosSmall hd8
      have hvSp : ∀ u < d, valAt d link α u = link.getD u 5 := fun u hu => by unfold valAt; simp [hu]
      have hv59 : ∀ x, 5 ≤ valAt d link α x ∧ valAt d link α x ≤ 9 := by
        intro x; unfold valAt
        by_cases hx : x < d
        · simp only [hx, ite_true]
          have hx' : x < link.length := by omega
          have hget : link.getD x 5 = link.getD x 0 := by simp [List.getD, List.getElem?_eq_getElem hx']
          rw [hget]; exact h59 x hx
        · simp only [hx, ite_false]
          split
          · exact hα59 _
          · split
            · exact hα59 _
            · omega
      have hrep59 : ∀ n j, j < n → getIv (List.replicate n (5, 9)) j = (5, 9) := by
        intro n; induction n with
        | zero => intro _ hj; cases hj
        | succ n ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
      have hleSmall : evalAllInSmall (valAt d link α) ((List.range d).map fun i =>
          selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
            ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) ≤
          cp3PrefixSum d link d := by
        apply evalAllInSmall_map_le_cp3PrefixSum link (valAt d link α)
        intro i hi
        rw [hrep59 d i hi]
        rw [evalInSec_selectBuckets_singleton_eq (valAt d link α) hi (hv59 i) DischargingExec.rules66.toList]
        rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl
        · have hbd := evalInSec_le_cp3_of_checkAllSecsCap (by omega) cp3Deg7 ok_deg7_cap hv59 hi
          unfold cp3Term cp3ForDeg
          simp only [Nat.beq_refl, ite_true]
          rw [hvSp ((i + 7 - 1) % 7) (Nat.mod_lt _ (by omega)),
              hvSp ((i + 1) % 7) (Nat.mod_lt _ (by omega))] at hbd
          rw [hvSp i hi] at hbd ⊢
          exact hbd
        · have hbd := evalInSec_le_cp3_of_checkAllSecsCap (by omega) cp3Nat ok_deg8_cap hv59 hi
          unfold cp3Term cp3ForDeg
          simp only [show Nat.beq 8 7 = false from rfl, Bool.false_eq_true, ite_false]
          rw [hvSp ((i + 8 - 1) % 8) (Nat.mod_lt _ (by omega)),
              hvSp ((i + 1) % 8) (Nat.mod_lt _ (by omega))] at hbd
          rw [hvSp i hi] at hbd ⊢
          exact hbd
      omega
  have hWord : checkWordDP d outR (preCliqueInB inB) (embs.map entryOfEmbItem) link = true := by
    unfold checkDegDP at hDP
    have h0 := enumDegDPAux_sound (outR := outR) (inBClq := preCliqueInB inB) (embEntries := embs.map entryOfEmbItem)
      (by omega : 2 ≤ d) hlen h59 hcan hcp d (Nat.le_refl d)
    simp only [Nat.sub_self, List.take_zero, cp3MidSum, ite_self] at h0
    exact h0 hDP
  exact checkWordDP_sound hd5 hd14 outR inB embs hOutR hInB hlen h59 hα59 hPosSmall hPosLarge hWord

end H9CircularDP

