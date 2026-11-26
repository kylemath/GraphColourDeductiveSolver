import H9CircularDP
import DampedB2Soundness

/-!
# H9CircularDPSoundness: Complete Deductive Soundness of `H9CircularDP`

Connects the pure-kernel witness-free Circular FST DP verifier (`H9CircularDP.checkDegDP`)
100% deductively to `DampedB2Core.evalCondIvDihV`, closing `d = 5` and all large degrees
`d = 10, 11, 12, 13, 14` with **zero `B2Node` trees** and **zero gauge checkpoints**.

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
      · simp only [hkd, ite_true] at h
        have hkl : k < d := Nat.blt_eq.mp hkd
        have htk : dihIdxFast d rot isRev k < d := dihIdxFast_lt hd hrot isRev hkl
        by_cases hok : (Nat.ble clo (getNatD link (dihIdxFast d rot isRev k) 0) &&
            Nat.ble (getNatD link (dihIdxFast d rot isRev k) 0) chi) = true
        · simp only [hok, ite_true] at h
          obtain ⟨hge, hrec⟩ := instantiateEmbDih_sound hd hrot hlen hvSp rest b2 h
          refine ⟨hge, fun hev => ?_⟩
          unfold evalCondIvDihV dihB2CoordV
          simp only [hkd, ite_true]
          rw [hvSp _ htk, ← hgetNat _ htk, hok]
          simp only [ite_true]
          exact hrec hev
        · have hf : (Nat.ble clo (getNatD link (dihIdxFast d rot isRev k) 0) &&
              Nat.ble (getNatD link (dihIdxFast d rot isRev k) 0) chi) = false :=
            Bool.eq_false_iff.mpr hok
          simp [hf] at h
      · have hkdf : Nat.blt k d = false := Bool.eq_false_iff.mpr hkd
        simp only [hkdf, Bool.false_eq_true, ite_false] at h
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
      by_cases heq : (fb == y) = true
      · simp only [heq, ite_true] at h
        exact Or.inr h
      · have hf : (fb == y) = false := Bool.eq_false_iff.mpr heq
        simp only [hf, Bool.false_eq_true, ite_false, List.mem_cons] at h
        rcases h with rfl | hrest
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
    (hd : 0 < d) (hlen : link.length = d) (hvSp : ∀ k < d, v k = link.getD k 0) :
    ∀ (reqsList acc : List (List CondIv)),
      match collectForbidsLoop d (link.map fun x => (x, x)) link reqsList acc with
      | none => ∃ reqs ∈ reqsList, ∃ rot < d, ∃ isRev : Bool, evalCondIvDihV d rot isRev v reqs = true
      | some fbs =>
          ∀ fb ∈ fbs, fb ∈ acc ∨
            ((∀ c ∈ fb, d ≤ c.1) ∧
             (evalCondIv v fb = true →
               ∃ reqs ∈ reqsList, ∃ rot < d, ∃ isRev : Bool, evalCondIvDihV d rot isRev v reqs = true))
  | [], acc => fun _ h => Or.inl h
  | reqs :: rest, acc => by
      unfold collectForbidsLoop
      have h1 := collectForbidsAtRot_sound hd hlen hvSp reqs d acc (Nat.le_refl d)
      cases hr : collectForbidsAtRot d (link.map fun x => (x, x)) link reqs d acc with
      | none =>
        simp only [hr] at h1 ⊢
        obtain ⟨rot, hrot, isRev, hev⟩ := h1
        exact ⟨reqs, List.mem_cons_self, rot, hrot, isRev, hev⟩
      | some acc' =>
        simp only [hr] at h1 ⊢
        have ih := collectForbidsLoop_sound hd hlen hvSp rest acc'
        cases hrec : collectForbidsLoop d (link.map fun x => (x, x)) link rest acc' with
        | none =>
          simp only [hrec] at ih ⊢
          obtain ⟨r, hrMem, rot, hrot, isRev, hev⟩ := ih
          exact ⟨r, List.mem_cons_of_mem _ hrMem, rot, hrot, isRev, hev⟩
        | some fbs =>
          simp only [hrec] at ih ⊢
          intro fb hfb
          rcases ih fb hfb with hacc' | ⟨hge, himp⟩
          · rcases h1 fb hacc' with hacc | ⟨hge1, himp1⟩
            · exact Or.inl hacc
            · right
              refine ⟨hge1, fun hev => ?_⟩
              obtain ⟨rot, hrot, isRev, hevD⟩ := himp1 hev
              exact ⟨reqs, List.mem_cons_self, rot, hrot, isRev, hevD⟩
          · right
            refine ⟨hge, fun hev => ?_⟩
            obtain ⟨r, hrMem, rot, hrot, isRev, hevD⟩ := himp hev
            exact ⟨r, List.mem_cons_of_mem _ hrMem, rot, hrot, isRev, hevD⟩

theorem evalInSec_append (v : Nat → Nat) :
    ∀ (a b : List InRule), evalInSec v (a ++ b) = evalInSec v a + evalInSec v b
  | [], _ => by simp [evalInSec]
  | (w, brs) :: rest, b => by
      simp only [List.cons_append, evalInSec, evalInSec_append v rest b]
      omega

theorem sumInW_add : ∀ (rs : List InRule) (acc : Nat), sumInW rs acc = acc + sumInW rs 0
  | [], acc => by simp [sumInW]
  | (w, _) :: rest, acc => by
      simp only [sumInW, Nat.zero_add]
      rw [sumInW_add rest (acc + w), sumInW_add rest w]
      omega

theorem evalInSec_le_sumInW (v : Nat → Nat) :
    ∀ rs : List InRule, evalInSec v rs ≤ sumInW rs 0
  | [] => Nat.le_refl 0
  | (w, brs) :: rest => by
      have ih := evalInSec_le_sumInW v rest
      simp only [evalInSec, sumInW, Nat.zero_add]
      rw [sumInW_add rest w]
      cases evalBrs v brs <;> simp <;> omega

theorem initSelectSimple_length (d : Nat) (spFull : List Iv) :
    ∀ (vs : List Nat) (bs : List SecBuckets),
      vs.length = bs.length → (initSelectSimple d spFull vs bs).length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: vs, _ :: bs, h => by
      simp only [initSelectSimple, List.length_cons]
      exact congrArg Nat.succ (initSelectSimple_length d spFull vs bs (Nat.succ.inj h))

theorem initSelectSimple_getD (d : Nat) (spFull : List Iv) :
    ∀ (vs : List Nat) (bs : List SecBuckets) (i : Nat),
      i < vs.length → i < bs.length →
      (initSelectSimple d spFull vs bs).getD i [] =
        initNarrowInSec d spFull (selectBuckets (vs.getD i 0) (vs.getD i 0) (bs.getD i ([], [], [], [])))
  | [], _, _, hi, _ => by cases hi
  | _, [], _, _, hb => by cases hb
  | v :: vs, b :: bs, 0, _, _ => rfl
  | v :: vs, b :: bs, i + 1, hi, hb =>
      initSelectSimple_getD d spFull vs bs i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hb)


/-! ## 3. Online Predicate-Narrowing B&B + Unit Propagation Soundness (`solvePredBB_sound`) -/

private theorem bool_and_nat_ble_iff (a b c : Nat) :
    (Nat.ble a b && Nat.ble b c) = true ↔ a ≤ b ∧ b ≤ c := by
  simp only [Bool.and_eq_true, Nat.ble_eq]

private theorem bool_and_nat_ble_false_iff (a b c : Nat) :
    (Nat.ble a b && Nat.ble b c) = false ↔ ¬ (a ≤ b ∧ b ≤ c) := by
  rw [Bool.eq_false_iff]
  exact ⟨fun h hc => h ((bool_and_nat_ble_iff a b c).mpr hc),
         fun h hc => h ((bool_and_nat_ble_iff a b c).mp hc)⟩

theorem narrowCondsPred_sound (v : Nat → Nat) (x lo hi : Nat) (pos : Bool)
    (hP : (Nat.ble lo (v x) && Nat.ble (v x) hi) = pos) :
    ∀ cs : List CondIv,
      match narrowCondsPred x lo hi pos cs with
      | none => evalCondIv v cs = false
      | some r => evalCondIv v r = evalCondIv v cs
  | [] => rfl
  | (k, clo, chi) :: rest => by
      have ih := narrowCondsPred_sound v x lo hi pos hP rest
      unfold narrowCondsPred
      by_cases hkx : Nat.beq k x = true
      · have hkxEq : k = x := Nat.eq_of_beq_eq_true hkx
        subst hkxEq
        simp only [Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ite_false]
        cases pos with
        | true =>
          simp only [ite_true]
          have hlo : lo ≤ v k ∧ v k ≤ hi := (bool_and_nat_ble_iff lo (v k) hi).mp hP
          by_cases hdisj : (Nat.blt hi clo || Nat.blt chi lo) = true
          · simp only [hdisj, ite_true, evalCondIv]
            have hdisjP : hi < clo ∨ chi < lo := by
              simp only [Bool.or_eq_true, Nat.blt_eq] at hdisj; exact hdisj
            have hf : (Nat.ble clo (v k) && Nat.ble (v k) chi) = false :=
              (bool_and_nat_ble_false_iff clo (v k) chi).mpr (by omega)
            simp [hf]
          · simp only [Bool.eq_false_iff.mpr hdisj, Bool.false_eq_true, ite_false]
            by_cases hcov : (Nat.ble clo lo && Nat.ble hi chi) = true
            · simp only [hcov, ite_true]
              have hcovP : clo ≤ lo ∧ hi ≤ chi := by
                simp only [Bool.and_eq_true, Nat.ble_eq] at hcov; exact hcov
              have ht : (Nat.ble clo (v k) && Nat.ble (v k) chi) = true :=
                (bool_and_nat_ble_iff clo (v k) chi).mpr (by omega)
              cases hr : narrowCondsPred k lo hi true rest with
              | none =>
                rw [hr] at ih
                simp only [evalCondIv, ht, ite_true]; exact ih
              | some r =>
                rw [hr] at ih
                simp only [evalCondIv, ht, ite_true]; exact ih
            · simp only [Bool.eq_false_iff.mpr hcov, Bool.false_eq_true, ite_false]
              let nlo := if Nat.blt clo lo = true then lo else clo
              let nhi := if Nat.blt hi chi = true then hi else chi
              have hEqCond : (Nat.ble nlo (v k) && Nat.ble (v k) nhi) =
                  (Nat.ble clo (v k) && Nat.ble (v k) chi) := by
                have hnlo : nlo = max clo lo := by
                  dsimp only [nlo]
                  by_cases h : clo < lo <;> simp [Nat.blt_eq, h] <;> omega
                have hnhi : nhi = min hi chi := by
                  dsimp only [nhi]
                  by_cases h : hi < chi <;> simp [Nat.blt_eq, h] <;> omega
                rw [hnlo, hnhi]
                apply Bool.eq_iff_iff.mpr
                simp only [bool_and_nat_ble_iff]
                omega
              cases hr : narrowCondsPred k lo hi true rest with
              | none =>
                rw [hr] at ih
                simp only [evalCondIv, ih, ite_self]
              | some r =>
                rw [hr] at ih
                dsimp only at ih
                change evalCondIv v ((k, nlo, nhi) :: r) = evalCondIv v ((k, clo, chi) :: rest)
                unfold evalCondIv
                rw [hEqCond, ih]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hnotP : ¬ (lo ≤ v k ∧ v k ≤ hi) := (bool_and_nat_ble_false_iff lo (v k) hi).mp hP
          by_cases hsub : (Nat.ble lo clo && Nat.ble chi hi) = true
          · simp only [hsub, ite_true, evalCondIv]
            have hsubP : lo ≤ clo ∧ chi ≤ hi := by
              simp only [Bool.and_eq_true, Nat.ble_eq] at hsub; exact hsub
            have hf : (Nat.ble clo (v k) && Nat.ble (v k) chi) = false :=
              (bool_and_nat_ble_false_iff clo (v k) chi).mpr (by omega)
            simp [hf]
          · simp only [Bool.eq_false_iff.mpr hsub, Bool.false_eq_true, ite_false]
            by_cases hdisj : (Nat.blt hi clo || Nat.blt chi lo) = true
            · simp only [hdisj, ite_true]
              cases hr : narrowCondsPred k lo hi false rest with
              | none => rw [hr] at ih; simp only [evalCondIv, ih, ite_self]
              | some r => rw [hr] at ih; simp only [evalCondIv, ih]
            · simp only [Bool.eq_false_iff.mpr hdisj, Bool.false_eq_true, ite_false]
              have hnd : clo ≤ hi ∧ lo ≤ chi := by
                simp only [Bool.or_eq_true, Nat.blt_eq, not_or] at hdisj; omega
              by_cases hL : (Nat.blt clo lo && Nat.ble chi hi) = true
              · simp only [hL, ite_true]
                have hLP : clo < lo ∧ chi ≤ hi := by
                  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hL; exact hL
                have hEqCond : (Nat.ble clo (v k) && Nat.ble (v k) (lo - 1)) =
                    (Nat.ble clo (v k) && Nat.ble (v k) chi) := by
                  apply Bool.eq_iff_iff.mpr; simp only [bool_and_nat_ble_iff]; omega
                cases hr : narrowCondsPred k lo hi false rest with
                | none => rw [hr] at ih; simp only [evalCondIv, ih, ite_self]
                | some r => rw [hr] at ih; simp only [evalCondIv, hEqCond, ih]
              · simp only [Bool.eq_false_iff.mpr hL, Bool.false_eq_true, ite_false]
                by_cases hR : (Nat.ble lo clo && Nat.blt hi chi) = true
                · simp only [hR, ite_true]
                  have hRP : lo ≤ clo ∧ hi < chi := by
                    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hR; exact hR
                  have hEqCond : (Nat.ble (hi + 1) (v k) && Nat.ble (v k) chi) =
                      (Nat.ble clo (v k) && Nat.ble (v k) chi) := by
                    apply Bool.eq_iff_iff.mpr; simp only [bool_and_nat_ble_iff]; omega
                  cases hr : narrowCondsPred k lo hi false rest with
                  | none => rw [hr] at ih; simp only [evalCondIv, ih, ite_self]
                  | some r => rw [hr] at ih; simp only [evalCondIv, hEqCond, ih]
                · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ite_false]
                  cases hr : narrowCondsPred k lo hi false rest with
                  | none => rw [hr] at ih; simp only [evalCondIv, ih, ite_self]
                  | some r => rw [hr] at ih; simp only [evalCondIv, ih]
      · have hkf : Nat.beq k x = false := Bool.eq_false_iff.mpr hkx
        simp only [hkf, Bool.not_false, ite_true]
        cases hr : narrowCondsPred x lo hi pos rest with
        | none => rw [hr] at ih; simp only [evalCondIv, ih, ite_self]
        | some r => rw [hr] at ih; simp only [evalCondIv, ih]

theorem narrowBrsPred_sound (v : Nat → Nat) (x lo hi : Nat) (pos : Bool)
    (hP : (Nat.ble lo (v x) && Nat.ble (v x) hi) = pos) :
    ∀ (brs acc : List (List CondIv)),
      match narrowBrsPred x lo hi pos brs acc with
      | none => evalBrs v brs = true
      | some res => evalBrs v res = (evalBrs v brs || evalBrs v acc)
  | [], acc => by simp [narrowBrsPred, evalBrs]
  | cs :: rest, acc => by
      have hc := narrowCondsPred_sound v x lo hi pos hP cs
      unfold narrowBrsPred
      cases hnc : narrowCondsPred x lo hi pos cs with
      | none =>
        rw [hnc] at hc
        have ih := narrowBrsPred_sound v x lo hi pos hP rest acc
        cases hrec : narrowBrsPred x lo hi pos rest acc with
        | none => rw [hrec] at ih; simp only [evalBrs, hc, Bool.false_eq_true, ite_false]; exact ih
        | some res => rw [hrec] at ih; simp only [evalBrs, hc, Bool.false_eq_true, ite_false]; exact ih
      | some r =>
        rw [hnc] at hc
        cases r with
        | nil =>
          simp only [evalCondIv] at hc
          simp only [evalBrs, ← hc, ite_true]
        | cons hd tl =>
          dsimp only
          have ih := narrowBrsPred_sound v x lo hi pos hP rest ((hd :: tl) :: acc)
          cases hrec : narrowBrsPred x lo hi pos rest ((hd :: tl) :: acc) with
          | none =>
            rw [hrec] at ih
            dsimp only at ih ⊢
            simp only [evalBrs, ih]
            cases evalCondIv v cs <;> rfl
          | some res =>
            rw [hrec] at ih
            dsimp only at ih hc ⊢
            simp only [evalBrs] at ih ⊢
            rw [ih, hc]
            cases evalCondIv v cs <;> cases evalBrs v rest <;> cases evalBrs v acc <;> rfl

theorem narrowSecPred_sound (v : Nat → Nat) (x lo hi : Nat) (pos : Bool)
    (hP : (Nat.ble lo (v x) && Nat.ble (v x) hi) = pos) :
    ∀ sec : List InRule, evalInSec v (narrowSecPred x lo hi pos sec) = evalInSec v sec
  | [] => rfl
  | (w, brs) :: rest => by
      have ih := narrowSecPred_sound v x lo hi pos hP rest
      unfold narrowSecPred
      cases brs with
      | nil =>
        simp only [narrowBrsPred, evalInSec, evalBrs, Bool.false_eq_true, ite_false, Nat.zero_add]
        exact ih
      | cons b0 bs =>
        cases b0 with
        | nil =>
          cases bs with
          | nil => simp only [evalInSec, ih]
          | cons b1 bs1 =>
            dsimp only
            have hb := narrowBrsPred_sound v x lo hi pos hP ([] :: b1 :: bs1) []
            cases hnb : narrowBrsPred x lo hi pos ([] :: b1 :: bs1) [] with
            | none =>
              rw [hnb] at hb
              simp only [evalInSec, evalBrs, evalCondIv, ite_true, ih]
            | some nbrs =>
              rw [hnb] at hb
              dsimp only at hb
              have hbt : evalBrs v nbrs = true := by simpa [evalBrs, evalCondIv] using hb
              cases nbrs with
              | nil => simp [evalBrs] at hbt
              | cons _ _ =>
                simp only [evalInSec]
                rw [hbt]
                simp only [evalBrs, evalCondIv, ite_true, ih]
        | cons c0 cs0 =>
          dsimp only
          have hb := narrowBrsPred_sound v x lo hi pos hP ((c0 :: cs0) :: bs) []
          cases hnb : narrowBrsPred x lo hi pos ((c0 :: cs0) :: bs) [] with
          | none =>
            rw [hnb] at hb
            dsimp only at hb
            simp only [evalInSec]
            rw [hb]
            simp only [evalBrs, evalCondIv, ite_true, ih]
          | some nbrs =>
            rw [hnb] at hb
            dsimp only at hb
            have hb' : evalBrs v nbrs = evalBrs v ((c0 :: cs0) :: bs) := by
              simpa [evalBrs] using hb
            cases nbrs with
            | nil =>
              have hbf : evalBrs v ((c0 :: cs0) :: bs) = false := hb'.symm
              simp only [evalInSec, hbf, Bool.false_eq_true, ite_false, Nat.zero_add, ih]
            | cons _ _ =>
              simp only [evalInSec, hb', ih]

theorem narrowFbsPred_sound (v : Nat → Nat) (x lo hi : Nat) (pos : Bool)
    (hP : (Nat.ble lo (v x) && Nat.ble (v x) hi) = pos) :
    ∀ (fbs acc : List (List CondIv)),
      (∀ fb ∈ fbs, evalCondIv v fb = false) →
      (∀ fb ∈ acc, evalCondIv v fb = false) →
      match narrowFbsPred x lo hi pos fbs acc with
      | none => False
      | some nfbs => ∀ fb ∈ nfbs, evalCondIv v fb = false
  | [], acc, _, hAcc => hAcc
  | fb :: rest, acc, hFbs, hAcc => by
      have hfb0 : evalCondIv v fb = false := hFbs fb List.mem_cons_self
      have hrest : ∀ f ∈ rest, evalCondIv v f = false := fun f hf => hFbs f (List.mem_cons_of_mem _ hf)
      have hc := narrowCondsPred_sound v x lo hi pos hP fb
      unfold narrowFbsPred
      cases hnc : narrowCondsPred x lo hi pos fb with
      | none => exact narrowFbsPred_sound v x lo hi pos hP rest acc hrest hAcc
      | some r =>
        rw [hnc] at hc
        cases r with
        | nil =>
          simp only [evalCondIv] at hc
          rw [hfb0] at hc; cases hc
        | cons hd tl =>
          refine narrowFbsPred_sound v x lo hi pos hP rest ((hd :: tl) :: acc) hrest fun f hf => ?_
          rcases List.mem_cons.mp hf with rfl | hmem
          · exact hc.trans hfb0
          · exact hAcc f hmem

def evalSecsCap (v : Nat → Nat) : List (Nat × List InRule) → Nat
  | [] => 0
  | (cap, sec) :: rest => min (evalInSec v sec) cap + evalSecsCap v rest

theorem sumSecUBs_add : ∀ (secs : List (Nat × List InRule)) (acc : Nat),
    sumSecUBs secs acc = acc + sumSecUBs secs 0
  | [], acc => by simp [sumSecUBs]
  | (cap, sec) :: rest, acc => by
      simp only [sumSecUBs, Nat.zero_add]
      rw [sumSecUBs_add rest (acc + if Nat.ble (sumInW sec 0) cap then sumInW sec 0 else cap),
          sumSecUBs_add rest (if Nat.ble (sumInW sec 0) cap then sumInW sec 0 else cap)]
      omega

theorem evalSecsCap_le_sumSecUBs (v : Nat → Nat) :
    ∀ secs : List (Nat × List InRule), evalSecsCap v secs ≤ sumSecUBs secs 0
  | [] => Nat.le_refl 0
  | (cap, sec) :: rest => by
      have ih := evalSecsCap_le_sumSecUBs v rest
      have hle := evalInSec_le_sumInW v sec
      simp only [evalSecsCap, sumSecUBs, Nat.zero_add]
      rw [sumSecUBs_add rest]
      by_cases hb : Nat.ble (sumInW sec 0) cap = true
      · simp only [hb, ite_true]
        have := Nat.ble_eq.mp hb; omega
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ite_false]; omega

theorem narrowSecsPred_sound (v : Nat → Nat) (d u x lo hi : Nat) (pos : Bool)
    (hP : (Nat.ble lo (v x) && Nat.ble (v x) hi) = pos) :
    ∀ (j : Nat) (secs : List (Nat × List InRule)),
      evalSecsCap v (narrowSecsPred d u x lo hi pos j secs) = evalSecsCap v secs
  | _, [] => rfl
  | j, (cap, sec) :: rest => by
      unfold narrowSecsPred evalSecsCap
      rw [narrowSecsPred_sound v d u x lo hi pos hP (j + 1) rest]
      split
      · rw [narrowSecPred_sound v x lo hi pos hP sec]
      · rfl

theorem findUnitFb_mem : ∀ {fbs : List (List CondIv)} {c : CondIv},
    findUnitFb fbs = some c → [c] ∈ fbs
  | [], _, h => by cases h
  | [] :: rest, c, h => List.mem_cons_of_mem _ (findUnitFb_mem h)
  | [c0] :: rest, c, h => by
      simp only [findUnitFb, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
  | (_ :: _ :: _) :: rest, c, h => List.mem_cons_of_mem _ (findUnitFb_mem h)

theorem solvePredBB_sound (v : Nat → Nat) (d thresh : Nat) :
    ∀ (fuel : Nat) (secs : List (Nat × List InRule)) (fbs : List (List CondIv)),
      (∀ fb ∈ fbs, evalCondIv v fb = false) →
      solvePredBB d thresh fuel secs fbs = true →
      evalSecsCap v secs ≤ thresh
  | 0, _, _, _, hOk => by cases hOk
  | fuel + 1, secs, fbs, hNoFb, hOk => by
      unfold solvePredBB at hOk
      by_cases hsum : Nat.ble (sumSecUBs secs 0) thresh = true
      · exact Nat.le_trans (evalSecsCap_le_sumSecUBs v secs) (Nat.ble_eq.mp hsum)
      · simp only [Bool.eq_false_iff.mpr hsum, Bool.false_eq_true, ite_false] at hOk
        cases hu : findUnitFb fbs with
        | some c =>
          rcases c with ⟨x, lo, hi⟩
          rw [hu] at hOk
          dsimp only at hOk
          have hmem : [(x, lo, hi)] ∈ fbs := findUnitFb_mem hu
          have hfbF : evalCondIv v [(x, lo, hi)] = false := hNoFb _ hmem
          have hP : (Nat.ble lo (v x) && Nat.ble (v x) hi) = false := by
            unfold evalCondIv at hfbF
            cases hb : (Nat.ble lo (v x) && Nat.ble (v x) hi) with
            | true => simp [hb, evalCondIv] at hfbF
            | false => rfl
          have hnf := narrowFbsPred_sound v x lo hi false hP fbs [] hNoFb (fun _ h => by cases h)
          cases hf : narrowFbsPred x lo hi false fbs [] with
          | none => rw [hf] at hnf; exact False.elim hnf
          | some nfbs =>
            rw [hf] at hnf hOk
            dsimp only at hOk
            rw [← narrowSecsPred_sound v d (secOfVar d x) x lo hi false hP 0 secs]
            exact solvePredBB_sound v d thresh fuel _ nfbs hnf hOk
        | none =>
          rw [hu] at hOk
          dsimp only at hOk
          have hBranch : ∀ (x lo hi : Nat),
              (if (!(match narrowFbsPred x lo hi true fbs [] with
                     | none => true
                     | some f1 => solvePredBB d thresh fuel (narrowSecsPred d (secOfVar d x) x lo hi true 0 secs) f1)) = true
               then false
               else match narrowFbsPred x lo hi false fbs [] with
                    | none => true
                    | some f2 => solvePredBB d thresh fuel (narrowSecsPred d (secOfVar d x) x lo hi false 0 secs) f2) = true →
              evalSecsCap v secs ≤ thresh := by
            intro x lo hi hB
            cases hP : (Nat.ble lo (v x) && Nat.ble (v x) hi) with
            | true =>
              have hnf := narrowFbsPred_sound v x lo hi true hP fbs [] hNoFb (fun _ h => by cases h)
              cases hf1 : narrowFbsPred x lo hi true fbs [] with
              | none => rw [hf1] at hnf; exact False.elim hnf
              | some f1 =>
                rw [hf1] at hnf hB
                dsimp only at hnf hB
                have hok1 : solvePredBB d thresh fuel (narrowSecsPred d (secOfVar d x) x lo hi true 0 secs) f1 = true := by
                  cases h1 : solvePredBB d thresh fuel (narrowSecsPred d (secOfVar d x) x lo hi true 0 secs) f1
                  · simp only [h1, Bool.not_false, ite_true] at hB; cases hB
                  · rfl
                rw [← narrowSecsPred_sound v d (secOfVar d x) x lo hi true hP 0 secs]
                exact solvePredBB_sound v d thresh fuel _ f1 hnf hok1
            | false =>
              have hnf := narrowFbsPred_sound v x lo hi false hP fbs [] hNoFb (fun _ h => by cases h)
              cases hf2 : narrowFbsPred x lo hi false fbs [] with
              | none => rw [hf2] at hnf; exact False.elim hnf
              | some f2 =>
                rw [hf2] at hnf hB
                dsimp only at hnf hB
                have hok2 : solvePredBB d thresh fuel (narrowSecsPred d (secOfVar d x) x lo hi false 0 secs) f2 = true := by
                  by_cases h1 : (!match narrowFbsPred x lo hi true fbs [] with
                      | none => true
                      | some f1 => solvePredBB d thresh fuel (narrowSecsPred d (secOfVar d x) x lo hi true 0 secs) f1) = true
                  · simp only [h1, ite_true] at hB; cases hB
                  · simp only [h1] at hB; exact hB
                rw [← narrowSecsPred_sound v d (secOfVar d x) x lo hi false hP 0 secs]
                exact solvePredBB_sound v d thresh fuel _ f2 hnf hok2
          cases hsf : findShortFb 999 none fbs with
          | some c =>
            rw [hsf] at hOk
            exact hBranch c.1 c.2.1 c.2.2 hOk
          | none =>
            rw [hsf] at hOk
            cases hrc : findFirstRuleCond secs with
            | none => rw [hrc] at hOk; cases hOk
            | some c =>
              rw [hrc] at hOk
              exact hBranch c.1 c.2.1 c.2.2 hOk

private theorem evalLargeSuffix_eq_evalSecsCap {d : Nat} (hd : 0 < d) (link : List Nat) (v : Nat → Nat)
    (hvSp : ∀ u < d, v u = link.getD u 5) (inSecs : List (List InRule)) :
    evalLargeSuffix d v inSecs d 0 =
      evalSecsCap v ((List.range d).map fun i =>
        (cp3Nat (getNatD link ((i + d - 1) % d) 5 - 5) (getNatD link i 5 - 5)
          (getNatD link ((i + 1) % d) 5 - 5), inSecs.getD i [])) := by
  have hgen : ∀ rem j, j + rem = d →
      evalLargeSuffix d v inSecs rem j =
        evalSecsCap v (((List.range d).drop j).map fun i =>
          (cp3Nat (getNatD link ((i + d - 1) % d) 5 - 5) (getNatD link i 5 - 5)
            (getNatD link ((i + 1) % d) 5 - 5), inSecs.getD i [])) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hjd : j = d := by omega
      subst hjd
      have hdrop : (List.range j).drop j = [] := List.drop_eq_nil_iff.mpr (by simp)
      rw [hdrop]; rfl
    | succ r ih =>
      intro j hj
      have hjLt : j < d := by omega
      have hdrop : (List.range d).drop j = j :: (List.range d).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; exact hjLt)]
        simp
      rw [hdrop, List.map_cons, evalSecsCap, evalLargeSuffix, ih (j + 1) (by omega)]
      rw [getNatD_eq_getD, getNatD_eq_getD, getNatD_eq_getD,
          hvSp _ (Nat.mod_lt _ hd), hvSp j hjLt, hvSp _ (Nat.mod_lt _ hd)]
  simpa using hgen d 0 (Nat.zero_add d)

/-! ## 5. Exact Canonical-Link & `cp3Nat` Prefix Lemmas -/

def checkCp3BoundsTable : Bool :=
  let rng := [0, 1, 2, 3, 4]
  rng.all fun b => rng.all fun c => rng.all fun dd =>
    Nat.ble (cp3Nat b c dd) 6 &&
    Nat.ble (cp3Nat b c dd) (maxCpBC b c) &&
    Nat.beq (cp3Nat b c dd) (cp3Nat dd c b) &&
    rng.all fun m => !Nat.ble m b || !Nat.ble m c || !Nat.ble m dd || Nat.ble (cp3Nat b c dd) (maxCpMin m)

theorem checkCp3BoundsTable_ok : checkCp3BoundsTable = true := by decide +kernel

theorem cp3Nat_bounds_all {b c dd : Nat} (hb : b ≤ 4) (hc : c ≤ 4) (hd : dd ≤ 4) :
    cp3Nat b c dd ≤ 6 ∧
    cp3Nat b c dd ≤ maxCpBC b c ∧
    cp3Nat b c dd = cp3Nat dd c b ∧
    ∀ m, m ≤ b → m ≤ c → m ≤ dd → cp3Nat b c dd ≤ maxCpMin m := by
  have hok := checkCp3BoundsTable_ok
  unfold checkCp3BoundsTable at hok
  simp only [List.all_eq_true] at hok
  have hB : b ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hC : c ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have hD : dd ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
  have h := hok b hB c hC dd hD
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
    simp only [nat_blt_false (show ¬ link.getD k 0 < w0 by omega), Bool.false_eq_true, ite_false]
    by_cases hk1 : Nat.ble k 1 = true
    · simp [hk1]
    · simp only [Bool.eq_false_iff.mpr hk1, Bool.false_eq_true, ite_false]
      have hkg1 : 1 < k := Nat.lt_of_not_ge fun h => hk1 (Nat.ble_eq.mpr h)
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
          change (if Nat.blt (getNatD (w0 :: tl) (s + j) 0) (getNatD (w0 :: tl) j 0) = true then false
                  else if Nat.blt (getNatD (w0 :: tl) j 0) (getNatD (w0 :: tl) (s + j) 0) = true then true
                  else canonPrefixCmp (w0 :: tl) k s (link.getD k 0) jRem') = true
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
          · simp only [nat_blt_false hab, Bool.false_eq_true, ite_false]
            by_cases hba : link.getD j 0 < link.getD (s + j) 0
            · simp only [Nat.blt_eq.mpr hba, ite_true]
            · simp only [nat_blt_false hba, Bool.false_eq_true, ite_false]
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
          change (if Nat.beq (getNatD (w0 :: tl) s 0) w0 = true then
                    if canonPrefixCmp (w0 :: tl) k s (link.getD k 0) (k - s - 1) = true then
                      canonPrefixCheckStart (w0 :: tl) k (link.getD k 0) w0 r'
                    else false
                  else canonPrefixCheckStart (w0 :: tl) k (link.getD k 0) w0 r') = true
          by_cases hsw : Nat.beq (getNatD (w0 :: tl) s 0) w0 = true
          · simp only [hsw, ite_true]
            have hEq0 : link.getD s 0 = link.getD 0 0 := by
              rw [getNatD_eq_getD, ← htk, list_take_getD hsk, hw0] at hsw
              exact Nat.eq_of_beq_eq_true hsw
            have hc := hcmp s hs1 hsk (k - s - 1) (Nat.le_refl _) fun j hj => by
              have hj0 : j = 0 := by omega
              subst hj0; simpa using hEq0
            rw [hc]; simp only [ite_true]
            exact ih (by omega)
          · simp only [Bool.eq_false_iff.mpr hsw, Bool.false_eq_true, ite_false]
            exact ih (by omega)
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
      · simp only [nat_blt_false hab, Bool.false_eq_true, ite_false]
        by_cases hba : link.getD i 0 < link.getD (dihIdxFast d r isRev i) 0
        · simp only [Nat.blt_eq.mpr hba, ite_true]
        · simp only [nat_blt_false hba, Bool.false_eq_true, ite_false]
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
      change (if Nat.beq (getNatD link r 0) (getNatD link 0 0) = true then
                if (cmpDihFast d r false link d 0 && cmpDihFast d r true link d 0) = true then
                  isCanonLinkFastLoop d (getNatD link 0 0) link r'
                else false
              else isCanonLinkFastLoop d (getNatD link 0 0) link r') = true
      by_cases heq : Nat.beq (getNatD link r 0) (getNatD link 0 0) = true
      · simp only [heq, ite_true]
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
        simp only [hF, hT, Bool.and_self, ite_true]
        exact ih (by omega)
      · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ite_false]
        exact ih (by omega)
  exact hloop d (Nat.le_refl d)

def cp3Term (d : Nat) (link : List Nat) (i : Nat) : Nat :=
  cp3Nat (link.getD ((i + d - 1) % d) 5 - 5) (link.getD i 5 - 5) (link.getD ((i + 1) % d) 5 - 5)

def cp3PrefixSum (d : Nat) (link : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cp3PrefixSum d link n + cp3Term d link n

theorem cp3PrefixSum_tail_le_min {d : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true) (hd : 0 < d) :
    ∀ rem ≤ d, cp3PrefixSum d link d ≤
      cp3PrefixSum d link (d - rem) + rem * maxCpMin (link.getD 0 0 - 5)
  | 0, _ => by simp
  | rem + 1, hle => by
      have ih := cp3PrefixSum_tail_le_min hlen h59 hcan hd rem (by omega)
      have heq : d - rem = (d - (rem + 1)) + 1 := by omega
      rw [heq, cp3PrefixSum] at ih
      let i := d - (rem + 1)
      have hi : i < d := by omega
      have hterm : cp3Term d link i ≤ maxCpMin (link.getD 0 0 - 5) := by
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
        exact (cp3Nat_bounds_all (by omega) (by omega) (by omega)).2.2.2 _ (by omega) (by omega) (by omega)
      dsimp only [i] at hterm
      have hmul : (rem + 1) * maxCpMin (link.getD 0 0 - 5) =
          rem * maxCpMin (link.getD 0 0 - 5) + maxCpMin (link.getD 0 0 - 5) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

theorem cp3Term_zero_le_maxCpBC {d : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) (hd2 : 2 ≤ d) :
    cp3Term d link 0 ≤ maxCpBC (link.getD 1 5 - 5) (link.getD 0 5 - 5) := by
  unfold cp3Term
  have hget : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have h1 := h59 ((d - 1) % d) (Nat.mod_lt _ (by omega))
  have h2 := h59 0 (by omega)
  have h3 := h59 1 (by omega)
  rw [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < d by omega),
      hget _ (Nat.mod_lt _ (by omega)), hget 0 (by omega), hget 1 (by omega)]
  have hb := cp3Nat_bounds_all (b := link.getD ((d - 1) % d) 0 - 5) (c := link.getD 0 0 - 5)
    (dd := link.getD 1 0 - 5) (by omega) (by omega) (by omega)
  rw [hb.2.2.1]
  exact (cp3Nat_bounds_all (by omega) (by omega) (by omega)).2.1

theorem cp3Term_mid_le_maxCpBC {d k : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    cp3Term d link (k - 1) ≤ maxCpBC (link.getD (k - 2) 5 - 5) (link.getD (k - 1) 5 - 5) := by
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
  exact (cp3Nat_bounds_all (by omega) (by omega) (by omega)).2.1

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
      maxCpBC (link.getD 1 5 - 5) (link.getD 0 5 - 5) +
      maxCpBC (link.getD (k - 2) 5 - 5) (link.getD (k - 1) 5 - 5) +
      (d - k) * maxCpMin (link.getD 0 0 - 5) := by
  have htail := cp3PrefixSum_tail_le_min hlen h59 hcan (by omega) (d - k) (by omega)
  rw [show d - (d - k) = k by omega] at htail
  have hmid := cp3PrefixSum_eq_zero_add_mid (d := d) link k hk2
  have h0 := cp3Term_zero_le_maxCpBC hlen h59 hd2
  have hm := cp3Term_mid_le_maxCpBC hlen h59 hk2 hkd
  omega

theorem enumDegDPAux_sound {d : Nat} {outR : List OutRule} {inB : List SecBuckets}
    {embReqs : List (List CondIv)} {threshNat : Nat}
    {link : List Nat} (hd2 : 2 ≤ d) (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    (hcp : 9 ≤ d → threshNat < cp3PrefixSum d link d) :
    ∀ (rem : Nat), rem ≤ d →
      enumDegDPAux d outR inB embReqs threshNat rem (link.take (d - rem))
        (if 9 ≤ d then cp3MidSum d link (d - rem) else 0) = true →
      checkWordDP d outR inB embReqs link = true
  | 0, _, h => by
      rw [Nat.sub_zero, show link.take d = link by rw [← hlen, List.take_length]] at h
      unfold enumDegDPAux at h
      rw [isCanonLinkPure_imp_fast (by omega) hlen hcan] at h
      simpa using h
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
          (if 9 ≤ d then cp3MidSum d link k else 0) v
          (enumDegDPAux d outR inB embReqs threshNat rem) = true := by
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
      have hmidSucc : (if (Nat.ble 9 d && Nat.ble 2 k) = true then
          (if 9 ≤ d then cp3MidSum d link k else 0) +
            cp3Nat (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
        else if 9 ≤ d then cp3MidSum d link k else 0) =
          (if 9 ≤ d then cp3MidSum d link (d - rem) else 0) := by
        by_cases hd9 : 9 ≤ d
        · simp only [hd9, ite_true, Nat.ble_eq.mpr hd9, Bool.true_and]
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
        · simp [hd9, nat_ble_false hd9]
      -- Prove the early cp3 pruning branch is false!
      have hNotPruned : (if Nat.ble 9 d = true then
          Nat.ble (if Nat.beq k 0 = true then d * maxCpMin (v - 5)
            else if Nat.beq k 1 = true then
              maxCpBC (v - 5) ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
                (d - 1) * maxCpMin ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)
            else if Nat.beq rem 0 = true then
              (if (Nat.ble 9 d && Nat.ble 2 k) = true then
                (if 9 ≤ d then cp3MidSum d link k else 0) +
                  cp3Nat (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
              else if 9 ≤ d then cp3MidSum d link k else 0) +
              cp3Nat (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
              cp3Nat (v - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)
                (getNatD (link.take k) 1 5 - 5)
            else
              (if (Nat.ble 9 d && Nat.ble 2 k) = true then
                (if 9 ≤ d then cp3MidSum d link k else 0) +
                  cp3Nat (getNatD (link.take k) (k - 2) 5 - 5) (getNatD (link.take k) (k - 1) 5 - 5) (v - 5)
              else if 9 ≤ d then cp3MidSum d link k else 0) +
              maxCpBC (getNatD (link.take k) 1 5 - 5)
                ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5) +
              maxCpBC (getNatD (link.take k) (k - 1) 5 - 5) (v - 5) +
              rem * maxCpMin ((if Nat.beq k 0 = true then 5 else getNatD (link.take k) 0 5) - 5)) threshNat
        else false) = false := by
        by_cases hd9 : 9 ≤ d
        · simp only [Nat.ble_eq.mpr hd9, ite_true]
          have hgt := hcp hd9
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
              have hmid9 := hmidSucc
              rw [Nat.ble_eq.mpr hd9] at hmid9
              rw [hmid9]
              simp only [hd9, ite_true, getNatD_eq_getD,
                list_take_getD (show 0 < k by omega),
                list_take_getD (show 1 < k by omega),
                list_take_getD (show k - 1 < k by omega)]
              by_cases hr0 : rem = 0
              · simp only [Nat.beq_eq.mpr hr0, ite_true]
                have hkd : d - rem = d := by omega
                have hkd1 : k = d - 1 := by omega
                rw [hkd]
                have hfull := cp3PrefixSum_eq_zero_add_mid (d := d) link d hd2
                have ht0 : cp3Term d link 0 = cp3Nat (v - 5) (link.getD 0 5 - 5) (link.getD 1 5 - 5) := by
                  unfold cp3Term
                  rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega),
                      Nat.mod_eq_of_lt (show 1 < d by omega), hget5 (d - 1) (by omega)]
                  dsimp [v]; rw [hkd1]
                have htl : cp3Term d link (d - 1) = cp3Nat (link.getD (k - 1) 5 - 5) (v - 5) (link.getD 0 5 - 5) := by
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
        · simp [nat_ble_false hd9]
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
    (hWord : checkWordDP d outR inB (embs.map reqsOfEmbItem) link = true) :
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
  have hspV : ∀ u < d, (getIv spBox u).1 ≤ v u ∧ v u ≤ (getIv spBox u).2 := by
    intro u hu; rw [hspGet u hu, hvSp u hu]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hbox : inBox v (spBox ++ List.replicate (4 * d) (5, 9)) := by
    intro k
    by_cases hkd : k < d
    · rw [getIv_append_left spBox _ k (by omega)]; exact hspV k hkd
    · by_cases hk5 : k < 5 * d
      · rw [getIv_append_right spBox _ k (by omega), hspLen]
        have hrep : ∀ n j, j < n → getIv (List.replicate n (5, 9)) j = (5, 9) := by
          intro n; induction n with
          | zero => intro _ hj; cases hj
          | succ n ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
        rw [hrep (4 * d) (k - d) (by omega)]
        exact valAt_bounds hlen h59 hα59 k
      · have hge : (spBox ++ List.replicate (4 * d) (5, 9)).length ≤ k := by simp [hspLen]; omega
        rw [getIv_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
        have := (valAt_bounds hlen h59 hα59 k).2
        dsimp only [v]
        exact ⟨Nat.zero_le _, by omega⟩
  have hboxLen : (spBox ++ List.replicate (4 * d) (5, 9)).length = 5 * d := by simp [hspLen]; omega
  have hSecLen := compileInBuckets_length d DischargingExec.rules66.toList
  have hrep59 : ∀ n j, j < n → getIv (List.replicate n (5, 9)) j = (5, 9) := by
    intro n; induction n with
    | zero => intro _ hj; cases hj
    | succ n ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  -- Now unfold checkWordDP and split on `9 ≤ d`
  unfold checkWordDP at hWord
  dsimp only at hWord
  by_cases hd9 : 9 ≤ d
  · simp only [Nat.ble_eq.mpr hd9, Bool.not_true, Bool.false_eq_true, ite_false] at hWord
    have hfbSpec := collectForbidsLoop_sound (v := v) (by omega) hlen hvSp (embs.map reqsOfEmbItem) []
    cases hcf : collectForbidsLoop d spBox link (embs.map reqsOfEmbItem) [] with
    | none =>
      rw [hcf] at hfbSpec
      obtain ⟨reqs, hreqsMem, rot, hrot, isRev, hev⟩ := hfbSpec
      rw [List.mem_map] at hreqsMem
      obtain ⟨e, heMem, rfl⟩ := hreqsMem
      obtain ⟨eid, heid, heEq⟩ := List.getElem_of_mem heMem
      refine ⟨eid, heid, rot, hrot, isRev, ?_⟩
      have hgetE : embs.getD eid (0, [], false, [], [], []) = e := by
        simp only [List.getD, List.getElem?_eq_getElem heid, Option.getD_some]; exact heEq
      rwa [hgetE]
    | some fbs =>
      rw [hcf] at hfbSpec hWord
      dsimp only at hWord
      -- Check if any fb ∈ fbs fires on v; if so we're done immediately!
      by_cases hAnyFb : ∃ fb ∈ fbs, evalCondIv v fb = true
      · obtain ⟨fb, hfbMem, hfbTrue⟩ := hAnyFb
        rcases hfbSpec fb hfbMem with hnil | ⟨_, himp⟩
        · cases hnil
        · obtain ⟨reqs, hreqsMem, rot, hrot, isRev, hev⟩ := himp hfbTrue
          rw [List.mem_map] at hreqsMem
          obtain ⟨e, heMem, rfl⟩ := hreqsMem
          obtain ⟨eid, heid, heEq⟩ := List.getElem_of_mem heMem
          refine ⟨eid, heid, rot, hrot, isRev, ?_⟩
          have hgetE : embs.getD eid (0, [], false, [], [], []) = e := by
            simp only [List.getD, List.getElem?_eq_getElem heid, Option.getD_some]; exact heEq
          rwa [hgetE]
      · exfalso
        have hNoFb : ∀ fb ∈ fbs, evalCondIv v fb = false := fun fb hfb =>
          Bool.eq_false_iff.mpr fun ht => hAnyFb ⟨fb, hfb, ht⟩
        -- From hPosLarge, total large score > 10 * (d - 6)!
        have hpos := hPosLarge hd9
        let inSecs : List (List InRule) :=
          initSelectSimple d spBox link (compileInBuckets d DischargingExec.rules66.toList)
        have hinSecsLen : inSecs.length = d := by
          dsimp only [inSecs]
          rw [initSelectSimple_length d spBox link _ (by omega), hlen]
        have hselectSimple : ∀ i < d,
            evalInSec v (selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
              ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) ≤
            evalInSec v (inSecs.getD i []) := by
          intro i hi
          rw [hrep59 d i hi]
          have hgetS : inSecs.getD i [] =
              initNarrowInSec d spBox
                (selectBuckets (link.getD i 0) (link.getD i 0)
                  ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) :=
            initSelectSimple_getD d spBox link _ i (by omega) (by omega)
          rw [hgetS]
          have hvi : 5 ≤ v i ∧ v i ≤ 9 := by rw [hvSp i hi]; exact h59 i hi
          rw [evalInSec_selectBuckets_singleton_eq v hi hvi DischargingExec.rules66.toList, hvSp i hi]
          exact initNarrowInSec_sound hspV _
        have hleLarge : evalLargeSuffix d v ((List.range d).map fun i =>
            selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
              ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) d 0 ≤
            evalLargeSuffix d v inSecs d 0 := by
          have hgen : ∀ rem j, j + rem = d →
              evalLargeSuffix d v ((List.range d).map fun i =>
                selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
                  ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) rem j ≤
              evalLargeSuffix d v inSecs rem j := by
            intro rem; induction rem with
            | zero => intros; exact Nat.le_refl 0
            | succ r ih =>
              intro j hj; simp only [evalLargeSuffix]
              have hget : ((List.range d).map fun i =>
                selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
                  ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))).getD j [] =
                selectBuckets (getIv (List.replicate d (5, 9)) j).1 (getIv (List.replicate d (5, 9)) j).2
                  ((compileInBuckets d DischargingExec.rules66.toList).getD j ([], [], [], [])) := by
                unfold List.getD; rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]; simp
              rw [hget]
              have hpt := hselectSimple j (by omega)
              have hs := ih (j + 1) (by omega)
              omega
          exact hgen d 0 (Nat.zero_add d)
        -- Solve the 2-ball discharging inequality directly via `solvePredBB_sound`!
        have hv5 : ∀ u < d, v u = link.getD u 5 := fun u hu => by unfold v valAt; simp [hu]
        have hEqCap := evalLargeSuffix_eq_evalSecsCap (by omega : 0 < d) link v hv5 inSecs
        have hLe := solvePredBB_sound v d (10 * (d - 6)) 60 _ fbs hNoFb hWord
        rw [← hEqCap] at hLe
        dsimp only [v] at hleLarge hLe
        omega
  · simp only [nat_ble_false hd9, Bool.not_false, ite_true] at hWord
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
    rcases hino : initNarrowOut d spBox (compileOutRules d DischargingExec.rules66.toList) 0 with ⟨ao0, acc0⟩
    rw [hino] at hWord
    dsimp only at hWord
    by_cases hfp1 : dampedLeafCheck d (spBox ++ List.replicate (4 * d) (5, 9)) acc0 ai0 = true
    · exfalso
      have hout0 := initNarrowOut_sound hspV (compileOutRules d DischargingExec.rules66.toList) 0
      rw [hino, Nat.zero_add] at hout0
      dsimp only [v] at hout0
      rcases dampedLeafCheck_sound hd5 hbox hboxLen acc0 ai0 hmut0 hfp1 with ⟨hd8, h1⟩ | ⟨hd9', _, _⟩
      · have hpos := hPosSmall hd8
        have hleSmall : evalAllInSmall v ((List.range d).map fun i =>
            selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
              ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) ≤
            evalAllSmallCliques v ai0 := by
          have hgen : ∀ (l1 : List (List InRule)) (l2 : List (List InClique)),
              l1.length = l2.length →
              (∀ j < l1.length, evalInSec v (l1.getD j []) ≤ evalCliquesSum v (l2.getD j [])) →
              evalAllInSmall v l1 ≤ evalAllSmallCliques v l2 := by
            intro l1
            induction l1 with
            | nil => intro l2 hl _; cases l2 <;> simp [evalAllInSmall, evalAllSmallCliques] at hl ⊢
            | cons x xs ih =>
                intro l2 hl hpt
                rcases l2 with _ | ⟨y, ys⟩
                · simp at hl
                · simp only [evalAllInSmall, evalAllSmallCliques]
                  have h0 := hpt 0 (by simp)
                  simp only [List.getD_cons_zero] at h0
                  have hs := ih ys (Nat.succ.inj hl) (fun j hj => by
                    simpa [List.getD_cons_succ] using hpt (j + 1) (by simp; omega))
                  omega
          exact hgen _ ai0 (by simp [hai0Len]) fun j hj => by
            have hj' : j < d := by simp at hj; exact hj
            have hget : ((List.range d).map fun i =>
              selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
                ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))).getD j [] =
              selectBuckets (getIv (List.replicate d (5, 9)) j).1 (getIv (List.replicate d (5, 9)) j).2
                ((compileInBuckets d DischargingExec.rules66.toList).getD j ([], [], [], [])) := by
              unfold List.getD; rw [List.getElem?_map, List.getElem?_eq_getElem (by simp; exact hj')]; simp
            rw [hget]; exact hselectEq j hj'
        dsimp only [v] at hleSmall h1
        omega
      · exact absurd hd9' hd9
    · have hfp1F : dampedLeafCheck d (spBox ++ List.replicate (4 * d) (5, 9)) acc0 ai0 = false :=
        Bool.eq_false_iff.mpr hfp1
      dsimp only [spBox, ai0] at hfp1F
      rw [hfp1F] at hWord
      simp only [Bool.false_eq_true, ite_false] at hWord
      have hfbSpec := collectForbidsLoop_sound (v := v) (by omega) hlen hvSp (embs.map reqsOfEmbItem) []
      cases hcf : collectForbidsLoop d spBox link (embs.map reqsOfEmbItem) [] with
      | none =>
        rw [hcf] at hfbSpec
        obtain ⟨reqs, hreqsMem, rot, hrot, isRev, hev⟩ := hfbSpec
        rw [List.mem_map] at hreqsMem
        obtain ⟨e, heMem, rfl⟩ := hreqsMem
        obtain ⟨eid, heid, heEq⟩ := List.getElem_of_mem heMem
        refine ⟨eid, heid, rot, hrot, isRev, ?_⟩
        have hgetE : embs.getD eid (0, [], false, [], [], []) = e := by
          simp only [List.getD, List.getElem?_eq_getElem heid, Option.getD_some]; exact heEq
        rwa [hgetE]
      | some fbs =>
        rw [hcf] at hWord
        cases hWord

/-- **Master Pure-Kernel Circular FST DP Extraction Theorem**:
Given `checkDegDP d outR inB embs = true` (proved via `by decide +kernel`, with ZERO `B2Node` trees
and ZERO gauges!), every canonical positive-charge `(link, α)` satisfies one of the `embs` patterns
at some dihedral orientation `(rot, isRev)`. -/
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
  have hcp : 9 ≤ d → (if Nat.ble 6 d then 10 * (d - 6) else 0) < cp3PrefixSum d link d := by
    intro hd9
    have hpos := hPosLarge hd9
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
            rw [h1, h2, h3]; exact Nat.min_le_right _ _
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
    have hb6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    simp only [hb6, ite_true]
    omega
  have hWord : checkWordDP d outR inB (embs.map reqsOfEmbItem) link = true := by
    unfold checkDegDP at hDP
    have h0 := enumDegDPAux_sound (outR := outR) (inB := inB) (embReqs := embs.map reqsOfEmbItem)
      (by omega : 2 ≤ d) hlen h59 hcan hcp d (Nat.le_refl d)
    simp only [Nat.sub_self, List.take_zero, cp3MidSum, ite_self] at h0
    exact h0 hDP
  exact checkWordDP_sound hd5 hd14 outR inB embs hOutR hInB hlen h59 hα59 hPosSmall hPosLarge hWord

end H9CircularDP

