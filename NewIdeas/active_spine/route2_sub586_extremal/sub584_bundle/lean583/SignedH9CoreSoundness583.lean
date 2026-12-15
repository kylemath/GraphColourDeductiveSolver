import SignedH9CoreSoundness586
import Rules319Data
import KarpPure319
import Active583Data

/-!
# SignedH9CoreSoundness583: Pure-Kernel (`Init`-Only) `7 ≤ d ≤ 14` Soundness for `rules319`

Proves `out319_sound`, `sector319_tables_sound`, `karp_319_sector_bound_10`, `karp_319_sector_bound`,
and `signedH9_extract_319` (`7 ≤ d ≤ 14`) for `rules319 = rules281 ++ extra38` with ZERO `sorry`
and ZERO `native_decide`.
-/

namespace Route2Sub583

open DampedB2Core H9CircularDP DischargingExec DischargingPure Route1Proto586 SignedH9DP586 KarpPure319

set_option maxHeartbeats 4000000

theorem rules319_mem_valid : ∀ p ∈ rules319.toList, validRulePure p = true := by
  rw [rules319_toList_eq_append]
  intro p hp
  rcases List.mem_append.mp hp with h281 | h38
  · exact SignedH9DP586.rules281_mem_valid p h281
  · have hg := extra38_mem_from7_toGe7 p h38
    unfold ruleFrom7ToGe7 at hg
    simp only [Bool.and_eq_true] at hg
    exact hg.1.2

private theorem nat_beq_false_583 {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)

private theorem nat_ble_false_583 {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.ble_eq.mp hc)

private theorem getNatD_eq_getD_583 : ∀ (l : List Nat) (u dflt : Nat), getNatD l u dflt = l.getD u dflt
  | [], _, dflt => by simp [getNatD]
  | _ :: xs, u, dflt => by cases u <;> simp [getNatD, getNatD_eq_getD_583 xs]

private theorem evalOutList_append_583 (v : Nat → Nat) :
    ∀ a b : List OutRule, evalOutList v (a ++ b) = evalOutList v a + evalOutList v b
  | [], _ => by simp [evalOutList]
  | (w, cs) :: rest, b => by
      simp only [List.cons_append, evalOutList, evalOutList_append_583 v rest b]; omega

private theorem buildOutAllPure_append_583 (d : Nat) (link : List Nat) (a b : List Part3B) :
    buildOutAllPure d link (a ++ b) =
      ((buildOutAllPure d link a).1 ++ (buildOutAllPure d link b).1,
       (buildOutAllPure d link a).2 ++ (buildOutAllPure d link b).2) := by
  induction a with
  | nil => simp [buildOutAllPure]
  | cons p rest ih =>
      simp only [List.cons_append, buildOutAllPure, ih, List.append_assoc]

private theorem buildInSectorPure_cons_583 (d : Nat) (link : List Nat) (i : Nat) (p : Part3B) (ps : List Part3B) :
    buildInSectorPure d link i (p :: ps) =
      let (pl, ml) := buildInSectorPure d link i ps
      match fitRulePure d link false i p with
      | none => (pl, ml)
      | some cs =>
        if p.weight > 0 then ({ conds := cs, hubW := (i : Int), weight := p.weight } :: pl, ml)
        else (pl, { conds := cs, hubW := (i : Int), weight := -p.weight } :: ml) := rfl

private theorem buildInSectorPure_append_583 (d : Nat) (link : List Nat) (i : Nat) (a b : List Part3B) :
    buildInSectorPure d link i (a ++ b) =
      ((buildInSectorPure d link i a).1 ++ (buildInSectorPure d link i b).1,
       (buildInSectorPure d link i a).2 ++ (buildInSectorPure d link i b).2) := by
  induction a with
  | nil => simp [buildInSectorPure]
  | cons p rest ih =>
      rw [List.cons_append, buildInSectorPure_cons_583, buildInSectorPure_cons_583, ih]
      cases fitRulePure d link false i p with
      | none => simp
      | some cs => by_cases hp : p.weight > 0 <;> simp [hp]

private theorem buildInAllGen_append_583 (ps : List Part3B) (d : Nat) (link : List Nat) (a b : List Nat) :
    buildInAllGen ps d link (a ++ b) =
      ((buildInAllGen ps d link a).1 ++ (buildInAllGen ps d link b).1,
       (buildInAllGen ps d link a).2 ++ (buildInAllGen ps d link b).2) := by
  induction a with
  | nil => simp [buildInAllGen]
  | cons i rest ih =>
      simp only [List.cons_append, buildInAllGen, ih, List.append_assoc]

private theorem buildInSectorPure_nil_of_ne_nU_583 (d : Nat) (link : List Nat) (i : Nat) (ps : List Part3B)
    (hne : ∀ p ∈ ps, p.nU ≠ link.getD i 0) :
    buildInSectorPure d link i ps = ([], []) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      rw [buildInSectorPure_cons_583, ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      have hf : fitRulePure d link false i p = none := by
        have hne' : p.nU ≠ link.getD i 0 := hne p List.mem_cons_self
        unfold fitRulePure; split
        · rfl
        · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_eq_right_iff]
          intro ⟨_, hEq⟩; exact absurd hEq hne'
      simp [hf]

private theorem buildOutAllPure_nil_of_ne_nU_583 (d : Nat) (link : List Nat) (ps : List Part3B)
    (hne : ∀ p ∈ ps, p.nU ≠ d) :
    buildOutAllPure d link ps = ([], []) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      have hsec : ∀ is : List Nat, buildOutSectorPure d link p is = ([], []) := by
        intro is; induction is with
        | nil => rfl
        | cons i isRest ihS =>
            unfold buildOutSectorPure
            rw [ihS]; dsimp only
            have hf : fitRulePure d link true i p = none := by
              have hne' : p.nU ≠ d := hne p List.mem_cons_self
              unfold fitRulePure; split
              · rfl
              · simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_eq_right_iff]
                intro ⟨_, hEq⟩; exact absurd hEq hne'
            rw [hf]
      unfold buildOutAllPure
      rw [hsec (List.range d), ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      rfl

private theorem extra38_props {p : Part3B} (hp : p ∈ extra38) :
    p.nU = 7 ∧ isPosWeight p.weight = true ∧ validRulePure p = true := by
  have h := extra38_mem_from7_toGe7 p hp
  unfold ruleFrom7ToGe7 at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.2, h.1.2⟩

attribute [local irreducible]
  Route1Proto586.rulesPos5 Route1Proto586.rulesNeg5
  Route1Proto586.rulesPos6 Route1Proto586.rulesNeg6
  Route1Proto586.rulesPos7 Route1Proto586.rulesNeg7
  Route1Proto586.rulesPos8 Route2Sub583.schemasExtra19

private theorem compileOutExtraPos_sound {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (ps : List Part3B) (hps : ∀ p ∈ ps, isPosWeight p.weight = true) :
    (buildOutAllPure 7 link ps).1 = [] ∧
    (evalOutList (valAt 7 link α)
      (ps.flatMap fun p => (List.range 7).filterMap fun i => compileOutAtSigned 7 i true p) : Int) =
      evalInstListLocal α (buildOutAllPure 7 link ps).2 := by
  induction ps with
  | nil => simp [buildOutAllPure, evalOutList, evalInstListLocal]
  | cons p rest ih =>
      have hpPos := hps p List.mem_cons_self
      obtain ⟨ih1, ih2⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      have hwPos : p.weight > 0 := (isPosWeight_spec hpPos).1
      have hsec : ∀ is : List Nat,
          (buildOutSectorPure 7 link p is).1 = [] ∧
          (evalOutList (valAt 7 link α) (is.filterMap fun i => compileOutAtSigned 7 i true p) : Int) =
            evalInstListLocal α (buildOutSectorPure 7 link p is).2 := by
        intro is
        induction is with
        | nil => simp [buildOutSectorPure, evalOutList, evalInstListLocal]
        | cons i isRest ihS =>
            unfold buildOutSectorPure
            rcases hbs : buildOutSectorPure 7 link p isRest with ⟨pl, ml⟩
            rw [hbs] at ihS; dsimp only at ihS ⊢
            have heq := compileOutAtSigned_eval_eq (d := 7) (i := i) (α := α)
              (by decide) (by decide) hlen h59 hα true hpPos
            simp only [ite_true] at heq
            simp only [List.filterMap_cons]
            cases hco : compileOutAtSigned 7 i true p <;> rw [hco] at heq <;>
              cases hfr : fitRulePure 7 link true i p <;> rw [hfr] at heq <;>
              dsimp only at heq ⊢
            · exact ihS
            · simp only [hwPos, ite_true, evalInstListLocal]; exact ⟨ihS.1, by omega⟩
            · rename_i outR; rcases outR with ⟨wNat, cs⟩
              simp only [evalOutList]
              by_cases hcs : evalCondIv (valAt 7 link α) cs = true
              · simp only [hcs, ite_true] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · simp only [Bool.eq_false_iff.mpr hcs, Bool.false_eq_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
            · rename_i outR fcs; rcases outR with ⟨wNat, cs⟩
              simp only [hwPos, ite_true, evalOutList, evalInstListLocal]
              by_cases hcs : evalCondIv (valAt 7 link α) cs = true <;>
                by_cases hfcs : condsSatPureLocal α fcs = true
              · simp only [hcs, hfcs, ite_true] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · simp only [hcs, Bool.eq_false_iff.mpr hfcs, Bool.false_eq_true, ite_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · simp only [Bool.eq_false_iff.mpr hcs, hfcs, Bool.false_eq_true, ite_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · simp only [Bool.eq_false_iff.mpr hcs, Bool.eq_false_iff.mpr hfcs, Bool.false_eq_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
      obtain ⟨hs1, hs2⟩ := hsec (List.range 7)
      unfold buildOutAllPure
      rcases hb1 : buildOutSectorPure 7 link p (List.range 7) with ⟨p1, m1⟩
      rcases hb2 : buildOutAllPure 7 link rest with ⟨p2, m2⟩
      rw [hb1] at hs1 hs2; rw [hb2] at ih1 ih2
      dsimp only at hs1 hs2 ih1 ih2 ⊢
      rw [List.flatMap_cons, evalOutList_append_583, evalInstListLocal_append, hs1, ih1]
      exact ⟨rfl, by omega⟩

theorem out319_sound {d : Nat} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    (evalOutList (valAt d link α) (outPos319 d) : Int) =
      evalInstListLocal α (buildOutAllPure d link rules319.toList).2 ∧
    (evalCliquesSum (valAt d link α) (outNegClq281 d) : Int) =
      evalInstListLocal α (buildOutAllPure d link rules319.toList).1 ∧
    SecMutex (valAt d link α) (outNegClq281 d) := by
  have h281 := out281_sound hd5 hd8 hlen h59 hα
  rw [rules319_toList_eq_append, buildOutAllPure_append_583]
  dsimp only
  unfold outPos319
  by_cases hd7 : d = 7
  · subst hd7
    simp only [Nat.beq_refl, ite_true]
    have hex := compileOutExtraPos_sound hlen h59 hα extra38 (fun p hp => (extra38_props hp).2.1)
    rw [hex.1, List.append_nil, evalInstListLocal_append, evalOutList_append_583]
    exact ⟨by omega, h281.2.1, h281.2.2⟩
  · simp only [nat_beq_false_583 hd7, Bool.false_eq_true, ite_false]
    have hnil := buildOutAllPure_nil_of_ne_nU_583 d link extra38 (fun p hp => by rw [(extra38_props hp).1]; exact Ne.symm hd7)
    have h1 : (buildOutAllPure d link extra38).1 = [] := by rw [hnil]
    have h2 : (buildOutAllPure d link extra38).2 = [] := by rw [hnil]
    rw [h1, h2, List.append_nil, List.append_nil]
    exact h281

private theorem buildInSectorPure_pos_le_raw_583 {d i L : Nat} (hd5 : 5 ≤ d)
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

private theorem evalInSec_append_583 (v : Nat → Nat) :
    ∀ a b : List InRule, evalInSec v (a ++ b) = evalInSec v a + evalInSec v b
  | [], _ => by simp [evalInSec]
  | (w, brs) :: rest, b => by
      simp only [List.cons_append, evalInSec, evalInSec_append_583 v rest b]; omega

private theorem getVec5_mkVec5_583 {α : Type} (f : Nat → α) {x : Nat} (h5 : 5 ≤ x) (h9 : x ≤ 9) :
    getVec5 (mkVec5 f) x = f x := by
  rcases (show x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem getPosSub_buildPosSubTable319 {d L lp ln : Nat}
    (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hlp : 5 ≤ lp ∧ lp ≤ 9) (hln : 5 ≤ ln ∧ ln ≤ 9) :
    getPosSub (buildPosSubTable319 d) L lp ln = posSubCell319 d L lp ln := by
  rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 by omega) with rfl | rfl | rfl | rfl
  · simp only [getPosSub, buildPosSubTable319, buildPosSubGrid281, getVec5_mkVec5_583 _ hlp.1 hlp.2,
               getVec5_mkVec5_583 _ hln.1 hln.2, posSubCell281, posSubCell319, rawPos319]; rfl
  · simp only [getPosSub, buildPosSubTable319, buildPosSubGrid281, getVec5_mkVec5_583 _ hlp.1 hlp.2,
               getVec5_mkVec5_583 _ hln.1 hln.2, posSubCell281, posSubCell319, rawPos319]; rfl
  · simp only [getPosSub, buildPosSubTable319, buildPosSubGrid319, getVec5_mkVec5_583 _ hlp.1 hlp.2,
               getVec5_mkVec5_583 _ hln.1 hln.2]
  · simp only [getPosSub, buildPosSubTable319, buildPosSubGrid281, getVec5_mkVec5_583 _ hlp.1 hlp.2,
               getVec5_mkVec5_583 _ hln.1 hln.2, posSubCell281, posSubCell319, rawPos319]; rfl

private theorem buildInSectorPure_neg_fst_nil (d : Nat) (link : List Nat) (i : Nat) :
    ∀ (ps : List Part3B), (∀ p ∈ ps, isNegWeight p.weight = true) →
      (buildInSectorPure d link i ps).1 = []
  | [], _ => rfl
  | p :: rest, hneg => by
      have hwN : ¬ (p.weight > 0) := by have := (isNegWeight_spec (hneg p List.mem_cons_self)).1; omega
      rw [buildInSectorPure_cons_583]
      rcases hbs : buildInSectorPure d link i rest with ⟨pl, ml⟩
      have hp0 : pl = [] := by
        rw [← buildInSectorPure_neg_fst_nil d link i rest (fun q hq => hneg q (List.mem_cons_of_mem _ hq)), hbs]
      subst hp0
      cases fitRulePure d link false i p <;> simp [hwN]

theorem sector319_tables_sound {d i : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) :
    let v := valAt d link α
    let lp := link.getD ((i + d - 1) % d) 5
    let L := link.getD i 5
    let ln := link.getD ((i + 1) % d) 5
    let posCell := getPosSub (buildPosSubTable319 d) L lp ln
    let negCell := getNegSub (buildNegSubTable281 d) L lp ln
    let posNar := narrowShiftCliques d i link posCell
    let negP := match negCell with | [] => ([], 0) | _ => narrowShiftNegToOut d i link negCell 0
    let bm := buildInSectorPure d link i rules319.toList
    evalInstListLocal α bm.1 ≤ (evalCliquesSum v posNar : Int) ∧
    SecMutex v posNar ∧
    evalInstListLocal α bm.1 ≤ (sumCliquesMax posCell 0 : Int) ∧
    ((negP.2 + evalOutList v negP.1) : Int) ≤ evalInstListLocal α bm.2 := by
  dsimp only
  have hd0 : 0 < d := by omega
  have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
  have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have h281 := sector281_tables_sound hd5 hlen h59 hα hi
  dsimp only at h281
  rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at h281 ⊢
  rw [rules319_toList_eq_append, buildInSectorPure_append_583]
  dsimp only
  have hL59 := h59 i hi
  have hlp59 := h59 _ him1
  have hln59 := h59 _ hip1
  by_cases hL7 : link.getD i 0 = 7
  · have hex := buildInSectorPure_pos_le_raw_583 (L := 7) hd5 hlen h59 hα hi hL7 extra38
      (fun p hp => (extra38_props hp).2.2) (fun p hp => (extra38_props hp).2.1)
    rw [hex.1, List.append_nil, evalInstListLocal_append]
    have hm := buckets281_meta_ok
    unfold checkBuckets281Meta at hm
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hm
    have h281PosEq : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 =
        evalInstListLocal α (buildInSectorPure d link i rulesPos7).1 := by
      rw [rules281_toList_eq_buckets]
      repeat rw [buildInSectorPure_append_583]
      have hN7 : (buildInSectorPure d link i rulesNeg7).1 = [] :=
        buildInSectorPure_neg_fst_nil d link i rulesNeg7 (fun p hp => (hm.1.2 p hp).1.2)
      rw [buildInSectorPure_nil_of_ne_nU_583 d link i rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_583 d link i rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_583 d link i rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_583 d link i rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_583 d link i rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
      simp [hN7]
    have h281Raw := (buildInSectorPure_pos_le_raw_583 (L := 7) hd5 hlen h59 hα hi hL7 rulesPos7
      (fun p hp => (hm.1.1.2 p hp).2) (fun p hp => (hm.1.1.2 p hp).1.2)).2
    have hcellEq : getPosSub (buildPosSubTable319 d) (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) =
        posSubCell319 d 7 (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) := by
      rw [hL7]; exact getPosSub_buildPosSubTable319 (by decide) (by decide) hlp59 hln59
    rw [hcellEq]
    have hvSp : ∀ u < d, valAt d link α u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
    have hv0_0 : shiftVal d i (valAt d link α) 0 = 7 := by
      rw [shiftVal_spoke hd0, Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_spoke hlen hi, hL7]
    have hv0_1 : shiftVal d i (valAt d link α) 1 = link.getD ((i + 1) % d) 0 := by
      rw [shiftVal_spoke (show 1 < d by omega), show 1 + i = i + 1 by omega, valAt_spoke hlen hip1]
    have hv0_m1 : shiftVal d i (valAt d link α) (d - 1) = link.getD ((i + d - 1) % d) 0 := by
      rw [shiftVal_spoke (show d - 1 < d by omega), show d - 1 + i = i + d - 1 by omega, valAt_spoke hlen him1]
    have hr2_0 : valAtR2 d link i α 0 = 7 := (valAtR2_lt_5d (by omega)).trans hv0_0
    have hr2_1 : valAtR2 d link i α 1 = link.getD ((i + 1) % d) 0 := (valAtR2_lt_5d (by omega)).trans hv0_1
    have hr2_m1 : valAtR2 d link i α (d - 1) = link.getD ((i + d - 1) % d) 0 := (valAtR2_lt_5d (by omega)).trans hv0_m1
    let lp := link.getD ((i + d - 1) % d) 0
    let ln := link.getD ((i + 1) % d) 0
    have hnar3P := (narrowInSec3_sound (d := d) hr2_0 hr2_1 hr2_m1 (rawPos319 d 7)).1
    have hcol := collapseR2Rules_sound (d := d) (v1 := valAtR2 d link i α) (v2 := shiftVal d i (valAt d link α))
      (fun k hk => valAtR2_lt_5d hk) (narrowInSec3 d lp 7 ln (rawPos319 d 7))
    have hclqEval := buildMutexCliques_eval (shiftVal d i (valAt d link α))
      (collapseR2Rules d (narrowInSec3 d lp 7 ln (rawPos319 d 7)))
    have hclqMut := buildMutexCliques_mutex (shiftVal d i (valAt d link α))
      (collapseR2Rules d (narrowInSec3 d lp 7 ln (rawPos319 d 7)))
    have hclqLt := buildMutexCliques_lt hcol.2
    have hnarSh := narrowShiftCliques_sound hd0 hi hvSp (posSubCell319 d 7 lp ln) hclqLt hclqMut
    have hclqMax := evalCliquesSum_le_sumCliquesMax (v := shiftVal d i (valAt d link α)) hclqMut
    have hrawSplit : evalInSec (valAtR2 d link i α) (rawPos319 d 7) =
        evalInSec (valAtR2 d link i α) (rawPos281 d 7) +
        evalInSec (valAtR2 d link i α) (extra38.filterMap (compileInAtDegSigned d 0 7 true)) := by
      unfold rawPos319; simp [evalInSec_append_583]
    have hbm1LeClq : evalInstListLocal α (buildInSectorPure d link i rules281.toList).1 +
        evalInstListLocal α (buildInSectorPure d link i extra38).1 ≤
        (evalCliquesSum (shiftVal d i (valAt d link α)) (posSubCell319 d 7 lp ln) : Int) := by
      rw [h281PosEq]; unfold posSubCell319; rw [hclqEval]
      have hc1 := hcol.1; rw [hnar3P, hrawSplit] at hc1
      have hraw281Def : rawPos281 d 7 = rulesPos7.filterMap (compileInAtDegSigned d 0 7 true) := rfl
      rw [← hraw281Def] at h281Raw
      have hex2 := hex.2
      omega
    refine ⟨?_, hnarSh.2, ?_, h281.2.2.2⟩
    · rw [hnarSh.1]; exact hbm1LeClq
    · have h1 : evalCliquesSum (shiftVal d i (valAt d link α)) (posSubCell319 d 7 lp ln) ≤
          sumCliquesMax (posSubCell319 d 7 lp ln) 0 := hclqMax
      dsimp only [lp, ln] at hbm1LeClq h1 ⊢
      omega
  · have hexNil : buildInSectorPure d link i extra38 = ([], []) :=
      buildInSectorPure_nil_of_ne_nU_583 d link i extra38 (fun p hp => by rw [(extra38_props hp).1]; exact Ne.symm hL7)
    have hex1 : (buildInSectorPure d link i extra38).1 = [] := by rw [hexNil]
    have hex2 : (buildInSectorPure d link i extra38).2 = [] := by rw [hexNil]
    rw [hex1, hex2, List.append_nil, List.append_nil]
    have htblEq : getPosSub (buildPosSubTable319 d) (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) =
        getPosSub (buildPosSubTable281 d) (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) := by
      rcases (show link.getD i 0 = 5 ∨ link.getD i 0 = 6 ∨ link.getD i 0 = 8 ∨ link.getD i 0 = 9 by omega) with h | h | h | h <;>
        simp only [h, getPosSub, buildPosSubTable319, buildPosSubTable281]
    rw [htblEq]
    exact h281

/-! ## `KarpPure319` 10-Gon & General `d ≥ 9` Sector Bound (`cp5Nat281 ≤ 12` Unchanged!) -/

theorem karp_319_sector_bound_10 {a b c dd e : Nat}
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : dd ≤ 4) (he : e ≤ 4)
    {α10 : Nat → Nat} (hα : ∀ vc, 5 ≤ α10 vc ∧ α10 vc ≤ 9) :
    let link10 : List Nat := [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
    let bm := buildInSectorPure 10 link10 2 rules319.toList
    evalInstListLocal α10 bm.1 - evalInstListLocal α10 bm.2 ≤ (cp5Nat281 a b c dd e : Int) := by
  dsimp only
  let link10 : List Nat := [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5]
  by_cases hc2 : c = 2
  · subst hc2
    have hlen10 : link10.length = 10 := rfl
    have h59_10 : ∀ u < 10, 5 ≤ link10.getD u 0 ∧ link10.getD u 0 ≤ 9 := by
      intro u hu
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [link10]; try omega)
    have hchk : KarpPure281.checkOne5Gram (posSubCell319 10 7 (b + 5) (dd + 5))
        (negSubCell281 10 7 (b + 5) (dd + 5)) a b 2 dd e = true := by
      have haM : a ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hbM : b ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hdM : dd ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have heM : e ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp; omega
      have hkc := KarpPure319.karp319_c2_ok
      unfold KarpPure319.checkKarp319AtC2 at hkc
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hkc b hbM) dd hdM) a haM) e heM
    have hsec := sector319_tables_sound (d := 10) (i := 2) (by decide) hlen10 h59_10 hα (by decide)
    have hget1 : link10.getD ((2 + 10 - 1) % 10) 5 = b + 5 := rfl
    have hget2 : link10.getD 2 5 = 7 := rfl
    have hget3 : link10.getD ((2 + 1) % 10) 5 = dd + 5 := rfl
    dsimp only at hsec
    rw [hget1, hget2, hget3,
        getPosSub_buildPosSubTable319 (by decide) (by decide) (by omega) (by omega),
        getNegSub_buildNegSubTable281 (by decide) (by decide) (by omega) (by omega)] at hsec
    obtain ⟨hPosLe, hPosMut, _, hNegGe⟩ := hsec
    let v := valAt 10 link10 α10
    have hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9 := valAt_bounds hlen10 h59_10 hα
    have hdom0 : domSat v [] := fun k => ⟨inMask_31 (hv59 k).1 (hv59 k).2, Nat.le_refl 31⟩
    unfold KarpPure281.checkOne5Gram at hchk
    dsimp only at hchk
    have htP := tagClqs_sound 10 v (narrowShiftCliques 10 2 link10 (posSubCell319 10 7 (b + 5) (dd + 5))) hPosMut
    rcases htpEq : tagClqs 10 (narrowShiftCliques 10 2 link10 (posSubCell319 10 7 (b + 5) (dd + 5))) with ⟨smP, tcP⟩
    rw [htpEq] at htP hchk; dsimp only at htP hchk
    have hnegShift : ∀ (negOut : List OutRule) (negLB : Nat),
        (negLB : Int) + (evalOutList v negOut : Int) ≤
          evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules319.toList).2 →
        (if Nat.ble (sumClqsMaxT tcP 0) (cp5Nat281 a b 2 dd e + negLB) = true then true
         else
           let sec0 : SSecT := (0, smP, sumClqsMaxT tcP 0, tcP, 0, [])
           let ao0 := tagOut 10 negOut
           let (ao1, secs1) := match ao0 with | [] => (ao0, [sec0]) | _ => cancelOutInSigned ao0 [sec0]
           if Nat.ble (sumSSecUBs secs1 0) (cp5Nat281 a b 2 dd e + negLB) = true then true
           else solvePredBBSigned 10 false 0 (cp5Nat281 a b 2 dd e) 40 [] negLB ao1 secs1 []) = true →
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules319.toList).1 -
          evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules319.toList).2 ≤
          (cp5Nat281 a b 2 dd e : Int) := by
      intro negOut negLB hNegGe' hchk'
      have hPosLeV : evalInstListLocal α10 (buildInSectorPure 10 link10 2 rules319.toList).1 ≤
          (evalCliquesSum v (narrowShiftCliques 10 2 link10 (posSubCell319 10 7 (b + 5) (dd + 5))) : Int) := hPosLe
      have hclqLe : evalClqsT v tcP ≤ sumClqsMaxT tcP 0 := evalClqsT_le_sumClqsMaxT tcP htP.2
      by_cases hfast1 : Nat.ble (sumClqsMaxT tcP 0) (cp5Nat281 a b 2 dd e + negLB) = true
      · have hle := Nat.ble_eq.mp hfast1; rw [htP.1] at hclqLe; omega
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
            evalCliquesSum v (narrowShiftCliques 10 2 link10 (posSubCell319 10 7 (b + 5) (dd + 5))) + evalOutListT v ao1 := by
          have h3 := hco.2.2
          dsimp only [sec0, ao0] at h3
          simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false, Nat.add_zero] at h3
          rw [htP.1, htN.1] at h3; exact h3
        by_cases hfast2 : Nat.ble (sumSSecUBs secs1 0) (cp5Nat281 a b 2 dd e + negLB) = true
        · have hle := Nat.ble_eq.mp hfast2
          have hss := evalSSecsT_le_sumSSecUBs false v secs1 hco.2.1; omega
        · simp only [Bool.eq_false_iff.mpr hfast2, Bool.false_eq_true, ite_false] at hchk'
          have hbb := solvePredBBSigned_sound hv59 10 false 0 (cp5Nat281 a b 2 dd e) 40 [] negLB ao1 secs1 []
            hdom0 hco.1 hco.2.1 (fun _ h => by cases h) hchk'
          omega
    cases hnc : negSubCell281 10 7 (b + 5) (dd + 5) with
    | nil =>
        rw [hnc] at hNegGe hchk; dsimp only at hNegGe hchk
        exact hnegShift [] 0 hNegGe hchk
    | cons r0 rs0 =>
        rw [hnc] at hNegGe hchk; dsimp only at hNegGe hchk
        rcases hnp : narrowShiftNegToOut 10 2 link10 (r0 :: rs0) 0 with ⟨no, nlb⟩
        have hnp' : narrowShiftNegToOut 10 2 [a + 5, b + 5, 2 + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] (r0 :: rs0) 0 = (no, nlb) := hnp
        rw [hnp] at hNegGe; rw [hnp'] at hchk; dsimp only at hNegGe hchk
        exact hnegShift no nlb hNegGe hchk
  · rw [rules319_toList_eq_append, buildInSectorPure_append_583]
    have hnil : buildInSectorPure 10 link10 2 extra38 = ([], []) := by
      apply buildInSectorPure_nil_of_ne_nU_583
      intro p hp
      rw [(extra38_props hp).1]
      have h2 : link10.getD 2 0 = c + 5 := rfl
      rw [h2]; omega
    have h1 : (buildInSectorPure 10 link10 2 extra38).1 = [] := by rw [hnil]
    have h2 : (buildInSectorPure 10 link10 2 extra38).2 = [] := by rw [hnil]
    dsimp only; rw [h1, h2, List.append_nil, List.append_nil]
    exact karp_281_sector_bound_10 ha hb hc hd he hα

theorem buildInSectorPure_transfer_10_gen (ps : List Part3B) {d i : Nat} (hd9 : 9 ≤ d) (hi : i < d)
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
      evalInstListLocal α (buildInSectorPure d link i ps).1 =
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 ps).1 ∧
      evalInstListLocal α (buildInSectorPure d link i ps).2 =
        evalInstListLocal α10 (buildInSectorPure 10 link10 2 ps).2 := by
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
      rw [buildInSectorPure_cons_583, buildInSectorPure_cons_583]
      have hr := hruleEq p
      cases hfa : fitRulePure d link false i p <;>
      cases hfb : fitRulePure 10 link10 false 2 p <;>
      rw [hfa, hfb] at hr <;> dsimp only at hr ⊢
      · exact ih
      · by_cases hw : p.weight > 0 <;> simp [hw, evalInstListLocal, ← hr, ih.1, ih.2]
      · by_cases hw : p.weight > 0 <;> simp [hw, evalInstListLocal, hr, ih.1, ih.2]
      · by_cases hw : p.weight > 0 <;> simp [hw, evalInstListLocal, hr, ih.1, ih.2]
  exact hlist ps

theorem karp_319_sector_bound {d i : Nat} (hd9 : 9 ≤ d) (hi : i < d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    let bm := buildInSectorPure d link i rules319.toList
    evalInstListLocal α bm.1 - evalInstListLocal α bm.2 ≤
      (cp5Nat281
        (link.getD ((i + d - 2) % d) 0 - 5)
        (link.getD ((i + d - 1) % d) 0 - 5)
        (link.getD i 0 - 5)
        (link.getD ((i + 1) % d) 0 - 5)
        (link.getD ((i + 2) % d) 0 - 5) : Int) := by
  obtain ⟨α10, hα10, h1, h2⟩ := buildInSectorPure_transfer_10_gen rules319.toList hd9 hi hlen h59 hα
  have hd0 : 0 < d := by omega
  have h0 := h59 ((i + d - 2) % d) (Nat.mod_lt _ hd0)
  have h1' := h59 ((i + d - 1) % d) (Nat.mod_lt _ hd0)
  have h2' := h59 i hi
  have h3 := h59 ((i + 1) % d) (Nat.mod_lt _ hd0)
  have h4 := h59 ((i + 2) % d) (Nat.mod_lt _ hd0)
  have hk := karp_319_sector_bound_10 (a := link.getD ((i + d - 2) % d) 0 - 5)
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

theorem checkWordSignedDP_small_gen_sound {d : Nat} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    (ps : List Part3B)
    (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable)
    (embs : List EmbWildItem)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (houtS :
      (evalOutList (valAt d link α) outPos : Int) = evalInstListLocal α (buildOutAllPure d link ps).2 ∧
      (evalCliquesSum (valAt d link α) outNegClqs : Int) = evalInstListLocal α (buildOutAllPure d link ps).1 ∧
      SecMutex (valAt d link α) outNegClqs)
    (hsecS : ∀ i < d,
      let v := valAt d link α
      let lp := link.getD ((i + d - 1) % d) 5
      let L := link.getD i 5
      let ln := link.getD ((i + 1) % d) 5
      let posNar := narrowShiftCliques d i link (getPosSub posTbl L lp ln)
      let negCell := getNegSub negTbl L lp ln
      let negP := match negCell with | [] => ([], 0) | _ => narrowShiftNegToOut d i link negCell 0
      let bm := buildInSectorPure d link i ps
      evalInstListLocal α bm.1 ≤ (evalCliquesSum v posNar : Int) ∧
      SecMutex v posNar ∧
      ((negP.2 + evalOutList v negP.1) : Int) ≤ evalInstListLocal α bm.2)
    (hPos : 0 < 20 * (6 - (d : Int)) +
      (evalInstListLocal α (buildUbGen ps d link).1 -
       evalInstListLocal α (buildUbGen ps d link).2))
    (hWord : checkWordSignedDP d outPos outNegClqs posTbl negTbl (embs.map entryOfEmbItem) link = true) :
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
    have hu_len : u < link.length := by omega
    rw [getIv_eq_getD]
    simp only [spBox, List.getD, List.getElem?_map, List.getElem?_eq_getElem hu_len, Option.map_some, Option.getD_some]
    rw [hvSp u hu]; simp [List.getD, List.getElem?_eq_getElem hu_len]
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu_len : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu_len]
  have hgetNatD : ∀ (l : List Nat) (u dflt : Nat), getNatD l u dflt = l.getD u dflt := by
    intro l; induction l with
    | nil => intro u dflt; simp [getNatD]
    | cons x xs ih => intro u dflt; cases u <;> simp [getNatD, ih]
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
  have hL : Nat.ble 9 d = false := Bool.eq_false_iff.mpr fun hc => absurd (Nat.ble_eq.mp hc) (by omega)
  rw [hL] at hWord; dsimp only at hWord
  have hnarO := initNarrowOut_sound hspV outPos 0
  rcases hnoEq : initNarrowOut d spBox outPos 0 with ⟨aoP0, accP0⟩
  rw [hnoEq] at hnarO hWord; dsimp only at hnarO hWord
  have hbuildS : ∀ (rem : Nat) (aoAcc : List OutRule) (lbAcc : Nat) (secAcc : List SSecT), rem ≤ d →
      AllSSecsOk d false v secAcc →
      let p := checkWordSignedDP.buildSmallSecs d posTbl negTbl link rem aoAcc lbAcc secAcc
      AllSSecsOk d false v p.2.2 ∧
      evalInstListLocal α (buildInAllGen ps d link ((List.range d).drop (d - rem))).1 +
        (evalSSecsT false v secAcc : Int) ≤ (evalSSecsT false v p.2.2 : Int) ∧
      (p.2.1 : Int) + (evalOutList v p.1 : Int) ≤
        (lbAcc : Int) + (evalOutList v aoAcc : Int) +
        evalInstListLocal α (buildInAllGen ps d link ((List.range d).drop (d - rem))).2 := by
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
          refine ⟨by rw [hgetNatD, hget5 _ him1],
                  by rw [hgetNatD, hget5 i hi],
                  by rw [hgetNatD, hget5 _ hip1]⟩
        rw [hgetEqs.1, hgetEqs.2.1, hgetEqs.2.2]
        have hsec := hsecS i hi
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
        have htP := tagClqs_sound d v (narrowShiftCliques d (d - 1 - r) link (getPosSub posTbl (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0))) hsec.2.1
        rcases htpEq : tagClqs d (narrowShiftCliques d (d - 1 - r) link (getPosSub posTbl (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0))) with ⟨sm, tc⟩
        rw [htpEq] at htP; dsimp only at htP ⊢
        let secI : SSecT := (0, sm, sumClqsMaxT tc 0, tc, 0, [])
        have haccOk_next : AllSSecsOk d false v (secI :: secAcc) := by
          intro s hs; rcases List.mem_cons.mp hs with rfl | hsr
          · exact ⟨htP.2, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), rfl⟩
          · exact haccOk s hsr
        have hfinishStep : ∀ (o1 : List OutRule) (lb1 : Nat),
            (lb1 : Int) + (evalOutList v o1 : Int) ≤
              (lbAcc : Int) + evalInstListLocal α (buildInSectorPure d link i ps).2 →
            let p := checkWordSignedDP.buildSmallSecs d posTbl negTbl link r (o1 ++ aoAcc) lb1 (secI :: secAcc)
            AllSSecsOk d false v p.2.2 ∧
            evalInstListLocal α (buildInAllGen ps d link ((List.range d).drop (d - (r + 1)))).1 +
              (evalSSecsT false v secAcc : Int) ≤ (evalSSecsT false v p.2.2 : Int) ∧
            (p.2.1 : Int) + (evalOutList v p.1 : Int) ≤
              (lbAcc : Int) + (evalOutList v aoAcc : Int) +
              evalInstListLocal α (buildInAllGen ps d link ((List.range d).drop (d - (r + 1)))).2 := by
          intro o1 lb1 ho1Bound
          have ihRec := ih (o1 ++ aoAcc) lb1 (secI :: secAcc) (by omega) haccOk_next
          dsimp only at ihRec ⊢
          refine ⟨ihRec.1, ?_, ?_⟩
          · rw [hdrop]; unfold buildInAllGen; simp only [evalInstListLocal_append]
            have h1 := ihRec.2.1
            have h2 : evalInstListLocal α (buildInSectorPure d link i ps).1 ≤ (evalClqsT v tc : Int) := by
              rw [htP.1]; exact hsec.1
            dsimp only [secI] at h1 ⊢
            simp only [evalSSecsT, evalSSecT, Bool.false_eq_true, ite_false] at h1
            omega
          · rw [hdrop]; unfold buildInAllGen; simp only [evalInstListLocal_append]
            have h1 := ihRec.2.2; simp only [evalOutList_append_583] at h1; omega
        have hsecNeg := hsec.2.2
        cases hn : getNegSub negTbl (link.getD (d - 1 - r) 0) (link.getD (((d - 1 - r) + d - 1) % d) 0) (link.getD (((d - 1 - r) + 1) % d) 0) with
        | nil =>
            dsimp only
            have hn_eq : getNegSub negTbl (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) = [] := hn
            rw [hn_eq] at hsecNeg; dsimp only at hsecNeg
            simp only [evalOutList] at hsecNeg
            exact hfinishStep [] lbAcc (by simp only [evalOutList]; omega)
        | cons r0 rs0 =>
            dsimp only
            have hn_eq : getNegSub negTbl (link.getD i 0) (link.getD ((i + d - 1) % d) 0) (link.getD ((i + 1) % d) 0) = r0 :: rs0 := hn
            rw [hn_eq] at hsecNeg; dsimp only at hsecNeg
            have hadd := hnegShiftAdd (r0 :: rs0) lbAcc
            have h4 : (((narrowShiftNegToOut d i link (r0 :: rs0) 0).2 + evalOutList v (narrowShiftNegToOut d i link (r0 :: rs0) 0).1 : Nat) : Int) ≤
                evalInstListLocal α (buildInSectorPure d link i ps).2 := hsecNeg
            rcases hns : narrowShiftNegToOut d (d - 1 - r) link (r0 :: rs0) lbAcc with ⟨o1, lb1⟩
            rw [hns] at hadd; dsimp only at hadd ⊢
            exact hfinishStep o1 lb1 (by rw [hadd.1, hadd.2]; omega)
  have hbS := hbuildS d aoP0 accP0 [] (Nat.le_refl d) (fun _ h => by cases h)
  rcases hbsEq : checkWordSignedDP.buildSmallSecs d posTbl negTbl link d aoP0 accP0 [] with ⟨ao0, acc0, secsPos⟩
  rw [hbsEq] at hbS hWord; dsimp only at hbS hWord
  have hnarNegOut := initNarrowCliquesInSec_sound hspV outNegClqs
  have hmutNegOut := initNarrowCliquesInSec_mutex hspV houtS.2.2
  let outNegNar := initNarrowCliquesInSec d spBox outNegClqs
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
  have hnetSmall : evalInstListLocal α (buildUbGen ps d link).1 -
      evalInstListLocal α (buildUbGen ps d link).2 ≤
      (evalSSecsT false v secs0 : Int) - ((acc0 + evalOutList v ao0) : Int) := by
    unfold buildUbGen
    have hcondT : (5 ≤ d && d ≤ 8) = true := by simp [hd5, hd8]
    simp only [hcondT, ite_true, evalInstListLocal_append]
    have h1 : (evalOutList v outPos : Int) = evalInstListLocal α (buildOutAllPure d link ps).2 := houtS.1
    have h2 : (evalCliquesSum v outNegClqs : Int) = evalInstListLocal α (buildOutAllPure d link ps).1 := houtS.2.1
    have hdd : (List.range d).drop (d - d) = List.range d := by simp
    have h3a : evalInstListLocal α (buildInAllGen ps d link (List.range d)).1 ≤ (evalSSecsT false v secsPos : Int) := by
      have h := hbS.2.1; rw [hdd] at h; have h0 : evalSSecsT false v [] = 0 := rfl; rw [h0] at h; omega
    have h3b : (acc0 : Int) + (evalOutList v ao0 : Int) ≤
        (accP0 : Int) + (evalOutList v aoP0 : Int) + evalInstListLocal α (buildInAllGen ps d link (List.range d)).2 := by
      have h := hbS.2.2; rw [hdd] at h; exact h
    have h4 : (evalSSecsT false v secs0 : Int) = (evalSSecsT false v secsPos : Int) + (evalCliquesSum v (initNarrowCliquesInSec d spBox outNegClqs) : Int) := hsecs0Ok.2
    have h5 : evalInstListLocal α (buildOutAllPure d link ps).1 ≤ (evalCliquesSum v (initNarrowCliquesInSec d spBox outNegClqs) : Int) := by omega
    have h6 : (accP0 : Int) + (evalOutList v aoP0 : Int) = evalInstListLocal α (buildOutAllPure d link ps).2 := by omega
    omega
  let needBonus := if Nat.beq d 5 then 20 else 0
  let threshBase := if Nat.ble 6 d then 20 * (d - 6) else 0
  have hPosNat : (threshBase : Int) + ((acc0 + evalOutList v ao0) : Int) <
      (needBonus : Int) + (evalSSecsT false v secs0 : Int) := by
    by_cases hd5eq : d = 5
    · subst hd5eq; dsimp [needBonus, threshBase]; omega
    · have h5f : Nat.beq d 5 = false := nat_beq_false_583 hd5eq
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
      have hcoEq2 : (match tagOut d ao0 with | [] => (tagOut d ao0, secs0) | _ => cancelOutInSigned (tagOut d ao0) secs0) = (ao1, secs1) := hcoEq
      rw [hcoEq] at hco; rw [hcoEq2] at hWord; dsimp only at hco hWord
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


theorem checkWordSignedDP_319_sound {d : Nat} (hd7 : 7 ≤ d) (hd14 : d ≤ 14)
    (embs : List EmbWildItem)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < 20 * (6 - (d : Int)) +
      (evalInstListLocal α (buildUbGen rules319.toList d link).1 -
       evalInstListLocal α (buildUbGen rules319.toList d link).2))
    (hWord : checkWordSignedDP d (outPos319 d) (outNegClq281 d)
      (buildPosSubTable319 d) (buildNegSubTable281 d) (embs.map entryOfEmbItem) link = true) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have hd5 : 5 ≤ d := by omega
  by_cases hd9 : 9 ≤ d
  · let v := valAt d link α
    let spBox := link.map fun x => (x, x)
    have hd0 : 0 < d := by omega
    have hvSp : ∀ u < d, v u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
    have hv59 : ∀ k, 5 ≤ v k ∧ v k ≤ 9 := valAt_bounds hlen h59 hα
    have hdom0 : domSat v [] := fun k => ⟨inMask_31 (hv59 k).1 (hv59 k).2, Nat.le_refl 31⟩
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
    unfold checkWordSignedDP at hWord; dsimp only at hWord
    have hL : Nat.ble 9 d = true := Nat.ble_eq.mpr hd9
    have h6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    have h5f : Nat.beq d 5 = false := nat_beq_false_583 (by omega)
    simp only [hL, h6, h5f, ite_true, Bool.false_eq_true, ite_false] at hWord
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
      have hbuild : ∀ (rem : Nat) (accS : List SSecT) (accOff : Nat), rem ≤ d →
          AllSSecsOk d true v accS →
          let p := checkWordSignedDP.buildLargeSecs d (buildPosSubTable319 d) (buildNegSubTable281 d) link rem accS accOff
          AllSSecsOk d true v p.1 ∧
          (evalInstListLocal α (buildInAllGen rules319.toList d link ((List.range d).drop (d - rem))).1 -
           evalInstListLocal α (buildInAllGen rules319.toList d link ((List.range d).drop (d - rem))).2) +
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
          unfold checkWordSignedDP.buildLargeSecs; dsimp only
          have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
          have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
          have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
          have hip2 : (i + 2) % d < d := Nat.mod_lt _ hd0
          have hsec := sector319_tables_sound hd5 hlen h59 hα hi
          let lp := link.getD ((i + d - 1) % d) 0
          let L := link.getD i 0
          let ln := link.getD ((i + 1) % d) 0
          have hPosProps : (∀ clq ∈ getPosSub (buildPosSubTable319 d) L lp ln, ∀ r ∈ clq, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) ∧
              SecMutex (shiftVal d i v) (getPosSub (buildPosSubTable319 d) L lp ln) ∧
              (∀ r ∈ getNegSub (buildNegSubTable281 d) L lp ln, ∀ cs ∈ r.2, ∀ c ∈ cs, c.1 < 5 * d) := by
            have hL59 := h59 i hi; have hlp59 := h59 _ him1; have hln59 := h59 _ hip1
            by_cases hL9 : L = 9
            · rw [hL9]; simp [getPosSub, getNegSub, SecMutex]
            · have hL8 : L ≤ 8 := by omega
              rw [getPosSub_buildPosSubTable319 hL59.1 hL8 hlp59 hln59,
                  getNegSub_buildNegSubTable281 hL59.1 hL8 hlp59 hln59]
              have hv0_0 : shiftVal d i v 0 = L := by rw [shiftVal_spoke hd0, Nat.zero_add, Nat.mod_eq_of_lt hi, hvSp i hi]
              have hv0_1 : shiftVal d i v 1 = ln := by rw [shiftVal_spoke (by omega), show 1 + i = i + 1 by omega, hvSp _ hip1]
              have hv0_m1 : shiftVal d i v (d - 1) = lp := by rw [shiftVal_spoke (by omega), show d - 1 + i = i + d - 1 by omega, hvSp _ him1]
              have hcol := collapseR2Rules_sound (v1 := valAtR2 d link i α) (v2 := shiftVal d i v)
                (fun k hk => valAtR2_lt_5d hk) (narrowInSec3 d lp L ln (rawPos319 d L))
              have hnarN := narrowInSec3_sound hv0_0 hv0_1 hv0_m1 (rawNeg281 d L)
              refine ⟨buildMutexCliques_lt hcol.2, buildMutexCliques_mutex _ _, ?_⟩
              intro r hr cs hcs c hc
              obtain ⟨r0, hr0, cs0, hcs0, hc0⟩ := hnarN.2 r hr cs hcs c hc
              rw [rawNeg281, List.mem_filterMap] at hr0
              obtain ⟨p, _, hcomp⟩ := hr0
              exact compileInAtDegSigned_neg_lt hd5 (by omega) p hcomp cs0 hcs0 c hc0
          let capI := cp5Nat281 (link.getD ((i + d - 2) % d) 0 - 5) (lp - 5) (L - 5) (ln - 5) (link.getD ((i + 2) % d) 0 - 5)
          have hmk := mkLargeSecSigned_sound hd0 hi hlen capI
            (getPosSub (buildPosSubTable319 d) L lp ln) (getNegSub (buildNegSubTable281 d) L lp ln)
            hPosProps.1 hPosProps.2.1 hPosProps.2.2
          have hgetEqs : getNatD link ((i + d - 2) % d) 5 = link.getD ((i + d - 2) % d) 0 ∧
              getNatD link ((i + d - 1) % d) 5 = lp ∧ getNatD link i 5 = L ∧
              getNatD link ((i + 1) % d) 5 = ln ∧ getNatD link ((i + 2) % d) 5 = link.getD ((i + 2) % d) 0 := by
            refine ⟨by rw [getNatD_eq_getD_583, hget5 _ him2],
                    by rw [getNatD_eq_getD_583, hget5 _ him1],
                    by rw [getNatD_eq_getD_583, hget5 i hi],
                    by rw [getNatD_eq_getD_583, hget5 _ hip1],
                    by rw [getNatD_eq_getD_583, hget5 _ hip2]⟩
          rw [hgetEqs.1, hgetEqs.2.1, hgetEqs.2.2.1, hgetEqs.2.2.2.1, hgetEqs.2.2.2.2]
          rcases hmkEq : mkLargeSecSigned d i link capI
              (getPosSub (buildPosSubTable319 d) L lp ln) (getNegSub (buildNegSubTable281 d) L lp ln) with ⟨sI, offI⟩
          rw [hmkEq] at hmk; dsimp only at hmk ⊢
          have haccOk' : AllSSecsOk d true v (sI :: accS) := by
            intro s hs; rcases List.mem_cons.mp hs with rfl | hsr
            · exact hmk.1
            · exact haccOk s hsr
          have ihRec := ih (sI :: accS) (accOff + offI) (by omega) haccOk'
          dsimp only at ihRec ⊢
          refine ⟨ihRec.1, ?_⟩
          rw [hdrop]; unfold buildInAllGen; simp only [evalInstListLocal_append]
          have hsec' : evalInstListLocal α (buildInSectorPure d link i rules319.toList).1 ≤
              (evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable319 d) L lp ln)) : Int) ∧
              ((match getNegSub (buildNegSubTable281 d) L lp ln with
                | [] => ([], 0)
                | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
               evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                | [] => ([], 0)
                | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int) ≤
              evalInstListLocal α (buildInSectorPure d link i rules319.toList).2 := by
            dsimp only at hsec
            rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at hsec
            exact ⟨hsec.1, hsec.2.2.2⟩
          have hcapI : evalInstListLocal α (buildInSectorPure d link i rules319.toList).1 -
              evalInstListLocal α (buildInSectorPure d link i rules319.toList).2 ≤ (capI : Int) :=
            karp_319_sector_bound hd9 hi hlen h59 hα
          have hnetI : evalInstListLocal α (buildInSectorPure d link i rules319.toList).1 -
              evalInstListLocal α (buildInSectorPure d link i rules319.toList).2 + (offI : Int) ≤
              (evalSSecT true v sI : Int) := by
            have hle1 : evalInstListLocal α (buildInSectorPure d link i rules319.toList).1 -
                evalInstListLocal α (buildInSectorPure d link i rules319.toList).2 ≤
                min ((evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable319 d) L lp ln)) : Int) -
                     ((match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
                      evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int))
                    (capI : Int) := by
              have h1 := hsec'.1; have h2 := hsec'.2
              exact Int.le_min.mpr ⟨by omega, hcapI⟩
            have h3 : min ((evalCliquesSum v (narrowShiftCliques d i link (getPosSub (buildPosSubTable319 d) L lp ln)) : Int) -
                     ((match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).2 +
                      evalOutList v (match getNegSub (buildNegSubTable281 d) L lp ln with
                       | [] => ([], 0)
                       | _ => narrowShiftNegToOut d i link (getNegSub (buildNegSubTable281 d) L lp ln) 0).1 : Int))
                    (capI : Int) + (offI : Int) ≤ (evalSSecT true v sI : Int) := by
              have hmk2 := hmk.2
              dsimp only [v]
              cases hneg : getNegSub (buildNegSubTable281 d) L lp ln with
              | nil => rw [hneg] at hmk2; simp only [Int.natCast_add] at hmk2; exact hmk2
              | cons r0 rs0 => rw [hneg] at hmk2; simp only [Int.natCast_add] at hmk2; exact hmk2
            omega
          have hrec2 := ihRec.2; simp only [evalSSecsT] at hrec2; omega
      have hb0 := hbuild d [] 0 (Nat.le_refl d) (fun _ h => by cases h)
      rcases hbe : checkWordSignedDP.buildLargeSecs d (buildPosSubTable319 d) (buildNegSubTable281 d) link d [] 0 with ⟨secs0, totShift⟩
      rw [hbe] at hb0 hWord; dsimp only at hb0 hWord
      have hubLarge : evalInstListLocal α (buildUbGen rules319.toList d link).1 -
          evalInstListLocal α (buildUbGen rules319.toList d link).2 + (totShift : Int) ≤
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
  · have hd8 : d ≤ 8 := by omega
    exact checkWordSignedDP_small_gen_sound hd5 hd8 rules319.toList
      (outPos319 d) (outNegClq281 d) (buildPosSubTable319 d) (buildNegSubTable281 d) embs
      hlen h59 hα (out319_sound hd5 hd8 hlen h59 hα)
      (fun i hi => by
        have hs := sector319_tables_sound hd5 hlen h59 hα hi
        exact ⟨hs.1, hs.2.1, hs.2.2.2⟩)
      hPos hWord

attribute [local irreducible] outPos319 buildPosSubTable319 outNegClq281 buildNegSubTable281 rules319

/-- **Master Pure-Kernel `7 ≤ d ≤ 14` Signed Circular FST DP Extraction Theorem (`rules319`, `583` Configs)**. -/
theorem signedH9_extract_319 {d : Nat} (hd7 : 7 ≤ d) (hd14 : d ≤ 14)
    (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable) (embs : List EmbWildItem)
    (hOutPos : (outPos319 d == outPos) = true)
    (hOutNeg : (outNegClq281 d == outNegClqs) = true)
    (hPosTbl : beqPosSubTable (buildPosSubTable319 d) posTbl = true)
    (hNegTbl : beqNegSubTable (buildNegSubTable281 d) negTbl = true)
    (hDP : checkDegSignedDP d outPos outNegClqs posTbl negTbl embs = true)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < 20 * (6 - (d : Int)) +
      (evalInstListLocal α (buildUbGen rules319.toList d link).1 -
       evalInstListLocal α (buildUbGen rules319.toList d link).2)) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have h1 : outPos319 d = outPos := beq_iff_eq.mp hOutPos
  have h2 : outNegClq281 d = outNegClqs := eq_of_beq_inClique_list hOutNeg
  have h3 : buildPosSubTable319 d = posTbl := eq_of_beq_posSubTable hPosTbl
  have h4 : buildNegSubTable281 d = negTbl := eq_of_beq_negSubTable hNegTbl
  subst h1; subst h2; subst h3; subst h4
  have hd0 : 0 < d := by omega
  have hd5 : 5 ≤ d := by omega
  have hget5 : ∀ u < d, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have hcp : 8 ≤ d → (if Nat.ble 6 d then 20 * (d - 6) else 0) < cp3PrefixSum281 d link d := by
    intro hd8
    have hb6 : Nat.ble 6 d = true := Nat.ble_eq.mpr (by omega)
    simp only [hb6, ite_true]
    have hsecSum : ∀ n ≤ d,
        evalInstListLocal α (buildInAllGen rules319.toList d link (List.range n)).1 -
        evalInstListLocal α (buildInAllGen rules319.toList d link (List.range n)).2 ≤
          (cp3PrefixSum281 d link n : Int) := by
      intro n; induction n with
      | zero => intro _; simp [buildInAllGen, evalInstListLocal, cp3PrefixSum281]
      | succ k ih =>
        intro hk
        rw [List.range_succ, buildInAllGen_append_583]
        simp only [evalInstListLocal_append, buildInAllGen, List.append_nil, cp3PrefixSum281]
        have hkLt : k < d := by omega
        have him1 : (k + d - 1) % d < d := Nat.mod_lt _ hd0
        have hip1 : (k + 1) % d < d := Nat.mod_lt _ hd0
        have hterm : evalInstListLocal α (buildInSectorPure d link k rules319.toList).1 -
            evalInstListLocal α (buildInSectorPure d link k rules319.toList).2 ≤
            (cp3Term281 d link k : Int) := by
          unfold cp3Term281
          rw [hget5 _ him1, hget5 k hkLt, hget5 _ hip1]
          by_cases hd9 : 9 ≤ d
          · have hne8 : Nat.beq d 8 = false := nat_beq_false_583 (by omega)
            unfold cp3ForDeg281; simp only [hne8, Bool.false_eq_true, ite_false]
            have hkp := karp_319_sector_bound hd9 hkLt hlen h59 hα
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
            have hsec := sector319_tables_sound (d := 8) (i := k) (by decide) hlen h59 hα hkLt
            dsimp only at hsec
            rw [hget5 _ him1, hget5 k hkLt, hget5 _ hip1] at hsec
            have hneg0 : 0 ≤ evalInstListLocal α (buildInSectorPure 8 link k rules319.toList).2 := by
              have h4 := hsec.2.2.2; omega
            have htab := cp3_deg8_319_table_ok
            unfold checkCp3Deg8_319 at htab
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
      have hout := out319_sound (d := 8) (by decide) (by decide) hlen h59 hα
      have htab := cp3_deg8_319_table_ok
      unfold checkCp3Deg8_319 at htab
      rw [Bool.and_eq_true] at htab
      have hnegOutNil : outNegClq281 8 = [] := by
        cases h : outNegClq281 8 with | nil => rfl | cons _ _ => rw [h] at htab; cases htab.1
      rw [hnegOutNil] at hout
      simp only [evalCliquesSum] at hout
      have hposOut0 : 0 ≤ evalInstListLocal α (buildOutAllPure 8 link rules319.toList).2 := by omega
      have hnegOut0 : evalInstListLocal α (buildOutAllPure 8 link rules319.toList).1 ≤ 0 := by omega
      omega
  have hWord : checkWordSignedDP d (outPos319 d) (outNegClq281 d)
      (buildPosSubTable319 d) (buildNegSubTable281 d) (embs.map entryOfEmbItem) link = true := by
    unfold checkDegSignedDP at hDP
    have h0 := enumDegSignedDPAux_sound (outPos := outPos319 d) (outNegClqs := outNegClq281 d)
      (posTbl := buildPosSubTable319 d) (negTbl := buildNegSubTable281 d)
      (embEntries := embs.map entryOfEmbItem) (by omega : 2 ≤ d) hlen h59 hcan hcp d (Nat.le_refl d)
    simp only [Nat.sub_self, List.take_zero, cp3MidSum281, ite_self] at h0
    exact h0 hDP
  exact checkWordSignedDP_319_sound hd7 hd14 embs hlen h59 hα hPos hWord

end Route2Sub583
