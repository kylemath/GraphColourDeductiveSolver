import SignedH9CoreSoundness586
import Rules293Data
import Active584Data

/-!
# SignedH9CoreSoundness584Deg7: Pure-Kernel (`Init`-Only) `d = 7` Soundness for `rules293`

Reuses all generic `Init`-only compilation, R2-collapse, 2-D sub-bucketing, and `solvePredBBSigned`
soundness theorems from `SignedH9CoreSoundness586` to prove `signedH9_extract_293_deg7` (`d = 7`,
`rules293 = rules281 ++ extra12_77`) in ~200 lines with ZERO `sorry` and ZERO `native_decide`.
-/

namespace Route2Sub584

open DampedB2Core H9CircularDP DischargingExec DischargingPure Route1Proto586 SignedH9DP586

set_option maxHeartbeats 2000000

theorem rules293_mem_valid : ∀ p ∈ rules293.toList, validRulePure p = true := by
  rw [rules293_toList_eq_append]
  intro p hp
  rcases List.mem_append.mp hp with h281 | h12
  · exact SignedH9DP586.rules281_mem_valid p h281
  · have h77 := extra12_mem_only77 p h12
    unfold ruleOnly77 at h77
    simp only [Bool.and_eq_true] at h77
    exact h77.1.1.2

private theorem nat_beq_false_584 {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)

private theorem evalOutList_append_584 (v : Nat → Nat) :
    ∀ a b : List OutRule, evalOutList v (a ++ b) = evalOutList v a + evalOutList v b
  | [], _ => by simp [evalOutList]
  | (w, cs) :: rest, b => by
      simp only [List.cons_append, evalOutList, evalOutList_append_584 v rest b]; omega

private theorem buildOutAllPure_append_584 (d : Nat) (link : List Nat) (a b : List Part3B) :
    buildOutAllPure d link (a ++ b) =
      ((buildOutAllPure d link a).1 ++ (buildOutAllPure d link b).1,
       (buildOutAllPure d link a).2 ++ (buildOutAllPure d link b).2) := by
  induction a with
  | nil => simp [buildOutAllPure]
  | cons p rest ih =>
      simp only [List.cons_append, buildOutAllPure, ih, List.append_assoc]

private theorem buildInSectorPure_cons_584 (d : Nat) (link : List Nat) (i : Nat) (p : Part3B) (ps : List Part3B) :
    buildInSectorPure d link i (p :: ps) =
      let (pl, ml) := buildInSectorPure d link i ps
      match fitRulePure d link false i p with
      | none => (pl, ml)
      | some cs =>
        if p.weight > 0 then ({ conds := cs, hubW := (i : Int), weight := p.weight } :: pl, ml)
        else (pl, { conds := cs, hubW := (i : Int), weight := -p.weight } :: ml) := rfl

private theorem buildInSectorPure_append_584 (d : Nat) (link : List Nat) (i : Nat) (a b : List Part3B) :
    buildInSectorPure d link i (a ++ b) =
      ((buildInSectorPure d link i a).1 ++ (buildInSectorPure d link i b).1,
       (buildInSectorPure d link i a).2 ++ (buildInSectorPure d link i b).2) := by
  induction a with
  | nil => simp [buildInSectorPure]
  | cons p rest ih =>
      rw [List.cons_append, buildInSectorPure_cons_584, buildInSectorPure_cons_584, ih]
      cases fitRulePure d link false i p with
      | none => simp
      | some cs => by_cases hp : p.weight > 0 <;> simp [hp]

private theorem buildInSectorPure_nil_of_ne_nU_584 (d : Nat) (link : List Nat) (i : Nat) (ps : List Part3B)
    (hne : ∀ p ∈ ps, p.nU ≠ link.getD i 0) :
    buildInSectorPure d link i ps = ([], []) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      rw [buildInSectorPure_cons_584, ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      have hf : fitRulePure d link false i p = none := by
        have hne' : p.nU ≠ link.getD i 0 := hne p List.mem_cons_self
        unfold fitRulePure; split
        · rfl
        · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ite_eq_right_iff]
          intro ⟨_, hEq⟩
          exact absurd hEq hne'
      simp [hf]

private theorem extra12_props {p : Part3B} (hp : p ∈ extra12_77) :
    p.nU = 7 ∧ isPosWeight p.weight = true ∧ validRulePure p = true := by
  have h := extra12_mem_only77 p hp
  unfold ruleOnly77 at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

attribute [local irreducible]
  Route1Proto586.rulesPos5 Route1Proto586.rulesNeg5
  Route1Proto586.rulesPos6 Route1Proto586.rulesNeg6
  Route1Proto586.rulesPos7 Route1Proto586.rulesNeg7
  Route1Proto586.rulesPos8 Route2Sub584.schemasExtraPos7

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
      rw [List.flatMap_cons, evalOutList_append_584, evalInstListLocal_append, hs1, ih1]
      exact ⟨rfl, by omega⟩

theorem out293_deg7_sound {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    (evalOutList (valAt 7 link α) outPos293_7 : Int) =
      evalInstListLocal α (buildOutAllPure 7 link rules293.toList).2 ∧
    (evalCliquesSum (valAt 7 link α) (outNegClq281 7) : Int) =
      evalInstListLocal α (buildOutAllPure 7 link rules293.toList).1 ∧
    SecMutex (valAt 7 link α) (outNegClq281 7) := by
  have h281 := out281_sound (d := 7) (by decide) (by decide) hlen h59 hα
  have hex := compileOutExtraPos_sound hlen h59 hα extra12_77 (fun p hp => (extra12_props hp).2.1)
  rw [rules293_toList_eq_append, buildOutAllPure_append_584]
  dsimp only
  rw [hex.1, List.append_nil, evalInstListLocal_append]
  unfold outPos293_7
  rw [evalOutList_append_584]
  refine ⟨?_, h281.2.1, h281.2.2⟩
  omega

private theorem buildInSectorPure_pos_le_raw_584 {i L : Nat}
    {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < 7) (hLi : link.getD i 0 = L) (ps : List Part3B)
    (hval : ∀ p ∈ ps, validRulePure p = true)
    (hpos : ∀ p ∈ ps, isPosWeight p.weight = true) :
    (buildInSectorPure 7 link i ps).2 = [] ∧
    evalInstListLocal α (buildInSectorPure 7 link i ps).1 ≤
      (evalInSec (valAtR2 7 link i α) (ps.filterMap (compileInAtDegSigned 7 0 L true)) : Int) := by
  induction ps with
  | nil => simp [buildInSectorPure, evalInstListLocal, evalInSec]
  | cons p rest ih =>
      have hpV := hval p List.mem_cons_self
      have hpP := hpos p List.mem_cons_self
      obtain ⟨hwPos, _, _⟩ := isPosWeight_spec hpP
      obtain ⟨ih1, ih2⟩ := ih (fun q hq => hval q (List.mem_cons_of_mem _ hq))
                              (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      unfold buildInSectorPure
      rcases hbs : buildInSectorPure 7 link i rest with ⟨pl, ml⟩
      rw [hbs] at ih1 ih2; dsimp only at ih1 ih2 ⊢
      simp only [List.filterMap_cons]
      cases hfit : fitRulePure 7 link false i p with
      | none =>
          refine ⟨ih1, ?_⟩
          cases compileInAtDegSigned 7 0 L true p with
          | none => exact ih2
          | some r => simp only [evalInSec]; omega
      | some fcs =>
          simp only [hwPos, ite_true, evalInstListLocal]
          refine ⟨ih1, ?_⟩
          by_cases hsat : condsSatPureLocal α fcs = true
          · obtain ⟨_, _, brs, hcomp, hwEq, hbrs⟩ :=
              compileInAtDegSigned_pos_sound (d := 7) (by decide) hlen h59 hα hi hLi hpV hpP hfit hsat
            rw [hcomp]; simp only [evalInSec, hsat, hbrs, ite_true]; omega
          · simp only [Bool.eq_false_iff.mpr hsat, Bool.false_eq_true, ite_false]
            cases compileInAtDegSigned 7 0 L true p with
            | none => dsimp only; omega
            | some r => simp only [evalInSec]; omega

private theorem evalInSec_append_584 (v : Nat → Nat) :
    ∀ a b : List InRule, evalInSec v (a ++ b) = evalInSec v a + evalInSec v b
  | [], _ => by simp [evalInSec]
  | (w, brs) :: rest, b => by
      simp only [List.cons_append, evalInSec, evalInSec_append_584 v rest b]; omega

private theorem getVec5_mkVec5_584 {α : Type} (f : Nat → α) {x : Nat} (h5 : 5 ≤ x) (h9 : x ≤ 9) :
    getVec5 (mkVec5 f) x = f x := by
  rcases (show x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem buildInSectorPure_neg_fst_nil (link : List Nat) (i : Nat) :
    ∀ (ps : List Part3B), (∀ p ∈ ps, isNegWeight p.weight = true) →
      (buildInSectorPure 7 link i ps).1 = []
  | [], _ => rfl
  | p :: rest, hneg => by
      have hwN : ¬ (p.weight > 0) := by have := (isNegWeight_spec (hneg p List.mem_cons_self)).1; omega
      rw [buildInSectorPure_cons_584]
      rcases hbs : buildInSectorPure 7 link i rest with ⟨pl, ml⟩
      have hp0 : pl = [] := by
        rw [← buildInSectorPure_neg_fst_nil link i rest (fun q hq => hneg q (List.mem_cons_of_mem _ hq)), hbs]
      subst hp0
      cases fitRulePure 7 link false i p <;> simp [hwN]

theorem sector293_deg7_tables_sound {i : Nat}
    {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < 7) :
    let v := valAt 7 link α
    let lp := link.getD ((i + 7 - 1) % 7) 5
    let L := link.getD i 5
    let ln := link.getD ((i + 1) % 7) 5
    let posCell := getPosSub buildPosSubTable293_7 L lp ln
    let negCell := getNegSub (buildNegSubTable281 7) L lp ln
    let posNar := narrowShiftCliques 7 i link posCell
    let negP := match negCell with | [] => ([], 0) | _ => narrowShiftNegToOut 7 i link negCell 0
    let bm := buildInSectorPure 7 link i rules293.toList
    evalInstListLocal α bm.1 ≤ (evalCliquesSum v posNar : Int) ∧
    SecMutex v posNar ∧
    ((negP.2 + evalOutList v negP.1) : Int) ≤ evalInstListLocal α bm.2 := by
  dsimp only
  have him1 : (i + 7 - 1) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hip1 : (i + 1) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hget5 : ∀ u < 7, link.getD u 5 = link.getD u 0 := by
    intro u hu; have hu' : u < link.length := by omega
    simp [List.getD, List.getElem?_eq_getElem hu']
  have h281 := sector281_tables_sound (d := 7) (i := i) (by decide) hlen h59 hα hi
  dsimp only at h281
  rw [hget5 _ him1, hget5 i hi, hget5 _ hip1] at h281 ⊢
  rw [rules293_toList_eq_append, buildInSectorPure_append_584]
  dsimp only
  have hL59 := h59 i hi
  have hlp59 := h59 _ him1
  have hln59 := h59 _ hip1
  by_cases hL7 : link.getD i 0 = 7
  · -- L = 7: `extra12_77` contributes to positive incoming rules only
    have hex := buildInSectorPure_pos_le_raw_584 (L := 7) hlen h59 hα hi hL7 extra12_77
      (fun p hp => (extra12_props hp).2.2) (fun p hp => (extra12_props hp).2.1)
    rw [hex.1, List.append_nil, evalInstListLocal_append]
    have hm := buckets281_meta_ok
    unfold checkBuckets281Meta at hm
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hm
    have h281PosEq : evalInstListLocal α (buildInSectorPure 7 link i rules281.toList).1 =
        evalInstListLocal α (buildInSectorPure 7 link i rulesPos7).1 := by
      rw [rules281_toList_eq_buckets]
      repeat rw [buildInSectorPure_append_584]
      have hN7 : (buildInSectorPure 7 link i rulesNeg7).1 = [] :=
        buildInSectorPure_neg_fst_nil link i rulesNeg7 (fun p hp => (hm.1.2 p hp).1.2)
      rw [buildInSectorPure_nil_of_ne_nU_584 7 link i rulesPos5 (fun p hp => by have := (hm.1.1.1.1.1.1 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_584 7 link i rulesNeg5 (fun p hp => by have := (hm.1.1.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_584 7 link i rulesPos6 (fun p hp => by have := (hm.1.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_584 7 link i rulesNeg6 (fun p hp => by have := (hm.1.1.1.2 p hp).1.1; omega),
          buildInSectorPure_nil_of_ne_nU_584 7 link i rulesPos8 (fun p hp => by have := (hm.2 p hp).1.1; omega)]
      simp [hN7]
    have h281Raw := (buildInSectorPure_pos_le_raw_584 (L := 7) hlen h59 hα hi hL7 rulesPos7
      (fun p hp => (hm.1.1.2 p hp).2) (fun p hp => (hm.1.1.2 p hp).1.2)).2
    have hcellEq : getPosSub buildPosSubTable293_7 (link.getD i 0) (link.getD ((i + 7 - 1) % 7) 0) (link.getD ((i + 1) % 7) 0) =
        posSubCell293_7 7 (link.getD ((i + 7 - 1) % 7) 0) (link.getD ((i + 1) % 7) 0) := by
      rw [hL7]
      simp only [getPosSub, buildPosSubTable293_7, buildPosSubGrid293_7,
            getVec5_mkVec5_584 _ hlp59.1 hlp59.2, getVec5_mkVec5_584 _ hln59.1 hln59.2]
    rw [hcellEq]
    have hvSp : ∀ u < 7, valAt 7 link α u = link.getD u 0 := fun u hu => valAt_spoke hlen hu
    have hv0_0 : shiftVal 7 i (valAt 7 link α) 0 = 7 := by
      rw [shiftVal_spoke (by decide), Nat.zero_add, Nat.mod_eq_of_lt hi, valAt_spoke hlen hi, hL7]
    have hv0_1 : shiftVal 7 i (valAt 7 link α) 1 = link.getD ((i + 1) % 7) 0 := by
      rw [shiftVal_spoke (by decide), show 1 + i = i + 1 by omega, valAt_spoke hlen hip1]
    have hv0_m1 : shiftVal 7 i (valAt 7 link α) 6 = link.getD ((i + 7 - 1) % 7) 0 := by
      rw [shiftVal_spoke (by decide), show 6 + i = i + 7 - 1 by omega, valAt_spoke hlen him1]
    have hr2_0 : valAtR2 7 link i α 0 = 7 := (valAtR2_lt_5d (by decide)).trans hv0_0
    have hr2_1 : valAtR2 7 link i α 1 = link.getD ((i + 1) % 7) 0 := (valAtR2_lt_5d (by decide)).trans hv0_1
    have hr2_m1 : valAtR2 7 link i α 6 = link.getD ((i + 7 - 1) % 7) 0 := (valAtR2_lt_5d (by decide)).trans hv0_m1
    let lp := link.getD ((i + 7 - 1) % 7) 0
    let ln := link.getD ((i + 1) % 7) 0
    have hnar3P := (narrowInSec3_sound (d := 7) hr2_0 hr2_1 hr2_m1 (rawPos293_7 7)).1
    have hcol := collapseR2Rules_sound (d := 7) (v1 := valAtR2 7 link i α) (v2 := shiftVal 7 i (valAt 7 link α))
      (fun k hk => valAtR2_lt_5d hk) (narrowInSec3 7 lp 7 ln (rawPos293_7 7))
    have hclqEval := buildMutexCliques_eval (shiftVal 7 i (valAt 7 link α))
      (collapseR2Rules 7 (narrowInSec3 7 lp 7 ln (rawPos293_7 7)))
    have hclqMut := buildMutexCliques_mutex (shiftVal 7 i (valAt 7 link α))
      (collapseR2Rules 7 (narrowInSec3 7 lp 7 ln (rawPos293_7 7)))
    have hclqLt := buildMutexCliques_lt hcol.2
    have hnarSh := narrowShiftCliques_sound (by decide : 0 < 7) hi hvSp (posSubCell293_7 7 lp ln) hclqLt hclqMut
    have hrawSplit : evalInSec (valAtR2 7 link i α) (rawPos293_7 7) =
        evalInSec (valAtR2 7 link i α) (rawPos281 7 7) +
        evalInSec (valAtR2 7 link i α) (extra12_77.filterMap (compileInAtDegSigned 7 0 7 true)) := by
      unfold rawPos293_7; simp [evalInSec_append_584]
    refine ⟨?_, hnarSh.2, h281.2.2.2⟩
    rw [h281PosEq, hnarSh.1]
    unfold posSubCell293_7
    rw [hclqEval]
    have hc1 := hcol.1
    rw [hnar3P, hrawSplit] at hc1
    have hraw281Def : rawPos281 7 7 = rulesPos7.filterMap (compileInAtDegSigned 7 0 7 true) := rfl
    rw [← hraw281Def] at h281Raw
    have hex2 := hex.2
    omega
  · -- L != 7: `extra12_77` contributes `([], [])` and `getPosSub buildPosSubTable293_7 L = getPosSub (buildPosSubTable281 7) L`!
    have hexNil : buildInSectorPure 7 link i extra12_77 = ([], []) :=
      buildInSectorPure_nil_of_ne_nU_584 7 link i extra12_77 (fun p hp => by rw [(extra12_props hp).1]; exact Ne.symm hL7)
    have hex1 : (buildInSectorPure 7 link i extra12_77).1 = [] := by rw [hexNil]
    have hex2 : (buildInSectorPure 7 link i extra12_77).2 = [] := by rw [hexNil]
    rw [hex1, hex2, List.append_nil, List.append_nil]
    have htblEq : getPosSub buildPosSubTable293_7 (link.getD i 0) (link.getD ((i + 7 - 1) % 7) 0) (link.getD ((i + 1) % 7) 0) =
        getPosSub (buildPosSubTable281 7) (link.getD i 0) (link.getD ((i + 7 - 1) % 7) 0) (link.getD ((i + 1) % 7) 0) := by
      rcases (show link.getD i 0 = 5 ∨ link.getD i 0 = 6 ∨ link.getD i 0 = 8 ∨ link.getD i 0 = 9 by omega) with h | h | h | h <;>
        simp only [h, getPosSub, buildPosSubTable293_7, buildPosSubTable281]
    rw [htblEq]
    exact ⟨h281.1, h281.2.1, h281.2.2.2⟩

/-- Symbolic small-degree (`5 ≤ d ≤ 8`) soundness for arbitrary rule list `ps` and compiled tables
(`d`, `ps`, `outPos`, `outNegClqs`, `posTbl`, `negTbl` all symbolic => O(1) WHNF, `< 2s` compile!). -/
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
            have h1 := ihRec.2.2; simp only [evalOutList_append_584] at h1; omega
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
    · have h5f : Nat.beq d 5 = false := nat_beq_false_584 hd5eq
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

attribute [local irreducible] outPos293_7 buildPosSubTable293_7 outNegClq281 buildNegSubTable281 rules293

/-- **Master Pure-Kernel `d = 7` Signed Circular FST DP Extraction Theorem (`rules293`, `584` Configs)**. -/
theorem signedH9_extract_293_deg7
    (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable) (embs : List EmbWildItem)
    (hOutPos : (outPos293_7 == outPos) = true)
    (hOutNeg : (outNegClq281 7 == outNegClqs) = true)
    (hPosTbl : beqPosSubTable buildPosSubTable293_7 posTbl = true)
    (hNegTbl : beqNegSubTable (buildNegSubTable281 7) negTbl = true)
    (hDP : checkDegSignedDP 7 outPos outNegClqs posTbl negTbl embs = true)
    {link : List Nat} (hlen : link.length = 7)
    (h59 : ∀ u < 7, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hPos : 0 < 20 * (6 - (7 : Int)) +
      (evalInstListLocal α (buildUbGen rules293.toList 7 link).1 -
       evalInstListLocal α (buildUbGen rules293.toList 7 link).2)) :
    ∃ eid < embs.length, ∃ rot < 7, ∃ isRev : Bool,
      evalCondIvDihV 7 rot isRev (valAt 7 link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have h1 : outPos293_7 = outPos := beq_iff_eq.mp hOutPos
  have h2 : outNegClq281 7 = outNegClqs := eq_of_beq_inClique_list hOutNeg
  have h3 : buildPosSubTable293_7 = posTbl := eq_of_beq_posSubTable hPosTbl
  have h4 : buildNegSubTable281 7 = negTbl := eq_of_beq_negSubTable hNegTbl
  subst h1; subst h2; subst h3; subst h4
  have hWord : checkWordSignedDP 7 outPos293_7 (outNegClq281 7)
      buildPosSubTable293_7 (buildNegSubTable281 7) (embs.map entryOfEmbItem) link = true := by
    unfold checkDegSignedDP at hDP
    have h0 := enumDegSignedDPAux_sound (d := 7) (outPos := outPos293_7) (outNegClqs := outNegClq281 7)
      (posTbl := buildPosSubTable293_7) (negTbl := buildNegSubTable281 7)
      (embEntries := embs.map entryOfEmbItem)
      (threshNat := if Nat.ble 6 7 then 20 * (7 - 6) else 0)
      (by decide : 2 ≤ 7) hlen h59 hcan
      (fun h8 => False.elim (Nat.not_le_of_gt (by decide : 7 < 8) h8)) 7 (Nat.le_refl 7)
    simp only [Nat.sub_self, List.take_zero] at h0
    exact h0 hDP
  exact checkWordSignedDP_small_gen_sound (d := 7) (by decide) (by decide) rules293.toList
    outPos293_7 (outNegClq281 7) buildPosSubTable293_7 (buildNegSubTable281 7) embs
    hlen h59 hα (out293_deg7_sound hlen h59 hα)
    (fun i hi => sector293_deg7_tables_sound hlen h59 hα hi) hPos hWord

end Route2Sub584
