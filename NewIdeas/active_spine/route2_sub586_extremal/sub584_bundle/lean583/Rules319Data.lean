import SignedH9DP586

/-!
# Rules319Data: `163` Signed Schemas (`319` Oriented Rules = `rules281 ++ extra38` at `SCALE = 20`)

Extends `Route1Proto586.schemas144` (`281` rules) with `19` chiral positive `nU = 7` schemas
(`schemasExtra19`, `38` oriented rules `extra38`) from `champion_rules.txt`:
- Every added rule has `nU = 7`, `nV = 0`, positive weight (`+1` or `+2`), `validRulePure = true`,
  and target spoke `subsU[2].sp.lo ≥ 7`.
- Consequently:
  1. `outNegClq` and `negTbl` are `100%` unchanged across ALL degrees `d = 5..14`!
  2. Every vertex of degree `d ∈ {5, 6}` (`d < 7`) has `dartNet_φ319 = dartNet_φ281` identically!
  3. `cp3Deg8` still upper-bounds `buildPosSubTable319 8` (`cp3_deg8_319_table_ok`)!

Zero `native_decide`, zero `sorry`, zero custom axioms.
-/

namespace Route2Sub583

open DischargingExec DischargingPure DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

def schemasExtra19 : List RuleSchema := [
  ⟨false, 7, 2, [.sp 0 7 7, .hat 0 5 5, .fan 0 0 5 5, .fan 0 1 7 9, .sp 1 5 5, .hat 1 5 5, .sp 2 9 9, .sp 3 5 5, .sp 4 6 6, .hat 4 5 5, .fan 4 0 6 9, .sp 5 7 7, .hat 5 6 6, .fan 5 0 5 5, .sp 6 6 6, .hat 6 6 9, .fan 6 0 5 6]⟩, -- BASE_145a
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 6 6, .fan 1 0 6 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 6 9, .sp 3 6 6, .hat 3 5 6, .fan 3 0 6 9, .sp 4 7 7, .hat 4 6 6, .sp 5 5 5, .sp 6 7 7]⟩, -- BASE_146a
  ⟨false, 7, 2, [.sp 0 7 7, .sp 1 6 6, .hat 1 7 9, .fan 1 0 5 6, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 5 5, .hat 3 5 5, .sp 4 7 7, .hat 4 7 9, .sp 5 5 5, .sp 6 6 6]⟩, -- BASECB_147a_rev
  ⟨false, 7, 2, [.sp 0 7 7, .sp 1 5 5, .hat 1 5 5, .sp 2 8 8, .hat 2 7 9, .fan 2 2 6 9, .sp 3 5 5, .hat 3 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 7 7, .sp 6 6 6]⟩, -- BASE_148a
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 6 6, .fan 2 0 5 5, .fan 2 1 5 5, .sp 3 6 6, .hat 3 7 9, .fan 3 0 5 6, .sp 4 7 7, .hat 4 5 5, .sp 5 5 5, .sp 6 8 8]⟩, -- BASECB_149a_rev
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .fan 1 0 6 6, .sp 2 7 7, .hat 2 7 7, .fan 2 0 5 5, .fan 2 1 7 7, .sp 3 6 6, .hat 3 6 6, .fan 3 0 6 6, .sp 4 5 5, .hat 4 6 6, .sp 5 8 8, .sp 6 5 5]⟩, -- BASECB_150a_rev
  ⟨false, 7, 2, [.sp 0 5 5, .sp 1 6 6, .hat 1 6 6, .fan 1 0 6 6, .sp 2 7 7, .hat 2 7 7, .fan 2 0 5 5, .fan 2 1 7 7, .sp 3 6 6, .hat 3 6 6, .fan 3 0 6 6, .sp 4 5 5, .hat 4 6 6, .sp 5 9 9, .sp 6 5 5]⟩, -- BASECB_151a_rev
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .sp 3 7 7, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 7 7]⟩, -- CB2_193a_rev
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 7 7, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 7 7]⟩, -- CB2_201a_rev
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 7 7, .hat 1 8 9, .fan 1 0 5 5, .fan 1 1 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 6 6, .fan 2 1 7 7, .sp 3 6 6, .hat 3 6 6, .fan 3 0 5 5, .sp 4 5 5, .hat 4 9 9, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_509a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 9 9, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 7 7, .hat 4 8 9, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_533a_rev
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 7 7, .hat 1 8 9, .fan 1 0 5 5, .fan 1 1 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 6 6, .fan 2 1 7 7, .sp 3 6 6, .hat 3 6 6, .fan 3 0 5 5, .sp 4 5 5, .hat 4 7 7, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_559a_rev
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 7 7, .hat 1 8 9, .fan 1 0 5 5, .fan 1 1 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 6 6, .fan 2 1 7 7, .sp 3 6 6, .hat 3 6 6, .fan 3 0 5 5, .sp 4 5 5, .hat 4 8 8, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_601a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 9 9, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 7 7, .hat 4 7 7, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_727a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 8 8, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 7 7, .hat 4 8 9, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_925a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 9 9, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 6 6, .hat 4 7 7, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_1045a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 8 8, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 7 7, .hat 4 7 7, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_1099a_rev
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 7 7, .hat 1 7 7, .fan 1 0 5 5, .fan 1 1 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 6 6, .fan 2 1 7 7, .sp 3 6 6, .hat 3 6 6, .fan 3 0 5 5, .sp 4 5 5, .hat 4 7 7, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_1311a_rev
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 7 7, .hat 1 7 7, .fan 1 0 5 5, .fan 1 1 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 6 6, .fan 2 1 7 7, .sp 3 6 6, .hat 3 6 6, .fan 3 0 5 5, .sp 4 5 5, .hat 4 8 8, .sp 5 5 5, .sp 6 5 5]⟩ -- CB2_1327a_rev
]

def extra38 : List Part3B := (expandSchemas schemasExtra19).toList

def schemas163 : List RuleSchema := schemas144 ++ schemasExtra19

def rules319 : Array Part3B := expandSchemas schemas163
def mirrorPerm319 : Array Nat := mirrorPermOfSchemas schemas163

theorem rules319_toList_eq_append :
    rules319.toList = rules281.toList ++ extra38 := by
  simp only [rules319, rules281, schemas163, extra38, expandSchemas, List.flatMap_append]

def checkMirrorInv319 : Bool :=
  (rules319.size == 319) &&
  (mirrorPerm319.size == 319) &&
  (List.range 319).all fun i =>
    let j := mirrorPerm319.getD i 999
    decide (j < 319) &&
    (mirrorPerm319.getD j 999 == i) &&
    (mirrorPart3B (rules319.getD i default) == rules319.getD j default)

def checkRulesValid319 : Bool :=
  (rules319.size == 319) &&
  (List.range 319).all fun i => validRulePure (rules319.getD i default)

def checkRulesNegNoR2_319 : Bool :=
  rules319.toList.all fun p => decide (0 < p.weight) || ruleNoR2 p

/-- Structural predicate certifying that `p` is a valid positive `7 -> (>= 7)` rule. -/
def ruleFrom7ToGe7 (p : Part3B) : Bool :=
  Nat.beq p.nU 7 &&
  Nat.beq p.nV 0 &&
  Nat.beq p.subsU.size 7 &&
  isPosWeight p.weight &&
  validRulePure p &&
  Nat.ble 7 (p.subsU.getD 2 default).sp.lo

def checkExtra38From7ToGe7 : Bool :=
  Nat.beq extra38.length 38 && extra38.all ruleFrom7ToGe7

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules319_size_ok : rules319.size = 319 := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem mirrorPerm319_ok : checkMirrorInv319 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules319_valid_ok : checkRulesValid319 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules319_neg_noR2_ok : checkRulesNegNoR2_319 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem extra38_from7_toGe7_ok : checkExtra38From7ToGe7 = true := by decide +kernel

theorem extra38_mem_from7_toGe7 : ∀ p ∈ extra38, ruleFrom7ToGe7 p = true := by
  have h := extra38_from7_toGe7_ok
  unfold checkExtra38From7ToGe7 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-! ## Compiled Tables for `rules319` (`outNegClq` & `negTbl` identical to `rules281` for all `d`!) -/

def outPos319 (d : Nat) : List OutRule :=
  if Nat.beq d 7 then
    outPos281 7 ++ (extra38.flatMap fun p => (List.range 7).filterMap fun i => compileOutAtSigned 7 i true p)
  else
    outPos281 d

def rawPos319 (d L : Nat) : List InRule :=
  if Nat.beq L 7 then
    rawPos281 d 7 ++ extra38.filterMap (compileInAtDegSigned d 0 7 true)
  else
    rawPos281 d L

def posSubCell319 (d L lp ln : Nat) : List InClique :=
  buildMutexCliques (collapseR2Rules d (narrowInSec3 d lp L ln (rawPos319 d L)))

def buildPosSubGrid319 (d L : Nat) : PosSubGrid :=
  mkVec5 fun lp => mkVec5 fun ln => posSubCell319 d L lp ln

def buildPosSubTable319 (d : Nat) : PosSubTable :=
  (buildPosSubGrid281 d 5, buildPosSubGrid281 d 6, buildPosSubGrid319 d 7, buildPosSubGrid281 d 8)

def checkCp3Deg8_319 : Bool :=
  let tbl := buildPosSubTable319 8
  (outNegClq281 8).isEmpty &&
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3].all fun c =>
  [0, 1, 2, 3, 4].all fun dd =>
    Nat.ble (sumCliquesMax (getPosSub tbl (c + 5) (b + 5) (dd + 5)) 0) (cp3Deg8 b c dd)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem cp3_deg8_319_table_ok : checkCp3Deg8_319 = true := by decide +kernel

end Route2Sub583
