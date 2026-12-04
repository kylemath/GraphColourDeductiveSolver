import SignedH9DP586

/-!
# Rules293Data: `150` Signed Schemas (`293` Oriented Rules = `rules281 ++ extra12_77` at `SCALE = 20`)

Extends `Route1Proto586.schemas144` (`281` rules) with `6` chiral pure `7 <-> 7` Closed-B2 rule
schemas (`schemasExtraPos7`, `12` oriented rules `extra12_77`):
- Every added rule has `nU = 7`, `nV = 0`, positive weight (`+1` or `+2`), `validRulePure = true`,
  `ruleNoR2 = true`, AND target spoke `subsU[2].sp = ⟨7, 7⟩` (`sj = (7 - 2 + 2) % 7 = 0`).
- Therefore `extra12_77` fires ONLY on darts `e = (u -> v)` where BOTH `deg(u) = 7` AND `deg(v) = 7`!
- Consequently, `outNegClq` and `negTbl` are `100%` unchanged even on `d = 7`, and EVERY vertex of
  degree `d != 7` (`d ∈ {5, 6, 8..14}` and `d >= 15`) has `dartNet_φ293 = dartNet_φ281` identically!

Zero `native_decide`, zero `sorry`, zero custom axioms.
-/

namespace Route2Sub584

open DischargingExec DischargingPure DampedB2Core H9CircularDP Route1Proto586 SignedH9DP586

/-- Six chiral pure `7 <-> 7` Closed-B2 schemas (`12` oriented rules) enabling `cid = 315` removal. -/
def schemasExtraPos7 : List RuleSchema := [
  ⟨false, 7, 2, [.sp 0 6 6, .sp 1 6 6, .hat 1 5 5, .fan 1 0 7 9, .sp 2 7 7, .hat 2 5 5, .fan 2 0 5 5, .fan 2 1 7 9, .sp 3 7 7, .fan 3 1 5 5, .sp 4 6 6, .hat 4 5 5, .sp 5 6 6, .sp 6 7 7]⟩, -- CB2_194a_rev
  ⟨false, 7, 1, [.sp 0 6 6, .sp 1 7 7, .hat 1 5 5, .fan 1 0 5 5, .sp 2 7 7, .hat 2 7 9, .fan 2 1 5 5, .sp 3 6 6, .hat 3 5 5, .fan 3 0 7 9, .sp 4 6 6, .hat 4 5 5, .sp 5 7 7, .sp 6 6 6]⟩, -- CB2_208a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 9 9, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 7 7, .hat 4 8 9, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_3970a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 9 9, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 7 7, .hat 4 7 7, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_4212a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 8 8, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 7 7, .hat 4 8 9, .sp 5 5 5, .sp 6 5 5]⟩, -- CB2_4458a_rev
  ⟨false, 7, 1, [.sp 0 5 5, .sp 1 6 6, .hat 1 8 8, .fan 1 0 5 5, .sp 2 7 7, .hat 2 6 6, .fan 2 0 7 7, .fan 2 1 6 6, .sp 3 7 7, .hat 3 6 6, .fan 3 0 5 5, .fan 3 1 5 5, .sp 4 7 7, .hat 4 7 7, .sp 5 5 5, .sp 6 5 5]⟩ -- CB2_4670a_rev
]

def extra12_77 : List Part3B := (expandSchemas schemasExtraPos7).toList

def schemas150 : List RuleSchema := schemas144 ++ schemasExtraPos7

def rules293 : Array Part3B := expandSchemas schemas150
def mirrorPerm293 : Array Nat := mirrorPermOfSchemas schemas150

theorem rules293_toList_eq_append :
    rules293.toList = rules281.toList ++ extra12_77 := by
  simp only [rules293, rules281, schemas150, extra12_77, expandSchemas, List.flatMap_append]

def checkMirrorInv293 : Bool :=
  (rules293.size == 293) &&
  (mirrorPerm293.size == 293) &&
  (List.range 293).all fun i =>
    let j := mirrorPerm293.getD i 999
    decide (j < 293) &&
    (mirrorPerm293.getD j 999 == i) &&
    (mirrorPart3B (rules293.getD i default) == rules293.getD j default)

def checkRulesValid293 : Bool :=
  (rules293.size == 293) &&
  (List.range 293).all fun i => validRulePure (rules293.getD i default)

def checkRulesNegNoR2_293 : Bool :=
  rules293.toList.all fun p => decide (0 < p.weight) || ruleNoR2 p

/-- Structural predicate certifying that `p` is a valid positive `7 -> 7` rule (`nU = 7`, `sj = 0` spoke `= [7, 7]`). -/
def ruleOnly77 (p : Part3B) : Bool :=
  Nat.beq p.nU 7 &&
  Nat.beq p.nV 0 &&
  Nat.beq p.subsU.size 7 &&
  isPosWeight p.weight &&
  validRulePure p &&
  ruleNoR2 p &&
  let sb0 := p.subsU.getD 2 default
  Nat.beq sb0.sp.lo 7 && Nat.beq sb0.sp.hi 7

def checkExtra12Only77 : Bool :=
  Nat.beq extra12_77.length 12 && extra12_77.all ruleOnly77

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules293_size_ok : rules293.size = 293 := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem mirrorPerm293_ok : checkMirrorInv293 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules293_valid_ok : checkRulesValid293 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules293_neg_noR2_ok : checkRulesNegNoR2_293 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem extra12_only_77_ok : checkExtra12Only77 = true := by decide +kernel

theorem extra12_mem_only77 : ∀ p ∈ extra12_77, ruleOnly77 p = true := by
  have h := extra12_only_77_ok
  unfold checkExtra12Only77 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-! ## `d = 7` Compiled Tables for `rules293` (`outNegClq` & `negTbl` identical to `rules281`!) -/

def outPos293_7 : List OutRule :=
  outPos281 7 ++ (extra12_77.flatMap fun p => (List.range 7).filterMap fun i => compileOutAtSigned 7 i true p)

def rawPos293_7 (L : Nat) : List InRule :=
  if Nat.beq L 7 then
    rawPos281 7 7 ++ extra12_77.filterMap (compileInAtDegSigned 7 0 7 true)
  else
    rawPos281 7 L

def posSubCell293_7 (L lp ln : Nat) : List InClique :=
  buildMutexCliques (collapseR2Rules 7 (narrowInSec3 7 lp L ln (rawPos293_7 L)))

def buildPosSubGrid293_7 (L : Nat) : PosSubGrid :=
  mkVec5 fun lp => mkVec5 fun ln => posSubCell293_7 L lp ln

def buildPosSubTable293_7 : PosSubTable :=
  (buildPosSubGrid281 7 5, buildPosSubGrid281 7 6, buildPosSubGrid293_7 7, buildPosSubGrid281 7 8)

end Route2Sub584
