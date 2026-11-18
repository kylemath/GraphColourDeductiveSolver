#!/usr/bin/env python3
from pathlib import Path

DDIR = Path("/Users/fulkanjou/GCOct26/metaproof_experiments/single_rule_k3_compiler/discharging")
RULES_PATH = Path("/Users/fulkanjou/GCOct26/overnight_campaign/expedition_v2/verified/rules_pb_c586_drop1_mc.txt")

# Compute exact 281-element involution for mirror_subs_u
toks = RULES_PATH.read_text().split()
idx = 4
nparts = int(toks[3])
assert nparts == 281
rules = []
for _ in range(nparts):
    tag = toks[idx]; nu = int(toks[idx+1]); nv = int(toks[idx+2]); w = int(toks[idx+3]); idx += 4
    su = []
    for _ in range(nu):
        slo, shi, hlo, hhi, nf = map(int, toks[idx:idx+5]); idx += 5
        fans = tuple((int(toks[idx+2*f]), int(toks[idx+2*f+1])) for f in range(nf)); idx += 2*nf
        su.append(((slo, shi), (hlo, hhi), fans))
    rules.append((nu, nv, w, tuple(su)))

def mirr_u(su):
    n = len(su)
    out = []
    for k in range(n):
        sp = su[(4 - k + 2*n) % n][0]
        hat = su[(5 - k + 2*n) % n][1]
        fans = tuple(reversed(su[(4 - k + 2*n) % n][2]))
        out.append((sp, hat, fans))
    return tuple(out)

inv = [-1]*nparts
for i in range(nparts):
    if inv[i] != -1:
        continue
    nu, nv, w, su = rules[i]
    msu = mirr_u(su)
    if msu == su:
        inv[i] = i
    else:
        for j in range(i + 1, nparts):
            if inv[j] == -1 and rules[j] == (nu, nv, w, msu):
                inv[i] = j
                inv[j] = i
                break
assert all(x != -1 for x in inv) and all(inv[inv[i]] == i for i in range(nparts))
inv_str = ", ".join(str(x) for x in inv)

pure_lean = r"""import EmbWitnessPure
import DischargingData586

/-!
# DischargingPure: 100% `Id.run`-Free, `forIn`-Free, `qsort`-Free Discharging Verifier & Spec

Provides pure structural-recursion specifications and runtime-compiled (`--load-dynlib`) verifiers
with explicit mask-soundness reflection (`checkMasksSpec`, `checkMaxsatSpec`) so that every proof
in `DischargingWalkEval.lean` and `DischargingSoundness.lean` reduces to short structural inductions
with zero `Id.run`, zero `forIn`, and zero `Array.qsort`.

Zero `sorry`, zero `@[extern]`, zero custom axioms.
-/

namespace DischargingPure

open DischargingExec EmbWitnessPure

/-! ## 1. Structural Facts on `rules281`, `mirrorPerm281`, and `phi625Data` -/

def mirrorPerm281 : Array Nat := #[__INV_STR__]

def validRulePure (p : Part3B) : Bool :=
  (p.nV == 0) &&
  p.subsV.isEmpty &&
  decide (5 ≤ p.nU ∧ p.nU ≤ 8) &&
  (p.subsU.size == p.nU) &&
  decide (p.weight ≠ 0) &&
  p.subsU.toList.all fun sb =>
    decide (sb.sp.lo ≤ sb.sp.hi) &&
    decide (sb.hat.lo ≤ sb.hat.hi) &&
    sb.fans.toList.all (fun f => decide (f.lo ≤ f.hi)) &&
    (sb.fans.toList.all Range.isFull ||
      ((sb.sp.lo == sb.sp.hi) && decide (6 ≤ sb.sp.lo ∧ sb.sp.lo ≤ 8) &&
       (sb.fans.size == sb.sp.lo - 5)))

def checkMirrorInv281 : Bool :=
  (rules281.size == 281) &&
  (mirrorPerm281.size == 281) &&
  (List.range 281).all fun i =>
    let j := mirrorPerm281.getD i 999
    decide (j < 281) &&
    (mirrorPerm281.getD j 999 == i) &&
    (mirrorPart3B (rules281.getD i default) == rules281.getD j default)

def checkRulesValid281 : Bool :=
  (rules281.size == 281) &&
  (List.range 281).all fun i => validRulePure (rules281.getD i default)

theorem mirrorPerm281_ok : checkMirrorInv281 = true := by native_decide
theorem rules281_valid_ok : checkRulesValid281 = true := by native_decide
theorem phi625Data_all_zero :
    (List.range 625).all (fun i => phi625Data.getD i 1 == 0) = true := by native_decide

/-! ## 2. Direct Symbolic Walk Translator (`WalkStep` -> `SymDeg`) & Pure Rule Fitting -/

inductive SymDeg where
  | const (val : Nat)
  | var   (vc : Nat)
  | invalid
deriving DecidableEq, Repr

def r2BaseAt (link : List Nat) : Nat → Nat
  | 0 => 0
  | u + 1 => r2BaseAt link u + npriv (link.getD u 5) + 1

def symSpoke (d : Nat) (link : List Nat) (isOut : Bool) (i sj : Nat) : SymDeg :=
  if isOut then
    .const (link.getD ((i + sj) % d) 0)
  else
    let L := link.getD i 0
    let im1 := (i + d - 1) % d
    let ip1 := (i + 1) % d
    if sj == 0 then .const (min d 9)
    else if sj == 1 then .const (link.getD im1 0)
    else if sj == L - 1 then .const (link.getD ip1 0)
    else if sj == 2 then .var (100 + im1)
    else if sj == L - 2 then .var (100 + i)
    else .var (200 + 3 * i + (sj - 3))

def symHat (d : Nat) (link : List Nat) (isOut : Bool) (i sj : Nat) : SymDeg :=
  if isOut then
    let k := (i + sj) % d
    .var (100 + (k + d - 1) % d)
  else
    let L := link.getD i 0
    let im1 := (i + d - 1) % d
    let im2 := (i + d - 2) % d
    let ip1 := (i + 1) % d
    let ip2 := (i + 2) % d
    if sj == 0 then .const (link.getD ip2 0)
    else if sj == 1 then .const (link.getD im2 0)
    else if sj == L - 1 then
      let Lp1 := link.getD ip1 0
      if Lp1 == 5 then .var (100 + ip1)
      else .var (200 + 3 * ip1)
    else if sj == 2 then
      let Lm1 := link.getD im1 0
      if Lm1 == 5 then .var (100 + im2)
      else .var (200 + 3 * im1 + (npriv Lm1 - 1))
    else
      .var (300 + r2BaseAt link i + (sj - 3))

def symFan (d : Nat) (link : List Nat) (isOut : Bool) (i sj nf fi : Nat) : SymDeg :=
  if isOut then
    let k := (i + sj) % d
    let Lk := link.getD k 0
    if 6 ≤ Lk && Lk ≤ 8 && fi < Lk - 5 then .var (200 + 3 * k + fi)
    else .invalid
  else
    let L := link.getD i 0
    let im1 := (i + d - 1) % d
    let im2 := (i + d - 2) % d
    let ip1 := (i + 1) % d
    let mR2 := r2BaseAt link d
    if sj == 0 then
      if 6 ≤ d && d ≤ 8 && fi < d - 5 then .const (link.getD ((i + 3 + fi) % d) 0)
      else .invalid
    else if sj == 1 then
      let Lm1 := link.getD im1 0
      if 6 ≤ Lm1 && Lm1 ≤ 8 && fi < Lm1 - 5 then
        if fi == 0 then .var (100 + im2)
        else .var (200 + 3 * im1 + (fi - 1))
      else .invalid
    else if sj == L - 1 then
      let Lp1 := link.getD ip1 0
      if 6 ≤ Lp1 && Lp1 ≤ 8 && fi < Lp1 - 5 then
        if fi + 1 < Lp1 - 5 then .var (200 + 3 * ip1 + (fi + 1))
        else .var (100 + ip1)
      else .invalid
    else if sj == 2 then
      let mCur := r2BaseAt link i
      let mPrev := (mCur + mR2 - 1) % mR2
      if fi == 0 then .var (300 + mPrev)
      else .var (400 + 3 * mCur + (fi - 1))
    else if sj == L - 2 then
      let mCur := r2BaseAt link ip1
      if fi + 1 < nf then .var (400 + 3 * mCur + fi)
      else .var (300 + mCur)
    else
      let mCur := r2BaseAt link i + (sj - 2)
      .var (400 + 3 * mCur + fi)

def testSymPure (sd : SymDeg) (r : Range) : Option (List Cond) :=
  if r.isFull then some []
  else
    match sd with
    | .const val => if r.contains val then some [] else none
    | .var vc    => some [{ varCode := vc, lo := r.lo, hi := r.hi }]
    | .invalid   => none

def fitFansListPure (d : Nat) (link : List Nat) (isOut : Bool) (i sj nf : Nat) :
    List Range → Nat → Option (List Cond)
  | [], _ => some []
  | rf :: rest, fi =>
    match testSymPure (symFan d link isOut i sj nf fi) rf,
          fitFansListPure d link isOut i sj nf rest (fi + 1) with
    | some c1, some c2 => some (c1 ++ c2)
    | _, _ => none

def fitSpokePure (d : Nat) (link : List Nat) (isOut : Bool) (i n j : Nat)
    (sb : Sub) : Option (List Cond) :=
  let sj := (n - 2 + j) % n
  match testSymPure (symSpoke d link isOut i sj) sb.sp with
  | none => none
  | some cSp =>
    let oHat := if sb.hat.isFull then some [] else testSymPure (symHat d link isOut i sj) sb.hat
    match oHat with
    | none => none
    | some cHat =>
      let fansL := sb.fans.toList
      let oFans :=
        if fansL.all Range.isFull then some []
        else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                fansL.length == sb.sp.lo - 5 then
          fitFansListPure d link isOut i sj (sb.sp.lo - 5) fansL 0
        else none
      match oFans with
      | none => none
      | some cFans => some (cSp ++ cHat ++ cFans)

def fitSubsListPure (d : Nat) (link : List Nat) (isOut : Bool) (i n : Nat) :
    List Sub → Nat → Option (List Cond)
  | [], _ => some []
  | sb :: rest, j =>
    match fitSpokePure d link isOut i n j sb,
          fitSubsListPure d link isOut i n rest (j + 1) with
    | some c1, some c2 => some (c1 ++ c2)
    | _, _ => none

def mergeSortedConds : List Cond → Option (List Cond)
  | [] => some []
  | [c] => if c.lo ≤ c.hi then some [c] else none
  | c1 :: c2 :: rest =>
    if c1.varCode == c2.varCode then
      let lo := max c1.lo c2.lo
      let hi := min c1.hi c2.hi
      if lo > hi then none
      else mergeSortedConds ({ varCode := c1.varCode, lo, hi } :: rest)
    else
      if c1.lo > c1.hi then none
      else (mergeSortedConds (c2 :: rest)).map (c1 :: ·)

def mergeCondsPure (raw : List Cond) : Option (List Cond) :=
  mergeSortedConds (raw.mergeSort (fun a b => decide (a.varCode ≤ b.varCode)))

def fitRulePure (d : Nat) (link : List Nat) (isOut : Bool) (i : Nat)
    (p : Part3B) : Option (List Cond) :=
  if p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU then none
  else if isOut then
    if 5 ≤ d && d ≤ 8 && p.nU == d then
      match fitSubsListPure d link true i d p.subsU.toList 0 with
      | none => none
      | some raw => mergeCondsPure raw
    else none
  else
    let L := link.getD i 0
    if L ≤ 8 && p.nU == L then
      match fitSubsListPure d link false i L p.subsU.toList 0 with
      | none => none
      | some raw => mergeCondsPure raw
    else none

structure InstPure where
  conds  : List Cond
  hubW   : Int
  weight : Int
deriving Repr, Inhabited

def buildOutSectorPure (d : Nat) (link : List Nat) (p : Part3B) :
    List Nat → List InstPure × List InstPure
  | [] => ([], [])
  | i :: is =>
    let (pl, ml) := buildOutSectorPure d link p is
    match fitRulePure d link true i p with
    | none => (pl, ml)
    | some cs =>
      if p.weight > 0 then (pl, { conds := cs, hubW := -1, weight := p.weight } :: ml)
      else ({ conds := cs, hubW := -1, weight := -p.weight } :: pl, ml)

def buildOutAllPure (d : Nat) (link : List Nat) :
    List Part3B → List InstPure × List InstPure
  | [] => ([], [])
  | p :: ps =>
    let (p1, m1) := buildOutSectorPure d link p (List.range d)
    let (p2, m2) := buildOutAllPure d link ps
    (p1 ++ p2, m1 ++ m2)

def buildInSectorPure (d : Nat) (link : List Nat) (i : Nat) :
    List Part3B → List InstPure × List InstPure
  | [] => ([], [])
  | p :: ps =>
    let (pl, ml) := buildInSectorPure d link i ps
    match fitRulePure d link false i p with
    | none => (pl, ml)
    | some cs =>
      if p.weight > 0 then ({ conds := cs, hubW := (i : Int), weight := p.weight } :: pl, ml)
      else (pl, { conds := cs, hubW := (i : Int), weight := -p.weight } :: ml)

def buildInAllPure (d : Nat) (link : List Nat) :
    List Nat → List InstPure × List InstPure
  | [] => ([], [])
  | i :: is =>
    let (p1, m1) := buildInSectorPure d link i rules281.toList
    let (p2, m2) := buildInAllPure d link is
    (p1 ++ p2, m1 ++ m2)

def buildUbPure (d : Nat) (link : List Nat) : List InstPure × List InstPure :=
  let (po, mo) := if 5 ≤ d && d ≤ 8 then buildOutAllPure d link rules281.toList else ([], [])
  let (pi, mi) := buildInAllPure d link (List.range d)
  (po ++ pi, mo ++ mi)

/-! ## 3. Bitmask Accessors, Simple 1-Bit Shift Sum, and Explicit Mask-Soundness Specs -/

@[inline] def testBit64 (x : UInt64) (i : Nat) : Bool :=
  x.toNat.testBit i

@[inline] def testBit128 (m : Mask128) (i : Nat) : Bool :=
  if i < 64 then testBit64 m.w0 i else testBit64 m.w1 (i - 64)

@[inline] def testBit256 (m : Mask256) (i : Nat) : Bool :=
  if i < 64 then testBit64 m.w0 i
  else if i < 128 then testBit64 m.w1 (i - 64)
  else if i < 192 then testBit64 m.w2 (i - 128)
  else testBit64 m.w3 (i - 192)

def lowMask64Pure : Nat → UInt64
  | 0 => 0
  | k + 1 =>
    if k < 64 then lowMask64Pure k ||| ((1 : UInt64) <<< k.toUInt64)
    else lowMask64Pure k

def lowBits256Pure (n : Nat) : Mask256 :=
  ⟨lowMask64Pure n,
   lowMask64Pure (n - 64),
   lowMask64Pure (n - 128),
   lowMask64Pure (n - 192)⟩

@[inline] def sumBits64 : Nat → UInt64 → Array Int → Nat → Int → Int
  | 0, _, _, _, acc => acc
  | k + 1, x, ws, idx, acc =>
    if x == 0 then acc
    else
      let acc' := if (x &&& 1) != 0 then acc + ws.getD idx 0 else acc
      sumBits64 k (x >>> 1) ws (idx + 1) acc'

@[inline] def sumMask64Pure (x : UInt64) (ws : Array Int) (off : Nat) : Int :=
  if x == 0 then 0 else sumBits64 64 x ws off 0

@[inline] def sumMask256Pure (m : Mask256) (ws : Array Int) : Int :=
  sumMask64Pure m.w0 ws 0 +
  sumMask64Pure m.w1 ws 64 +
  sumMask64Pure m.w2 ws 128 +
  sumMask64Pure m.w3 ws 192

def dedupSortedNat : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then dedupSortedNat (y :: rest)
    else x :: dedupSortedNat (y :: rest)

def sumIntList : List Int → Int
  | [] => 0
  | x :: xs => x + sumIntList xs

/-! ## 4. Pure `maxsatPure` & `checkKarpPure` (`3,125` 5-grams) -/

def maxsatSearchPure (wPlus : Array Int) (keepP killP : Array (Array Mask256))
    (wMinus : Array Int) (finishM : Array UInt64) (keepM : Array (Array UInt64)) :
    Nat → Nat → Int → Int → Mask256 → UInt64 → Int → Int
  | 0, _, curP, curM, _, _, best =>
    if curP - curM ≤ best then best else curP - curM
  | rem + 1, k, curP, curM, aliveP, aliveM, best =>
    if curP - curM ≤ best then best
    else
      let rowKeepP := keepP.getD k #[]
      let rowKillP := killP.getD k #[]
      let rowKeepM := keepM.getD k #[]
      let finM     := finishM.getD k 0
      let step (vi : Nat) (bAcc : Int) : Int :=
        let deadPNow := aliveP.and (rowKillP.getD vi Mask256.zero)
        let np := curP - sumMask256Pure deadPNow wPlus
        let nextAliveP := aliveP.and (rowKeepP.getD vi Mask256.zero)
        let nextAliveM := aliveM &&& (rowKeepM.getD vi 0)
        let satMNow := nextAliveM &&& finM
        let nm := curM + sumMask64Pure satMNow wMinus 0
        maxsatSearchPure wPlus keepP killP wMinus finishM keepM rem (k + 1) np nm nextAliveP nextAliveM bAcc
      let b0 := step 0 best
      let b1 := step 1 b0
      let b2 := step 2 b1
      let b3 := step 3 b2
      step 4 b3

def checkMaxsatSpec (pw2 mw2 : List InstPure) (names : Array Nat)
    (wPlus : Array Int) (initP : Int) (initAliveP : Mask256) (keepP killP : Array (Array Mask256))
    (wMinus : Array Int) (initSureM : Int) (initAliveM : UInt64)
    (finishM : Array UInt64) (keepM : Array (Array UInt64)) : Bool :=
  let nv := names.size
  let nP := pw2.length
  let nM := mw2.length
  decide (nP ≤ 256) &&
  decide (nM ≤ 64) &&
  (wPlus.size == nP) &&
  (wMinus.size == nM) &&
  (keepP.size == nv) &&
  (killP.size == nv) &&
  (finishM.size == nv) &&
  (keepM.size == nv) &&
  (initP == sumIntList (pw2.map (·.weight))) &&
  (initSureM == sumIntList ((mw2.filter (·.conds.isEmpty)).map (·.weight))) &&
  (List.range 256).all (fun t => testBit256 initAliveP t == decide (t < nP)) &&
  (List.range nP).all (fun t =>
    let I := pw2.getD t default
    decide (0 ≤ I.weight) && (wPlus.getD t (-1) == I.weight)) &&
  (List.range nv).all (fun k =>
    (keepP.getD k #[]).size == 5 &&
    (killP.getD k #[]).size == 5 &&
    (keepM.getD k #[]).size == 5 &&
    (List.range 5).all fun vi =>
      let kp := (keepP.getD k #[]).getD vi Mask256.zero
      let kl := (killP.getD k #[]).getD vi Mask256.zero
      (List.range nP).all fun t =>
        let kt := testBit256 kp t
        let dt := testBit256 kl t
        (!(kt && dt)) && (kt || dt) &&
        (!dt || (pw2.getD t default).conds.any fun cd =>
          cd.varCode == names.getD k 999999 && !(cd.lo ≤ 5 + vi && 5 + vi ≤ cd.hi))) &&
  (List.range 64).all (fun t =>
    if t ≥ nM then !testBit64 initAliveM t && (List.range nv).all (fun k => !testBit64 (finishM.getD k 0) t)
    else
      let I := mw2.getD t default
      decide (0 ≤ I.weight) && (wMinus.getD t (-1) == I.weight) &&
      if I.conds.isEmpty then
        !testBit64 initAliveM t && (List.range nv).all (fun k => !testBit64 (finishM.getD k 0) t)
      else
        let finKs := (List.range nv).filter fun k => testBit64 (finishM.getD k 0) t
        decide (finKs.length ≤ 1) &&
        finKs.all fun kMax =>
          testBit64 initAliveM t &&
          I.conds.all fun cd =>
            (List.range (kMax + 1)).any fun k =>
              cd.varCode == names.getD k 999999 &&
              (List.range 5).all fun vi =>
                !testBit64 ((keepM.getD k #[]).getD vi 0) t ||
                decide (cd.lo ≤ 5 + vi ∧ 5 + vi ≤ cd.hi))

def buildMaxsatTables (pw2 mw2 : List InstPure) :
    Array Nat × Array Int × Int × Mask256 × Array (Array Mask256) × Array (Array Mask256) ×
    Array Int × Int × UInt64 × Array UInt64 × Array (Array UInt64) :=
  let rawVars := (pw2 ++ mw2).flatMap fun I => I.conds.map Cond.varCode
  let names := (dedupSortedNat (rawVars.mergeSort (fun a b => decide (a ≤ b)))).toArray
  let nv := names.size
  let wPlus := (pw2.map (·.weight)).toArray
  let initP := sumIntList (pw2.map (·.weight))
  let initAliveP := lowBits256Pure pw2.length
  let killP := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
    let vc := names.getD k 999999
    Array.ofFn (n := 5) fun ⟨vi, _⟩ =>
      let val := 5 + vi
      (List.range pw2.length).foldl (fun m t =>
        let I := pw2.getD t default
        if I.conds.any (fun cd => cd.varCode == vc && !(cd.lo ≤ val && val ≤ cd.hi)) then
          m.setBit t
        else m) Mask256.zero
  let keepP := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
    Array.ofFn (n := 5) fun ⟨vi, _⟩ =>
      let kl := (killP.getD k #[]).getD vi Mask256.zero
      (List.range pw2.length).foldl (fun m t =>
        if testBit256 kl t then m else m.setBit t) Mask256.zero
  let wMinus := (mw2.map (·.weight)).toArray
  let initSureM := sumIntList ((mw2.filter (·.conds.isEmpty)).map (·.weight))
  let initAliveM := (List.range mw2.length).foldl (fun m t =>
    if (mw2.getD t default).conds.isEmpty then m
    else m ||| ((1 : UInt64) <<< t.toUInt64)) (0 : UInt64)
  let keepM := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
    let vc := names.getD k 999999
    Array.ofFn (n := 5) fun ⟨vi, _⟩ =>
      let val := 5 + vi
      (List.range mw2.length).foldl (fun m t =>
        let I := mw2.getD t default
        if I.conds.any (fun cd => cd.varCode == vc && !(cd.lo ≤ val && val ≤ cd.hi)) then m
        else m ||| ((1 : UInt64) <<< t.toUInt64)) (0 : UInt64)
  let finishM := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
    (List.range mw2.length).foldl (fun m t =>
      let I := mw2.getD t default
      if I.conds.isEmpty then m
      else
        let ks := I.conds.filterMap fun cd => findIdxPure names.toList cd.varCode
        let maxK := ks.foldl max 0
        if maxK == k then m ||| ((1 : UInt64) <<< t.toUInt64) else m) (0 : UInt64)
  (names, wPlus, initP, initAliveP, keepP, killP, wMinus, initSureM, initAliveM, finishM, keepM)

def evalMaxsatChecked (pw2 mw2 : List InstPure) : Option Int :=
  let (names, wPlus, initP, initAliveP, keepP, killP, wMinus, initSureM, initAliveM, finishM, keepM) :=
    buildMaxsatTables pw2 mw2
  if !checkMaxsatSpec pw2 mw2 names wPlus initP initAliveP keepP killP
       wMinus initSureM initAliveM finishM keepM then none
  else
    let sentinel : Int := -1000000000
    let ans := maxsatSearchPure wPlus keepP killP wMinus finishM keepM
      names.size 0 initP initSureM initAliveP initAliveM sentinel
    some (if ans == sentinel then 0 else ans)

def checkKarpPure : Bool :=
  (cp3125Data.size == 3125) &&
  (List.range 5).all fun a =>
  (List.range 5).all fun b =>
  (List.range 5).all fun c =>
  (List.range 5).all fun dd =>
  (List.range 5).all fun e =>
    let idx := a * 625 + b * 125 + c * 25 + dd * 5 + e
    let cp := cp3125Data.getD idx (-1)
    if c + 5 ≤ 8 then
      let (_, mAll) := buildInSectorPure 10 [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] 2 rules281.toList
      let (pAll, _) := buildInSectorPure 10 [a + 5, b + 5, c + 5, dd + 5, e + 5, 5, 5, 5, 5, 5] 2 rules281.toList
      match evalMaxsatChecked pAll mAll with
      | none => false
      | some v => decide (v ≤ cp)
    else
      decide (0 ≤ cp)

theorem karpPure_verified : checkKarpPure = true := by native_decide

/-! ## 5. Pure Canonical Word Generators (`d = 5..8` and `d = 9..17`) -/

def cmpLexList : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpLexList xs ys
    | o   => o

def isCanonLinkPure (w : List Nat) : Bool :=
  let d := w.length
  (List.range d).all fun r =>
    let rot := (List.range d).map fun i => w.getD ((i + r) % d) 0
    let rev := (List.range d).map fun i => w.getD ((r + d - (i % d)) % d) 0
    cmpLexList rot w != .lt && cmpLexList rev w != .lt

def genCanonLinksPure (d : Nat) : List (List Nat) :=
  let rec go (rem : Nat) (pref : List Nat) : List (List Nat) :=
    match rem with
    | 0 =>
      if isCanonLinkPure pref then [pref] else []
    | rem' + 1 =>
      let lo := match pref.head? with | none => 5 | some v0 => v0
      ([5, 6, 7, 8, 9].filter (fun v => decide (lo ≤ v))).flatMap fun v =>
        go rem' (pref ++ [v])
  go d []

def cpMaxAtCenter (c : Nat) : Int :=
  (List.range 5).foldl (fun acc a =>
  (List.range 5).foldl (fun acc b =>
  (List.range 5).foldl (fun acc dd =>
  (List.range 5).foldl (fun acc e =>
    let v := cp3125Data.getD (a * 625 + b * 125 + (c - 5) * 25 + dd * 5 + e) 0
    if v > acc then v else acc) acc) acc) acc) (-1000000000 : Int)

def cpMaxGlobal : Int :=
  [5, 6, 7, 8, 9].foldl (fun acc c =>
    let v := cpMaxAtCenter c
    if v > acc then v else acc) (-1000000000 : Int)

def partialBoundPure (d : Nat) (emaxC : Array Int) (emaxAll : Int) (pref : List Nat) : Int :=
  let k := pref.length
  let baseQ : Int := 2520 * (6 - (d : Int))
  (List.range d).foldl (fun s i =>
    let term :=
      if 2 ≤ i && i + 2 < k then
        let idx := (pref.getD (i - 2) 5 - 5) * 625 +
                   (pref.getD (i - 1) 5 - 5) * 125 +
                   (pref.getD i 5 - 5) * 25 +
                   (pref.getD (i + 1) 5 - 5) * 5 +
                   (pref.getD (i + 2) 5 - 5)
        cp3125Data.getD idx 0
      else if i < k then
        emaxC.getD (pref.getD i 5) 0
      else
        emaxAll
    s + term) baseQ

def cycSumPure (d : Nat) (L : List Nat) : Int :=
  (List.range d).foldl (fun s i =>
    let idx := (L.getD ((i + d - 2) % d) 5 - 5) * 625 +
               (L.getD ((i + d - 1) % d) 5 - 5) * 125 +
               (L.getD i 5 - 5) * 25 +
               (L.getD ((i + 1) % d) 5 - 5) * 5 +
               (L.getD ((i + 2) % d) 5 - 5)
    s + cp3125Data.getD idx 0) (2520 * (6 - (d : Int)))

def genCplusWordsPure (d : Nat) : List (List Nat) :=
  let emaxC := Array.ofFn (n := 10) fun ⟨c, _⟩ => if 5 ≤ c && c ≤ 9 then cpMaxAtCenter c else 0
  let emaxAll := cpMaxGlobal
  let rec go (rem : Nat) (pref : List Nat) : List (List Nat) :=
    match rem with
    | 0 =>
      if isCanonLinkPure pref && decide (cycSumPure d pref ≥ 0) then [pref] else []
    | rem' + 1 =>
      let lo := match pref.head? with | none => 5 | some v0 => v0
      ([5, 6, 7, 8, 9].filter (fun v => decide (lo ≤ v))).flatMap fun v =>
        let pref' := pref ++ [v]
        if decide (partialBoundPure d emaxC emaxAll pref' ≥ 0) then go rem' pref' else []
  go d []

theorem deg16_pure_empty : (genCplusWordsPure 16).isEmpty = true := by native_decide
theorem deg17_pure_empty : (genCplusWordsPure 17).isEmpty = true := by native_decide

/-! ## 6. Pure `dfsPure` + Explicit `checkWordMasksSpec` + Hex Shard Verifier -/

def dfsPure (base : Int) (classes : Array (Array (Array Nat)))
    (wPlus : Array Int) (keepPlus killPlus : Array (Array Mask256))
    (wMinus : Array Int) (finishM : Array UInt64) (keepMinus : Array (Array UInt64))
    (readyEmb : Array Mask128) (keepEmb : Array (Array Mask128)) :
    Nat → Nat → Int → Int → Mask256 → UInt64 → Mask128 → Bool
  | rem, depth, curP, curM, aliveP, aliveM, aliveR =>
    if base + curP - curM ≤ 0 then true
    else if (aliveR.and (readyEmb.getD depth Mask128.zero)).isNonZero then true
    else
      match rem with
      | 0 => false
      | rem' + 1 =>
        let rowKeepP := keepPlus.getD depth #[]
        let rowKillP := killPlus.getD depth #[]
        let rowKeepM := keepMinus.getD depth #[]
        let rowKeepR := keepEmb.getD depth #[]
        let finM     := finishM.getD depth 0
        let nb       := (classes.getD depth #[]).size
        let stepB (b : Nat) : Bool :=
          if b ≥ nb then true
          else
            let deadPNow   := aliveP.and (rowKillP.getD b Mask256.zero)
            let np         := curP - sumMask256Pure deadPNow wPlus
            let nextAliveP := aliveP.and (rowKeepP.getD b Mask256.zero)
            let nextAliveM := aliveM &&& (rowKeepM.getD b 0)
            let satMNow    := nextAliveM &&& finM
            let nm         := curM + sumMask64Pure satMNow wMinus 0
            let nextAliveR := aliveR.and (rowKeepR.getD b Mask128.zero)
            dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
              rem' (depth + 1) np nm nextAliveP nextAliveM nextAliveR
        stepB 0 && stepB 1 && stepB 2 && stepB 3 && stepB 4

def classesOfPure (v : Nat) (allc : List InstPure) : Array (Array Nat) :=
  let ts := allc.flatMap fun inst =>
    (inst.conds.filter (fun cd => cd.varCode == v)).map fun cd => (cd.lo, cd.hi)
  let pat (x : Nat) : List Bool := ts.map fun (lo, hi) => decide (lo ≤ x ∧ x ≤ hi)
  let p9 := pat 9
  let c9 := ([5, 6, 7, 8, 9].filter (fun x => pat x == p9)).toArray
  let singles := ([5, 6, 7, 8].filter (fun x => pat x != p9)).map (fun x => #[x])
  (c9 :: singles).toArray

def checkWordMasksSpec (d : Nat) (link : List Nat) (plusL minusL : List InstPure)
    (embs : List EmbCert) (vars : Array Nat) (classes : Array (Array (Array Nat)))
    (wPlus : Array Int) (initPlusSum : Int) (initAliveP : Mask256)
    (keepPlus killPlus : Array (Array Mask256))
    (wMinus : Array Int) (initSureMinus : Int) (initAliveM : UInt64)
    (finishM : Array UInt64) (keepMinus : Array (Array UInt64))
    (initAliveR : Mask128) (readyEmb : Array Mask128) (keepEmb : Array (Array Mask128)) : Bool :=
  let nv := vars.size
  let nP := plusL.length
  let nM := minusL.length
  let nR := embs.length
  decide (nP ≤ 256) &&
  decide (nM ≤ 64) &&
  decide (nR ≤ 128) &&
  (classes.size == nv) &&
  (wPlus.size == nP) &&
  (wMinus.size == nM) &&
  (keepPlus.size == nv) &&
  (killPlus.size == nv) &&
  (finishM.size == nv) &&
  (keepMinus.size == nv) &&
  (readyEmb.size == nv + 1) &&
  (keepEmb.size == nv) &&
  (initPlusSum == sumIntList (plusL.map (·.weight))) &&
  (initSureMinus == sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight))) &&
  (List.range 256).all (fun t => testBit256 initAliveP t == decide (t < nP)) &&
  (List.range nP).all (fun t =>
    let I := plusL.getD t default
    decide (0 ≤ I.weight) && (wPlus.getD t (-1) == I.weight)) &&
  (List.range nv).all (fun k =>
    let clsK := classes.getD k #[]
    let nb := clsK.size
    decide (1 ≤ nb ∧ nb ≤ 5) &&
    ([5, 6, 7, 8, 9].all fun val =>
      (List.range nb).any fun b => decide (val ∈ (clsK.getD b #[]).toList)) &&
    ((keepPlus.getD k #[]).size == nb) &&
    ((killPlus.getD k #[]).size == nb) &&
    ((keepMinus.getD k #[]).size == nb) &&
    ((keepEmb.getD k #[]).size == nb) &&
    (List.range nb).all fun b =>
      let S := (clsK.getD b #[]).toList
      let kp := (keepPlus.getD k #[]).getD b Mask256.zero
      let kl := (killPlus.getD k #[]).getD b Mask256.zero
      (List.range nP).all fun t =>
        let kt := testBit256 kp t
        let dt := testBit256 kl t
        (!(kt && dt)) && (kt || dt) &&
        (!dt || (plusL.getD t default).conds.any fun cd =>
          cd.varCode == vars.getD k 999999 &&
          S.all (fun val => !(cd.lo ≤ val && val ≤ cd.hi)))) &&
  (List.range 64).all (fun t =>
    if t ≥ nM then !testBit64 initAliveM t && (List.range nv).all (fun k => !testBit64 (finishM.getD k 0) t)
    else
      let I := minusL.getD t default
      decide (0 ≤ I.weight) && (wMinus.getD t (-1) == I.weight) &&
      if I.conds.isEmpty then
        !testBit64 initAliveM t && (List.range nv).all (fun k => !testBit64 (finishM.getD k 0) t)
      else
        let finKs := (List.range nv).filter fun k => testBit64 (finishM.getD k 0) t
        decide (finKs.length ≤ 1) &&
        finKs.all fun kMax =>
          testBit64 initAliveM t &&
          I.conds.all fun cd =>
            (List.range (kMax + 1)).any fun k =>
              cd.varCode == vars.getD k 999999 &&
              (List.range (classes.getD k #[]).size).all fun b =>
                !testBit64 ((keepMinus.getD k #[]).getD b 0) t ||
                ((classes.getD k #[]).getD b #[]).toList.all fun val =>
                  decide (cd.lo ≤ val ∧ val ≤ cd.hi)) &&
  (List.range (nv + 1)).all (fun dep =>
    (List.range 128).all fun r =>
      if !testBit128 (readyEmb.getD dep Mask128.zero) r then true
      else
        decide (r < nR) &&
        testBit128 initAliveR r &&
        match verifyEmbWitness d link.toArray vars activeCfgs586 (embs.getD r default),
              verifyEmbPure d link activeCfgs586 (embs.getD r default) with
        | some reqArr, some reqPure =>
          reqArr.toList.all (fun p => decide (p ∈ reqPure)) &&
          reqPure.all (fun p => decide (p ∈ reqArr.toList)) &&
          reqArr.toList.all fun (vc, degReq) =>
            (List.range dep).any fun k =>
              vars.getD k 999999 == vc &&
              (List.range (classes.getD k #[]).size).all fun b =>
                !testBit128 ((keepEmb.getD k #[]).getD b Mask128.zero) r ||
                ((classes.getD k #[]).getD b #[] == #[degReq])
        | _, _ => false)

def verifyWordPure (d : Nat) (link : List Nat) (embs : List EmbCert) : Bool :=
  let (plusL, minusL) := buildUbPure d link
  let base : Int := 2520 * (6 - (d : Int))
  let initPlusSum := sumIntList (plusL.map (·.weight))
  let initSureMinus := sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight))
  if base + initPlusSum - initSureMinus ≤ 0 then true
  else
    let allc := plusL ++ minusL
    let rawVars := allc.flatMap fun I => I.conds.map Cond.varCode
    let uniqVars := dedupSortedNat (rawVars.mergeSort (fun a b => decide (a ≤ b)))
    let vars := (uniqVars.mergeSort (fun a b => siteKeyLt a b || a == b)).toArray
    let nv := vars.size
    let classes := Array.ofFn (n := nv) fun ⟨k, _⟩ => classesOfPure (vars.getD k 0) allc
    let wPlus := (plusL.map (·.weight)).toArray
    let initAliveP := lowBits256Pure plusL.length
    let killPlus := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
      let vc := vars.getD k 999999
      let clsK := classes.getD k #[]
      Array.ofFn (n := clsK.size) fun ⟨b, _⟩ =>
        let rep := (clsK.getD b #[]).getD 0 5
        (List.range plusL.length).foldl (fun m t =>
          let I := plusL.getD t default
          if I.conds.any (fun cd => cd.varCode == vc && !(cd.lo ≤ rep && rep ≤ cd.hi)) then
            m.setBit t
          else m) Mask256.zero
    let keepPlus := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
      let clsK := classes.getD k #[]
      Array.ofFn (n := clsK.size) fun ⟨b, _⟩ =>
        let kl := (killPlus.getD k #[]).getD b Mask256.zero
        (List.range plusL.length).foldl (fun m t =>
          if testBit256 kl t then m else m.setBit t) Mask256.zero
    let wMinus := (minusL.map (·.weight)).toArray
    let initAliveM := (List.range minusL.length).foldl (fun m t =>
      if (minusL.getD t default).conds.isEmpty then m
      else m ||| ((1 : UInt64) <<< t.toUInt64)) (0 : UInt64)
    let keepMinus := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
      let vc := vars.getD k 999999
      let clsK := classes.getD k #[]
      Array.ofFn (n := clsK.size) fun ⟨b, _⟩ =>
        let rep := (clsK.getD b #[]).getD 0 5
        (List.range minusL.length).foldl (fun m t =>
          let I := minusL.getD t default
          if I.conds.any (fun cd => cd.varCode == vc && !(cd.lo ≤ rep && rep ≤ cd.hi)) then m
          else m ||| ((1 : UInt64) <<< t.toUInt64)) (0 : UInt64)
    let finishM := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
      (List.range minusL.length).foldl (fun m t =>
        let I := minusL.getD t default
        if I.conds.isEmpty then m
        else
          let ks := I.conds.filterMap fun cd => findIdxPure vars.toList cd.varCode
          let maxK := ks.foldl max 0
          if maxK == k then m ||| ((1 : UInt64) <<< t.toUInt64) else m) (0 : UInt64)
    let reqOpts := embs.map fun ec => verifyEmbWitness d link.toArray vars activeCfgs586 ec
    let initAliveR := (List.range embs.length).foldl (fun m r =>
      match reqOpts.getD r none with
      | none => m
      | some rq =>
        if rq.toList.all (fun p => (findIdxPure vars.toList p.1).isSome) then m.setBit r
        else m) Mask128.zero
    let readyEmb := Array.ofFn (n := nv + 1) fun ⟨dep, _⟩ =>
      (List.range embs.length).foldl (fun m r =>
        match reqOpts.getD r none with
        | none => m
        | some rq =>
          if rq.toList.all (fun p =>
              match findIdxPure vars.toList p.1 with
              | some k => decide (k < dep)
              | none => false) then m.setBit r
          else m) Mask128.zero
    let keepEmb := Array.ofFn (n := nv) fun ⟨k, _⟩ =>
      let vc := vars.getD k 999999
      let clsK := classes.getD k #[]
      Array.ofFn (n := clsK.size) fun ⟨b, _⟩ =>
        let S := clsK.getD b #[]
        (List.range embs.length).foldl (fun m r =>
          match reqOpts.getD r none with
          | none => m
          | some rq =>
            if rq.toList.any (fun p => p.1 == vc && !(S.size == 1 && S.getD 0 0 == p.2)) then m
            else m.setBit r) Mask128.zero
    checkWordMasksSpec d link plusL minusL embs vars classes
      wPlus initPlusSum initAliveP keepPlus killPlus
      wMinus initSureMinus initAliveM finishM keepMinus
      initAliveR readyEmb keepEmb &&
    dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
      nv 0 initPlusSum initSureMinus initAliveP initAliveM initAliveR

/-! ## 7. Pure Structural Hex Stream Reader & Degree Shard Verifier -/

def readNatsPure : Nat → ByteArray → Nat → Option (List Nat × Nat)
  | 0, _, pos => some ([], pos)
  | k + 1, bs, pos =>
    match readHex3 bs pos, readNatsPure k bs (pos + 3) with
    | some v, some (vs, pos') => some (v :: vs, pos')
    | _, _ => none

def parseEmbsListPure : Nat → ByteArray → Nat → Option (List EmbCert × Nat)
  | 0, _, pos => some ([], pos)
  | k + 1, bs, pos =>
    match readHex3 bs pos, readHex3 bs (pos + 3) with
    | some cfgId, some m =>
      match readNatsPure m bs (pos + 6) with
      | none => none
      | some (phiL, pos1) =>
        match readHex3 bs pos1, readNatsPure m bs (pos1 + 3) with
        | some sigCode, some (shL, pos2) =>
          let sigma : Int := if sigCode == 2 then 1 else if sigCode == 0 then -1 else 0
          if sigma == 0 then none
          else
            match parseEmbsListPure k bs pos2 with
            | none => none
            | some (rest, pos3) =>
              some ({ cfgId, phi := phiL.toArray, sigma, shifts := shL.toArray } :: rest, pos3)
        | _, _ => none
    | _, _ => none

def verifyWordsLoopPure (d : Nat) (bs : ByteArray) : List (List Nat) → Nat → Bool
  | [], pos => pos == bs.size
  | expLink :: rest, pos =>
    match readNatsPure d bs pos with
    | none => false
    | some (lk, pos1) =>
      (lk == expLink) &&
      match readHex3 bs pos1 with
      | none => false
      | some nEmbs =>
        match parseEmbsListPure nEmbs bs (pos1 + 3) with
        | none => false
        | some (embs, pos2) =>
          verifyWordPure d expLink embs &&
          verifyWordsLoopPure d bs rest pos2

def expectedWordsPure (d : Nat) : List (List Nat) :=
  if d ≤ 8 then genCanonLinksPure d else genCplusWordsPure d

def verifyShardPure (d : Nat) (hexCert : String) : Bool :=
  let expected := expectedWordsPure d
  let bs := hexCert.toUTF8
  match readHex6 bs 0 with
  | none => false
  | some nWords =>
    (nWords == expected.length) &&
    verifyWordsLoopPure d bs expected 6

end DischargingPure
"""

pure_lean = pure_lean.replace("__INV_STR__", inv_str)
(DDIR / "DischargingPure.lean").write_text(pure_lean)
print(f"Wrote DischargingPure.lean ({len(pure_lean)} bytes)")

shards = [
    ("0", [5, 6, 10]),
    ("1", [9, 14, 15]),
    ("2", [11, 12]),
    ("3", [7, 8, 13]),
]

for tag, ds in shards:
    imps = "\n".join(f"import CertD{d:02d}" for d in ds)
    thms = "\n".join(
        f"theorem certPure_d{d:02d}_ok : verifyShardPure {d} certHexD{d:02d} = true := by native_decide"
        for d in ds
    )
    src = f"""import DischargingPure
{imps}

namespace DischargingPure
open DischargingExec

{thms}

end DischargingPure
"""
    (DDIR / f"CertPure{tag}.lean").write_text(src)
    print(f"Wrote CertPure{tag}.lean (degs={ds})")
