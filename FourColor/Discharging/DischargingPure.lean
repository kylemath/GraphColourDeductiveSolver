import EmbWitnessPure
import DischargingData633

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

/-! ## 1. Structural Facts on `rules66` and `mirrorPerm66` -/

def mirrorPerm66 : Array Nat := mirrorPermOfSchemas schemas35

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

def checkMirrorInv66 : Bool :=
  (rules66.size == 66) &&
  (mirrorPerm66.size == 66) &&
  (List.range 66).all fun i =>
    let j := mirrorPerm66.getD i 999
    decide (j < 66) &&
    (mirrorPerm66.getD j 999 == i) &&
    (mirrorPart3B (rules66.getD i default) == rules66.getD j default)

def checkRulesValid66 : Bool :=
  (rules66.size == 66) &&
  (List.range 66).all fun i => validRulePure (rules66.getD i default)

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

def mergeSortedCondsAux (cur : Cond) : List Cond → Option (List Cond)
  | [] => if cur.lo ≤ cur.hi then some [cur] else none
  | c2 :: rest =>
    if cur.varCode == c2.varCode then
      let lo := max cur.lo c2.lo
      let hi := min cur.hi c2.hi
      if lo > hi then none
      else mergeSortedCondsAux { varCode := cur.varCode, lo, hi } rest
    else
      if cur.lo > cur.hi then none
      else (mergeSortedCondsAux c2 rest).map (cur :: ·)

def mergeSortedConds : List Cond → Option (List Cond)
  | [] => some []
  | c :: rest => mergeSortedCondsAux c rest

def insertCondSorted (c : Cond) : List Cond → List Cond
  | [] => [c]
  | x :: xs => if Nat.ble c.varCode x.varCode then c :: x :: xs else x :: insertCondSorted c xs

def sortCondsPure : List Cond → List Cond
  | [] => []
  | c :: cs => insertCondSorted c (sortCondsPure cs)

def mergeCondsPure (raw : List Cond) : Option (List Cond) :=
  mergeSortedConds (sortCondsPure raw)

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

def buildInAllGen (ps : List Part3B) (d : Nat) (link : List Nat) :
    List Nat → List InstPure × List InstPure
  | [] => ([], [])
  | i :: is =>
    let (p1, m1) := buildInSectorPure d link i ps
    let (p2, m2) := buildInAllGen ps d link is
    (p1 ++ p2, m1 ++ m2)

def buildUbGen (ps : List Part3B) (d : Nat) (link : List Nat) : List InstPure × List InstPure :=
  let (po, mo) := if 5 ≤ d && d ≤ 8 then buildOutAllPure d link ps else ([], [])
  let (pi, mi) := buildInAllGen ps d link (List.range d)
  (po ++ pi, mo ++ mi)

def buildInAllPure (d : Nat) (link : List Nat) (is : List Nat) : List InstPure × List InstPure :=
  buildInAllGen rules66.toList d link is

def buildUbPure (d : Nat) (link : List Nat) : List InstPure × List InstPure :=
  buildUbGen rules66.toList d link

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
  let baseQ : Int := 10 * (6 - (d : Int))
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
    s + cp3125Data.getD idx 0) (10 * (6 - (d : Int)))

def genCplusWordsPure (d : Nat) : List (List Nat) :=
  let emaxC := Array.ofFn (n := 10) fun ⟨c, _⟩ => if 5 ≤ c && c ≤ 9 then cpMaxAtCenter c else 0
  let emaxAll := cpMaxGlobal
  let rec go (rem : Nat) (pref : List Nat) : List (List Nat) :=
    match rem with
    | 0 =>
      if isCanonLinkPure pref && decide (cycSumPure d pref > 0) then [pref] else []
    | rem' + 1 =>
      let lo := match pref.head? with | none => 5 | some v0 => v0
      ([5, 6, 7, 8, 9].filter (fun v => decide (lo ≤ v))).flatMap fun v =>
        let pref' := pref ++ [v]
        if decide (partialBoundPure d emaxC emaxAll pref' > 0) then go rem' pref' else []
  go d []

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
        match verifyEmbPure d link activeCfgs633 (embs.getD r default) with
        | some reqPure =>
          reqPure.all fun (vc, degReq) =>
            (List.range dep).any fun k =>
              vars.getD k 999999 == vc &&
              (List.range (classes.getD k #[]).size).all fun b =>
                !testBit128 ((keepEmb.getD k #[]).getD b Mask128.zero) r ||
                ((classes.getD k #[]).getD b #[] == #[degReq])
        | none => false)

def verifyWordPure (d : Nat) (link : List Nat) (embs : List EmbCert) : Bool :=
  let (plusL, minusL) := buildUbPure d link
  let base : Int := 10 * (6 - (d : Int))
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
    let reqOpts := embs.map fun ec => verifyEmbPure d link activeCfgs633 ec
    let initAliveR := (List.range embs.length).foldl (fun m r =>
      match reqOpts.getD r none with
      | none => m
      | some rq =>
        if rq.all (fun p => (findIdxPure vars.toList p.1).isSome) then m.setBit r
        else m) Mask128.zero
    let readyEmb := Array.ofFn (n := nv + 1) fun ⟨dep, _⟩ =>
      (List.range embs.length).foldl (fun m r =>
        match reqOpts.getD r none with
        | none => m
        | some rq =>
          if rq.all (fun p =>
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
            if rq.any (fun p => p.1 == vc && !(S.size == 1 && S.getD 0 0 == p.2)) then m
            else m.setBit r) Mask128.zero
    checkWordMasksSpec d link plusL minusL embs vars classes
      wPlus initPlusSum initAliveP keepPlus killPlus
      wMinus initSureMinus initAliveM finishM keepMinus
      initAliveR readyEmb keepEmb &&
    dfsPure base classes wPlus keepPlus killPlus wMinus finishM keepMinus readyEmb keepEmb
      nv 0 initPlusSum initSureMinus initAliveP initAliveM initAliveR

/-! ## 7. First-Principles 2-Ball Embedding Discovery & Optional Cached Shard Verifier -/

/-- Local 2-ball neighbor row around site `hv` (independent of outer `rep` pinches on interior slots). -/
def baseRow2Ball (d M : Nat) (link Z : List Nat) (hv g : Nat) : Option (List Nat) :=
  if hv == 0 then
    if d == g then some ((List.range d).map fun i => 1 + i) else none
  else if 1 ≤ hv && hv ≤ d then
    let i := hv - 1
    let L := link.getD i 0
    if L ≤ 8 && L == g then
      some ([0, 1 + (i + d - 1) % d, 1 + d + (i + d - 1) % d] ++
        (List.range (L - 5)).map (fun j0 => 1 + 2 * d + 3 * i + j0) ++
        [1 + d + i, 1 + (i + 1) % d])
    else none
  else if 1 + d ≤ hv && hv < 1 + 2 * d then
    if 5 ≤ g && g ≤ 8 then
      let i := hv - 1 - d
      match findIdxPure Z hv with
      | none => none
      | some t =>
        some ([Z.getD ((t + 1) % M) 999999, 1 + (i + 1) % d, 1 + i,
               Z.getD ((t + M - 1) % M) 999999] ++ List.replicate (g - 4) 2000)
    else none
  else if 1 + 2 * d ≤ hv && hv < 1 + 5 * d then
    if 5 ≤ g && g ≤ 8 then
      let q := hv - 1 - 2 * d
      let i := q / 3
      let j := (q % 3) + 1
      if link.getD i 0 ≥ 9 && j == 2 then none
      else
        match findIdxPure Z hv with
        | none => none
        | some t =>
          some ([Z.getD ((t + 1) % M) 999999, 1 + i, Z.getD ((t + M - 1) % M) 999999] ++
            List.replicate (g - 3) 2000)
    else none
  else none

/-- Propagates a candidate anchor `(a0 ↦ 1 + i, sh0, sigma)` across all interior edges of `cfg`. -/
def propagateEmbAux (d M : Nat) (link Z : List Nat) (cfg : ConfigSpec) (sigma : Int) :
    Nat → List Nat → Array (Option Nat) → Array Nat → Option EmbCert
  | 0, _, _, _ => none
  | _fuel + 1, [], phiOpt, shifts =>
    if (List.range cfg.m).all (fun a => (phiOpt.getD a none).isSome) then
      let ec : EmbCert := {
        cfgId  := cfg.id
        phi    := phiOpt.map (fun o => o.getD 0)
        sigma  := sigma
        shifts := shifts }
      if (verifyEmbPure d link activeCfgs633 ec).isSome then some ec else none
    else none
  | fuel + 1, u :: qRest, phiOpt, shifts =>
    let gu := cfg.deg.getD u 0
    let shu := shifts.getD u 0
    let hvu := (phiOpt.getD u none).getD 999999
    match baseRow2Ball d M link Z hvu gu with
    | none => none
    | some rfa =>
      let rowU := (cfg.rot.getD u #[]).toList
      let stepNbr (acc : Option (List Nat × Array (Option Nat) × Array Nat)) (k : Nat) :=
        match acc with
        | none => none
        | some (qCur, pCur, sCur) =>
          let (isR, b) := rowU.getD k (true, 0)
          if isR then some (qCur, pCur, sCur)
          else
            let fv := rfa.getD (slotIdxPure shu gu sigma k) 999999
            if fv ≥ 2000 then none
            else
              match pCur.getD b none with
              | some fvb => if fvb == fv then some (qCur, pCur, sCur) else none
              | none =>
                if (List.range cfg.m).any (fun x => pCur.getD x none == some fv) then none
                else
                  let gb := cfg.deg.getD b 0
                  let rowB := (cfg.rot.getD b #[]).toList
                  match baseRow2Ball d M link Z fv gb,
                        findIdxPure rfa hvu,
                        (List.range gb).find? (fun kb => rowB.getD kb (true, 0) == (false, u)) with
                  | some rfb, _, some kb =>
                    match findIdxPure rfb hvu with
                    | none => none
                    | some slotB =>
                      let shb := Int.toNat (((slotB : Int) - sigma * (kb : Int)).emod (gb : Int))
                      some (qCur ++ [b], pCur.set! b (some fv), sCur.set! b shb)
                  | _, _, _ => none
      match (List.range gu).foldl stepNbr (some (qRest, phiOpt, shifts)) with
      | none => none
      | some (qNext, pNext, sNext) => propagateEmbAux d M link Z cfg sigma fuel qNext pNext sNext

/-- First-principles 2-ball embedding finder: discovers all valid `EmbCert`s of `rsst633Configs`
around `(d, link)` directly from cyclic rotation propagation, deduplicated by degree requirements. -/
def find2BallEmbsPure (d : Nat) (link : List Nat) : List EmbCert :=
  let Z := buildZPure d link
  let M := Z.length
  let raw : List EmbCert :=
    rsst633Configs.toList.flatMap fun cfg =>
      (List.range cfg.m).flatMap fun a0 =>
        let g0 := cfg.deg.getD a0 0
        if !(5 ≤ g0 && g0 ≤ 8) then []
        else
          (List.range d).flatMap fun i =>
            if link.getD i 0 != g0 then []
            else
              (List.range g0).flatMap fun (k0 : Nat) =>
                ([-1, 1] : List Int).filterMap fun sigma =>
                  let sh0 := Int.toNat (((0 : Int) - sigma * (k0 : Int)).emod (g0 : Int))
                  let phi0 := (Array.replicate cfg.m (none : Option Nat)).set! a0 (some (1 + i))
                  let shs0 := (Array.replicate cfg.m 0).set! a0 sh0
                  propagateEmbAux d M link Z cfg sigma (cfg.m + 1) [a0] phi0 shs0
  let rec dedupReqs : List EmbCert → List (List (Nat × Nat)) → List EmbCert
    | [], _ => []
    | ec :: rest, seen =>
      match verifyEmbPure d link activeCfgs633 ec with
      | none => dedupReqs rest seen
      | some rq =>
        let rqSorted := rq.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 == b.1 ∧ a.2 ≤ b.2)))
        if seen.contains rqSorted then dedupReqs rest seen
        else ec :: dedupReqs rest (rqSorted :: seen)
  (dedupReqs raw []).take 128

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

def verifyWordAutoPure (d : Nat) (w : List Nat) : Bool :=
  let (plusL, minusL) := buildUbPure d w
  let base : Int := 10 * (6 - (d : Int))
  let initPlusSum := sumIntList (plusL.map (·.weight))
  let initSureMinus := sumIntList ((minusL.filter (·.conds.isEmpty)).map (·.weight))
  if base + initPlusSum - initSureMinus ≤ 0 then true
  else verifyWordPure d w (find2BallEmbsPure d w)

/-- Parameterized shard verifier:
- `useCached = false`: discovers all 2-ball embeddings on the fly via `find2BallEmbsPure` (zero external certs).
- `useCached = true` : verifies pre-generated witness streams (`CertD05`–`CertD14`) through `verifyEmbPure`. -/
def verifyShardPureMode (useCached : Bool) (d : Nat) (hexCert : String) : Bool :=
  let expected := expectedWordsPure d
  if !useCached then
    expected.all (verifyWordAutoPure d)
  else
    let bs := hexCert.toUTF8
    match readHex6 bs 0 with
    | none => false
    | some nWords =>
      (nWords == expected.length) &&
      verifyWordsLoopPure d bs expected 6

/-- Default shard-verification mode (`true` validates the 10 witness shards `CertD05`–`CertD14` via `verifyEmbPure`). -/
def useHardcodedShardCerts : Bool := true

def verifyShardPure (d : Nat) (hexCert : String) : Bool :=
  verifyShardPureMode useHardcodedShardCerts d hexCert

end DischargingPure
