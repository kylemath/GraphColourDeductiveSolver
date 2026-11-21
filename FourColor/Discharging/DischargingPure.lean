import EmbWitnessPure
import DischargingData633

/-!
# DischargingPure: Pure Symbolic Walk Translator, Rule Fitting, & Dihedral Link Canonicality

Provides 100% pure, `Init`-only, structural-recursion specifications for:
1. `rules66` structural validity and mirror-involution checks (`mirrorPerm66_ok`, `rules66_valid_ok`),
   verified directly inside Lean 4's pure C++ kernel (`by decide +kernel`, zero `native_decide`).
2. Direct symbolic 2-ball walk translation (`symSpoke`, `symHat`, `symFan`) and rule fitting
   (`fitRulePure`, `buildOutAllPure`, `buildInAllGen`, `buildUbGen`).
3. Dihedral 1-ring link canonicality (`cmpLexList`, `isCanonLinkPure`) and cyclic 3-gram charge
   upper bound (`cycSumPure`).

Zero `sorry`, zero `@[extern]`, zero `native_decide`, zero bitmasks, zero hex decoders.
-/

namespace DischargingPure

open DischargingExec EmbWitnessPure

/-! ## 1. Structural Facts on `rules66` and `mirrorPerm66` (Pure Kernel) -/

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

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem mirrorPerm66_ok : checkMirrorInv66 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules66_valid_ok : checkRulesValid66 = true := by decide +kernel

/-! ## 2. Direct Symbolic Walk Translator (`SymDeg`) & Pure Rule Fitting -/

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

/-! ## 3. Dihedral Link Canonicality (`isCanonLinkPure`) & Cyclic 3-Gram Sum (`cycSumPure`) -/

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

def cycSumPure (d : Nat) (L : List Nat) : Int :=
  (List.range d).foldl (fun s i =>
    let idx := (L.getD ((i + d - 2) % d) 5 - 5) * 625 +
               (L.getD ((i + d - 1) % d) 5 - 5) * 125 +
               (L.getD i 5 - 5) * 25 +
               (L.getD ((i + 1) % d) 5 - 5) * 5 +
               (L.getD ((i + 2) % d) 5 - 5)
    s + cp3125Data.getD idx 0) (10 * (6 - (d : Int)))

end DischargingPure
