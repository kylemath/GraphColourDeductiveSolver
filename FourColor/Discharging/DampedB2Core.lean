import DischargingPure

/-!
# DampedB2Core: Unified 1-Root Damped-Envelope 2-Ball Verifier (`0` `native_decide`)

Replaces the two-stage `SpokeCoverTree` + `6,376`-hyperbracelet `WildcardCore` architecture with:
1. **Single Unified `B2Node` Inductive Type** starting directly from the unconstrained 2-ball box
   `List.replicate (5 * d) (5, 9)` on every degree `5 ≤ d ≤ 14`:
   - `.Z` — Damped equilibrium (`10 * (6 - d) + dampedEnvelopeIn - forcedOut ≤ 0`),
   - `.E eid` — Verified 2-ball `seedK3` patch witness (`eid < embCount`),
   - `.C s isRev` — Dihedral symmetry prune (`checkCanonPrune`),
   - `.G gid rot isRev` — Dihedral gauge jump to shared checkpoint `gid`,
   - `.S x mid lo hi` — Interval refinement on 2-ball coordinate `x < 5 * d`.
2. **Deterministic Pairwise Mutex-Clique Envelope (`buildMutexCliques`, `sumCliquesMax`)**:
   Automatically partitions all candidate incoming rules `(r5 ++ r6 ++ r7 ++ r8)` on sector `i`
   into `4–7` pairwise mutually-exclusive cliques (exploiting disjoint spoke degrees `(i, L, L)`
   as well as disjoint hat/fan partitions such as `R12`/`R13`), collapsing unsplit sector phantom
   sums from `+67` down to `≤ 8` (`≤ 6` with `cp3Nat` on `d ≥ 9`) and eliminating `> 77%` of all
   2-ball certificate leaves.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero bitmasks, zero hex strings.
-/

namespace DampedB2Core

open DischargingExec DischargingPure EmbWitnessPure

abbrev Iv := Nat × Nat
abbrev CondIv := Nat × Nat × Nat
abbrev OutRule := Nat × List CondIv
abbrev InRule := Nat × List (List CondIv)
abbrev InClique := List InRule
abbrev SecBuckets := List InRule × List InRule × List InRule × List InRule

/-- Unified 2-ball relaxation node starting from `[5..9]^{5d}` (no separate `SpokeCoverTree`). -/
inductive B2Node where
  | Z : B2Node
  | E : Nat → Nat → Bool → B2Node
  | C : Nat → Bool → B2Node
  | G : Nat → Nat → Bool → B2Node
  | S : Nat → Nat → B2Node → B2Node → B2Node

inductive BinTrie (α : Type) where
  | leaf : α → BinTrie α
  | node : BinTrie α → BinTrie α → BinTrie α

def buildTrieAux {α : Type} (dflt : α) : Nat → List α → BinTrie α × List α
  | 0, [] => (.leaf dflt, [])
  | 0, x :: xs => (.leaf x, xs)
  | dep + 1, xs =>
      let (l, xs1) := buildTrieAux dflt dep xs
      let (r, xs2) := buildTrieAux dflt dep xs1
      (.node l r, xs2)

def lookupTrie {α : Type} (dflt : α) : BinTrie α → List Nat → Nat → α
  | .leaf v, _, _ => v
  | .node l r, half :: hs, idx =>
      if Nat.blt idx half then lookupTrie dflt l hs idx else lookupTrie dflt r hs (idx - half)
  | .node _ _, [], _ => dflt

def halvesOf : Nat → List Nat
  | 0 => []
  | k + 1 => Nat.shiftLeft 1 k :: halvesOf k

/-! ## 1. Structural Positivity & No-R2 Property of `rules66` -/

def rangeIsFullPure (r : Range) : Bool :=
  Nat.beq r.lo 5 && Nat.beq r.hi 9

def intPosToNat : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def rulePosNoR2 (p : Part3B) : Bool :=
  Nat.blt 0 (intPosToNat p.weight) &&
  (List.range p.nU).all fun j =>
    let sj := (p.nU - 2 + j) % p.nU
    let sb := p.subsU.getD j default
    (!Nat.ble 3 sj || !Nat.ble (sj + 2) p.nU || rangeIsFullPure sb.hat) &&
    (!Nat.ble 2 sj || !Nat.ble (sj + 2) p.nU || sb.fans.toList.all rangeIsFullPure)

def checkRulesPosNoR2 : Bool :=
  rules66.toList.all rulePosNoR2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rules66_pos_noR2_ok : checkRulesPosNoR2 = true := by decide +kernel

/-! ## 2. Box Accessors, Condition Narrowing, & Pairwise Mutex-Clique Envelope -/

def getIv : List Iv → Nat → Iv
  | [], _ => (0, 100)
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getIv xs n

def setIv : Nat → Iv → List Iv → List Iv
  | _, _, [] => []
  | 0, iv, _ :: xs => iv :: xs
  | n + 1, iv, x :: xs => x :: setIv n iv xs

def condForced (box : List Iv) : List CondIv → Bool
  | [] => true
  | (k, clo, chi) :: rest =>
      let (blo, bhi) := getIv box k
      if Nat.ble clo blo && Nat.ble bhi chi then condForced box rest else false

/-- Two sorted/unsorted condition lists are mutually exclusive if they assign disjoint intervals
to at least one common variable `k`. -/
def condListsDisjoint (cs1 cs2 : List CondIv) : Bool :=
  cs1.any fun (k1, lo1, hi1) =>
    cs2.any fun (k2, lo2, hi2) =>
      Nat.beq k1 k2 && (Nat.blt hi1 lo2 || Nat.blt hi2 lo1)

/-- Two disjunctive `InRule`s cannot fire simultaneously if every pair of branches clashes. -/
def inRulesDisjoint (r1 r2 : InRule) : Bool :=
  r1.2.all fun cs1 => r2.2.all fun cs2 => condListsDisjoint cs1 cs2

def insertRuleDescW (r : InRule) : List InRule → List InRule
  | [] => [r]
  | x :: xs => if Nat.ble x.1 r.1 then r :: x :: xs else x :: insertRuleDescW r xs

def sortRulesDescW : List InRule → List InRule
  | [] => []
  | r :: rs => insertRuleDescW r (sortRulesDescW rs)

/-- Deterministic greedy partitioning of `InRule`s into pairwise mutually-exclusive cliques. -/
def insertIntoCliques (r : InRule) : List InClique → List InClique
  | [] => [[r]]
  | clq :: rest =>
      if clq.all (inRulesDisjoint r) then (r :: clq) :: rest
      else clq :: insertIntoCliques r rest

def buildMutexCliquesAux : List InRule → List InClique
  | [] => []
  | r :: rs => insertIntoCliques r (buildMutexCliquesAux rs)

def buildMutexCliques (rs : List InRule) : List InClique :=
  buildMutexCliquesAux (sortRulesDescW rs)

inductive NarrowRes where
  | dead    : NarrowRes
  | same    : NarrowRes
  | changed : List CondIv → NarrowRes

def narrowCondsFast (x blo bhi : Nat) : List CondIv → NarrowRes
  | [] => .same
  | (k, clo, chi) :: rest =>
      if Nat.blt x k then .same
      else if Nat.beq k x then
        if Nat.ble blo chi && Nat.ble clo bhi then
          if Nat.ble clo blo && Nat.ble bhi chi then
            match narrowCondsFast x blo bhi rest with
            | .dead => .dead
            | .same => .changed rest
            | .changed r => .changed r
          else
            match narrowCondsFast x blo bhi rest with
            | .dead => .dead
            | .same => .same
            | .changed r => .changed ((k, clo, chi) :: r)
        else .dead
      else
        match narrowCondsFast x blo bhi rest with
        | .dead => .dead
        | .same => .same
        | .changed r => .changed ((k, clo, chi) :: r)

def narrowOut (x blo bhi : Nat) : List OutRule → Nat → List OutRule × Nat
  | [], acc => ([], acc)
  | (w, cs) :: rest, acc =>
      match narrowCondsFast x blo bhi cs with
      | .dead => narrowOut x blo bhi rest acc
      | .same =>
          match cs with
          | [] => narrowOut x blo bhi rest (acc + w)
          | _ =>
              let p := narrowOut x blo bhi rest acc
              ((w, cs) :: p.1, p.2)
      | .changed [] => narrowOut x blo bhi rest (acc + w)
      | .changed cs2 =>
          let p := narrowOut x blo bhi rest acc
          ((w, cs2) :: p.1, p.2)

def narrowBrs (x blo bhi : Nat) : List (List CondIv) → List (List CondIv)
  | [] => []
  | cs :: rest =>
      match narrowCondsFast x blo bhi cs with
      | .dead => narrowBrs x blo bhi rest
      | .same => cs :: narrowBrs x blo bhi rest
      | .changed [] => [[]]
      | .changed cs2 => cs2 :: narrowBrs x blo bhi rest

def narrowInSec (x blo bhi : Nat) : List InRule → List InRule
  | [] => []
  | r :: rest =>
      let (w, brs) := r
      match brs with
      | [[]] => r :: narrowInSec x blo bhi rest
      | _ =>
          match narrowBrs x blo bhi brs with
          | [] => narrowInSec x blo bhi rest
          | b2 => (w, b2) :: narrowInSec x blo bhi rest

def narrowCliquesInSec (x blo bhi : Nat) : List InClique → List InClique
  | [] => []
  | clq :: rest =>
      match narrowInSec x blo bhi clq with
      | [] => narrowCliquesInSec x blo bhi rest
      | clq2 => clq2 :: narrowCliquesInSec x blo bhi rest

def varPos (d x : Nat) : Nat :=
  if Nat.blt x d then x
  else if Nat.blt x (2 * d) then x - d
  else (x - 2 * d) / 3

def secRel (d x j : Nat) : Bool :=
  let u := varPos d x
  let df := (u + d - j) % d
  Nat.ble df 2 || Nat.ble (d - 2) df

def narrowCliquesBySecRel (d x blo bhi : Nat) : Nat → List (List InClique) → List (List InClique)
  | _, [] => []
  | j, secClqs :: rest =>
      (if secRel d x j then narrowCliquesInSec x blo bhi secClqs else secClqs) ::
        narrowCliquesBySecRel d x blo bhi (j + 1) rest

def initNarrowConds (d : Nat) (sp : List Iv) : List CondIv → Option (List CondIv)
  | [] => some []
  | (k, clo, chi) :: rest =>
      if Nat.blt k d then
        let (blo, bhi) := getIv sp k
        if Nat.ble blo chi && Nat.ble clo bhi then
          if Nat.ble clo blo && Nat.ble bhi chi then
            initNarrowConds d sp rest
          else
            match initNarrowConds d sp rest with
            | none => none
            | some r => some ((k, clo, chi) :: r)
        else none
      else
        some ((k, clo, chi) :: rest)

def initNarrowOut (d : Nat) (sp : List Iv) : List OutRule → Nat → List OutRule × Nat
  | [], acc => ([], acc)
  | (w, cs) :: rest, acc =>
      match initNarrowConds d sp cs with
      | none => initNarrowOut d sp rest acc
      | some [] => initNarrowOut d sp rest (acc + w)
      | some cs2 =>
          let p := initNarrowOut d sp rest acc
          ((w, cs2) :: p.1, p.2)

def initNarrowBrs (d : Nat) (sp : List Iv) : List (List CondIv) → List (List CondIv)
  | [] => []
  | cs :: rest =>
      match initNarrowConds d sp cs with
      | none => initNarrowBrs d sp rest
      | some [] => [[]]
      | some cs2 => cs2 :: initNarrowBrs d sp rest

def initNarrowInSec (d : Nat) (sp : List Iv) : List InRule → List InRule
  | [] => []
  | (w, brs) :: rest =>
      match initNarrowBrs d sp brs with
      | [] => initNarrowInSec d sp rest
      | b2 => (w, b2) :: initNarrowInSec d sp rest

def initNarrowCliquesInSec (d : Nat) (sp : List Iv) : List InClique → List InClique
  | [] => []
  | clq :: rest =>
      match initNarrowInSec d sp clq with
      | [] => initNarrowCliquesInSec d sp rest
      | clq2 => clq2 :: initNarrowCliquesInSec d sp rest

def selectBuckets (lo hi : Nat) (b : SecBuckets) : List InRule :=
  let (r5, r6, r7, r8) := b
  let a8 := if Nat.ble lo 8 && Nat.ble 8 hi then r8 else []
  let a7 := if Nat.ble lo 7 && Nat.ble 7 hi then r7 ++ a8 else a8
  let a6 := if Nat.ble lo 6 && Nat.ble 6 hi then r6 ++ a7 else a7
  if Nat.ble lo 5 && Nat.ble 5 hi then r5 ++ a6 else a6

/-- Builds mutex cliques BEFORE narrowing so `(i, L, L)` spoke-degree disjointness is captured! -/
def initSelectAndClique (d : Nat) (spFull : List Iv) : List Iv → List SecBuckets → List (List InClique)
  | (lo, hi) :: sps, b :: bs =>
      initNarrowCliquesInSec d spFull (buildMutexCliques (selectBuckets lo hi b)) ::
        initSelectAndClique d spFull sps bs
  | _, _ => []

/-! ## 3. Damped Clique-Envelope Charge Bound & Unified `verifyB2Node` -/

def cp3Nat (b c dd : Nat) : Nat :=
  let beta5 (x : Nat) : Nat := if Nat.beq x 0 then 2 else if Nat.beq x 1 then 1 else 0
  let beta6 (x : Nat) : Nat := if Nat.beq x 0 then 3 else if Nat.beq x 1 then 2 else 0
  if Nat.beq c 0 then 2 + beta5 b + beta5 dd
  else if Nat.beq c 1 then beta6 b + beta6 dd
  else if Nat.beq c 2 then
    if Nat.ble b 1 && Nat.ble dd 1 then beta6 b + beta6 dd
    else if (Nat.beq b 0 && Nat.beq dd 2) || (Nat.beq b 2 && Nat.beq dd 0) then 3
    else if Nat.ble b 1 || Nat.ble dd 1 then 2
    else 0
  else if Nat.beq c 3 then
    if Nat.beq b 0 && Nat.beq dd 0 then 4 else 0
  else 0

def maxRuleW : List InRule → Nat → Nat
  | [], mx => mx
  | (w, _) :: rest, mx => maxRuleW rest (if Nat.blt mx w then w else mx)

def sumCliquesMax : List InClique → Nat → Nat
  | [], acc => acc
  | clq :: rest, acc => sumCliquesMax rest (acc + maxRuleW clq 0)

def sumAllSmallCliques : List (List InClique) → Nat → Nat
  | [], acc => acc
  | s :: rest, acc => sumAllSmallCliques rest (sumCliquesMax s acc)

def sumAllLargeCliquesLoop (ivFirst : Iv) : Iv → List Iv → List (List InClique) → Nat → Nat
  | _, [], _, acc => acc
  | (blo, _), [(clo, _)], [s], acc =>
      let rw := sumCliquesMax s 0
      let cw := cp3Nat (blo - 5) (clo - 5) (ivFirst.1 - 5)
      acc + (if Nat.ble rw cw then rw else cw)
  | (blo, _), (clo, _) :: (dlo, dhi) :: restSp, s :: restAi, acc =>
      let rw := sumCliquesMax s 0
      let cw := cp3Nat (blo - 5) (clo - 5) (dlo - 5)
      sumAllLargeCliquesLoop ivFirst (clo, 0) ((dlo, dhi) :: restSp) restAi
        (acc + (if Nat.ble rw cw then rw else cw))
  | _, _, _, acc => acc

def takeSpokes : Nat → List Iv → Iv → List Iv × Iv
  | 0, _, last => ([], last)
  | 1, x :: _, _ => ([x], x)
  | n + 2, x :: xs, last =>
      let p := takeSpokes (n + 1) xs last
      (x :: p.1, p.2)
  | _, [], last => ([], last)

def dampedLeafCheck (d : Nat) (box : List Iv) (outAcc : Nat) (ai : List (List InClique)) : Bool :=
  if Nat.ble d 8 then
    if Nat.beq d 5 then Nat.ble (10 + sumAllSmallCliques ai 0) outAcc
    else Nat.ble (sumAllSmallCliques ai 0) (10 * (d - 6) + outAcc)
  else
    let (spBox, ivLast) := takeSpokes d box (5, 9)
    match spBox with
    | iv0 :: _ =>
        Nat.beq spBox.length d && Nat.beq ai.length d &&
        Nat.ble (sumAllLargeCliquesLoop iv0 ivLast spBox ai 0) (10 * (d - 6))
    | [] => false

def validSpokeBox : Nat → List Iv → Bool
  | 0, [] => true
  | k + 1, (lo, hi) :: rest =>
      Nat.ble 5 lo && Nat.ble lo hi && Nat.ble hi 9 && validSpokeBox k rest
  | _, _ => false

def dihIdxFast (d s : Nat) (isRev : Bool) (k : Nat) : Nat :=
  if isRev then
    if Nat.beq k 0 then s
    else if Nat.ble k s then s - k
    else s + d - k
  else
    let ks := k + s
    if Nat.blt ks d then ks else ks - d

def divMod3Fast : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | n + 3 => let p := divMod3Fast n; (p.1 + 1, p.2)

/-- Dihedral 2-ball coordinate pullback from frame `(T'', D')` rotated by `rot` (and optionally
mirrored when `isRev = true`) back into `(T', D0)`'s 2-ball coordinate space `0 .. 5 * d - 1`. -/
def dihB2Coord (d rot : Nat) (isRev : Bool) (box : List Iv) (k : Nat) : Option Nat :=
  if Nat.blt k d then
    some (dihIdxFast d rot isRev k)
  else if Nat.blt k (2 * d) then
    let i := k - d
    let i' :=
      if isRev then dihIdxFast d rot true (if Nat.beq (i + 1) d then 0 else i + 1)
      else dihIdxFast d rot false i
    some (d + i')
  else if Nat.blt k (5 * d) then
    let (i, r) := divMod3Fast (k - 2 * d)
    let ni := dihIdxFast d rot isRev i
    if !isRev then
      some (2 * d + 3 * ni + r)
    else
      let (splo, sphi) := getIv box ni
      if Nat.beq splo sphi && Nat.ble 6 splo && Nat.ble splo 8 && Nat.blt (r + 5) splo then
        some (2 * d + 3 * ni + (splo - 6 - r))
      else none
  else none

/-- Checks whether every condition `(k, clo, chi)` of a canonical embedding holds on `box`
after applying the dihedral orientation `(rot, isRev)`. -/
def condForcedDih (d rot : Nat) (isRev : Bool) (box : List Iv) : List CondIv → Bool
  | [] => true
  | (k, clo, chi) :: rest =>
      match dihB2Coord d rot isRev box k with
      | none => false
      | some tk =>
          let (blo, bhi) := getIv box tk
          if Nat.ble clo blo && Nat.ble bhi chi then condForcedDih d rot isRev box rest else false

def checkCanonPrune (d : Nat) (box : List Iv) (s : Nat) (isRev : Bool) : Bool :=
  Nat.blt s d &&
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, k =>
        let tk := dihIdxFast d s isRev k
        if Nat.beq tk k then go fuel (k + 1)
        else
          let (_, hiT) := getIv box tk
          let (loO, _) := getIv box k
          if Nat.blt hiT loO then true
          else if Nat.beq hiT loO then go fuel (k + 1)
          else false
  go d 0

def checkGaugeJump (d gaugeCount : Nat) (gHalves : List Nat) (gTree : BinTrie (List Iv))
    (box : List Iv) (gid rot : Nat) (isRev : Bool) : Bool :=
  Nat.blt gid gaugeCount &&
  let gSp := lookupTrie [] gTree gHalves gid
  Nat.blt rot d && validSpokeBox d gSp &&
  let rec goSp : Nat → List Iv → Bool
    | _, [] => true
    | i0, (hlo, hhi) :: rest =>
        let tk0 := dihIdxFast d rot isRev i0
        let (b0, b1) := getIv box tk0
        if Nat.ble hlo b0 && Nat.ble b1 hhi then goSp (i0 + 1) rest else false
  goSp 0 gSp

/-- Unified 2-ball node verifier:
- When `allowRoot = true` (walking from the single blank `[5..9]^{5d}` root), `.C` and `.G` are
  enabled alongside `.Z`, `.E`, and `.S`.
- When `allowRoot = false` (verifying a shared gauge checkpoint), only `.Z`, `.E`, and `.S` are
  permitted so gauge jumps are strictly acyclic (`depth ≤ 1`). -/
def verifyB2Node (allowRoot : Bool) (d embCount gaugeCount : Nat)
    (embHalves : List Nat) (embTree : BinTrie (List CondIv))
    (gHalves : List Nat) (gTree : BinTrie (List Iv))
    (box : List Iv) (outAcc : Nat) (ao : List OutRule) (ai : List (List InClique)) : B2Node → Bool
  | .Z => dampedLeafCheck d box outAcc ai
  | .E eid rot isRev =>
      Nat.blt eid embCount && Nat.blt rot d &&
      condForcedDih d rot isRev box (lookupTrie [] embTree embHalves eid)
  | .C s isRev =>
      allowRoot && checkCanonPrune d box s isRev
  | .G gid rot isRev =>
      allowRoot && checkGaugeJump d gaugeCount gHalves gTree box gid rot isRev
  | .S x mid lo hi =>
      match getIv box x with
      | (blo, bhi) =>
      Nat.blt x (5 * d) &&
      Nat.ble blo mid && Nat.blt mid bhi &&
      match narrowOut x blo mid ao outAcc, narrowOut x (mid + 1) bhi ao outAcc with
      | (ao1, acc1), (ao2, acc2) =>
      verifyB2Node allowRoot d embCount gaugeCount embHalves embTree gHalves gTree
        (setIv x (blo, mid) box) acc1 ao1 (narrowCliquesBySecRel d x blo mid 0 ai) lo &&
      verifyB2Node allowRoot d embCount gaugeCount embHalves embTree gHalves gTree
        (setIv x (mid + 1, bhi) box) acc2 ao2 (narrowCliquesBySecRel d x (mid + 1) bhi 0 ai) hi

def checkGaugeCheckpoint (d embCount : Nat) (embHalves : List Nat) (b2Init : List Iv)
    (outRules : List OutRule) (secBuckets : List SecBuckets)
    (embTree : BinTrie (List CondIv)) (sp : List Iv) (tr : B2Node) : Bool :=
  validSpokeBox d sp &&
  Nat.beq b2Init.length (4 * d) &&
  (b2Init.all fun (lo, hi) => Nat.beq lo 5 && Nat.beq hi 9) &&
  match initNarrowOut d sp outRules 0 with
  | (ao0, acc0) =>
  verifyB2Node false d embCount 0 embHalves embTree [] (.leaf [])
    (sp ++ b2Init) acc0 ao0 (initSelectAndClique d sp sp secBuckets) tr

def checkRootB2 (d embCount gaugeCount : Nat)
    (embHalves : List Nat) (embTree : BinTrie (List CondIv))
    (gHalves : List Nat) (gTree : BinTrie (List Iv))
    (spInit b2Init : List Iv)
    (outRules : List OutRule) (secBuckets : List SecBuckets) (rootNode : B2Node) : Bool :=
  validSpokeBox d spInit &&
  (spInit.all fun (lo, hi) => Nat.beq lo 5 && Nat.beq hi 9) &&
  Nat.beq b2Init.length (4 * d) &&
  (b2Init.all fun (lo, hi) => Nat.beq lo 5 && Nat.beq hi 9) &&
  match initNarrowOut d spInit outRules 0 with
  | (ao0, acc0) =>
  verifyB2Node true d embCount gaugeCount embHalves embTree gHalves gTree
    (spInit ++ b2Init) acc0 ao0 (initSelectAndClique d spInit spInit secBuckets) rootNode

/-! ## 4. First-Principles Rule Compilation (`compileOutRules` & `compileInBuckets`) -/

def mergeCondIvAux (cur : CondIv) : List CondIv → Option (List CondIv)
  | [] =>
      let (_, lo, hi) := cur
      if Nat.ble lo hi then some [cur] else none
  | (k2, lo2, hi2) :: rest =>
      let (k1, lo1, hi1) := cur
      if Nat.beq k1 k2 then
        let lo := if Nat.ble lo1 lo2 then lo2 else lo1
        let hi := if Nat.ble hi1 hi2 then hi1 else hi2
        if Nat.blt hi lo then none
        else mergeCondIvAux (k1, lo, hi) rest
      else
        if Nat.blt hi1 lo1 then none
        else
          match mergeCondIvAux (k2, lo2, hi2) rest with
          | none => none
          | some r => some (cur :: r)

def insCondIv (c : CondIv) : List CondIv → List CondIv
  | [] => [c]
  | x :: xs => if Nat.ble c.1 x.1 then c :: x :: xs else x :: insCondIv c xs

def sortCondIv : List CondIv → List CondIv
  | [] => []
  | c :: cs => insCondIv c (sortCondIv cs)

def normCondIv (raw : List CondIv) : Option (List CondIv) :=
  match sortCondIv raw with
  | [] => some []
  | c :: rest => mergeCondIvAux c rest

def addRangeCond (k : Nat) (r : Range) (acc : List CondIv) : List CondIv :=
  if rangeIsFullPure r then acc else (k, r.lo, r.hi) :: acc

def compileOutAt (d i : Nat) (p : Part3B) : Option OutRule :=
  let wNat := intPosToNat p.weight
  if !Nat.beq p.nV 0 || !Nat.beq p.nU d || !Nat.beq p.subsU.size d || Nat.beq wNat 0 then none
  else
    let rec goSubs : List Sub → Nat → Option (List CondIv)
      | [], _ => some []
      | sb :: rest, j =>
          let sj := (d - 2 + j) % d
          let k := (i + sj) % d
          let c1 := addRangeCond k sb.sp []
          let c2 := addRangeCond (d + (k + d - 1) % d) sb.hat c1
          let fansL := sb.fans.toList
          let oFans : Option (List CondIv) :=
            if fansL.all rangeIsFullPure then some c2
            else if Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                    Nat.beq fansL.length (sb.sp.lo - 5) then
              let rec goFans : List Range → Nat → List CondIv → List CondIv
                | [], _, acc => acc
                | rf :: rfs, fi, acc => goFans rfs (fi + 1) (addRangeCond (2 * d + 3 * k + fi) rf acc)
              some (goFans fansL 0 ((k, sb.sp.lo, sb.sp.lo) :: c2))
            else none
          match oFans, goSubs rest (j + 1) with
          | some cf, some cr => some (cf ++ cr)
          | _, _ => none
    match goSubs p.subsU.toList 0 with
    | none => none
    | some raw =>
        match normCondIv raw with
        | none => none
        | some cs => some (wNat, cs)

def compileOutRules (d : Nat) (ps : List Part3B) : List OutRule :=
  if !(Nat.ble 5 d && Nat.ble d 8) then []
  else
    ps.flatMap fun p =>
      (List.range d).filterMap fun i => compileOutAt d i p

def compileInFans (d i L : Nat) (cpOpt cnOpt : Option (Nat × Nat × Nat)) (sj : Nat) :
    List Range → Nat → List CondIv → Option (List CondIv)
  | [], _, accF => some accF
  | rf :: rfs, fi, accF =>
      let im1 := (i + d - 1) % d
      let im2 := (i + d - 2) % d
      let ip1 := (i + 1) % d
      if Nat.beq sj 0 then
        if Nat.ble 6 d && Nat.ble d 8 && Nat.blt fi (d - 5) then
          compileInFans d i L cpOpt cnOpt sj rfs (fi + 1) (addRangeCond ((i + 3 + fi) % d) rf accF)
        else none
      else if Nat.beq sj 1 then
        match cpOpt with
        | some (loP, hiP, valP) =>
            if Nat.beq loP hiP && Nat.ble 6 valP && Nat.ble valP 8 && Nat.blt fi (valP - 5) then
              let tgt := if Nat.beq fi 0 then d + im2 else 2 * d + 3 * im1 + (fi - 1)
              compileInFans d i L cpOpt cnOpt sj rfs (fi + 1) (addRangeCond tgt rf accF)
            else none
        | none => none
      else if Nat.beq sj (L - 1) then
        match cnOpt with
        | some (loN, hiN, valN) =>
            if Nat.beq loN hiN && Nat.ble 6 valN && Nat.ble valN 8 && Nat.blt fi (valN - 5) then
              let tgt := if Nat.blt (fi + 1) (valN - 5) then 2 * d + 3 * ip1 + (fi + 1) else d + ip1
              compileInFans d i L cpOpt cnOpt sj rfs (fi + 1) (addRangeCond tgt rf accF)
            else none
        | none => none
      else none

def compileInSubs (d i L : Nat) (cpOpt cnOpt : Option (Nat × Nat × Nat)) :
    List Sub → Nat → List CondIv → Option (List CondIv)
  | [], _, acc => normCondIv acc
  | sb :: rest, j, acc =>
      let im1 := (i + d - 1) % d
      let im2 := (i + d - 2) % d
      let ip1 := (i + 1) % d
      let ip2 := (i + 2) % d
      let dClamp := if Nat.ble d 9 then d else 9
      let sj := (L - 2 + j) % L
      let oSp : Option (List CondIv) :=
        if rangeIsFullPure sb.sp then some acc
        else if Nat.beq sj 0 then
          if Nat.ble sb.sp.lo dClamp && Nat.ble dClamp sb.sp.hi then some acc else none
        else if Nat.beq sj 1 then some (addRangeCond im1 sb.sp acc)
        else if Nat.beq sj (L - 1) then some (addRangeCond ip1 sb.sp acc)
        else if Nat.beq sj 2 then some (addRangeCond (d + im1) sb.sp acc)
        else if Nat.beq sj (L - 2) then some (addRangeCond (d + i) sb.sp acc)
        else some (addRangeCond (2 * d + 3 * i + (sj - 3)) sb.sp acc)
      match oSp with
      | none => none
      | some acc1 =>
        let oHat : Option (List CondIv) :=
          if rangeIsFullPure sb.hat then some acc1
          else if Nat.beq sj 0 then some (addRangeCond ip2 sb.hat acc1)
          else if Nat.beq sj 1 then some (addRangeCond im2 sb.hat acc1)
          else if Nat.beq sj (L - 1) then
            match cnOpt with
            | none => none
            | some (_, _, valN) =>
                let tgt := if Nat.beq valN 5 then d + ip1 else 2 * d + 3 * ip1
                some (addRangeCond tgt sb.hat acc1)
          else if Nat.beq sj 2 then
            match cpOpt with
            | none => none
            | some (_, _, valP) =>
                let tgt := if Nat.beq valP 5 then d + im2 else 2 * d + 3 * im1 + (valP - 6)
                some (addRangeCond tgt sb.hat acc1)
          else none
        match oHat with
        | none => none
        | some acc2 =>
          let fansL := sb.fans.toList
          if fansL.all rangeIsFullPure then
            compileInSubs d i L cpOpt cnOpt rest (j + 1) acc2
          else if !(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                    Nat.beq fansL.length (sb.sp.lo - 5)) then
            none
          else
            match compileInFans d i L cpOpt cnOpt sj fansL 0 acc2 with
            | none => none
            | some acc3 => compileInSubs d i L cpOpt cnOpt rest (j + 1) acc3

def compileInBranch (d i L : Nat) (subsL : List Sub)
    (cpOpt cnOpt : Option (Nat × Nat × Nat)) : Option (List CondIv) :=
  let im1 := (i + d - 1) % d
  let ip1 := (i + 1) % d
  let initC : List CondIv :=
    let c0 := [(i, L, L)]
    let c1 := match cpOpt with | none => c0 | some (loP, hiP, _) => (im1, loP, hiP) :: c0
    match cnOpt with | none => c1 | some (loN, hiN, _) => (ip1, loN, hiN) :: c1
  compileInSubs d i L cpOpt cnOpt subsL 0 initC

def compileInAtDeg (d i targetDeg : Nat) (p : Part3B) : Option InRule :=
  let L := p.nU
  let wNat := intPosToNat p.weight
  if !Nat.beq L targetDeg || !Nat.beq p.nV 0 || !Nat.ble L 8 || !Nat.beq p.subsU.size L || Nat.beq wNat 0 then none
  else
    let subsL := p.subsU.toList
    let needPrevFan := (List.range L).any fun j =>
      Nat.beq ((L - 2 + j) % L) 1 && !(subsL.getD j fullSub).fans.toList.all rangeIsFullPure
    let needPrevHat := (List.range L).any fun j =>
      Nat.beq ((L - 2 + j) % L) 2 && !rangeIsFullPure (subsL.getD j fullSub).hat
    let needNextFan := (List.range L).any fun j =>
      Nat.beq ((L - 2 + j) % L) (L - 1) && !(subsL.getD j fullSub).fans.toList.all rangeIsFullPure
    let needNextHat := (List.range L).any fun j =>
      Nat.beq ((L - 2 + j) % L) (L - 1) && !rangeIsFullPure (subsL.getD j fullSub).hat
    let casesPrev : List (Option (Nat × Nat × Nat)) :=
      if needPrevFan then [some (6, 6, 6), some (7, 7, 7), some (8, 8, 8)]
      else if needPrevHat then [some (5, 5, 5), some (6, 6, 6), some (7, 7, 7), some (8, 9, 8)]
      else [none]
    let casesNext : List (Option (Nat × Nat × Nat)) :=
      if needNextFan then [some (6, 6, 6), some (7, 7, 7), some (8, 8, 8)]
      else if needNextHat then [some (5, 5, 5), some (6, 9, 6)]
      else [none]
    let brs := casesPrev.flatMap fun cp =>
      casesNext.filterMap fun cn =>
        compileInBranch d i L subsL cp cn
    match brs with
    | [] => none
    | _  => some (wNat, brs)

def compileInBuckets (d : Nat) (ps : List Part3B) : List SecBuckets :=
  (List.range d).map fun i =>
    (ps.filterMap (compileInAtDeg d i 5),
     ps.filterMap (compileInAtDeg d i 6),
     ps.filterMap (compileInAtDeg d i 7),
     ps.filterMap (compileInAtDeg d i 8))

/-! ## 5. Pure-Kernel 2-Ball Embedding & Gauge Trie Verifiers -/

def getNatD : List Nat → Nat → Nat → Nat
  | [], _, dflt => dflt
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, dflt => getNatD xs n dflt

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: ys => if Nat.beq x y then true else memNat x ys

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => if memNat x xs then false else nodupNat xs

def findIdxFast : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, target, idx => if Nat.beq x target then some idx else findIdxFast xs target (idx + 1)

def nextMod (u M : Nat) : Nat :=
  let u1 := u + 1
  if Nat.blt u1 M then u1 else 0

def prevMod (u M : Nat) : Nat :=
  if Nat.beq u 0 then M - 1 else u - 1

def buildZSectorFast (d i L : Nat) : List Nat :=
  if Nat.beq L 9 then
    [1 + 2 * d + 3 * i, 1000 + 2 * i, 1000 + 2 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i]
  else if Nat.beq L 8 then
    [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i]
  else if Nat.beq L 7 then
    [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + d + i]
  else if Nat.beq L 6 then
    [1 + 2 * d + 3 * i, 1 + d + i]
  else
    [1 + d + i]

def buildZFast (d : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, L :: Ls => buildZSectorFast d i L ++ buildZFast d (i + 1) Ls

def collectPinchHats (d : Nat) : List Nat → List Nat → List Nat
  | hv :: hvs, g :: gs =>
      if Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d) && Nat.beq g 5 then
        hv :: collectPinchHats d hvs gs
      else collectPinchHats d hvs gs
  | _, _ => []

def walkRightFast (M : Nat) (Z pinchHats : List Nat) : Nat → Nat → Nat
  | 0, u => u
  | fuel + 1, u =>
      let u1 := nextMod u M
      if memNat (getNatD Z u1 999999) pinchHats then walkRightFast M Z pinchHats fuel u1 else u

def slotIdxFast (sh g : Nat) (isPos : Bool) (k : Nat) : Nat :=
  if isPos then
    let s := sh + k
    if Nat.blt s g then s else s - g
  else
    if Nat.beq k 0 then sh
    else if Nat.ble k sh then sh - k
    else sh + g - k

def divMod3 : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | n + 3 => let p := divMod3 n; (p.1 + 1, p.2)

def rfRowFast (d M : Nat) (link Z pinchHats : List Nat) (a hv g : Nat) : Option (List Nat) :=
  if Nat.beq hv 0 then
    if Nat.beq d g then
      let rec rng : Nat → Nat → List Nat | 0, _ => [] | n + 1, c => (1 + c) :: rng n (c + 1)
      some (rng d 0)
    else none
  else if Nat.ble 1 hv && Nat.ble hv d then
    let i := hv - 1
    let L := getNatD link i 0
    if Nat.ble L 8 && Nat.beq L g then
      let im1 := if Nat.beq i 0 then d - 1 else i - 1
      let ip1 := if Nat.beq (i + 1) d then 0 else i + 1
      let fans :=
        if Nat.beq L 5 then []
        else if Nat.beq L 6 then [1 + 2 * d + 3 * i]
        else if Nat.beq L 7 then [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1]
        else [1 + 2 * d + 3 * i, 1 + 2 * d + 3 * i + 1, 1 + 2 * d + 3 * i + 2]
      some ([0, 1 + im1, 1 + d + im1] ++ fans ++ [1 + d + i, 1 + ip1])
    else none
  else if Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d) then
    if Nat.ble 5 g && Nat.ble g 8 then
      let i := hv - 1 - d
      let ip1 := if Nat.beq (i + 1) d then 0 else i + 1
      match findIdxFast Z hv 0 with
      | none => none
      | some t =>
          let tm1 := prevMod t M
          let tp1 := nextMod t M
          let base := [getNatD Z tp1 999999, 1 + ip1, 1 + i, getNatD Z tm1 999999,
                       2000 + walkRightFast M Z pinchHats M tm1]
          if Nat.beq g 5 then some base
          else
            let priv :=
              if Nat.beq g 6 then []
              else if Nat.beq g 7 then [3000 + 10 * a]
              else [3000 + 10 * a, 3000 + 10 * a + 1]
            some (base ++ priv ++ [2000 + walkRightFast M Z pinchHats M t])
    else none
  else if Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d) then
    if Nat.ble 5 g && Nat.ble g 8 then
      let (i, r) := divMod3 (hv - 1 - 2 * d)
      if Nat.ble 9 (getNatD link i 0) && Nat.beq r 1 then none
      else
        match findIdxFast Z hv 0 with
        | none => none
        | some t =>
            let tm1 := prevMod t M
            let tp1 := nextMod t M
            let priv :=
              if Nat.beq g 5 then []
              else if Nat.beq g 6 then [3000 + 10 * a]
              else if Nat.beq g 7 then [3000 + 10 * a, 3000 + 10 * a + 1]
              else [3000 + 10 * a, 3000 + 10 * a + 1, 3000 + 10 * a + 2]
            some ([getNatD Z tp1 999999, 1 + i, getNatD Z tm1 999999,
                   2000 + walkRightFast M Z pinchHats M tm1] ++ priv ++
                  [2000 + walkRightFast M Z pinchHats M t])
    else none
  else none

def findRingFvFast (isPos : Bool) : List Nat → List Nat → List (List (Bool × Nat)) → List (List Nat) → Nat → Option Nat
  | g :: gs, sh :: shs, rc :: rcs, rfa :: rfas, t =>
      let rec goK : Nat → List (Bool × Nat) → Option Nat
        | _, [] => none
        | k, (isR, v) :: rest =>
            if isR && Nat.beq v t then some (getNatD rfa (slotIdxFast sh g isPos k) 999999)
            else goK (k + 1) rest
      match goK 0 rc with
      | some fv => some fv
      | none => findRingFvFast isPos gs shs rcs rfas t
  | _, _, _, _, _ => none

def getSpIv (sp : List CondIv) (i : Nat) : Nat × Nat :=
  let rec go : List CondIv → Nat × Nat
    | [] => (5, 9)
    | (k, lo, hi) :: rest => if Nat.beq k i then (lo, hi) else go rest
  go sp

def validSpReqs (d : Nat) : List CondIv → Bool
  | [] => true
  | (k, lo, hi) :: rest =>
      Nat.blt k d && Nat.ble 5 lo && Nat.ble lo hi && Nat.ble hi 9 &&
      !(rest.any fun (k2, _, _) => Nat.beq k k2) &&
      validSpReqs d rest

def mkSampleLink (d : Nat) (spReqs : List CondIv) : List Nat :=
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | n + 1, i => (getSpIv spReqs i).1 :: go n (i + 1)
  go d 0

def localSpokeSound (d : Nat) (phi : List Nat) (spReqs : List CondIv) : Bool :=
  validSpReqs d spReqs &&
  let rec go : List Nat → Bool
    | [] => true
    | hv :: rest =>
        let ok :=
          if Nat.beq hv 0 then true
          else if Nat.ble 1 hv && Nat.ble hv d then
            let (lo, hi) := getSpIv spReqs (hv - 1)
            Nat.beq lo hi && Nat.ble hi 8
          else if Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d) then
            let i := hv - 1 - d
            let ip1 := if Nat.beq (i + 1) d then 0 else i + 1
            let (loI, hiI) := getSpIv spReqs i
            let (loN, hiN) := getSpIv spReqs ip1
            (Nat.beq loI hiI || Nat.ble 8 loI) &&
            ((Nat.beq loN 5 && Nat.beq hiN 5) || Nat.ble 6 loN)
          else if Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d) then
            let (i, r) := divMod3 (hv - 1 - 2 * d)
            let (loI, hiI) := getSpIv spReqs i
            Nat.beq loI hiI && Nat.ble (6 + r) loI && Nat.ble loI 8
          else false
        if ok then go rest else false
  go phi

def checkEmbAtCfg (m ring : Nat) (deg : List Nat) (rotLists : List (List (Bool × Nat)))
    (d : Nat) (phi : List Nat) (isPos : Bool) (shifts : List Nat)
    (spReqs b2Reqs : List CondIv) : Bool :=
  let link := mkSampleLink d spReqs
  let Z := buildZFast d 0 link
  let M := Z.length
  let pinchHats := collectPinchHats d phi deg
  let rec buildRows : Nat → List Nat → List Nat → Option (List (List Nat))
    | _, [], [] => some []
    | a, hv :: hvs, g :: gs =>
        match rfRowFast d M link Z pinchHats a hv g, buildRows (a + 1) hvs gs with
        | some rfa, some rest =>
            if Nat.beq rfa.length g && nodupNat rfa then some (rfa :: rest) else none
        | _, _ => none
    | _, _, _ => none
  Nat.ble 5 d && Nat.ble d 14 && Nat.blt 0 ring && Nat.blt 0 m && Nat.blt 0 M &&
  Nat.beq phi.length m && Nat.beq shifts.length m && Nat.beq deg.length m && Nat.beq rotLists.length m &&
  nodupNat phi && localSpokeSound d phi spReqs &&
  Nat.blt pinchHats.length M &&
  match buildRows 0 phi deg with
  | none => false
  | some rfRows =>
      let rec buildRho : Nat → Nat → Option (List Nat)
        | 0, _ => some []
        | rRem + 1, t =>
            match findRingFvFast isPos deg shifts rotLists rfRows t, buildRho rRem (t + 1) with
            | some fv, some rest => some (fv :: rest)
            | _, _ => none
      match buildRho ring 0 with
      | none => false
      | some rhoList =>
          let rec checkRot : List Nat → List Nat → List (List (Bool × Nat)) → List (List Nat) → Bool
            | g :: gs, sh :: shs, rc :: rcs, rfa :: rfas =>
                Nat.blt 0 g && Nat.blt sh g && Nat.beq rc.length g &&
                let rec goK : Nat → List (Bool × Nat) → Bool
                  | _, [] => true
                  | k, (isR, v) :: rest =>
                      let fv := getNatD rfa (slotIdxFast sh g isPos k) 999999
                      let okSlot :=
                        if !isR then Nat.blt v m && Nat.beq fv (getNatD phi v 999999)
                        else Nat.blt v ring && !memNat fv phi && Nat.beq (getNatD rhoList v 999998) fv
                      if okSlot then goK (k + 1) rest else false
                goK 0 rc && checkRot gs shs rcs rfas
            | [], [], [], [] => true
            | _, _, _, _ => false
          let rec checkReqs : List Nat → List Nat → Bool
            | hv :: hvs, g :: gs =>
                let okReq :=
                  if Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d) then
                    let x := d + (hv - 1 - d)
                    b2Reqs.any fun (k, lo, hi) => Nat.beq k x && Nat.beq lo g && Nat.beq hi g
                  else if Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d) then
                    let x := 2 * d + (hv - 1 - 2 * d)
                    b2Reqs.any fun (k, lo, hi) => Nat.beq k x && Nat.beq lo g && Nat.beq hi g
                  else true
                if okReq then checkReqs hvs gs else false
            | _, _ => true
          checkRot deg shifts rotLists rfRows && checkReqs phi deg

abbrev FastCfg := Nat × Nat × List Nat × List (List (Bool × Nat))

def toFastCfg (c : ConfigSpec) : FastCfg :=
  (c.m, c.ring, c.deg.toList, c.rot.toList.map Array.toList)

def cfgTrie10 : BinTrie FastCfg :=
  (buildTrieAux (0, 0, [], []) 10 (rsst633Configs.toList.map toFastCfg)).1

def cfgHalves10 : List Nat := [512, 256, 128, 64, 32, 16, 8, 4, 2, 1]

abbrev EmbWildItem := Nat × List Nat × Bool × List Nat × List CondIv × List CondIv

def toEmbCert (e : EmbWildItem) : EmbCert :=
  let (cid, phi, isPos, shs, _, _) := e
  { cfgId := cid, phi := phi.toArray, sigma := if isPos then 1 else -1, shifts := shs.toArray }

def reqsOfEmbItem (e : EmbWildItem) : List CondIv :=
  let (_, _, _, _, sp, b2) := e
  sortCondIv (sp ++ b2)

def checkOneEmbTrie (d : Nat) (ct : BinTrie FastCfg) (e : EmbWildItem) : Bool :=
  let (cid, phi, isPos, shs, sp, b2) := e
  Nat.blt cid 633 &&
  let (m, ring, deg, rotL) := lookupTrie (0, 0, [], []) ct cfgHalves10 cid
  checkEmbAtCfg m ring deg rotL d phi isPos shs sp b2

def checkEmbListTrie (d : Nat) (ct : BinTrie FastCfg) : List EmbWildItem → Bool
  | [] => true
  | e :: rest => checkOneEmbTrie d ct e && checkEmbListTrie d ct rest

def embTrieMatchesFrom (t : BinTrie (List CondIv)) (halves : List Nat) : Nat → List EmbWildItem → Bool
  | _, [] => true
  | i, e :: rest => (lookupTrie [] t halves i == reqsOfEmbItem e) && embTrieMatchesFrom t halves (i + 1) rest

def embTrieMatches (t : BinTrie (List CondIv)) (halves : List Nat) (embs : List EmbWildItem) : Bool :=
  embTrieMatchesFrom t halves 0 embs

def gaugeTrieMatchesFrom (t : BinTrie (List Iv)) (halves : List Nat) : Nat → List (List Iv × B2Node) → Bool
  | _, [] => true
  | i, p :: rest => (lookupTrie [] t halves i == p.1) && gaugeTrieMatchesFrom t halves (i + 1) rest

def gaugeTrieMatches (t : BinTrie (List Iv)) (halves : List Nat) (pairs : List (List Iv × B2Node)) : Bool :=
  gaugeTrieMatchesFrom t halves 0 pairs

end DampedB2Core
