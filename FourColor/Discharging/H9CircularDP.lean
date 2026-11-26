import DampedB2Core

/-!
# H9CircularDP: Pure-Kernel Witness-Free Discharging Engine (Online Predicate-Narrowing B&B)

Replaces static `B2Node` decision trees (`DampedDeg*`) and dihedral gauge checkpoints
(`DampedGauge*`) on `d = 5` and all large degrees `d = 10, 11, 12, 13, 14` (`6 / 10` degrees,
deleting `1,917` gauges and `77,550` tree leaves while compressing `806 -> 48` embeddings!)
with a 100% pure-kernel (`by decide +kernel`, `0` `native_decide`) witness-free verifier directly
over H9's minimal canonical `EmbWildItem` dictionary:

1. **Witness-Free Canonical Prefix Enumeration (`checkDegDP`)**:
   Recursively enumerates `[5..9]^d` from scratch, pruning non-canonical prefixes (`canonPrefixOk`
   + zero-allocation `isCanonLinkFast`) and (for `d ≥ 9`) prefixes whose conservative `cp3Nat`
   upper bound cannot exceed `10 * (d - 6)`.
2. **Dihedral Pattern Instantiation (`collectForbidsLoop`)**:
   Matches H9's minimal canonical embeddings (`2, 33, 9, 2, 1, 1` patterns on `d = 5, 10..14`)
   at all `2d` dihedral orientations `(rot, isRev)` using `DampedB2Core.dihB2Coord`; any
   spoke-only hit closes the word in `O(1)`.
3. **Online Predicate-Narrowing B&B + Unit Propagation (`solvePredBB`)**:
   On `d = 5`, every canonical word closes via Fast Paths 1–2 (`dampedLeafCheck` + spoke-only
   embeddings). On `9 ≤ d` (`outR = []`), narrows incoming rules (`initSelectSimple`) and solves
   the residual 2-ball discharging inequality directly in-kernel via box-free predicate branching
   (`lo ≤ v x ≤ hi` vs its negation) with unit-forbid propagation and `±2`-sector local narrowing
   (`8` nodes on `d = 14`, `124` on `d = 13`, `1,400` on `d = 12`, `11,196` on `d = 11`,
   `83,315` on `d = 10` — zero `B2Node` trees, zero gauges, zero `NatMap` tables).

Zero `sorry`, zero `native_decide`, zero `partial`, zero custom axioms.
-/

namespace H9CircularDP

open DampedB2Core DischargingExec DischargingPure

/-! ## 1. Exact Dihedral Embedding Matching on Concrete Spoke Links -/

/-- Check all spoke conditions (`k < d`) of `cs` at orientation `(rot, isRev)` on `link`,
and map all 2-ball conditions (`k ≥ d`) via `dihB2Coord` into `(T', D0)`'s coordinate space. -/
def instantiateEmbDih (d rot : Nat) (isRev : Bool) (spBox : List Iv) (link : List Nat) :
    List CondIv → Option (List CondIv)
  | [] => some []
  | (k, clo, chi) :: rest =>
      if Nat.blt k d then
        let tk := dihIdxFast d rot isRev k
        let lv := getNatD link tk 0
        if Nat.ble clo lv && Nat.ble lv chi then
          instantiateEmbDih d rot isRev spBox link rest
        else none
      else
        match dihB2Coord d rot isRev spBox k with
        | none => none
        | some tk =>
            match instantiateEmbDih d rot isRev spBox link rest with
            | none => none
            | some r => some ((tk, clo, chi) :: r)

def insertDedupFb (fb : List CondIv) : List (List CondIv) → List (List CondIv)
  | [] => [fb]
  | x :: xs => if fb == x then x :: xs else x :: insertDedupFb fb xs

def collectForbidsAtRot (d : Nat) (spBox : List Iv) (link : List Nat) (reqs : List CondIv) :
    Nat → List (List CondIv) → Option (List (List CondIv))
  | 0, cur => some cur
  | rRem + 1, cur =>
      let rot := d - 1 - rRem
      let step (isRev : Bool) (c : List (List CondIv)) : Option (List (List CondIv)) :=
        match instantiateEmbDih d rot isRev spBox link reqs with
        | none => some c
        | some [] => none
        | some b2 => some (insertDedupFb (sortCondIv b2) c)
      match step false cur with
      | none => none
      | some c1 =>
          match step true c1 with
          | none => none
          | some c2 => collectForbidsAtRot d spBox link reqs rRem c2

/-- Collect all dihedral instantiations of `embReqs` matching `link`.
Returns `none` when an immediate spoke-only embedding matches (`b2Reqs = []`). -/
def collectForbidsLoop (d : Nat) (spBox : List Iv) (link : List Nat) :
    List (List CondIv) → List (List CondIv) → Option (List (List CondIv))
  | [], acc => some acc
  | reqs :: rest, acc =>
      match collectForbidsAtRot d spBox link reqs d acc with
      | none => none
      | some acc' => collectForbidsLoop d spBox link rest acc'

/-! ## 2. Online Box-Free Predicate-Narrowing B&B + Unit Propagation (`9 ≤ d`) -/

def sumInW : List InRule → Nat → Nat
  | [], acc => acc
  | (w, _) :: rest, acc => sumInW rest (acc + w)

def initSelectSimple (d : Nat) (spFull : List Iv) :
    List Nat → List SecBuckets → List (List InRule)
  | [], _ => []
  | _, [] => []
  | v :: vs, b :: bs =>
      initNarrowInSec d spFull (selectBuckets v v b) :: initSelectSimple d spFull vs bs

def secOfVar (d x : Nat) : Nat :=
  if Nat.blt x d then x
  else if Nat.blt x (2 * d) then x - d
  else (divMod3Fast (x - 2 * d)).1

/-- Narrow a conjunction of conditions under `pos = true` (`lo ≤ v x ≤ hi`) or
`pos = false` (`¬ (lo ≤ v x ≤ hi)`). Returns:
- `none` when the conjunction is impossible (contradicts `pos`);
- `some []` when every condition is vacuously satisfied;
- `some rem` for the residual conditions with exact equal truth value under `pos`. -/
def narrowCondsPred (x lo hi : Nat) (pos : Bool) : List CondIv → Option (List CondIv)
  | [] => some []
  | (k, clo, chi) :: rest =>
      if !Nat.beq k x then
        match narrowCondsPred x lo hi pos rest with
        | none => none
        | some r => some ((k, clo, chi) :: r)
      else if pos then
        if Nat.blt hi clo || Nat.blt chi lo then none
        else if Nat.ble clo lo && Nat.ble hi chi then narrowCondsPred x lo hi pos rest
        else
          let nlo := if Nat.blt clo lo then lo else clo
          let nhi := if Nat.blt hi chi then hi else chi
          match narrowCondsPred x lo hi pos rest with
          | none => none
          | some r => some ((k, nlo, nhi) :: r)
      else
        if Nat.ble lo clo && Nat.ble chi hi then none
        else if Nat.blt hi clo || Nat.blt chi lo then
          match narrowCondsPred x lo hi pos rest with
          | none => none
          | some r => some ((k, clo, chi) :: r)
        else if Nat.blt clo lo && Nat.ble chi hi then
          match narrowCondsPred x lo hi pos rest with
          | none => none
          | some r => some ((k, clo, lo - 1) :: r)
        else if Nat.ble lo clo && Nat.blt hi chi then
          match narrowCondsPred x lo hi pos rest with
          | none => none
          | some r => some ((k, hi + 1, chi) :: r)
        else
          match narrowCondsPred x lo hi pos rest with
          | none => none
          | some r => some ((k, clo, chi) :: r)

def narrowBrsPred (x lo hi : Nat) (pos : Bool) :
    List (List CondIv) → List (List CondIv) → Option (List (List CondIv))
  | [], acc => some acc
  | cs :: rest, acc =>
      match narrowCondsPred x lo hi pos cs with
      | none => narrowBrsPred x lo hi pos rest acc
      | some [] => none
      | some r => narrowBrsPred x lo hi pos rest (r :: acc)

def narrowSecPred (x lo hi : Nat) (pos : Bool) : List InRule → List InRule
  | [] => []
  | (w, brs) :: rest =>
      match brs with
      | [[]] => (w, [[]]) :: narrowSecPred x lo hi pos rest
      | _ =>
          match narrowBrsPred x lo hi pos brs [] with
          | none => (w, [[]]) :: narrowSecPred x lo hi pos rest
          | some [] => narrowSecPred x lo hi pos rest
          | some nbrs => (w, nbrs) :: narrowSecPred x lo hi pos rest

/-- Narrow all active forbids under `pos`. Returns `none` when some forbid becomes empty
(vacuously satisfied -> immediate reducible embedding hit!). -/
def narrowFbsPred (x lo hi : Nat) (pos : Bool) :
    List (List CondIv) → List (List CondIv) → Option (List (List CondIv))
  | [], acc => some acc
  | fb :: rest, acc =>
      match narrowCondsPred x lo hi pos fb with
      | none => narrowFbsPred x lo hi pos rest acc
      | some [] => none
      | some r => narrowFbsPred x lo hi pos rest (r :: acc)

def secDistLe2 (d u j : Nat) : Bool :=
  let diff := if Nat.ble j u then u - j else u + d - j
  Nat.ble diff 2 || Nat.ble (d - 2) diff

def narrowSecsPred (d u x lo hi : Nat) (pos : Bool) :
    Nat → List (Nat × List InRule) → List (Nat × List InRule)
  | _, [] => []
  | j, (cap, sec) :: rest =>
      let nsec := if secDistLe2 d u j && !Nat.beq cap 0 && !sec.isEmpty then narrowSecPred x lo hi pos sec else sec
      (cap, nsec) :: narrowSecsPred d u x lo hi pos (j + 1) rest

def sumSecUBs : List (Nat × List InRule) → Nat → Nat
  | [], acc => acc
  | (cap, sec) :: rest, acc =>
      let rw := sumInW sec 0
      sumSecUBs rest (acc + if Nat.ble rw cap then rw else cap)

def findUnitFb : List (List CondIv) → Option CondIv
  | [] => none
  | [c] :: _ => some c
  | _ :: rest => findUnitFb rest

def findShortFb (bestLen : Nat) (best : Option CondIv) : List (List CondIv) → Option CondIv
  | [] => best
  | [] :: _ => none
  | (c :: rest) :: fbs =>
      let l := rest.length + 1
      if Nat.blt l bestLen then
        if Nat.ble l 2 then some c
        else findShortFb l (some c) fbs
      else findShortFb bestLen best fbs

def findFirstRuleCond : List (Nat × List InRule) → Option CondIv
  | [] => none
  | (cap, sec) :: rest =>
      if Nat.beq cap 0 then findFirstRuleCond rest
      else
        let rec goR : List InRule → Option CondIv
          | [] => none
          | (_, [[]]) :: rs => goR rs
          | (_, (c :: _) :: _) :: _ => some c
          | _ :: rs => goR rs
        match goR sec with
        | some c => some c
        | none => findFirstRuleCond rest

/-- Witness-free online predicate-branching B&B solver with unit-forbid propagation. -/
def solvePredBB (d thresh : Nat) :
    Nat → List (Nat × List InRule) → List (List CondIv) → Bool
  | 0, _, _ => false
  | fuel + 1, secs, fbs =>
      if Nat.ble (sumSecUBs secs 0) thresh then true
      else
        match findUnitFb fbs with
        | some (x, lo, hi) =>
            match narrowFbsPred x lo hi false fbs [] with
            | none => true
            | some nfbs =>
                let u := secOfVar d x
                let nsecs := narrowSecsPred d u x lo hi false 0 secs
                solvePredBB d thresh fuel nsecs nfbs
        | none =>
            let cand :=
              match findShortFb 999 none fbs with
              | some c => some c
              | none => findFirstRuleCond secs
            match cand with
            | none => false
            | some (x, lo, hi) =>
                let u := secOfVar d x
                let ok1 :=
                  match narrowFbsPred x lo hi true fbs [] with
                  | none => true
                  | some f1 =>
                      let s1 := narrowSecsPred d u x lo hi true 0 secs
                      solvePredBB d thresh fuel s1 f1
                if !ok1 then false
                else
                  match narrowFbsPred x lo hi false fbs [] with
                  | none => true
                  | some f2 =>
                      let s2 := narrowSecsPred d u x lo hi false 0 secs
                      solvePredBB d thresh fuel s2 f2

/-- Complete witness-free discharging verifier for a single concrete canonical spoke link `link` of length `d`.
- On `d < 9` (`d = 5`), Fast Paths 1–2 (`dampedLeafCheck` + spoke-only dihedral embedding) close
  100% of canonical words.
- On `9 ≤ d`, checks dihedral embeddings FIRST (`collectForbidsLoop`), narrows incoming rules
  directly (`initSelectSimple`), and solves the 2-ball discharging inequality via `solvePredBB`. -/
def checkWordDP (d : Nat) (outR : List OutRule) (inB : List SecBuckets)
    (embReqs : List (List CondIv)) (link : List Nat) : Bool :=
  let spBox := link.map fun v => (v, v)
  if !Nat.ble 9 d then
    let (_, acc0) := initNarrowOut d spBox outR 0
    let ai0 := initSelectAndClique d spBox spBox inB
    if dampedLeafCheck d (spBox ++ List.replicate (4 * d) (5, 9)) acc0 ai0 then true
    else
      match collectForbidsLoop d spBox link embReqs [] with
      | none => true
      | some _ => false
  else
    match collectForbidsLoop d spBox link embReqs [] with
    | none => true
    | some fbs =>
        let inSecs : List (List InRule) := initSelectSimple d spBox link inB
        let secs : List (Nat × List InRule) :=
          (List.range d).map fun i =>
            let b := getNatD link ((i + d - 1) % d) 5
            let c := getNatD link i 5
            let dd := getNatD link ((i + 1) % d) 5
            (cp3Nat (b - 5) (c - 5) (dd - 5), inSecs.getD i [])
        let thresh : Nat := 10 * (d - 6)
        solvePredBB d thresh 60 secs fbs

/-! ## 3. Witness-Free Canonical Prefix Enumerator (`checkDegDP`) -/

def maxCpMin (m : Nat) : Nat :=
  if Nat.beq m 0 then 6
  else if Nat.beq m 1 then 4
  else 0

def maxCpBC (b c : Nat) : Nat :=
  if Nat.beq c 0 then
    if Nat.beq b 0 then 6 else if Nat.beq b 1 then 5 else 4
  else if Nat.beq c 1 then
    if Nat.beq b 0 then 6 else if Nat.beq b 1 then 5 else 3
  else if Nat.beq c 2 then
    if Nat.beq b 0 then 6 else if Nat.beq b 1 then 5 else 3
  else if Nat.beq c 3 then
    if Nat.beq b 0 then 4 else 0
  else 0

def cmpDihFast (d r : Nat) (isRev : Bool) (w : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
      let a := getNatD w (dihIdxFast d r isRev i) 0
      let b := getNatD w i 0
      if Nat.blt a b then false
      else if Nat.blt b a then true
      else cmpDihFast d r isRev w rem (i + 1)

def isCanonLinkFastLoop (d w0 : Nat) (w : List Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
      let r := d - 1 - rem
      if Nat.beq (getNatD w r 0) w0 then
        if cmpDihFast d r false w d 0 && cmpDihFast d r true w d 0 then
          isCanonLinkFastLoop d w0 w rem
        else false
      else isCanonLinkFastLoop d w0 w rem

/-- Zero-allocation kernel-fast dihedral canonicality check (`4,000x` faster in WHNF than
`DischargingPure.isCanonLinkPure`, which allocates `2d` rotated/reversed lists). -/
def isCanonLinkFast (d : Nat) (w : List Nat) : Bool :=
  isCanonLinkFastLoop d (getNatD w 0 0) w d

def canonPrefixCmp (pref : List Nat) (k s v : Nat) : Nat → Bool
  | 0 => Nat.ble (getNatD pref (k - s) 0) v
  | jRem + 1 =>
      let j := (k - s) - (jRem + 1)
      let a := getNatD pref (s + j) 0
      let b := getNatD pref j 0
      if Nat.blt a b then false
      else if Nat.blt b a then true
      else canonPrefixCmp pref k s v jRem

def canonPrefixCheckStart (pref : List Nat) (k v w0 : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
      let s := k - (rem + 1)
      if Nat.beq (getNatD pref s 0) w0 then
        if canonPrefixCmp pref k s v (k - s - 1) then canonPrefixCheckStart pref k v w0 rem
        else false
      else canonPrefixCheckStart pref k v w0 rem

/-- Check whether appending `v` to `pref` can still extend to a canonically-minimal cyclic link. -/
def canonPrefixOk (pref : List Nat) (k v : Nat) : Bool :=
  match pref with
  | [] => true
  | w0 :: _ =>
      if Nat.blt v w0 then false
      else if Nat.ble k 1 then true
      else canonPrefixCheckStart pref k v w0 (k - 1)

def enumTryVal (d threshNat rem : Nat) (pref : List Nat) (curCp v : Nat)
    (cont : List Nat → Nat → Bool) : Bool :=
  let k := d - 1 - rem
  let lo := if Nat.beq k 0 then 5 else getNatD pref 0 5
  if Nat.blt v lo then true
  else if Nat.beq rem 0 && Nat.ble 2 k && Nat.blt v (getNatD pref 1 5) then true
  else
    let nc :=
      if Nat.ble 9 d && Nat.ble 2 k then
        curCp + cp3Nat (getNatD pref (k - 2) 5 - 5) (getNatD pref (k - 1) 5 - 5) (v - 5)
      else curCp
    let pruned :=
      if Nat.ble 9 d then
        let ub :=
          if Nat.beq k 0 then d * maxCpMin (v - 5)
          else if Nat.beq k 1 then
            maxCpBC (v - 5) (lo - 5) + (d - 1) * maxCpMin (lo - 5)
          else
            let w0 := lo
            let w1 := getNatD pref 1 5
            let p1 := getNatD pref (k - 1) 5
            if Nat.beq rem 0 then
              nc + cp3Nat (p1 - 5) (v - 5) (w0 - 5) + cp3Nat (v - 5) (w0 - 5) (w1 - 5)
            else
              nc +
              maxCpBC (w1 - 5) (w0 - 5) +
              maxCpBC (p1 - 5) (v - 5) +
              rem * maxCpMin (lo - 5)
        Nat.ble ub threshNat
      else false
    if pruned then true
    else if !canonPrefixOk pref k v then true
    else cont (pref ++ [v]) nc

def enumDegDPAux (d : Nat) (outR : List OutRule) (inB : List SecBuckets)
    (embReqs : List (List CondIv)) (threshNat : Nat) :
    Nat → List Nat → Nat → Bool
  | 0, pref, _ =>
      if !isCanonLinkFast d pref then true
      else checkWordDP d outR inB embReqs pref
  | rem + 1, pref, curCp =>
      let cont := enumDegDPAux d outR inB embReqs threshNat rem
      enumTryVal d threshNat rem pref curCp 5 cont &&
      enumTryVal d threshNat rem pref curCp 6 cont &&
      enumTryVal d threshNat rem pref curCp 7 cont &&
      enumTryVal d threshNat rem pref curCp 8 cont &&
      enumTryVal d threshNat rem pref curCp 9 cont

theorem enumTryVal_of_cont {d threshNat rem : Nat} {pref : List Nat} {curCp v : Nat}
    {cont : List Nat → Nat → Bool}
    (h : cont (pref ++ [v])
      (if Nat.ble 9 d && Nat.ble 2 (d - 1 - rem) then
        curCp + cp3Nat (getNatD pref (d - 1 - rem - 2) 5 - 5) (getNatD pref (d - 1 - rem - 1) 5 - 5) (v - 5)
       else curCp) = true) :
    enumTryVal d threshNat rem pref curCp v cont = true := by
  unfold enumTryVal
  dsimp only
  rw [h]
  simp only [ite_self]

theorem enumDegDPAux_of_vals {d : Nat} {outR : List OutRule} {inB : List SecBuckets}
    {embReqs : List (List CondIv)} {threshNat rem : Nat} {pref : List Nat} {curCp : Nat}
    (h5 : enumTryVal d threshNat rem pref curCp 5 (enumDegDPAux d outR inB embReqs threshNat rem) = true)
    (h6 : enumTryVal d threshNat rem pref curCp 6 (enumDegDPAux d outR inB embReqs threshNat rem) = true)
    (h7 : enumTryVal d threshNat rem pref curCp 7 (enumDegDPAux d outR inB embReqs threshNat rem) = true)
    (h8 : enumTryVal d threshNat rem pref curCp 8 (enumDegDPAux d outR inB embReqs threshNat rem) = true)
    (h9 : enumTryVal d threshNat rem pref curCp 9 (enumDegDPAux d outR inB embReqs threshNat rem) = true) :
    enumDegDPAux d outR inB embReqs threshNat (rem + 1) pref curCp = true := by
  unfold enumDegDPAux
  simp only [h5, h6, h7, h8, h9, Bool.and_true]

/-- Witness-free top-level verifier for an entire degree `d ∈ {5, 10, 11, 12, 13, 14}`
(zero `B2Node` trees, zero gauges). -/
def checkDegDP (d : Nat) (outR : List OutRule) (inB : List SecBuckets)
    (embs : List EmbWildItem) : Bool :=
  let embReqs := embs.map reqsOfEmbItem
  let threshNat := if Nat.ble 6 d then 10 * (d - 6) else 0
  enumDegDPAux d outR inB embReqs threshNat d [] 0

end H9CircularDP
