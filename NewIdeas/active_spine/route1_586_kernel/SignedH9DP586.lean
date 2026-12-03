import H9CircularDP
import Rules281Data

/-!
# SignedH9DP586: Pure-Kernel Witness-Free Signed Circular FST DP Engine (`SCALE = 20`, `586` Configs)

Optimized pure-kernel (`0` `sorry`, `0` `native_decide`, `0` hex witness trees) signed Circular FST DP
verifier for `rules281` (`w ∈ {-2, -1, +1, +2, +4}` at `SCALE = 20`) featuring:
1. **2-D `(L_prev, L_next)` Rule Sub-Bucketing (`PosSubTable`, `NegSubTable`)**:
   Pre-compiles and pre-cliques incoming rules ONCE at sector `0` (preserving intra-sector `R2` mutex
   before stripping `k ≥ 5d`), then pre-narrows into `5 × 5` O(1) tuple grids indexed by
   `(link[im1], link[ip1])`, shrinking per-sector rules by `5×–24×` (e.g. `44 → 3.5` avg at `L = 7`).
2. **Narrow-Before-Shift Sector Instantiation (`narrowAndShiftCliques`, `narrowAndShiftNeg`)**:
   Narrows all remaining spoke conditions (`k < d`) at sector-`0` coordinates before shifting ONLY
   surviving 2-ball conditions (`k ≥ d`) by `+i mod d`.
3. **Zero-Overhead `Nat`-Shifted Per-Sector Signed Caps on `d ≥ 9` (`mkLargeSecSigned`)**:
   `inPos(i) - inNeg(i) + negShift_i ≤ min(cap_i + negShift_i, posUB(i) + negRem_i)`.
4. **Pure-Clique 3-Gram Prefix Pruning on `d = 8` (`cp3Deg8`, prunes `80.9%` of `d = 8` links)**
   plus `cp3Upper281` prefix pruning on `d ≥ 9` and prefix-sharding combinators
   (`enumTryValSigned_of_cont`, `enumDegSignedDPAux_of_vals`).
-/

namespace SignedH9DP586

open DampedB2Core H9CircularDP DischargingExec DischargingPure Route1Proto586

/-! ## 1. Signed Rule Compilation & 2-D `(L_prev, L_next)` Sub-Bucketing -/

def absIntToNat : Int → Nat
  | .ofNat n => n
  | .negSucc n => n + 1

def isPosWeight : Int → Bool
  | .ofNat (_ + 1) => true
  | _ => false

def isNegWeight : Int → Bool
  | .negSucc _ => true
  | _ => false

def compileOutAtSigned (d i : Nat) (wantPos : Bool) (p : Part3B) : Option OutRule :=
  let okSign := if wantPos then isPosWeight p.weight else isNegWeight p.weight
  let wNat := absIntToNat p.weight
  if !okSign || !Nat.beq p.nV 0 || !Nat.beq p.nU d || !Nat.beq p.subsU.size d || Nat.beq wNat 0 then none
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

def compileOutRulesSigned (d : Nat) (ps : List Part3B) : List OutRule × List OutRule :=
  if !(Nat.ble 5 d && Nat.ble d 8) then ([], [])
  else
    let posR := ps.flatMap fun p => (List.range d).filterMap fun i => compileOutAtSigned d i true p
    let negR := ps.flatMap fun p => (List.range d).filterMap fun i => compileOutAtSigned d i false p
    (posR, negR)

def compileInFansSigned (d i L : Nat) (cpOpt cnOpt : Option (Nat × Nat × Nat)) (allowR2 : Bool) (sj : Nat) :
    List Range → Nat → List CondIv → Option (List CondIv)
  | [], _, accF => some accF
  | rf :: rfs, fi, accF =>
      let im1 := (i + d - 1) % d
      let im2 := (i + d - 2) % d
      let ip1 := (i + 1) % d
      if rangeIsFullPure rf then
        compileInFansSigned d i L cpOpt cnOpt allowR2 sj rfs (fi + 1) accF
      else if Nat.beq sj 0 then
        if Nat.ble 6 d && Nat.ble d 8 && Nat.blt fi (d - 5) then
          compileInFansSigned d i L cpOpt cnOpt allowR2 sj rfs (fi + 1) (addRangeCond ((i + 3 + fi) % d) rf accF)
        else none
      else if Nat.beq sj 1 then
        match cpOpt with
        | some (loP, hiP, valP) =>
            if Nat.beq loP hiP && Nat.ble 6 valP && Nat.ble valP 8 && Nat.blt fi (valP - 5) then
              let tgt := if Nat.beq fi 0 then d + im2 else 2 * d + 3 * im1 + (fi - 1)
              compileInFansSigned d i L cpOpt cnOpt allowR2 sj rfs (fi + 1) (addRangeCond tgt rf accF)
            else none
        | none => none
      else if Nat.beq sj (L - 1) then
        match cnOpt with
        | some (loN, hiN, valN) =>
            if Nat.beq loN hiN && Nat.ble 6 valN && Nat.ble valN 8 && Nat.blt fi (valN - 5) then
              let tgt := if Nat.blt (fi + 1) (valN - 5) then 2 * d + 3 * ip1 + (fi + 1) else d + ip1
              compileInFansSigned d i L cpOpt cnOpt allowR2 sj rfs (fi + 1) (addRangeCond tgt rf accF)
            else none
        | none => none
      else if allowR2 then
        let tgt := 5 * d + 100 + 30 * i + 3 * sj + fi
        compileInFansSigned d i L cpOpt cnOpt allowR2 sj rfs (fi + 1) (addRangeCond tgt rf accF)
      else none

def compileInSubsSigned (d i L : Nat) (cpOpt cnOpt : Option (Nat × Nat × Nat)) (allowR2 : Bool) :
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
          else if allowR2 then
            some (addRangeCond (5 * d + 10 * i + sj) sb.hat acc1)
          else none
        match oHat with
        | none => none
        | some acc2 =>
          let fansL := sb.fans.toList
          if fansL.all rangeIsFullPure then
            compileInSubsSigned d i L cpOpt cnOpt allowR2 rest (j + 1) acc2
          else if !(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                    Nat.beq fansL.length (sb.sp.lo - 5)) then
            none
          else
            match compileInFansSigned d i L cpOpt cnOpt allowR2 sj fansL 0 acc2 with
            | none => none
            | some acc3 => compileInSubsSigned d i L cpOpt cnOpt allowR2 rest (j + 1) acc3

def compileInBranchSigned (d i L : Nat) (subsL : List Sub)
    (cpOpt cnOpt : Option (Nat × Nat × Nat)) (allowR2 : Bool) : Option (List CondIv) :=
  let im1 := (i + d - 1) % d
  let ip1 := (i + 1) % d
  let initC : List CondIv :=
    let c0 := [(i, L, L)]
    let c1 := match cpOpt with | none => c0 | some (loP, hiP, _) => (im1, loP, hiP) :: c0
    match cnOpt with | none => c1 | some (loN, hiN, _) => (ip1, loN, hiN) :: c1
  compileInSubsSigned d i L cpOpt cnOpt allowR2 subsL 0 initC

def compileInAtDegSigned (d i targetDeg : Nat) (wantPos : Bool) (p : Part3B) : Option InRule :=
  let L := p.nU
  let okSign := if wantPos then isPosWeight p.weight else isNegWeight p.weight
  let wNat := absIntToNat p.weight
  if !okSign || !Nat.beq L targetDeg || !Nat.beq p.nV 0 || !Nat.ble L 8 || !Nat.beq p.subsU.size L || Nat.beq wNat 0 then none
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
        compileInBranchSigned d i L subsL cp cn wantPos
    match brs with
    | [] => none
    | _  => some (wNat, brs)

def hasR2Cond (d : Nat) : List CondIv → Bool
  | [] => false
  | c :: rest => if Nat.ble (5 * d) c.1 then true else hasR2Cond d rest

def hasR2Rule (d : Nat) (r : InRule) : Bool :=
  r.2.any (hasR2Cond d)

def stripR2Conds (d : Nat) : List CondIv → List CondIv
  | [] => []
  | c :: rest => if Nat.blt c.1 (5 * d) then c :: stripR2Conds d rest else stripR2Conds d rest

def stripR2Brs (d : Nat) : List (List CondIv) → List (List CondIv)
  | [] => []
  | cs :: rest =>
      match stripR2Conds d cs with
      | [] => [[]]
      | cs2 => cs2 :: stripR2Brs d rest

/-- Bulletproof, weight-exact 2-ball projection of `InRule`s:
1. Split into pure 2-ball rules (`pure2B`) and R2-touching rules (`r2Rs`).
2. Partition ONLY `r2Rs` into mutex cliques (`buildMutexCliques r2Rs`), collapsing each R2 clique
   to a single pure 2-ball rule `(maxRuleW clq 0, clq.flatMap (stripR2Brs d ·.2))`.
   (So `{r265, r270}` collapses to one weight-1 rule, while `r279` keeps weight 1!)
3. Combine with `pure2B` so every rule entering the final `buildMutexCliques` is strictly 2-ball
   (`k < 5d`) and satisfies exact `AtMostOneFires v_2ball`! -/
def collapseR2Rules (d : Nat) (rs : List InRule) : List InRule :=
  let pure2B := rs.filter (fun r => !hasR2Rule d r)
  let r2Rs := rs.filter (hasR2Rule d)
  match r2Rs with
  | [] => pure2B
  | _ =>
      let r2Collapsed := (buildMutexCliques r2Rs).map fun clq =>
        (maxRuleW clq 0, clq.flatMap fun (_, brs) => stripR2Brs d brs)
      pure2B ++ r2Collapsed

/-! ### 2-D `(L_prev, L_next)` Sub-Bucket Tables (`Vec5 × Vec5`, O(1) lookup) -/

abbrev Vec5 (α : Type) := α × α × α × α × α

def mkVec5 {α : Type} (f : Nat → α) : Vec5 α :=
  (f 5, f 6, f 7, f 8, f 9)

def getVec5 {α : Type} (v : Vec5 α) : Nat → α
  | 5 => v.1
  | 6 => v.2.1
  | 7 => v.2.2.1
  | 8 => v.2.2.2.1
  | _ => v.2.2.2.2

abbrev PosSubGrid := Vec5 (Vec5 (List InClique))
abbrev PosSubTable := PosSubGrid × PosSubGrid × PosSubGrid × PosSubGrid
abbrev NegSubGrid := Vec5 (Vec5 (List InRule))
abbrev NegSubTable := NegSubGrid × NegSubGrid × NegSubGrid × NegSubGrid

/-- Pre-narrow a sector-0 condition list against fixed `(d - 1 = lp, 0 = L, 1 = ln)`. -/
def narrowConds3 (d lp L ln : Nat) : List CondIv → Option (List CondIv)
  | [] => some []
  | (k, clo, chi) :: rest =>
      if Nat.beq k 0 then
        if Nat.ble clo L && Nat.ble L chi then narrowConds3 d lp L ln rest else none
      else if Nat.beq k 1 then
        if Nat.ble clo ln && Nat.ble ln chi then narrowConds3 d lp L ln rest else none
      else if Nat.beq k (d - 1) then
        if Nat.ble clo lp && Nat.ble lp chi then narrowConds3 d lp L ln rest else none
      else
        match narrowConds3 d lp L ln rest with
        | none => none
        | some r => some ((k, clo, chi) :: r)

def narrowBrs3 (d lp L ln : Nat) : List (List CondIv) → List (List CondIv)
  | [] => []
  | cs :: rest =>
      match narrowConds3 d lp L ln cs with
      | none => narrowBrs3 d lp L ln rest
      | some [] => [[]]
      | some cs2 => cs2 :: narrowBrs3 d lp L ln rest

def narrowInSec3 (d lp L ln : Nat) : List InRule → List InRule
  | [] => []
  | (w, brs) :: rest =>
      match narrowBrs3 d lp L ln brs with
      | [] => narrowInSec3 d lp L ln rest
      | b2 => (w, b2) :: narrowInSec3 d lp L ln rest

def narrowCliques3 (d lp L ln : Nat) : List InClique → List InClique
  | [] => []
  | clq :: rest =>
      match narrowInSec3 d lp L ln clq with
      | [] => narrowCliques3 d lp L ln rest
      | clq2 => clq2 :: narrowCliques3 d lp L ln rest

/-- Closed top-level raw positive incoming rules at `(d, L)` (evaluated ONCE and cached in WHNF!). -/
def rawPos281 (d L : Nat) : List InRule :=
  (rulesPosAt L).filterMap (compileInAtDegSigned d 0 L true)

/-- Closed top-level raw negative incoming rules at `(d, L)` (evaluated ONCE and cached in WHNF!). -/
def rawNeg281 (d L : Nat) : List InRule :=
  (rulesNegAt L).filterMap (compileInAtDegSigned d 0 L false)

/-- Closed `(L, lp, ln)` positive clique cell (O(1) WHNF cache hit per cell!). -/
def posSubCell281 (d L lp ln : Nat) : List InClique :=
  buildMutexCliques (collapseR2Rules d (narrowInSec3 d lp L ln (rawPos281 d L)))

/-- Closed `(L, lp, ln)` negative rule cell (O(1) WHNF cache hit per cell!). -/
def negSubCell281 (d L lp ln : Nat) : List InRule :=
  narrowInSec3 d lp L ln (rawNeg281 d L)

def buildPosSubGrid281 (d L : Nat) : PosSubGrid :=
  mkVec5 fun lp => mkVec5 fun ln => posSubCell281 d L lp ln

def buildPosSubTable281 (d : Nat) : PosSubTable :=
  (buildPosSubGrid281 d 5, buildPosSubGrid281 d 6, buildPosSubGrid281 d 7, buildPosSubGrid281 d 8)

def buildNegSubGrid281 (d L : Nat) : NegSubGrid :=
  mkVec5 fun lp => mkVec5 fun ln => negSubCell281 d L lp ln

def buildNegSubTable281 (d : Nat) : NegSubTable :=
  (buildNegSubGrid281 d 5, buildNegSubGrid281 d 6, buildNegSubGrid281 d 7, buildNegSubGrid281 d 8)

def outPos281 (d : Nat) : List OutRule :=
  if !(Nat.ble 5 d && Nat.ble d 8) then []
  else (rulesPosAt d).flatMap fun p => (List.range d).filterMap fun i => compileOutAtSigned d i true p

def outNegClq281 (d : Nat) : List InClique :=
  if !(Nat.ble 5 d && Nat.ble d 8) then []
  else
    let negR := (rulesNegAt d).flatMap fun p => (List.range d).filterMap fun i => compileOutAtSigned d i false p
    buildMutexCliques (negR.map fun (w, cs) => (w, [cs]))

def buildPosSubGrid (d L : Nat) (ps : List Part3B) : PosSubGrid :=
  let rawL := ps.filterMap (compileInAtDegSigned d 0 L true)
  mkVec5 fun lp => mkVec5 fun ln =>
    buildMutexCliques (collapseR2Rules d (narrowInSec3 d lp L ln rawL))

def buildPosSubTable (d : Nat) (ps : List Part3B) : PosSubTable :=
  (buildPosSubGrid d 5 ps, buildPosSubGrid d 6 ps, buildPosSubGrid d 7 ps, buildPosSubGrid d 8 ps)

def buildNegSubGrid (d L : Nat) (ps : List Part3B) : NegSubGrid :=
  let baseL := ps.filterMap (compileInAtDegSigned d 0 L false)
  mkVec5 fun lp => mkVec5 fun ln => narrowInSec3 d lp L ln baseL

def buildNegSubTable (d : Nat) (ps : List Part3B) : NegSubTable :=
  (buildNegSubGrid d 5 ps, buildNegSubGrid d 6 ps, buildNegSubGrid d 7 ps, buildNegSubGrid d 8 ps)

def getPosSub (tbl : PosSubTable) (L lp ln : Nat) : List InClique :=
  match L with
  | 5 => getVec5 (getVec5 tbl.1 lp) ln
  | 6 => getVec5 (getVec5 tbl.2.1 lp) ln
  | 7 => getVec5 (getVec5 tbl.2.2.1 lp) ln
  | 8 => getVec5 (getVec5 tbl.2.2.2 lp) ln
  | _ => []

def getNegSub (tbl : NegSubTable) (L lp ln : Nat) : List InRule :=
  match L with
  | 5 => getVec5 (getVec5 tbl.1 lp) ln
  | 6 => getVec5 (getVec5 tbl.2.1 lp) ln
  | 7 => getVec5 (getVec5 tbl.2.2.1 lp) ln
  | 8 => getVec5 (getVec5 tbl.2.2.2 lp) ln
  | _ => []

def beqVec5 {α : Type} (eq : α → α → Bool) (a b : Vec5 α) : Bool :=
  eq a.1 b.1 && eq a.2.1 b.2.1 && eq a.2.2.1 b.2.2.1 && eq a.2.2.2.1 b.2.2.2.1 && eq a.2.2.2.2 b.2.2.2.2

def beqPosSubTable (a b : PosSubTable) : Bool :=
  let eqG := beqVec5 (beqVec5 fun (x y : List InClique) => x == y)
  eqG a.1 b.1 && eqG a.2.1 b.2.1 && eqG a.2.2.1 b.2.2.1 && eqG a.2.2.2 b.2.2.2

def beqNegSubTable (a b : NegSubTable) : Bool :=
  let eqG := beqVec5 (beqVec5 fun (x y : List InRule) => x == y)
  eqG a.1 b.1 && eqG a.2.1 b.2.1 && eqG a.2.2.1 b.2.2.1 && eqG a.2.2.2 b.2.2.2

/-! ### Narrow-at-Sector-0 Before Shifting Surviving 2-Ball Coordinates -/

def shiftB2Only (d i k : Nat) : Nat :=
  if Nat.blt k (2 * d) then
    let s := (k - d) + i
    d + (if Nat.blt s d then s else s - d)
  else
    let (u, r) := divMod3Fast (k - 2 * d)
    let s := u + i
    let u' := if Nat.blt s d then s else s - d
    2 * d + 3 * u' + r

/-- Narrow sector-0 conditions against concrete `link` at offset `i`, keeping and shifting ONLY
surviving 2-ball conditions (`k ≥ d`), sorted by shifted variable index. -/
def narrowShiftCondsAux (d i : Nat) (link : List Nat) : List CondIv → Option (List CondIv)
  | [] => some []
  | (k, clo, chi) :: rest =>
      match Nat.blt k d with
      | true =>
          let ki := let s := k + i; if Nat.blt s d then s else s - d
          let lv := getNatD link ki 0
          match Nat.ble clo lv with
          | false => none
          | true =>
              match Nat.ble lv chi with
              | false => none
              | true => narrowShiftCondsAux d i link rest
      | false =>
          match narrowShiftCondsAux d i link rest with
          | none => none
          | some r =>
              let tk := if Nat.beq i 0 then k else shiftB2Only d i k
              some (insCondIv (tk, clo, chi) r)

def narrowShiftBrs (d i : Nat) (link : List Nat) : List (List CondIv) → List (List CondIv)
  | [] => []
  | cs :: rest =>
      match narrowShiftCondsAux d i link cs with
      | none => narrowShiftBrs d i link rest
      | some [] => [[]]
      | some cs2 => cs2 :: narrowShiftBrs d i link rest

def narrowShiftCliqueAux (d i : Nat) (link : List Nat) : InClique → List InRule → InClique
  | [], acc => acc
  | (w, brs) :: rest, acc =>
      match narrowShiftBrs d i link brs with
      | [] => narrowShiftCliqueAux d i link rest acc
      | [[]] => [(w, [[]])]
      | b2 => narrowShiftCliqueAux d i link rest ((w, b2) :: acc)

def narrowShiftCliques (d i : Nat) (link : List Nat) : List InClique → List InClique
  | [] => []
  | clq :: rest =>
      match narrowShiftCliqueAux d i link clq [] with
      | [] => narrowShiftCliques d i link rest
      | clq2 => clq2 :: narrowShiftCliques d i link rest

def narrowShiftNegToOut (d i : Nat) (link : List Nat) : List InRule → Nat → List OutRule × Nat
  | [], acc => ([], acc)
  | (w, brs) :: rest, acc =>
      match narrowShiftBrs d i link brs with
      | [] => narrowShiftNegToOut d i link rest acc
      | [[]] => narrowShiftNegToOut d i link rest (acc + w)
      | [cs] =>
          let p := narrowShiftNegToOut d i link rest acc
          ((w, cs) :: p.1, p.2)
      | _ => narrowShiftNegToOut d i link rest acc

/-! ## 2. Signed `Nat`-Shifted Sector Solver (`solvePredBBSigned`) -/

/-- `(capShift, varMask, ubShift, posClqs, negRem, negRules)` -/
abbrev SSecT := Nat × Nat × Nat × List ClqT × Nat × List OutRuleT

def sumOutWeights : List OutRuleT → Nat → Nat
  | [], acc => acc
  | (_, w, _) :: rest, acc => sumOutWeights rest (acc + w)

def cancelInSecSigned (negR : List OutRuleT) (clqs : List ClqT) : List OutRuleT × List ClqT :=
  match negR with
  | [] => ([], clqs)
  | (om, wOut, cs) :: rest =>
      let (rem, clqs1) := cancelInClqsT cs om wOut clqs
      let (rest2, clqs2) := cancelInSecSigned rest clqs1
      match Nat.beq rem 0 with
      | true => (rest2, clqs2)
      | false => ((om, rem, cs) :: rest2, clqs2)

def cancelOutInSigned : List OutRuleT → List SSecT → List OutRuleT × List SSecT
  | [], secs => ([], secs)
  | (om, wOut, cs) :: rest, secs =>
      let rec goSecs : Nat → List SSecT → Nat × List SSecT
        | 0, ss => (0, ss)
        | rem, [] => (rem, [])
        | rem, (cap, sm, ub, clqs, nr, nrs) :: srest =>
            match Nat.beq (Nat.land sm om) om with
            | false =>
                let (rem2, srest2) := goSecs rem srest
                (rem2, (cap, sm, ub, clqs, nr, nrs) :: srest2)
            | true =>
                let (rem1, clqs1) := cancelInClqsT cs om rem clqs
                let (rem2, srest2) := goSecs rem1 srest
                (rem2, (cap, sm, sumClqsMaxT clqs1 0, clqs1, nr, nrs) :: srest2)
      let (rem, secs1) := goSecs wOut secs
      let (rest2, secs2) := cancelOutInSigned rest secs1
      match Nat.beq rem 0 with
      | true => (rest2, secs2)
      | false => ((om, rem, cs) :: rest2, secs2)

def sumSSecUBs : List SSecT → Nat → Nat
  | [], acc => acc
  | (_, _, ub, _, _, _) :: rest, acc => sumSSecUBs rest (acc + ub)

def narrowSSecsMaskT (isLarge : Bool) (x xBit nm : Nat) : List SSecT → List SSecT
  | [] => []
  | (capS, sm, ub, clqs, negRem, negRs) :: rest =>
      match Nat.beq (Nat.land sm xBit) 0 with
      | true => (capS, sm, ub, clqs, negRem, negRs) :: narrowSSecsMaskT isLarge x xBit nm rest
      | false =>
          let clqs' := narrowClqsT x xBit nm clqs
          let sec' :=
            match isLarge with
            | true =>
                let (negRs', newlyForced) :=
                  match negRs with
                  | [] => ([], 0)
                  | _ => narrowOutMaskT x xBit nm negRs 0
                let negRem' := negRem - newlyForced
                match Nat.ble capS (sumForcedT clqs' 0) with
                | true => (capS, 0, capS, [(0, [(capS, [[]])])], 0, [])
                | false =>
                    let raw := sumClqsMaxT clqs' 0 + negRem'
                    let ub' := if Nat.ble raw capS then raw else capS
                    (capS, sm, ub', clqs', negRem', negRs')
            | false => (capS, sm, sumClqsMaxT clqs' 0, clqs', 0, [])
          sec' :: narrowSSecsMaskT isLarge x xBit nm rest

def orSSecMasks : List SSecT → Nat → Nat
  | [], acc => acc
  | (_, sm, _, _, _, _) :: rest, acc => orSSecMasks rest (Nat.lor acc sm)

def pickBestSSecsT (d fb3 : Nat) (bestSc : Nat) (bestC : Option CondIv) :
    List SSecT → Nat × Option CondIv
  | [] => (bestSc, bestC)
  | (_, sm, _, clqs, _, negRs) :: rest =>
      match Nat.beq sm 0 with
      | true => pickBestSSecsT d fb3 bestSc bestC rest
      | false =>
          let (s1, c1) := match negRs with | [] => (bestSc, bestC) | _ => pickBestOutT d fb3 bestSc bestC negRs
          let (s2, c2) := pickBestClqsT d fb3 s1 c1 clqs
          pickBestSSecsT d fb3 s2 c2 rest

def pickBranchCandSigned (d : Nat) (isLarge : Bool)
    (ao : List OutRuleT) (secs : List SSecT) (fbs : List FbT) : Option CondIv :=
  let rvm := orOutMasks ao (orSSecMasks secs 0)
  match scanFbsForPick d rvm fbs none 0 with
  | Sum.inl c => some c
  | Sum.inr (fb2One, fb3) =>
      match isLarge with
      | true =>
          match fb2One with
          | some c => some c
          | none =>
              let (s1, c1) := pickBestOutT d fb3 0 none ao
              match (pickBestSSecsT d fb3 s1 c1 secs).2 with
              | some c => some c
              | none => findShortFbT 999 none fbs
      | false =>
          let (s1, c1) := pickBestOutT d fb3 0 none ao
          match (pickBestSSecsT d fb3 s1 c1 secs).2 with
          | some c => some c
          | none =>
              match fb2One with
              | some c => some c
              | none => findShortFbT 999 none fbs

def solvePredBBSigned (d : Nat) (isLarge : Bool) (needBonus threshBase : Nat) :
    Nat → List (Nat × Nat) → Nat → List OutRuleT → List SSecT → List FbT → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, dom, outLB, ao, secs, fbs =>
      match Nat.ble (needBonus + sumSSecUBs secs 0) (threshBase + outLB) with
      | true => true
      | false =>
          let step (x nm : Nat) : Bool :=
            match Nat.beq nm 0 with
            | true => true
            | false =>
                let xBit := bitOf d x
                match narrowFbsMaskT x xBit nm fbs [] with
                | none => true
                | some nfbs =>
                    let ndom := setDom x nm dom
                    let (nao, noutLB) :=
                      match ao with
                      | [] => ([], outLB)
                      | _ => narrowOutMaskT x xBit nm ao outLB
                    let nsecs := narrowSSecsMaskT isLarge x xBit nm secs
                    let (nao2, nsecs2) :=
                      match isLarge with
                      | true => (nao, nsecs)
                      | false =>
                          match nao with
                          | [] => (nao, nsecs)
                          | _ => cancelOutInSigned nao nsecs
                    solvePredBBSigned d isLarge needBonus threshBase fuel ndom noutLB nao2 nsecs2 nfbs
          match findUnitFbT fbs with
          | some (x, lo, hi) =>
              step x (Nat.land (getDom dom x) (31 - ivMask lo hi))
          | none =>
              match pickBranchCandSigned d isLarge ao secs fbs with
              | none => false
              | some (x, lo, hi) =>
                  let oldM := getDom dom x
                  let cm := ivMask lo hi
                  match step x (Nat.land oldM cm) with
                  | true => step x (Nat.land oldM (31 - cm))
                  | false => false

def mkLargeSecSigned (d i : Nat) (link : List Nat) (cap : Nat)
    (posSub : List InClique) (negSub : List InRule) : SSecT × Nat :=
  let (negOutR, negInitLB) :=
    match negSub with
    | [] => ([], 0)
    | _ => narrowShiftNegToOut d i link negSub 0
  if Nat.beq cap 0 && negOutR.isEmpty && Nat.beq negInitLB 0 then
    ((0, 0, 0, [], 0, []), 0)
  else
    let posClqs := narrowShiftCliques d i link posSub
    let (pm, posT) := tagClqs d posClqs
    let negT := tagOut d negOutR
    let (negT1, posT1) :=
      match negT with
      | [] => (negT, posT)
      | _ => cancelInSecSigned negT posT
    let negRem1 := sumOutWeights negT1 0
    let sm := orOutMasks negT1 pm
    let negShift := negInitLB + negRem1
    let capShift := cap + negShift
    let sec : SSecT :=
      if Nat.ble capShift (sumForcedT posT1 0) then
        (capShift, 0, capShift, [(0, [(capShift, [[]])])], 0, [])
      else
        let raw := sumClqsMaxT posT1 0 + negRem1
        let ub := if Nat.ble raw capShift then raw else capShift
        (capShift, sm, ub, posT1, negRem1, negT1)
    (sec, negShift)

def checkWordSignedDP (d : Nat) (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable)
    (embEntries : List EmbEntry) (link : List Nat) : Bool :=
  let spBox := link.map fun v => (v, v)
  let isLarge := Nat.ble 9 d
  let needBonus := if Nat.beq d 5 then 20 else 0
  let threshBase := if Nat.ble 6 d then 20 * (d - 6) else 0
  match isLarge with
  | true =>
      -- Check spoke-only forbids FIRST (instant close without building sectors!)
      let linkCnts := degCountsLinkAux link 0 0 0 0 0
      match collectForbidsLoop d spBox link linkCnts embEntries [] with
      | none => true
      | some fbs =>
          let rec buildLargeSecs : Nat → List SSecT → Nat → List SSecT × Nat
            | 0, accS, accOff => (accS, accOff)
            | rem + 1, accS, accOff =>
                let i := d - 1 - rem
                let a := getNatD link ((i + d - 2) % d) 5
                let b := getNatD link ((i + d - 1) % d) 5
                let c := getNatD link i 5
                let dd := getNatD link ((i + 1) % d) 5
                let e := getNatD link ((i + 2) % d) 5
                let cap := cp5Nat281 (a - 5) (b - 5) (c - 5) (dd - 5) (e - 5)
                let (s, off) := mkLargeSecSigned d i link cap (getPosSub posTbl c b dd) (getNegSub negTbl c b dd)
                buildLargeSecs rem (s :: accS) (accOff + off)
          let (secs0, totShift) := buildLargeSecs d [] 0
          let threshShift := threshBase + totShift
          match Nat.ble (sumSSecUBs secs0 0) threshShift with
          | true => true
          | false =>
              solvePredBBSigned d true 0 threshShift 60 [] 0 [] secs0 (tagFbs d fbs)
  | false =>
      let (aoP0, accP0) := initNarrowOut d spBox outPos 0
      let rec buildSmallSecs : Nat → List OutRule → Nat → List SSecT → List OutRule × Nat × List SSecT
        | 0, aoAcc, lbAcc, secAcc => (aoAcc, lbAcc, secAcc)
        | rem + 1, aoAcc, lbAcc, secAcc =>
            let i := d - 1 - rem
            let b := getNatD link ((i + d - 1) % d) 5
            let c := getNatD link i 5
            let dd := getNatD link ((i + 1) % d) 5
            let (o1, lb1) :=
              match getNegSub negTbl c b dd with
              | [] => ([], lbAcc)
              | nr => narrowShiftNegToOut d i link nr lbAcc
            let posClqs := narrowShiftCliques d i link (getPosSub posTbl c b dd)
            let (sm, tc) := tagClqs d posClqs
            let sec : SSecT := (0, sm, sumClqsMaxT tc 0, tc, 0, [])
            buildSmallSecs rem (o1 ++ aoAcc) lb1 (sec :: secAcc)
      let (ao0, acc0, secsPos) := buildSmallSecs d aoP0 accP0 []
      let outNegNar := initNarrowCliquesInSec d spBox outNegClqs
      let secs0 : List SSecT :=
        match outNegNar with
        | [] => secsPos
        | _ =>
            let (smN, tcN) := tagClqs d outNegNar
            (0, smN, sumClqsMaxT tcN 0, tcN, 0, []) :: secsPos
      match Nat.ble (needBonus + sumSSecUBs secs0 0) (threshBase + acc0) with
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
              match collectForbidsLoop d spBox link linkCnts embEntries [] with
              | none => true
              | some fbs =>
                  solvePredBBSigned d false needBonus threshBase 60 [] acc0 ao1 secs1 (tagFbs d fbs)

/-! ## 3. Witness-Free Canonical Prefix Enumerator (`checkDegSignedDP`) + Sharding Combinators -/

def cp3Upper281 (b c dd : Nat) : Nat :=
  let beta5 (x : Nat) : Nat := if Nat.beq x 0 then 4 else if Nat.beq x 1 then 2 else 0
  let beta6 (x : Nat) : Nat := if Nat.beq x 0 then 6 else if Nat.beq x 1 then 4 else 0
  if Nat.beq c 0 then 4 + beta5 b + beta5 dd
  else if Nat.beq c 1 then beta6 b + beta6 dd
  else if Nat.beq c 2 then
    if Nat.ble b 1 && Nat.ble dd 1 then beta6 b + beta6 dd
    else if (Nat.ble b 1 && Nat.beq dd 2) || (Nat.ble dd 1 && Nat.beq b 2) then 6
    else if Nat.ble b 1 || Nat.ble dd 1 then 4
    else 0
  else if Nat.beq c 3 then
    if Nat.beq b 0 && Nat.beq dd 0 then 8
    else if (Nat.beq b 0 && Nat.ble 1 dd && Nat.ble dd 2) ||
            (Nat.beq dd 0 && Nat.ble 1 b && Nat.ble b 2) then 2
    else 0
  else 0

/-- Pure-clique 3-gram incoming upper bound for `d = 8` (where `outNeg = []`, prunes `~80%` of links). -/
def cp3Deg8 (b c dd : Nat) : Nat :=
  if Nat.beq c 1 then
    if Nat.ble b 1 || Nat.ble dd 1 then cp3Upper281 b c dd + 2 else 0
  else if Nat.beq c 2 then
    if Nat.ble b 1 || Nat.ble dd 1 then cp3Upper281 b c dd + 2
    else cp3Upper281 b c dd
  else cp3Upper281 b c dd

def cp3ForDeg281 (d b c dd : Nat) : Nat :=
  if Nat.beq d 8 then cp3Deg8 b c dd else cp3Upper281 b c dd

def maxCpMin281 (m : Nat) : Nat :=
  if Nat.beq m 0 then 12 else if Nat.beq m 1 then 8 else 0

def maxCpMinForDeg281 (d m : Nat) : Nat :=
  if Nat.beq d 8 then
    if Nat.beq m 0 then 14 else if Nat.beq m 1 then 10 else 0
  else maxCpMin281 m

def maxCpBC281 (b c : Nat) : Nat :=
  if Nat.beq c 0 then
    if Nat.beq b 0 then 12 else if Nat.beq b 1 then 10 else 8
  else if Nat.beq c 1 then
    if Nat.beq b 0 then 12 else if Nat.beq b 1 then 10 else 6
  else if Nat.beq c 2 then
    if Nat.beq b 0 then 12 else if Nat.beq b 1 then 10 else if Nat.beq b 2 then 6 else 4
  else if Nat.beq c 3 then
    if Nat.beq b 0 then 8 else if Nat.ble b 2 then 2 else 0
  else 0

def maxCpBCForDeg281 (d b c : Nat) : Nat :=
  if Nat.beq d 8 then
    if Nat.beq c 1 then
      if Nat.beq b 0 then 14 else if Nat.beq b 1 then 12 else 8
    else if Nat.beq c 2 then
      if Nat.beq b 0 then 14 else if Nat.beq b 1 then 12 else if Nat.beq b 2 then 8 else 6
    else maxCpBC281 b c
  else maxCpBC281 b c

def checkCp3Bounds281 : Bool :=
  [0, 1, 2, 3, 4].all fun a =>
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3, 4].all fun c =>
  [0, 1, 2, 3, 4].all fun dd =>
  [0, 1, 2, 3, 4].all fun e =>
    let v5 := cp5Nat281 a b c dd e
    let v3 := cp3Upper281 b c dd
    let v8 := cp3Deg8 b c dd
    let m := min b (min c dd)
    Nat.ble v5 v3 && Nat.ble v3 (maxCpBC281 b c) && Nat.ble v3 (maxCpMin281 m) &&
    Nat.ble v8 (maxCpBCForDeg281 8 b c) && Nat.ble v8 (maxCpMinForDeg281 8 m)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem cp3_bounds_281_ok : checkCp3Bounds281 = true := by decide +kernel

/-- Verify `cp3Deg8` upper-bounds the exact clique sum of `buildPosSubTable281 8` and `outNeg = []` at `d = 8`. -/
def checkCp3Deg8TableOk : Bool :=
  let tbl := buildPosSubTable281 8
  (outNegClq281 8).isEmpty &&
  [0, 1, 2, 3, 4].all fun b =>
  [0, 1, 2, 3].all fun c =>
  [0, 1, 2, 3, 4].all fun dd =>
    Nat.ble (sumCliquesMax (getPosSub tbl (c + 5) (b + 5) (dd + 5)) 0) (cp3Deg8 b c dd)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem cp3_deg8_table_ok : checkCp3Deg8TableOk = true := by decide +kernel

def enumTryValSigned (d threshNat rem : Nat) (pref : List Nat) (curCp v : Nat)
    (cont : List Nat → Nat → Bool) : Bool :=
  let k := d - 1 - rem
  let lo := if Nat.beq k 0 then 5 else getNatD pref 0 5
  if Nat.blt v lo then true
  else if Nat.beq rem 0 && Nat.ble 2 k && Nat.blt v (getNatD pref 1 5) then true
  else
    let nc :=
      if Nat.ble 8 d && Nat.ble 2 k then
        curCp + cp3ForDeg281 d (getNatD pref (k - 2) 5 - 5) (getNatD pref (k - 1) 5 - 5) (v - 5)
      else curCp
    let pruned :=
      if Nat.ble 8 d then
        let ub :=
          if Nat.beq k 0 then d * maxCpMinForDeg281 d (v - 5)
          else if Nat.beq k 1 then
            maxCpBCForDeg281 d (v - 5) (lo - 5) + (d - 1) * maxCpMinForDeg281 d (lo - 5)
          else
            let w0 := lo
            let w1 := getNatD pref 1 5
            let p1 := getNatD pref (k - 1) 5
            if Nat.beq rem 0 then
              nc + cp3ForDeg281 d (p1 - 5) (v - 5) (w0 - 5) + cp3ForDeg281 d (v - 5) (w0 - 5) (w1 - 5)
            else
              nc +
              maxCpBCForDeg281 d (w1 - 5) (w0 - 5) +
              maxCpBCForDeg281 d (p1 - 5) (v - 5) +
              rem * maxCpMinForDeg281 d (lo - 5)
        Nat.ble ub threshNat
      else false
    if pruned then true
    else if !canonPrefixOk pref k v then true
    else cont (pref ++ [v]) nc

def enumDegSignedDPAux (d : Nat) (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable)
    (embEntries : List EmbEntry) (threshNat : Nat) :
    Nat → List Nat → Nat → Bool
  | 0, pref, _ =>
      match isCanonLinkFast d pref with
      | false => true
      | true => checkWordSignedDP d outPos outNegClqs posTbl negTbl embEntries pref
  | rem + 1, pref, curCp =>
      let cont := enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat rem
      enumTryValSigned d threshNat rem pref curCp 5 cont &&
      enumTryValSigned d threshNat rem pref curCp 6 cont &&
      enumTryValSigned d threshNat rem pref curCp 7 cont &&
      enumTryValSigned d threshNat rem pref curCp 8 cont &&
      enumTryValSigned d threshNat rem pref curCp 9 cont

theorem enumTryValSigned_of_cont {d threshNat rem : Nat} {pref : List Nat} {curCp v : Nat}
    {cont : List Nat → Nat → Bool}
    (h : cont (pref ++ [v])
      (if Nat.ble 8 d && Nat.ble 2 (d - 1 - rem) then
        curCp + cp3ForDeg281 d (getNatD pref (d - 1 - rem - 2) 5 - 5) (getNatD pref (d - 1 - rem - 1) 5 - 5) (v - 5)
       else curCp) = true) :
    enumTryValSigned d threshNat rem pref curCp v cont = true := by
  unfold enumTryValSigned
  dsimp only
  rw [h]
  simp only [ite_self]

theorem enumDegSignedDPAux_of_vals {d : Nat} {outPos : List OutRule} {outNegClqs : List InClique}
    {posTbl : PosSubTable} {negTbl : NegSubTable}
    {embEntries : List EmbEntry} {threshNat rem : Nat} {pref : List Nat} {curCp : Nat}
    (h5 : enumTryValSigned d threshNat rem pref curCp 5 (enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat rem) = true)
    (h6 : enumTryValSigned d threshNat rem pref curCp 6 (enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat rem) = true)
    (h7 : enumTryValSigned d threshNat rem pref curCp 7 (enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat rem) = true)
    (h8 : enumTryValSigned d threshNat rem pref curCp 8 (enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat rem) = true)
    (h9 : enumTryValSigned d threshNat rem pref curCp 9 (enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat rem) = true) :
    enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat (rem + 1) pref curCp = true := by
  unfold enumDegSignedDPAux
  simp only [h5, h6, h7, h8, h9, Bool.and_true]

def checkDegSignedDP (d : Nat) (outPos : List OutRule) (outNegClqs : List InClique)
    (posTbl : PosSubTable) (negTbl : NegSubTable) (embs : List EmbWildItem) : Bool :=
  let embEntries := embs.map entryOfEmbItem
  let threshNat := if Nat.ble 6 d then 20 * (d - 6) else 0
  enumDegSignedDPAux d outPos outNegClqs posTbl negTbl embEntries threshNat d [] 0

def checkEmbsActive586 (d : Nat) (embs : List EmbWildItem) : Bool :=
  embs.all (fun e => isActive586 e.1) && checkEmbListTrie d cfgTrie10 embs

end SignedH9DP586
