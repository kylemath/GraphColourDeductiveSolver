import DischargingCore

/-!
# EmbWitnessPure: Pure `List`-Based 2-Ball Embedding Checker

Provides a 100% pure, `List`-based, `Id.run`-free, `forIn`-free, `Array.qsort`-free specification
`verifyEmbPure` of 2-ball `RotOcc` witnesses, importing ONLY `DischargingCore` (`Init`-only) so it
also compiles to native C (`libEmbWitnessPure.dylib`) for sub-second `native_decide` reflection!

Zero `sorry`, zero custom axioms.
-/

namespace EmbWitnessPure

open DischargingExec

def buildZSector (d i L : Nat) : List Nat :=
  if L == 9 then
    [1 + 2 * d + 3 * i, 1000 + 2 * i, 1000 + 2 * i + 1, 1 + 2 * d + 3 * i + 2, 1 + d + i]
  else
    (List.range (L - 5)).map (fun j0 => 1 + 2 * d + 3 * i + j0) ++ [1 + d + i]

def buildZPure (d : Nat) (link : List Nat) : List Nat :=
  (List.range d).flatMap fun i => buildZSector d i (link.getD i 0)

def findIdxPure (xs : List Nat) (target : Nat) : Option Nat :=
  (List.range xs.length).find? fun t => xs.getD t 999999 == target

def isPinchPure (d : Nat) (Z phi deg : List Nat) (m t : Nat) : Bool :=
  let hv := Z.getD t 999999
  decide (1 + d ≤ hv ∧ hv < 1 + 2 * d) &&
    (List.range m).any fun a => phi.getD a 999999 == hv && deg.getD a 0 == 5

def walkRightPure (M : Nat) (isPinch : Nat → Bool) : Nat → Nat → Nat
  | 0, u => u
  | fuel + 1, u =>
    let u1 := (u + 1) % M
    if isPinch u1 then walkRightPure M isPinch fuel u1 else u

def rfRowPure (d M : Nat) (link Z : List Nat) (rep : Nat → Nat) (a hv g : Nat) : Option (List Nat) :=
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
        let base := [Z.getD ((t + 1) % M) 999999, 1 + (i + 1) % d, 1 + i,
                     Z.getD ((t + M - 1) % M) 999999, 2000 + rep ((t + M - 1) % M)]
        if g == 5 then some base
        else some (base ++ (List.range (g - 6)).map (fun s => 3000 + 10 * a + s) ++ [2000 + rep t])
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
          some ([Z.getD ((t + 1) % M) 999999, 1 + i, Z.getD ((t + M - 1) % M) 999999,
                 2000 + rep ((t + M - 1) % M)] ++
                (List.range (g - 5)).map (fun s => 3000 + 10 * a + s) ++ [2000 + rep t])
    else none
  else none

def reqOfHvPure (d hv g : Nat) : Option (Nat × Nat) :=
  if 1 + d ≤ hv && hv < 1 + 2 * d then
    some (100 + (hv - 1 - d), g)
  else if 1 + 2 * d ≤ hv && hv < 1 + 5 * d then
    some (200 + (hv - 1 - 2 * d), g)
  else
    none

def slotIdxPure (sh g : Nat) (sigma : Int) (k : Nat) : Nat :=
  Int.toNat (((sh : Int) + sigma * (k : Int)).emod (g : Int))

def findRingFvPure (m : Nat) (deg shifts : List Nat) (sigma : Int)
    (rotLists : List (List (Bool × Nat))) (rfRows : List (List Nat)) (t : Nat) : Option Nat :=
  (List.range m).findSome? fun a =>
    let g := deg.getD a 0
    let sh := shifts.getD a 0
    let rc := rotLists.getD a []
    let rfa := rfRows.getD a []
    (List.range g).findSome? fun k =>
      let p := rc.getD k (false, 0)
      if p.1 && p.2 == t then
        some (rfa.getD (slotIdxPure sh g sigma k) 999999)
      else
        none

/-- Pure, loop-free, `qsort`-free 2-ball embedding checker returning the unsorted `(vc, degReq)`
requirements list `Option (List (Nat × Nat))`. -/
def verifyEmbPure (d : Nat) (link : List Nat) (cfgsById : Array (Option ConfigSpec))
    (ec : EmbCert) : Option (List (Nat × Nat)) :=
  match cfgsById[ec.cfgId]? with
  | some (some cfg) =>
    let m := cfg.m
    let ring := cfg.ring
    let phi := ec.phi.toList
    let shifts := ec.shifts.toList
    let deg := cfg.deg.toList
    let rotLists := cfg.rot.toList.map Array.toList
    let Z := buildZPure d link
    let M := Z.length
    let isPinch := isPinchPure d Z phi deg m
    let rep := walkRightPure M isPinch M
    let rfOpts := (List.range m).map fun a =>
      rfRowPure d M link Z rep a (phi.getD a 999999) (deg.getD a 0)
    let rfRows := rfOpts.map fun o => o.getD []
    let rhoLookup := findRingFvPure m deg shifts ec.sigma rotLists rfRows
    let ok : Bool :=
      (link.length == d) &&
      decide (5 ≤ d) &&
      link.all (fun L => decide (5 ≤ L ∧ L ≤ 9)) &&
      decide (0 < ring) &&
      decide (0 < m) &&
      (phi.length == m) &&
      (shifts.length == m) &&
      (deg.length == m) &&
      (rotLists.length == m) &&
      (ec.sigma == 1 || ec.sigma == -1) &&
      decide phi.Nodup &&
      decide (0 < M) &&
      (List.range M).all (fun u =>
        !isPinch ((u + 1) % M) || rep u == rep ((u + 1) % M)) &&
      (List.range m).all (fun a =>
        let g := deg.getD a 0
        let rfa := rfRows.getD a []
        (rfOpts.getD a none).isSome &&
        (rfa.length == g) &&
        decide rfa.Nodup &&
        decide (shifts.getD a 0 < g) &&
        ((rotLists.getD a []).length == g)) &&
      (List.range ring).all (fun t => (rhoLookup t).isSome) &&
      (List.range m).all (fun a =>
        let g := deg.getD a 0
        let sh := shifts.getD a 0
        let rc := rotLists.getD a []
        let rfa := rfRows.getD a []
        (List.range g).all fun k =>
          let fv := rfa.getD (slotIdxPure sh g ec.sigma k) 999999
          let p := rc.getD k (true, 999999)
          if !p.1 then
            decide (p.2 < m) && (fv == phi.getD p.2 999999)
          else
            decide (p.2 < ring) && !decide (fv ∈ phi) && (rhoLookup p.2 == some fv))
    if ok then
      some ((List.range m).filterMap fun a =>
        reqOfHvPure d (phi.getD a 999999) (deg.getD a 0))
    else
      none
  | _ => none

end EmbWitnessPure
