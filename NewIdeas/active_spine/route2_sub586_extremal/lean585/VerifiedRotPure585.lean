import FastTangleRegistry585
import GenericRotOccGlue
import DischargingData633

/-!
# VerifiedRotPure585: Pure-Kernel Rotation & Coherence Verification Across Strictly 585 Configs

Checks `rotFullOK` (and `coherB`, `foldSafeX`, `chordOrCycB` for C-reducible configs) strictly on
the `585` active configurations (`227 D + 358 C`), marking the `48` dropped slots explicitly `none`
and skipping rotation checks on them. Zero dependency on `VerifiedRotPure633`, `RotSpecs633`,
`FastTangleRegistry633`, `FastTangleCerts633`, or `PureCerts00..31`. Zero `native_decide`.
-/

namespace VerifiedRotPure585

set_option maxRecDepth 2000000

open SimpleGraph SimpleGraph.SphericalMap DischargingExec
open FastTangleData633 FastTangleCerts585 FastTangleRegistry585 PureTangleSoundness
open Route2Sub585 DCheck DCheck.R2 TangleEngine

abbrev PureHdr585 := Nat × Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat

def hdrOfSpec585 : SpecEntry → PureHdr585
  | (pid, cf, none) => (0, pid, cf.to18, [], [], [])
  | (pid, cf, some (eqR, eqI, lbl)) => (1, pid, cf.to18, eqR, eqI, lbl)

def optHdrAt585 (i : Nat) : Option PureHdr585 :=
  if isActive585 i then some (hdrOfSpec585 (getSpec i)) else none

def pureHeadersAll585 : List (Option PureHdr585) :=
  (List.range 633).map optHdrAt585

def pureHdrs585_0 : List (Option PureHdr585) := pureHeadersAll585.take 160
def pureHdrs585_1 : List (Option PureHdr585) := (pureHeadersAll585.drop 160).take 160
def pureHdrs585_2 : List (Option PureHdr585) := (pureHeadersAll585.drop 320).take 160
def pureHdrs585_3 : List (Option PureHdr585) := pureHeadersAll585.drop 480

def pureHeaders585 : List (Option PureHdr585) :=
  pureHdrs585_0 ++ pureHdrs585_1 ++ pureHdrs585_2 ++ pureHdrs585_3

private theorem pureHeaders585_eq_all : pureHeaders585 = pureHeadersAll585 := by
  unfold pureHeaders585 pureHdrs585_0 pureHdrs585_1 pureHdrs585_2 pureHdrs585_3
  have h1 : pureHeadersAll585.take 160 ++ (pureHeadersAll585.drop 160).take 160 =
      pureHeadersAll585.take 320 := by
    simpa using (List.take_add (l := pureHeadersAll585) (i := 160) (j := 160)).symm
  have h2 : pureHeadersAll585.take 320 ++ (pureHeadersAll585.drop 320).take 160 =
      pureHeadersAll585.take 480 := by
    simpa using (List.take_add (l := pureHeadersAll585) (i := 320) (j := 160)).symm
  rw [h1, h2, List.take_append_drop]

def filterD585 : List (Option PureHdr585) → List (Nat × DCheck18.Conf)
  | [] => []
  | none :: rest => filterD585 rest
  | some (k, pid, cf, _, _, _) :: rest =>
      if Nat.beq k 0 then (pid, cf) :: filterD585 rest else filterD585 rest

def filterC585 : List (Option PureHdr585) →
    List (Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat)
  | [] => []
  | none :: rest => filterC585 rest
  | some (k, pid, cf, eqR, eqI, lbl) :: rest =>
      if Nat.beq k 1 then (pid, cf, eqR, eqI, lbl) :: filterC585 rest else filterC585 rest

private theorem buildDEntries585_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries585 xs h).map (fun e => (e.poolId, e.cf)) =
      filterD585 (xs.map fun s => some (hdrOfSpec585 s))
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildDEntries585, mkPureDEntry, hdrOfSpec585, filterD585, buildDEntries585_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildDEntries585, hdrOfSpec585, filterD585, buildDEntries585_map_eq rest]

private theorem buildCEntries585_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries585 xs h).map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC585 (xs.map fun s => some (hdrOfSpec585 s))
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildCEntries585, hdrOfSpec585, filterC585, buildCEntries585_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildCEntries585, mkPureCEntry, hdrOfSpec585, filterC585, buildCEntries585_map_eq rest]

private theorem filterD585_optHdrAt_eq : ∀ (ns : List Nat),
    filterD585 (((ns.filter isActive585).map getSpec).map fun s => some (hdrOfSpec585 s)) =
      filterD585 (ns.map optHdrAt585)
  | [] => rfl
  | i :: rest => by
      simp only [List.filter_cons, List.map_cons, optHdrAt585]
      cases hb : isActive585 i
      · simp only [Bool.false_eq_true, ite_false, filterD585]
        exact filterD585_optHdrAt_eq rest
      · simp only [ite_true, List.map_cons]
        rcases hdrOfSpec585 (getSpec i) with ⟨k, pid, cf, eqR, eqI, lbl⟩
        simp only [filterD585, filterD585_optHdrAt_eq rest]

private theorem filterC585_optHdrAt_eq : ∀ (ns : List Nat),
    filterC585 (((ns.filter isActive585).map getSpec).map fun s => some (hdrOfSpec585 s)) =
      filterC585 (ns.map optHdrAt585)
  | [] => rfl
  | i :: rest => by
      simp only [List.filter_cons, List.map_cons, optHdrAt585]
      cases hb : isActive585 i
      · simp only [Bool.false_eq_true, ite_false, filterC585]
        exact filterC585_optHdrAt_eq rest
      · simp only [ite_true, List.map_cons]
        rcases hdrOfSpec585 (getSpec i) with ⟨k, pid, cf, eqR, eqI, lbl⟩
        simp only [filterC585, filterC585_optHdrAt_eq rest]

theorem reg585_D_eq :
    fastTangleRegistry585.D.map (fun e => (e.poolId, e.cf)) = filterD585 pureHeaders585 := by
  rw [pureHeaders585_eq_all]
  dsimp only [fastTangleRegistry585, pureHeadersAll585]
  rw [buildDEntries585_map_eq allSpecs585 FastTangleCerts585.allSpecs585_ok]
  exact filterD585_optHdrAt_eq (List.range 633)

theorem reg585_C_eq :
    fastTangleRegistry585.C.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC585 pureHeaders585 := by
  rw [pureHeaders585_eq_all]
  dsimp only [fastTangleRegistry585, pureHeadersAll585]
  rw [buildCEntries585_map_eq allSpecs585 FastTangleCerts585.allSpecs585_ok]
  exact filterC585_optHdrAt_eq (List.range 633)

theorem pureHdrs585_0_len : pureHdrs585_0.length = 160 := by
  simp [pureHdrs585_0, pureHeadersAll585]
theorem pureHdrs585_1_len : pureHdrs585_1.length = 160 := by
  simp [pureHdrs585_1, pureHeadersAll585]
theorem pureHdrs585_2_len : pureHdrs585_2.length = 160 := by
  simp [pureHdrs585_2, pureHeadersAll585]

def checkCRot585 (c18 : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (rot : Fin c18.m → List (Fin c18.m ⊕ Nat)) : Bool :=
  rotFullOK c18 rot && coherB c18 eqR lbl && foldSafeX c18 eqR eqI lbl && chordOrCycB c18 eqR lbl rot

def checkHdrCfg585 (idx : Nat) (h : PureHdr585) (cfg : ConfigSpec) : Bool :=
  match h with
  | (k, pid, cf, eqR, eqI, lbl) =>
      Nat.beq pid idx && Nat.beq cfg.id idx && Nat.beq cf.m cfg.m && Nat.ble k 1 &&
      (if Nat.beq k 1 then
         checkCRot585 (Conf.of18 cf) eqR eqI lbl (rotOfRaw cf.m (cfg.rot.map Array.toList))
       else
         rotFullOK (Conf.of18 cf) (rotOfRaw cf.m (cfg.rot.map Array.toList)))

def checkZipAll585 : Nat → List (Option PureHdr585) → List ConfigSpec → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | idx, none :: hs, c :: cs =>
      Nat.beq c.id idx && !(isActive585 idx) && checkZipAll585 (idx + 1) hs cs
  | idx, some h :: hs, c :: cs =>
      isActive585 idx && checkHdrCfg585 idx h c && checkZipAll585 (idx + 1) hs cs

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot585_chunk0_ok :
    checkZipAll585 0 pureHdrs585_0 (rsst633Configs.toList.take 160) = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot585_chunk1_ok :
    checkZipAll585 160 pureHdrs585_1 ((rsst633Configs.toList.drop 160).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot585_chunk2_ok :
    checkZipAll585 320 pureHdrs585_2 ((rsst633Configs.toList.drop 320).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot585_chunk3_ok :
    checkZipAll585 480 pureHdrs585_3 (rsst633Configs.toList.drop 480) = true := by decide +kernel

end VerifiedRotPure585
