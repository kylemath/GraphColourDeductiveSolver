import FastTangleRegistry633
import RotSpecs633
import DischargingData633

/-!
# VerifiedRotPure633: Pure-Kernel Rotation & Coherence Verification Across All 633 Configurations

Derives `pureHeaders633` directly from `FastTangleData633.allSpecs633` (zero duplicate 633-entry
tables) and proves `rot_chunk0_ok .. rot_chunk3_ok` inside Lean 4's pure C++ kernel.
-/

namespace VerifiedRotPure633

set_option maxRecDepth 2000000

open SimpleGraph SimpleGraph.SphericalMap DischargingExec
open FastTangleData633 FastTangleRegistry633 PureTangleSoundness
open DCheck DCheck.R2 TangleEngine

abbrev PureHdr := Nat × Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat

def hdrOfSpec : SpecEntry → PureHdr
  | (pid, cf, none) => (0, pid, cf.to18, [], [], [])
  | (pid, cf, some (eqR, eqI, lbl)) => (1, pid, cf.to18, eqR, eqI, lbl)

def pureHeadersAll : List PureHdr := allSpecs633.map hdrOfSpec

def pureHdrs_0 : List PureHdr := pureHeadersAll.take 160
def pureHdrs_1 : List PureHdr := (pureHeadersAll.drop 160).take 160
def pureHdrs_2 : List PureHdr := (pureHeadersAll.drop 320).take 160
def pureHdrs_3 : List PureHdr := pureHeadersAll.drop 480

def pureHeaders633 : List PureHdr :=
  pureHdrs_0 ++ pureHdrs_1 ++ pureHdrs_2 ++ pureHdrs_3

private theorem pureHeaders633_eq_all : pureHeaders633 = pureHeadersAll := by
  unfold pureHeaders633 pureHdrs_0 pureHdrs_1 pureHdrs_2 pureHdrs_3
  have h1 : pureHeadersAll.take 160 ++ (pureHeadersAll.drop 160).take 160 = pureHeadersAll.take 320 := by
    simpa using (List.take_add (l := pureHeadersAll) (i := 160) (j := 160)).symm
  have h2 : pureHeadersAll.take 320 ++ (pureHeadersAll.drop 320).take 160 = pureHeadersAll.take 480 := by
    simpa using (List.take_add (l := pureHeadersAll) (i := 320) (j := 160)).symm
  rw [h1, h2, List.take_append_drop]

def filterD : List PureHdr → List (Nat × DCheck18.Conf)
  | [] => []
  | (k, pid, cf, _, _, _) :: rest =>
      if Nat.beq k 0 then (pid, cf) :: filterD rest else filterD rest

def filterC : List PureHdr →
    List (Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat)
  | [] => []
  | (k, pid, cf, eqR, eqI, lbl) :: rest =>
      if Nat.beq k 1 then (pid, cf, eqR, eqI, lbl) :: filterC rest else filterC rest

private theorem buildDEntries_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries xs h).map (fun e => (e.poolId, e.cf)) = filterD (xs.map hdrOfSpec)
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildDEntries, mkPureDEntry, hdrOfSpec, filterD, buildDEntries_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildDEntries, hdrOfSpec, filterD, buildDEntries_map_eq rest]

private theorem buildCEntries_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries xs h).map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC (xs.map hdrOfSpec)
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildCEntries, hdrOfSpec, filterC, buildCEntries_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildCEntries, mkPureCEntry, hdrOfSpec, filterC, buildCEntries_map_eq rest]

theorem reg_D_eq :
    fastTangleRegistry633.D.map (fun e => (e.poolId, e.cf)) = filterD pureHeaders633 := by
  rw [pureHeaders633_eq_all]
  dsimp only [fastTangleRegistry633, pureHeadersAll]
  exact buildDEntries_map_eq allSpecs633 FastTangleCerts633.allSpecs633_ok

theorem reg_C_eq :
    fastTangleRegistry633.C.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC pureHeaders633 := by
  rw [pureHeaders633_eq_all]
  dsimp only [fastTangleRegistry633, pureHeadersAll]
  exact buildCEntries_map_eq allSpecs633 FastTangleCerts633.allSpecs633_ok

theorem pureHdrs_0_len : pureHdrs_0.length = 160 := by
  simp [pureHdrs_0, pureHeadersAll, allSpecs633]
theorem pureHdrs_1_len : pureHdrs_1.length = 160 := by
  simp [pureHdrs_1, pureHeadersAll, allSpecs633]
theorem pureHdrs_2_len : pureHdrs_2.length = 160 := by
  simp [pureHdrs_2, pureHeadersAll, allSpecs633]

def checkCRot (c18 : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (rot : Fin c18.m → List (Fin c18.m ⊕ Nat)) : Bool :=
  rotFullOK c18 rot && coherB c18 eqR lbl && foldSafeX c18 eqR eqI lbl && chordOrCycB c18 eqR lbl rot

def checkHdrCfg (idx : Nat) (h : PureHdr) (cfg : ConfigSpec) : Bool :=
  match h with
  | (k, pid, cf, eqR, eqI, lbl) =>
      Nat.beq pid idx && Nat.beq cfg.id idx && Nat.beq cf.m cfg.m && Nat.ble k 1 &&
      (if Nat.beq k 1 then
         checkCRot (Conf.of18 cf) eqR eqI lbl (rotOfRaw cf.m (cfg.rot.map Array.toList))
       else
         rotFullOK (Conf.of18 cf) (rotOfRaw cf.m (cfg.rot.map Array.toList)))

def checkZipAll : Nat → List PureHdr → List ConfigSpec → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | idx, h :: hs, c :: cs =>
      checkHdrCfg idx h c && checkZipAll (idx + 1) hs cs

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot_chunk0_ok :
    checkZipAll 0 pureHdrs_0 (rsst633Configs.toList.take 160) = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot_chunk1_ok :
    checkZipAll 160 pureHdrs_1 ((rsst633Configs.toList.drop 160).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot_chunk2_ok :
    checkZipAll 320 pureHdrs_2 ((rsst633Configs.toList.drop 320).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot_chunk3_ok :
    checkZipAll 480 pureHdrs_3 (rsst633Configs.toList.drop 480) = true := by decide +kernel

end VerifiedRotPure633
