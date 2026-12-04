import FastTangleRegistry584
import GenericRotOccGlue
import DischargingData633

/-!
# VerifiedRotPure584: Pure-Kernel Rotation & Coherence Verification Across Strictly 584 Configs

Checks `rotFullOK` (and `coherB`, `foldSafeX`, `chordOrCycB` for C-reducible configs) strictly on
the `584` active configurations (`226 D + 358 C`), marking the `49` dropped slots explicitly `none`
and skipping rotation checks on them. Zero dependency on `VerifiedRotPure633`, `RotSpecs633`,
`FastTangleRegistry633`, `FastTangleCerts633`, or `PureCerts00..31`. Zero `native_decide`.
-/

namespace VerifiedRotPure584

set_option maxRecDepth 2000000

open SimpleGraph SimpleGraph.SphericalMap DischargingExec
open FastTangleData633 FastTangleCerts584 FastTangleRegistry584 PureTangleSoundness
open Route2Sub584 DCheck DCheck.R2 TangleEngine

abbrev PureHdr584 := Nat × Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat

def hdrOfSpec584 : SpecEntry → PureHdr584
  | (pid, cf, none) => (0, pid, cf.to18, [], [], [])
  | (pid, cf, some (eqR, eqI, lbl)) => (1, pid, cf.to18, eqR, eqI, lbl)

def optHdrAt584 (i : Nat) : Option PureHdr584 :=
  if isActive584 i then some (hdrOfSpec584 (getSpec i)) else none

def pureHeadersAll584 : List (Option PureHdr584) :=
  (List.range 633).map optHdrAt584

def pureHdrs584_0 : List (Option PureHdr584) := pureHeadersAll584.take 160
def pureHdrs584_1 : List (Option PureHdr584) := (pureHeadersAll584.drop 160).take 160
def pureHdrs584_2 : List (Option PureHdr584) := (pureHeadersAll584.drop 320).take 160
def pureHdrs584_3 : List (Option PureHdr584) := pureHeadersAll584.drop 480

def pureHeaders584 : List (Option PureHdr584) :=
  pureHdrs584_0 ++ pureHdrs584_1 ++ pureHdrs584_2 ++ pureHdrs584_3

private theorem pureHeaders584_eq_all : pureHeaders584 = pureHeadersAll584 := by
  unfold pureHeaders584 pureHdrs584_0 pureHdrs584_1 pureHdrs584_2 pureHdrs584_3
  have h1 : pureHeadersAll584.take 160 ++ (pureHeadersAll584.drop 160).take 160 =
      pureHeadersAll584.take 320 := by
    simpa using (List.take_add (l := pureHeadersAll584) (i := 160) (j := 160)).symm
  have h2 : pureHeadersAll584.take 320 ++ (pureHeadersAll584.drop 320).take 160 =
      pureHeadersAll584.take 480 := by
    simpa using (List.take_add (l := pureHeadersAll584) (i := 320) (j := 160)).symm
  rw [h1, h2, List.take_append_drop]

def filterD584 : List (Option PureHdr584) → List (Nat × DCheck18.Conf)
  | [] => []
  | none :: rest => filterD584 rest
  | some (k, pid, cf, _, _, _) :: rest =>
      if Nat.beq k 0 then (pid, cf) :: filterD584 rest else filterD584 rest

def filterC584 : List (Option PureHdr584) →
    List (Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat)
  | [] => []
  | none :: rest => filterC584 rest
  | some (k, pid, cf, eqR, eqI, lbl) :: rest =>
      if Nat.beq k 1 then (pid, cf, eqR, eqI, lbl) :: filterC584 rest else filterC584 rest

private theorem buildDEntries584_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries584 xs h).map (fun e => (e.poolId, e.cf)) =
      filterD584 (xs.map fun s => some (hdrOfSpec584 s))
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildDEntries584, mkPureDEntry, hdrOfSpec584, filterD584, buildDEntries584_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildDEntries584, hdrOfSpec584, filterD584, buildDEntries584_map_eq rest]

private theorem buildCEntries584_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries584 xs h).map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC584 (xs.map fun s => some (hdrOfSpec584 s))
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildCEntries584, hdrOfSpec584, filterC584, buildCEntries584_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildCEntries584, mkPureCEntry, hdrOfSpec584, filterC584, buildCEntries584_map_eq rest]

private theorem filterD584_optHdrAt_eq : ∀ (ns : List Nat),
    filterD584 (((ns.filter isActive584).map getSpec).map fun s => some (hdrOfSpec584 s)) =
      filterD584 (ns.map optHdrAt584)
  | [] => rfl
  | i :: rest => by
      simp only [List.filter_cons, List.map_cons, optHdrAt584]
      cases hb : isActive584 i
      · simp only [Bool.false_eq_true, ite_false, filterD584]
        exact filterD584_optHdrAt_eq rest
      · simp only [ite_true, List.map_cons]
        rcases hdrOfSpec584 (getSpec i) with ⟨k, pid, cf, eqR, eqI, lbl⟩
        simp only [filterD584, filterD584_optHdrAt_eq rest]

private theorem filterC584_optHdrAt_eq : ∀ (ns : List Nat),
    filterC584 (((ns.filter isActive584).map getSpec).map fun s => some (hdrOfSpec584 s)) =
      filterC584 (ns.map optHdrAt584)
  | [] => rfl
  | i :: rest => by
      simp only [List.filter_cons, List.map_cons, optHdrAt584]
      cases hb : isActive584 i
      · simp only [Bool.false_eq_true, ite_false, filterC584]
        exact filterC584_optHdrAt_eq rest
      · simp only [ite_true, List.map_cons]
        rcases hdrOfSpec584 (getSpec i) with ⟨k, pid, cf, eqR, eqI, lbl⟩
        simp only [filterC584, filterC584_optHdrAt_eq rest]

theorem reg584_D_eq :
    fastTangleRegistry584.D.map (fun e => (e.poolId, e.cf)) = filterD584 pureHeaders584 := by
  rw [pureHeaders584_eq_all]
  dsimp only [fastTangleRegistry584, pureHeadersAll584]
  rw [buildDEntries584_map_eq allSpecs584 FastTangleCerts584.allSpecs584_ok]
  exact filterD584_optHdrAt_eq (List.range 633)

theorem reg584_C_eq :
    fastTangleRegistry584.C.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC584 pureHeaders584 := by
  rw [pureHeaders584_eq_all]
  dsimp only [fastTangleRegistry584, pureHeadersAll584]
  rw [buildCEntries584_map_eq allSpecs584 FastTangleCerts584.allSpecs584_ok]
  exact filterC584_optHdrAt_eq (List.range 633)

theorem pureHdrs584_0_len : pureHdrs584_0.length = 160 := by
  simp [pureHdrs584_0, pureHeadersAll584]
theorem pureHdrs584_1_len : pureHdrs584_1.length = 160 := by
  simp [pureHdrs584_1, pureHeadersAll584]
theorem pureHdrs584_2_len : pureHdrs584_2.length = 160 := by
  simp [pureHdrs584_2, pureHeadersAll584]

def checkCRot584 (c18 : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (rot : Fin c18.m → List (Fin c18.m ⊕ Nat)) : Bool :=
  rotFullOK c18 rot && coherB c18 eqR lbl && foldSafeX c18 eqR eqI lbl && chordOrCycB c18 eqR lbl rot

def checkHdrCfg584 (idx : Nat) (h : PureHdr584) (cfg : ConfigSpec) : Bool :=
  match h with
  | (k, pid, cf, eqR, eqI, lbl) =>
      Nat.beq pid idx && Nat.beq cfg.id idx && Nat.beq cf.m cfg.m && Nat.ble k 1 &&
      (if Nat.beq k 1 then
         checkCRot584 (Conf.of18 cf) eqR eqI lbl (rotOfRaw cf.m (cfg.rot.map Array.toList))
       else
         rotFullOK (Conf.of18 cf) (rotOfRaw cf.m (cfg.rot.map Array.toList)))

def checkZipAll584 : Nat → List (Option PureHdr584) → List ConfigSpec → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | idx, none :: hs, c :: cs =>
      Nat.beq c.id idx && !(isActive584 idx) && checkZipAll584 (idx + 1) hs cs
  | idx, some h :: hs, c :: cs =>
      isActive584 idx && checkHdrCfg584 idx h c && checkZipAll584 (idx + 1) hs cs

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot584_chunk0_ok :
    checkZipAll584 0 pureHdrs584_0 (rsst633Configs.toList.take 160) = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot584_chunk1_ok :
    checkZipAll584 160 pureHdrs584_1 ((rsst633Configs.toList.drop 160).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot584_chunk2_ok :
    checkZipAll584 320 pureHdrs584_2 ((rsst633Configs.toList.drop 320).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot584_chunk3_ok :
    checkZipAll584 480 pureHdrs584_3 (rsst633Configs.toList.drop 480) = true := by decide +kernel

end VerifiedRotPure584
