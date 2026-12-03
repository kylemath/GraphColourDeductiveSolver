import FastTangleRegistry586
import GenericRotOccGlue
import DischargingData633

/-!
# VerifiedRotPure586: Pure-Kernel Rotation & Coherence Verification Across Strictly 586 Configs

Checks `rotFullOK` (and `coherB`, `foldSafeX`, `chordOrCycB` for C-reducible configs) strictly on
the `586` active configurations (`227 D + 359 C`), marking the `47` dropped slots explicitly `none`
and skipping rotation checks on them. Zero dependency on `VerifiedRotPure633`, `RotSpecs633`,
`FastTangleRegistry633`, `FastTangleCerts633`, or `PureCerts00..31`. Zero `native_decide`.
-/

namespace VerifiedRotPure586

set_option maxRecDepth 2000000

open SimpleGraph SimpleGraph.SphericalMap DischargingExec
open FastTangleData633 FastTangleCerts586 FastTangleRegistry586 PureTangleSoundness
open Route1Proto586 DCheck DCheck.R2 TangleEngine

abbrev PureHdr586 := Nat × Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat

def hdrOfSpec586 : SpecEntry → PureHdr586
  | (pid, cf, none) => (0, pid, cf.to18, [], [], [])
  | (pid, cf, some (eqR, eqI, lbl)) => (1, pid, cf.to18, eqR, eqI, lbl)

def optHdrAt586 (i : Nat) : Option PureHdr586 :=
  if isActive586 i then some (hdrOfSpec586 (getSpec i)) else none

def pureHeadersAll586 : List (Option PureHdr586) :=
  (List.range 633).map optHdrAt586

def pureHdrs586_0 : List (Option PureHdr586) := pureHeadersAll586.take 160
def pureHdrs586_1 : List (Option PureHdr586) := (pureHeadersAll586.drop 160).take 160
def pureHdrs586_2 : List (Option PureHdr586) := (pureHeadersAll586.drop 320).take 160
def pureHdrs586_3 : List (Option PureHdr586) := pureHeadersAll586.drop 480

def pureHeaders586 : List (Option PureHdr586) :=
  pureHdrs586_0 ++ pureHdrs586_1 ++ pureHdrs586_2 ++ pureHdrs586_3

private theorem pureHeaders586_eq_all : pureHeaders586 = pureHeadersAll586 := by
  unfold pureHeaders586 pureHdrs586_0 pureHdrs586_1 pureHdrs586_2 pureHdrs586_3
  have h1 : pureHeadersAll586.take 160 ++ (pureHeadersAll586.drop 160).take 160 =
      pureHeadersAll586.take 320 := by
    simpa using (List.take_add (l := pureHeadersAll586) (i := 160) (j := 160)).symm
  have h2 : pureHeadersAll586.take 320 ++ (pureHeadersAll586.drop 320).take 160 =
      pureHeadersAll586.take 480 := by
    simpa using (List.take_add (l := pureHeadersAll586) (i := 320) (j := 160)).symm
  rw [h1, h2, List.take_append_drop]

def filterD586 : List (Option PureHdr586) → List (Nat × DCheck18.Conf)
  | [] => []
  | none :: rest => filterD586 rest
  | some (k, pid, cf, _, _, _) :: rest =>
      if Nat.beq k 0 then (pid, cf) :: filterD586 rest else filterD586 rest

def filterC586 : List (Option PureHdr586) →
    List (Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat)
  | [] => []
  | none :: rest => filterC586 rest
  | some (k, pid, cf, eqR, eqI, lbl) :: rest =>
      if Nat.beq k 1 then (pid, cf, eqR, eqI, lbl) :: filterC586 rest else filterC586 rest

private theorem buildDEntries586_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries586 xs h).map (fun e => (e.poolId, e.cf)) =
      filterD586 (xs.map fun s => some (hdrOfSpec586 s))
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildDEntries586, mkPureDEntry, hdrOfSpec586, filterD586, buildDEntries586_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildDEntries586, hdrOfSpec586, filterD586, buildDEntries586_map_eq rest]

private theorem buildCEntries586_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries586 xs h).map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC586 (xs.map fun s => some (hdrOfSpec586 s))
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildCEntries586, hdrOfSpec586, filterC586, buildCEntries586_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildCEntries586, mkPureCEntry, hdrOfSpec586, filterC586, buildCEntries586_map_eq rest]

private theorem filterD586_optHdrAt_eq : ∀ (ns : List Nat),
    filterD586 (((ns.filter isActive586).map getSpec).map fun s => some (hdrOfSpec586 s)) =
      filterD586 (ns.map optHdrAt586)
  | [] => rfl
  | i :: rest => by
      simp only [List.filter_cons, List.map_cons, optHdrAt586]
      cases hb : isActive586 i
      · simp only [Bool.false_eq_true, ite_false, filterD586]
        exact filterD586_optHdrAt_eq rest
      · simp only [ite_true, List.map_cons]
        rcases hdrOfSpec586 (getSpec i) with ⟨k, pid, cf, eqR, eqI, lbl⟩
        simp only [filterD586, filterD586_optHdrAt_eq rest]

private theorem filterC586_optHdrAt_eq : ∀ (ns : List Nat),
    filterC586 (((ns.filter isActive586).map getSpec).map fun s => some (hdrOfSpec586 s)) =
      filterC586 (ns.map optHdrAt586)
  | [] => rfl
  | i :: rest => by
      simp only [List.filter_cons, List.map_cons, optHdrAt586]
      cases hb : isActive586 i
      · simp only [Bool.false_eq_true, ite_false, filterC586]
        exact filterC586_optHdrAt_eq rest
      · simp only [ite_true, List.map_cons]
        rcases hdrOfSpec586 (getSpec i) with ⟨k, pid, cf, eqR, eqI, lbl⟩
        simp only [filterC586, filterC586_optHdrAt_eq rest]

theorem reg586_D_eq :
    fastTangleRegistry586.D.map (fun e => (e.poolId, e.cf)) = filterD586 pureHeaders586 := by
  rw [pureHeaders586_eq_all]
  dsimp only [fastTangleRegistry586, pureHeadersAll586]
  rw [buildDEntries586_map_eq allSpecs586 FastTangleCerts586.allSpecs586_ok]
  exact filterD586_optHdrAt_eq (List.range 633)

theorem reg586_C_eq :
    fastTangleRegistry586.C.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC586 pureHeaders586 := by
  rw [pureHeaders586_eq_all]
  dsimp only [fastTangleRegistry586, pureHeadersAll586]
  rw [buildCEntries586_map_eq allSpecs586 FastTangleCerts586.allSpecs586_ok]
  exact filterC586_optHdrAt_eq (List.range 633)

theorem pureHdrs586_0_len : pureHdrs586_0.length = 160 := by
  simp [pureHdrs586_0, pureHeadersAll586]
theorem pureHdrs586_1_len : pureHdrs586_1.length = 160 := by
  simp [pureHdrs586_1, pureHeadersAll586]
theorem pureHdrs586_2_len : pureHdrs586_2.length = 160 := by
  simp [pureHdrs586_2, pureHeadersAll586]

def checkCRot586 (c18 : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (rot : Fin c18.m → List (Fin c18.m ⊕ Nat)) : Bool :=
  rotFullOK c18 rot && coherB c18 eqR lbl && foldSafeX c18 eqR eqI lbl && chordOrCycB c18 eqR lbl rot

def checkHdrCfg586 (idx : Nat) (h : PureHdr586) (cfg : ConfigSpec) : Bool :=
  match h with
  | (k, pid, cf, eqR, eqI, lbl) =>
      Nat.beq pid idx && Nat.beq cfg.id idx && Nat.beq cf.m cfg.m && Nat.ble k 1 &&
      (if Nat.beq k 1 then
         checkCRot586 (Conf.of18 cf) eqR eqI lbl (rotOfRaw cf.m (cfg.rot.map Array.toList))
       else
         rotFullOK (Conf.of18 cf) (rotOfRaw cf.m (cfg.rot.map Array.toList)))

def checkZipAll586 : Nat → List (Option PureHdr586) → List ConfigSpec → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | idx, none :: hs, c :: cs =>
      Nat.beq c.id idx && !(isActive586 idx) && checkZipAll586 (idx + 1) hs cs
  | idx, some h :: hs, c :: cs =>
      isActive586 idx && checkHdrCfg586 idx h c && checkZipAll586 (idx + 1) hs cs

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot586_chunk0_ok :
    checkZipAll586 0 pureHdrs586_0 (rsst633Configs.toList.take 160) = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot586_chunk1_ok :
    checkZipAll586 160 pureHdrs586_1 ((rsst633Configs.toList.drop 160).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot586_chunk2_ok :
    checkZipAll586 320 pureHdrs586_2 ((rsst633Configs.toList.drop 320).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot586_chunk3_ok :
    checkZipAll586 480 pureHdrs586_3 (rsst633Configs.toList.drop 480) = true := by decide +kernel

end VerifiedRotPure586
