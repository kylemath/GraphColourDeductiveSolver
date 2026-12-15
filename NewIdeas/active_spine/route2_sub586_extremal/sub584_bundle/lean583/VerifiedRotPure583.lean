import FastTangleRegistry583
import GenericRotOccGlue
import DischargingData633

/-!
# VerifiedRotPure583: Pure-Kernel Rotation & Coherence Verification Across Strictly 583 Configs

Checks `rotFullOK` (and `coherB`, `foldSafeX`, `chordOrCycB` for C-reducible configs) strictly on
the `583` active configurations (`225 D + 358 C`), marking the `50` dropped slots explicitly `none`
and skipping rotation checks on them. Zero dependency on `VerifiedRotPure633`, `RotSpecs633`,
`FastTangleRegistry633`, `FastTangleCerts633`, or `PureCerts00..31`. Zero `native_decide`.
-/

namespace VerifiedRotPure583

set_option maxRecDepth 2000000

open SimpleGraph SimpleGraph.SphericalMap DischargingExec
open FastTangleData633 FastTangleCerts583 FastTangleRegistry583 PureTangleSoundness
open Route2Sub583 DCheck DCheck.R2 TangleEngine

abbrev PureHdr583 := Nat × Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat

def hdrOfSpec583 : SpecEntry → PureHdr583
  | (pid, cf, none) => (0, pid, cf.to18, [], [], [])
  | (pid, cf, some (eqR, eqI, lbl)) => (1, pid, cf.to18, eqR, eqI, lbl)

def optHdrAt583 (i : Nat) : Option PureHdr583 :=
  if isActive583 i then some (hdrOfSpec583 (getSpec583 i)) else none

def pureHeadersAll583 : List (Option PureHdr583) :=
  (List.range 634).map optHdrAt583

def pureHdrs583_0 : List (Option PureHdr583) := pureHeadersAll583.take 160
def pureHdrs583_1 : List (Option PureHdr583) := (pureHeadersAll583.drop 160).take 160
def pureHdrs583_2 : List (Option PureHdr583) := (pureHeadersAll583.drop 320).take 160
def pureHdrs583_3 : List (Option PureHdr583) := pureHeadersAll583.drop 480

def pureHeaders583 : List (Option PureHdr583) :=
  pureHdrs583_0 ++ pureHdrs583_1 ++ pureHdrs583_2 ++ pureHdrs583_3

private theorem pureHeaders583_eq_all : pureHeaders583 = pureHeadersAll583 := by
  unfold pureHeaders583 pureHdrs583_0 pureHdrs583_1 pureHdrs583_2 pureHdrs583_3
  have h1 : pureHeadersAll583.take 160 ++ (pureHeadersAll583.drop 160).take 160 =
      pureHeadersAll583.take 320 := by
    simpa using (List.take_add (l := pureHeadersAll583) (i := 160) (j := 160)).symm
  have h2 : pureHeadersAll583.take 320 ++ (pureHeadersAll583.drop 320).take 160 =
      pureHeadersAll583.take 480 := by
    simpa using (List.take_add (l := pureHeadersAll583) (i := 320) (j := 160)).symm
  rw [h1, h2, List.take_append_drop]

def filterD583 : List (Option PureHdr583) → List (Nat × DCheck18.Conf)
  | [] => []
  | none :: rest => filterD583 rest
  | some (k, pid, cf, _, _, _) :: rest =>
      if Nat.beq k 0 then (pid, cf) :: filterD583 rest else filterD583 rest

def filterC583 : List (Option PureHdr583) →
    List (Nat × DCheck18.Conf × List (Nat × Nat) × List (Nat × Nat) × List Nat)
  | [] => []
  | none :: rest => filterC583 rest
  | some (k, pid, cf, eqR, eqI, lbl) :: rest =>
      if Nat.beq k 1 then (pid, cf, eqR, eqI, lbl) :: filterC583 rest else filterC583 rest

private theorem buildDEntries583_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildDEntries583 xs h).map (fun e => (e.poolId, e.cf)) =
      filterD583 (xs.map fun s => some (hdrOfSpec583 s))
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildDEntries583, mkPureDEntry, hdrOfSpec583, filterD583, buildDEntries583_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildDEntries583, hdrOfSpec583, filterD583, buildDEntries583_map_eq rest]

private theorem buildCEntries583_map_eq : ∀ (xs : List SpecEntry) (h : ∀ s ∈ xs, checkSpec s = true),
    (buildCEntries583 xs h).map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC583 (xs.map fun s => some (hdrOfSpec583 s))
  | [], _ => rfl
  | (pid, cf, none) :: rest, h => by
      simp [buildCEntries583, hdrOfSpec583, filterC583, buildCEntries583_map_eq rest]
  | (pid, cf, some (eqR, eqI, lbl)) :: rest, h => by
      simp [buildCEntries583, mkPureCEntry, hdrOfSpec583, filterC583, buildCEntries583_map_eq rest]

private theorem filterD583_optHdrAt_eq : ∀ (ns : List Nat),
    filterD583 (((ns.filter isActive583).map getSpec583).map fun s => some (hdrOfSpec583 s)) =
      filterD583 (ns.map optHdrAt583)
  | [] => rfl
  | i :: rest => by
      simp only [List.filter_cons, List.map_cons, optHdrAt583]
      cases hb : isActive583 i
      · simp only [Bool.false_eq_true, ite_false, filterD583]
        exact filterD583_optHdrAt_eq rest
      · simp only [ite_true, List.map_cons]
        rcases hdrOfSpec583 (getSpec583 i) with ⟨k, pid, cf, eqR, eqI, lbl⟩
        simp only [filterD583, filterD583_optHdrAt_eq rest]

private theorem filterC583_optHdrAt_eq : ∀ (ns : List Nat),
    filterC583 (((ns.filter isActive583).map getSpec583).map fun s => some (hdrOfSpec583 s)) =
      filterC583 (ns.map optHdrAt583)
  | [] => rfl
  | i :: rest => by
      simp only [List.filter_cons, List.map_cons, optHdrAt583]
      cases hb : isActive583 i
      · simp only [Bool.false_eq_true, ite_false, filterC583]
        exact filterC583_optHdrAt_eq rest
      · simp only [ite_true, List.map_cons]
        rcases hdrOfSpec583 (getSpec583 i) with ⟨k, pid, cf, eqR, eqI, lbl⟩
        simp only [filterC583, filterC583_optHdrAt_eq rest]

theorem reg583_D_eq :
    fastTangleRegistry583.D.map (fun e => (e.poolId, e.cf)) = filterD583 pureHeaders583 := by
  rw [pureHeaders583_eq_all]
  dsimp only [fastTangleRegistry583, pureHeadersAll583]
  rw [buildDEntries583_map_eq allSpecs583 FastTangleCerts583.allSpecs583_ok]
  exact filterD583_optHdrAt_eq (List.range 634)

theorem reg583_C_eq :
    fastTangleRegistry583.C.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) =
      filterC583 pureHeaders583 := by
  rw [pureHeaders583_eq_all]
  dsimp only [fastTangleRegistry583, pureHeadersAll583]
  rw [buildCEntries583_map_eq allSpecs583 FastTangleCerts583.allSpecs583_ok]
  exact filterC583_optHdrAt_eq (List.range 634)

theorem pureHdrs583_0_len : pureHdrs583_0.length = 160 := by
  simp [pureHdrs583_0, pureHeadersAll583]
theorem pureHdrs583_1_len : pureHdrs583_1.length = 160 := by
  simp [pureHdrs583_1, pureHeadersAll583]
theorem pureHdrs583_2_len : pureHdrs583_2.length = 160 := by
  simp [pureHdrs583_2, pureHeadersAll583]

def checkCRot583 (c18 : Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (rot : Fin c18.m → List (Fin c18.m ⊕ Nat)) : Bool :=
  rotFullOK c18 rot && coherB c18 eqR lbl && foldSafeX c18 eqR eqI lbl && chordOrCycB c18 eqR lbl rot

def checkHdrCfg583 (idx : Nat) (h : PureHdr583) (cfg : ConfigSpec) : Bool :=
  match h with
  | (k, pid, cf, eqR, eqI, lbl) =>
      Nat.beq pid idx && Nat.beq cfg.id idx && Nat.beq cf.m cfg.m && Nat.ble k 1 &&
      (if Nat.beq k 1 then
         checkCRot583 (Conf.of18 cf) eqR eqI lbl (rotOfRaw cf.m (cfg.rot.map Array.toList))
       else
         rotFullOK (Conf.of18 cf) (rotOfRaw cf.m (cfg.rot.map Array.toList)))

def checkZipAll583 : Nat → List (Option PureHdr583) → List ConfigSpec → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | idx, none :: hs, c :: cs =>
      Nat.beq c.id idx && !(isActive583 idx) && checkZipAll583 (idx + 1) hs cs
  | idx, some h :: hs, c :: cs =>
      isActive583 idx && checkHdrCfg583 idx h c && checkZipAll583 (idx + 1) hs cs

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot583_chunk0_ok :
    checkZipAll583 0 pureHdrs583_0 ((rsst633Configs.toList ++ [dcSuper270Cfg]).take 160) = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot583_chunk1_ok :
    checkZipAll583 160 pureHdrs583_1 (((rsst633Configs.toList ++ [dcSuper270Cfg]).drop 160).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot583_chunk2_ok :
    checkZipAll583 320 pureHdrs583_2 (((rsst633Configs.toList ++ [dcSuper270Cfg]).drop 320).take 160) = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rot583_chunk3_ok :
    checkZipAll583 480 pureHdrs583_3 ((rsst633Configs.toList ++ [dcSuper270Cfg]).drop 480) = true := by decide +kernel

end VerifiedRotPure583
