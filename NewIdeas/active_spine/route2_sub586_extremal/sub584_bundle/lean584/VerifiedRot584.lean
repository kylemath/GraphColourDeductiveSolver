import VerifiedRotPure584
import EmbWitnessToRotOcc

/-!
# VerifiedRot584: Strictly 584-Config Pure-Kernel Rotation Registry & Forward Induction Gate

Connects:
- **Strictly `584`-Config Registry**: `fastTangleRegistry584` (`226 D + 358 C = 584`, `49` dropped
  RSST configs excluded at the certificate, registry, rotation-spec, and `activeCfgs584` layers),
- **Pure-Kernel Rotation Glue**: `verifiedRot584 : VerifiedRotRegistry fastTangleRegistry584`,
  verified 100% inside Lean 4's pure C++ kernel (`VerifiedRotPure584`, zero `native_decide`),
- **2-Ball Immersion**: `EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure` + `hasRotOcc_of_mirror`
  against `activeCfgs584` (with the `49` dropped slots explicitly `none`),
- **Forward Induction**: `verifiedRot584.four_color_of_rot_unavoidable` + `SphericalMap.ofPlaneMap`.

Zero dependency on `VerifiedRot633`, `VerifiedRotPure633`, `RotSpecs633`, `FastTangleRegistry633`,
`FastTangleCerts633`, or `PureCerts00..31`. Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace VerifiedRot584

open SimpleGraph SimpleGraph.SphericalMap
open SimpleGraph.SphericalMap.ClaimGlue (Internally6)
open Window2BallRigidity EmbWitnessPure EmbWitnessToRotOcc DischargingExec
open FastTangleData633 FastTangleCerts584 FastTangleRegistry584 VerifiedRotPure584
open Route2Sub584 DCheck DCheck.R2 TangleEngine

/-- Active-`584` configuration table: the `49` dropped RSST slots are explicitly `none`. -/
def activeCfgs584 : Array (Option ConfigSpec) :=
  DischargingExec.rsst633Configs.map fun c =>
    if isActive584 c.id then some c else none

/-- Strictly `584` raw rotation specifications (`49` dropped configs excluded). -/
def rotSpecs584 : List (ℕ × RawRot) :=
  (DischargingExec.rsst633Configs.toList.filter fun c => isActive584 c.id).map fun c =>
    (c.id, c.rot.map Array.toList)

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp_all

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  VerifiedRotPure584.pureHdrs584_0 VerifiedRotPure584.pureHdrs584_1
  VerifiedRotPure584.pureHdrs584_2 VerifiedRotPure584.pureHdrs584_3

private theorem checkZipAll584_append :
    ∀ (idx : Nat) (h1 h2 : List (Option PureHdr584)) (c1 c2 : List ConfigSpec),
      checkZipAll584 idx h1 c1 = true →
      checkZipAll584 (idx + h1.length) h2 c2 = true →
      checkZipAll584 idx (h1 ++ h2) (c1 ++ c2) = true
  | _, [], _, [], _, _, h_2 => by simpa using h_2
  | _, [], _, _ :: _, _, h_1, _ => nomatch h_1
  | _, _ :: _, _, [], _, h_1, _ => nomatch h_1
  | idx, none :: hs, h2, c :: cs, c2, h_1, h_2 => by
      simp only [List.cons_append, checkZipAll584, Bool.and_eq_true] at h_1 ⊢
      have heq : idx + (none :: hs).length = idx + 1 + hs.length := by
        simp [Nat.add_right_comm, Nat.add_assoc]
      rw [heq] at h_2
      exact ⟨h_1.1, checkZipAll584_append (idx + 1) hs h2 cs c2 h_1.2 h_2⟩
  | idx, some h :: hs, h2, c :: cs, c2, h_1, h_2 => by
      simp only [List.cons_append, checkZipAll584, Bool.and_eq_true] at h_1 ⊢
      have heq : idx + (some h :: hs).length = idx + 1 + hs.length := by
        simp [Nat.add_right_comm, Nat.add_assoc]
      rw [heq] at h_2
      exact ⟨h_1.1, checkZipAll584_append (idx + 1) hs h2 cs c2 h_1.2 h_2⟩

private theorem rot_all584_ok :
    checkZipAll584 0 pureHeaders584 rsst633Configs.toList = true := by
  unfold pureHeaders584
  have hl0 := pureHdrs584_0_len
  have hl1 := pureHdrs584_1_len
  have hl2 := pureHdrs584_2_len
  set L := rsst633Configs.toList
  have h01 : checkZipAll584 0 (pureHdrs584_0 ++ pureHdrs584_1)
      (L.take 160 ++ (L.drop 160).take 160) = true := by
    refine checkZipAll584_append 0 pureHdrs584_0 pureHdrs584_1 _ _ rot584_chunk0_ok ?_
    simpa [hl0] using rot584_chunk1_ok
  have hL320 : L.take 160 ++ (L.drop 160).take 160 = L.take 320 := by
    simpa using (List.take_add (l := L) (i := 160) (j := 160)).symm
  rw [hL320] at h01
  have h012 : checkZipAll584 0 (pureHdrs584_0 ++ pureHdrs584_1 ++ pureHdrs584_2)
      (L.take 320 ++ (L.drop 320).take 160) = true := by
    refine checkZipAll584_append 0 (pureHdrs584_0 ++ pureHdrs584_1) pureHdrs584_2 _ _ h01 ?_
    simpa [hl0, hl1] using rot584_chunk2_ok
  have hL480 : L.take 320 ++ (L.drop 320).take 160 = L.take 480 := by
    simpa using (List.take_add (l := L) (i := 320) (j := 160)).symm
  rw [hL480] at h012
  have h0123 : checkZipAll584 0 (pureHdrs584_0 ++ pureHdrs584_1 ++ pureHdrs584_2 ++ pureHdrs584_3)
      (L.take 480 ++ L.drop 480) = true := by
    refine checkZipAll584_append 0 (pureHdrs584_0 ++ pureHdrs584_1 ++ pureHdrs584_2)
      pureHdrs584_3 _ _ h012 ?_
    simpa [hl0, hl1, hl2] using rot584_chunk3_ok
  rwa [List.take_append_drop] at h0123

private theorem checkZipAll584_length_eq :
    ∀ (idx : Nat) (hs : List (Option PureHdr584)) (cs : List ConfigSpec),
      checkZipAll584 idx hs cs = true → hs.length = cs.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, hz => nomatch hz
  | _, _ :: _, [], hz => nomatch hz
  | idx, none :: hs, _ :: cs, hz => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      exact congrArg Nat.succ (checkZipAll584_length_eq (idx + 1) hs cs hz.2)
  | idx, some _ :: hs, _ :: cs, hz => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      exact congrArg Nat.succ (checkZipAll584_length_eq (idx + 1) hs cs hz.2)

private theorem checkZipAll584_cid :
    ∀ (idx : Nat) (hs : List (Option PureHdr584)) (cs : List ConfigSpec),
      checkZipAll584 idx hs cs = true →
      ∀ (j : Nat) (hj : j < cs.length), (cs[j]'hj).id = idx + j
  | _, _, [], _, _, hj => nomatch hj
  | _, [], _ :: _, hz, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      cases j with
      | zero => exact Nat.eq_of_beq_eq_true hz.1.1
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have ih := checkZipAll584_cid (idx + 1) hs cs hz.2 j' hj'
          simp only [List.getElem_cons_succ]; omega
  | idx, some h :: hs, c :: cs, hz, j, hj => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      rcases h with ⟨k, pid, cf, eqR, eqI, lbl⟩
      cases j with
      | zero =>
          have h1 := hz.1.2
          simp only [checkHdrCfg584, Bool.and_eq_true] at h1
          exact Nat.eq_of_beq_eq_true h1.1.1.1.2
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have ih := checkZipAll584_cid (idx + 1) hs cs hz.2 j' hj'
          simp only [List.getElem_cons_succ]; omega

private theorem lookupRawRot_of_zip584 :
    ∀ (idx : Nat) (hs : List (Option PureHdr584)) (cs : List ConfigSpec),
      checkZipAll584 idx hs cs = true →
      ∀ (j : Nat) (hj : j < cs.length),
        isActive584 (idx + j) = true →
        lookupRawRot ((cs.filter fun c => isActive584 c.id).map
            fun c => (c.id, c.rot.map Array.toList)) (idx + j) =
          some ((cs[j]'hj).rot.map Array.toList)
  | _, _, [], _, _, hj, _ => nomatch hj
  | _, [], _ :: _, hz, _, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll584, Bool.and_eq_true, Bool.not_eq_true'] at hz
      have hcid : c.id = idx := Nat.eq_of_beq_eq_true hz.1.1
      have hna : isActive584 idx = false := hz.1.2
      have hcf : isActive584 c.id = false := by rw [hcid]; exact hna
      simp only [List.filter_cons, hcf, Bool.false_eq_true, ite_false]
      cases j with
      | zero => simp [hna] at hact
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact lookupRawRot_of_zip584 (idx + 1) hs cs hz.2 j' hj' hact
  | idx, some h :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      rcases h with ⟨k, pid, cf, eqR, eqI, lbl⟩
      have ha : isActive584 idx = true := hz.1.1
      have hcid : c.id = idx := by
        have h1 := hz.1.2
        simp only [checkHdrCfg584, Bool.and_eq_true] at h1
        exact Nat.eq_of_beq_eq_true h1.1.1.1.2
      have hcf : isActive584 c.id = true := by rw [hcid]; exact ha
      simp only [List.filter_cons, hcf, ite_true, List.map_cons]
      unfold lookupRawRot
      cases j with
      | zero =>
          simp [hcid]
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have hne : (c.id == idx + (j' + 1)) = false := by
            rw [hcid]; apply beq_false_of_ne; omega
          simp only [List.find?_cons, hne]
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact lookupRawRot_of_zip584 (idx + 1) hs cs hz.2 j' hj' hact

private theorem checkZipAll584_get_some :
    ∀ (idx : Nat) (hs : List (Option PureHdr584)) (cs : List ConfigSpec)
      (hz : checkZipAll584 idx hs cs = true)
      (j : Nat) (hj : j < cs.length),
      isActive584 (idx + j) = true →
      ∃ h : PureHdr584,
        (hs[j]'(by rw [checkZipAll584_length_eq idx hs cs hz]; exact hj)) = some h ∧
        checkHdrCfg584 (idx + j) h (cs[j]'hj) = true
  | _, _, [], _, _, hj, _ => nomatch hj
  | _, [], _ :: _, hz, _, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll584, Bool.and_eq_true, Bool.not_eq_true'] at hz
      cases j with
      | zero => simp [hz.1.2] at hact
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact checkZipAll584_get_some (idx + 1) hs cs hz.2 j' hj' hact
  | idx, some h :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      cases j with
      | zero => exact ⟨h, rfl, by simpa using hz.1.2⟩
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact checkZipAll584_get_some (idx + 1) hs cs hz.2 j' hj' hact

private theorem mem_filterD584_exists :
    ∀ (idx : Nat) (hs : List (Option PureHdr584)) (cs : List ConfigSpec)
      (_hz : checkZipAll584 idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf},
      (pid, cf) ∈ filterD584 hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧ isActive584 (idx + j) = true ∧
        rotFullOK (Conf.of18 cf) (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _ => nomatch hz
  | idx, none :: hs, _ :: cs, hz, pid, cf, hm => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      unfold filterD584 at hm
      obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD584_exists (idx + 1) hs cs hz.2 hm
      refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
      · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
      · simpa using hrot
  | idx, some (k, p0, cf0, eqR, eqI, lbl) :: hs, c :: cs, hz, pid, cf, hm => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      unfold filterD584 at hm
      by_cases hk : Nat.beq k 0 = true
      · rw [ite_eq_left hk] at hm
        rcases List.mem_cons.1 hm with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hk0 : k = 0 := Nat.eq_of_beq_eq_true hk
          subst hk0
          have h1 := hz.1.2
          simp only [checkHdrCfg584, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, by simpa using hz.1.1, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD584_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
          · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
          · simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD584_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
        · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
        · simpa using hrot

private theorem mem_filterC584_exists :
    ∀ (idx : Nat) (hs : List (Option PureHdr584)) (cs : List ConfigSpec)
      (_hz : checkZipAll584 idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf} {eqR eqI : List (Nat × Nat)} {lbl : List Nat},
      (pid, cf, eqR, eqI, lbl) ∈ filterC584 hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧ isActive584 (idx + j) = true ∧
        checkCRot584 (Conf.of18 cf) eqR eqI lbl
          (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _, _, _, _ => nomatch hz
  | idx, none :: hs, _ :: cs, hz, pid, cf, eqR, eqI, lbl, hm => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      unfold filterC584 at hm
      obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC584_exists (idx + 1) hs cs hz.2 hm
      refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
      · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
      · simpa using hrot
  | idx, some (k, p0, cf0, eqR0, eqI0, lbl0) :: hs, c :: cs, hz, pid, cf, eqR, eqI, lbl, hm => by
      simp only [checkZipAll584, Bool.and_eq_true] at hz
      unfold filterC584 at hm
      by_cases hk : Nat.beq k 1 = true
      · rw [ite_eq_left hk] at hm
        rcases List.mem_cons.1 hm with heq | htl
        · injection heq with hp hrest
          injection hrest with hcf hrest2
          injection hrest2 with hr hrest3
          injection hrest3 with hi hlbl
          subst hp; subst hcf; subst hr; subst hi; subst hlbl
          have hk1 : k = 1 := Nat.eq_of_beq_eq_true hk
          subst hk1
          have h1 := hz.1.2
          simp only [checkHdrCfg584, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, by simpa using hz.1.1, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC584_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
          · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
          · simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC584_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
        · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
        · simpa using hrot

private theorem get_mem_filter584 :
    ∀ (hs : List (Option PureHdr584)) (j : Nat) (hj : j < hs.length)
      {k pid : Nat} {cf : DCheck18.Conf} {eqR eqI : List (Nat × Nat)} {lbl : List Nat},
      hs[j]'hj = some (k, pid, cf, eqR, eqI, lbl) →
      (k = 0 → (pid, cf) ∈ filterD584 hs) ∧
      (k = 1 → (pid, cf, eqR, eqI, lbl) ∈ filterC584 hs)
  | [], _, hj, _, _, _, _, _, _, _ => nomatch hj
  | none :: _, 0, _, _, _, _, _, _, _, hget => nomatch hget
  | some (k0, p0, cf0, r0, i0, l0) :: hs, 0, _, k, pid, cf, eqR, eqI, lbl, hget => by
      simp only [List.getElem_cons_zero, Option.some.injEq] at hget
      injection hget with hk hrest
      injection hrest with hp hrest2
      injection hrest2 with hcf hrest3
      injection hrest3 with hr hrest4
      injection hrest4 with hi hlbl
      subst hk; subst hp; subst hcf; subst hr; subst hi; subst hlbl
      refine ⟨fun hk0 => ?_, fun hk1 => ?_⟩
      · subst hk0; simp [filterD584]
      · subst hk1; simp [filterC584]
  | none :: hs, j + 1, hj, k, pid, cf, eqR, eqI, lbl, hget => by
      have hj' : j < hs.length := by simp at hj; omega
      simp only [List.getElem_cons_succ] at hget
      have ih := get_mem_filter584 hs j hj' hget
      simpa [filterD584, filterC584] using ih
  | some (k0, p0, cf0, r0, i0, l0) :: hs, j + 1, hj, k, pid, cf, eqR, eqI, lbl, hget => by
      have hj' : j < hs.length := by simp at hj; omega
      simp only [List.getElem_cons_succ] at hget
      have ih := get_mem_filter584 hs j hj' hget
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · unfold filterD584
        by_cases hb : Nat.beq k0 0 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.1 hk)
        · rw [ite_eq_right hb]; exact ih.1 hk
      · unfold filterC584
        by_cases hb : Nat.beq k0 1 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.2 hk)
        · rw [ite_eq_right hb]; exact ih.2 hk

/-- Verified rotation specifications (`rotFullOK`, `coherB`, `foldSafeX`, `chordOrCycB`)
strictly for the `584` active entries of `fastTangleRegistry584`. -/
def checkRot584 : Bool :=
  checkRotRegistry fastTangleRegistry584 rotSpecs584

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs
  FastTangleRegistry584.fastTangleRegistry584
  VerifiedRotPure584.pureHeaders584 in
theorem verifiedRot584_checks_ok :
    (checkRot584 &&
      checkActiveCfgsMatch activeCfgs584 fastTangleRegistry584 rotSpecs584) = true := by
  have hz := rot_all584_ok
  have hD_map := reg584_D_eq
  have hC_map := reg584_C_eq
  have hspecs : rotSpecs584 =
      (rsst633Configs.toList.filter fun c => isActive584 c.id).map
        (fun c => (c.id, c.rot.map Array.toList)) := by
    unfold rotSpecs584; rfl
  set cs := rsst633Configs.toList
  refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
  · unfold checkRot584 checkRotRegistry
    rw [hspecs]
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · intro e he
      have hmem : (e.poolId, e.cf) ∈ filterD584 pureHeaders584 := by
        rw [← hD_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, ha, hrot⟩ := mem_filterD584_exists 0 pureHeaders584 cs hz hmem
      have hlk := lookupRawRot_of_zip584 0 pureHeaders584 cs hz j hj ha
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]; exact hrot
    · intro e he
      have hmem : (e.poolId, e.cf, e.eqR, e.eqI, e.lbl) ∈ filterC584 pureHeaders584 := by
        rw [← hC_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, ha, hrot⟩ := mem_filterC584_exists 0 pureHeaders584 cs hz hmem
      have hlk := lookupRawRot_of_zip584 0 pureHeaders584 cs hz j hj ha
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]
      simpa [checkCRot584] using hrot
  · unfold checkActiveCfgsMatch activeCfgs584
    rw [hspecs]
    simp only [Array.size_map, List.all_eq_true, List.mem_range]
    intro cid hcid
    have hcid_cs : cid < cs.length := by simpa [cs] using hcid
    have hget_arr : (rsst633Configs.map fun c => if isActive584 c.id then some c else none)[cid]? =
        some (if isActive584 (cs[cid]'hcid_cs).id then some (cs[cid]'hcid_cs) else none) := by
      rw [Array.getElem?_eq_getElem (by simpa using hcid), Array.getElem_map]
      rfl
    have hcid_eq : (cs[cid]'hcid_cs).id = cid := by
      simpa using checkZipAll584_cid 0 pureHeaders584 cs hz cid hcid_cs
    rw [hget_arr, hcid_eq]
    cases hact : isActive584 cid
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true]
      have hact0 : isActive584 (0 + cid) = true := by simpa using hact
      have hlk := lookupRawRot_of_zip584 0 pureHeaders584 cs hz cid hcid_cs hact0
      rw [Nat.zero_add] at hlk
      have hlen_hs : pureHeaders584.length = cs.length :=
        checkZipAll584_length_eq 0 pureHeaders584 cs hz
      have hcid_hs : cid < pureHeaders584.length := by omega
      obtain ⟨hdr, hget_hdr, hhdr⟩ :=
        checkZipAll584_get_some 0 pureHeaders584 cs hz cid hcid_cs hact0
      rw [Nat.zero_add] at hhdr
      rcases hdr with ⟨k, pid, cf, eqR, eqI, lbl⟩
      have hflt := get_mem_filter584 pureHeaders584 cid hcid_hs hget_hdr
      simp only [checkHdrCfg584, Bool.and_eq_true, Nat.ble_eq] at hhdr
      have hpid : pid = cid := Nat.eq_of_beq_eq_true hhdr.1.1.1.1
      have hm_eq : cf.m = (cs[cid]'hcid_cs).m := Nat.eq_of_beq_eq_true hhdr.1.1.2
      have hk_le : k ≤ 1 := hhdr.1.2
      rw [hpid] at hflt
      simp only [hlk, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq]
      rcases (show k = 0 ∨ k = 1 by omega) with hk | hk
      · left
        have hmD : (cid, cf) ∈ fastTangleRegistry584.D.map (fun e => (e.poolId, e.cf)) := by
          rw [hD_map]; exact hflt.1 hk
        obtain ⟨e, he, heq⟩ := List.mem_map.1 hmD
        rcases Prod.mk.inj heq with ⟨hp, hcf⟩
        exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩
      · right
        have hmC : (cid, cf, eqR, eqI, lbl) ∈
            fastTangleRegistry584.C.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) := by
          rw [hC_map]; exact hflt.2 hk
        obtain ⟨e, he, heq⟩ := List.mem_map.1 hmC
        injection heq with hp hrest
        injection hrest with hcf _
        exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs
  VerifiedRotPure584.pureHeaders584 in
/-- For every active-`584` configuration ID, `activeCfgs584[cid]?` agrees identically with
`activeCfgs633[cid]?`, allowing `verifyEmbPure` certificates to transfer cleanly without
re-proving `DampedB2Soundness`. -/
theorem activeCfgs584_getElem?_eq_of_active {cid : ℕ} (hAct : isActive584 cid = true) :
    activeCfgs584[cid]? = activeCfgs633[cid]? := by
  unfold activeCfgs584 activeCfgs633
  by_cases hlt : cid < rsst633Configs.size
  · have hcs : cid < rsst633Configs.toList.length := by simpa using hlt
    have hcid_eq : (rsst633Configs.toList[cid]'hcs).id = cid := by
      simpa using checkZipAll584_cid 0 pureHeaders584 rsst633Configs.toList rot_all584_ok cid hcs
    rw [Array.getElem?_eq_getElem (by simpa using hlt),
        Array.getElem?_eq_getElem (by simpa using hlt),
        Array.getElem_map, Array.getElem_map]
    have hcid_arr : (rsst633Configs[cid]'hlt).id = cid := hcid_eq
    simp [hcid_arr, hAct]
  · rw [Array.getElem?_eq_none (by simpa using hlt),
        Array.getElem?_eq_none (by simpa using hlt)]

theorem verifyEmbPure_activeCfgs584_of_activeCfgs633 {d : ℕ} {link : List ℕ}
    {ec : EmbCert} {reqs : List (ℕ × ℕ)}
    (hAct : isActive584 ec.cfgId = true)
    (h633 : verifyEmbPure d link activeCfgs633 ec = some reqs) :
    verifyEmbPure d link activeCfgs584 ec = some reqs := by
  unfold verifyEmbPure at h633 ⊢
  rw [activeCfgs584_getElem?_eq_of_active hAct]
  exact h633

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs DischargingExec.activeCfgs633
  activeCfgs584 rotSpecs584 checkActiveCfgsMatch

theorem checkRot584_ok : checkRot584 = true :=
  bool_and_left verifiedRot584_checks_ok

def verifiedRot584 : VerifiedRotRegistry fastTangleRegistry584 :=
  ⟨rotSpecs584, checkRot584_ok⟩

/-- Every active configuration in `activeCfgs584` matches `rotSpecs584` and `fastTangleRegistry584`. -/
theorem activeCfgs584_match_rot584 :
    checkActiveCfgsMatch activeCfgs584 fastTangleRegistry584 verifiedRot584.specs = true :=
  bool_and_right verifiedRot584_checks_ok

/-- Pure 2-ball embedding unavoidability predicate strictly for `activeCfgs584` (`49` dropped = `none`). -/
def EmbWitnessUnavoidable584 : Prop :=
  ∀ (m : ℕ) (T : SphericalMap m), Internally6 T → Internally6 T.mirror →
    (∃ (D0 : T.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.graph.degree D0.fst)
        ((List.range (T.graph.degree D0.fst)).map fun j => min (T.graph.degree (oneRing T D0 j)) 9)
        activeCfgs584 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T D0 vc = gr)) ∨
    (∃ (D0 : T.mirror.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.mirror.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.mirror.graph.degree D0.fst)
        ((List.range (T.mirror.graph.degree D0.fst)).map fun j =>
          min (T.mirror.graph.degree (oneRing T.mirror D0 j)) 9)
        activeCfgs584 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T.mirror D0 vc = gr))

theorem hasRotOcc584_of_embWitness {m : ℕ} {T : SphericalMap m}
    (hI6 : Internally6 T) (hI6M : Internally6 T.mirror)
    (hU : EmbWitnessUnavoidable584) :
    verifiedRot584.HasRotOcc T := by
  rcases hU m T hI6 hI6M with
    ⟨D0, ec, reqs, hd100, hemb, hreqs⟩ | ⟨D0, ec, reqs, hd100, hemb, hreqs⟩
  · exact hasRotOcc_of_verifyEmbPure verifiedRot584 activeCfgs584_match_rot584
      hI6 D0 hd100 hemb hreqs
  · exact hasRotOcc_of_mirror verifiedRot584
      (hasRotOcc_of_verifyEmbPure verifiedRot584 activeCfgs584_match_rot584
        hI6M D0 hd100 hemb hreqs)

theorem four_color_spherical_of_embWitness584
    (hU : EmbWitnessUnavoidable584) {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  verifiedRot584.four_color_of_rot_unavoidable
    (fun _ _ hI6 hI6M => hasRotOcc584_of_embWitness hI6 hI6M hU) M

theorem four_color_planeMap_of_embWitness584
    (hU : EmbWitnessUnavoidable584) {n : ℕ} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  four_color_spherical_of_embWitness584 hU (SphericalMap.ofPlaneMap M)

end VerifiedRot584
