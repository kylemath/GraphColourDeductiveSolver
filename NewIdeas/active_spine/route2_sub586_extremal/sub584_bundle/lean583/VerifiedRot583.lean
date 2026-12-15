import VerifiedRotPure583
import EmbWitnessToRotOcc

/-!
# VerifiedRot583: Strictly 583-Config Pure-Kernel Rotation Registry & Forward Induction Gate

Connects `fastTangleRegistry583` (`225 D + 358 C = 583`), `verifiedRot583`, `activeCfgs583`
(`634` slots: `582` active RSST + `51` dropped RSST = `none` + slot `633` = `some dcSuper270Cfg`),
and the 25-link pure-kernel `verifyEmbPure` table for `dcSuperTopoEmb` on `d = 7`.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace VerifiedRot583

open SimpleGraph SimpleGraph.SphericalMap
open SimpleGraph.SphericalMap.ClaimGlue (Internally6)
open Window2BallRigidity EmbWitnessPure EmbWitnessToRotOcc DischargingExec
open FastTangleData633 FastTangleCerts583 FastTangleRegistry583 VerifiedRotPure583
open Route2Sub583 DCheck DCheck.R2 TangleEngine

def cfgs634Array : Array ConfigSpec :=
  (DischargingExec.rsst633Configs.toList ++ [dcSuper270Cfg]).toArray

/-- Active-`583` configuration table (`634` slots: `51` dropped RSST slots explicitly `none`, slot `633` = `some dcSuper270Cfg`). -/
def activeCfgs583 : Array (Option ConfigSpec) :=
  cfgs634Array.map fun c =>
    if isActive583 c.id then some c else none

/-- Strictly `583` raw rotation specifications (`582` RSST + `dcSuper270Cfg`). -/
def rotSpecs583 : List (ℕ × RawRot) :=
  ((DischargingExec.rsst633Configs.toList ++ [dcSuper270Cfg]).filter fun c => isActive583 c.id).map fun c =>
    (c.id, c.rot.map Array.toList)

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp_all

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  VerifiedRotPure583.pureHdrs583_0 VerifiedRotPure583.pureHdrs583_1
  VerifiedRotPure583.pureHdrs583_2 VerifiedRotPure583.pureHdrs583_3

private theorem checkZipAll583_append :
    ∀ (idx : Nat) (h1 h2 : List (Option PureHdr583)) (c1 c2 : List ConfigSpec),
      checkZipAll583 idx h1 c1 = true →
      checkZipAll583 (idx + h1.length) h2 c2 = true →
      checkZipAll583 idx (h1 ++ h2) (c1 ++ c2) = true
  | _, [], _, [], _, _, h_2 => by simpa using h_2
  | _, [], _, _ :: _, _, h_1, _ => nomatch h_1
  | _, _ :: _, _, [], _, h_1, _ => nomatch h_1
  | idx, none :: hs, h2, c :: cs, c2, h_1, h_2 => by
      simp only [List.cons_append, checkZipAll583, Bool.and_eq_true] at h_1 ⊢
      have heq : idx + (none :: hs).length = idx + 1 + hs.length := by
        simp [Nat.add_right_comm, Nat.add_assoc]
      rw [heq] at h_2
      exact ⟨h_1.1, checkZipAll583_append (idx + 1) hs h2 cs c2 h_1.2 h_2⟩
  | idx, some h :: hs, h2, c :: cs, c2, h_1, h_2 => by
      simp only [List.cons_append, checkZipAll583, Bool.and_eq_true] at h_1 ⊢
      have heq : idx + (some h :: hs).length = idx + 1 + hs.length := by
        simp [Nat.add_right_comm, Nat.add_assoc]
      rw [heq] at h_2
      exact ⟨h_1.1, checkZipAll583_append (idx + 1) hs h2 cs c2 h_1.2 h_2⟩

private theorem rot_all583_ok :
    checkZipAll583 0 pureHeaders583 (rsst633Configs.toList ++ [dcSuper270Cfg]) = true := by
  unfold pureHeaders583
  have hl0 := pureHdrs583_0_len
  have hl1 := pureHdrs583_1_len
  have hl2 := pureHdrs583_2_len
  set L := rsst633Configs.toList ++ [dcSuper270Cfg]
  have h01 : checkZipAll583 0 (pureHdrs583_0 ++ pureHdrs583_1)
      (L.take 160 ++ (L.drop 160).take 160) = true := by
    refine checkZipAll583_append 0 pureHdrs583_0 pureHdrs583_1 _ _ rot583_chunk0_ok ?_
    simpa [hl0] using rot583_chunk1_ok
  have hL320 : L.take 160 ++ (L.drop 160).take 160 = L.take 320 := by
    simpa using (List.take_add (l := L) (i := 160) (j := 160)).symm
  rw [hL320] at h01
  have h012 : checkZipAll583 0 (pureHdrs583_0 ++ pureHdrs583_1 ++ pureHdrs583_2)
      (L.take 320 ++ (L.drop 320).take 160) = true := by
    refine checkZipAll583_append 0 (pureHdrs583_0 ++ pureHdrs583_1) pureHdrs583_2 _ _ h01 ?_
    simpa [hl0, hl1] using rot583_chunk2_ok
  have hL480 : L.take 320 ++ (L.drop 320).take 160 = L.take 480 := by
    simpa using (List.take_add (l := L) (i := 320) (j := 160)).symm
  rw [hL480] at h012
  have h0123 : checkZipAll583 0 (pureHdrs583_0 ++ pureHdrs583_1 ++ pureHdrs583_2 ++ pureHdrs583_3)
      (L.take 480 ++ L.drop 480) = true := by
    refine checkZipAll583_append 0 (pureHdrs583_0 ++ pureHdrs583_1 ++ pureHdrs583_2)
      pureHdrs583_3 _ _ h012 ?_
    simpa [hl0, hl1, hl2] using rot583_chunk3_ok
  rwa [List.take_append_drop] at h0123

private theorem checkZipAll583_length_eq :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec),
      checkZipAll583 idx hs cs = true → hs.length = cs.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, hz => nomatch hz
  | _, _ :: _, [], hz => nomatch hz
  | idx, none :: hs, _ :: cs, hz => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      exact congrArg Nat.succ (checkZipAll583_length_eq (idx + 1) hs cs hz.2)
  | idx, some _ :: hs, _ :: cs, hz => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      exact congrArg Nat.succ (checkZipAll583_length_eq (idx + 1) hs cs hz.2)

private theorem checkZipAll583_cid :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec),
      checkZipAll583 idx hs cs = true →
      ∀ (j : Nat) (hj : j < cs.length), (cs[j]'hj).id = idx + j
  | _, _, [], _, _, hj => nomatch hj
  | _, [], _ :: _, hz, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      cases j with
      | zero => exact Nat.eq_of_beq_eq_true hz.1.1
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have ih := checkZipAll583_cid (idx + 1) hs cs hz.2 j' hj'
          simp only [List.getElem_cons_succ]; omega
  | idx, some h :: hs, c :: cs, hz, j, hj => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      rcases h with ⟨k, pid, cf, eqR, eqI, lbl⟩
      cases j with
      | zero =>
          have h1 := hz.1.2
          simp only [checkHdrCfg583, Bool.and_eq_true] at h1
          exact Nat.eq_of_beq_eq_true h1.1.1.1.2
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have ih := checkZipAll583_cid (idx + 1) hs cs hz.2 j' hj'
          simp only [List.getElem_cons_succ]; omega

private theorem lookupRawRot_of_zip583 :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec),
      checkZipAll583 idx hs cs = true →
      ∀ (j : Nat) (hj : j < cs.length),
        isActive583 (idx + j) = true →
        lookupRawRot ((cs.filter fun c => isActive583 c.id).map
            fun c => (c.id, c.rot.map Array.toList)) (idx + j) =
          some ((cs[j]'hj).rot.map Array.toList)
  | _, _, [], _, _, hj, _ => nomatch hj
  | _, [], _ :: _, hz, _, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll583, Bool.and_eq_true, Bool.not_eq_true'] at hz
      have hcid : c.id = idx := Nat.eq_of_beq_eq_true hz.1.1
      have hna : isActive583 idx = false := hz.1.2
      have hcf : isActive583 c.id = false := by rw [hcid]; exact hna
      simp only [List.filter_cons, hcf, Bool.false_eq_true, ite_false]
      cases j with
      | zero => simp [hna] at hact
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact lookupRawRot_of_zip583 (idx + 1) hs cs hz.2 j' hj' hact
  | idx, some h :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      rcases h with ⟨k, pid, cf, eqR, eqI, lbl⟩
      have ha : isActive583 idx = true := hz.1.1
      have hcid : c.id = idx := by
        have h1 := hz.1.2
        simp only [checkHdrCfg583, Bool.and_eq_true] at h1
        exact Nat.eq_of_beq_eq_true h1.1.1.1.2
      have hcf : isActive583 c.id = true := by rw [hcid]; exact ha
      simp only [List.filter_cons, hcf, ite_true, List.map_cons]
      unfold lookupRawRot
      cases j with
      | zero => simp [hcid]
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have hne : (c.id == idx + (j' + 1)) = false := by
            rw [hcid]; apply beq_false_of_ne; omega
          simp only [List.find?_cons, hne]
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact lookupRawRot_of_zip583 (idx + 1) hs cs hz.2 j' hj' hact

private theorem checkZipAll583_get_some :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec)
      (hz : checkZipAll583 idx hs cs = true)
      (j : Nat) (hj : j < cs.length),
      isActive583 (idx + j) = true →
      ∃ h : PureHdr583,
        (hs[j]'(by rw [checkZipAll583_length_eq idx hs cs hz]; exact hj)) = some h ∧
        checkHdrCfg583 (idx + j) h (cs[j]'hj) = true
  | _, _, [], _, _, hj, _ => nomatch hj
  | _, [], _ :: _, hz, _, _, _ => nomatch hz
  | idx, none :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll583, Bool.and_eq_true, Bool.not_eq_true'] at hz
      cases j with
      | zero => simp [hz.1.2] at hact
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact checkZipAll583_get_some (idx + 1) hs cs hz.2 j' hj' hact
  | idx, some h :: hs, c :: cs, hz, j, hj, hact => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      cases j with
      | zero => exact ⟨h, rfl, by simpa using hz.1.2⟩
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq] at hact ⊢
          exact checkZipAll583_get_some (idx + 1) hs cs hz.2 j' hj' hact

private theorem mem_filterD583_exists :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec)
      (_hz : checkZipAll583 idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf},
      (pid, cf) ∈ filterD583 hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧ isActive583 (idx + j) = true ∧
        rotFullOK (Conf.of18 cf) (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _ => nomatch hz
  | idx, none :: hs, _ :: cs, hz, pid, cf, hm => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      unfold filterD583 at hm
      obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD583_exists (idx + 1) hs cs hz.2 hm
      refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
      · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
      · simpa using hrot
  | idx, some (k, p0, cf0, eqR, eqI, lbl) :: hs, c :: cs, hz, pid, cf, hm => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      unfold filterD583 at hm
      by_cases hk : Nat.beq k 0 = true
      · rw [ite_eq_left hk] at hm
        rcases List.mem_cons.1 hm with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hk0 : k = 0 := Nat.eq_of_beq_eq_true hk
          subst hk0
          have h1 := hz.1.2
          simp only [checkHdrCfg583, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, by simpa using hz.1.1, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD583_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
          · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
          · simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterD583_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
        · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
        · simpa using hrot

private theorem mem_filterC583_exists :
    ∀ (idx : Nat) (hs : List (Option PureHdr583)) (cs : List ConfigSpec)
      (_hz : checkZipAll583 idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf} {eqR eqI : List (Nat × Nat)} {lbl : List Nat},
      (pid, cf, eqR, eqI, lbl) ∈ filterC583 hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧ isActive583 (idx + j) = true ∧
        checkCRot583 (Conf.of18 cf) eqR eqI lbl
          (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _, _, _, _ => nomatch hz
  | idx, none :: hs, _ :: cs, hz, pid, cf, eqR, eqI, lbl, hm => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      unfold filterC583 at hm
      obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC583_exists (idx + 1) hs cs hz.2 hm
      refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
      · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
      · simpa using hrot
  | idx, some (k, p0, cf0, eqR0, eqI0, lbl0) :: hs, c :: cs, hz, pid, cf, eqR, eqI, lbl, hm => by
      simp only [checkZipAll583, Bool.and_eq_true] at hz
      unfold filterC583 at hm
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
          simp only [checkHdrCfg583, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, by simpa using hz.1.1, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC583_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
          · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
          · simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, ha, hrot⟩ := mem_filterC583_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_, ?_⟩
        · rwa [show idx + (j' + 1) = idx + 1 + j' by omega]
        · simpa using hrot

private theorem get_mem_filter583 :
    ∀ (hs : List (Option PureHdr583)) (j : Nat) (hj : j < hs.length)
      {k pid : Nat} {cf : DCheck18.Conf} {eqR eqI : List (Nat × Nat)} {lbl : List Nat},
      hs[j]'hj = some (k, pid, cf, eqR, eqI, lbl) →
      (k = 0 → (pid, cf) ∈ filterD583 hs) ∧
      (k = 1 → (pid, cf, eqR, eqI, lbl) ∈ filterC583 hs)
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
      · subst hk0; simp [filterD583]
      · subst hk1; simp [filterC583]
  | none :: hs, j + 1, hj, k, pid, cf, eqR, eqI, lbl, hget => by
      have hj' : j < hs.length := by simp at hj; omega
      simp only [List.getElem_cons_succ] at hget
      have ih := get_mem_filter583 hs j hj' hget
      simpa [filterD583, filterC583] using ih
  | some (k0, p0, cf0, r0, i0, l0) :: hs, j + 1, hj, k, pid, cf, eqR, eqI, lbl, hget => by
      have hj' : j < hs.length := by simp at hj; omega
      simp only [List.getElem_cons_succ] at hget
      have ih := get_mem_filter583 hs j hj' hget
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · unfold filterD583
        by_cases hb : Nat.beq k0 0 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.1 hk)
        · rw [ite_eq_right hb]; exact ih.1 hk
      · unfold filterC583
        by_cases hb : Nat.beq k0 1 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.2 hk)
        · rw [ite_eq_right hb]; exact ih.2 hk

def checkRot583 : Bool :=
  checkRotRegistry fastTangleRegistry583 rotSpecs583

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs
  FastTangleRegistry583.fastTangleRegistry583
  VerifiedRotPure583.pureHeaders583 in
theorem verifiedRot583_checks_ok :
    (checkRot583 &&
      checkActiveCfgsMatch activeCfgs583 fastTangleRegistry583 rotSpecs583) = true := by
  have hz := rot_all583_ok
  have hD_map := reg583_D_eq
  have hC_map := reg583_C_eq
  set cs := rsst633Configs.toList ++ [dcSuper270Cfg]
  have hspecs : rotSpecs583 =
      (cs.filter fun c => isActive583 c.id).map (fun c => (c.id, c.rot.map Array.toList)) := rfl
  refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
  · unfold checkRot583 checkRotRegistry
    rw [hspecs]
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · intro e he
      have hmem : (e.poolId, e.cf) ∈ filterD583 pureHeaders583 := by
        rw [← hD_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, ha, hrot⟩ := mem_filterD583_exists 0 pureHeaders583 cs hz hmem
      have hlk := lookupRawRot_of_zip583 0 pureHeaders583 cs hz j hj ha
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]; exact hrot
    · intro e he
      have hmem : (e.poolId, e.cf, e.eqR, e.eqI, e.lbl) ∈ filterC583 pureHeaders583 := by
        rw [← hC_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, ha, hrot⟩ := mem_filterC583_exists 0 pureHeaders583 cs hz hmem
      have hlk := lookupRawRot_of_zip583 0 pureHeaders583 cs hz j hj ha
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]
      simpa [checkCRot583] using hrot
  · unfold checkActiveCfgsMatch activeCfgs583 cfgs634Array
    rw [hspecs]
    simp only [Array.size_map, List.size_toArray, List.all_eq_true, List.mem_range]
    intro cid hcid_raw
    have hcid_cs : cid < cs.length := hcid_raw
    have hcid_arr : cid < cs.toArray.size := by rw [List.size_toArray]; exact hcid_cs
    have hget_arr : (cs.toArray.map fun c => if isActive583 c.id then some c else none)[cid]? =
        some (if isActive583 (cs[cid]'hcid_cs).id then some (cs[cid]'hcid_cs) else none) := by
      rw [Array.getElem?_eq_getElem (by simpa using hcid_arr), Array.getElem_map]
      rfl
    have hcid_eq : (cs[cid]'hcid_cs).id = cid := by
      simpa using checkZipAll583_cid 0 pureHeaders583 cs hz cid hcid_cs
    rw [hget_arr, hcid_eq]
    cases hact : isActive583 cid
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true]
      have hact0 : isActive583 (0 + cid) = true := by simpa using hact
      have hlk := lookupRawRot_of_zip583 0 pureHeaders583 cs hz cid hcid_cs hact0
      rw [Nat.zero_add] at hlk
      have hlen_hs : pureHeaders583.length = cs.length :=
        checkZipAll583_length_eq 0 pureHeaders583 cs hz
      have hcid_hs : cid < pureHeaders583.length := by rw [hlen_hs]; exact hcid_cs
      obtain ⟨hdr, hget_hdr, hhdr⟩ :=
        checkZipAll583_get_some 0 pureHeaders583 cs hz cid hcid_cs hact0
      rw [Nat.zero_add] at hhdr
      rcases hdr with ⟨k, pid, cf, eqR, eqI, lbl⟩
      have hflt := get_mem_filter583 pureHeaders583 cid hcid_hs hget_hdr
      simp only [checkHdrCfg583, Bool.and_eq_true, Nat.ble_eq] at hhdr
      have hpid : pid = cid := Nat.eq_of_beq_eq_true hhdr.1.1.1.1
      have hm_eq : cf.m = (cs[cid]'hcid_cs).m := Nat.eq_of_beq_eq_true hhdr.1.1.2
      have hk_le : k ≤ 1 := hhdr.1.2
      rw [hpid] at hflt
      simp only [hlk, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq]
      rcases (show k = 0 ∨ k = 1 by omega) with hk | hk
      · left
        have hmD : (cid, cf) ∈ fastTangleRegistry583.D.map (fun e => (e.poolId, e.cf)) := by
          rw [hD_map]; exact hflt.1 hk
        obtain ⟨e, he, heq⟩ := List.mem_map.1 hmD
        rcases Prod.mk.inj heq with ⟨hp, hcf⟩
        exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩
      · right
        have hmC : (cid, cf, eqR, eqI, lbl) ∈
            fastTangleRegistry583.C.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) := by
          rw [hC_map]; exact hflt.2 hk
        obtain ⟨e, he, heq⟩ := List.mem_map.1 hmC
        injection heq with hp hrest
        injection hrest with hcf _
        exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩

/-- Pure-kernel 25-link `verifyEmbPure` table for `dcSuperTopoEmb` (`cid = 633` on `d = 7`). -/
def checkDcSuperEmb25 : Bool :=
  [5, 6, 7, 8, 9].all fun l1 =>
  [5, 6, 7, 8, 9].all fun l2 =>
    verifyEmbPure 7 [5, l1, l2, 6, 7, 6, 7] activeCfgs583 (DampedB2Core.toEmbCert dcSuperTopoEmb) ==
      some [(106, 5), (103, 5), (212, 5)]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 40000000 in
theorem dcSuper_verifyEmbPure_25_ok : checkDcSuperEmb25 = true := by
  decide +kernel

theorem dcSuper_verifyEmbPure_of_bounds {l1 l2 : ℕ}
    (h1_5 : 5 ≤ l1) (h1_9 : l1 ≤ 9) (h2_5 : 5 ≤ l2) (h2_9 : l2 ≤ 9) :
    verifyEmbPure 7 [5, l1, l2, 6, 7, 6, 7] activeCfgs583 (DampedB2Core.toEmbCert dcSuperTopoEmb) =
      some [(106, 5), (103, 5), (212, 5)] := by
  have hok := dcSuper_verifyEmbPure_25_ok
  unfold checkDcSuperEmb25 at hok
  have hm1 : l1 ∈ ([5, 6, 7, 8, 9] : List ℕ) := by simp; omega
  have hm2 : l2 ∈ ([5, 6, 7, 8, 9] : List ℕ) := by simp; omega
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hok l1 hm1) l2 hm2)

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs
  VerifiedRotPure583.pureHeaders583 in
/-- For every active RSST ID `cid < 633`, `activeCfgs583[cid]? = activeCfgs633[cid]?`. -/
theorem activeCfgs583_getElem?_eq_of_active_lt_633 {cid : ℕ}
    (hlt633 : cid < 633) (hAct : isActive583 cid = true) :
    activeCfgs583[cid]? = activeCfgs633[cid]? := by
  unfold activeCfgs583 activeCfgs633 cfgs634Array
  have hrsst_sz : rsst633Configs.size = 633 := by decide +kernel
  have hlt_rsst : cid < rsst633Configs.size := by omega
  have hcs633 : cid < rsst633Configs.toList.length := by simpa using hlt_rsst
  set cs := rsst633Configs.toList ++ [dcSuper270Cfg]
  have hcs634 : cid < cs.length := by simp [cs]; omega
  have hcid_eq : (cs[cid]'hcs634).id = cid := by
    simpa using checkZipAll583_cid 0 pureHeaders583 cs rot_all583_ok cid hcs634
  have hget_eq : (cs[cid]'hcs634) = (rsst633Configs.toList[cid]'hcs633) :=
    List.getElem_append_left hcs633
  let f : ConfigSpec → Option ConfigSpec := fun c => if isActive583 c.id then some c else none
  have hszL : cid < (cs.toArray.map f).size := by simp [cs]; omega
  have hszR : cid < (rsst633Configs.map fun c => some c).size := by simpa using hlt_rsst
  have hLHS : ((rsst633Configs.toList ++ [dcSuper270Cfg]).toArray.map f)[cid]? =
      some (if isActive583 (cs[cid]'hcs634).id then some (cs[cid]'hcs634) else none) := by
    change (cs.toArray.map f)[cid]? = _
    rw [Array.getElem?_eq_getElem hszL, Array.getElem_map]
    rfl
  have hRHS : (rsst633Configs.map fun c => some c)[cid]? =
      some (some (rsst633Configs.toList[cid]'hcs633)) := by
    rw [Array.getElem?_eq_getElem hszR, Array.getElem_map]
    rfl
  change ((rsst633Configs.toList ++ [dcSuper270Cfg]).toArray.map f)[cid]? =
    (rsst633Configs.map fun c => some c)[cid]?
  rw [hLHS, hRHS, hcid_eq, hAct]
  simp [hget_eq]

theorem verifyEmbPure_activeCfgs583_of_activeCfgs633 {d : ℕ} {link : List ℕ}
    {ec : EmbCert} {reqs : List (ℕ × ℕ)}
    (hlt633 : ec.cfgId < 633) (hAct : isActive583 ec.cfgId = true)
    (h633 : verifyEmbPure d link activeCfgs633 ec = some reqs) :
    verifyEmbPure d link activeCfgs583 ec = some reqs := by
  unfold verifyEmbPure at h633 ⊢
  rw [activeCfgs583_getElem?_eq_of_active_lt_633 hlt633 hAct]
  exact h633

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs DischargingExec.activeCfgs633
  activeCfgs583 rotSpecs583 checkActiveCfgsMatch

theorem checkRot583_ok : checkRot583 = true :=
  bool_and_left verifiedRot583_checks_ok

def verifiedRot583 : VerifiedRotRegistry fastTangleRegistry583 :=
  ⟨rotSpecs583, checkRot583_ok⟩

theorem activeCfgs583_match_rot583 :
    checkActiveCfgsMatch activeCfgs583 fastTangleRegistry583 verifiedRot583.specs = true :=
  bool_and_right verifiedRot583_checks_ok

def EmbWitnessUnavoidable583 : Prop :=
  ∀ (m : ℕ) (T : SphericalMap m), Internally6 T → Internally6 T.mirror →
    (∃ (D0 : T.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.graph.degree D0.fst)
        ((List.range (T.graph.degree D0.fst)).map fun j => min (T.graph.degree (oneRing T D0 j)) 9)
        activeCfgs583 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T D0 vc = gr)) ∨
    (∃ (D0 : T.mirror.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.mirror.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.mirror.graph.degree D0.fst)
        ((List.range (T.mirror.graph.degree D0.fst)).map fun j =>
          min (T.mirror.graph.degree (oneRing T.mirror D0 j)) 9)
        activeCfgs583 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T.mirror D0 vc = gr))

theorem hasRotOcc583_of_embWitness {m : ℕ} {T : SphericalMap m}
    (hI6 : Internally6 T) (hI6M : Internally6 T.mirror)
    (hU : EmbWitnessUnavoidable583) :
    verifiedRot583.HasRotOcc T := by
  rcases hU m T hI6 hI6M with
    ⟨D0, ec, reqs, hd100, hemb, hreqs⟩ | ⟨D0, ec, reqs, hd100, hemb, hreqs⟩
  · exact hasRotOcc_of_verifyEmbPure verifiedRot583 activeCfgs583_match_rot583
      hI6 D0 hd100 hemb hreqs
  · exact hasRotOcc_of_mirror verifiedRot583
      (hasRotOcc_of_verifyEmbPure verifiedRot583 activeCfgs583_match_rot583
        hI6M D0 hd100 hemb hreqs)

theorem four_color_spherical_of_embWitness583
    (hU : EmbWitnessUnavoidable583) {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  verifiedRot583.four_color_of_rot_unavoidable
    (fun _ _ hI6 hI6M => hasRotOcc583_of_embWitness hI6 hI6M hU) M

theorem four_color_planeMap_of_embWitness583
    (hU : EmbWitnessUnavoidable583) {n : ℕ} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  four_color_spherical_of_embWitness583 hU (SphericalMap.ofPlaneMap M)

end VerifiedRot583
