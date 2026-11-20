import VerifiedRotPure633
import K3SynthDict79
import EmbWitnessToRotOcc

/-!
# VerifiedRot633: Pure-Kernel Rotation Registry & Forward Induction Gate for All 633 Configurations

Connects:
- **Workstream A**: `fastTangleRegistry633` (`249 D + 0 C + 333 CF + 51 CM = 633` RSST
  configurations, with all `79` prime tangle tables synthesized from `SingleRuleK3.K3Prog.seedK3`
  in `K3SynthDict79`),
- **Polymorphic Glue**: `VerifiedRotRegistry fastTangleRegistry633` (`checkRotRegistry = true`),
  verified 100% inside Lean 4's pure C++ kernel (`VerifiedRotPure633`, zero `native_decide`),
- **Workstream C**: `EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure` + `hasRotOcc_of_mirror`,
- **Forward Induction**: `four_color_of_smaller_gate` + `ClaimGlue.internally6_or_colorable`
  + `VerifiedRotRegistry.colorable_of_hasRotOcc` (zero `MinimalCounterexample` or `by_contra`),
- **PlaneMap Lift**: `SimpleGraph.SphericalMap.ofPlaneMap`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace VerifiedRot633

open SimpleGraph SimpleGraph.SphericalMap
open SimpleGraph.SphericalMap.ClaimGlue (Internally6)
open Window2BallRigidity EmbWitnessPure EmbWitnessToRotOcc DischargingExec
open FastTangleData633 FastTangleBridge FastTangleRegistry633 VerifiedRotPure633
open DCheck DCheck.R2 TangleEngine

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp_all

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  VerifiedRotPure633.pureHdrs_0 VerifiedRotPure633.pureHdrs_1
  VerifiedRotPure633.pureHdrs_2 VerifiedRotPure633.pureHdrs_3

private theorem checkZipAll_append :
    ∀ (idx : Nat) (h1 h2 : List PureHdr) (c1 c2 : List ConfigSpec),
      checkZipAll idx h1 c1 = true →
      checkZipAll (idx + h1.length) h2 c2 = true →
      checkZipAll idx (h1 ++ h2) (c1 ++ c2) = true
  | _, [], _, [], _, _, h_2 => by simpa using h_2
  | _, [], _, _ :: _, _, h_1, _ => nomatch h_1
  | _, _ :: _, _, [], _, h_1, _ => nomatch h_1
  | idx, h :: hs, h2, c :: cs, c2, h_1, h_2 => by
      simp only [List.cons_append, checkZipAll, Bool.and_eq_true] at h_1 ⊢
      have heq : idx + (h :: hs).length = idx + 1 + hs.length := by
        simp [Nat.add_right_comm, Nat.add_assoc]
      rw [heq] at h_2
      exact ⟨h_1.1, checkZipAll_append (idx + 1) hs h2 cs c2 h_1.2 h_2⟩

private theorem rot_all633_ok :
    checkZipAll 0 pureHeaders633 rsst633Configs.toList = true := by
  unfold pureHeaders633
  have hl0 := pureHdrs_0_len
  have hl1 := pureHdrs_1_len
  have hl2 := pureHdrs_2_len
  set L := rsst633Configs.toList
  have h01 : checkZipAll 0 (pureHdrs_0 ++ pureHdrs_1) (L.take 160 ++ (L.drop 160).take 160) = true := by
    refine checkZipAll_append 0 pureHdrs_0 pureHdrs_1 _ _ rot_chunk0_ok ?_
    simpa [hl0] using rot_chunk1_ok
  have hL320 : L.take 160 ++ (L.drop 160).take 160 = L.take 320 := by
    simpa using (List.take_add (l := L) (i := 160) (j := 160)).symm
  rw [hL320] at h01
  have h012 : checkZipAll 0 (pureHdrs_0 ++ pureHdrs_1 ++ pureHdrs_2)
      (L.take 320 ++ (L.drop 320).take 160) = true := by
    refine checkZipAll_append 0 (pureHdrs_0 ++ pureHdrs_1) pureHdrs_2 _ _ h01 ?_
    simpa [hl0, hl1] using rot_chunk2_ok
  have hL480 : L.take 320 ++ (L.drop 320).take 160 = L.take 480 := by
    simpa using (List.take_add (l := L) (i := 320) (j := 160)).symm
  rw [hL480] at h012
  have h0123 : checkZipAll 0 (pureHdrs_0 ++ pureHdrs_1 ++ pureHdrs_2 ++ pureHdrs_3)
      (L.take 480 ++ L.drop 480) = true := by
    refine checkZipAll_append 0 (pureHdrs_0 ++ pureHdrs_1 ++ pureHdrs_2) pureHdrs_3 _ _ h012 ?_
    simpa [hl0, hl1, hl2] using rot_chunk3_ok
  rwa [List.take_append_drop] at h0123

private theorem lookupRawRot_of_zip :
    ∀ (idx : Nat) (hs : List PureHdr) (cs : List ConfigSpec),
      checkZipAll idx hs cs = true →
      ∀ (j : Nat) (hj : j < cs.length),
        lookupRawRot (cs.map fun c => (c.id, c.rot.map Array.toList)) (idx + j) =
          some ((cs[j]'hj).rot.map Array.toList)
  | _, _, [], _, _, hj => nomatch hj
  | _, [], _ :: _, hz, _, _ => nomatch hz
  | idx, h :: hs, c :: cs, hz, j, hj => by
      simp only [checkZipAll, Bool.and_eq_true] at hz
      rcases h with ⟨k, pid, cf, eqR, eqI, lbl⟩
      have hcid : c.id = idx := by
        have h1 := hz.1
        simp only [checkHdrCfg, Bool.and_eq_true] at h1
        exact Nat.eq_of_beq_eq_true h1.1.1.1.2
      unfold lookupRawRot
      cases j with
      | zero =>
          simp [hcid]
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have hne : (c.id == idx + (j' + 1)) = false := by
            rw [hcid]; apply beq_false_of_ne; omega
          simp only [List.map_cons, List.find?_cons, hne]
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq]
          exact lookupRawRot_of_zip (idx + 1) hs cs hz.2 j' hj'

private theorem checkZipAll_length_eq :
    ∀ (idx : Nat) (hs : List PureHdr) (cs : List ConfigSpec),
      checkZipAll idx hs cs = true → hs.length = cs.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, hz => nomatch hz
  | _, _ :: _, [], hz => nomatch hz
  | idx, _ :: hs, _ :: cs, hz => by
      simp only [checkZipAll, Bool.and_eq_true] at hz
      exact congrArg Nat.succ (checkZipAll_length_eq (idx + 1) hs cs hz.2)

private theorem checkZipAll_get :
    ∀ (idx : Nat) (hs : List PureHdr) (cs : List ConfigSpec) (hz : checkZipAll idx hs cs = true)
      (j : Nat) (hj : j < cs.length),
      checkHdrCfg (idx + j)
        (hs[j]'(by rw [checkZipAll_length_eq idx hs cs hz]; exact hj)) (cs[j]'hj) = true
  | _, _, [], _, _, hj => nomatch hj
  | _, [], _ :: _, hz, _, _ => nomatch hz
  | idx, h :: hs, c :: cs, hz, j, hj => by
      simp only [checkZipAll, Bool.and_eq_true] at hz
      cases j with
      | zero => simpa using hz.1
      | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          rw [heq]
          exact checkZipAll_get (idx + 1) hs cs hz.2 j' hj'

private theorem mem_filterD_exists :
    ∀ (idx : Nat) (hs : List PureHdr) (cs : List ConfigSpec) (_hz : checkZipAll idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf},
      (pid, cf) ∈ filterD hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧
        rotFullOK (Conf.of18 cf) (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _ => nomatch hz
  | idx, (k, p0, cf0, eqR, eqI, lbl) :: hs, c :: cs, hz, pid, cf, hm => by
      simp only [checkZipAll, Bool.and_eq_true] at hz
      unfold filterD at hm
      by_cases hk : Nat.beq k 0 = true
      · rw [ite_eq_left hk] at hm
        rcases List.mem_cons.1 hm with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hk0 : k = 0 := Nat.eq_of_beq_eq_true hk
          subst hk0
          have h1 := hz.1
          simp only [checkHdrCfg, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, hrot⟩ := mem_filterD_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_⟩
          simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, hrot⟩ := mem_filterD_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_⟩
        simpa using hrot

private theorem mem_filterCF_exists :
    ∀ (idx : Nat) (hs : List PureHdr) (cs : List ConfigSpec) (_hz : checkZipAll idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf},
      (pid, cf) ∈ filterCF hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧
        rotFullOK (Conf.of18 cf) (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _ => nomatch hz
  | idx, (k, p0, cf0, eqR, eqI, lbl) :: hs, c :: cs, hz, pid, cf, hm => by
      simp only [checkZipAll, Bool.and_eq_true] at hz
      unfold filterCF at hm
      by_cases hk : Nat.beq k 1 = true
      · rw [ite_eq_left hk] at hm
        rcases List.mem_cons.1 hm with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hk1 : k = 1 := Nat.eq_of_beq_eq_true hk
          subst hk1
          have h1 := hz.1
          simp only [checkHdrCfg, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, hrot⟩ := mem_filterCF_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_⟩
          simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, hrot⟩ := mem_filterCF_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_⟩
        simpa using hrot

private theorem mem_filterCM_exists :
    ∀ (idx : Nat) (hs : List PureHdr) (cs : List ConfigSpec) (_hz : checkZipAll idx hs cs = true)
      {pid : Nat} {cf : DCheck18.Conf} {eqR eqI : List (Nat × Nat)} {lbl : List Nat},
      (pid, cf, eqR, eqI, lbl) ∈ filterCM hs →
      ∃ (j : Nat) (hj : j < cs.length), pid = idx + j ∧
        checkCMRot (Conf.of18 cf) eqR eqI lbl
          (rotOfRaw cf.m ((cs[j]'hj).rot.map Array.toList)) = true
  | _, [], _, _, _, _, _, _, _, hm => nomatch hm
  | _, _ :: _, [], hz, _, _, _, _, _, _ => nomatch hz
  | idx, (k, p0, cf0, eqR0, eqI0, lbl0) :: hs, c :: cs, hz, pid, cf, eqR, eqI, lbl, hm => by
      simp only [checkZipAll, Bool.and_eq_true] at hz
      unfold filterCM at hm
      by_cases hk : Nat.beq k 2 = true
      · rw [ite_eq_left hk] at hm
        rcases List.mem_cons.1 hm with heq | htl
        · injection heq with hp hrest
          injection hrest with hcf hrest2
          injection hrest2 with hr hrest3
          injection hrest3 with hi hlbl
          subst hp; subst hcf; subst hr; subst hi; subst hlbl
          have hk2 : k = 2 := Nat.eq_of_beq_eq_true hk
          subst hk2
          have h1 := hz.1
          simp only [checkHdrCfg, Bool.and_eq_true] at h1
          have hp0 := Nat.eq_of_beq_eq_true h1.1.1.1.1
          refine ⟨0, by simp, by omega, ?_⟩
          simpa using h1.2
        · obtain ⟨j', hj', hp, hrot⟩ := mem_filterCM_exists (idx + 1) hs cs hz.2 htl
          refine ⟨j' + 1, by simp; omega, by omega, ?_⟩
          simpa using hrot
      · rw [ite_eq_right hk] at hm
        obtain ⟨j', hj', hp, hrot⟩ := mem_filterCM_exists (idx + 1) hs cs hz.2 hm
        refine ⟨j' + 1, by simp; omega, by omega, ?_⟩
        simpa using hrot

private theorem get_mem_filter :
    ∀ (hs : List PureHdr) (j : Nat) (hj : j < hs.length),
      match hs[j]'hj with
      | (k, pid, cf, eqR, eqI, lbl) =>
          (k = 0 → (pid, cf) ∈ filterD hs) ∧
          (k = 1 → (pid, cf) ∈ filterCF hs) ∧
          (k = 2 → (pid, cf, eqR, eqI, lbl) ∈ filterCM hs)
  | [], _, hj => nomatch hj
  | (k, pid, cf, eqR, eqI, lbl) :: hs, 0, _ => by
      simp only [List.getElem_cons_zero]
      refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩ <;>
        (subst hk; simp [filterD, filterCF, filterCM])
  | (k0, p0, cf0, r0, i0, l0) :: hs, j + 1, hj => by
      have hj' : j < hs.length := by simp at hj; omega
      simp only [List.getElem_cons_succ]
      have ih := get_mem_filter hs j hj'
      rcases hget : hs[j]'hj' with ⟨k, pid, cf, eqR, eqI, lbl⟩
      rw [hget] at ih
      dsimp only at ih ⊢
      refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
      · unfold filterD
        by_cases hb : Nat.beq k0 0 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.1 hk)
        · rw [ite_eq_right hb]; exact ih.1 hk
      · unfold filterCF
        by_cases hb : Nat.beq k0 1 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.2.1 hk)
        · rw [ite_eq_right hb]; exact ih.2.1 hk
      · unfold filterCM
        by_cases hb : Nat.beq k0 2 = true
        · rw [ite_eq_left hb]; exact List.mem_cons_of_mem _ (ih.2.2 hk)
        · rw [ite_eq_right hb]; exact ih.2.2 hk

/-- Verified rotation specifications (`rotFullOK`, `coherB`, `foldSafeX`, `chordOrCycB`)
for all `633` entries of `fastTangleRegistry633`. -/
def checkRot633 : Bool :=
  checkRotRegistry fastTangleRegistry633 rotSpecs633

private theorem reg_C_eq : fastTangleRegistry633.C = [] := rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs
  FastTangleRegistry633.fastTangleRegistry633
  VerifiedRotPure633.pureHeaders633 in
theorem verifiedRot633_checks_ok :
    (checkRot633 &&
      checkActiveCfgsMatch activeCfgs633 fastTangleRegistry633 rotSpecs633) = true := by
  have hz := rot_all633_ok
  have hC := reg_C_eq
  have hD_map := reg_D_eq
  have hCF_map := reg_CF_eq
  have hCM_map := reg_CM_eq
  have hspecs : rotSpecs633 = rsst633Configs.toList.map (fun c => (c.id, c.rot.map Array.toList)) := by
    unfold rotSpecs633; rfl
  set cs := rsst633Configs.toList
  refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
  · unfold checkRot633 checkRotRegistry
    rw [hC, hspecs]
    simp only [List.isEmpty_nil, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      have hmem : (e.poolId, e.cf) ∈ filterD pureHeaders633 := by
        rw [← hD_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, hrot⟩ := mem_filterD_exists 0 pureHeaders633 cs hz hmem
      have hlk := lookupRawRot_of_zip 0 pureHeaders633 cs hz j hj
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]; exact hrot
    · intro e he
      have hmem : (e.poolId, e.cf) ∈ filterCF pureHeaders633 := by
        rw [← hCF_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, hrot⟩ := mem_filterCF_exists 0 pureHeaders633 cs hz hmem
      have hlk := lookupRawRot_of_zip 0 pureHeaders633 cs hz j hj
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]; exact hrot
    · intro e he
      have hmem : (e.poolId, e.cf, e.eqR, e.eqI, e.lbl) ∈ filterCM pureHeaders633 := by
        rw [← hCM_map]; exact List.mem_map_of_mem he
      obtain ⟨j, hj, hp, hrot⟩ := mem_filterCM_exists 0 pureHeaders633 cs hz hmem
      have hlk := lookupRawRot_of_zip 0 pureHeaders633 cs hz j hj
      rw [Nat.zero_add] at hp hlk
      rw [hp, hlk]
      simpa [checkCMRot] using hrot
  · unfold checkActiveCfgsMatch activeCfgs633
    rw [hspecs]
    simp only [Array.size_map, List.all_eq_true, List.mem_range]
    intro cid hcid
    have hcid_cs : cid < cs.length := by simpa [cs] using hcid
    have hget_arr : (rsst633Configs.map some)[cid]? = some (some (cs[cid]'hcid_cs)) := by
      rw [Array.getElem?_eq_getElem (by simpa using hcid), Array.getElem_map]
      rfl
    rw [hget_arr]
    dsimp only
    have hlk := lookupRawRot_of_zip 0 pureHeaders633 cs hz cid hcid_cs
    rw [Nat.zero_add] at hlk
    have hlen_hs : pureHeaders633.length = cs.length := checkZipAll_length_eq 0 pureHeaders633 cs hz
    have hcid_hs : cid < pureHeaders633.length := by omega
    have hhdr := checkZipAll_get 0 pureHeaders633 cs hz cid hcid_cs
    rw [Nat.zero_add] at hhdr
    have hflt := get_mem_filter pureHeaders633 cid hcid_hs
    rcases hh : pureHeaders633[cid]'hcid_hs with ⟨k, pid, cf, eqR, eqI, lbl⟩
    rw [hh] at hhdr hflt
    dsimp only at hflt
    simp only [checkHdrCfg, Bool.and_eq_true, Nat.ble_eq] at hhdr
    have hpid : pid = cid := Nat.eq_of_beq_eq_true hhdr.1.1.1.1
    have hm_eq : cf.m = (cs[cid]'hcid_cs).m := Nat.eq_of_beq_eq_true hhdr.1.1.2
    have hk_le : k ≤ 2 := hhdr.1.2
    rw [hpid] at hflt
    simp only [hlk, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with hk | hk | hk
    · left; left
      have hmD : (cid, cf) ∈ fastTangleRegistry633.D.map (fun e => (e.poolId, e.cf)) := by
        rw [hD_map]; exact hflt.1 hk
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmD
      rcases Prod.mk.inj heq with ⟨hp, hcf⟩
      exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩
    · left; right
      have hmCF : (cid, cf) ∈ fastTangleRegistry633.CF.map (fun e => (e.poolId, e.cf)) := by
        rw [hCF_map]; exact hflt.2.1 hk
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmCF
      rcases Prod.mk.inj heq with ⟨hp, hcf⟩
      exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩
    · right
      have hmCM : (cid, cf, eqR, eqI, lbl) ∈
          fastTangleRegistry633.CM.map (fun e => (e.poolId, e.cf, e.eqR, e.eqI, e.lbl)) := by
        rw [hCM_map]; exact hflt.2.2 hk
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmCM
      injection heq with hp hrest
      injection hrest with hcf _
      exact ⟨e, he, hp, by rw [hcf, hm_eq]⟩

set_option allowUnsafeReducibility true in
attribute [local irreducible]
  DischargingExec.rsst633Configs DischargingExec.activeCfgs633
  SimpleGraph.SphericalMap.rotSpecs633 checkActiveCfgsMatch

theorem checkRot633_ok : checkRot633 = true :=
  bool_and_left verifiedRot633_checks_ok

def verifiedRot633 : VerifiedRotRegistry fastTangleRegistry633 :=
  ⟨rotSpecs633, checkRot633_ok⟩

/-- Every active configuration in `activeCfgs633` matches `rotSpecs633` and `fastTangleRegistry633`. -/
theorem activeCfgs633_match_rot633 :
    checkActiveCfgsMatch activeCfgs633 fastTangleRegistry633 verifiedRot633.specs = true :=
  bool_and_right verifiedRot633_checks_ok

/-- Pure 2-ball embedding unavoidability predicate for `activeCfgs633`:
every `SphericalMap T` with `Internally6 T` and `Internally6 T.mirror` admits (on `T' = T` or
`T' = T.mirror`) a center dart `D0` of degree `≤ 100` and a certificate `ec` accepted by
`verifyEmbPure` whose degree requirements `reqs` hold on `T'` via `b2VarDeg`. -/
def EmbWitnessUnavoidable633 : Prop :=
  ∀ (m : ℕ) (T : SphericalMap m), Internally6 T → Internally6 T.mirror →
    (∃ (D0 : T.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.graph.degree D0.fst)
        ((List.range (T.graph.degree D0.fst)).map fun j => min (T.graph.degree (oneRing T D0 j)) 9)
        activeCfgs633 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T D0 vc = gr)) ∨
    (∃ (D0 : T.mirror.Dart) (ec : EmbCert) (reqs : List (ℕ × ℕ)),
      T.mirror.graph.degree D0.fst ≤ 100 ∧
      verifyEmbPure (T.mirror.graph.degree D0.fst)
        ((List.range (T.mirror.graph.degree D0.fst)).map fun j =>
          min (T.mirror.graph.degree (oneRing T.mirror D0 j)) 9)
        activeCfgs633 ec = some reqs ∧
      (∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T.mirror D0 vc = gr))

theorem hasRotOcc633_of_embWitness {m : ℕ} {T : SphericalMap m}
    (hI6 : Internally6 T) (hI6M : Internally6 T.mirror)
    (hU : EmbWitnessUnavoidable633) :
    verifiedRot633.HasRotOcc T := by
  rcases hU m T hI6 hI6M with
    ⟨D0, ec, reqs, hd100, hemb, hreqs⟩ | ⟨D0, ec, reqs, hd100, hemb, hreqs⟩
  · exact hasRotOcc_of_verifyEmbPure verifiedRot633 activeCfgs633_match_rot633
      hI6 D0 hd100 hemb hreqs
  · exact hasRotOcc_of_mirror verifiedRot633
      (hasRotOcc_of_verifyEmbPure verifiedRot633 activeCfgs633_match_rot633
        hI6M D0 hd100 hemb hreqs)

theorem four_color_spherical_of_embWitness633
    (hU : EmbWitnessUnavoidable633) {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  verifiedRot633.four_color_of_rot_unavoidable
    (fun _ _ hI6 hI6M => hasRotOcc633_of_embWitness hI6 hI6M hU) M

theorem four_color_planeMap_of_embWitness633
    (hU : EmbWitnessUnavoidable633) {n : ℕ} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  four_color_spherical_of_embWitness633 hU (SphericalMap.ofPlaneMap M)

end VerifiedRot633
