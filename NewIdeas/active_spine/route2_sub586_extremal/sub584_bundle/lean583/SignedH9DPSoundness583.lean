import Window2BallRigidity
import SphericalKirchhoffKarp
import EmbWitnessB2Geometry
import DischargingWalkEval
import DampedB2Soundness
import VerifiedRot583
import SignedH9CoreSoundness583
import SignedH9CoreSoundness586

/-!
# SignedH9DPSoundness586: Complete End-to-End Soundness of the `586`-Config / `281`-Rule Proof

Connects the pure-kernel (`by decide +kernel`, `0 native_decide`, `0 sorry`) signed Circular FST DP
certificates (`SignedH9DP586.checkDegSignedDP`) over `rules281` (`144` schemas / `281` oriented
rules at `SCALE = 20`, weights in `{-2, -1, +1, +2, +4}`) to `SimpleGraph.SphericalMap` and
`VerifiedRot586`:
1. Skew-symmetric Kirchhoff conservation (`φ_281_skew`, `outTransfer281_mirror`, `dartNet_φ281_mirror`)
   producing a dihedral-canonical positive-charge anchor dart `(T', D0)` (`exists_canon_pos_dart_281`).
2. Universal signed 5-gram Karp tail elimination (`deg_le_14_of_pos_281`) proving `5 ≤ deg ≤ 14`
   for ALL positive-charge vertices (eliminating ALL `d ≥ 15` analytically via `cp5Nat281 ≤ 12`).
3. Exact 2-ball walk transfer identity (`dartNet281_eq_buildUbGen`) bridging `φ_281` directly to
   `SignedH9DP586.signedH9_extract`.
4. Dihedral immersion rigidity (`embPure_active586_of_evalCondIvDihV`) guaranteeing that EVERY
   discharged vertex emits an embedding `ec` whose config lies strictly in the `586` active subset
   (`Route1Proto586.isActive586 ec.cfgId = true`) and passes `VerifiedRot586`'s `verifyEmbPure`
   against `VerifiedRot586.activeCfgs586` (`47` dropped slots explicitly `none`).
5. End-to-end Four-Color Theorem (`four_color_spherical_of_signed586_dp` &
   `four_color_planeMap_of_signed586_dp`) standing strictly on `VerifiedRot586` (`227 D + 359 C = 586`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace SimpleGraph.SphericalMap

open scoped BigOperators
open Finset Window2BallRigidity DischargingExec DischargingPure EmbWitnessPure
open Route1Proto586 SignedH9DP586 Route2Sub583

/-! ## 1. `rules281` Transfer, Skew-Symmetry, Mirror Invariance & Canonical Positive Dart -/

noncomputable def outTransfer281 {m : ℕ} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransferList T e rules281.toList

noncomputable def φ_281 {m : ℕ} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransfer281 T e.symm - outTransfer281 T e

theorem φ_281_skew {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    φ_281 T e.symm + φ_281 T e = 0 := by
  unfold φ_281
  rw [Dart.symm_symm]
  omega

private theorem array_getD_toList_281 {α : Type*} (arr : Array α) (i : ℕ) (dflt : α) :
    arr.toList.getD i dflt = arr.getD i dflt := by
  by_cases hi : i < arr.size <;> simp [Array.getD, List.getD, hi]

private theorem outTransferList_eq_sum_fin_281 {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    ∀ (ps : List Part3B),
      outTransferList T e ps = ∑ i : Fin ps.length, ruleTerm T e (ps.getD i.val default)
  | [] => by simp [outTransferList]
  | p :: rest => by
    rw [outTransferList, outTransferList_eq_sum_fin_281 T e rest]
    symm
    change ∑ i : Fin (rest.length + 1), ruleTerm T e ((p :: rest).getD i.val default) = _
    rw [Fin.sum_univ_succ]
    rfl

private theorem outTransferList_arr_eq_finSum_281 {m : ℕ} (T : SphericalMap m) (e : T.Dart)
    (arr : Array Part3B) (hszArr : arr.size = 281) :
    outTransferList T e arr.toList = ∑ i : Fin 281, ruleTerm T e (arr.getD i.val default) := by
  have hsz : arr.toList.length = 281 := by rw [Array.length_toList]; exact hszArr
  rw [outTransferList_eq_sum_fin_281 T e arr.toList]
  refine Fintype.sum_equiv (finCongr hsz) _ _ (fun i => ?_)
  exact congrArg (ruleTerm T e) (array_getD_toList_281 arr i.val default)

theorem outTransfer281_eq_finSum {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    outTransfer281 T e = ∑ i : Fin 281, ruleTerm T e (rules281.getD i.val default) :=
  outTransferList_arr_eq_finSum_281 T e rules281 rules281_size_ok

private theorem finSum_ruleTerm_mirror_281 {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart)
    (arr : Array Part3B) (perm : Array ℕ)
    (hinvSpec : ∀ x < 281,
      (perm.getD x 999 < 281 ∧ perm.getD (perm.getD x 999) 999 = x) ∧
      mirrorPart3B (arr.getD x default) = arr.getD (perm.getD x 999) default)
    (hvalSpec : ∀ x < 281, validRulePure (arr.getD x default) = true) :
    (∑ j : Fin 281, ruleTerm T.mirror (toMirrorDart T e) (arr.getD j.val default)) =
      ∑ i : Fin 281, ruleTerm T e (arr.getD i.val default) := by
  let σ : Fin 281 ≃ Fin 281 :=
    { toFun := fun i => ⟨perm.getD i.val 999, (hinvSpec i.val i.isLt).1.1⟩
      invFun := fun i => ⟨perm.getD i.val 999, (hinvSpec i.val i.isLt).1.1⟩
      left_inv := fun i => Fin.ext (hinvSpec i.val i.isLt).1.2
      right_inv := fun i => Fin.ext (hinvSpec i.val i.isLt).1.2 }
  rw [← Fintype.sum_equiv σ _
      (fun j => ruleTerm T.mirror (toMirrorDart T e) (arr.getD j.val default))
      (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro i _
  have hmirrEq : mirrorPart3B (arr.getD i.val default) =
      arr.getD (σ i).val default := (hinvSpec i.val i.isLt).2
  have hpv : validRulePure (arr.getD i.val default) = true := hvalSpec i.val i.isLt
  unfold ruleTerm
  rw [← hmirrEq, ruleFiresAtDart_mirror htri hmin e hpv]
  rfl

theorem outTransfer281_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    outTransfer281 T.mirror (toMirrorDart T e) = outTransfer281 T e := by
  rw [outTransfer281_eq_finSum, outTransfer281_eq_finSum]
  have hinv := mirrorPerm281_ok
  unfold checkMirrorInv281 at hinv
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hinv
  have hval := rules281_valid_ok
  unfold checkRulesValid281 at hval
  rw [Bool.and_eq_true, List.all_eq_true] at hval
  have hinvSpec : ∀ x < 281,
      (mirrorPerm281.getD x 999 < 281 ∧ mirrorPerm281.getD (mirrorPerm281.getD x 999) 999 = x) ∧
      mirrorPart3B (rules281.getD x default) = rules281.getD (mirrorPerm281.getD x 999) default := by
    intro x hx
    have h := hinv.2 x (List.mem_range.mpr hx)
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_iff_eq] at h
    exact h
  have hvalSpec : ∀ x < 281, validRulePure (rules281.getD x default) = true :=
    fun x hx => hval.2 x (List.mem_range.mpr hx)
  exact finSum_ruleTerm_mirror_281 htri hmin e rules281 mirrorPerm281 hinvSpec hvalSpec

theorem φ_281_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    φ_281 T.mirror (toMirrorDart T e) = φ_281 T e := by
  unfold φ_281
  have hsymm : (toMirrorDart T e).symm = toMirrorDart T e.symm := rfl
  rw [hsymm, outTransfer281_mirror htri hmin e.symm, outTransfer281_mirror htri hmin e]

theorem dartNet_φ281_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (v : Fin m) :
    dartNet T.mirror (φ_281 T.mirror) v = dartNet T (φ_281 T) v := by
  classical
  change (∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v),
            φ_281 T.mirror (toMirrorDart T d)) =
    ∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v), φ_281 T d
  exact Finset.sum_congr rfl (fun d _ => φ_281_mirror htri hmin d)

private theorem list_map_range_getD_586 {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  have hi' : i < ((List.range n).map f).length := by simp [hi]
  simp only [List.getD, List.getElem?_eq_getElem hi', List.getElem_map, List.getElem_range,
    Option.getD_some]

/-- **Dihedral-Canonical Positive-Charge Vertex & Anchor Dart for `rules281` (`SCALE = 20`)**. -/
theorem exists_canon_pos_dart_281 {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        isCanonLinkPure (linkListOf T' D0) = true ∧
        0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_281 T') D0.fst := by
  classical
  obtain ⟨v0, hv0⟩ := spherical_kirchhoff_exists_pos_discharged_vertex T hInt6 20
    (by decide) (φ_281 T) (φ_281_skew T)
  set d := T.graph.degree v0
  have hd5 : 5 ≤ d := hInt6.minDeg v0
  obtain ⟨w0, hw0⟩ := (T.graph.degree_pos_iff_exists_adj v0).mp (by omega)
  let e0 : T.Dart := ⟨(v0, w0), hw0⟩
  have he0_fst : e0.fst = v0 := rfl
  let cands : List (Bool × ℕ) :=
    (List.range d).map (false, ·) ++ (List.range d).map (true, ·)
  have hcands_ne : cands ≠ [] := by simp [cands]; omega
  let evalCand : Bool × ℕ → List ℕ := fun (isM, r) =>
    if isM then linkListOf T.mirror (toMirrorDart T ((⇑T.rotation.next)^[r] e0))
    else linkListOf T ((⇑T.rotation.next)^[r] e0)
  have hCandFalse : ∀ r i, i < d →
      (evalCand (false, r)).getD i 0 = clampedDeg T (oneRing T e0 ((i + r) % d)) := by
    intro r i hi
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    have hdeg : T.graph.degree er.fst = d := by rw [hfst]
    change (linkListOf T er).getD i 0 = _
    unfold linkListOf
    rw [hdeg, list_map_range_getD_586 _ hi, oneRing_iter_dart, ← oneRing_mod T e0 (i + r), he0_fst]
  have hCandTrue : ∀ r i, i < d →
      (evalCand (true, r)).getD i 0 = clampedDeg T (oneRing T e0 ((r + d - i % d) % d)) := by
    intro r i hi
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    have hdeg : T.mirror.graph.degree (toMirrorDart T er).fst = d := by
      change T.graph.degree er.fst = d; rw [hfst]
    change (linkListOf T.mirror (toMirrorDart T er)).getD i 0 = _
    unfold linkListOf
    rw [hdeg, list_map_range_getD_586 _ hi]
    have hcl : ∀ v, clampedDeg T.mirror v = clampedDeg T v := fun _ => rfl
    rw [hcl, oneRing_mirror, show T.graph.degree er.fst = d by rw [hfst],
        oneRing_iter_dart, ← oneRing_mod T e0, he0_fst]
    congr 2
    rw [Nat.mod_eq_of_lt hi]
    by_cases hi0 : i = 0
    · subst hi0; simp [d]
    · rw [Nat.mod_eq_of_lt (show d - i < d by omega)]
      have : d - i + r = r + d - i := by omega
      rw [this]
  have hCandLen : ∀ p, (evalCand p).length = d := by
    rintro ⟨isM, r⟩
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    cases isM
    · change (linkListOf T er).length = d
      unfold linkListOf; rw [hfst]; simp [d]
    · change (linkListOf T.mirror (toMirrorDart T er)).length = d
      unfold linkListOf
      change ((List.range (T.graph.degree er.fst)).map _).length = d
      rw [hfst]; simp [d]
  obtain ⟨⟨bStar, rStar⟩, hmemStar, hminStar⟩ := exists_min_by_cmpLex evalCand cands hcands_ne
  have hrStar : rStar < d := by
    simp [cands] at hmemStar
    rcases hmemStar with h | h <;> exact h.1
  have hCanon : isCanonLinkPure (evalCand (bStar, rStar)) = true := by
    unfold isCanonLinkPure
    dsimp only
    rw [hCandLen (bStar, rStar)]
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
    intro s hs
    cases bStar with
    | false =>
      let pRot : Bool × ℕ := (false, (rStar + s) % d)
      let pRev : Bool × ℕ := (true, (rStar + s) % d)
      have hpRot : pRot ∈ cands := by simp [cands, pRot, Nat.mod_lt _ (by omega : 0 < d)]
      have hpRev : pRev ∈ cands := by simp [cands, pRev, Nat.mod_lt _ (by omega : 0 < d)]
      have eRot : ((List.range d).map fun i => (evalCand (false, rStar)).getD ((i + s) % d) 0) =
          evalCand pRot := by
        apply List.ext_getElem (by simp [hCandLen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have his : (i + s) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandFalse rStar _ his]
        have h2 := hCandFalse ((rStar + s) % d) i (by simpa using hi1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have eRev : ((List.range d).map fun i => (evalCand (false, rStar)).getD ((s + d - i % d) % d) 0) =
          evalCand pRev := by
        apply List.ext_getElem (by simp [hCandLen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have hidx : (s + d - i % d) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandFalse rStar _ hidx]
        have h2 := hCandTrue ((rStar + s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        rw [Nat.mod_eq_of_lt hi_lt]
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [show (rStar + s) % d + d - i = (rStar + s) % d + (d - i) by omega,
                        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [eRot, eRev]
      exact ⟨hminStar pRot hpRot, hminStar pRev hpRev⟩
    | true =>
      let pRot : Bool × ℕ := (true, (rStar + d - s) % d)
      let pRev : Bool × ℕ := (false, (rStar + d - s) % d)
      have hpRot : pRot ∈ cands := by simp [cands, pRot, Nat.mod_lt _ (by omega : 0 < d)]
      have hpRev : pRev ∈ cands := by simp [cands, pRev, Nat.mod_lt _ (by omega : 0 < d)]
      have eRot : ((List.range d).map fun i => (evalCand (true, rStar)).getD ((i + s) % d) 0) =
          evalCand pRot := by
        apply List.ext_getElem (by simp [hCandLen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have his : (i + s) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandTrue rStar _ his]
        have h2 := hCandTrue ((rStar + d - s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        rw [Nat.mod_eq_of_lt his, Nat.mod_eq_of_lt hi_lt]
        have h1 : (rStar + d - (i + s) % d) % d = (rStar + 2 * d - (i + s)) % d := by
          by_cases hlt : i + s < d
          · rw [Nat.mod_eq_of_lt hlt, show rStar + 2 * d - (i + s) = (rStar + d - (i + s)) + d by omega,
                Nat.add_mod_right]
          · have hlt2 : i + s - d < d := by omega
            have hmod : (i + s) % d = i + s - d := by
              have his_eq : i + s = (i + s - d) + d := by omega
              conv_lhs => rw [his_eq]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod, show rStar + d - (i + s - d) = rStar + 2 * d - (i + s) by omega]
        rw [h1]
        conv_rhs => rw [show (rStar + d - s) % d + d - i = (rStar + d - s) % d + (d - i) by omega,
                        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have eRev : ((List.range d).map fun i => (evalCand (true, rStar)).getD ((s + d - i % d) % d) 0) =
          evalCand pRev := by
        apply List.ext_getElem (by simp [hCandLen])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have hidx : (s + d - i % d) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandTrue rStar _ hidx]
        have h2 := hCandFalse ((rStar + d - s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        rw [Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt hi_lt]
        have h1 : (rStar + d - (s + d - i) % d) % d = (i + (rStar + d - s)) % d := by
          by_cases hlt : s + d - i < d
          · rw [Nat.mod_eq_of_lt hlt, show rStar + d - (s + d - i) = i + rStar - s by omega]
            have : i + (rStar + d - s) = (i + rStar - s) + d := by omega
            rw [this, Nat.add_mod_right]
          · have hlt2 : s - i < d := by omega
            have hmod : (s + d - i) % d = s - i := by
              rw [show s + d - i = (s - i) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod]; congr 1; omega
        rw [h1]
        conv_rhs => rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
      rw [eRot, eRev]
      exact ⟨hminStar pRot hpRot, hminStar pRev hpRev⟩
  cases bStar with
  | false =>
    let D0 : T.Dart := (⇑T.rotation.next)^[rStar] e0
    have hfst : D0.fst = v0 := iterate_next_fst T rStar e0
    refine ⟨T, Or.inl rfl, hInt6, D0, hCanon, ?_⟩
    rwa [hfst]
  | true =>
    let er : T.Dart := (⇑T.rotation.next)^[rStar] e0
    let D0 : T.mirror.Dart := toMirrorDart T er
    have hfst : er.fst = v0 := iterate_next_fst T rStar e0
    refine ⟨T.mirror, Or.inr rfl, hInt6M, D0, hCanon, ?_⟩
    have hdegM : T.mirror.graph.degree D0.fst = T.graph.degree v0 := by
      change T.graph.degree er.fst = T.graph.degree v0; rw [hfst]
    have hfstM : D0.fst = v0 := hfst
    rw [hdegM, hfstM, dartNet_φ281_mirror hInt6.triangulated hInt6.minDeg v0]
    exact hv0

/-! ## 2. Orbit Decomposition, `d ≥ 15` Tail Elimination & Symbolic `buildUbGen` Identity -/

theorem dartNet281_eq_sum_sectors {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) :
    let d := T'.graph.degree D0.fst
    dartNet T' (φ_281 T') D0.fst =
      (∑ i ∈ Finset.range d, outTransfer281 T' (dartW T' D0 i)) -
      (∑ i ∈ Finset.range d, outTransfer281 T' ((⇑T'.rotation.next)^[i] D0)) := by
  classical
  set d := T'.graph.degree D0.fst
  have hd_pos : 0 < d := (T'.graph.degree_pos_iff_exists_adj D0.fst).mpr ⟨D0.snd, D0.adj⟩
  obtain ⟨hp, hinj⟩ := orbitN (M := T') (v := D0.fst) (d := d) rfl D0 rfl
  set S := (Finset.univ : Finset T'.Dart).filter (fun e => e.fst = D0.fst)
  have hbij : ∑ e ∈ S, φ_281 T' e = ∑ i ∈ Finset.range d, φ_281 T' ((⇑T'.rotation.next)^[i] D0) := by
    symm
    refine Finset.sum_bij (fun i _ => (⇑T'.rotation.next)^[i] D0) ?_ ?_ ?_ ?_
    · intro i _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iterate_next_fst T' i D0
    · intro i hi j hj heq
      exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
    · intro e he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨k, hk⟩ := T'.rotation.cyclic D0 e he.symm
      refine ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), ?_⟩
      rw [iterate_mod_period hp, hk]
    · intros; rfl
  unfold dartNet
  change (∑ e ∈ S, φ_281 T' e) = _
  rw [hbij]
  have hsymm : ∀ i, ((⇑T'.rotation.next)^[i] D0).symm = dartW T' D0 i := by
    intro i; rw [oneRing_dart_iter]; rfl
  have hsplit : ∀ i ∈ Finset.range d,
      φ_281 T' ((⇑T'.rotation.next)^[i] D0) =
        outTransfer281 T' (dartW T' D0 i) - outTransfer281 T' ((⇑T'.rotation.next)^[i] D0) := by
    intro i _; unfold φ_281; rw [hsymm i]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]

theorem outTransfer281_eq_zero_of_deg_gt_8 {m : ℕ} (T' : SphericalMap m) (e : T'.Dart)
    (hgt : 8 < T'.graph.degree e.fst) : outTransfer281 T' e = 0 := by
  rw [outTransfer281_eq_finSum]
  apply Finset.sum_eq_zero
  intro k _
  have hv := rules281_valid_ok
  unfold checkRulesValid281 at hv
  rw [Bool.and_eq_true, List.all_eq_true] at hv
  have hvk := hv.2 k.val (List.mem_range.mpr k.isLt)
  generalize rules281.getD k.val default = p at hvk ⊢
  simp only [validRulePure, Bool.and_eq_true, decide_eq_true_eq] at hvk
  have hnU8 : p.nU ≤ 8 := hvk.1.1.1.2.2
  have hne : T'.graph.degree e.fst ≠ p.nU := by omega
  have hrf : ruleFiresAtDart T' e p = false := by unfold ruleFiresAtDart; simp [hne]
  simp [ruleTerm, hrf]

private theorem condsSatPure_eq_local_586 (α : ℕ → ℕ) :
    ∀ (cs : List Cond), condsSatPure α cs = DampedB2Core.condsSatPureLocal α cs
  | [] => rfl
  | _ :: _ => by simp only [condsSatPure, DampedB2Core.condsSatPureLocal]

private theorem evalInstList_eq_local_586 (α : ℕ → ℕ) :
    ∀ (l : List InstPure), evalInstList α l = DampedB2Core.evalInstListLocal α l
  | [] => rfl
  | _ :: rest => by
    simp only [evalInstList, DampedB2Core.evalInstListLocal, condsSatPure_eq_local_586,
      evalInstList_eq_local_586 α rest]

private theorem outTransfer281_inSector_eq_w10 {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd9 : 9 ≤ T'.graph.degree D0.fst) {i : ℕ} (hi : i < T'.graph.degree D0.fst) :
    let d := T'.graph.degree D0.fst
    let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
    let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                         lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
    let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
    let α_i := assignOf T' D0 w10 10 sec_i
    let bm := buildInSectorPure 10 w10 2 rules281.toList
    outTransfer281 T' (dartW T' D0 i) =
      if lk i ≤ 8 then
        DampedB2Core.evalInstListLocal α_i bm.1 - DampedB2Core.evalInstListLocal α_i bm.2
      else 0 := by
  dsimp only
  set d := T'.graph.degree D0.fst
  let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
  let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                       lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
  let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
  have hsec2 : sec_i 2 = i := by
    simp only [sec_i, show i + d + 2 - 2 = i + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  by_cases hc8 : lk i ≤ 8
  · rw [if_pos hc8, ← evalInstList_eq_local_586, ← evalInstList_eq_local_586]
    have h1 := buildInSectorPure_eval_eq D0 10 w10 sec_i 2 rules281.toList (fun p hp => by
      apply fitRulePure_incoming_iff htri hmin D0 10 w10 sec_i 2 (by decide) (by decide) (by decide)
      · rfl
      · intro u hu
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [w10, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
      · unfold clampedDeg; simp; omega
      · intro ⟨_, h10_8⟩; omega
      · change sec_i 1 = (sec_i 2 + d - 1) % d
        rw [hsec2]; simp [sec_i, show i + d + 1 - 2 = i + d - 1 by omega]
      · change sec_i 0 = (sec_i 1 + d - 1) % d
        simp only [sec_i, show i + d + 0 - 2 = i + d - 2 by omega,
          show i + d + 1 - 2 = i + d - 1 by omega]
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 2 < d by omega),
              Nat.mod_eq_of_lt (show d - 1 < d by omega),
              show d - 1 + d - 1 = (d - 2) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show d - 2 < d by omega)]
        · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show i - 1 < d by omega)]
          congr 1; omega
      · change sec_i 3 = (sec_i 2 + 1) % d
        rw [hsec2]; simp only [sec_i, show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
      · change sec_i 4 = (sec_i 3 + 1) % d
        simp only [sec_i, show i + d + 4 - 2 = (i + 2) + d by omega,
          show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
        rw [Nat.add_mod ((i + 1) % d), Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega]
      · intro u hu
        simp only [show (2 + 10 - 2) % 10 = 0 by decide, show (2 + 10 - 1) % 10 = 1 by decide,
          show (2 + 1) % 10 = 3 by decide, show (2 + 2) % 10 = 4 by decide,
          List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · simp [w10, lk, sec_i]
        · simp [w10, lk, sec_i, show i + d + 1 - 2 = i + d - 1 by omega]
        · rw [hsec2]; simp [w10, lk]
        · simp [w10, lk, sec_i, show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
        · simp [w10, lk, sec_i, show i + d + 4 - 2 = (i + 2) + d by omega, Nat.add_mod_right]
      · exact SignedH9DP586.rules281_mem_valid p hp)
    dsimp only at h1
    rw [hsec2] at h1
    exact h1.symm
  · rw [if_neg hc8]
    have hgt : 8 < T'.graph.degree (dartW T' D0 i).fst := by
      have hcl : clampedDeg T' (oneRing T' D0 i) > 8 := by change lk i > 8; omega
      unfold clampedDeg at hcl
      change 8 < T'.graph.degree (oneRing T' D0 i)
      omega
    exact outTransfer281_eq_zero_of_deg_gt_8 T' (dartW T' D0 i) hgt

/-- **Universal Signed `d ≥ 15` Tail Elimination (`rules281`, `SCALE = 20`)**:
Because `cp5Nat281 ≤ 12` on all `3,125` 5-grams, every sector of a `d ≥ 9` vertex receives net
charge `≤ 12`, so `20*(6 - d) + dartNet ≤ 120 - 8*d ≤ 0` for ALL `d ≥ 15`! -/
theorem deg_le_14_of_pos_281 {m : ℕ} {T' : SphericalMap m}
    (hI6 : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    (hPos : 0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_281 T') D0.fst) :
    5 ≤ T'.graph.degree D0.fst ∧ T'.graph.degree D0.fst ≤ 14 := by
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  refine ⟨hd5, ?_⟩
  by_contra hgt
  have hd15 : 15 ≤ d := by omega
  have hd9 : 9 ≤ d := by omega
  have hOut0 : (∑ i ∈ Finset.range d, outTransfer281 T' ((⇑T'.rotation.next)^[i] D0)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply outTransfer281_eq_zero_of_deg_gt_8
    rw [iterate_next_fst]; omega
  have hNetIn : dartNet T' (φ_281 T') D0.fst =
      ∑ i ∈ Finset.range d, outTransfer281 T' (dartW T' D0 i) := by
    rw [dartNet281_eq_sum_sectors T' D0, hOut0, sub_zero]
  have hSec12 : ∀ i ∈ Finset.range d, outTransfer281 T' (dartW T' D0 i) ≤ 12 := by
    intro i hiMem
    have hi : i < d := Finset.mem_range.mp hiMem
    have hEq := outTransfer281_inSector_eq_w10 hI6.triangulated hI6.minDeg D0 hd9 hi
    dsimp only at hEq
    rw [hEq]
    split_ifs with hc8
    · set a := clampedDeg T' (oneRing T' D0 ((i + d - 2) % d)) - 5
      set b := clampedDeg T' (oneRing T' D0 ((i + d - 1) % d)) - 5
      set c := clampedDeg T' (oneRing T' D0 i) - 5
      set dd := clampedDeg T' (oneRing T' D0 ((i + 1) % d)) - 5
      set e := clampedDeg T' (oneRing T' D0 ((i + 2) % d)) - 5
      have ha59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + d - 2) % d))
      have hb59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + d - 1) % d))
      have hc59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 i)
      have hd59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + 1) % d))
      have he59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + 2) % d))
      let w10 : List ℕ :=
        [clampedDeg T' (oneRing T' D0 ((i + T'.graph.degree D0.fst - 2) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 ((i + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 i),
         clampedDeg T' (oneRing T' D0 ((i + 1) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 ((i + 2) % T'.graph.degree D0.fst)), 5, 5, 5, 5, 5]
      let sec_i (u : ℕ) : ℕ := (i + T'.graph.degree D0.fst + u - 2) % T'.graph.degree D0.fst
      have hkp := SignedH9DP586.karp_281_sector_bound_10
        (a := a) (b := b) (c := c) (dd := dd) (e := e)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (α10 := assignOf T' D0 w10 10 sec_i)
        (assignOf_bounds hI6.minDeg D0 w10 10 sec_i)
      dsimp only [w10, sec_i] at hkp
      rw [Nat.sub_add_cancel ha59.1, Nat.sub_add_cancel hb59.1, Nat.sub_add_cancel hc59.1,
          Nat.sub_add_cancel hd59.1, Nat.sub_add_cancel he59.1] at hkp
      have hkp' :
          DampedB2Core.evalInstListLocal (assignOf T' D0 w10 10 sec_i) (buildInSectorPure 10 w10 2 rules281.toList).1 -
          DampedB2Core.evalInstListLocal (assignOf T' D0 w10 10 sec_i) (buildInSectorPure 10 w10 2 rules281.toList).2 ≤
            (cp5Nat281 a b c dd e : ℤ) := hkp
      have h12 : cp5Nat281 a b c dd e ≤ 12 := cp5Nat281_le_12 a b c dd e
      dsimp only [w10, sec_i] at hkp'
      omega
    · omega
  have hNetLe : dartNet T' (φ_281 T') D0.fst ≤ (12 : ℤ) * (d : ℤ) := by
    rw [hNetIn]
    calc ∑ i ∈ Finset.range d, outTransfer281 T' (dartW T' D0 i)
        ≤ ∑ _i ∈ Finset.range d, (12 : ℤ) := Finset.sum_le_sum hSec12
      _ = (12 : ℤ) * (d : ℤ) := by simp [mul_comm]
  have hNonPos := tail_eliminates_deg_ge_15 d hd15 (dartNet T' (φ_281 T') D0.fst) hNetLe
  omega

private theorem list_foldr_map_range_eq_sum_586 (f : ℕ → ℤ) :
    ∀ n : ℕ, ((List.range n).map f).foldr (· + ·) 0 = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.foldr_append,
        List.map_singleton, List.foldr_cons, List.foldr_nil,
        Finset.sum_range_succ]
    have hfold : ∀ (l : List ℤ) (a : ℤ), l.foldr (· + ·) a = l.foldr (· + ·) 0 + a := by
      intro l a; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.foldr_cons, ih]; omega
    rw [hfold, list_foldr_map_range_eq_sum_586 f n]
    omega

private theorem evalInstList_eq_of_pair_eq_586 (α : ℕ → ℕ)
    (p1 p2 p3 : List InstPure × List InstPure) (v1 v2 : ℤ)
    (hEq : p3 = (p1.1 ++ p2.1, p1.2 ++ p2.2))
    (h1 : evalInstList α p1.1 - evalInstList α p1.2 = v1)
    (h2 : evalInstList α p2.1 - evalInstList α p2.2 = v2) :
    evalInstList α p3.1 - evalInstList α p3.2 = v1 + v2 := by
  rw [hEq]; dsimp only
  rw [evalInstList_append, evalInstList_append]; omega

/-- **Exact Symbolic Net-Transfer Identity (`5 ≤ d ≤ 20`, `rules281`)**. -/
theorem dartNet281_eq_buildUbGen {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd20 : T'.graph.degree D0.fst ≤ 20) :
    let d := T'.graph.degree D0.fst
    let linkL := linkListOf T' D0
    let α := assignOf T' D0 linkL d id
    let ub := buildUbGen rules281.toList d linkL
    dartNet T' (φ_281 T') D0.fst =
      DampedB2Core.evalInstListLocal α ub.1 - DampedB2Core.evalInstListLocal α ub.2 := by
  dsimp only
  rw [← evalInstList_eq_local_586, ← evalInstList_eq_local_586, dartNet281_eq_sum_sectors T' D0]
  have hd5 : 5 ≤ T'.graph.degree D0.fst := hmin D0.fst
  have hLenL : (linkListOf T' D0).length = T'.graph.degree D0.fst := by simp [linkListOf]
  have hLink59 : ∀ u < T'.graph.degree D0.fst,
      5 ≤ (linkListOf T' D0).getD u 5 ∧ (linkListOf T' D0).getD u 5 ≤ 9 := by
    intro u hu
    have h0 : (linkListOf T' D0).getD u 5 = (linkListOf T' D0).getD u 0 := by
      unfold List.getD
      have hu' : u < (linkListOf T' D0).length := by omega
      simp [List.getElem?_eq_getElem hu']
    rw [h0]; unfold linkListOf; rw [list_map_range_getD_586 _ hu]
    exact clampedDeg_bounds hmin _
  have hInOne : ∀ i < T'.graph.degree D0.fst,
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInSectorPure (T'.graph.degree D0.fst) (linkListOf T' D0) i rules281.toList).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInSectorPure (T'.graph.degree D0.fst) (linkListOf T' D0) i rules281.toList).2 =
        outTransfer281 T' (dartW T' D0 i) := by
    intro i hi
    apply buildInSectorPure_eval_eq D0 (T'.graph.degree D0.fst) (linkListOf T' D0) id i rules281.toList
    intro p hp
    exact fitRulePure_incoming_iff htri hmin D0 (T'.graph.degree D0.fst) (linkListOf T' D0) id i
      hd5 hd20 hi hLenL hLink59 rfl
      (fun ⟨h6, h8⟩ => ⟨rfl, fun r hr => by
        have hmod : (i + r) % T'.graph.degree D0.fst < T'.graph.degree D0.fst := Nat.mod_lt _ (by omega)
        unfold linkListOf; rw [list_map_range_getD_586 _ hmod, oneRing_mod]
        rfl⟩)
      rfl
      (by
        dsimp only [id]
        set d := T'.graph.degree D0.fst
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 2 < d by omega),
              Nat.mod_eq_of_lt (show d - 1 < d by omega),
              show d - 1 + d - 1 = (d - 2) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show d - 2 < d by omega)]
        · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show i - 1 < d by omega)]
          congr 1; omega)
      rfl
      (by
        dsimp only [id]
        rw [Nat.add_mod ((i + 1) % _), Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega])
      (fun u hu => by
        have hu_lt : u < T'.graph.degree D0.fst := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact Nat.mod_lt _ (by omega)
          · exact Nat.mod_lt _ (by omega)
          · exact hi
          · exact Nat.mod_lt _ (by omega)
          · exact Nat.mod_lt _ (by omega)
        exact list_map_range_getD_586 _ hu_lt)
      (SignedH9DP586.rules281_mem_valid p hp)
  have hInAll : ∀ (is : List ℕ), (∀ i ∈ is, i < T'.graph.degree D0.fst) →
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInAllGen rules281.toList (T'.graph.degree D0.fst) (linkListOf T' D0) is).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInAllGen rules281.toList (T'.graph.degree D0.fst) (linkListOf T' D0) is).2 =
        (is.map (fun i => outTransfer281 T' (dartW T' D0 i))).foldr (· + ·) 0 := by
    intro is his
    induction is with
    | nil => simp [buildInAllGen, evalInstList]
    | cons i rest ih =>
      have h1 := hInOne i (his i List.mem_cons_self)
      have h2 := ih (fun j hj => his j (List.mem_cons_of_mem _ hj))
      rw [List.map_cons, List.foldr_cons]
      exact evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _
        (buildInAllGen.eq_2 rules281.toList (T'.graph.degree D0.fst) (linkListOf T' D0) i rest) h1 h2
  have hInEq := hInAll (List.range (T'.graph.degree D0.fst)) (fun i hi => List.mem_range.mp hi)
  rw [list_foldr_map_range_eq_sum_586] at hInEq
  have hOutEq :
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (if 5 ≤ T'.graph.degree D0.fst && T'.graph.degree D0.fst ≤ 8
           then buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) rules281.toList else ([], [])).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (if 5 ≤ T'.graph.degree D0.fst && T'.graph.degree D0.fst ≤ 8
           then buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) rules281.toList else ([], [])).2 =
        - ∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransfer281 T' ((⇑T'.rotation.next)^[i] D0) := by
    by_cases hd8 : T'.graph.degree D0.fst ≤ 8
    · have hcond : (5 ≤ T'.graph.degree D0.fst && T'.graph.degree D0.fst ≤ 8) = true := by simp [hd5, hd8]
      rw [if_pos hcond]
      have hGen : ∀ ps : List Part3B, (∀ p ∈ ps, validRulePure p = true) →
          evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
              (buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) ps).1 -
            evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
              (buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) ps).2 =
            - ∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' ((⇑T'.rotation.next)^[i] D0) ps := by
        intro ps hps
        induction ps with
        | nil => simp [buildOutAllPure, evalInstList, outTransferList]
        | cons p rest ih =>
          have h1 := buildOutSectorPure_eval_eq htri hmin D0 (hps p List.mem_cons_self)
            (List.range (T'.graph.degree D0.fst)) (fun i hi => List.mem_range.mp hi)
          dsimp only at h1
          have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
          rw [list_foldr_map_range_eq_sum_586] at h1
          have h3 := evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _
            (buildOutAllPure.eq_2 (T'.graph.degree D0.fst) (linkListOf T' D0) p rest) h1 h2
          rw [h3]
          have hsum : ∑ i ∈ Finset.range (T'.graph.degree D0.fst),
              outTransferList T' ((⇑T'.rotation.next)^[i] D0) (p :: rest) =
              (∑ i ∈ Finset.range (T'.graph.degree D0.fst), ruleTerm T' ((⇑T'.rotation.next)^[i] D0) p) +
              (∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' ((⇑T'.rotation.next)^[i] D0) rest) := by
            rw [← Finset.sum_add_distrib]; rfl
          rw [hsum]; omega
      exact hGen rules281.toList SignedH9DP586.rules281_mem_valid
    · have hcond : (5 ≤ T'.graph.degree D0.fst && T'.graph.degree D0.fst ≤ 8) = false := by simp [hd8]
      rw [if_neg (by rw [hcond]; decide)]
      dsimp only [evalInstList]
      have hzero : ∑ i ∈ Finset.range (T'.graph.degree D0.fst),
          outTransfer281 T' ((⇑T'.rotation.next)^[i] D0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply outTransfer281_eq_zero_of_deg_gt_8
        rw [iterate_next_fst]; omega
      omega
  have hUb :
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildUbGen rules281.toList (T'.graph.degree D0.fst) (linkListOf T' D0)).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildUbGen rules281.toList (T'.graph.degree D0.fst) (linkListOf T' D0)).2 =
        (- ∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransfer281 T' ((⇑T'.rotation.next)^[i] D0)) +
        (∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransfer281 T' (dartW T' D0 i)) := by
    unfold buildUbGen
    exact evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _ rfl hOutEq hInEq
  omega

/-! ## 3. Active-`586` Dihedral Embedding Extraction & `VerifiedRot633` Four-Color Bridge -/

private theorem sphericalMap_mirror_mirror_586 {m : ℕ} (T : SphericalMap m) :
    T.mirror.mirror = T := by
  cases T with
  | mk G R hF =>
    cases R with
    | mk nxt nf nc =>
      cases nxt; rfl

private theorem rotW_iter_dart_586 {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) (rot i r : ℕ) :
    rotW T' ((⇑T'.rotation.next)^[rot] D0) i r = rotW T' D0 (i + rot) r := by
  have hd : dartW T' ((⇑T'.rotation.next)^[rot] D0) i = dartW T' D0 (i + rot) := by
    apply Dart.ext; apply Prod.ext
    · exact oneRing_iter_dart T' D0 rot i
    · exact iterate_next_fst T' rot D0
  unfold rotW; rw [hd]

private theorem rotW_mod_586 {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) (i r : ℕ) :
    rotW T' D0 (i % T'.graph.degree D0.fst) r = rotW T' D0 i r := by
  have hd : dartW T' D0 (i % T'.graph.degree D0.fst) = dartW T' D0 i := by
    apply Dart.ext; apply Prod.ext
    · exact oneRing_mod T' D0 i
    · rfl
  unfold rotW; rw [hd]

private theorem divMod3Fast_spec_586 (n : ℕ) :
    (DampedB2Core.divMod3Fast n).1 = n / 3 ∧ (DampedB2Core.divMod3Fast n).2 = n % 3 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      unfold DampedB2Core.divMod3Fast
      have h := ih m (by omega)
      dsimp only; omega

private theorem verifyEmbPure_req_bounds_586 {d : ℕ} {link : List ℕ}
    {cfgsById : Array (Option ConfigSpec)} {ec : EmbCert} {reqs : List (ℕ × ℕ)}
    (hd15 : d ≤ 15)
    (hemb : verifyEmbPure d link cfgsById ec = some reqs)
    {vc degReq : ℕ} (hmem : (vc, degReq) ∈ reqs) :
    ((100 ≤ vc ∧ vc < 200) ∨ (200 ≤ vc ∧ vc < 300)) ∧ (5 ≤ degReq ∧ degReq ≤ 8) := by
  unfold verifyEmbPure at hemb
  cases hcfg : cfgsById[ec.cfgId]? with
  | none => rw [hcfg] at hemb; cases hemb
  | some optCfg =>
    cases optCfg with
    | none => rw [hcfg] at hemb; cases hemb
    | some cfg =>
      rw [hcfg] at hemb; dsimp only at hemb
      split_ifs at hemb with hok
      simp only [Option.some.injEq] at hemb
      rw [← hemb, List.mem_filterMap] at hmem
      obtain ⟨a, ha_range, hreq⟩ := hmem
      have ha_lt : a < cfg.m := List.mem_range.mp ha_range
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
      have hrfSome : (((List.range cfg.m).map fun a' =>
          rfRowPure d (buildZPure d link).length link (buildZPure d link)
            (walkRightPure (buildZPure d link).length
              (isPinchPure d (buildZPure d link) ec.phi.toList cfg.deg.toList cfg.m)
              (buildZPure d link).length)
            a' (ec.phi.toList.getD a' 999999) (cfg.deg.toList.getD a' 0)).getD a none).isSome = true :=
        (hok.1.1.2 a ha_lt).1.1.1.1
      have hmapGet : ∀ (f : ℕ → Option (List ℕ)),
          ((List.range cfg.m).map f).getD a none = f a := by
        intro f; unfold List.getD
        have ha' : a < ((List.range cfg.m).map f).length := by simp [ha_lt]
        rw [List.getElem?_eq_getElem ha']; simp
      rw [hmapGet] at hrfSome
      set hv := ec.phi.toList.getD a 999999
      set g := cfg.deg.toList.getD a 0
      unfold reqOfHvPure at hreq
      by_cases h1 : (decide (1 + d ≤ hv) && decide (hv < 1 + 2 * d)) = true
      · rw [ite_eq_left h1] at hreq
        simp only [Option.some.injEq, Prod.mk.injEq] at hreq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        unfold rfRowPure at hrfSome
        rw [ite_eq_right (by rw [beq_iff_eq]; omega),
            ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
            ite_eq_left (by simp [h1.1, h1.2])] at hrfSome
        by_cases hg58 : (decide (5 ≤ g) && decide (g ≤ 8)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg58
          exact ⟨Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
        · rw [ite_eq_right hg58] at hrfSome; simp at hrfSome
      · rw [ite_eq_right h1] at hreq
        by_cases h2 : (decide (1 + 2 * d ≤ hv) && decide (hv < 1 + 5 * d)) = true
        · rw [ite_eq_left h2] at hreq
          simp only [Option.some.injEq, Prod.mk.injEq] at hreq
          have h2Num := h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2Num
          unfold rfRowPure at hrfSome
          rw [ite_eq_right (by rw [beq_iff_eq]; omega),
              ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
              ite_eq_right h1, ite_eq_left h2] at hrfSome
          by_cases hg58 : (decide (5 ≤ g) && decide (g ≤ 8)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg58
            exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
          · rw [ite_eq_right hg58] at hrfSome; simp at hrfSome
        · rw [ite_eq_right h2] at hreq; cases hreq


/-! ## 4. `rules319` Transfer, `d ∈ {5, 6}` Invariance, `d ≥ 15` Tail Elimination, & `583`-Config Bridge -/

noncomputable def outTransfer319 {m : ℕ} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransferList T e rules319.toList

noncomputable def φ_319 {m : ℕ} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransfer319 T e.symm - outTransfer319 T e

theorem φ_319_skew {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    φ_319 T e.symm + φ_319 T e = 0 := by
  unfold φ_319; rw [Dart.symm_symm]; omega

private theorem outTransferList_append_583 {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    ∀ (a b : List Part3B),
      outTransferList T e (a ++ b) = outTransferList T e a + outTransferList T e b
  | [], _ => by simp [outTransferList]
  | p :: rest, b => by
      simp only [List.cons_append, outTransferList, outTransferList_append_583 T e rest]; omega

theorem outTransfer319_eq_add_extra38 {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    outTransfer319 T e = outTransfer281 T e + outTransferList T e extra38 := by
  unfold outTransfer319 outTransfer281
  rw [rules319_toList_eq_append, outTransferList_append_583]

/-- Any rule satisfying `ruleFrom7ToGe7` fires ONLY on darts `e` with `deg(e.fst) = 7 ∧ 7 ≤ deg(e.snd)`! -/
theorem ruleFiresAtDart_eq_false_of_ruleFrom7ToGe7 {m : ℕ} (T : SphericalMap m) (e : T.Dart)
    {p : Part3B} (hp : ruleFrom7ToGe7 p = true)
    (hnot : ¬ (T.graph.degree e.fst = 7 ∧ 7 ≤ T.graph.degree e.snd)) :
    ruleFiresAtDart T e p = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  apply hnot
  unfold ruleFrom7ToGe7 at hp
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hp
  have hnU7 : p.nU = 7 := hp.1.1.1.1.1
  have hlo7 : 7 ≤ (p.subsU.getD 2 default).sp.lo := hp.2
  unfold ruleFiresAtDart at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hf
  have hdegU : T.graph.degree e.fst = 7 := hf.1.1.2.trans hnU7
  have hsub2 := hf.2 2 (by omega)
  rw [hnU7] at hsub2
  unfold subFiresAtSpoke at hsub2
  change ((p.subsU.getD 2 default).sp.contains (clampedDeg T (oneRing T e 0)) && _ && _) = true at hsub2
  simp only [Bool.and_eq_true] at hsub2
  have hspC := hsub2.1.1
  have hor0 : oneRing T e 0 = e.snd := rfl
  rw [hor0] at hspC
  unfold Range.contains at hspC
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hspC
  have hclGe7 : 7 ≤ clampedDeg T e.snd := Nat.le_trans hlo7 hspC.1
  unfold clampedDeg at hclGe7
  exact ⟨hdegU, by omega⟩

theorem outTransfer319_eq_outTransfer281_of_not_7_ge7 {m : ℕ} (T : SphericalMap m) (e : T.Dart)
    (hnot : ¬ (T.graph.degree e.fst = 7 ∧ 7 ≤ T.graph.degree e.snd)) :
    outTransfer319 T e = outTransfer281 T e := by
  rw [outTransfer319_eq_add_extra38]
  have hzero : ∀ ps : List Part3B, (∀ p ∈ ps, ruleFrom7ToGe7 p = true) → outTransferList T e ps = 0 := by
    intro ps hps; induction ps with
    | nil => rfl
    | cons p rest ih =>
        unfold outTransferList ruleTerm
        rw [ruleFiresAtDart_eq_false_of_ruleFrom7ToGe7 T e (hps p List.mem_cons_self) hnot,
            ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
        simp
  rw [hzero extra38 extra38_mem_from7_toGe7, add_zero]

/-- **Key `d ∈ {5, 6}` Invariance Lemma (`dartNet_φ319_eq_φ281_of_deg_lt_7`)**:
Every vertex `v` of degree `< 7` (`d ∈ {5, 6}`) has IDENTICAL net charge under `rules319` and `rules281`! -/
theorem dartNet_φ319_eq_φ281_of_deg_lt_7 {m : ℕ} (T : SphericalMap m) (v : Fin m)
    (hlt7 : T.graph.degree v < 7) :
    dartNet T (φ_319 T) v = dartNet T (φ_281 T) v := by
  classical
  unfold dartNet
  apply Finset.sum_congr rfl
  intro e he
  have hfst : e.fst = v := (Finset.mem_filter.mp he).2
  unfold φ_319 φ_281
  have h1 : outTransfer319 T e = outTransfer281 T e :=
    outTransfer319_eq_outTransfer281_of_not_7_ge7 T e (fun h => by rw [hfst] at h; omega)
  have h2 : outTransfer319 T e.symm = outTransfer281 T e.symm :=
    outTransfer319_eq_outTransfer281_of_not_7_ge7 T e.symm (fun h => by
      have hsnd : e.symm.snd = v := hfst
      rw [hsnd] at h; omega)
  rw [h1, h2]

attribute [local irreducible] Route2Sub583.rules319 Route2Sub583.mirrorPerm319

private theorem outTransferList_arr_eq_finSum_319 {m : ℕ} (T : SphericalMap m) (e : T.Dart)
    (arr : Array Part3B) (hszArr : arr.size = 319) :
    outTransferList T e arr.toList = ∑ i : Fin 319, ruleTerm T e (arr.getD i.val default) := by
  have hsz : arr.toList.length = 319 := by rw [Array.length_toList]; exact hszArr
  rw [outTransferList_eq_sum_fin_281 T e arr.toList]
  refine Fintype.sum_equiv (finCongr hsz) _ _ (fun i => ?_)
  exact congrArg (ruleTerm T e) (array_getD_toList_281 arr i.val default)

theorem outTransfer319_eq_finSum {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    outTransfer319 T e = ∑ i : Fin 319, ruleTerm T e (rules319.getD i.val default) :=
  outTransferList_arr_eq_finSum_319 T e rules319 rules319_size_ok

theorem outTransfer319_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    outTransfer319 T.mirror (toMirrorDart T e) = outTransfer319 T e := by
  rw [outTransfer319_eq_finSum, outTransfer319_eq_finSum]
  have hinv := mirrorPerm319_ok
  unfold checkMirrorInv319 at hinv
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hinv
  have hval := rules319_valid_ok
  unfold checkRulesValid319 at hval
  rw [Bool.and_eq_true, List.all_eq_true] at hval
  have hinvSpec : ∀ x < 319,
      (mirrorPerm319.getD x 999 < 319 ∧ mirrorPerm319.getD (mirrorPerm319.getD x 999) 999 = x) ∧
      mirrorPart3B (rules319.getD x default) = rules319.getD (mirrorPerm319.getD x 999) default := by
    intro x hx
    have h := hinv.2 x (List.mem_range.mpr hx)
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_iff_eq] at h
    exact h
  have hvalSpec : ∀ x < 319, validRulePure (rules319.getD x default) = true :=
    fun x hx => hval.2 x (List.mem_range.mpr hx)
  let σ : Fin 319 ≃ Fin 319 :=
    { toFun := fun i => ⟨mirrorPerm319.getD i.val 999, (hinvSpec i.val i.isLt).1.1⟩
      invFun := fun i => ⟨mirrorPerm319.getD i.val 999, (hinvSpec i.val i.isLt).1.1⟩
      left_inv := fun i => Fin.ext (hinvSpec i.val i.isLt).1.2
      right_inv := fun i => Fin.ext (hinvSpec i.val i.isLt).1.2 }
  rw [← Fintype.sum_equiv σ _
      (fun j => ruleTerm T.mirror (toMirrorDart T e) (rules319.getD j.val default))
      (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro i _
  have hmirrEq : mirrorPart3B (rules319.getD i.val default) =
      rules319.getD (σ i).val default := (hinvSpec i.val i.isLt).2
  have hpv : validRulePure (rules319.getD i.val default) = true := hvalSpec i.val i.isLt
  unfold ruleTerm
  rw [← hmirrEq, ruleFiresAtDart_mirror htri hmin e hpv]
  rfl

theorem φ_319_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    φ_319 T.mirror (toMirrorDart T e) = φ_319 T e := by
  unfold φ_319
  have hsymm : (toMirrorDart T e).symm = toMirrorDart T e.symm := rfl
  rw [hsymm, outTransfer319_mirror htri hmin e.symm, outTransfer319_mirror htri hmin e]

theorem dartNet_φ319_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (v : Fin m) :
    dartNet T.mirror (φ_319 T.mirror) v = dartNet T (φ_319 T) v := by
  classical
  change (∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v),
            φ_319 T.mirror (toMirrorDart T d)) =
    ∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v), φ_319 T d
  exact Finset.sum_congr rfl (fun d _ => φ_319_mirror htri hmin d)

theorem exists_canon_pos_dart_319 {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        isCanonLinkPure (linkListOf T' D0) = true ∧
        0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_319 T') D0.fst := by
  classical
  obtain ⟨v0, hv0⟩ := spherical_kirchhoff_exists_pos_discharged_vertex T hInt6 20
    (by decide) (φ_319 T) (φ_319_skew T)
  set d := T.graph.degree v0
  have hd5 : 5 ≤ d := hInt6.minDeg v0
  obtain ⟨w0, hw0⟩ := (T.graph.degree_pos_iff_exists_adj v0).mp (by omega)
  let e0 : T.Dart := ⟨(v0, w0), hw0⟩
  have he0_fst : e0.fst = v0 := rfl
  let cands : List (Bool × ℕ) :=
    (List.range d).map (false, ·) ++ (List.range d).map (true, ·)
  have hcands_ne : cands ≠ [] := by simp [cands]; omega
  let evalCand : Bool × ℕ → List ℕ := fun (isM, r) =>
    if isM then linkListOf T.mirror (toMirrorDart T ((⇑T.rotation.next)^[r] e0))
    else linkListOf T ((⇑T.rotation.next)^[r] e0)
  have hCandFalse : ∀ r i, i < d →
      (evalCand (false, r)).getD i 0 = clampedDeg T (oneRing T e0 ((i + r) % d)) := by
    intro r i hi
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    have hdeg : T.graph.degree er.fst = d := by rw [hfst]
    change (linkListOf T er).getD i 0 = _
    unfold linkListOf
    rw [hdeg, list_map_range_getD_586 _ hi, oneRing_iter_dart, ← oneRing_mod T e0 (i + r), he0_fst]
  have hCandTrue : ∀ r i, i < d →
      (evalCand (true, r)).getD i 0 = clampedDeg T (oneRing T e0 ((r + d - i % d) % d)) := by
    intro r i hi
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    have hdeg : T.mirror.graph.degree (toMirrorDart T er).fst = d := by
      change T.graph.degree er.fst = d; rw [hfst]
    change (linkListOf T.mirror (toMirrorDart T er)).getD i 0 = _
    unfold linkListOf
    rw [hdeg, list_map_range_getD_586 _ hi]
    have hcl : ∀ v, clampedDeg T.mirror v = clampedDeg T v := fun _ => rfl
    rw [hcl, oneRing_mirror, show T.graph.degree er.fst = d by rw [hfst],
        oneRing_iter_dart, ← oneRing_mod T e0, he0_fst]
    congr 2
    rw [Nat.mod_eq_of_lt hi]
    by_cases hi0 : i = 0
    · subst hi0; simp [d]
    · rw [Nat.mod_eq_of_lt (show d - i < d by omega)]
      have : d - i + r = r + d - i := by omega
      rw [this]
  have hCandLen : ∀ p, (evalCand p).length = d := by
    rintro ⟨isM, r⟩
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    cases isM
    · change (linkListOf T er).length = d; unfold linkListOf; rw [hfst]; simp [d]
    · change (linkListOf T.mirror (toMirrorDart T er)).length = d
      unfold linkListOf; change ((List.range (T.graph.degree er.fst)).map _).length = d
      rw [hfst]; simp [d]
  obtain ⟨⟨bStar, rStar⟩, hmemStar, hminStar⟩ := exists_min_by_cmpLex evalCand cands hcands_ne
  have hrStar : rStar < d := by
    simp [cands] at hmemStar; rcases hmemStar with h | h <;> exact h.1
  have hCanon : isCanonLinkPure (evalCand (bStar, rStar)) = true := by
    unfold isCanonLinkPure; dsimp only; rw [hCandLen (bStar, rStar)]
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
    intro s hs
    cases bStar with
    | false =>
      let pRot : Bool × ℕ := (false, (rStar + s) % d)
      let pRev : Bool × ℕ := (true, (rStar + s) % d)
      have hpRot : pRot ∈ cands := by simp [cands, pRot, Nat.mod_lt _ (by omega : 0 < d)]
      have hpRev : pRev ∈ cands := by simp [cands, pRev, Nat.mod_lt _ (by omega : 0 < d)]
      have eRot : ((List.range d).map fun i => (evalCand (false, rStar)).getD ((i + s) % d) 0) = evalCand pRot := by
        apply List.ext_getElem (by simp [hCandLen]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have his : (i + s) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandFalse rStar _ his]
        have h2 := hCandFalse ((rStar + s) % d) i (by simpa using hi1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have eRev : ((List.range d).map fun i => (evalCand (false, rStar)).getD ((s + d - i % d) % d) 0) = evalCand pRev := by
        apply List.ext_getElem (by simp [hCandLen]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have hidx : (s + d - i % d) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandFalse rStar _ hidx]
        have h2 := hCandTrue ((rStar + s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2; rw [Nat.mod_eq_of_lt hi_lt]
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [show (rStar + s) % d + d - i = (rStar + s) % d + (d - i) by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [eRot, eRev]; exact ⟨hminStar pRot hpRot, hminStar pRev hpRev⟩
    | true =>
      let pRot : Bool × ℕ := (true, (rStar + d - s) % d)
      let pRev : Bool × ℕ := (false, (rStar + d - s) % d)
      have hpRot : pRot ∈ cands := by simp [cands, pRot, Nat.mod_lt _ (by omega : 0 < d)]
      have hpRev : pRev ∈ cands := by simp [cands, pRev, Nat.mod_lt _ (by omega : 0 < d)]
      have eRot : ((List.range d).map fun i => (evalCand (true, rStar)).getD ((i + s) % d) 0) = evalCand pRot := by
        apply List.ext_getElem (by simp [hCandLen]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have his : (i + s) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandTrue rStar _ his]
        have h2 := hCandTrue ((rStar + d - s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2; rw [Nat.mod_eq_of_lt his, Nat.mod_eq_of_lt hi_lt]
        have h1 : (rStar + d - (i + s) % d) % d = (rStar + 2 * d - (i + s)) % d := by
          by_cases hlt : i + s < d
          · rw [Nat.mod_eq_of_lt hlt, show rStar + 2 * d - (i + s) = (rStar + d - (i + s)) + d by omega, Nat.add_mod_right]
          · have hlt2 : i + s - d < d := by omega
            have hmod : (i + s) % d = i + s - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            rw [hmod, show rStar + d - (i + s - d) = rStar + 2 * d - (i + s) by omega]
        rw [h1]
        conv_rhs => rw [show (rStar + d - s) % d + d - i = (rStar + d - s) % d + (d - i) by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have eRev : ((List.range d).map fun i => (evalCand (true, rStar)).getD ((s + d - i % d) % d) 0) = evalCand pRev := by
        apply List.ext_getElem (by simp [hCandLen]); intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < d := by simpa using hi1
        have hidx : (s + d - i % d) % d < d := Nat.mod_lt _ (by omega)
        rw [hCandTrue rStar _ hidx]
        have h2 := hCandFalse ((rStar + d - s) % d) i hi_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h2
        rw [h2]; congr 2; rw [Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt hi_lt]
        have h1 : (rStar + d - (s + d - i) % d) % d = (i + (rStar + d - s)) % d := by
          by_cases hlt : s + d - i < d
          · rw [Nat.mod_eq_of_lt hlt, show rStar + d - (s + d - i) = i + rStar - s by omega]
            rw [show i + (rStar + d - s) = (i + rStar - s) + d by omega, Nat.add_mod_right]
          · have hlt2 : s - i < d := by omega
            have hmod : (s + d - i) % d = s - i := by
              rw [show s + d - i = (s - i) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod]; congr 1; omega
        rw [h1]; conv_rhs => rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
      rw [eRot, eRev]; exact ⟨hminStar pRot hpRot, hminStar pRev hpRev⟩
  cases bStar with
  | false =>
    let D0 : T.Dart := (⇑T.rotation.next)^[rStar] e0
    have hfst : D0.fst = v0 := iterate_next_fst T rStar e0
    refine ⟨T, Or.inl rfl, hInt6, D0, hCanon, ?_⟩; rwa [hfst]
  | true =>
    let er : T.Dart := (⇑T.rotation.next)^[rStar] e0
    let D0 : T.mirror.Dart := toMirrorDart T er
    have hfst : er.fst = v0 := iterate_next_fst T rStar e0
    refine ⟨T.mirror, Or.inr rfl, hInt6M, D0, hCanon, ?_⟩
    have hdegM : T.mirror.graph.degree D0.fst = T.graph.degree v0 := by
      change T.graph.degree er.fst = T.graph.degree v0; rw [hfst]
    have hfstM : D0.fst = v0 := hfst
    rw [hdegM, hfstM, dartNet_φ319_mirror hInt6.triangulated hInt6.minDeg v0]; exact hv0

theorem dartNet319_eq_sum_sectors {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) :
    let d := T'.graph.degree D0.fst
    dartNet T' (φ_319 T') D0.fst =
      (∑ i ∈ Finset.range d, outTransfer319 T' (dartW T' D0 i)) -
      (∑ i ∈ Finset.range d, outTransfer319 T' ((⇑T'.rotation.next)^[i] D0)) := by
  classical
  set d := T'.graph.degree D0.fst
  have hd_pos : 0 < d := (T'.graph.degree_pos_iff_exists_adj D0.fst).mpr ⟨D0.snd, D0.adj⟩
  obtain ⟨hp, hinj⟩ := orbitN (M := T') (v := D0.fst) (d := d) rfl D0 rfl
  set S := (Finset.univ : Finset T'.Dart).filter (fun e => e.fst = D0.fst)
  have hbij : ∑ e ∈ S, φ_319 T' e = ∑ i ∈ Finset.range d, φ_319 T' ((⇑T'.rotation.next)^[i] D0) := by
    symm
    refine Finset.sum_bij (fun i _ => (⇑T'.rotation.next)^[i] D0) ?_ ?_ ?_ ?_
    · intro i _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact iterate_next_fst T' i D0
    · intro i hi j hj heq; exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
    · intro e he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨k, hk⟩ := T'.rotation.cyclic D0 e he.symm
      refine ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), ?_⟩
      rw [iterate_mod_period hp, hk]
    · intros; rfl
  unfold dartNet; change (∑ e ∈ S, φ_319 T' e) = _; rw [hbij]
  have hsymm : ∀ i, ((⇑T'.rotation.next)^[i] D0).symm = dartW T' D0 i := fun i => by rw [oneRing_dart_iter]; rfl
  have hsplit : ∀ i ∈ Finset.range d,
      φ_319 T' ((⇑T'.rotation.next)^[i] D0) =
        outTransfer319 T' (dartW T' D0 i) - outTransfer319 T' ((⇑T'.rotation.next)^[i] D0) := by
    intro i _; unfold φ_319; rw [hsymm i]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]

theorem outTransfer319_eq_zero_of_deg_gt_8 {m : ℕ} (T' : SphericalMap m) (e : T'.Dart)
    (hgt : 8 < T'.graph.degree e.fst) : outTransfer319 T' e = 0 := by
  rw [outTransfer319_eq_finSum]
  apply Finset.sum_eq_zero; intro k _
  have hv := rules319_valid_ok
  unfold checkRulesValid319 at hv
  rw [Bool.and_eq_true, List.all_eq_true] at hv
  have hvk := hv.2 k.val (List.mem_range.mpr k.isLt)
  generalize rules319.getD k.val default = p at hvk ⊢
  simp only [validRulePure, Bool.and_eq_true, decide_eq_true_eq] at hvk
  have hnU8 : p.nU ≤ 8 := hvk.1.1.1.2.2
  have hne : T'.graph.degree e.fst ≠ p.nU := by omega
  have hrf : ruleFiresAtDart T' e p = false := by unfold ruleFiresAtDart; simp [hne]
  simp [ruleTerm, hrf]

private theorem outTransfer319_inSector_eq_w10 {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd9 : 9 ≤ T'.graph.degree D0.fst) {i : ℕ} (hi : i < T'.graph.degree D0.fst) :
    let d := T'.graph.degree D0.fst
    let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
    let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                         lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
    let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
    let α_i := assignOf T' D0 w10 10 sec_i
    let bm := buildInSectorPure 10 w10 2 rules319.toList
    outTransfer319 T' (dartW T' D0 i) =
      if lk i ≤ 8 then
        DampedB2Core.evalInstListLocal α_i bm.1 - DampedB2Core.evalInstListLocal α_i bm.2
      else 0 := by
  dsimp only
  set d := T'.graph.degree D0.fst
  let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
  let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                       lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
  let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
  have hsec2 : sec_i 2 = i := by
    simp only [sec_i, show i + d + 2 - 2 = i + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  by_cases hc8 : lk i ≤ 8
  · rw [if_pos hc8, ← evalInstList_eq_local_586, ← evalInstList_eq_local_586]
    have h1 := buildInSectorPure_eval_eq D0 10 w10 sec_i 2 rules319.toList (fun p hp => by
      apply fitRulePure_incoming_iff htri hmin D0 10 w10 sec_i 2 (by decide) (by decide) (by decide)
      · rfl
      · intro u hu
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [w10, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; exact clampedDeg_bounds hmin _
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
        · simp only [w10, List.getD_cons_succ, List.getD_cons_zero]; omega
      · unfold clampedDeg; simp; omega
      · intro ⟨_, h10_8⟩; omega
      · change sec_i 1 = (sec_i 2 + d - 1) % d; rw [hsec2]; simp [sec_i, show i + d + 1 - 2 = i + d - 1 by omega]
      · change sec_i 0 = (sec_i 1 + d - 1) % d
        simp only [sec_i, show i + d + 0 - 2 = i + d - 2 by omega, show i + d + 1 - 2 = i + d - 1 by omega]
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 2 < d by omega),
              Nat.mod_eq_of_lt (show d - 1 < d by omega),
              show d - 1 + d - 1 = (d - 2) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show d - 2 < d by omega)]
        · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show i - 1 < d by omega)]
          congr 1; omega
      · change sec_i 3 = (sec_i 2 + 1) % d
        rw [hsec2]; simp only [sec_i, show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
      · change sec_i 4 = (sec_i 3 + 1) % d
        simp only [sec_i, show i + d + 4 - 2 = (i + 2) + d by omega, show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
        rw [Nat.add_mod ((i + 1) % d), Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega]
      · intro u hu
        simp only [show (2 + 10 - 2) % 10 = 0 by decide, show (2 + 10 - 1) % 10 = 1 by decide,
          show (2 + 1) % 10 = 3 by decide, show (2 + 2) % 10 = 4 by decide,
          List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · simp [w10, lk, sec_i]
        · simp [w10, lk, sec_i, show i + d + 1 - 2 = i + d - 1 by omega]
        · rw [hsec2]; simp [w10, lk]
        · simp [w10, lk, sec_i, show i + d + 3 - 2 = (i + 1) + d by omega, Nat.add_mod_right]
        · simp [w10, lk, sec_i, show i + d + 4 - 2 = (i + 2) + d by omega, Nat.add_mod_right]
      · exact Route2Sub583.rules319_mem_valid p hp)
    dsimp only at h1; rw [hsec2] at h1; exact h1.symm
  · rw [if_neg hc8]
    have hgt : 8 < T'.graph.degree (dartW T' D0 i).fst := by
      have hcl : clampedDeg T' (oneRing T' D0 i) > 8 := by change lk i > 8; omega
      unfold clampedDeg at hcl; change 8 < T'.graph.degree (oneRing T' D0 i); omega
    exact outTransfer319_eq_zero_of_deg_gt_8 T' (dartW T' D0 i) hgt

/-- **Universal Signed `d ≥ 15` Tail Elimination (`rules319`, `SCALE = 20`)**. -/
theorem deg_le_14_of_pos_319 {m : ℕ} {T' : SphericalMap m}
    (hI6 : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    (hPos : 0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_319 T') D0.fst) :
    5 ≤ T'.graph.degree D0.fst ∧ T'.graph.degree D0.fst ≤ 14 := by
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  refine ⟨hd5, ?_⟩
  by_contra hgt
  have hd15 : 15 ≤ d := by omega
  have hd9 : 9 ≤ d := by omega
  have hOut0 : (∑ i ∈ Finset.range d, outTransfer319 T' ((⇑T'.rotation.next)^[i] D0)) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply outTransfer319_eq_zero_of_deg_gt_8; rw [iterate_next_fst]; omega
  have hNetIn : dartNet T' (φ_319 T') D0.fst =
      ∑ i ∈ Finset.range d, outTransfer319 T' (dartW T' D0 i) := by
    rw [dartNet319_eq_sum_sectors T' D0, hOut0, sub_zero]
  have hSec12 : ∀ i ∈ Finset.range d, outTransfer319 T' (dartW T' D0 i) ≤ 12 := by
    intro i hiMem
    have hi : i < d := Finset.mem_range.mp hiMem
    have hEq := outTransfer319_inSector_eq_w10 hI6.triangulated hI6.minDeg D0 hd9 hi
    dsimp only at hEq; rw [hEq]
    split_ifs with hc8
    · set a := clampedDeg T' (oneRing T' D0 ((i + d - 2) % d)) - 5
      set b := clampedDeg T' (oneRing T' D0 ((i + d - 1) % d)) - 5
      set c := clampedDeg T' (oneRing T' D0 i) - 5
      set dd := clampedDeg T' (oneRing T' D0 ((i + 1) % d)) - 5
      set e := clampedDeg T' (oneRing T' D0 ((i + 2) % d)) - 5
      have ha59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + d - 2) % d))
      have hb59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + d - 1) % d))
      have hc59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 i)
      have hd59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + 1) % d))
      have he59 := clampedDeg_bounds hI6.minDeg (oneRing T' D0 ((i + 2) % d))
      let w10 : List ℕ :=
        [clampedDeg T' (oneRing T' D0 ((i + T'.graph.degree D0.fst - 2) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 ((i + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 i),
         clampedDeg T' (oneRing T' D0 ((i + 1) % T'.graph.degree D0.fst)),
         clampedDeg T' (oneRing T' D0 ((i + 2) % T'.graph.degree D0.fst)), 5, 5, 5, 5, 5]
      let sec_i (u : ℕ) : ℕ := (i + T'.graph.degree D0.fst + u - 2) % T'.graph.degree D0.fst
      have hkp := Route2Sub583.karp_319_sector_bound_10
        (a := a) (b := b) (c := c) (dd := dd) (e := e)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (α10 := assignOf T' D0 w10 10 sec_i)
        (assignOf_bounds hI6.minDeg D0 w10 10 sec_i)
      dsimp only [w10, sec_i] at hkp
      rw [Nat.sub_add_cancel ha59.1, Nat.sub_add_cancel hb59.1, Nat.sub_add_cancel hc59.1,
          Nat.sub_add_cancel hd59.1, Nat.sub_add_cancel he59.1] at hkp
      have hkp' :
          DampedB2Core.evalInstListLocal (assignOf T' D0 w10 10 sec_i) (buildInSectorPure 10 w10 2 rules319.toList).1 -
          DampedB2Core.evalInstListLocal (assignOf T' D0 w10 10 sec_i) (buildInSectorPure 10 w10 2 rules319.toList).2 ≤
            (cp5Nat281 a b c dd e : ℤ) := hkp
      have h12 : cp5Nat281 a b c dd e ≤ 12 := cp5Nat281_le_12 (by omega) (by omega) (by omega) (by omega) (by omega)
      dsimp only [w10, sec_i] at hkp'; omega
    · omega
  have hNetLe : dartNet T' (φ_319 T') D0.fst ≤ (12 : ℤ) * (d : ℤ) := by
    rw [hNetIn]
    calc ∑ i ∈ Finset.range d, outTransfer319 T' (dartW T' D0 i)
        ≤ ∑ _i ∈ Finset.range d, (12 : ℤ) := Finset.sum_le_sum hSec12
      _ = (12 : ℤ) * (d : ℤ) := by simp [mul_comm]
  have hNonPos := tail_eliminates_deg_ge_15 d hd15 (dartNet T' (φ_319 T') D0.fst) hNetLe
  omega

theorem dartNet319_eq_buildUbGen {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd14 : T'.graph.degree D0.fst ≤ 14) :
    let d := T'.graph.degree D0.fst
    let linkL := linkListOf T' D0
    let α := assignOf T' D0 linkL d id
    let ub := buildUbGen rules319.toList d linkL
    dartNet T' (φ_319 T') D0.fst =
      DampedB2Core.evalInstListLocal α ub.1 - DampedB2Core.evalInstListLocal α ub.2 := by
  dsimp only
  set d := T'.graph.degree D0.fst
  rw [← evalInstList_eq_local_586, ← evalInstList_eq_local_586, dartNet319_eq_sum_sectors T' D0]
  have hd5 : 5 ≤ d := hmin D0.fst
  have hd20 : d ≤ 20 := by omega
  have hLenL : (linkListOf T' D0).length = d := by simp [linkListOf, d]
  have hLink59 : ∀ u < d, 5 ≤ (linkListOf T' D0).getD u 5 ∧ (linkListOf T' D0).getD u 5 ≤ 9 := by
    intro u hu
    have h0 : (linkListOf T' D0).getD u 5 = (linkListOf T' D0).getD u 0 := by
      unfold List.getD; have hu' : u < (linkListOf T' D0).length := by omega
      simp [List.getElem?_eq_getElem hu']
    rw [h0]; unfold linkListOf; rw [list_map_range_getD_586 _ hu]; exact clampedDeg_bounds hmin _
  have hInOne : ∀ i < d,
      evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
          (buildInSectorPure d (linkListOf T' D0) i rules319.toList).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
          (buildInSectorPure d (linkListOf T' D0) i rules319.toList).2 =
        outTransfer319 T' (dartW T' D0 i) := by
    intro i hi
    apply buildInSectorPure_eval_eq D0 d (linkListOf T' D0) id i rules319.toList
    intro p hp
    exact fitRulePure_incoming_iff htri hmin D0 d (linkListOf T' D0) id i
      hd5 hd20 hi hLenL hLink59 rfl
      (fun ⟨_, _⟩ => ⟨rfl, fun r hr => by
        have hmod : (i + r) % d < d := Nat.mod_lt _ (by omega)
        unfold linkListOf; rw [list_map_range_getD_586 _ hmod, oneRing_mod]; rfl⟩)
      rfl
      (by
        dsimp only [id]
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 2 < d by omega),
              Nat.mod_eq_of_lt (show d - 1 < d by omega),
              show d - 1 + d - 1 = (d - 2) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show d - 2 < d by omega)]
        · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show i - 1 < d by omega)]
          congr 1; omega)
      rfl
      (by dsimp only [id]; rw [Nat.add_mod ((i + 1) % _), Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega])
      (fun u hu => by
        have hu_lt : u < d := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          · exact Nat.mod_lt _ (by omega)
          · exact Nat.mod_lt _ (by omega)
          · exact hi
          · exact Nat.mod_lt _ (by omega)
          · exact Nat.mod_lt _ (by omega)
        exact list_map_range_getD_586 _ hu_lt)
      (Route2Sub583.rules319_mem_valid p hp)
  have hInAll : ∀ (is : List ℕ), (∀ i ∈ is, i < d) →
      evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
          (buildInAllGen rules319.toList d (linkListOf T' D0) is).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
          (buildInAllGen rules319.toList d (linkListOf T' D0) is).2 =
        (is.map (fun i => outTransfer319 T' (dartW T' D0 i))).foldr (· + ·) 0 := by
    intro is his; induction is with
    | nil => simp [buildInAllGen, evalInstList]
    | cons i rest ih =>
      have h1 := hInOne i (his i List.mem_cons_self)
      have h2 := ih (fun j hj => his j (List.mem_cons_of_mem _ hj))
      rw [List.map_cons, List.foldr_cons]
      exact evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _
        (buildInAllGen.eq_2 rules319.toList d (linkListOf T' D0) i rest) h1 h2
  have hInEq := hInAll (List.range d) (fun i hi => List.mem_range.mp hi)
  rw [list_foldr_map_range_eq_sum_586] at hInEq
  unfold buildUbGen
  by_cases hd8 : d ≤ 8
  · have hcondT : (5 ≤ d && d ≤ 8) = true := by simp [hd5, hd8]
    simp only [hcondT, ite_true]
    have hOutEq :
        evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
            (buildOutAllPure d (linkListOf T' D0) rules319.toList).1 -
          evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
            (buildOutAllPure d (linkListOf T' D0) rules319.toList).2 =
          - ∑ i ∈ Finset.range d, outTransfer319 T' ((⇑T'.rotation.next)^[i] D0) := by
      have hGen : ∀ ps : List Part3B, (∀ p ∈ ps, validRulePure p = true) →
          evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
              (buildOutAllPure d (linkListOf T' D0) ps).1 -
            evalInstList (assignOf T' D0 (linkListOf T' D0) d id)
              (buildOutAllPure d (linkListOf T' D0) ps).2 =
            - ∑ i ∈ Finset.range d, outTransferList T' ((⇑T'.rotation.next)^[i] D0) ps := by
        intro ps hps; induction ps with
        | nil => simp [buildOutAllPure, evalInstList, outTransferList]
        | cons p rest ih =>
          have h1 := buildOutSectorPure_eval_eq htri hmin D0 (hps p List.mem_cons_self)
            (List.range d) (fun i hi => List.mem_range.mp hi)
          dsimp only at h1
          have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
          rw [list_foldr_map_range_eq_sum_586] at h1
          have h3 := evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _
            (buildOutAllPure.eq_2 d (linkListOf T' D0) p rest) h1 h2
          rw [h3]
          have hsum : ∑ i ∈ Finset.range d, outTransferList T' ((⇑T'.rotation.next)^[i] D0) (p :: rest) =
              (∑ i ∈ Finset.range d, ruleTerm T' ((⇑T'.rotation.next)^[i] D0) p) +
              (∑ i ∈ Finset.range d, outTransferList T' ((⇑T'.rotation.next)^[i] D0) rest) := by
            rw [← Finset.sum_add_distrib]; rfl
          rw [hsum]; omega
      exact hGen rules319.toList Route2Sub583.rules319_mem_valid
    have hUb := evalInstList_eq_of_pair_eq_586 _ _ _ _ _ _ rfl hOutEq hInEq
    dsimp only [d] at hUb ⊢; omega
  · have hcondF : (5 ≤ d && d ≤ 8) = false := by simp [hd8]
    simp only [hcondF, Bool.false_eq_true, ite_false, List.nil_append]
    have hOut0 : (∑ i ∈ Finset.range d, outTransfer319 T' ((⇑T'.rotation.next)^[i] D0)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply outTransfer319_eq_zero_of_deg_gt_8; rw [iterate_next_fst]; omega
    dsimp only [d] at hInEq hOut0 ⊢; omega

private theorem list_len7_eq {l : List ℕ} (hlen : l.length = 7) :
    l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen; rfl

private theorem checkOneEmb583_sound {d : ℕ} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    {e : DampedB2Core.EmbWildItem} (hAct : isActive583 e.1 = true)
    (hchk : checkOneEmb583 d e = true)
    {link : List ℕ} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : ℕ → ℕ} (heval : DampedB2Core.evalCondIv (DampedB2Core.valAt d link α) (DampedB2Core.reqsOfEmbItem e) = true) :
    ∃ reqs, verifyEmbPure d link VerifiedRot583.activeCfgs583 (DampedB2Core.toEmbCert e) = some reqs ∧
      ∀ vc gr, (vc, gr) ∈ reqs → α vc = gr := by
  unfold checkOneEmb583 at hchk
  by_cases h633 : e.1 = 633
  · simp only [Nat.beq_eq.mpr h633, ite_true, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    have hreqEq : DampedB2Core.reqsOfEmbItem dcSuperTopoEmb =
        [(0, 5, 5), (3, 6, 6), (4, 7, 7), (5, 6, 6), (6, 7, 7), (10, 5, 5), (13, 5, 5), (26, 5, 5)] := rfl
    rw [hreqEq, DampedB2Core.evalCondIv_iff_all] at heval
    have hc0 := heval (0, 5, 5) (by simp)
    have hc3 := heval (3, 6, 6) (by simp)
    have hc4 := heval (4, 7, 7) (by simp)
    have hc5 := heval (5, 6, 6) (by simp)
    have hc6 := heval (6, 7, 7) (by simp)
    have hc10 := heval (10, 5, 5) (by simp)
    have hc13 := heval (13, 5, 5) (by simp)
    have hc26 := heval (26, 5, 5) (by simp)
    dsimp only at hc0 hc3 hc4 hc5 hc6 hc10 hc13 hc26
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc0
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc3
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc4
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc5
    rw [DampedB2Core.valAt_spoke hlen (by decide)] at hc6
    have hv10 : DampedB2Core.valAt 7 link α 10 = α 103 := rfl
    have hv13 : DampedB2Core.valAt 7 link α 13 = α 106 := rfl
    have hv26 : DampedB2Core.valAt 7 link α 26 = α 212 := rfl
    rw [hv10] at hc10; rw [hv13] at hc13; rw [hv26] at hc26
    have hlEq : link = [5, link.getD 1 0, link.getD 2 0, 6, 7, 6, 7] := by
      have h7 := list_len7_eq hlen
      have e0 : link.getD 0 0 = 5 := by omega
      have e3 : link.getD 3 0 = 6 := by omega
      have e4 : link.getD 4 0 = 7 := by omega
      have e5 : link.getD 5 0 = 6 := by omega
      have e6 : link.getD 6 0 = 7 := by omega
      rw [e0, e3, e4, e5, e6] at h7; exact h7
    have h1b := h59 1 (by decide)
    have h2b := h59 2 (by decide)
    refine ⟨[(106, 5), (103, 5), (212, 5)], ?_, ?_⟩
    · rw [hlEq]
      exact VerifiedRot583.dcSuper_verifyEmbPure_of_bounds h1b.1 h1b.2 h2b.1 h2b.2
    · intro vc gr hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have hbeqF : Nat.beq e.1 633 = false := Bool.eq_false_iff.mpr fun hc => h633 (Nat.eq_of_beq_eq_true hc)
    simp only [hbeqF, Bool.false_eq_true, ite_false] at hchk
    have hlt633 : e.1 < 633 := by
      unfold DampedB2Core.checkOneEmbTrie at hchk
      rcases e with ⟨cid, _, _, _, _, _⟩
      rw [Bool.and_eq_true] at hchk
      exact Nat.blt_eq.mp hchk.1
    obtain ⟨reqPure, hpure, hαSat⟩ := DampedB2Core.checkOneEmbTrie_sound hd5 hd14 hchk hlen h59 heval
    have hcidEq : (DampedB2Core.toEmbCert e).cfgId = e.1 := by rcases e with ⟨_, _, _, _, _, _⟩; rfl
    refine ⟨reqPure, ?_, hαSat⟩
    exact VerifiedRot583.verifyEmbPure_activeCfgs583_of_activeCfgs633
      (hcidEq ▸ hlt633) (hcidEq ▸ hAct) hpure

private theorem embPure_active583_of_evalCondIvDihV {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {d : ℕ} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (embs : List DampedB2Core.EmbWildItem)
    (hEmbs583 : checkEmbsActive583 d embs = true)
    {eid rot : ℕ} {isRev : Bool}
    (heid : eid < embs.length) (hrot : rot < d)
    (hevalDih : DampedB2Core.evalCondIvDihV d rot isRev
      (DampedB2Core.valAt d (linkListOf T' D0) (assignOf T' D0 (linkListOf T' D0) d id))
      (DampedB2Core.reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true) :
    ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
      ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
        T''.graph.degree D'.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive583 ec.cfgId = true ∧
          verifyEmbPure (T''.graph.degree D'.fst)
            ((List.range (T''.graph.degree D'.fst)).map fun j =>
              min (T''.graph.degree (oneRing T'' D' j)) 9)
            VerifiedRot583.activeCfgs583 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
  have hAll583 := Route2Sub583.checkEmbsActive583_sound hEmbs583
  let e := embs.getD eid (0, [], false, [], [], [])
  have heMem : e ∈ embs := by
    simp only [e, List.getD, List.getElem?_eq_getElem heid, Option.getD_some]
    exact List.getElem_mem heid
  obtain ⟨heAct1, hchkE⟩ := hAll583 e heMem
  have heActive : isActive583 (DampedB2Core.toEmbCert e).cfgId = true := by
    rcases e with ⟨_, _, _, _, _, _⟩; exact heAct1
  let v0 := DampedB2Core.valAt d (linkListOf T' D0) (assignOf T' D0 (linkListOf T' D0) d id)
  have hlen0 : (linkListOf T' D0).length = d := by simp [linkListOf, hdEq]
  have hlink0_get : ∀ u < d, (linkListOf T' D0).getD u 0 = clampedDeg T' (oneRing T' D0 u) := by
    intro u hu; unfold linkListOf; rw [hdEq]; exact list_map_range_getD_586 _ hu
  have hv0_sp : ∀ u < d, v0 u = clampedDeg T' (oneRing T' D0 u) := by
    intro u hu; dsimp only [v0]; rw [DampedB2Core.valAt_spoke hlen0 hu, hlink0_get u hu]
  have hv0_hat : ∀ i < d, v0 (d + i) = clampedDeg T' (rotW T' D0 ((i + 1) % d) 2) := by
    intro i hi
    have hlt2 : d + i < 2 * d := by omega
    have hnotd : ¬ (d + i < d) := by omega
    dsimp only [v0]; unfold DampedB2Core.valAt
    simp only [hnotd, hlt2, ite_false, ite_true, Nat.add_sub_cancel_left]
    unfold assignOf varVert; rw [ite_eq_left (by omega)]
    dsimp only [id]; rw [show 100 + i - 100 = i by omega, hdEq]
  have hv0_fan : ∀ i < d, ∀ r < 3,
      v0 (2 * d + 3 * i + r) = clampedDeg T' (rotW T' D0 i
        (if r = 0 then 3 else if r = 1 then 4 else T'.graph.degree (oneRing T' D0 i) - 3)) := by
    intro i hi r hr
    have h1 : ¬ (2 * d + 3 * i + r < d) := by omega
    have h2 : ¬ (2 * d + 3 * i + r < 2 * d) := by omega
    have h3 : 2 * d + 3 * i + r < 5 * d := by omega
    dsimp only [v0]; unfold DampedB2Core.valAt
    simp only [h1, h2, h3, ite_false, ite_true]
    rw [show 2 * d + 3 * i + r - 2 * d = 3 * i + r by omega]
    unfold assignOf varVert; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only [id]
    rw [show 200 + (3 * i + r) - 200 = 3 * i + r by omega, show (3 * i + r) / 3 = i by omega, show (3 * i + r) % 3 = r by omega]
  let er : T'.Dart := (⇑T'.rotation.next)^[rot] D0
  have her_fst : er.fst = D0.fst := iterate_next_fst T' rot D0
  have her_deg : T'.graph.degree er.fst = d := by rw [her_fst, hdEq]
  have finishDih : ∀ (T'' : SphericalMap m) (hT'' : T'' = T ∨ T'' = T.mirror)
      (hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
      T''.graph.degree D'.fst = d →
      (∀ k tk, DampedB2Core.dihB2CoordV d rot isRev v0 k = some tk →
        DampedB2Core.valAt d (linkListOf T'' D') (assignOf T'' D' (linkListOf T'' D') d id) k = v0 tk) →
      ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
        ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
          T''.graph.degree D'.fst ≤ 14 ∧
          ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
            isActive583 ec.cfgId = true ∧
            verifyEmbPure (T''.graph.degree D'.fst)
              ((List.range (T''.graph.degree D'.fst)).map fun j =>
                min (T''.graph.degree (oneRing T'' D' j)) 9)
              VerifiedRot583.activeCfgs583 ec = some reqs ∧
            ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
    intro T'' hT'' hI6'' D' hdeg' hvalEq
    have hlen' : (linkListOf T'' D').length = d := by simp [linkListOf, hdeg']
    have h59' : ∀ u < d, 5 ≤ (linkListOf T'' D').getD u 0 ∧ (linkListOf T'' D').getD u 0 ≤ 9 := by
      intro u hu
      have hu' : u < (linkListOf T'' D').length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
      simpa [linkListOf, hdeg'] using clampedDeg_bounds hI6''.minDeg (oneRing T'' D' u)
    let α' := assignOf T'' D' (linkListOf T'' D') d id
    have heval' : DampedB2Core.evalCondIv (DampedB2Core.valAt d (linkListOf T'' D') α')
        (DampedB2Core.reqsOfEmbItem e) = true := by
      have hgen : ∀ cs : List DampedB2Core.CondIv,
          DampedB2Core.evalCondIvDihV d rot isRev v0 cs = true →
          DampedB2Core.evalCondIv (DampedB2Core.valAt d (linkListOf T'' D') α') cs = true := by
        intro cs; induction cs with
        | nil => intro _; rfl
        | cons c rest ih =>
          rcases c with ⟨k, clo, chi⟩; intro hc
          unfold DampedB2Core.evalCondIvDihV at hc
          cases hcd : DampedB2Core.dihB2CoordV d rot isRev v0 k with
          | none => rw [hcd] at hc; cases hc
          | some tk =>
            rw [hcd] at hc; unfold DampedB2Core.evalCondIv; rw [hvalEq k tk hcd]
            by_cases hsat : (Nat.ble clo (v0 tk) && Nat.ble (v0 tk) chi) = true
            · simp only [hsat, ite_true] at hc ⊢; exact ih hc
            · have hf : (Nat.ble clo (v0 tk) && Nat.ble (v0 tk) chi) = false := Bool.eq_false_iff.mpr hsat
              simp [hf] at hc
      exact hgen _ hevalDih
    obtain ⟨reqPure, hpure583, hαSat⟩ := checkOneEmb583_sound hd5 hd14 heAct1 hchkE hlen' h59' heval'
    have hSatPure : ∀ vc degReq, (vc, degReq) ∈ reqPure → b2VarDeg T'' D' vc = degReq := by
      intro vc degReq hmemP
      have hαEq : α' vc = degReq := hαSat vc degReq hmemP
      obtain ⟨hvcRange, _, hdeg8⟩ := verifyEmbPure_req_bounds_586 (by omega) hpure583 hmemP
      have hminEq : α' vc = min (walkB2VarDeg T'' D' vc) 9 :=
        assignOf_id_eq_walkB2VarDeg T'' D' (linkListOf T'' D') d hvcRange
      have hwEq : walkB2VarDeg T'' D' vc = b2VarDeg T'' D' vc := rfl
      rw [hminEq, hwEq] at hαEq; omega
    refine ⟨T'', hT'', hI6'', D', by omega, DampedB2Core.toEmbCert e, reqPure, heActive, ?_, hSatPure⟩
    simpa [hdeg', linkListOf, clampedDeg] using hpure583
  cases isRev with
  | false =>
    apply finishDih T' hT'Choice hI6' er her_deg
    have hlenE : (linkListOf T' er).length = d := by simp [linkListOf, her_deg]
    have honeR : ∀ i < d, oneRing T' er i = oneRing T' D0 (DampedB2Core.dihIdxFast d rot false i) := by
      intro i hi
      rw [oneRing_iter_dart, ← oneRing_mod T' D0 (i + rot), hdEq]
      congr 1; rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot false hi]; rfl
    have hrotR : ∀ i < d, ∀ r, rotW T' er i r = rotW T' D0 (DampedB2Core.dihIdxFast d rot false i) r := by
      intro i hi r
      rw [rotW_iter_dart_586, ← rotW_mod_586 T' D0 (i + rot) r, hdEq]
      congr 1; rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot false hi]; rfl
    intro k tk hcd
    unfold DampedB2Core.dihB2CoordV at hcd
    by_cases hk1 : k < d
    · simp only [Nat.blt_eq.mpr hk1, ite_true, Option.some.injEq] at hcd
      subst hcd
      have htk : DampedB2Core.dihIdxFast d rot false k < d := DampedB2Core.dihIdxFast_lt (by omega) hrot false hk1
      rw [DampedB2Core.valAt_spoke hlenE hk1, hv0_sp _ htk]
      unfold linkListOf; rw [her_deg, list_map_range_getD_586 _ hk1, honeR k hk1]
    · have hk1f : Nat.blt k d = false := Bool.eq_false_iff.mpr fun hc => hk1 (Nat.blt_eq.mp hc)
      simp only [hk1f, Bool.false_eq_true, ite_false] at hcd
      by_cases hk2 : k < 2 * d
      · simp only [Nat.blt_eq.mpr hk2, ite_true, Option.some.injEq] at hcd
        subst hcd
        obtain ⟨i, rfl⟩ : ∃ i, k = d + i := ⟨k - d, by omega⟩
        have hi : i < d := by omega
        have hiSub : d + i - d = i := by omega
        rw [hiSub]
        have hi' : DampedB2Core.dihIdxFast d rot false i < d := DampedB2Core.dihIdxFast_lt (by omega) hrot false hi
        rw [hv0_hat _ hi']
        have hnotd : ¬ (d + i < d) := by omega
        have hlt2 : d + i < 2 * d := by omega
        unfold DampedB2Core.valAt; simp only [hnotd, hlt2, ite_false, ite_true, Nat.add_sub_cancel_left]
        unfold assignOf varVert; rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h]
        dsimp only [id]; rw [show 100 + i - 100 = i by omega, her_deg]
        rw [rotW_iter_dart_586, ← rotW_mod_586 T' D0 ((i + 1) % d + rot) 2, hdEq]
        congr 2
        rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot false hi]
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      · have hk2f : Nat.blt k (2 * d) = false := Bool.eq_false_iff.mpr fun hc => hk2 (Nat.blt_eq.mp hc)
        simp only [hk2f, Bool.false_eq_true, ite_false] at hcd
        by_cases hk3 : k < 5 * d
        · simp only [Nat.blt_eq.mpr hk3, ite_true, Bool.not_false, Option.some.injEq] at hcd
          obtain ⟨hdiv, hmod⟩ := divMod3Fast_spec_586 (k - 2 * d)
          rcases hdm : DampedB2Core.divMod3Fast (k - 2 * d) with ⟨i, r⟩
          rw [hdm] at hdiv hmod hcd; dsimp only at hdiv hmod hcd
          subst hcd
          have hi : i < d := by omega
          have hr : r < 3 := by omega
          have hni : DampedB2Core.dihIdxFast d rot false i < d := DampedB2Core.dihIdxFast_lt (by omega) hrot false hi
          have hkeq : k = 2 * d + 3 * i + r := by omega
          rw [hkeq, hv0_fan _ hni r hr]
          have h1 : ¬ (2 * d + 3 * i + r < d) := by omega
          have h2 : ¬ (2 * d + 3 * i + r < 2 * d) := by omega
          have h3 : 2 * d + 3 * i + r < 5 * d := by omega
          unfold DampedB2Core.valAt; simp only [h1, h2, h3, ite_false, ite_true]
          have hsub : 2 * d + 3 * i + r - 2 * d = 3 * i + r := by omega
          rw [hsub]; unfold assignOf varVert
          rw [ite_eq_right_iff.mpr fun h => absurd h (by omega),
              ite_eq_left_iff.mpr fun h => absurd (by omega) h]
          dsimp only [id]
          have hsub2 : 200 + (3 * i + r) - 200 = 3 * i + r := by omega
          have hdiv2 : (3 * i + r) / 3 = i := by omega
          have hmod2 : (3 * i + r) % 3 = r := by omega
          have hdegR : T'.graph.degree (oneRing T' er i) =
              T'.graph.degree (oneRing T' D0 (DampedB2Core.dihIdxFast d rot false i)) :=
            congrArg (fun x => T'.graph.degree x) (honeR i hi)
          rw [hsub2, hdiv2, hmod2, hdegR, hrotR i hi]
        · have hk3f : Nat.blt k (5 * d) = false := Bool.eq_false_iff.mpr fun hc => hk3 (Nat.blt_eq.mp hc)
          simp [hk3f] at hcd
  | true =>
    have hT'MChoice : T'.mirror = T ∨ T'.mirror = T.mirror := by
      rcases hT'Choice with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (sphericalMap_mirror_mirror_586 T)
    have hI6'M : ClaimGlue.Internally6 T'.mirror := by
      rcases hT'Choice with rfl | rfl
      · exact hInt6M
      · rw [sphericalMap_mirror_mirror_586 T]; exact hInt6
    let erM : T'.mirror.Dart := toMirrorDart T' er
    have herM_deg : T'.mirror.graph.degree erM.fst = d := by
      change T'.graph.degree er.fst = d; exact her_deg
    apply finishDih T'.mirror hT'MChoice hI6'M erM herM_deg
    have hlenM : (linkListOf T'.mirror erM).length = d := by
      unfold linkListOf; rw [herM_deg]; simp
    have hcl : ∀ x, clampedDeg T'.mirror x = clampedDeg T' x := fun _ => rfl
    have hdegM : ∀ x, T'.mirror.graph.degree x = T'.graph.degree x := fun _ => rfl
    have hModMirr : ∀ i < d, ((d - i % d) % d + rot) % d = DampedB2Core.dihIdxFast d rot true i := by
      intro i hi
      rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot true hi, Nat.mod_eq_of_lt hi]
      by_cases hi0 : i = 0
      · subst hi0; simp [Nat.mod_eq_of_lt hrot]
      · rw [Nat.mod_eq_of_lt (show d - i < d by omega)]; congr 1; omega
    have honeM : ∀ i < d, oneRing T'.mirror erM i = oneRing T' D0 (DampedB2Core.dihIdxFast d rot true i) := by
      intro i hi
      rw [oneRing_mirror, her_deg, oneRing_iter_dart, ← oneRing_mod T' D0, hdEq, hModMirr i hi]
    intro k tk hcd
    unfold DampedB2Core.dihB2CoordV at hcd
    by_cases hk1 : k < d
    · simp only [Nat.blt_eq.mpr hk1, ite_true, Option.some.injEq] at hcd
      subst hcd
      have htk : DampedB2Core.dihIdxFast d rot true k < d := DampedB2Core.dihIdxFast_lt (by omega) hrot true hk1
      rw [DampedB2Core.valAt_spoke hlenM hk1, hv0_sp _ htk]
      unfold linkListOf; rw [herM_deg, list_map_range_getD_586 _ hk1, hcl, honeM k hk1]
    · have hk1f : Nat.blt k d = false := Bool.eq_false_iff.mpr fun hc => hk1 (Nat.blt_eq.mp hc)
      simp only [hk1f, Bool.false_eq_true, ite_false] at hcd
      by_cases hk2 : k < 2 * d
      · simp only [Nat.blt_eq.mpr hk2, ite_true, Option.some.injEq] at hcd
        subst hcd
        obtain ⟨i, rfl⟩ : ∃ i, k = d + i := ⟨k - d, by omega⟩
        have hi : i < d := by omega
        have hiSub : d + i - d = i := by omega
        rw [hiSub]
        have hi1Mod : (if Nat.beq (i + 1) d = true then 0 else i + 1) = (i + 1) % d := by
          by_cases h : i + 1 = d
          · rw [Nat.beq_eq.mpr h]; simp [h]
          · have hf : Nat.beq (i + 1) d = false := Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)
            simp [hf, Nat.mod_eq_of_lt (show i + 1 < d by omega)]
        have hi' : DampedB2Core.dihIdxFast d rot true ((i + 1) % d) < d :=
          DampedB2Core.dihIdxFast_lt (by omega) hrot true (Nat.mod_lt _ (by omega))
        rw [hi1Mod, hv0_hat _ hi']
        have hnotd : ¬ (d + i < d) := by omega
        have hlt2 : d + i < 2 * d := by omega
        unfold DampedB2Core.valAt; simp only [hnotd, hlt2, ite_false, ite_true, Nat.add_sub_cancel_left]
        unfold assignOf varVert; rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h]
        dsimp only [id]; rw [show 100 + i - 100 = i by omega, herM_deg, hcl]
        have hrm := rotW_mirror T' er ((i + 1) % d) 2
        dsimp only at hrm; rw [her_deg] at hrm
        set sj' := (d - (i + 1) % d % d) % d
        set g := T'.graph.degree (oneRing T' er sj')
        have hg5 : 5 ≤ g := hI6'.minDeg _
        have hmod2 : (g - 2 % g) % g = g - 2 := by
          rw [Nat.mod_eq_of_lt (show 2 < g by omega), Nat.mod_eq_of_lt (show g - 2 < g by omega)]
        change rotW T'.mirror erM ((i + 1) % d) 2 = rotW T' er sj' ((g - 2 % g) % g) at hrm
        rw [hrm, hmod2, ← rotW_shared_apex hI6'.triangulated er sj' (by omega) (by omega), her_deg,
            rotW_iter_dart_586, ← rotW_mod_586 T' D0 ((sj' + 1) % d + rot) 2, hdEq]
        congr 2
        rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot true (Nat.mod_lt _ (by omega)), Nat.mod_mod]
        have hmodA : ((sj' + 1) % d + rot) % d = ((rot + d - (i + 1) % d) % d + 1) % d := by
          dsimp only [sj']
          have hlt : (i + 1) % d < d := Nat.mod_lt _ (by omega)
          rw [Nat.mod_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, Nat.mod_add_mod]
          congr 1; omega
        exact hmodA
      · have hk2f : Nat.blt k (2 * d) = false := Bool.eq_false_iff.mpr fun hc => hk2 (Nat.blt_eq.mp hc)
        simp only [hk2f, Bool.false_eq_true, ite_false] at hcd
        by_cases hk3 : k < 5 * d
        · simp only [Nat.blt_eq.mpr hk3, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hcd
          obtain ⟨hdiv, hmod⟩ := divMod3Fast_spec_586 (k - 2 * d)
          rcases hdm : DampedB2Core.divMod3Fast (k - 2 * d) with ⟨i, r⟩
          rw [hdm] at hdiv hmod hcd; dsimp only at hdiv hmod hcd
          have hi : i < d := by omega
          have hr : r < 3 := by omega
          let ni := DampedB2Core.dihIdxFast d rot true i
          have hni : ni < d := DampedB2Core.dihIdxFast_lt (by omega) hrot true hi
          change (if (Nat.ble 6 (v0 ni) && Nat.ble (v0 ni) 8 && Nat.blt (r + 5) (v0 ni)) = true then
                    some (2 * d + 3 * ni + (v0 ni - 6 - r))
                  else none) = some tk at hcd
          by_cases hcond : (Nat.ble 6 (v0 ni) && Nat.ble (v0 ni) 8 && Nat.blt (r + 5) (v0 ni)) = true
          · simp only [hcond, ite_true, Option.some.injEq] at hcd
            subst hcd
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
            obtain ⟨⟨hg6, hg8⟩, hrLt⟩ := hcond
            have hdegTrue : T'.graph.degree (oneRing T' D0 ni) = v0 ni :=
              deg_eq_of_clampedDeg_le_8 (hv0_sp ni hni).symm hg8
            let r' := v0 ni - 6 - r
            have hr' : r' < 3 := by omega
            have hkeq : k = 2 * d + 3 * i + r := by omega
            rw [hkeq, hv0_fan ni hni r' hr']
            have h1 : ¬ (2 * d + 3 * i + r < d) := by omega
            have h2 : ¬ (2 * d + 3 * i + r < 2 * d) := by omega
            have h3 : 2 * d + 3 * i + r < 5 * d := by omega
            unfold DampedB2Core.valAt; simp only [h1, h2, h3, ite_false, ite_true]
            have hsub : 2 * d + 3 * i + r - 2 * d = 3 * i + r := by omega
            rw [hsub]; unfold assignOf varVert
            rw [ite_eq_right_iff.mpr fun h => absurd h (by omega),
                ite_eq_left_iff.mpr fun h => absurd (by omega) h]
            dsimp only [id]
            have hsub2 : 200 + (3 * i + r) - 200 = 3 * i + r := by omega
            have hdiv2 : (3 * i + r) / 3 = i := by omega
            have hmod2 : (3 * i + r) % 3 = r := by omega
            rw [hsub2, hdiv2, hmod2, hcl, hdegM, honeM i hi, hdegTrue]
            have hrm := rotW_mirror T' er i (if r = 0 then 3 else if r = 1 then 4 else v0 ni - 3)
            dsimp only at hrm; rw [her_deg] at hrm
            have hRingEq : oneRing T' er ((d - i % d) % d) = oneRing T' D0 ni := by
              rw [oneRing_iter_dart, ← oneRing_mod T' D0, hdEq, hModMirr i hi]
            have hRotEq : ∀ s, rotW T' er ((d - i % d) % d) s = rotW T' D0 ni s := by
              intro s; rw [rotW_iter_dart_586, ← rotW_mod_586 T' D0, hdEq, hModMirr i hi]
            change rotW T'.mirror erM i (if r = 0 then 3 else if r = 1 then 4 else v0 ni - 3) = _ at hrm
            rw [hrm, hRingEq, hdegTrue, hRotEq]
            have hsEq : (v0 ni - (if r = 0 then 3 else if r = 1 then 4 else v0 ni - 3) % v0 ni) % v0 ni =
                (if r' = 0 then 3 else if r' = 1 then 4 else v0 ni - 3) := by
              rcases (show v0 ni = 6 ∨ v0 ni = 7 ∨ v0 ni = 8 by omega) with h6 | h7 | h8
              · have hr0 : r = 0 := by omega
                subst hr0; simp only [r', h6]; decide
              · rcases (show r = 0 ∨ r = 1 by omega) with hr0 | hr1
                · subst hr0; simp only [r', h7]; decide
                · subst hr1; simp only [r', h7]; decide
              · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr1 | hr2
                · subst hr0; simp only [r', h8]; decide
                · subst hr1; simp only [r', h8]; decide
                · subst hr2; simp only [r', h8]; decide
            rw [hsEq]
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ite_false] at hcd; cases hcd
        · have hk3f : Nat.blt k (5 * d) = false := Bool.eq_false_iff.mpr fun hc => hk3 (Nat.blt_eq.mp hc)
          simp [hk3f] at hcd


/-- Per-degree pure-kernel (`by decide +kernel`) signed Circular DP certificate for `583` configs (`rules319`). -/
structure DegreeCert583 (d : ℕ) where
  outPos : List DampedB2Core.OutRule
  outNegClq : List DampedB2Core.InClique
  posTbl : PosSubTable
  negTbl : NegSubTable
  embs : List DampedB2Core.EmbWildItem
  outPos_ok : ((if 7 ≤ d then outPos319 d else outPos281 d) == outPos) = true
  outNegClq_ok : (outNegClq281 d == outNegClq) = true
  posTbl_ok : beqPosSubTable (if 7 ≤ d then buildPosSubTable319 d else buildPosSubTable281 d) posTbl = true
  negTbl_ok : beqNegSubTable (buildNegSubTable281 d) negTbl = true
  ok_embs : checkEmbsActive583 d embs = true
  ok_dp : checkDegSignedDP d outPos outNegClq posTbl negTbl embs = true

theorem exists_active583_embPure_of_deg {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {d : ℕ} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (hCanon : isCanonLinkPure (linkListOf T' D0) = true)
    (hPos : 0 < 20 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_319 T') D0.fst)
    (cert : DegreeCert583 d) :
    ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
      ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
        T''.graph.degree D'.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive583 ec.cfgId = true ∧
          verifyEmbPure (T''.graph.degree D'.fst)
            ((List.range (T''.graph.degree D'.fst)).map fun j =>
              min (T''.graph.degree (oneRing T'' D' j)) 9)
            VerifiedRot583.activeCfgs583 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
  have hlen0 : (linkListOf T' D0).length = d := by simp [linkListOf, hdEq]
  have h59_0 : ∀ u < d, 5 ≤ (linkListOf T' D0).getD u 0 ∧ (linkListOf T' D0).getD u 0 ≤ 9 := by
    intro u hu
    have hu' : u < (linkListOf T' D0).length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
    simpa [linkListOf, hdEq] using clampedDeg_bounds hI6'.minDeg (oneRing T' D0 u)
  by_cases hd7 : 7 ≤ d
  · have hNet := dartNet319_eq_buildUbGen hI6'.triangulated hI6'.minDeg D0 (by omega)
    dsimp only at hNet; rw [hdEq] at hNet hPos
    have hPosUb : 0 < 20 * (6 - (d : ℤ)) +
        (DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules319.toList d (linkListOf T' D0)).1 -
         DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules319.toList d (linkListOf T' D0)).2) := by
      rw [← hNet]; exact hPos
    have houtP : (outPos319 d == cert.outPos) = true := by simpa [hd7] using cert.outPos_ok
    have hposT : beqPosSubTable (buildPosSubTable319 d) cert.posTbl = true := by simpa [hd7] using cert.posTbl_ok
    obtain ⟨eid, heid, rot, hrot, isRev, hevalDih⟩ :=
      Route2Sub583.signedH9_extract_319 hd7 hd14
        cert.outPos cert.outNegClq cert.posTbl cert.negTbl cert.embs
        houtP cert.outNegClq_ok hposT cert.negTbl_ok cert.ok_dp
        hlen0 h59_0 hCanon (assignOf_bounds hI6'.minDeg D0 (linkListOf T' D0) d id) hPosUb
    exact embPure_active583_of_evalCondIvDihV T hInt6 hInt6M T' hT'Choice hI6' D0 hdEq hd5 hd14
      cert.embs cert.ok_embs heid hrot hevalDih
  · have hlt7 : T'.graph.degree D0.fst < 7 := by omega
    have hEqNet := dartNet_φ319_eq_φ281_of_deg_lt_7 T' D0.fst hlt7
    rw [hEqNet] at hPos
    have hNet := dartNet281_eq_buildUbGen hI6'.triangulated hI6'.minDeg D0 (by omega)
    dsimp only at hNet; rw [hdEq] at hNet hPos
    have hPosUb : 0 < 20 * (6 - (d : ℤ)) +
        (DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules281.toList d (linkListOf T' D0)).1 -
         DampedB2Core.evalInstListLocal (assignOf T' D0 (linkListOf T' D0) d id)
            (buildUbGen rules281.toList d (linkListOf T' D0)).2) := by
      rw [← hNet]; exact hPos
    have houtP : (outPos281 d == cert.outPos) = true := by simpa [hd7] using cert.outPos_ok
    have hposT : beqPosSubTable (buildPosSubTable281 d) cert.posTbl = true := by simpa [hd7] using cert.posTbl_ok
    obtain ⟨eid, heid, rot, hrot, isRev, hevalDih⟩ :=
      SignedH9DP586.signedH9_extract hd5 hd14
        cert.outPos cert.outNegClq cert.posTbl cert.negTbl cert.embs
        houtP cert.outNegClq_ok hposT cert.negTbl_ok cert.ok_dp
        hlen0 h59_0 hCanon (assignOf_bounds hI6'.minDeg D0 (linkListOf T' D0) d id) hPosUb
    exact embPure_active583_of_evalCondIvDihV T hInt6 hInt6M T' hT'Choice hI6' D0 hdEq hd5 hd14
      cert.embs cert.ok_embs heid hrot hevalDih

theorem exists_active583_embPure_of_certs
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d)
    {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        T'.graph.degree D0.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          isActive583 ec.cfgId = true ∧
          verifyEmbPure (T'.graph.degree D0.fst)
            ((List.range (T'.graph.degree D0.fst)).map fun j =>
              min (T'.graph.degree (oneRing T' D0 j)) 9)
            VerifiedRot583.activeCfgs583 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr := by
  obtain ⟨T', hT'Choice, hI6', D0, hCanon, hPos⟩ := exists_canon_pos_dart_319 T hInt6 hInt6M
  obtain ⟨hd5, hd14⟩ := deg_le_14_of_pos_319 hI6' D0 hPos
  exact exists_active583_embPure_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 rfl hd5 hd14
    hCanon hPos (certs (T'.graph.degree D0.fst) hd5 hd14)

theorem embWitnessUnavoidable583_of_certs
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d) :
    VerifiedRot583.EmbWitnessUnavoidable583 := by
  intro m T hI6 hI6M
  obtain ⟨T', hT', _hI6', D0, hd14, ec, reqs, _hAct583, hpure, hreqs⟩ :=
    exists_active583_embPure_of_certs certs T hI6 hI6M
  have hd100 : T'.graph.degree D0.fst ≤ 100 := Nat.le_trans hd14 (by decide)
  rcases hT' with rfl | rfl
  · exact Or.inl ⟨D0, ec, reqs, hd100, hpure, hreqs⟩
  · exact Or.inr ⟨D0, ec, reqs, hd100, hpure, hreqs⟩

theorem four_color_spherical_of_signed583_dp
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d)
    {n : ℕ} (M : SphericalMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot583.four_color_spherical_of_embWitness583
    (embWitnessUnavoidable583_of_certs certs) M

theorem four_color_planeMap_of_signed583_dp
    (certs : ∀ d, 5 ≤ d → d ≤ 14 → DegreeCert583 d)
    {n : ℕ} (M : PlaneMap n) :
    M.graph.Colorable 4 :=
  VerifiedRot583.four_color_planeMap_of_embWitness583
    (embWitnessUnavoidable583_of_certs certs) M

end SimpleGraph.SphericalMap
