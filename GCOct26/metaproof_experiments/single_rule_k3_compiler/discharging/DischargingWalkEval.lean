import Window2BallRigidity
import SphericalKirchhoffKarp
import DischargingPure
import CertPure0
import DCheckMirror

/-!
# DischargingWalkEval: Skew-Symmetric `φ_281`, Mirror Invariance, Dihedral Canonicalization,
  and Exact Walk-Evaluation Equivalence on `SphericalMap`

Bridges geometric rotation walks on an `Internally6` `SphericalMap` directly to the pure symbolic
evaluators `DischargingPure.buildUbPure` and `DischargingPure.buildInSectorPure`:
1. Defines `b2VarDeg` (shared with `EmbWitnessToRotOcc.lean`) and `φ_281 : T.Dart → ℤ`.
2. Proves skew-symmetry (`φ_281_skew`) and mirror-invariance (`outTransfer_mirror`, `dartNet_φ281_mirror`).
3. Chooses a dihedral-canonical pair `(T', D0)` (`T' = T ∨ T' = T.mirror`) with `isCanonLinkPure = true`
   and positive discharged charge `2520 * (6 - d) + dartNet T' (φ_281 T') D0.fst > 0`.
4. Proves exact rule-evaluation equivalence (`fitRulePure_outgoing_iff`, `fitRulePure_incoming_iff`),
   yielding exact equalities for both `buildUbPure d linkL` and the 5-gram `W10` incoming sector.

Zero `sorry`, zero custom axioms.
-/

noncomputable section

namespace SimpleGraph.SphericalMap

open scoped BigOperators
open Finset Window2BallRigidity DischargingExec DischargingPure

attribute [local irreducible] DischargingExec.rules281 DischargingPure.mirrorPerm281

/-- Local 2-ball variable degree accessor on `(T', D0)` (definitionally equal to `b2VarDeg`). -/
noncomputable def walkB2VarDeg {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) (vc : ℕ) : ℕ :=
  let d := T'.graph.degree D0.fst
  if 100 ≤ vc ∧ vc < 200 then
    let i := vc - 100
    T'.graph.degree (Window2BallRigidity.rotW T' D0 ((i + 1) % d) 2)
  else
    let q := vc - 200
    let i := q / 3
    let k :=
      if q % 3 = 0 then 3
      else if q % 3 = 1 then 4
      else T'.graph.degree (Window2BallRigidity.oneRing T' D0 i) - 3
    T'.graph.degree (Window2BallRigidity.rotW T' D0 i k)

private theorem array_getD_toList {α : Type*} (xs : Array α) (i : ℕ) (d : α) :
    xs.getD i d = xs.toList.getD i d := by
  unfold Array.getD List.getD
  by_cases h : i < xs.size
  · have h' : i < xs.toList.length := by simpa using h
    simp [h, List.getElem?_eq_getElem h']
  · have h' : ¬ i < xs.toList.length := by simpa using h
    simp [h, List.getElem?_eq_none (Nat.not_lt.mp h')]

private theorem array_getD_eq_getElem {α : Type*} (xs : Array α) {i : ℕ} (hi : i < xs.size) (d : α) :
    xs.getD i d = xs[i] := by
  unfold Array.getD; simp [hi]

private theorem array_getD_mem_toList {α : Type*} (xs : Array α) {i : ℕ} (hi : i < xs.size) (d : α) :
    xs.getD i d ∈ xs.toList := by
  rw [array_getD_eq_getElem xs hi d]
  exact Array.getElem_mem_toList hi

private theorem toList_getElem!_eq_getD {α : Type*} [Inhabited α] (xs : Array α) {i : ℕ}
    (hi : i < xs.toList.length) :
    xs.toList[i]! = xs.getD i default := by
  have hi' : i < xs.size := by simpa using hi
  rw [array_getD_eq_getElem xs hi' default, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
  rfl

private theorem array_reverse_getD {α : Type*} (xs : Array α) {i : ℕ} (hi : i < xs.size) (d : α) :
    xs.reverse.getD i d = xs.getD (xs.size - 1 - i) d := by
  have hir : i < xs.reverse.size := by simpa using hi
  have hsub : xs.size - 1 - i < xs.size := by omega
  rw [array_getD_eq_getElem xs.reverse hir d, array_getD_eq_getElem xs hsub d, Array.getElem_reverse]

private theorem list_map_range_getD {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  unfold List.getD
  have hi' : i < ((List.range n).map f).length := by simp [hi]
  rw [List.getElem?_eq_getElem hi']
  simp

abbrev toMirrorDart {m : ℕ} (T : SphericalMap m) (e : T.Dart) : T.mirror.Dart :=
  ⟨e.toProd, e.adj⟩

/-! ## 1. `ruleFiresAtDart`, `outTransfer`, and Skew-Symmetric `φ_281` -/

noncomputable def clampedDeg {m : ℕ} (T : SphericalMap m) (v : Fin m) : ℕ :=
  min (T.graph.degree v) 9

theorem clampedDeg_bounds {m : ℕ} {T : SphericalMap m}
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (v : Fin m) :
    5 ≤ clampedDeg T v ∧ clampedDeg T v ≤ 9 := by
  unfold clampedDeg
  have := hmin v
  omega

theorem deg_eq_of_clampedDeg_le_8 {m : ℕ} {T : SphericalMap m} {v : Fin m} {k : ℕ}
    (h : clampedDeg T v = k) (hk : k ≤ 8) : T.graph.degree v = k := by
  unfold clampedDeg at h
  omega

noncomputable def subFiresAtSpoke {m : ℕ} (T : SphericalMap m) (e : T.Dart) (n j : ℕ)
    (s : Sub) : Bool :=
  let sj := (n - 2 + j) % n
  let x := oneRing T e sj
  s.sp.contains (clampedDeg T x) &&
  (s.hat.isFull || s.hat.contains (clampedDeg T (rotW T e sj 2))) &&
  (s.fans.toList.all Range.isFull ||
    (decide (T.graph.degree x = s.fans.size + 5) &&
     (List.range s.fans.size).all fun fi =>
       (s.fans.getD fi ⟨5, 9⟩).contains (clampedDeg T (rotW T e sj (3 + fi)))))

noncomputable def ruleFiresAtDart {m : ℕ} (T : SphericalMap m) (e : T.Dart) (p : Part3B) : Bool :=
  (p.nV == 0) &&
  decide (5 ≤ p.nU ∧ p.nU ≤ 8) &&
  decide (T.graph.degree e.fst = p.nU) &&
  (p.subsU.size == p.nU) &&
  (List.range p.nU).all fun j => subFiresAtSpoke T e p.nU j (p.subsU.getD j default)

noncomputable def ruleTerm {m : ℕ} (T : SphericalMap m) (e : T.Dart) (p : Part3B) : ℤ :=
  if ruleFiresAtDart T e p then p.weight else 0

noncomputable def outTransferList {m : ℕ} (T : SphericalMap m) (e : T.Dart) : List Part3B → ℤ
  | [] => 0
  | p :: ps => ruleTerm T e p + outTransferList T e ps

noncomputable def outTransfer {m : ℕ} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransferList T e rules281.toList

noncomputable def φ_281 {m : ℕ} (T : SphericalMap m) (e : T.Dart) : ℤ :=
  outTransfer T e.symm - outTransfer T e

theorem φ_281_skew {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    φ_281 T e.symm + φ_281 T e = 0 := by
  unfold φ_281
  rw [Dart.symm_symm]
  omega

private theorem outTransferList_eq_sum_fin {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    ∀ (ps : List Part3B),
      outTransferList T e ps = ∑ i : Fin ps.length, ruleTerm T e (ps.getD i.val default)
  | [] => by simp [outTransferList]
  | p :: rest => by
    rw [outTransferList, outTransferList_eq_sum_fin T e rest]
    symm
    change ∑ i : Fin (rest.length + 1), ruleTerm T e ((p :: rest).getD i.val default) = _
    rw [Fin.sum_univ_succ]
    rfl

private theorem outTransferList_arr_eq_finSum {m : ℕ} (T : SphericalMap m) (e : T.Dart)
    (arr : Array Part3B) (hszArr : arr.size = 281) :
    outTransferList T e arr.toList = ∑ i : Fin 281, ruleTerm T e (arr.getD i.val default) := by
  have hsz : arr.toList.length = 281 := by rw [Array.length_toList]; exact hszArr
  rw [outTransferList_eq_sum_fin T e arr.toList]
  refine Fintype.sum_equiv (finCongr hsz) _ _ (fun i => ?_)
  have heq := array_getD_toList arr i.val default
  exact congrArg (ruleTerm T e) heq.symm

theorem outTransfer_eq_finSum {m : ℕ} (T : SphericalMap m) (e : T.Dart) :
    outTransfer T e = ∑ i : Fin 281, ruleTerm T e (rules281.getD i.val default) := by
  have hszArr : rules281.size = 281 := by
    have hv := rules281_valid_ok
    simp only [checkRulesValid281, Bool.and_eq_true, beq_iff_eq] at hv
    exact hv.1
  exact outTransferList_arr_eq_finSum T e rules281 hszArr

/-! ## 2. Anchor Re-Indexing & Mirror Invariance of `ruleFiresAtDart` and `dartNet` -/

theorem oneRing_iter_dart {m : ℕ} (T : SphericalMap m) (D0 : T.Dart) (r k : ℕ) :
    oneRing T ((⇑T.rotation.next)^[r] D0) k = oneRing T D0 (k + r) := by
  rw [oneRing_eq_iter, oneRing_eq_iter, ← Function.iterate_add_apply]

theorem rotW_reanchor {m : ℕ} (T : SphericalMap m) (e e' : T.Dart) (b a r : ℕ)
    (hz : oneRing T e' a = oneRing T e b)
    (hfst : rotW T e b r = e'.fst) (k : ℕ) :
    rotW T e' a k = rotW T e b (k + r) := by
  have hd : dartW T e' a = (⇑T.rotation.next)^[r] (dartW T e b) := by
    rw [oneRing_dart_iter]
    apply Dart.ext; apply Prod.ext
    · exact hz
    · exact hfst.symm
  change oneRing T (dartW T e' a) k = oneRing T (dartW T e b) (k + r)
  rw [hd, oneRing_eq_iter, oneRing_eq_iter, ← Function.iterate_add_apply]

theorem oneRing_mirror {m : ℕ} (T : SphericalMap m) (e : T.Dart) (k : ℕ) :
    oneRing T.mirror (toMirrorDart T e) k =
      oneRing T e ((T.graph.degree e.fst - k % T.graph.degree e.fst) % T.graph.degree e.fst) := by
  set n := T.graph.degree e.fst
  have hn : 0 < n := (T.graph.degree_pos_iff_exists_adj e.fst).mpr ⟨e.snd, e.adj⟩
  obtain ⟨hp, _⟩ := orbitN (M := T) (v := e.fst) (d := n) rfl e rfl
  have hiter : ((⇑T.mirror.rotation.next)^[k % n] (toMirrorDart T e)) =
      (⇑T.rotation.next)^[(n - k % n) % n] e := by
    apply (Function.Injective.iterate T.rotation.next.injective (k % n))
    have hL : (⇑T.rotation.next)^[k % n] ((⇑T.rotation.next.symm)^[k % n] e) = e :=
      Function.RightInverse.iterate T.rotation.next.apply_symm_apply (k % n) e
    change (⇑T.rotation.next)^[k % n] ((⇑T.rotation.next.symm)^[k % n] e) = _
    rw [hL, ← Function.iterate_add_apply]
    by_cases hk0 : k % n = 0
    · simp [hk0]
    · have hlt : k % n < n := Nat.mod_lt _ hn
      rw [Nat.mod_eq_of_lt (show n - k % n < n by omega),
          show k % n + (n - k % n) = n by omega, hp]
  unfold oneRing
  change ((⇑T.mirror.rotation.next)^[k % n] (toMirrorDart T e)).snd =
    ((⇑T.rotation.next)^[((n - k % n) % n) % n] e).snd
  rw [Nat.mod_mod, hiter]

theorem rotW_mirror {m : ℕ} (T : SphericalMap m) (e : T.Dart) (sj r : ℕ) :
    let n := T.graph.degree e.fst
    let sj' := (n - sj % n) % n
    let g := T.graph.degree (oneRing T e sj')
    rotW T.mirror (toMirrorDart T e) sj r = rotW T e sj' ((g - r % g) % g) := by
  dsimp only
  set n := T.graph.degree e.fst
  set sj' := (n - sj % n) % n
  have hdEq : dartW T.mirror (toMirrorDart T e) sj = toMirrorDart T (dartW T e sj') := by
    apply Dart.ext; apply Prod.ext
    · exact oneRing_mirror T e sj
    · rfl
  change oneRing T.mirror (dartW T.mirror (toMirrorDart T e) sj) r =
    oneRing T (dartW T e sj') _
  rw [hdEq]
  exact oneRing_mirror T (dartW T e sj') r

private theorem mirr_idx_identities {n j : ℕ} (hn5 : 5 ≤ n) (hn8 : n ≤ 8) (hj : j < n) :
    let idxSp := (4 + 2 * n - j) % n
    let idxHat := (5 + 2 * n - j) % n
    let sjM := (n - 2 + j) % n
    let sj' := (n - sjM % n) % n
    idxSp < n ∧
    (4 + 2 * n - idxSp) % n = j ∧
    (n - 2 + idxSp) % n = sj' ∧
    (n - 2 + idxHat) % n = (sj' + 1) % n := by
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl | rfl | rfl | rfl <;> omega

theorem ruleFiresAtDart_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) {p : Part3B}
    (hp : validRulePure p = true) :
    ruleFiresAtDart T.mirror (toMirrorDart T e) (mirrorPart3B p) = ruleFiresAtDart T e p := by
  simp only [validRulePure, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨hnV, hsubsV⟩, hnU5, hnU8⟩, hszU⟩, _⟩, hsbValid⟩ := hp
  have hne0 : (p.subsU.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hszM : (mirrorSubsU p.subsU).size = p.nU := by
    unfold mirrorSubsU; rw [if_neg (by rw [hne0]; decide)]; simp [hszU]
  unfold ruleFiresAtDart mirrorPart3B
  have hdegM : T.mirror.graph.degree (toMirrorDart T e).fst = T.graph.degree e.fst := rfl
  rw [hdegM]
  simp only [hnV, hnU5, hnU8, and_self, decide_true, hszU, hszM, beq_self_eq_true,
    Bool.true_and]
  by_cases hdeg : T.graph.degree e.fst = p.nU
  · simp only [hdeg, decide_true, Bool.true_and]
    set n := p.nU
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    have hSpEq : ∀ j < n,
        let idxSp := (4 + 2 * n - j) % n
        let idxHat := (5 + 2 * n - j) % n
        let sbM := (mirrorSubsU p.subsU).getD j default
        let sbSp := p.subsU.getD idxSp default
        let sbHat := p.subsU.getD idxHat default
        subFiresAtSpoke T.mirror (toMirrorDart T e) n j sbM =
          (sbSp.sp.contains (clampedDeg T (oneRing T e ((n - 2 + idxSp) % n))) &&
           (sbHat.hat.isFull ||
             sbHat.hat.contains (clampedDeg T (rotW T e ((n - 2 + idxHat) % n) 2))) &&
           (sbSp.fans.toList.all Range.isFull ||
             (decide (T.graph.degree (oneRing T e ((n - 2 + idxSp) % n)) = sbSp.fans.size + 5) &&
              (List.range sbSp.fans.size).all fun fi =>
                (sbSp.fans.getD fi ⟨5, 9⟩).contains
                  (clampedDeg T (rotW T e ((n - 2 + idxSp) % n) (3 + fi)))))) := by
      intro j hj
      dsimp only
      obtain ⟨hIdxSp, _, hSjSp, hSjHat⟩ := mirr_idx_identities hnU5 hnU8 hj
      have hIdxHat : (5 + 2 * n - j) % n < n := Nat.mod_lt _ (by omega)
      have hsbM : (mirrorSubsU p.subsU).getD j default =
          { sp := (p.subsU.getD ((4 + 2 * n - j) % n) default).sp
            hat := (p.subsU.getD ((5 + 2 * n - j) % n) default).hat
            fans := (p.subsU.getD ((4 + 2 * n - j) % n) default).fans.reverse } := by
        have hjM : j < (mirrorSubsU p.subsU).size := by rw [hszM]; exact hj
        rw [array_getD_eq_getElem _ hjM]
        unfold mirrorSubsU
        simp only [hne0, Bool.false_eq_true, ite_false, Array.getElem_ofFn]
        have h1 : (4 + 2 * p.subsU.size - j) % p.subsU.size < p.subsU.size := by rw [hszU]; exact hIdxSp
        have h2 : (5 + 2 * p.subsU.size - j) % p.subsU.size < p.subsU.size := by rw [hszU]; exact hIdxHat
        rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD, hszU]
      unfold subFiresAtSpoke
      rw [hsbM]
      dsimp only
      set sjM := (n - 2 + j) % n
      set sj' := (n - sjM % n) % n
      have hone : oneRing T.mirror (toMirrorDart T e) sjM =
          oneRing T e ((n - 2 + (4 + 2 * n - j) % n) % n) := by
        rw [oneRing_mirror, hdeg, hSjSp]
      have hcl : ∀ v, clampedDeg T.mirror v = clampedDeg T v := fun _ => rfl
      have hdegV : ∀ v, T.mirror.graph.degree v = T.graph.degree v := fun _ => rfl
      rw [hone, hcl, hcl, hdegV]
      -- Hat equality via rotW_mirror + rotW_shared_apex
      have hhat : rotW T.mirror (toMirrorDart T e) sjM 2 =
          rotW T e ((n - 2 + (5 + 2 * n - j) % n) % n) 2 := by
        have hrm := rotW_mirror T e sjM 2
        dsimp only at hrm
        rw [hdeg] at hrm
        set gx := T.graph.degree (oneRing T e sj')
        have hgx5 : 5 ≤ gx := hmin _
        have h2lt : 2 < gx := by omega
        have hsub_lt : gx - 2 < gx := by omega
        have hmod2 : (gx - 2 % gx) % gx = gx - 2 := by
          rw [Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt hsub_lt]
        change rotW T.mirror (toMirrorDart T e) sjM 2 = rotW T e sj' ((gx - 2 % gx) % gx) at hrm
        rw [hrm, hmod2, ← rotW_shared_apex htri e sj' (by omega) (by omega), hdeg, hSjHat]
      rw [hhat]
      -- Fans equality via reverse
      set sbSp := p.subsU.getD ((4 + 2 * n - j) % n) default
      have hallRev : sbSp.fans.reverse.toList.all Range.isFull = sbSp.fans.toList.all Range.isFull := by
        rw [Array.toList_reverse, List.all_reverse]
      have hszRev : sbSp.fans.reverse.size = sbSp.fans.size := Array.size_reverse
      rw [hallRev, hszRev]
      by_cases hfFull : sbSp.fans.toList.all Range.isFull = true
      · simp [hfFull]
      · simp only [Bool.not_eq_true] at hfFull
        simp only [hfFull, Bool.false_or]
        by_cases hdegX : T.graph.degree (oneRing T e ((n - 2 + (4 + 2 * n - j) % n) % n)) =
            sbSp.fans.size + 5
        · simp only [hdegX, decide_true, Bool.true_and]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_range]
          set nf := sbSp.fans.size
          constructor <;> intro hfi fi hfi_lt
          · have hrev_lt : nf - 1 - fi < nf := by omega
            have h1 := hfi (nf - 1 - fi) hrev_lt
            have hgetRev : sbSp.fans.reverse.getD (nf - 1 - fi) ⟨5, 9⟩ = sbSp.fans.getD fi ⟨5, 9⟩ := by
              rw [array_reverse_getD sbSp.fans hrev_lt,
                  show sbSp.fans.size - 1 - (nf - 1 - fi) = fi by omega]
            have hrotRev : rotW T.mirror (toMirrorDart T e) sjM (3 + (nf - 1 - fi)) =
                rotW T e ((n - 2 + (4 + 2 * n - j) % n) % n) (3 + fi) := by
              have hrm := rotW_mirror T e sjM (3 + (nf - 1 - fi))
              dsimp only at hrm
              rw [hdeg] at hrm
              change rotW T.mirror (toMirrorDart T e) sjM (3 + (nf - 1 - fi)) =
                rotW T e sj'
                  ((T.graph.degree (oneRing T e sj') - (3 + (nf - 1 - fi)) % T.graph.degree (oneRing T e sj')) %
                    T.graph.degree (oneRing T e sj')) at hrm
              rw [hrm, ← hSjSp, hdegX]
              congr 1
              have hlt1 : 3 + (nf - 1 - fi) < nf + 5 := by omega
              have hlt2 : nf + 5 - (3 + (nf - 1 - fi)) < nf + 5 := by omega
              rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
              omega
            rw [hgetRev, hcl, hrotRev] at h1
            exact h1
          · have hrev_lt : nf - 1 - fi < nf := by omega
            have h1 := hfi (nf - 1 - fi) hrev_lt
            have hgetRev : sbSp.fans.reverse.getD fi ⟨5, 9⟩ = sbSp.fans.getD (nf - 1 - fi) ⟨5, 9⟩ :=
              array_reverse_getD sbSp.fans hfi_lt _
            have hrotRev : rotW T.mirror (toMirrorDart T e) sjM (3 + fi) =
                rotW T e ((n - 2 + (4 + 2 * n - j) % n) % n) (3 + (nf - 1 - fi)) := by
              have hrm := rotW_mirror T e sjM (3 + fi)
              dsimp only at hrm
              rw [hdeg] at hrm
              change rotW T.mirror (toMirrorDart T e) sjM (3 + fi) =
                rotW T e sj'
                  ((T.graph.degree (oneRing T e sj') - (3 + fi) % T.graph.degree (oneRing T e sj')) %
                    T.graph.degree (oneRing T e sj')) at hrm
              rw [hrm, ← hSjSp, hdegX]
              congr 1
              have hlt1 : 3 + fi < nf + 5 := by omega
              have hlt2 : nf + 5 - (3 + fi) < nf + 5 := by omega
              rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
              omega
            rw [hgetRev, hcl, hrotRev]
            exact h1
        · simp [hdegX]
    constructor
    · intro hAll k hk
      set jSp := (4 + 2 * n - k) % n
      set jHat := (5 + 2 * n - k) % n
      have hjSp : jSp < n := Nat.mod_lt _ (by omega)
      have hjHat : jHat < n := Nat.mod_lt _ (by omega)
      have h1 := hAll jSp hjSp; rw [hSpEq jSp hjSp] at h1
      have h2 := hAll jHat hjHat; rw [hSpEq jHat hjHat] at h2
      have eSp : (4 + 2 * n - jSp) % n = k :=
        (mirr_idx_identities hnU5 hnU8 hk).2.1
      have eHat : (5 + 2 * n - jHat) % n = k := by
        have aux : ∀ {m u : ℕ}, 5 ≤ m → m ≤ 8 → u < m → (5 + 2 * m - (5 + 2 * m - u) % m) % m = u := by
          intro m u hm5 hm8 hu
          rcases (show m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega) with rfl | rfl | rfl | rfl <;> omega
        exact aux hnU5 hnU8 hk
      rw [eSp] at h1
      rw [eHat] at h2
      simp only [Bool.and_eq_true] at h1 h2
      unfold subFiresAtSpoke
      simp only [Bool.and_eq_true]
      exact ⟨⟨h1.1.1, h2.1.2⟩, h1.2⟩
    · intro hAll j hj
      rw [hSpEq j hj]
      have h1 := hAll ((4 + 2 * n - j) % n) (Nat.mod_lt _ (by omega))
      have h2 := hAll ((5 + 2 * n - j) % n) (Nat.mod_lt _ (by omega))
      unfold subFiresAtSpoke at h1 h2
      simp only [Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1.1, h2.1.2⟩, h1.2⟩
  · simp [hdeg]

private theorem finSum_ruleTerm_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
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
  rw [← Fintype.sum_equiv σ _ (fun j => ruleTerm T.mirror (toMirrorDart T e) (arr.getD j.val default))
      (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro i _
  have hmirrEq : mirrorPart3B (arr.getD i.val default) =
      arr.getD (σ i).val default := (hinvSpec i.val i.isLt).2
  have hpv : validRulePure (arr.getD i.val default) = true := hvalSpec i.val i.isLt
  unfold ruleTerm
  rw [← hmirrEq, ruleFiresAtDart_mirror htri hmin e hpv]
  rfl

theorem outTransfer_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    outTransfer T.mirror (toMirrorDart T e) = outTransfer T e := by
  rw [outTransfer_eq_finSum, outTransfer_eq_finSum]
  have hinv := mirrorPerm281_ok
  simp only [checkMirrorInv281, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hinv
  have hval := rules281_valid_ok
  simp only [checkRulesValid281, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hval
  exact finSum_ruleTerm_mirror htri hmin e rules281 mirrorPerm281 hinv.2 hval.2

theorem φ_281_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (e : T.Dart) :
    φ_281 T.mirror (toMirrorDart T e) = φ_281 T e := by
  unfold φ_281
  have hsymm : (toMirrorDart T e).symm = toMirrorDart T e.symm := rfl
  rw [hsymm, outTransfer_mirror htri hmin e.symm, outTransfer_mirror htri hmin e]

theorem dartNet_φ281_mirror {m : ℕ} {T : SphericalMap m} (htri : T.Triangulated)
    (hmin : ∀ v, 5 ≤ T.graph.degree v) (v : Fin m) :
    dartNet T.mirror (φ_281 T.mirror) v = dartNet T (φ_281 T) v := by
  classical
  change (∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v),
            φ_281 T.mirror (toMirrorDart T d)) =
    ∑ d ∈ (Finset.univ : Finset T.Dart).filter (fun d => d.fst = v), φ_281 T d
  exact Finset.sum_congr rfl (fun d _ => φ_281_mirror htri hmin d)

/-! ## 3. Lexicographic Order on `List ℕ` & Dihedral-Canonical `(T', D0)` -/

theorem cmpLexList_refl : ∀ xs : List ℕ, cmpLexList xs xs = .eq
  | [] => rfl
  | x :: xs => by
    have hxx : compare x x = .eq := Nat.compare_eq_eq.mpr rfl
    simp [cmpLexList, hxx, cmpLexList_refl xs]

theorem cmpLexList_lt_trans : ∀ xs ys zs : List ℕ,
    cmpLexList xs ys = .lt → cmpLexList ys zs = .lt → cmpLexList xs zs = .lt
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [cmpLexList] at h1
  | _, _ :: _, [], _, h2 => by simp [cmpLexList] at h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [cmpLexList] at h1 h2 ⊢
    rcases hxy : compare x y with _ | _ | _ <;> rw [hxy] at h1
    · rcases hyz : compare y z with _ | _ | _ <;> rw [hyz] at h2
      · have hxz : compare x z = .lt := by
          simp only [Nat.compare_eq_lt] at hxy hyz ⊢; omega
        rw [hxz]
      · have hxz : compare x z = .lt := by
          simp only [Nat.compare_eq_lt] at hxy ⊢
          simp only [Nat.compare_eq_eq] at hyz
          omega
        rw [hxz]
      · simp at h2
    · simp only [Nat.compare_eq_eq] at hxy; subst hxy
      rcases hyz : compare x z with _ | _ | _
      · rfl
      · rw [hyz] at h2; exact cmpLexList_lt_trans xs ys zs h1 h2
      · rw [hyz] at h2; simp at h2
    · simp at h1

theorem exists_min_by_cmpLex {α : Type*} (f : α → List ℕ) :
    ∀ (l : List α), l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, cmpLexList (f b) (f a) ≠ .lt
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton.mpr rfl, fun b hb => by
      rw [List.mem_singleton.mp hb, cmpLexList_refl]; decide⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_by_cmpLex f (b :: rest) (List.cons_ne_nil _ _)
    by_cases hlt : cmpLexList (f a) (f m) = .lt
    · refine ⟨a, List.mem_cons_self, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hcm
      · rw [cmpLexList_refl]; decide
      · intro hca
        exact hmin c hcm (cmpLexList_lt_trans _ _ _ hca hlt)
    · refine ⟨m, List.mem_cons_of_mem a hm, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hcm
      · exact hlt
      · exact hmin c hcm

noncomputable def linkListOf {m : ℕ} (T : SphericalMap m) (D : T.Dart) : List ℕ :=
  (List.range (T.graph.degree D.fst)).map fun i => clampedDeg T (oneRing T D i)

/-- **Dihedral-Canonical Positive-Charge Vertex & Anchor Dart**:
    Produces `(T', D0)` with `T' = T ∨ T' = T.mirror`, `Internally6 T'`, `isCanonLinkPure = true`,
    and `0 < 2520 * (6 - deg(D0.fst)) + dartNet T' (φ_281 T') D0.fst`. -/
theorem exists_canon_pos_dart {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        isCanonLinkPure (linkListOf T' D0) = true ∧
        0 < 2520 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_281 T') D0.fst := by
  classical
  obtain ⟨v0, hv0⟩ := spherical_kirchhoff_exists_pos_discharged_vertex T hInt6 2520
    (by decide) (φ_281 T) (φ_281_skew T)
  set d := T.graph.degree v0
  have hd5 : 5 ≤ d := hInt6.minDeg v0
  obtain ⟨w0, hw0⟩ := (T.graph.degree_pos_iff_exists_adj v0).mp (by omega)
  let e0 : T.Dart := ⟨(v0, w0), hw0⟩
  have he0_fst : e0.fst = v0 := rfl
  let cands : List (Bool × ℕ) :=
    (List.range d).map (false, ·) ++ (List.range d).map (true, ·)
  have hcands_ne : cands ≠ [] := by
    simp [cands]; omega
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
    rw [hdeg, list_map_range_getD _ hi, oneRing_iter_dart, ← oneRing_mod T e0 (i + r), he0_fst]
  have hCandTrue : ∀ r i, i < d →
      (evalCand (true, r)).getD i 0 = clampedDeg T (oneRing T e0 ((r + d - i % d) % d)) := by
    intro r i hi
    let er : T.Dart := (⇑T.rotation.next)^[r] e0
    have hfst : er.fst = v0 := iterate_next_fst T r e0
    have hdeg : T.mirror.graph.degree (toMirrorDart T er).fst = d := by
      change T.graph.degree er.fst = d; rw [hfst]
    change (linkListOf T.mirror (toMirrorDart T er)).getD i 0 = _
    unfold linkListOf
    rw [hdeg, list_map_range_getD _ hi]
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

/-! ## 4. Orbit Decomposition of `dartNet` Around `D0` -/

theorem dartNet_eq_sum_sectors {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) :
    let d := T'.graph.degree D0.fst
    dartNet T' (φ_281 T') D0.fst =
      (∑ i ∈ Finset.range d, outTransfer T' (dartW T' D0 i)) -
      (∑ i ∈ Finset.range d, outTransfer T' ((⇑T'.rotation.next)^[i] D0)) := by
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
    intro i
    rw [oneRing_dart_iter]
    rfl
  have hsplit : ∀ i ∈ Finset.range d,
      φ_281 T' ((⇑T'.rotation.next)^[i] D0) =
        outTransfer T' (dartW T' D0 i) - outTransfer T' ((⇑T'.rotation.next)^[i] D0) := by
    intro i _
    unfold φ_281
    rw [hsymm i]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]

theorem outTransfer_eq_zero_of_deg_gt_8 {m : ℕ} (T' : SphericalMap m) (e : T'.Dart)
    (hgt : 8 < T'.graph.degree e.fst) : outTransfer T' e = 0 := by
  rw [outTransfer_eq_finSum]
  apply Finset.sum_eq_zero
  intro k _
  have hv := rules281_valid_ok
  simp only [checkRulesValid281, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
  have hvk := hv.2 k.val k.isLt
  generalize rules281.getD k.val default = p at hvk ⊢
  simp only [validRulePure, Bool.and_eq_true, decide_eq_true_eq] at hvk
  have hnU8 : p.nU ≤ 8 := hvk.1.1.1.2.2
  have hne : T'.graph.degree e.fst ≠ p.nU := by omega
  have hrf : ruleFiresAtDart T' e p = false := by
    unfold ruleFiresAtDart
    simp [hne]
  simp [ruleTerm, hrf]

/-! ## 5. Variable-Code Realization & Exact `fitRulePure ↔ ruleFiresAtDart` Equivalence -/

def findR2SectorAux (linkW : List ℕ) (mRem u : ℕ) : ℕ → ℕ × ℕ
  | 0 => (u, mRem)
  | rem + 1 =>
    let segLen := npriv (linkW.getD u 5) + 1
    if mRem < segLen then (u, mRem)
    else findR2SectorAux linkW (mRem - segLen) (u + 1) rem

def findR2Sector (linkW : List ℕ) (dW mIdx : ℕ) : ℕ × ℕ :=
  findR2SectorAux linkW mIdx 0 dW

theorem findR2SectorAux_eq (linkW : List ℕ) :
    ∀ (rem u0 u off : ℕ),
      u0 ≤ u → u < u0 + rem → off < npriv (linkW.getD u 5) + 1 →
      findR2SectorAux linkW (r2BaseAt linkW u + off - r2BaseAt linkW u0) u0 rem = (u, off)
  | 0, u0, u, _, hu0, hlt, _ => by omega
  | rem + 1, u0, u, off, hu0, hlt, hoff => by
    unfold findR2SectorAux
    dsimp only
    by_cases heq : u0 = u
    · subst heq
      have hm : r2BaseAt linkW u0 + off - r2BaseAt linkW u0 = off := by omega
      rw [hm, if_pos hoff]
    · have hu0_lt : u0 < u := by omega
      have hbase_le : r2BaseAt linkW (u0 + 1) ≤ r2BaseAt linkW u := by
        clear hlt hoff
        induction u with
        | zero => omega
        | succ u' ih =>
          by_cases h1 : u0 + 1 = u' + 1
          · rw [h1]
          · have hih := ih (by omega) (by omega)
            have hstep' : r2BaseAt linkW (u' + 1) = r2BaseAt linkW u' + (npriv (linkW.getD u' 5) + 1) := rfl
            omega
      have hstep : r2BaseAt linkW (u0 + 1) = r2BaseAt linkW u0 + (npriv (linkW.getD u0 5) + 1) := rfl
      have hge : ¬ (r2BaseAt linkW u + off - r2BaseAt linkW u0 < npriv (linkW.getD u0 5) + 1) := by
        omega
      rw [if_neg hge]
      have hsub : r2BaseAt linkW u + off - r2BaseAt linkW u0 - (npriv (linkW.getD u0 5) + 1) =
          r2BaseAt linkW u + off - r2BaseAt linkW (u0 + 1) := by omega
      rw [hsub]
      exact findR2SectorAux_eq linkW rem (u0 + 1) u off (by omega) (by omega) hoff

theorem findR2Sector_eq (linkW : List ℕ) {dW u off : ℕ}
    (hu : u < dW) (hoff : off < npriv (linkW.getD u 5) + 1) :
    findR2Sector linkW dW (r2BaseAt linkW u + off) = (u, off) := by
  have := findR2SectorAux_eq linkW dW 0 u off (by omega) (by omega) hoff
  simpa [findR2Sector, r2BaseAt] using this

def segSlot (G s : ℕ) : ℕ :=
  if s == npriv (min G 9) + 1 then G - 2
  else if 9 ≤ G ∧ s == 3 then G - 3
  else 2 + s

noncomputable def varVert {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart)
    (linkW : List ℕ) (dW : ℕ) (sec : ℕ → ℕ) (vc : ℕ) : Fin m :=
  let dT := T'.graph.degree D0.fst
  if 100 ≤ vc ∧ vc < 200 then
    let u := vc - 100
    rotW T' D0 ((sec u + 1) % dT) 2
  else if 200 ≤ vc ∧ vc < 300 then
    let q := vc - 200
    let u := q / 3
    let k :=
      if q % 3 = 0 then 3
      else if q % 3 = 1 then 4
      else T'.graph.degree (oneRing T' D0 (sec u)) - 3
    rotW T' D0 (sec u) k
  else if 300 ≤ vc ∧ vc < 400 then
    let (u, off) := findR2Sector linkW dW (vc - 300)
    let Gu := T'.graph.degree (oneRing T' D0 (sec u))
    rotW T' (dartW T' D0 (sec u)) (segSlot Gu (off + 1)) 2
  else
    let foff := vc - 400
    let mIdx := foff / 3
    let qIdx := foff % 3
    let (u, off) := findR2Sector linkW dW mIdx
    let Gu := T'.graph.degree (oneRing T' D0 (sec u))
    if off == 0 then
      rotW T' (dartW T' D0 (sec u)) 2 (4 + qIdx)
    else
      rotW T' (dartW T' D0 (sec u)) (segSlot Gu off) (3 + qIdx)

noncomputable def assignOf {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart)
    (linkW : List ℕ) (dW : ℕ) (sec : ℕ → ℕ) (vc : ℕ) : ℕ :=
  clampedDeg T' (varVert T' D0 linkW dW sec vc)

theorem assignOf_bounds {m : ℕ} {T' : SphericalMap m} (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (linkW : List ℕ) (dW : ℕ) (sec : ℕ → ℕ) (vc : ℕ) :
    5 ≤ assignOf T' D0 linkW dW sec vc ∧ assignOf T' D0 linkW dW sec vc ≤ 9 :=
  clampedDeg_bounds hmin _

theorem assignOf_id_eq_walkB2VarDeg {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart)
    (linkW : List ℕ) (dW : ℕ) {vc : ℕ}
    (hvc : (100 ≤ vc ∧ vc < 200) ∨ (200 ≤ vc ∧ vc < 300)) :
    assignOf T' D0 linkW dW id vc = min (walkB2VarDeg T' D0 vc) 9 := by
  unfold assignOf clampedDeg varVert walkB2VarDeg
  rcases hvc with h1 | h2
  · rw [if_pos h1, if_pos h1]; rfl
  · have hn1 : ¬ (100 ≤ vc ∧ vc < 200) := by omega
    rw [if_neg hn1, if_pos h2, if_neg hn1]; rfl

private theorem assignOf_100 {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart)
    (linkW : List ℕ) (dW : ℕ) (sec : ℕ → ℕ) {u : ℕ} (hu : u < 100) :
    assignOf T' D0 linkW dW sec (100 + u) =
      clampedDeg T' (rotW T' D0 ((sec u + 1) % T'.graph.degree D0.fst) 2) := by
  unfold assignOf varVert
  rw [if_pos (by omega)]
  dsimp only
  rw [show 100 + u - 100 = u by omega]

private theorem assignOf_200 {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart)
    (linkW : List ℕ) (dW : ℕ) (sec : ℕ → ℕ) {u r : ℕ}
    (hu : 3 * u + r < 100) (hr : r < 3) :
    assignOf T' D0 linkW dW sec (200 + 3 * u + r) =
      clampedDeg T' (rotW T' D0 (sec u)
        (if r = 0 then 3 else if r = 1 then 4
         else T'.graph.degree (oneRing T' D0 (sec u)) - 3)) := by
  unfold assignOf varVert
  rw [if_neg (by omega), if_pos (by omega)]
  dsimp only
  have hsub : 200 + 3 * u + r - 200 = 3 * u + r := by omega
  have hdiv : (3 * u + r) / 3 = u := by omega
  have hmod : (3 * u + r) % 3 = r := by omega
  rw [hsub, hdiv, hmod]

private theorem assignOf_300 {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart)
    (linkW : List ℕ) (dW : ℕ) (sec : ℕ → ℕ) {mIdx u off : ℕ}
    (hm : mIdx < 100) (hu : u < dW)
    (hoff : off < npriv (linkW.getD u 5) + 1)
    (heq : mIdx = r2BaseAt linkW u + off) :
    assignOf T' D0 linkW dW sec (300 + mIdx) =
      clampedDeg T' (rotW T' (dartW T' D0 (sec u))
        (segSlot (T'.graph.degree (oneRing T' D0 (sec u))) (off + 1)) 2) := by
  unfold assignOf varVert
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  dsimp only
  rw [show 300 + mIdx - 300 = r2BaseAt linkW u + off by omega,
      findR2Sector_eq linkW hu hoff]

private theorem assignOf_400 {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart)
    (linkW : List ℕ) (dW : ℕ) (sec : ℕ → ℕ) {u off qIdx : ℕ}
    (hu : u < dW) (hoff : off < npriv (linkW.getD u 5) + 1) (hq : qIdx < 3) :
    assignOf T' D0 linkW dW sec (400 + 3 * (r2BaseAt linkW u + off) + qIdx) =
      clampedDeg T'
        (if off == 0 then
           rotW T' (dartW T' D0 (sec u)) 2 (4 + qIdx)
         else
           rotW T' (dartW T' D0 (sec u))
             (segSlot (T'.graph.degree (oneRing T' D0 (sec u))) off) (3 + qIdx)) := by
  unfold assignOf varVert
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  dsimp only
  have hsub : 400 + 3 * (r2BaseAt linkW u + off) + qIdx - 400 =
      3 * (r2BaseAt linkW u + off) + qIdx := by omega
  have hdiv : (3 * (r2BaseAt linkW u + off) + qIdx) / 3 = r2BaseAt linkW u + off := by omega
  have hmod : (3 * (r2BaseAt linkW u + off) + qIdx) % 3 = qIdx := by omega
  rw [hsub, hdiv, hmod, findR2Sector_eq linkW hu hoff]

def condsSatPure (α : ℕ → ℕ) (cs : List Cond) : Bool :=
  cs.all fun c => decide (c.lo ≤ α c.varCode ∧ α c.varCode ≤ c.hi)

theorem condsSatPure_append (α : ℕ → ℕ) (c1 c2 : List Cond) :
    condsSatPure α (c1 ++ c2) = (condsSatPure α c1 && condsSatPure α c2) := by
  simp [condsSatPure, List.all_append]

theorem testSymPure_iff {α : ℕ → ℕ} {sd : SymDeg} {r : Range} {degActual : ℕ}
    (_hlo : r.lo ≤ r.hi) (hdeg59 : 5 ≤ degActual ∧ degActual ≤ 9)
    (hsd : match sd with
           | .const val => val = degActual
           | .var vc => α vc = degActual
           | .invalid => False) :
    (match testSymPure sd r with
     | some cs => condsSatPure α cs
     | none => false) = r.contains degActual := by
  unfold testSymPure
  by_cases hfull : r.isFull = true
  · simp only [Range.isFull, Bool.and_eq_true, beq_iff_eq] at hfull
    rw [if_pos (by simp [Range.isFull, hfull])]
    simp [condsSatPure, Range.contains, hfull, hdeg59]
  · rw [if_neg hfull]
    cases sd with
    | const val =>
      subst hsd
      by_cases hc : r.contains val = true
      · simp [hc, condsSatPure]
      · simp [hc]
    | var vc =>
      simp [condsSatPure, Range.contains, hsd]
    | invalid => exact hsd.elim

theorem mergeSortedCondsAux_iff (α : ℕ → ℕ) :
    ∀ (cur : Cond) (rest : List Cond),
      (match mergeSortedCondsAux cur rest with
       | some cs => condsSatPure α cs
       | none => false) = condsSatPure α (cur :: rest)
  | cur, [] => by
    unfold mergeSortedCondsAux
    by_cases hle : cur.lo ≤ cur.hi
    · simp [hle, condsSatPure]
    · rw [if_neg hle]; symm; simp only [condsSatPure, List.all_cons, List.all_nil, Bool.and_true,
        decide_eq_false_iff_not]; omega
  | cur, c2 :: rest => by
    unfold mergeSortedCondsAux
    by_cases hv : (cur.varCode == c2.varCode) = true
    · rw [if_pos hv]
      simp only [beq_iff_eq] at hv
      dsimp only
      by_cases hgt : max cur.lo c2.lo > min cur.hi c2.hi
      · rw [if_pos hgt]
        symm
        simp only [condsSatPure, List.all_cons, hv, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : cur.lo ≤ c2.lo <;> by_cases h2 : cur.hi ≤ c2.hi <;>
          simp only [max_def, min_def, h1, h2, ite_true, ite_false] at hgt ⊢ <;> omega
      · rw [if_neg hgt, mergeSortedCondsAux_iff α _ rest]
        simp only [condsSatPure, List.all_cons]
        rw [hv, ← Bool.and_assoc]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        by_cases h1 : cur.lo ≤ c2.lo <;> by_cases h2 : cur.hi ≤ c2.hi <;>
          simp only [max_def, min_def, h1, h2, ite_true, ite_false] at hgt ⊢ <;> omega
    · rw [if_neg hv]
      by_cases hgt : cur.lo > cur.hi
      · rw [if_pos hgt]
        symm
        simp only [condsSatPure, List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; omega
      · rw [if_neg hgt]
        have ih := mergeSortedCondsAux_iff α c2 rest
        cases hm : mergeSortedCondsAux c2 rest with
        | none =>
          rw [hm] at ih
          simp only [Option.map_none]
          rw [condsSatPure, List.all_cons, ← condsSatPure, ← ih, Bool.and_false]
        | some cs' =>
          rw [hm] at ih
          simp only [Option.map_some, condsSatPure, List.all_cons] at ih ⊢
          rw [ih]

theorem mergeCondsPure_iff (α : ℕ → ℕ) (raw : List Cond) :
    (match mergeCondsPure raw with
     | some cs => condsSatPure α cs
     | none => false) = condsSatPure α raw := by
  unfold mergeCondsPure
  set srt := raw.mergeSort (fun a b => decide (a.varCode ≤ b.varCode))
  have hperm : condsSatPure α srt = condsSatPure α raw := by
    apply Bool.eq_iff_iff.mpr
    simp only [condsSatPure, List.all_eq_true]
    constructor <;> intro h x hx
    · exact h x ((List.mem_mergeSort (le := _)).mpr hx)
    · exact h x ((List.mem_mergeSort (le := _)).mp hx)
  rw [← hperm]
  cases srt with
  | nil => rfl
  | cons c rest => exact mergeSortedCondsAux_iff α c rest

/-- **Outgoing Rule Evaluation Equivalence (`5 ≤ d ≤ 8`)**. -/
theorem fitRulePure_outgoing_iff {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) {i : ℕ} (hi : i < T'.graph.degree D0.fst)
    {p : Part3B} (hp : validRulePure p = true) :
    let d := T'.graph.degree D0.fst
    let linkL := linkListOf T' D0
    let α := assignOf T' D0 linkL d id
    let ei : T'.Dart := (⇑T'.rotation.next)^[i] D0
    (match fitRulePure d linkL true i p with
     | some cs => condsSatPure α cs
     | none => false) = ruleFiresAtDart T' ei p := by
  dsimp only
  set d := T'.graph.degree D0.fst
  set linkL := linkListOf T' D0
  set α := assignOf T' D0 linkL d id
  let ei : T'.Dart := (⇑T'.rotation.next)^[i] D0
  have hei_fst : ei.fst = D0.fst := iterate_next_fst T' i D0
  have hd5 : 5 ≤ d := hmin D0.fst
  have hpValid := hp
  simp only [validRulePure, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hpValid
  obtain ⟨⟨⟨⟨⟨hnV, _⟩, hnU5, hnU8⟩, hszU⟩, hwNe⟩, hsbValid⟩ := hpValid
  unfold fitRulePure ruleFiresAtDart
  have hguardF : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = false := by
    simp [hnV, hwNe, hszU]
  rw [if_neg (by rw [hguardF]; decide), if_pos rfl]
  have hei_deg : T'.graph.degree ei.fst = d := by rw [hei_fst]
  rw [hei_deg]
  simp only [hnV, hnU5, hnU8, and_self, decide_true, hszU, beq_self_eq_true, Bool.true_and]
  by_cases hdEq : d = p.nU
  · have hcond : (5 ≤ d && d ≤ 8 && p.nU == d) = true := by
      rw [hdEq]; simp [hnU5, hnU8]
    rw [if_pos hcond]
    simp only [hdEq, decide_true, Bool.true_and]
    rw [← hdEq]
    -- Each spoke j < d matches subFiresAtSpoke
    have hSpoke : ∀ j < d,
        let sb := p.subsU.getD j default
        (match fitSpokePure d linkL true i d j sb with
         | some cs => condsSatPure α cs
         | none => false) = subFiresAtSpoke T' ei d j sb := by
      intro j hj
      dsimp only
      set sb := p.subsU.getD j default
      have hsb_mem : sb ∈ p.subsU.toList :=
        array_getD_mem_toList p.subsU (by omega) default
      obtain ⟨⟨⟨hspLo, hhatLo⟩, hfansLo⟩, hfanStruct⟩ := hsbValid sb hsb_mem
      unfold fitSpokePure subFiresAtSpoke
      dsimp only
      generalize hsj_def : (d - 2 + j) % d = sj
      set k := (i + sj) % d
      have hk_lt : k < d := Nat.mod_lt _ (by omega)
      have hxEq : oneRing T' ei sj = oneRing T' D0 k := by
        rw [oneRing_iter_dart, Nat.add_comm sj i, ← oneRing_mod T' D0 (i + sj)]
      have hLk : linkL.getD k 0 = clampedDeg T' (oneRing T' D0 k) :=
        list_map_range_getD _ hk_lt
      rw [hxEq]
      -- 1. Spoke test
      have hSp := testSymPure_iff (α := α) (sd := symSpoke d linkL true i sj) (r := sb.sp)
        (degActual := clampedDeg T' (oneRing T' D0 k)) hspLo (clampedDeg_bounds hmin _)
        (by unfold symSpoke; rw [if_pos rfl]; exact hLk)
      cases hts : testSymPure (symSpoke d linkL true i sj) sb.sp with
      | none =>
        rw [hts] at hSp
        dsimp only at hSp
        rw [← hSp, Bool.false_and, Bool.false_and]
      | some cSp =>
        rw [hts] at hSp
        dsimp only at hSp
        have hSpTrue : sb.sp.contains (clampedDeg T' (oneRing T' D0 k)) = condsSatPure α cSp := hSp.symm
        -- 2. Hat test: rotW T' ei sj 2 = rotW T' D0 k 2 = rotW T' D0 (((k + d - 1) % d + 1) % d) 2
        have hrotHat : rotW T' ei sj 2 = rotW T' D0 k 2 :=
          rotW_reanchor T' D0 ei k sj 0 hxEq ((rotW_zero T' D0 k).trans hei_fst.symm) 2
        have hHatVar : α (100 + (k + d - 1) % d) = clampedDeg T' (rotW T' ei sj 2) := by
          rw [hrotHat]
          unfold α assignOf varVert
          have hvc : 100 ≤ 100 + (k + d - 1) % d ∧ 100 + (k + d - 1) % d < 200 := by
            have := Nat.mod_lt (k + d - 1) (show 0 < d by omega); omega
          rw [if_pos hvc]
          dsimp only [id]
          have hsub : 100 + (k + d - 1) % d - 100 = (k + d - 1) % d := by omega
          have hmp : ((k + d - 1) % d + 1) % d = k := by
            rw [mod_pred_succ (by omega) k, Nat.mod_eq_of_lt hk_lt]
          rw [hsub, hmp]
        have hHat : (match (if sb.hat.isFull then some [] else testSymPure (symHat d linkL true i sj) sb.hat) with
                     | some cs => condsSatPure α cs
                     | none => false) =
            (sb.hat.isFull || sb.hat.contains (clampedDeg T' (rotW T' ei sj 2))) := by
          by_cases hhF : sb.hat.isFull = true
          · simp [hhF, condsSatPure]
          · have hhF' : sb.hat.isFull = false := Bool.eq_false_iff.mpr hhF
            rw [if_neg hhF, hhF', Bool.false_or]
            exact testSymPure_iff hhatLo (clampedDeg_bounds hmin _)
              (by unfold symHat; rw [if_pos rfl]; exact hHatVar)
        cases hth : (if sb.hat.isFull then some [] else testSymPure (symHat d linkL true i sj) sb.hat) with
        | none =>
          rw [hth] at hHat
          dsimp only at hHat
          rw [← hxEq] at hSpTrue
          change false = (sb.sp.contains (clampedDeg T' (oneRing T' D0 k)) &&
            (sb.hat.isFull || sb.hat.contains (clampedDeg T' (rotW T' ei sj 2))) && _)
          rw [← hHat, Bool.and_false, Bool.false_and]
        | some cHat =>
          rw [hth] at hHat
          dsimp only at hHat
          -- 3. Fans test
          by_cases hfF : sb.fans.toList.all Range.isFull = true
          · rw [if_pos hfF]
            dsimp only
            rw [condsSatPure_append, condsSatPure_append, hHat]
            have hcEmpty : condsSatPure α [] = true := rfl
            rw [hcEmpty, Bool.and_true]
            change _ = (sb.sp.contains (clampedDeg T' (oneRing T' D0 k)) &&
              (sb.hat.isFull || sb.hat.contains (clampedDeg T' (rotW T' ei sj 2))) && _)
            rw [hSpTrue, hfF, Bool.true_or, Bool.and_true]
          · have hfF' : sb.fans.toList.all Range.isFull = false := Bool.eq_false_iff.mpr hfF
            rw [if_neg hfF]
            rcases Bool.or_eq_true _ _ |>.mp hfanStruct with hbad | hfanR
            · exact absurd hbad hfF
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfanR
            obtain ⟨⟨hspEq, hsp6, hsp8⟩, hfsz⟩ := hfanR
            have hcondF : (sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                sb.fans.toList.length == sb.sp.lo - 5) = true := by
              simp [← hspEq, hsp6, hsp8, hfsz]
            rw [if_pos hcondF]
            change _ = (sb.sp.contains (clampedDeg T' (oneRing T' D0 k)) &&
              (sb.hat.isFull || sb.hat.contains (clampedDeg T' (rotW T' ei sj 2))) &&
              (sb.fans.toList.all Range.isFull || _))
            rw [hfF', Bool.false_or]
            by_cases hcSp : condsSatPure α cSp = true
            · have hContain : sb.sp.contains (clampedDeg T' (oneRing T' D0 k)) = true := by
                rw [hSpTrue, hcSp]
              simp only [Range.contains, Bool.and_eq_true, decide_eq_true_eq, hspEq] at hContain
              have hclEq : clampedDeg T' (oneRing T' D0 k) = sb.sp.hi := by omega
              have hdegK : T'.graph.degree (oneRing T' D0 k) = sb.sp.hi :=
                deg_eq_of_clampedDeg_le_8 hclEq (by omega)
              have hdegCheck : T'.graph.degree (oneRing T' D0 k) = sb.fans.size + 5 := by omega
              simp only [hdegCheck, decide_true, Bool.true_and]
              have hLkVal : linkL.getD k 0 = sb.sp.hi := by rw [hLk, hclEq]
              -- Induction over fans list
              have hFansLoop : ∀ (rem : List Range) (fi : ℕ),
                  fi + rem.length = sb.fans.size →
                  (∀ r ∈ rem, r.lo ≤ r.hi) →
                  (∀ idx < rem.length, rem.getD idx ⟨5, 9⟩ = sb.fans.getD (fi + idx) ⟨5, 9⟩) →
                  (match fitFansListPure d linkL true i sj (sb.sp.lo - 5) rem fi with
                   | some cs => condsSatPure α cs
                   | none => false) =
                  (List.range rem.length).all fun idx =>
                    (sb.fans.getD (fi + idx) ⟨5, 9⟩).contains
                      (clampedDeg T' (rotW T' ei sj (3 + (fi + idx)))) := by
                intro rem
                induction rem with
                | nil => intros; simp [fitFansListPure, condsSatPure]
                | cons rf rest ih =>
                  intro fi hsum hremLo hremGet
                  unfold fitFansListPure
                  have hfi_lt : fi < sb.sp.hi - 5 := by simp at hsum; omega
                  have hSymFan : α (200 + 3 * k + fi) = clampedDeg T' (rotW T' ei sj (3 + fi)) := by
                    have hrotF : rotW T' ei sj (3 + fi) = rotW T' D0 k (3 + fi) :=
                      rotW_reanchor T' D0 ei k sj 0 hxEq ((rotW_zero T' D0 k).trans hei_fst.symm) (3 + fi)
                    rw [hrotF]
                    unfold α assignOf varVert
                    have hvc2 : 200 ≤ 200 + 3 * k + fi ∧ 200 + 3 * k + fi < 300 := by omega
                    rw [if_neg (by omega), if_pos hvc2]
                    dsimp only [id]
                    have hq : 200 + 3 * k + fi - 200 = 3 * k + fi := by omega
                    have hdiv : (3 * k + fi) / 3 = k := by omega
                    have hmod : (3 * k + fi) % 3 = fi := by omega
                    rw [hq, hdiv, hmod]
                    rcases (show fi = 0 ∨ fi = 1 ∨ fi = 2 by omega) with rfl | rfl | rfl
                    · simp
                    · simp
                    · simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ite_false]
                      have h8 : sb.sp.hi = 8 := by omega
                      rw [hdegK, h8]
                  have hSymFanMatch : match symFan d linkL true i sj (sb.sp.lo - 5) fi with
                      | .const val => val = clampedDeg T' (rotW T' ei sj (3 + fi))
                      | .var vc => α vc = clampedDeg T' (rotW T' ei sj (3 + fi))
                      | .invalid => False := by
                    unfold symFan; rw [if_pos rfl]; dsimp only
                    change match (if (6 ≤ linkL.getD k 0 && linkL.getD k 0 ≤ 8 && fi < linkL.getD k 0 - 5) = true
                                  then SymDeg.var (200 + 3 * k + fi) else SymDeg.invalid) with
                      | .const val => _ | .var vc => _ | .invalid => False
                    rw [if_pos (by rw [hLkVal]; simp [show 6 ≤ sb.sp.hi by omega, show sb.sp.hi ≤ 8 by omega, hfi_lt])]
                    exact hSymFan
                  have h1 := testSymPure_iff (α := α)
                    (sd := symFan d linkL true i sj (sb.sp.lo - 5) fi) (r := rf)
                    (degActual := clampedDeg T' (rotW T' ei sj (3 + fi)))
                    (hremLo rf List.mem_cons_self) (clampedDeg_bounds hmin _) hSymFanMatch
                  have hrf0 : rf = sb.fans.getD fi ⟨5, 9⟩ := by
                    simpa using hremGet 0 (by simp)
                  have h2 := ih (fi + 1) (by simp at hsum ⊢; omega)
                    (fun r hr => hremLo r (List.mem_cons_of_mem _ hr))
                    (fun idx hidx => by
                      have := hremGet (idx + 1) (by simp; exact hidx)
                      simpa [Nat.add_assoc, Nat.add_comm 1 idx] using this)
                  have hRangeSucc : ((List.range (rf :: rest).length).all fun idx =>
                      (sb.fans.getD (fi + idx) ⟨5, 9⟩).contains
                        (clampedDeg T' (rotW T' ei sj (3 + (fi + idx))))) =
                      ((sb.fans.getD fi ⟨5, 9⟩).contains (clampedDeg T' (rotW T' ei sj (3 + fi))) &&
                       (List.range rest.length).all fun idx =>
                        (sb.fans.getD (fi + 1 + idx) ⟨5, 9⟩).contains
                          (clampedDeg T' (rotW T' ei sj (3 + (fi + 1 + idx))))) := by
                    rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
                    congr 1
                    apply List.all_congr rfl; intro x; dsimp only [Function.comp]
                    rw [show fi + (x + 1) = fi + 1 + x by omega]
                  rw [hRangeSucc]
                  rw [hrf0] at h1 ⊢
                  cases ht1 : testSymPure (symFan d linkL true i sj (sb.sp.lo - 5) fi) (sb.fans.getD fi ⟨5, 9⟩) <;>
                    cases ht2 : fitFansListPure d linkL true i sj (sb.sp.lo - 5) rest (fi + 1)
                  · rw [ht1] at h1; dsimp only at h1; rw [← h1, Bool.false_and]
                  · rw [ht1] at h1; dsimp only at h1; rw [← h1, Bool.false_and]
                  · rw [ht1] at h1; rw [ht2] at h2; dsimp only at h1 h2; rw [← h2, Bool.and_false]
                  · rw [ht1] at h1; rw [ht2] at h2; dsimp only at h1 h2; simp [condsSatPure_append, h1, h2]
              have hFL := hFansLoop sb.fans.toList 0 (by simp) hfansLo
                (fun idx _ => by rw [Nat.zero_add]; exact (array_getD_toList sb.fans idx ⟨5, 9⟩).symm)
              simp only [Nat.zero_add, Array.length_toList] at hFL
              cases htf : fitFansListPure d linkL true i sj (sb.sp.lo - 5) sb.fans.toList 0 with
              | none =>
                rw [htf] at hFL; dsimp only at hFL ⊢
                rw [← hFL, Bool.and_false]
              | some cFans =>
                rw [htf] at hFL; dsimp only at hFL ⊢
                simp [condsSatPure_append, hcSp, hSpTrue, hHat, hFL]
            · simp only [Bool.not_eq_true] at hcSp
              rw [hSpTrue, hcSp]
              cases fitFansListPure d linkL true i sj (sb.sp.lo - 5) sb.fans.toList 0 <;>
                simp [condsSatPure_append, hcSp]
    -- Combine all spokes via fitSubsListPure + mergeCondsPure
    have hSubsLoop : ∀ (rem : List Sub) (j : ℕ),
        j + rem.length = d →
        (∀ idx < rem.length, rem[idx]! = p.subsU.getD (j + idx) default) →
        (match fitSubsListPure d linkL true i d rem j with
         | some raw => condsSatPure α raw
         | none => false) =
        (List.range rem.length).all fun idx =>
          subFiresAtSpoke T' ei d (j + idx) (p.subsU.getD (j + idx) default) := by
      intro rem
      induction rem with
      | nil => intros; simp [fitSubsListPure, condsSatPure]
      | cons sb rest ih =>
        intro j hsum hget
        unfold fitSubsListPure
        have hj_lt : j < d := by simp at hsum; omega
        have hsb0 : sb = p.subsU.getD j default := by simpa using hget 0 (by simp)
        rw [hsb0]
        have h1 := hSpoke j hj_lt
        dsimp only at h1
        have h2 := ih (j + 1) (by simp at hsum ⊢; omega) (fun idx hidx => by
          have := hget (idx + 1) (by simp; exact hidx)
          simpa [Nat.add_assoc, Nat.add_comm 1 idx] using this)
        have hRange : ((List.range (p.subsU.getD j default :: rest).length).all fun idx =>
            subFiresAtSpoke T' ei d (j + idx) (p.subsU.getD (j + idx) default)) =
            (subFiresAtSpoke T' ei d j (p.subsU.getD j default) &&
             (List.range rest.length).all fun idx =>
              subFiresAtSpoke T' ei d (j + 1 + idx) (p.subsU.getD (j + 1 + idx) default)) := by
          rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
          congr 1
          apply List.all_congr rfl; intro x; dsimp only [Function.comp]
          rw [show j + (x + 1) = j + 1 + x by omega]
        rw [hRange]
        cases ht1 : fitSpokePure d linkL true i d j (p.subsU.getD j default) <;>
          cases ht2 : fitSubsListPure d linkL true i d rest (j + 1)
        · rw [ht1] at h1; dsimp only at h1; rw [← h1, Bool.false_and]
        · rw [ht1] at h1; dsimp only at h1; rw [← h1, Bool.false_and]
        · rw [ht1] at h1; rw [ht2] at h2; dsimp only at h1 h2; rw [← h2, Bool.and_false]
        · rw [ht1] at h1; rw [ht2] at h2; dsimp only at h1 h2; simp [condsSatPure_append, h1, h2]
    have hAll := hSubsLoop p.subsU.toList 0 (by simp [hszU, hdEq]) (fun idx hidx => by
      simpa using toList_getElem!_eq_getD p.subsU hidx)
    simp only [Nat.zero_add, Array.length_toList, hszU, ← hdEq] at hAll
    cases hts : fitSubsListPure d linkL true i d p.subsU.toList 0 with
    | none => rw [hts] at hAll; exact hAll
    | some raw =>
      rw [hts] at hAll
      rw [mergeCondsPure_iff α raw]
      exact hAll
  · have hcond : (5 ≤ d && d ≤ 8 && p.nU == d) = false := by
      simp [beq_eq_false_iff_ne.mpr (Ne.symm hdEq)]
    rw [if_neg (by rw [hcond]; decide)]
    simp [hdEq]

private theorem npriv_le_3_of_59 {x : ℕ} (h5 : 5 ≤ x) (h9 : x ≤ 9) : npriv x ≤ 3 := by
  rcases (show x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem segSlot_sub3_add1 {m u : ℕ} (hm5 : 5 ≤ m) (hm8 : m ≤ 8) (hu3 : 3 ≤ u) (hu : u ≤ m - 2) :
    segSlot m (u - 3 + 1) = u := by
  rcases (show m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 by omega) with rfl | rfl | rfl | rfl <;>
    (try omega) <;> decide

private theorem segSlot_sub2 {m u : ℕ} (hm6 : 6 ≤ m) (hm8 : m ≤ 8) (hu3 : 3 ≤ u) (hu : u ≤ m - 3) :
    segSlot m (u - 2) = u := by
  rcases (show m = 6 ∨ m = 7 ∨ m = 8 by omega) with rfl | rfl | rfl <;>
    rcases (show u = 3 ∨ u = 4 ∨ u = 5 by omega) with rfl | rfl | rfl <;>
    (try omega) <;> decide

private theorem segSlot_one {G : ℕ} (hG : 5 ≤ G) : segSlot G 1 = 3 := by
  unfold segSlot
  rcases (show min G 9 = 5 ∨ min G 9 = 6 ∨ min G 9 = 7 ∨ min G 9 = 8 ∨ min G 9 = 9 by omega)
    with h | h | h | h | h <;> rw [h] <;> simp [npriv] <;> omega

private theorem r2BaseAt_mono (linkW : List ℕ) {u1 u2 : ℕ} (hle : u1 ≤ u2) :
    r2BaseAt linkW u1 ≤ r2BaseAt linkW u2 := by
  induction u2 with
  | zero =>
    have : u1 = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    by_cases hk : u1 = k + 1
    · subst hk; exact le_rfl
    · have := ih (by omega)
      simp only [r2BaseAt]; omega

private theorem r2BaseAt_bound (linkW : List ℕ) (dW : ℕ)
    (hLink59 : ∀ u < dW, 5 ≤ linkW.getD u 5 ∧ linkW.getD u 5 ≤ 9) :
    r2BaseAt linkW dW ≤ 4 * dW := by
  have aux : ∀ u ≤ dW, r2BaseAt linkW u ≤ 4 * u := by
    intro u hu
    induction u with
    | zero => simp [r2BaseAt]
    | succ u' ih =>
      have h1 := ih (by omega)
      have h2 := hLink59 u' (by omega)
      have hnle := npriv_le_3_of_59 h2.1 h2.2
      simp only [r2BaseAt]; omega
  exact aux dW le_rfl

private theorem r2BaseAt_pos (linkW : List ℕ) {dW : ℕ} (hdW : 5 ≤ dW) :
    0 < r2BaseAt linkW dW := by
  have h1 : r2BaseAt linkW 1 ≤ r2BaseAt linkW dW := r2BaseAt_mono linkW (by omega)
  simp only [r2BaseAt] at h1
  omega

private theorem r2BaseAt_prev_mod (linkW : List ℕ) {dW i : ℕ}
    (hdW : 5 ≤ dW) (hi : i < dW) :
    (r2BaseAt linkW i + r2BaseAt linkW dW - 1) % r2BaseAt linkW dW =
      r2BaseAt linkW ((i + dW - 1) % dW) + npriv (linkW.getD ((i + dW - 1) % dW) 5) := by
  by_cases hi0 : i = 0
  · subst hi0
    have him1_eq : (0 + dW - 1) % dW = dW - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hdW_step : r2BaseAt linkW dW =
        r2BaseAt linkW (dW - 1) + npriv (linkW.getD (dW - 1) 5) + 1 := by
      conv_lhs => rw [show dW = (dW - 1) + 1 by omega]
      rfl
    rw [him1_eq]
    simp only [r2BaseAt, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have him1_eq : (i + dW - 1) % dW = i - 1 := by
      rw [show i + dW - 1 = (i - 1) + dW by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hi_step : r2BaseAt linkW i =
        r2BaseAt linkW (i - 1) + npriv (linkW.getD (i - 1) 5) + 1 := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rfl
    have hi_le : r2BaseAt linkW i ≤ r2BaseAt linkW dW := r2BaseAt_mono linkW (by omega)
    rw [him1_eq, show r2BaseAt linkW i + r2BaseAt linkW dW - 1 =
        (r2BaseAt linkW i - 1) + r2BaseAt linkW dW by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem symSpoke_incoming_ok {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (dW : ℕ) (linkW : List ℕ) (sec : ℕ → ℕ) (i L sj : ℕ)
    (hdW : 5 ≤ dW) (hdW_hi : dW ≤ 20) (hi : i < dW)
    (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hsj_lt : sj < L)
    (hLi0 : linkW.getD i 0 = L)
    (hdegWi : T'.graph.degree (oneRing T' D0 (sec i)) = L)
    (hCenter : clampedDeg T' D0.fst = min dW 9)
    (hSecIm1 : sec ((i + dW - 1) % dW) =
      (sec i + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst)
    (hSecIp1 : sec ((i + 1) % dW) = (sec i + 1) % T'.graph.degree D0.fst)
    (hLim1 : linkW.getD ((i + dW - 1) % dW) 0 =
      clampedDeg T' (oneRing T' D0 (sec ((i + dW - 1) % dW))))
    (hLip1 : linkW.getD ((i + 1) % dW) 0 =
      clampedDeg T' (oneRing T' D0 (sec ((i + 1) % dW)))) :
    match symSpoke dW linkW false i sj with
    | .const val => val = clampedDeg T' (oneRing T' (dartW T' D0 (sec i)) sj)
    | .var vc => assignOf T' D0 linkW dW sec vc =
        clampedDeg T' (oneRing T' (dartW T' D0 (sec i)) sj)
    | .invalid => False := by
  have hdT5 : 5 ≤ T'.graph.degree D0.fst := hmin D0.fst
  have him1_lt : (i + dW - 1) % dW < dW := Nat.mod_lt _ (by omega)
  unfold symSpoke
  rw [if_neg (by decide), hLi0]
  dsimp only
  by_cases hs0 : sj = 0
  · subst hs0; simp only [beq_self_eq_true, ite_true]
    change min dW 9 = clampedDeg T' (rotW T' D0 (sec i) 0)
    rw [rotW_zero, hCenter]
  · rw [if_neg (by rw [beq_iff_eq]; exact hs0)]
    by_cases hs1 : sj = 1
    · subst hs1; simp only [beq_self_eq_true, ite_true]
      change linkW.getD ((i + dW - 1) % dW) 0 = clampedDeg T' (rotW T' D0 (sec i) 1)
      rw [rotW_one htri D0 (sec i) (by omega), ← hSecIm1, hLim1]
    · rw [if_neg (by rw [beq_iff_eq]; exact hs1)]
      by_cases hsL1 : sj = L - 1
      · subst hsL1; rw [if_pos (by rw [beq_iff_eq])]; dsimp only
        change linkW.getD ((i + 1) % dW) 0 = clampedDeg T' (rotW T' D0 (sec i) (L - 1))
        rw [← hdegWi, rotW_last htri D0 (sec i) (by omega), ← hSecIp1, hLip1]
      · rw [if_neg (by rw [beq_iff_eq]; exact hsL1)]
        by_cases hs2 : sj = 2
        · subst hs2; simp only [beq_self_eq_true, ite_true]
          rw [assignOf_100 T' D0 linkW dW sec (show (i + dW - 1) % dW < 100 by omega), hSecIm1]
          have hmp : ((sec i + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst + 1) %
              T'.graph.degree D0.fst = sec i % T'.graph.degree D0.fst :=
            mod_pred_succ (by omega) (sec i)
          have hdEq : dartW T' D0 (((sec i + T'.graph.degree D0.fst - 1) %
              T'.graph.degree D0.fst + 1) % T'.graph.degree D0.fst) = dartW T' D0 (sec i) := by
            apply Dart.ext; apply Prod.ext
            · change oneRing T' D0 _ = oneRing T' D0 (sec i)
              rw [hmp, oneRing_mod]
            · rfl
          change clampedDeg T' (oneRing T' (dartW T' D0 _) 2) = _
          rw [hdEq]
        · rw [if_neg (by rw [beq_iff_eq]; exact hs2)]
          by_cases hsL2 : sj = L - 2
          · subst hsL2; rw [if_pos (by rw [beq_iff_eq])]; dsimp only
            rw [assignOf_100 T' D0 linkW dW sec (show i < 100 by omega)]
            change _ = clampedDeg T' (rotW T' D0 (sec i) (L - 2))
            rw [← hdegWi, ← rotW_shared_apex htri D0 (sec i) (by omega) (by omega)]
          · rw [if_neg (by rw [beq_iff_eq]; exact hsL2)]; dsimp only
            rw [assignOf_200 T' D0 linkW dW sec (show 3 * i + (sj - 3) < 100 by omega) (by omega),
                hdegWi]
            change _ = clampedDeg T' (rotW T' D0 (sec i) sj)
            rcases (show sj = 3 ∨ sj = 4 ∨ (sj = 5 ∧ L = 8) by omega) with rfl | rfl | ⟨rfl, rfl⟩ <;>
              simp

private theorem symHat_incoming_ok {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (dW : ℕ) (linkW : List ℕ) (sec : ℕ → ℕ) (i L sj : ℕ)
    (hdW : 5 ≤ dW) (hdW_hi : dW ≤ 20) (hi : i < dW)
    (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hsj_lt : sj < L)
    (hLi0 : linkW.getD i 0 = L)
    (hLink59 : ∀ u < dW, 5 ≤ linkW.getD u 5 ∧ linkW.getD u 5 ≤ 9)
    (getD5_eq_0 : ∀ u < dW, linkW.getD u 5 = linkW.getD u 0)
    (hnpriv_i : npriv (linkW.getD i 5) = L - 5)
    (hdegWi : T'.graph.degree (oneRing T' D0 (sec i)) = L)
    (hSecIm2 : sec ((i + dW - 2) % dW) =
      (sec ((i + dW - 1) % dW) + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst)
    (hSecIp1 : sec ((i + 1) % dW) = (sec i + 1) % T'.graph.degree D0.fst)
    (hSecIp2 : sec ((i + 2) % dW) = (sec ((i + 1) % dW) + 1) % T'.graph.degree D0.fst)
    (hLim1 : linkW.getD ((i + dW - 1) % dW) 0 =
      clampedDeg T' (oneRing T' D0 (sec ((i + dW - 1) % dW))))
    (hLim2 : linkW.getD ((i + dW - 2) % dW) 0 =
      clampedDeg T' (oneRing T' D0 (sec ((i + dW - 2) % dW))))
    (hLip1 : linkW.getD ((i + 1) % dW) 0 =
      clampedDeg T' (oneRing T' D0 (sec ((i + 1) % dW))))
    (hLip2 : linkW.getD ((i + 2) % dW) 0 =
      clampedDeg T' (oneRing T' D0 (sec ((i + 2) % dW))))
    (hRotSj0 : ∀ r, rotW T' (dartW T' D0 (sec i)) 0 r = oneRing T' D0 (sec i + r))
    (hRotSj1 : ∀ r, 1 ≤ r → rotW T' (dartW T' D0 (sec i)) 1 r =
      rotW T' D0 (sec ((i + dW - 1) % dW)) (r - 1))
    (hRotSjLast : ∀ r, rotW T' (dartW T' D0 (sec i)) (L - 1) r =
      rotW T' D0 (sec ((i + 1) % dW)) (r + 1))
    (hCrossLeft : ∀ r,
      rotW T' (dartW T' D0 (sec ((i + dW - 1) % dW)))
        (T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW))) - 2) r =
      rotW T' (dartW T' D0 (sec i)) 2 (r + 1)) :
    match symHat dW linkW false i sj with
    | .const val => val = clampedDeg T' (rotW T' (dartW T' D0 (sec i)) sj 2)
    | .var vc => assignOf T' D0 linkW dW sec vc =
        clampedDeg T' (rotW T' (dartW T' D0 (sec i)) sj 2)
    | .invalid => False := by
  have hdT5 : 5 ≤ T'.graph.degree D0.fst := hmin D0.fst
  have him1_lt : (i + dW - 1) % dW < dW := Nat.mod_lt _ (by omega)
  have him2_lt : (i + dW - 2) % dW < dW := Nat.mod_lt _ (by omega)
  have hip1_lt : (i + 1) % dW < dW := Nat.mod_lt _ (by omega)
  have hr2_bound := r2BaseAt_bound linkW dW hLink59
  unfold symHat
  rw [if_neg (by decide), hLi0]
  dsimp only
  by_cases hs0 : sj = 0
  · subst hs0; simp only [beq_self_eq_true, ite_true]
    rw [hLip2, hRotSj0 2]
    have heq2 : oneRing T' D0 (sec ((i + 2) % dW)) = oneRing T' D0 (sec i + 2) := by
      rw [hSecIp2, hSecIp1, Nat.add_mod ((sec i + 1) % T'.graph.degree D0.fst),
          Nat.mod_mod, ← Nat.add_mod, show sec i + 1 + 1 = sec i + 2 by omega, oneRing_mod]
    rw [heq2]
  · rw [if_neg (by rw [beq_iff_eq]; exact hs0)]
    by_cases hs1 : sj = 1
    · subst hs1; simp only [beq_self_eq_true, ite_true]
      rw [hLim2, hRotSj1 2 (by omega), show 2 - 1 = 1 from rfl,
          rotW_one htri D0 (sec ((i + dW - 1) % dW)) (by omega), ← hSecIm2]
    · rw [if_neg (by rw [beq_iff_eq]; exact hs1)]
      by_cases hsL1 : sj = L - 1
      · subst hsL1; rw [if_pos (by rw [beq_iff_eq])]
        rw [hRotSjLast 2]
        by_cases hLp5 : linkW.getD ((i + 1) % dW) 0 = 5
        · rw [if_pos (by rw [beq_iff_eq]; exact hLp5)]; dsimp only
          have hGp5 : T'.graph.degree (oneRing T' D0 (sec ((i + 1) % dW))) = 5 :=
            deg_eq_of_clampedDeg_le_8 (hLip1.symm.trans hLp5) (by omega)
          rw [assignOf_100 T' D0 linkW dW sec (show (i + 1) % dW < 100 by omega),
              rotW_shared_apex htri D0 (sec ((i + 1) % dW)) (by omega) (by omega), hGp5]
        · rw [if_neg (by rw [beq_iff_eq]; exact hLp5)]; dsimp only
          rw [show 200 + 3 * ((i + 1) % dW) = 200 + 3 * ((i + 1) % dW) + 0 by omega,
              assignOf_200 T' D0 linkW dW sec (show 3 * ((i + 1) % dW) + 0 < 100 by omega) (by omega)]
          simp
      · rw [if_neg (by rw [beq_iff_eq]; exact hsL1)]
        by_cases hs2 : sj = 2
        · subst hs2; simp only [beq_self_eq_true, ite_true]
          have hGm1_5 : 5 ≤ T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW))) := hmin _
          have hhat2 : rotW T' (dartW T' D0 (sec i)) 2 2 =
              rotW T' D0 (sec ((i + dW - 1) % dW))
                (T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW))) - 3) := by
            rw [← hCrossLeft 1,
                rotW_one htri (dartW T' D0 (sec ((i + dW - 1) % dW))) _
                  (by show 0 < T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW))); omega)]
            change rotW T' D0 (sec ((i + dW - 1) % dW)) _ = _
            congr 1
            have hG := hGm1_5
            set G := T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW)))
            change (G - 2 + G - 1) % G = G - 3
            rw [show G - 2 + G - 1 = (G - 3) + G by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [hhat2]
          have hLm1_59 : 5 ≤ linkW.getD ((i + dW - 1) % dW) 0 ∧
              linkW.getD ((i + dW - 1) % dW) 0 ≤ 9 := by
            rw [← getD5_eq_0 _ him1_lt]; exact hLink59 _ him1_lt
          by_cases hLm5 : linkW.getD ((i + dW - 1) % dW) 0 = 5
          · rw [if_pos (by rw [beq_iff_eq]; exact hLm5)]; dsimp only
            have hGm5 : T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW))) = 5 :=
              deg_eq_of_clampedDeg_le_8 (hLim1.symm.trans hLm5) (by omega)
            rw [assignOf_100 T' D0 linkW dW sec (show (i + dW - 2) % dW < 100 by omega),
                hSecIm2, hGm5]
            have hmp : ((sec ((i + dW - 1) % dW) + T'.graph.degree D0.fst - 1) %
                T'.graph.degree D0.fst + 1) % T'.graph.degree D0.fst =
                sec ((i + dW - 1) % dW) % T'.graph.degree D0.fst :=
              mod_pred_succ (by omega) _
            have hdEq : dartW T' D0 (((sec ((i + dW - 1) % dW) + T'.graph.degree D0.fst - 1) %
                T'.graph.degree D0.fst + 1) % T'.graph.degree D0.fst) =
                dartW T' D0 (sec ((i + dW - 1) % dW)) := by
              apply Dart.ext; apply Prod.ext
              · change oneRing T' D0 _ = oneRing T' D0 _
                rw [hmp, oneRing_mod]
              · rfl
            change clampedDeg T' (oneRing T' (dartW T' D0 _) 2) = _
            rw [hdEq]; rfl
          · rw [if_neg (by rw [beq_iff_eq]; exact hLm5)]; dsimp only
            have hnp_pos : 1 ≤ npriv (linkW.getD ((i + dW - 1) % dW) 0) ∧
                npriv (linkW.getD ((i + dW - 1) % dW) 0) ≤ 3 := by
              rcases (show linkW.getD ((i + dW - 1) % dW) 0 = 6 ∨
                      linkW.getD ((i + dW - 1) % dW) 0 = 7 ∨
                      linkW.getD ((i + dW - 1) % dW) 0 = 8 ∨
                      linkW.getD ((i + dW - 1) % dW) 0 = 9 by omega) with h | h | h | h <;>
                (rw [h]; simp [npriv])
            rw [assignOf_200 T' D0 linkW dW sec
                (show 3 * ((i + dW - 1) % dW) + (npriv (linkW.getD ((i + dW - 1) % dW) 0) - 1) < 100 by omega)
                (by omega)]
            rcases (show linkW.getD ((i + dW - 1) % dW) 0 = 6 ∨
                    linkW.getD ((i + dW - 1) % dW) 0 = 7 ∨
                    linkW.getD ((i + dW - 1) % dW) 0 = 8 ∨
                    linkW.getD ((i + dW - 1) % dW) 0 = 9 by omega) with h6 | h7 | h8 | h9
            · have hG := deg_eq_of_clampedDeg_le_8 (hLim1.symm.trans h6) (by omega)
              rw [h6]; simp [npriv, hG]
            · have hG := deg_eq_of_clampedDeg_le_8 (hLim1.symm.trans h7) (by omega)
              rw [h7]; simp [npriv, hG]
            · have hG := deg_eq_of_clampedDeg_le_8 (hLim1.symm.trans h8) (by omega)
              rw [h8]; simp [npriv, hG]
            · rw [h9]; simp [npriv]
        · rw [if_neg (by rw [beq_iff_eq]; exact hs2)]; dsimp only
          have hoff_lt : sj - 3 < npriv (linkW.getD i 5) + 1 := by rw [hnpriv_i]; omega
          have hbase_lt : r2BaseAt linkW i + (sj - 3) < r2BaseAt linkW dW := by
            have hle := r2BaseAt_mono linkW (show i + 1 ≤ dW by omega)
            have hstep : r2BaseAt linkW (i + 1) =
                r2BaseAt linkW i + (npriv (linkW.getD i 5) + 1) := rfl
            omega
          rw [show 300 + r2BaseAt linkW i + (sj - 3) = 300 + (r2BaseAt linkW i + (sj - 3)) by omega,
              assignOf_300 T' D0 linkW dW sec (by omega) hi hoff_lt rfl,
              hdegWi, segSlot_sub3_add1 hL5 hL8 (by omega) (by omega)]

private theorem symFan_incoming_ok {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (dW : ℕ) (linkW : List ℕ) (sec : ℕ → ℕ) (i L sj spHi fi : ℕ)
    (hdW : 5 ≤ dW) (hdW_hi : dW ≤ 20) (hi : i < dW)
    (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hsj_lt : sj < L)
    (hLi0 : linkW.getD i 0 = L)
    (hsp6 : 6 ≤ spHi) (hsp8 : spHi ≤ 8) (hfi_lt : fi < spHi - 5)
    (hLink59 : ∀ u < dW, 5 ≤ linkW.getD u 5 ∧ linkW.getD u 5 ≤ 9)
    (getD5_eq_0 : ∀ u < dW, linkW.getD u 5 = linkW.getD u 0)
    (hnpriv_i : npriv (linkW.getD i 5) = L - 5)
    (hdegWi : T'.graph.degree (oneRing T' D0 (sec i)) = L)
    (hCenter : clampedDeg T' D0.fst = min dW 9)
    (hSmallCenter : 6 ≤ dW ∧ dW ≤ 8 →
      T'.graph.degree D0.fst = dW ∧
      ∀ r < dW, clampedDeg T' (oneRing T' D0 (sec i + r)) = linkW.getD ((i + r) % dW) 0)
    (hSecIm2 : sec ((i + dW - 2) % dW) =
      (sec ((i + dW - 1) % dW) + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst)
    (hSecIp1 : sec ((i + 1) % dW) = (sec i + 1) % T'.graph.degree D0.fst)
    (hLim1 : linkW.getD ((i + dW - 1) % dW) 0 =
      clampedDeg T' (oneRing T' D0 (sec ((i + dW - 1) % dW))))
    (hLip1 : linkW.getD ((i + 1) % dW) 0 =
      clampedDeg T' (oneRing T' D0 (sec ((i + 1) % dW))))
    (hclX : clampedDeg T' (oneRing T' (dartW T' D0 (sec i)) sj) = spHi)
    (hdegX : T'.graph.degree (oneRing T' (dartW T' D0 (sec i)) sj) = spHi)
    (hxSj1 : oneRing T' (dartW T' D0 (sec i)) 1 = oneRing T' D0 (sec ((i + dW - 1) % dW)))
    (hxSjLast : oneRing T' (dartW T' D0 (sec i)) (L - 1) = oneRing T' D0 (sec ((i + 1) % dW)))
    (hRotSj0 : ∀ r, rotW T' (dartW T' D0 (sec i)) 0 r = oneRing T' D0 (sec i + r))
    (hRotSj1 : ∀ r, 1 ≤ r → rotW T' (dartW T' D0 (sec i)) 1 r =
      rotW T' D0 (sec ((i + dW - 1) % dW)) (r - 1))
    (hRotSjLast : ∀ r, rotW T' (dartW T' D0 (sec i)) (L - 1) r =
      rotW T' D0 (sec ((i + 1) % dW)) (r + 1))
    (hCrossLeft : ∀ r,
      rotW T' (dartW T' D0 (sec ((i + dW - 1) % dW)))
        (T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW))) - 2) r =
      rotW T' (dartW T' D0 (sec i)) 2 (r + 1))
    (hCrossRight : ∀ r,
      rotW T' (dartW T' D0 (sec i)) (L - 2) r =
      rotW T' (dartW T' D0 (sec ((i + 1) % dW))) 2 (r + 1)) :
    match symFan dW linkW false i sj (spHi - 5) fi with
    | .const val => val = clampedDeg T' (rotW T' (dartW T' D0 (sec i)) sj (3 + fi))
    | .var vc => assignOf T' D0 linkW dW sec vc =
        clampedDeg T' (rotW T' (dartW T' D0 (sec i)) sj (3 + fi))
    | .invalid => False := by
  have hdT5 : 5 ≤ T'.graph.degree D0.fst := hmin D0.fst
  have him1_lt : (i + dW - 1) % dW < dW := Nat.mod_lt _ (by omega)
  have him2_lt : (i + dW - 2) % dW < dW := Nat.mod_lt _ (by omega)
  have hip1_lt : (i + 1) % dW < dW := Nat.mod_lt _ (by omega)
  have hr2_bound := r2BaseAt_bound linkW dW hLink59
  have hr2_pos := r2BaseAt_pos linkW hdW
  unfold symFan
  rw [if_neg (by decide), hLi0]
  dsimp only
  by_cases hs0 : sj = 0
  · subst hs0
    simp only [beq_self_eq_true, ite_true]
    have hx0 : oneRing T' (dartW T' D0 (sec i)) 0 = D0.fst := rotW_zero T' D0 (sec i)
    rw [hx0] at hclX hdegX
    have hdW_eq : dW = spHi := by rw [hCenter] at hclX; omega
    have hdW68 : 6 ≤ dW ∧ dW ≤ 8 := by omega
    have hcond0 : (6 ≤ dW && dW ≤ 8 && fi < dW - 5) = true := by
      simp [hdW68.1, hdW68.2, show fi < dW - 5 by omega]
    rw [if_pos hcond0]; dsimp only
    have hsc := (hSmallCenter hdW68).2 (3 + fi) (by omega)
    rw [hRotSj0 (3 + fi), show i + 3 + fi = i + (3 + fi) by omega, ← hsc]
  · rw [if_neg (by rw [beq_iff_eq]; exact hs0)]
    by_cases hs1 : sj = 1
    · subst hs1
      simp only [beq_self_eq_true, ite_true]
      rw [hxSj1] at hclX hdegX
      have hLm1_val : linkW.getD ((i + dW - 1) % dW) 0 = spHi := by rw [hLim1, hclX]
      have hcond1 : (6 ≤ linkW.getD ((i + dW - 1) % dW) 0 &&
          linkW.getD ((i + dW - 1) % dW) 0 ≤ 8 &&
          fi < linkW.getD ((i + dW - 1) % dW) 0 - 5) = true := by
        rw [hLm1_val]; simp [hsp6, hsp8, hfi_lt]
      rw [if_pos hcond1, hRotSj1 (3 + fi) (by omega), show 3 + fi - 1 = 2 + fi by omega]
      by_cases hfi0 : fi = 0
      · subst hfi0
        simp only [beq_self_eq_true, ite_true, Nat.add_zero]
        rw [assignOf_100 T' D0 linkW dW sec (show (i + dW - 2) % dW < 100 by omega), hSecIm2]
        have hmp : ((sec ((i + dW - 1) % dW) + T'.graph.degree D0.fst - 1) %
            T'.graph.degree D0.fst + 1) % T'.graph.degree D0.fst =
            sec ((i + dW - 1) % dW) % T'.graph.degree D0.fst :=
          mod_pred_succ (by omega) _
        have hdEq : dartW T' D0 (((sec ((i + dW - 1) % dW) + T'.graph.degree D0.fst - 1) %
            T'.graph.degree D0.fst + 1) % T'.graph.degree D0.fst) =
            dartW T' D0 (sec ((i + dW - 1) % dW)) := by
          apply Dart.ext; apply Prod.ext
          · change oneRing T' D0 _ = oneRing T' D0 _
            rw [hmp, oneRing_mod]
          · rfl
        change clampedDeg T' (oneRing T' (dartW T' D0 _) 2) = _
        rw [hdEq]; rfl
      · rw [if_neg (by rw [beq_iff_eq]; exact hfi0)]; dsimp only
        rw [assignOf_200 T' D0 linkW dW sec
            (show 3 * ((i + dW - 1) % dW) + (fi - 1) < 100 by omega) (by omega)]
        rcases (show fi = 1 ∨ fi = 2 by omega) with rfl | rfl <;> simp
    · rw [if_neg (by rw [beq_iff_eq]; exact hs1)]
      by_cases hsL1 : sj = L - 1
      · subst hsL1
        rw [if_pos (by rw [beq_iff_eq])]
        rw [hxSjLast] at hclX hdegX
        have hLp1_val : linkW.getD ((i + 1) % dW) 0 = spHi := by rw [hLip1, hclX]
        have hcondL1 : (6 ≤ linkW.getD ((i + 1) % dW) 0 &&
            linkW.getD ((i + 1) % dW) 0 ≤ 8 &&
            fi < linkW.getD ((i + 1) % dW) 0 - 5) = true := by
          rw [hLp1_val]; simp [hsp6, hsp8, hfi_lt]
        rw [if_pos hcondL1, hRotSjLast (3 + fi), show 3 + fi + 1 = 4 + fi by omega]
        by_cases hfi_next : fi + 1 < linkW.getD ((i + 1) % dW) 0 - 5
        · rw [if_pos hfi_next]; dsimp only
          rw [assignOf_200 T' D0 linkW dW sec
              (show 3 * ((i + 1) % dW) + (fi + 1) < 100 by omega) (by omega)]
          rw [hLp1_val] at hfi_next
          rcases (show fi = 0 ∨ (fi = 1 ∧ spHi = 8) by omega) with rfl | ⟨rfl, h8⟩
          · simp
          · simp [hdegX, h8]
        · rw [if_neg hfi_next]; dsimp only
          rw [hLp1_val] at hfi_next
          have hfi_eq : 4 + fi = spHi - 2 := by omega
          rw [assignOf_100 T' D0 linkW dW sec (show (i + 1) % dW < 100 by omega),
              rotW_shared_apex htri D0 (sec ((i + 1) % dW)) (by omega) (by omega), hdegX, hfi_eq]
      · rw [if_neg (by rw [beq_iff_eq]; exact hsL1)]
        by_cases hs2 : sj = 2
        · subst hs2
          simp only [beq_self_eq_true, ite_true]
          by_cases hfi0 : fi = 0
          · subst hfi0
            simp only [beq_self_eq_true, ite_true, Nat.add_zero]
            have hmPrev_lt : (r2BaseAt linkW i + r2BaseAt linkW dW - 1) % r2BaseAt linkW dW < 100 := by
              have := Nat.mod_lt (r2BaseAt linkW i + r2BaseAt linkW dW - 1) hr2_pos
              omega
            rw [assignOf_300 T' D0 linkW dW sec hmPrev_lt him1_lt (Nat.lt_succ_self _)
                (r2BaseAt_prev_mod linkW hdW hi)]
            have hminGm1 : min (T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW)))) 9 =
                linkW.getD ((i + dW - 1) % dW) 5 := by
              rw [getD5_eq_0 _ him1_lt, hLim1]; rfl
            have hseg : segSlot (T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW))))
                (npriv (linkW.getD ((i + dW - 1) % dW) 5) + 1) =
                T'.graph.degree (oneRing T' D0 (sec ((i + dW - 1) % dW))) - 2 := by
              unfold segSlot; rw [hminGm1]; simp
            rw [hseg, hCrossLeft 2]
          · rw [if_neg (by rw [beq_iff_eq]; exact hfi0)]; dsimp only
            rw [show 400 + 3 * r2BaseAt linkW i + (fi - 1) =
                400 + 3 * (r2BaseAt linkW i + 0) + (fi - 1) by omega,
                assignOf_400 T' D0 linkW dW sec hi (by omega) (by omega)]
            simp [show 4 + (fi - 1) = 3 + fi by omega]
        · rw [if_neg (by rw [beq_iff_eq]; exact hs2)]
          by_cases hsL2 : sj = L - 2
          · subst hsL2
            rw [if_pos (by rw [beq_iff_eq])]
            by_cases hfi_next : fi + 1 < spHi - 5
            · rw [if_pos hfi_next]; dsimp only
              rw [show 400 + 3 * r2BaseAt linkW ((i + 1) % dW) + fi =
                  400 + 3 * (r2BaseAt linkW ((i + 1) % dW) + 0) + fi by omega,
                  assignOf_400 T' D0 linkW dW sec hip1_lt (by omega) (by omega)]
              simp only [beq_self_eq_true, ite_true]
              rw [hCrossRight (3 + fi), show 3 + fi + 1 = 4 + fi by omega]
            · rw [if_neg hfi_next]; dsimp only
              have hfi_eq : 3 + fi = spHi - 3 := by omega
              have hmCur_lt : r2BaseAt linkW ((i + 1) % dW) < 100 := by
                have hle := r2BaseAt_mono linkW (show (i + 1) % dW + 1 ≤ dW by omega)
                have hstep : r2BaseAt linkW ((i + 1) % dW + 1) =
                    r2BaseAt linkW ((i + 1) % dW) + (npriv (linkW.getD ((i + 1) % dW) 5) + 1) := rfl
                omega
              rw [assignOf_300 T' D0 linkW dW sec hmCur_lt hip1_lt (by omega) (Nat.add_zero _).symm]
              have hGp1_5 : 5 ≤ T'.graph.degree (oneRing T' D0 (sec ((i + 1) % dW))) := hmin _
              rw [segSlot_one hGp1_5]
              have hew2_eq : oneRing T' (dartW T' D0 (sec ((i + 1) % dW))) 2 =
                  oneRing T' (dartW T' D0 (sec i)) (L - 2) := by
                change rotW T' D0 (sec ((i + 1) % dW)) 2 = rotW T' D0 (sec i) (L - 2)
                rw [← hdegWi, hSecIp1]
                exact rotW_shared_apex htri D0 (sec i) (by omega) (by omega)
              have hew2_deg : T'.graph.degree (oneRing T' (dartW T' D0 (sec ((i + 1) % dW))) 2) = spHi := by
                rw [hew2_eq]; exact hdegX
              have hsh := rotW_shared_apex htri (dartW T' D0 (sec ((i + 1) % dW))) 2
                (by show 0 < T'.graph.degree (oneRing T' D0 (sec ((i + 1) % dW))); omega)
                (by rw [hew2_deg]; omega)
              have hmod2 : (2 + 1) % T'.graph.degree (dartW T' D0 (sec ((i + 1) % dW))).fst = 3 :=
                Nat.mod_eq_of_lt (by show 3 < T'.graph.degree (oneRing T' D0 (sec ((i + 1) % dW))); omega)
              rw [hmod2, hew2_deg] at hsh
              rw [hsh, hfi_eq, hCrossRight (spHi - 3), show spHi - 3 + 1 = spHi - 2 by omega]
          · rw [if_neg (by rw [beq_iff_eq]; exact hsL2)]; dsimp only
            have hoff_lt : sj - 2 < npriv (linkW.getD i 5) + 1 := by rw [hnpriv_i]; omega
            rw [assignOf_400 T' D0 linkW dW sec hi hoff_lt (by omega),
                if_neg (by rw [beq_iff_eq]; omega), hdegWi,
                segSlot_sub2 (by omega) hL8 (by omega) (by omega)]

set_option maxHeartbeats 800000 in
/-- **General Incoming Sector Evaluation Equivalence**
    (covers BOTH `W = (d, linkL)` at sector `i` AND `W10 = (10, [a+5,b+5,c+5,dd+5,e+5,5,5,5,5,5])`
    at sector `2` when `d ≥ 9`!). -/
theorem fitRulePure_incoming_iff {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (dW : ℕ) (linkW : List ℕ) (sec : ℕ → ℕ) (i : ℕ)
    (hdW : 5 ≤ dW) (hdW_hi : dW ≤ 20) (hi : i < dW)
    (hLenW : linkW.length = dW)
    (hLink59 : ∀ u < dW, 5 ≤ linkW.getD u 5 ∧ linkW.getD u 5 ≤ 9)
    (hCenter : clampedDeg T' D0.fst = min dW 9)
    (hSmallCenter : 6 ≤ dW ∧ dW ≤ 8 →
      T'.graph.degree D0.fst = dW ∧
      ∀ r < dW, clampedDeg T' (oneRing T' D0 (sec i + r)) = linkW.getD ((i + r) % dW) 0)
    (hSecIm1 : sec ((i + dW - 1) % dW) =
      (sec i + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst)
    (hSecIm2 : sec ((i + dW - 2) % dW) =
      (sec ((i + dW - 1) % dW) + T'.graph.degree D0.fst - 1) % T'.graph.degree D0.fst)
    (hSecIp1 : sec ((i + 1) % dW) = (sec i + 1) % T'.graph.degree D0.fst)
    (hSecIp2 : sec ((i + 2) % dW) = (sec ((i + 1) % dW) + 1) % T'.graph.degree D0.fst)
    (hDeg5 : ∀ u ∈ [(i + dW - 2) % dW, (i + dW - 1) % dW, i, (i + 1) % dW, (i + 2) % dW],
      linkW.getD u 0 = clampedDeg T' (oneRing T' D0 (sec u)))
    {p : Part3B} (hp : validRulePure p = true) :
    let α := assignOf T' D0 linkW dW sec
    let ei := dartW T' D0 (sec i)
    (match fitRulePure dW linkW false i p with
     | some cs => condsSatPure α cs
     | none => false) = ruleFiresAtDart T' ei p := by
  dsimp only
  set dT := T'.graph.degree D0.fst
  have hdT5 : 5 ≤ dT := hmin D0.fst
  set α := assignOf T' D0 linkW dW sec
  set ei := dartW T' D0 (sec i)
  have hei_fst : ei.fst = oneRing T' D0 (sec i) := rfl
  have hpValid := hp
  simp only [validRulePure, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hpValid
  obtain ⟨⟨⟨⟨⟨hnV, _⟩, hnU5, hnU8⟩, hszU⟩, hwNe⟩, hsbValid⟩ := hpValid
  have getD5_eq_0 : ∀ u < dW, linkW.getD u 5 = linkW.getD u 0 := by
    intro u hu
    have hu' : u < linkW.length := by omega
    simp [List.getD_eq_getElem?_getD, hu']
  set L := linkW.getD i 0
  have hLi_deg : L = clampedDeg T' (oneRing T' D0 (sec i)) :=
    hDeg5 i (by simp)
  unfold fitRulePure ruleFiresAtDart
  have hguardF : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = false := by
    simp [hnV, hwNe, hszU]
  rw [if_neg (by rw [hguardF]; decide), if_neg (by decide)]
  rw [hei_fst]
  simp only [hnV, hnU5, hnU8, and_self, decide_true, hszU, beq_self_eq_true, Bool.true_and]
  change (match if (decide (L ≤ 8) && p.nU == L) = true then
            match fitSubsListPure dW linkW false i L p.subsU.toList 0 with
            | none => none
            | some raw => mergeCondsPure raw
          else none with
          | some cs => condsSatPure α cs
          | none => false) = _
  by_cases hL_eq : L ≤ 8 ∧ p.nU = L
  · obtain ⟨hL8, hpL⟩ := hL_eq
    have hcond : (decide (L ≤ 8) && p.nU == L) = true := by simp [hL8, hpL]
    rw [if_pos hcond]
    have hdegWi : T'.graph.degree (oneRing T' D0 (sec i)) = L :=
      deg_eq_of_clampedDeg_le_8 hLi_deg.symm hL8
    rw [hdegWi, hpL]
    simp only [decide_true, Bool.true_and]
    have hL5 : 5 ≤ L := by omega
    set im1 := (i + dW - 1) % dW
    set im2 := (i + dW - 2) % dW
    set ip1 := (i + 1) % dW
    set ip2 := (i + 2) % dW
    have him1_lt : im1 < dW := Nat.mod_lt _ (by omega)
    have him2_lt : im2 < dW := Nat.mod_lt _ (by omega)
    have hip1_lt : ip1 < dW := Nat.mod_lt _ (by omega)
    have hip2_lt : ip2 < dW := Nat.mod_lt _ (by omega)
    have hLim1 : linkW.getD im1 0 = clampedDeg T' (oneRing T' D0 (sec im1)) := hDeg5 im1 (by simp [im1])
    have hLim2 : linkW.getD im2 0 = clampedDeg T' (oneRing T' D0 (sec im2)) := hDeg5 im2 (by simp [im2])
    have hLip1 : linkW.getD ip1 0 = clampedDeg T' (oneRing T' D0 (sec ip1)) := hDeg5 ip1 (by simp [ip1])
    have hLip2 : linkW.getD ip2 0 = clampedDeg T' (oneRing T' D0 (sec ip2)) := hDeg5 ip2 (by simp [ip2])
    -- Cross-sector helper identities around D0
    have hOneEi : ∀ sj, oneRing T' ei sj = rotW T' D0 (sec i) sj := fun _ => rfl
    -- Re-anchoring at sj = 0 (x = v0)
    have hRotSj0 : ∀ r, rotW T' ei 0 r = oneRing T' D0 (sec i + r) := by
      intro r
      have hd0 : dartW T' ei 0 = (⇑T'.rotation.next)^[sec i] D0 := by
        rw [oneRing_dart_iter]
        apply Dart.ext; apply Prod.ext
        · exact rotW_zero T' D0 (sec i)
        · rfl
      change oneRing T' (dartW T' ei 0) r = _
      rw [hd0, oneRing_iter_dart, Nat.add_comm]
    -- Re-anchoring at sj = 1 (x = w_{im1})
    have hxSj1 : oneRing T' ei 1 = oneRing T' D0 (sec im1) := by
      rw [hOneEi, rotW_one htri D0 (sec i) (by omega), ← hSecIm1]
    have hRotSj1 : ∀ r, 1 ≤ r →
        rotW T' ei 1 r = rotW T' D0 (sec im1) (r - 1) := by
      intro r hr1
      set Gm1 := T'.graph.degree (oneRing T' D0 (sec im1))
      have hGm1 : 5 ≤ Gm1 := hmin _
      have hlast : rotW T' D0 (sec im1) (Gm1 - 1) = oneRing T' D0 (sec i) := by
        rw [rotW_last htri D0 (sec im1) (by omega), hSecIm1]
        change oneRing T' D0 (((sec i + dT - 1) % dT + 1) % dT) = _
        rw [mod_pred_succ (by omega) (sec i), oneRing_mod]
      have hre := rotW_reanchor T' D0 ei (sec im1) 1 (Gm1 - 1) hxSj1 hlast r
      rw [hre, show r + (Gm1 - 1) = (r - 1) + Gm1 by omega]
      exact oneRing_per T' (dartW T' D0 (sec im1)) (r - 1)
    -- Re-anchoring at sj = L - 1 (x = w_{ip1})
    have hxSjLast : oneRing T' ei (L - 1) = oneRing T' D0 (sec ip1) := by
      rw [hOneEi, ← hdegWi, rotW_last htri D0 (sec i) (by omega), ← hSecIp1]
    have hRotSjLast : ∀ r, rotW T' ei (L - 1) r = rotW T' D0 (sec ip1) (r + 1) := by
      intro r
      have hone1 : rotW T' D0 (sec ip1) 1 = oneRing T' D0 (sec i) := by
        rw [rotW_one htri D0 (sec ip1) (by omega), hSecIp1]
        change oneRing T' D0 (((sec i + 1) % dT + dT - 1) % dT) = _
        rw [mod_succ_pred (by omega) (sec i), oneRing_mod]
      exact rotW_reanchor T' D0 ei (sec ip1) (L - 1) 1 hxSjLast hone1 r
    -- Re-anchoring across shared 2-ring vertex s_{im1} (between w_{im1} and w_i)
    have hCrossLeft : ∀ r,
        rotW T' (dartW T' D0 (sec im1)) (T'.graph.degree (oneRing T' D0 (sec im1)) - 2) r =
        rotW T' ei 2 (r + 1) := by
      intro r
      set Gm1 := T'.graph.degree (oneRing T' D0 (sec im1))
      have hGm1 : 5 ≤ Gm1 := hmin _
      have hz : oneRing T' (dartW T' D0 (sec im1)) (Gm1 - 2) = oneRing T' ei 2 := by
        change rotW T' D0 (sec im1) (Gm1 - 2) = rotW T' D0 (sec i) 2
        have hsh := rotW_shared_apex htri D0 (sec im1) (by omega) (by omega)
        have hmod : (sec im1 + 1) % dT = sec i % dT := by
          rw [hSecIm1]; exact mod_pred_succ (by omega) (sec i)
        have heqD : dartW T' D0 ((sec im1 + 1) % dT) = dartW T' D0 (sec i) := by
          apply Dart.ext; apply Prod.ext
          · change oneRing T' D0 ((sec im1 + 1) % dT) = oneRing T' D0 (sec i)
            rw [hmod, oneRing_mod]
          · rfl
        change oneRing T' (dartW T' D0 ((sec im1 + 1) % dT)) 2 = _ at hsh
        rw [heqD] at hsh
        exact hsh.symm
      have hfst1 : rotW T' ei 2 1 = oneRing T' D0 (sec im1) := by
        rw [rotW_one htri ei 2 (by show 0 < T'.graph.degree (oneRing T' D0 (sec i)); omega)]
        have hm : (2 + T'.graph.degree ei.fst - 1) % T'.graph.degree ei.fst = 1 := by
          rw [hei_fst, hdegWi, show 2 + L - 1 = 1 + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hm]; exact hxSj1
      exact rotW_reanchor T' ei (dartW T' D0 (sec im1)) 2 (Gm1 - 2) 1 hz hfst1 r
    -- Re-anchoring across shared 2-ring vertex s_i (between w_i and w_{ip1})
    have hCrossRight : ∀ r,
        rotW T' ei (L - 2) r = rotW T' (dartW T' D0 (sec ip1)) 2 (r + 1) := by
      intro r
      have hz : oneRing T' ei (L - 2) = oneRing T' (dartW T' D0 (sec ip1)) 2 := by
        change rotW T' D0 (sec i) (L - 2) = rotW T' D0 (sec ip1) 2
        rw [← hdegWi, hSecIp1]
        exact (rotW_shared_apex htri D0 (sec i) (by omega) (by omega)).symm
      have hfst1 : rotW T' (dartW T' D0 (sec ip1)) 2 1 = oneRing T' D0 (sec i) := by
        set Gp1 := T'.graph.degree (oneRing T' D0 (sec ip1))
        have hGp1 : 5 ≤ Gp1 := hmin _
        rw [rotW_one htri (dartW T' D0 (sec ip1)) 2 (by show 0 < Gp1; omega)]
        have hm : (2 + Gp1 - 1) % Gp1 = 1 := by
          rw [show 2 + Gp1 - 1 = 1 + Gp1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        change oneRing T' (dartW T' D0 (sec ip1)) ((2 + Gp1 - 1) % Gp1) = _
        rw [hm]
        change rotW T' D0 (sec ip1) 1 = _
        rw [rotW_one htri D0 (sec ip1) (by omega), hSecIp1]
        change oneRing T' D0 (((sec i + 1) % dT + dT - 1) % dT) = _
        rw [mod_succ_pred (by omega) (sec i), oneRing_mod]
      exact rotW_reanchor T' (dartW T' D0 (sec ip1)) ei 2 (L - 2) 1 hz hfst1 r
    have hnpriv_i : npriv (linkW.getD i 5) = L - 5 := by
      rw [getD5_eq_0 i hi]
      change npriv L = L - 5
      rcases (show L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 by omega) with h | h | h | h <;> simp [h, npriv]
    -- Per-spoke equivalence
    have hSpoke : ∀ j < L,
        let sb := p.subsU.getD j default
        (match fitSpokePure dW linkW false i L j sb with
         | some cs => condsSatPure α cs
         | none => false) = subFiresAtSpoke T' ei L j sb := by
      intro j hj
      dsimp only
      set sb := p.subsU.getD j default
      have hsb_mem : sb ∈ p.subsU.toList :=
        array_getD_mem_toList p.subsU (by omega) default
      obtain ⟨⟨⟨hspLo, hhatLo⟩, hfansLo⟩, hfanStruct⟩ := hsbValid sb hsb_mem
      unfold fitSpokePure subFiresAtSpoke
      dsimp only
      generalize hsj_def : (L - 2 + j) % L = sj
      have hsj_lt : sj < L := by rw [← hsj_def]; exact Nat.mod_lt _ (by omega)
      have hSymSp := symSpoke_incoming_ok htri hmin D0 dW linkW sec i L sj
        hdW hdW_hi hi hL5 hL8 hsj_lt rfl hdegWi hCenter hSecIm1 hSecIp1 hLim1 hLip1
      have hSymHat := symHat_incoming_ok htri hmin D0 dW linkW sec i L sj
        hdW hdW_hi hi hL5 hL8 hsj_lt rfl hLink59 getD5_eq_0 hnpriv_i hdegWi
        hSecIm2 hSecIp1 hSecIp2 hLim1 hLim2 hLip1 hLip2
        hRotSj0 hRotSj1 hRotSjLast hCrossLeft
      -- Combine Spoke, Hat, and Fans for spoke j
      have hSp := testSymPure_iff (α := α) (sd := symSpoke dW linkW false i sj) (r := sb.sp)
        (degActual := clampedDeg T' (oneRing T' ei sj)) hspLo (clampedDeg_bounds hmin _) hSymSp
      cases hts : testSymPure (symSpoke dW linkW false i sj) sb.sp with
      | none =>
        rw [hts] at hSp; dsimp only at hSp; rw [← hSp, Bool.false_and, Bool.false_and]
      | some cSp =>
        rw [hts] at hSp; dsimp only at hSp
        have hSpTrue : sb.sp.contains (clampedDeg T' (oneRing T' ei sj)) = condsSatPure α cSp := hSp.symm
        have hHat : (match (if sb.hat.isFull then some [] else testSymPure (symHat dW linkW false i sj) sb.hat) with
                     | some cs => condsSatPure α cs
                     | none => false) =
            (sb.hat.isFull || sb.hat.contains (clampedDeg T' (rotW T' ei sj 2))) := by
          by_cases hhF : sb.hat.isFull = true
          · simp [hhF, condsSatPure]
          · have hhF' : sb.hat.isFull = false := Bool.eq_false_iff.mpr hhF
            rw [if_neg hhF, hhF', Bool.false_or]
            exact testSymPure_iff hhatLo (clampedDeg_bounds hmin _) hSymHat
        cases hth : (if sb.hat.isFull then some [] else testSymPure (symHat dW linkW false i sj) sb.hat) with
        | none =>
          rw [hth] at hHat
          dsimp only at hHat
          change false = (sb.sp.contains (clampedDeg T' (oneRing T' ei sj)) &&
            (sb.hat.isFull || sb.hat.contains (clampedDeg T' (rotW T' ei sj 2))) && _)
          rw [← hHat, Bool.and_false, Bool.false_and]
        | some cHat =>
          rw [hth] at hHat
          dsimp only at hHat
          by_cases hfF : sb.fans.toList.all Range.isFull = true
          · rw [if_pos hfF]
            dsimp only
            rw [condsSatPure_append, condsSatPure_append, hHat]
            have hcEmpty : condsSatPure α [] = true := rfl
            rw [hcEmpty, Bool.and_true]
            change _ = (sb.sp.contains (clampedDeg T' (oneRing T' ei sj)) &&
              (sb.hat.isFull || sb.hat.contains (clampedDeg T' (rotW T' ei sj 2))) && _)
            rw [hSpTrue, hfF, Bool.true_or, Bool.and_true]
          · have hfF' : sb.fans.toList.all Range.isFull = false := Bool.eq_false_iff.mpr hfF
            rw [if_neg hfF]
            rcases Bool.or_eq_true _ _ |>.mp hfanStruct with hbad | hfanR
            · exact absurd hbad hfF
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfanR
            obtain ⟨⟨hspEq, hsp6, hsp8⟩, hfsz⟩ := hfanR
            have hcondF : (sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                sb.fans.toList.length == sb.sp.lo - 5) = true := by
              simp [← hspEq, hsp6, hsp8, hfsz]
            rw [if_pos hcondF]
            change _ = (sb.sp.contains (clampedDeg T' (oneRing T' ei sj)) &&
              (sb.hat.isFull || sb.hat.contains (clampedDeg T' (rotW T' ei sj 2))) &&
              (sb.fans.toList.all Range.isFull || _))
            rw [hfF', Bool.false_or]
            by_cases hcSp : condsSatPure α cSp = true
            · have hContain : sb.sp.contains (clampedDeg T' (oneRing T' ei sj)) = true := by
                rw [hSpTrue, hcSp]
              simp only [Range.contains, Bool.and_eq_true, decide_eq_true_eq, hspEq] at hContain
              have hclX : clampedDeg T' (oneRing T' ei sj) = sb.sp.hi := by omega
              have hdegX : T'.graph.degree (oneRing T' ei sj) = sb.sp.hi :=
                deg_eq_of_clampedDeg_le_8 hclX (by omega)
              have hdegCheck : T'.graph.degree (oneRing T' ei sj) = sb.fans.size + 5 := by omega
              simp only [hdegCheck, decide_true, Bool.true_and]
              -- Prove hSymFan for each fi < sb.sp.hi - 5
              have hSymFanAll : ∀ fi < sb.sp.hi - 5,
                  match symFan dW linkW false i sj (sb.sp.lo - 5) fi with
                  | .const val => val = clampedDeg T' (rotW T' ei sj (3 + fi))
                  | .var vc => α vc = clampedDeg T' (rotW T' ei sj (3 + fi))
                  | .invalid => False := by
                intro fi hfi_lt
                rw [hspEq]
                exact symFan_incoming_ok htri hmin D0 dW linkW sec i L sj sb.sp.hi fi
                  hdW hdW_hi hi hL5 hL8 hsj_lt rfl (by omega) (by omega) hfi_lt
                  hLink59 getD5_eq_0 hnpriv_i hdegWi hCenter hSmallCenter
                  hSecIm2 hSecIp1 hLim1 hLip1 hclX hdegX hxSj1 hxSjLast
                  hRotSj0 hRotSj1 hRotSjLast hCrossLeft hCrossRight
              -- Induction over fans list
              have hFansLoop : ∀ (rem : List Range) (fi : ℕ),
                  fi + rem.length = sb.fans.size →
                  (∀ r ∈ rem, r.lo ≤ r.hi) →
                  (∀ idx < rem.length, rem.getD idx ⟨5, 9⟩ = sb.fans.getD (fi + idx) ⟨5, 9⟩) →
                  (match fitFansListPure dW linkW false i sj (sb.sp.lo - 5) rem fi with
                   | some cs => condsSatPure α cs
                   | none => false) =
                  (List.range rem.length).all fun idx =>
                    (sb.fans.getD (fi + idx) ⟨5, 9⟩).contains
                      (clampedDeg T' (rotW T' ei sj (3 + (fi + idx)))) := by
                intro rem
                induction rem with
                | nil => intros; simp only [fitFansListPure, condsSatPure, List.length_nil, List.range_zero, List.all_nil]
                | cons rf rest ih =>
                  intro fi hsum hremLo hremGet
                  unfold fitFansListPure
                  have hfi_lt : fi < sb.sp.hi - 5 := by rw [List.length_cons] at hsum; omega
                  have h1 := testSymPure_iff (α := α)
                    (sd := symFan dW linkW false i sj (sb.sp.lo - 5) fi) (r := rf)
                    (degActual := clampedDeg T' (rotW T' ei sj (3 + fi)))
                    (hremLo rf List.mem_cons_self) (clampedDeg_bounds hmin _) (hSymFanAll fi hfi_lt)
                  have hrf0 : rf = sb.fans.getD fi ⟨5, 9⟩ := by
                    have h0 := hremGet 0 (by rw [List.length_cons]; omega)
                    rwa [List.getD_cons_zero, Nat.add_zero] at h0
                  have h2 := ih (fi + 1) (by rw [List.length_cons] at hsum; omega)
                    (fun r hr => hremLo r (List.mem_cons_of_mem _ hr))
                    (fun idx hidx => by
                      have h1' := hremGet (idx + 1) (by rw [List.length_cons]; omega)
                      rwa [List.getD_cons_succ, show fi + (idx + 1) = fi + 1 + idx by omega] at h1')
                  have hRangeSucc : ((List.range (rf :: rest).length).all fun idx =>
                      (sb.fans.getD (fi + idx) ⟨5, 9⟩).contains
                        (clampedDeg T' (rotW T' ei sj (3 + (fi + idx))))) =
                      ((sb.fans.getD fi ⟨5, 9⟩).contains (clampedDeg T' (rotW T' ei sj (3 + fi))) &&
                       (List.range rest.length).all fun idx =>
                        (sb.fans.getD (fi + 1 + idx) ⟨5, 9⟩).contains
                          (clampedDeg T' (rotW T' ei sj (3 + (fi + 1 + idx))))) := by
                    rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
                    congr 1
                    apply List.all_congr rfl; intro x; dsimp only [Function.comp]
                    rw [show fi + (x + 1) = fi + 1 + x by omega]
                  rw [hRangeSucc]
                  rw [hrf0] at h1 ⊢
                  cases ht1 : testSymPure (symFan dW linkW false i sj (sb.sp.lo - 5) fi) (sb.fans.getD fi ⟨5, 9⟩) <;>
                    cases ht2 : fitFansListPure dW linkW false i sj (sb.sp.lo - 5) rest (fi + 1)
                  · rw [ht1] at h1; dsimp only at h1; rw [← h1, Bool.false_and]
                  · rw [ht1] at h1; dsimp only at h1; rw [← h1, Bool.false_and]
                  · rw [ht1] at h1; rw [ht2] at h2; dsimp only at h1 h2; rw [← h2, Bool.and_false]
                  · rw [ht1] at h1; rw [ht2] at h2; dsimp only at h1 h2 ⊢
                    rw [condsSatPure_append, h1, h2]
              have hFL := hFansLoop sb.fans.toList 0 (by rw [Nat.zero_add, Array.length_toList]) hfansLo
                (fun idx _ => by rw [Nat.zero_add]; exact (array_getD_toList sb.fans idx ⟨5, 9⟩).symm)
              simp only [Nat.zero_add, Array.length_toList] at hFL
              cases htf : fitFansListPure dW linkW false i sj (sb.sp.lo - 5) sb.fans.toList 0 with
              | none => rw [htf] at hFL; dsimp only at hFL ⊢; rw [← hFL, Bool.and_false]
              | some cFans =>
                rw [htf] at hFL; dsimp only at hFL ⊢
                rw [condsSatPure_append, condsSatPure_append, hSpTrue, hcSp, hHat, hFL]
            · simp only [Bool.not_eq_true] at hcSp
              rw [hSpTrue, hcSp]
              cases fitFansListPure dW linkW false i sj (sb.sp.lo - 5) sb.fans.toList 0 <;>
                simp only [condsSatPure_append, hcSp, Bool.false_and]
    -- Combine all spokes via fitSubsListPure + mergeCondsPure
    have hSubsLoop : ∀ (rem : List Sub) (j : ℕ),
        j + rem.length = L →
        (∀ idx < rem.length, rem[idx]! = p.subsU.getD (j + idx) default) →
        (match fitSubsListPure dW linkW false i L rem j with
         | some raw => condsSatPure α raw
         | none => false) =
        (List.range rem.length).all fun idx =>
          subFiresAtSpoke T' ei L (j + idx) (p.subsU.getD (j + idx) default) := by
      intro rem
      induction rem with
      | nil => intros; simp only [fitSubsListPure, condsSatPure, List.length_nil, List.range_zero, List.all_nil]
      | cons sb rest ih =>
        intro j hsum hget
        unfold fitSubsListPure
        have hj_lt : j < L := by rw [List.length_cons] at hsum; omega
        have hsb0 : sb = p.subsU.getD j default := by
          simpa using hget 0 (by rw [List.length_cons]; omega)
        rw [hsb0]
        have h1 := hSpoke j hj_lt
        dsimp only at h1
        have h2 := ih (j + 1) (by rw [List.length_cons] at hsum; omega) (fun idx hidx => by
          have := hget (idx + 1) (by rw [List.length_cons]; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 idx] using this)
        have hRange : ((List.range (p.subsU.getD j default :: rest).length).all fun idx =>
            subFiresAtSpoke T' ei L (j + idx) (p.subsU.getD (j + idx) default)) =
            (subFiresAtSpoke T' ei L j (p.subsU.getD j default) &&
             (List.range rest.length).all fun idx =>
              subFiresAtSpoke T' ei L (j + 1 + idx) (p.subsU.getD (j + 1 + idx) default)) := by
          rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
          congr 1
          apply List.all_congr rfl; intro x; dsimp only [Function.comp]
          rw [show j + (x + 1) = j + 1 + x by omega]
        rw [hRange]
        cases ht1 : fitSpokePure dW linkW false i L j (p.subsU.getD j default) <;>
          cases ht2 : fitSubsListPure dW linkW false i L rest (j + 1)
        · rw [ht1] at h1; dsimp only at h1; rw [← h1, Bool.false_and]
        · rw [ht1] at h1; dsimp only at h1; rw [← h1, Bool.false_and]
        · rw [ht1] at h1; rw [ht2] at h2; dsimp only at h1 h2; rw [← h2, Bool.and_false]
        · rw [ht1] at h1; rw [ht2] at h2; dsimp only at h1 h2 ⊢; rw [condsSatPure_append, h1, h2]
    have hAll := hSubsLoop p.subsU.toList 0 (by rw [Nat.zero_add, Array.length_toList, hszU, hpL]) (fun idx hidx => by
      rw [Nat.zero_add]; exact toList_getElem!_eq_getD p.subsU hidx)
    simp only [Nat.zero_add, Array.length_toList, hszU, hpL] at hAll
    cases hts : fitSubsListPure dW linkW false i L p.subsU.toList 0 with
    | none => rw [hts] at hAll; exact hAll
    | some raw =>
      rw [hts] at hAll
      rw [mergeCondsPure_iff α raw]
      exact hAll
  · have hcond : (decide (L ≤ 8) && p.nU == L) = false := by
      by_cases hL8 : L ≤ 8
      · have hne : p.nU ≠ L := fun heq => hL_eq ⟨hL8, heq⟩
        simp [hL8, hne]
      · simp [hL8]
    rw [if_neg (by rw [hcond]; decide)]
    have hdeg_ne : T'.graph.degree (oneRing T' D0 (sec i)) ≠ p.nU := by
      intro heq
      have hL_eq_nU : L = p.nU := by
        rw [hLi_deg]; unfold clampedDeg; rw [heq]; omega
      exact hL_eq ⟨by omega, hL_eq_nU.symm⟩
    simp [hdeg_ne]

/-! ## 6. Summation Corollaries: `dartNet_eq_buildUbPure` & `outTransfer_inSector_eq_w10` -/

def evalInstList (α : ℕ → ℕ) : List InstPure → ℤ
  | [] => 0
  | I :: rest => (if condsSatPure α I.conds then I.weight else 0) + evalInstList α rest

theorem evalInstList_append (α : ℕ → ℕ) (l1 l2 : List InstPure) :
    evalInstList α (l1 ++ l2) = evalInstList α l1 + evalInstList α l2 := by
  induction l1 with
  | nil => simp [evalInstList]
  | cons I rest ih => simp only [List.cons_append, evalInstList, ih]; omega

private theorem arr_mem_valid (arr : Array Part3B)
    (hsz : arr.size = 281) (hall : ∀ idx < 281, validRulePure (arr.getD idx default) = true) :
    ∀ p ∈ arr.toList, validRulePure p = true := by
  intro p hp
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
  have hidx_sz : idx < arr.size := by rwa [Array.length_toList] at hidx
  have h1 := hall idx (hsz ▸ hidx_sz)
  rw [array_getD_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at h1
  exact h1

theorem rules281_mem_valid : ∀ p ∈ rules281.toList, validRulePure p = true := by
  have hv := rules281_valid_ok
  simp only [checkRulesValid281, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
  exact arr_mem_valid rules281 hv.1 hv.2

theorem buildInSectorPure_eval_eq {m : ℕ} {T' : SphericalMap m}
    (D0 : T'.Dart) (dW : ℕ) (linkW : List ℕ) (sec : ℕ → ℕ) (i : ℕ)
    (ps : List Part3B)
    (hFit : ∀ p ∈ ps,
      (match fitRulePure dW linkW false i p with
       | some cs => condsSatPure (assignOf T' D0 linkW dW sec) cs
       | none => false) = ruleFiresAtDart T' (dartW T' D0 (sec i)) p) :
    let α := assignOf T' D0 linkW dW sec
    let bm := buildInSectorPure dW linkW i ps
    evalInstList α bm.1 - evalInstList α bm.2 = outTransferList T' (dartW T' D0 (sec i)) ps := by
  dsimp only
  induction ps with
  | nil => simp [buildInSectorPure, evalInstList, outTransferList]
  | cons p rest ih =>
    have hp := hFit p List.mem_cons_self
    have hrest := ih (fun q hq => hFit q (List.mem_cons_of_mem _ hq))
    unfold buildInSectorPure outTransferList
    rcases hbm : buildInSectorPure dW linkW i rest with ⟨pl, ml⟩
    rw [hbm] at hrest
    dsimp only at hrest ⊢
    cases hf : fitRulePure dW linkW false i p with
    | none =>
      rw [hf] at hp
      dsimp only at hp
      have hrf : ruleFiresAtDart T' (dartW T' D0 (sec i)) p = false := hp.symm
      simp [ruleTerm, hrf, hrest]
    | some cs =>
      rw [hf] at hp
      dsimp only at hp
      by_cases hw : p.weight > 0
      · simp only [hw, ite_true, evalInstList, ruleTerm]
        rw [hp]
        cases ruleFiresAtDart T' (dartW T' D0 (sec i)) p <;> simp <;> omega
      · simp only [hw, ite_false, evalInstList, ruleTerm]
        rw [hp]
        cases ruleFiresAtDart T' (dartW T' D0 (sec i)) p <;> simp <;> omega

theorem buildOutSectorPure_eval_eq {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) {p : Part3B} (hp : validRulePure p = true) (is : List ℕ)
    (his : ∀ i ∈ is, i < T'.graph.degree D0.fst) :
    let d := T'.graph.degree D0.fst
    let linkL := linkListOf T' D0
    let α := assignOf T' D0 linkL d id
    let bm := buildOutSectorPure d linkL p is
    evalInstList α bm.1 - evalInstList α bm.2 =
      - ((is.map (fun i => ruleTerm T' ((⇑T'.rotation.next)^[i] D0) p)).foldr (· + ·) 0) := by
  dsimp only
  set α := assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id
  induction is with
  | nil => simp [buildOutSectorPure, evalInstList]
  | cons i rest ih =>
    have hi := his i List.mem_cons_self
    have hfit := fitRulePure_outgoing_iff htri hmin D0 hi hp
    dsimp only at hfit
    have hrest := ih (fun j hj => his j (List.mem_cons_of_mem _ hj))
    unfold buildOutSectorPure
    rcases hbo : buildOutSectorPure (T'.graph.degree D0.fst) (linkListOf T' D0) p rest with ⟨pl, ml⟩
    rw [hbo] at hrest
    rw [List.map_cons, List.foldr_cons]
    dsimp only at hrest ⊢
    cases hf : fitRulePure (T'.graph.degree D0.fst) (linkListOf T' D0) true i p with
    | none =>
      rw [hf] at hfit
      dsimp only at hfit
      rw [ruleTerm, ← hfit]
      simp only [Bool.false_eq_true, ite_false, zero_add]
      exact hrest
    | some cs =>
      rw [hf] at hfit
      dsimp only at hfit
      by_cases hw : p.weight > 0
      · simp only [hw, ite_true, evalInstList]
        rw [hfit, ruleTerm]
        cases hr : ruleFiresAtDart T' ((⇑T'.rotation.next)^[i] D0) p <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      · simp only [hw, ite_false, evalInstList]
        rw [hfit, ruleTerm]
        cases hr : ruleFiresAtDart T' ((⇑T'.rotation.next)^[i] D0) p <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem evalInstList_eq_of_pair_eq (α : ℕ → ℕ)
    (x a b : List InstPure × List InstPure) {v1 v2 : ℤ}
    (hx : x = match a with | (p1, m1) => match b with | (p2, m2) => (p1 ++ p2, m1 ++ m2))
    (ha : evalInstList α a.1 - evalInstList α a.2 = v1)
    (hb : evalInstList α b.1 - evalInstList α b.2 = v2) :
    evalInstList α x.1 - evalInstList α x.2 = v1 + v2 := by
  subst hx
  rcases a with ⟨p1, m1⟩
  rcases b with ⟨p2, m2⟩
  dsimp only at ha hb ⊢
  rw [evalInstList_append, evalInstList_append]
  omega

def buildInAllGen (ps : List Part3B) (d : Nat) (link : List Nat) :
    List Nat → List InstPure × List InstPure
  | [] => ([], [])
  | i :: is =>
    let (p1, m1) := buildInSectorPure d link i ps
    let (p2, m2) := buildInAllGen ps d link is
    (p1 ++ p2, m1 ++ m2)

def buildUbGen (ps : List Part3B) (d : Nat) (link : List Nat) :
    List InstPure × List InstPure :=
  let (po, mo) := if 5 ≤ d && d ≤ 8 then buildOutAllPure d link ps else ([], [])
  let (pi, mi) := buildInAllGen ps d link (List.range d)
  (po ++ pi, mo ++ mi)

private theorem outTransferList_eq_zero_of_deg_gt_8 {m : ℕ} (T' : SphericalMap m) (e : T'.Dart)
    (hgt : 8 < T'.graph.degree e.fst) (ps : List Part3B) (hps : ∀ p ∈ ps, validRulePure p = true) :
    outTransferList T' e ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rw [outTransferList, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    unfold ruleTerm ruleFiresAtDart
    have hv := hps p List.mem_cons_self
    simp only [validRulePure, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hne : T'.graph.degree e.fst ≠ p.nU := by omega
    simp [hne]

private theorem list_foldr_map_range_eq_sum (f : ℕ → ℤ) :
    ∀ n : ℕ, ((List.range n).map f).foldr (· + ·) 0 = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [← List.sum_eq_foldr, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, List.sum_eq_foldr,
        list_foldr_map_range_eq_sum f n, Finset.sum_range_succ]

private theorem dartNetList_eq_buildUbGen {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd20 : T'.graph.degree D0.fst ≤ 20)
    (ps : List Part3B) (hps : ∀ p ∈ ps, validRulePure p = true) :
    (∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' (dartW T' D0 i) ps) -
    (∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' ((⇑T'.rotation.next)^[i] D0) ps) =
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
        (buildUbGen ps (T'.graph.degree D0.fst) (linkListOf T' D0)).1 -
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
        (buildUbGen ps (T'.graph.degree D0.fst) (linkListOf T' D0)).2 := by
  have hd5 : 5 ≤ T'.graph.degree D0.fst := hmin D0.fst
  have hLenL : (linkListOf T' D0).length = T'.graph.degree D0.fst := by simp [linkListOf]
  have hLink59 : ∀ u < T'.graph.degree D0.fst,
      5 ≤ (linkListOf T' D0).getD u 5 ∧ (linkListOf T' D0).getD u 5 ≤ 9 := by
    intro u hu
    have h0 : (linkListOf T' D0).getD u 5 = (linkListOf T' D0).getD u 0 := by
      unfold List.getD
      have hu' : u < (linkListOf T' D0).length := by omega
      simp [List.getElem?_eq_getElem hu']
    rw [h0]; unfold linkListOf; rw [list_map_range_getD _ hu]
    exact clampedDeg_bounds hmin _
  have hInOne : ∀ i < T'.graph.degree D0.fst,
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInSectorPure (T'.graph.degree D0.fst) (linkListOf T' D0) i ps).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInSectorPure (T'.graph.degree D0.fst) (linkListOf T' D0) i ps).2 =
        outTransferList T' (dartW T' D0 i) ps := by
    intro i hi
    apply buildInSectorPure_eval_eq D0 (T'.graph.degree D0.fst) (linkListOf T' D0) id i ps
    intro p hp
    exact fitRulePure_incoming_iff htri hmin D0 (T'.graph.degree D0.fst) (linkListOf T' D0) id i
      hd5 hd20 hi hLenL hLink59 rfl
      (fun ⟨h6, h8⟩ => ⟨rfl, fun r hr => by
        have hmod : (i + r) % T'.graph.degree D0.fst < T'.graph.degree D0.fst := Nat.mod_lt _ (by omega)
        unfold linkListOf; rw [list_map_range_getD _ hmod, oneRing_mod]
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
        exact list_map_range_getD _ hu_lt)
      (hps p hp)
  have hInAll : ∀ (is : List ℕ), (∀ i ∈ is, i < T'.graph.degree D0.fst) →
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInAllGen ps (T'.graph.degree D0.fst) (linkListOf T' D0) is).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildInAllGen ps (T'.graph.degree D0.fst) (linkListOf T' D0) is).2 =
        (is.map (fun i => outTransferList T' (dartW T' D0 i) ps)).foldr (· + ·) 0 := by
    intro is his
    induction is with
    | nil => simp [buildInAllGen, evalInstList]
    | cons i rest ih =>
      have h1 := hInOne i (his i List.mem_cons_self)
      have h2 := ih (fun j hj => his j (List.mem_cons_of_mem _ hj))
      rw [List.map_cons, List.foldr_cons]
      exact evalInstList_eq_of_pair_eq _ _ _ _
        (buildInAllGen.eq_2 ps (T'.graph.degree D0.fst) (linkListOf T' D0) i rest) h1 h2
  have hInEq := hInAll (List.range (T'.graph.degree D0.fst)) (fun i hi => List.mem_range.mp hi)
  rw [list_foldr_map_range_eq_sum] at hInEq
  have hOutEq :
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (if 5 ≤ T'.graph.degree D0.fst && T'.graph.degree D0.fst ≤ 8
           then buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) ps else ([], [])).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (if 5 ≤ T'.graph.degree D0.fst && T'.graph.degree D0.fst ≤ 8
           then buildOutAllPure (T'.graph.degree D0.fst) (linkListOf T' D0) ps else ([], [])).2 =
        - ∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' ((⇑T'.rotation.next)^[i] D0) ps := by
    by_cases hd8 : T'.graph.degree D0.fst ≤ 8
    · have hcond : (5 ≤ T'.graph.degree D0.fst && T'.graph.degree D0.fst ≤ 8) = true := by simp [hd5, hd8]
      rw [if_pos hcond]
      clear hInOne hInAll hInEq
      induction ps with
      | nil => simp [buildOutAllPure, evalInstList, outTransferList]
      | cons p rest ih =>
        have h1 := buildOutSectorPure_eval_eq htri hmin D0 (hps p List.mem_cons_self)
          (List.range (T'.graph.degree D0.fst)) (fun i hi => List.mem_range.mp hi)
        dsimp only at h1
        have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        rw [list_foldr_map_range_eq_sum] at h1
        have h3 := evalInstList_eq_of_pair_eq _ _ _ _
          (buildOutAllPure.eq_2 (T'.graph.degree D0.fst) (linkListOf T' D0) p rest) h1 h2
        rw [h3]
        have hsum : ∑ i ∈ Finset.range (T'.graph.degree D0.fst),
            outTransferList T' ((⇑T'.rotation.next)^[i] D0) (p :: rest) =
            (∑ i ∈ Finset.range (T'.graph.degree D0.fst), ruleTerm T' ((⇑T'.rotation.next)^[i] D0) p) +
            (∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' ((⇑T'.rotation.next)^[i] D0) rest) := by
          rw [← Finset.sum_add_distrib]
          rfl
        rw [hsum]
        omega
    · have hcond : (5 ≤ T'.graph.degree D0.fst && T'.graph.degree D0.fst ≤ 8) = false := by simp [hd8]
      rw [if_neg (by rw [hcond]; decide)]
      dsimp only [evalInstList]
      have hzero : ∑ i ∈ Finset.range (T'.graph.degree D0.fst),
          outTransferList T' ((⇑T'.rotation.next)^[i] D0) ps = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply outTransferList_eq_zero_of_deg_gt_8 _ _ _ ps hps
        rw [iterate_next_fst]
        omega
      omega
  have hUb :
      evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildUbGen ps (T'.graph.degree D0.fst) (linkListOf T' D0)).1 -
        evalInstList (assignOf T' D0 (linkListOf T' D0) (T'.graph.degree D0.fst) id)
          (buildUbGen ps (T'.graph.degree D0.fst) (linkListOf T' D0)).2 =
        (- ∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' ((⇑T'.rotation.next)^[i] D0) ps) +
        (∑ i ∈ Finset.range (T'.graph.degree D0.fst), outTransferList T' (dartW T' D0 i) ps) := by
    unfold buildUbGen
    exact evalInstList_eq_of_pair_eq _ _ _ _ rfl hOutEq hInEq
  omega

/-- **Exact Symbolic Net-Transfer Identity (`5 ≤ d ≤ 20`)**:
    `dartNet T' (φ_281 T') D0.fst` equals `evalInstList α ub.1 - evalInstList α ub.2`
    for `ub = buildUbGen rules281.toList d (linkListOf T' D0)`. -/
theorem dartNet_eq_buildUbGen {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd20 : T'.graph.degree D0.fst ≤ 20) :
    let d := T'.graph.degree D0.fst
    let linkL := linkListOf T' D0
    let α := assignOf T' D0 linkL d id
    let ub := buildUbGen rules281.toList d linkL
    dartNet T' (φ_281 T') D0.fst = evalInstList α ub.1 - evalInstList α ub.2 :=
  (dartNet_eq_sum_sectors T' D0).trans
    (dartNetList_eq_buildUbGen htri hmin D0 hd20 rules281.toList rules281_mem_valid)

private theorem outTransferList_inSector_eq_w10_aux {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd9 : 9 ≤ T'.graph.degree D0.fst) {i : ℕ} (hi : i < T'.graph.degree D0.fst)
    (ps : List Part3B) (hps : ∀ p ∈ ps, validRulePure p = true) :
    let d := T'.graph.degree D0.fst
    let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
    let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                         lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
    let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
    let α_i := assignOf T' D0 w10 10 sec_i
    let bm := buildInSectorPure 10 w10 2 ps
    outTransferList T' (dartW T' D0 i) ps =
      if lk i ≤ 8 then evalInstList α_i bm.1 - evalInstList α_i bm.2 else 0 := by
  dsimp only
  set d := T'.graph.degree D0.fst
  let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
  let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                       lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
  let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
  have hsec2 : sec_i 2 = i := by
    simp only [sec_i, show i + d + 2 - 2 = i + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  by_cases hc8 : lk i ≤ 8
  · rw [if_pos hc8]
    have h1 := buildInSectorPure_eval_eq D0 10 w10 sec_i 2 ps (fun p hp => by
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
      · exact hps p hp)
    dsimp only at h1
    rw [hsec2] at h1
    exact h1.symm
  · rw [if_neg hc8]
    have hgt : 8 < T'.graph.degree (oneRing T' D0 i) := by
      have hcl : clampedDeg T' (oneRing T' D0 i) > 8 := by change lk i > 8; omega
      unfold clampedDeg at hcl; omega
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      rw [outTransferList, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
      unfold ruleTerm ruleFiresAtDart
      have hne : T'.graph.degree (dartW T' D0 i).fst ≠ p.nU := by
        have hv := hps p List.mem_cons_self
        simp only [validRulePure, Bool.and_eq_true, decide_eq_true_eq] at hv
        change T'.graph.degree (oneRing T' D0 i) ≠ p.nU
        omega
      simp [hne]

/-- **5-Gram `W10` Incoming Sector Identity (`d ≥ 9`, Arbitrary Degree!)**:
    For ANY `d ≥ 9` and sector `i < d`, `outTransfer T' (dartW T' D0 i)` equals `0` if `link[i] = 9`,
    and equals `evalInstList α_i bm.1 - evalInstList α_i bm.2` for
    `W10 = [link[i-2], link[i-1], link[i], link[i+1], link[i+2], 5, 5, 5, 5, 5]` at sector `2` if `link[i] ≤ 8`. -/
theorem outTransfer_inSector_eq_w10 {m : ℕ} {T' : SphericalMap m}
    (htri : T'.Triangulated) (hmin : ∀ v, 5 ≤ T'.graph.degree v)
    (D0 : T'.Dart) (hd9 : 9 ≤ T'.graph.degree D0.fst) {i : ℕ} (hi : i < T'.graph.degree D0.fst) :
    let d := T'.graph.degree D0.fst
    let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
    let w10 : List ℕ := [lk ((i + d - 2) % d), lk ((i + d - 1) % d), lk i,
                         lk ((i + 1) % d), lk ((i + 2) % d), 5, 5, 5, 5, 5]
    let sec_i (u : ℕ) : ℕ := (i + d + u - 2) % d
    let α_i := assignOf T' D0 w10 10 sec_i
    let bm := buildInSectorPure 10 w10 2 rules281.toList
    outTransfer T' (dartW T' D0 i) =
      if lk i ≤ 8 then evalInstList α_i bm.1 - evalInstList α_i bm.2 else 0 :=
  outTransferList_inSector_eq_w10_aux htri hmin D0 hd9 hi rules281.toList rules281_mem_valid

end SimpleGraph.SphericalMap
end
