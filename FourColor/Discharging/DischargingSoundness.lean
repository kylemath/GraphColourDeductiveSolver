import Window2BallRigidity
import SphericalKirchhoffKarp
import EmbWitnessB2Geometry
import DischargingWalkEval
import KarpPure66
import WildcardSoundness
import WildDeg05
import WildDeg06
import WildDeg07
import WildDeg08
import WildDeg09
import WildDeg10
import WildDeg11
import WildDeg12
import WildDeg13
import WildDeg14

/-!
# DischargingSoundness: Complete End-to-End Soundness of the 66-Rule / 633-Config Discharging Proof

Proves that every `ClaimGlue.Internally6` spherical triangulation `T` (with `Internally6 T.mirror`)
admits `T' ∈ {T, T.mirror}`, a starting dart `D0 : T'.Dart` with `5 ≤ deg(D0.fst) ≤ 14`, and an
embedding certificate `ec : EmbCert` accepted by BOTH `EmbWitnessPure.verifyEmbPure` and
`DischargingExec.verifyEmbWitness` against `activeCfgs633` whose 2-ball degree requirements all
hold in `T'` (`b2VarDeg T' D0 vc = degReq`).

Zero `sorry`, zero custom axioms, zero `@[extern]`.
-/

deriving instance DecidableEq for DischargingPure.InstPure

namespace SimpleGraph.SphericalMap

open scoped BigOperators
open Finset Window2BallRigidity DischargingExec DischargingPure EmbWitnessPure

/-! ## 1. Pure-Kernel Karp 3-Gram & Analytical `cp3125Data` Lemmas (Before `[local irreducible]`) -/

private theorem cp3Nat_eq_cpVal (b c dd : Fin 5) (a e : Fin 5) :
    (KarpPure66.cp3Nat b.val c.val dd.val : ℤ) = cpVal a b c dd e := by
  unfold cpVal
  fin_cases b <;> fin_cases c <;> fin_cases dd <;> decide

private theorem cpVal_nonneg (b c dd : Fin 5) (a e : Fin 5) :
    0 ≤ cpVal a b c dd e := by
  unfold cpVal
  fin_cases b <;> fin_cases c <;> fin_cases dd <;> decide

private theorem cp3125_eq_cpVal (a b c dd e : Fin 5) :
    DischargingExec.cp3125Data.size = 3125 ∧
    DischargingExec.cp3125Data.getD
      (a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val) (-999999) =
      cpVal a b c dd e := by
  have hsz : DischargingExec.cp3125Data.size = 3125 := by simp [DischargingExec.cp3125Data]
  refine ⟨hsz, ?_⟩
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hdd := dd.isLt; have he := e.isLt
  set idx := a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val
  have hidx : idx < 3125 := by omega
  have hget : DischargingExec.cp3125Data.getD idx (-999999) =
      DischargingExec.cp3125Data[idx]'(by omega) := by
    unfold Array.getD; simp [hsz, hidx]
  rw [hget]
  simp only [DischargingExec.cp3125Data, Array.getElem_ofFn]
  have hb' : (idx / 125) % 5 = b.val := by omega
  have hc' : (idx / 25) % 5 = c.val := by omega
  have hdd' : (idx / 5) % 5 = dd.val := by omega
  rw [hb', hc', hdd']
  unfold cpVal
  fin_cases b <;> fin_cases c <;> fin_cases dd <;> decide


/-! ### Pure-Kernel Karp 3-Gram Soundness (via `KarpPure66`) -/

private theorem array_getD_congr_default {α : Type*} (arr : Array α) {i : ℕ}
    (hi : i < arr.size) (d1 d2 : α) : arr.getD i d1 = arr.getD i d2 := by
  simp [Array.getD, hi]

private theorem sumWeightsNat_add (ps : List (Nat × List Cond)) (acc : Nat) :
    KarpPure66.sumWeightsNat ps acc = acc + KarpPure66.sumWeightsNat ps 0 := by
  induction ps generalizing acc with
  | nil => simp [KarpPure66.sumWeightsNat]
  | cons p rest ih =>
    simp only [KarpPure66.sumWeightsNat, Nat.zero_add]
    rw [ih (acc + p.1), ih p.1]
    omega

private def evalPosFast (α : Nat → Nat) : List (Nat × List Cond) → Nat
  | [] => 0
  | (w, cs) :: rest => (if condsSatPure α cs then w else 0) + evalPosFast α rest

private theorem evalPosFast_le_sum (α : Nat → Nat) (ps : List (Nat × List Cond)) :
    evalPosFast α ps ≤ KarpPure66.sumWeightsNat ps 0 := by
  induction ps with
  | nil => simp [evalPosFast, KarpPure66.sumWeightsNat]
  | cons p rest ih =>
    simp only [evalPosFast, KarpPure66.sumWeightsNat, Nat.zero_add]
    rw [sumWeightsNat_add rest p.1]
    split <;> omega

private theorem condAllowsVal_of_sat (α : Nat → Nat) (vc : Nat) (cs : List Cond)
    (hsat : condsSatPure α cs = true) :
    KarpPure66.condAllowsVal vc (α vc) cs = true := by
  induction cs with
  | nil => rfl
  | cons cd rest ih =>
    simp only [condsSatPure, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsat
    simp only [KarpPure66.condAllowsVal]
    by_cases h : Nat.beq cd.varCode vc = true
    · have heq : cd.varCode = vc := Nat.eq_of_beq_eq_true h
      simp only [h, ite_true]
      subst heq
      have h1 : Nat.ble cd.lo (α cd.varCode) = true := Nat.ble_eq.mpr hsat.1.1
      have h2 : Nat.ble (α cd.varCode) cd.hi = true := Nat.ble_eq.mpr hsat.1.2
      simp only [h1, h2, Bool.and_self, ite_true]
      exact ih hsat.2
    · have hf : Nat.beq cd.varCode vc = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      exact ih hsat.2

private theorem evalPosFast_le_filter (α : Nat → Nat) (vc : Nat) (ps : List (Nat × List Cond)) :
    evalPosFast α ps ≤ evalPosFast α (KarpPure66.filterKarpAt vc (α vc) ps) := by
  induction ps with
  | nil => simp [evalPosFast, KarpPure66.filterKarpAt]
  | cons p rest ih =>
    simp only [evalPosFast, KarpPure66.filterKarpAt]
    by_cases hsat : condsSatPure α p.2 = true
    · have hall := condAllowsVal_of_sat α vc p.2 hsat
      simp only [hsat, hall, ite_true, evalPosFast]
      omega
    · have hf : condsSatPure α p.2 = false := Bool.eq_false_iff.mpr hsat
      simp only [hf, Bool.false_eq_true, ite_false]
      by_cases hall : KarpPure66.condAllowsVal vc (α vc) p.2 = true
      · simp only [hall, ite_true, evalPosFast, hf, Bool.false_eq_true, ite_false]; omega
      · have hallf : KarpPure66.condAllowsVal vc (α vc) p.2 = false := Bool.eq_false_iff.mpr hall
        simp only [hallf, Bool.false_eq_true, ite_false]; omega

private theorem exceedsCapFast_false_le (cap : Nat) (vars : List Nat) (ps : List (Nat × List Cond))
    (h : KarpPure66.exceedsCapFast cap ps vars = false)
    (α : Nat → Nat) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    evalPosFast α ps ≤ cap := by
  induction vars generalizing ps with
  | nil =>
    simp only [KarpPure66.exceedsCapFast, Bool.not_eq_false'] at h
    exact le_trans (evalPosFast_le_sum α ps) (Nat.ble_eq.mp h)
  | cons vc rest ih =>
    simp only [KarpPure66.exceedsCapFast] at h
    by_cases hle : Nat.ble (KarpPure66.sumWeightsNat ps 0) cap = true
    · exact le_trans (evalPosFast_le_sum α ps) (Nat.ble_eq.mp hle)
    · have hlef : Nat.ble (KarpPure66.sumWeightsNat ps 0) cap = false := Bool.eq_false_iff.mpr hle
      simp only [hlef, Bool.false_eq_true, ite_false, Bool.or_eq_false_iff] at h
      have hdom := hα vc
      have hv : α vc = 5 ∨ α vc = 6 ∨ α vc = 7 ∨ α vc = 8 ∨ α vc = 9 := by omega
      rcases hv with h5 | h6 | h7 | h8 | h9
      · exact le_trans (evalPosFast_le_filter α vc ps) (h5 ▸ ih _ h.1.1.1.1)
      · exact le_trans (evalPosFast_le_filter α vc ps) (h6 ▸ ih _ h.1.1.1.2)
      · exact le_trans (evalPosFast_le_filter α vc ps) (h7 ▸ ih _ h.1.1.2)
      · exact le_trans (evalPosFast_le_filter α vc ps) (h8 ▸ ih _ h.1.2)
      · exact le_trans (evalPosFast_le_filter α vc ps) (h9 ▸ ih _ h.2)

private theorem buildInSectorPure_eq_fast (link : List Nat) (ps : List Part3B)
    (hpos : KarpPure66.hasNoNegRules ps = true) (α : Nat → Nat) :
    evalInstList α (buildInSectorPure 10 link 2 ps).1 =
      (evalPosFast α (KarpPure66.buildPosSectorFast link ps) : Int) ∧
    (buildInSectorPure 10 link 2 ps).2 = [] := by
  induction ps with
  | nil => simp [buildInSectorPure, KarpPure66.buildPosSectorFast, evalInstList, evalPosFast]
  | cons p rest ih =>
    simp only [KarpPure66.hasNoNegRules, Bool.and_eq_true, decide_eq_true_eq] at hpos
    obtain ⟨ih1, ih2⟩ := ih hpos.2
    simp only [buildInSectorPure, KarpPure66.buildPosSectorFast]
    cases hfit : fitRulePure 10 link false 2 p with
    | none => exact ⟨ih1, ih2⟩
    | some cs =>
      simp only [hpos.1, ite_true, evalInstList, evalPosFast]
      refine ⟨?_, ih2⟩
      have hw : (p.weight.toNat : Int) = p.weight := Int.toNat_of_nonneg (by omega)
      split_ifs <;> omega

private theorem foldl_add_range (f : ℕ → ℤ) (n : ℕ) (base : ℤ) :
    (List.range n).foldl (fun s i => s + f i) base = base + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing base with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Finset.sum_range_succ]
    omega

private theorem mod_shift_identities {d j : ℕ} (hd9 : 9 ≤ d) (hj : j < d) :
    ((j + 2) % d + d - 2) % d = j ∧
    ((j + 2) % d + d - 1) % d = (j + 1) % d ∧
    ((j + 2) % d + 1) % d = (j + 3) % d ∧
    ((j + 2) % d + 2) % d = (j + 4) % d := by
  have hmod : (j + 2) % d = if j + 2 < d then j + 2 else j + 2 - d := by
    by_cases h : j + 2 < d
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have heq : j + 2 = (j + 2 - d) + d := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmod]
    split_ifs with h
    · have heq : j + 2 + d - 2 = j + d := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have heq : j + 2 - d + d - 2 = j := by omega
      rw [heq, Nat.mod_eq_of_lt hj]
  · have heq : (j + 2) % d + d - 1 = (j + 2) % d + (d - 1) := by omega
    rw [heq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq2 : j + 2 + (d - 1) = (j + 1) + d := by omega
    rw [heq2, Nat.add_mod_right]
  · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem sector_bound_gen (ps : List Part3B)
    (hok : KarpPure66.checkKarpPure ps = true)
    (l0 l1 l2 l3 l4 : ℕ)
    (h0 : 5 ≤ l0 ∧ l0 ≤ 9) (h1 : 5 ≤ l1 ∧ l1 ≤ 9) (h2 : 5 ≤ l2 ∧ l2 ≤ 9)
    (h3 : 5 ≤ l3 ∧ l3 ≤ 9) (h4 : 5 ≤ l4 ∧ l4 ≤ 9)
    (α : ℕ → ℕ) (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) :
    (if l2 ≤ 8 then
       evalInstList α (buildInSectorPure 10 [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] 2 ps).1 -
       evalInstList α (buildInSectorPure 10 [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] 2 ps).2
     else 0) ≤
      cp3125Data.getD ((l0 - 5) * 625 + (l1 - 5) * 125 + (l2 - 5) * 25 + (l3 - 5) * 5 + (l4 - 5)) 0 := by
  set a := l0 - 5
  set b := l1 - 5
  set c := l2 - 5
  set dd := l3 - 5
  set e := l4 - 5
  have ha : a < 5 := by omega
  have hb : b < 5 := by omega
  have hc : c < 5 := by omega
  have hdd : dd < 5 := by omega
  have he : e < 5 := by omega
  have hl0 : a + 5 = l0 := by omega
  have hl1 : b + 5 = l1 := by omega
  have hl2 : c + 5 = l2 := by omega
  have hl3 : dd + 5 = l3 := by omega
  have hl4 : e + 5 = l4 := by omega
  have hcpEq := cp3125_eq_cpVal ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨dd, hdd⟩ ⟨e, he⟩
  have hidx : a * 625 + b * 125 + c * 25 + dd * 5 + e < cp3125Data.size := by
    have := hcpEq.1; omega
  have hget : cp3125Data.getD (a * 625 + b * 125 + c * 25 + dd * 5 + e) 0 =
      cpVal ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨dd, hdd⟩ ⟨e, he⟩ :=
    (array_getD_congr_default cp3125Data hidx 0 (-999999)).trans hcpEq.2
  rw [hget]
  by_cases hc8 : l2 ≤ 8
  · rw [if_pos hc8]
    have hc4 : c < 4 := by omega
    simp only [KarpPure66.checkKarpPure, Bool.and_eq_true, List.all_eq_true] at hok
    have hpos : KarpPure66.hasNoNegRules ps = true := hok.1
    have haM : a ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
    have hbM : b ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
    have hcM : c ∈ ([0, 1, 2, 3] : List ℕ) := by simp; omega
    have hdM : dd ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
    have heM : e ∈ ([0, 1, 2, 3, 4] : List ℕ) := by simp; omega
    have hrun := hok.2 a haM b hbM c hcM dd hdM e heM
    rw [hl0, hl1, hl2, hl3, hl4] at hrun
    obtain ⟨h1eq, h2eq⟩ := buildInSectorPure_eq_fast [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] ps hpos α
    rw [h1eq, h2eq, evalInstList, sub_zero, ← cp3Nat_eq_cpVal ⟨b, hb⟩ ⟨c, hc⟩ ⟨dd, hdd⟩ ⟨a, ha⟩ ⟨e, he⟩]
    dsimp only
    have hleNat : evalPosFast α (KarpPure66.buildPosSectorFast [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] ps) ≤
        KarpPure66.cp3Nat b c dd := by
      cases hsec : KarpPure66.buildPosSectorFast [l0, l1, l2, l3, l4, 5, 5, 5, 5, 5] ps with
      | nil => simp [evalPosFast]
      | cons hd tl =>
        rw [hsec] at hrun
        simp only [KarpPure66.runKarp5Gram, Bool.not_eq_true'] at hrun
        exact exceedsCapFast_false_le _ _ _ hrun α hα
    exact Int.ofNat_le.mpr hleNat
  · rw [if_neg hc8]
    exact cpVal_nonneg ⟨b, hb⟩ ⟨c, hc⟩ ⟨dd, hdd⟩ ⟨a, ha⟩ ⟨e, he⟩

private theorem cycSum_ge_of_sector_le (cpArr : Array ℤ) (d : ℕ) (link : List ℕ)
    (f : ℕ → ℤ)
    (hle : ∀ i < d, f i ≤ cpArr.getD
      ((link.getD ((i + d - 2) % d) 5 - 5) * 625 +
       (link.getD ((i + d - 1) % d) 5 - 5) * 125 +
       (link.getD i 5 - 5) * 25 +
       (link.getD ((i + 1) % d) 5 - 5) * 5 +
       (link.getD ((i + 2) % d) 5 - 5)) 0) :
    10 * (6 - (d : ℤ)) + ∑ i ∈ Finset.range d, f i ≤
      (List.range d).foldl (fun s i =>
        let idx := (link.getD ((i + d - 2) % d) 5 - 5) * 625 +
                   (link.getD ((i + d - 1) % d) 5 - 5) * 125 +
                   (link.getD i 5 - 5) * 25 +
                   (link.getD ((i + 1) % d) 5 - 5) * 5 +
                   (link.getD ((i + 2) % d) 5 - 5)
        s + cpArr.getD idx 0) (10 * (6 - (d : ℤ))) := by
  rw [foldl_add_range]
  have hs : ∑ i ∈ Finset.range d, f i ≤
      ∑ i ∈ Finset.range d, cpArr.getD
        ((link.getD ((i + d - 2) % d) 5 - 5) * 625 +
         (link.getD ((i + d - 1) % d) 5 - 5) * 125 +
         (link.getD i 5 - 5) * 25 +
         (link.getD ((i + 1) % d) 5 - 5) * 5 +
         (link.getD ((i + 2) % d) 5 - 5)) 0 :=
    Finset.sum_le_sum fun i hi => hle i (Finset.mem_range.mp hi)
  omega

/-- For any `d ≥ 9` on an `Internally6` map `T'`, `dartNet` is bounded above by the cyclic 5-gram
`cpVal` sum AND `10 * (6 - d) + dartNet ≤ cycSumPure d (linkListOf T' D0)`, eliminating all `d ≥ 15`. -/
theorem dartNet_le_cycSum_and_deg_le_14 {m : ℕ} {T' : SphericalMap m}
    (hI6 : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    (hPos : 0 < 10 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_66 T') D0.fst) :
    let d := T'.graph.degree D0.fst
    let linkL := linkListOf T' D0
    (5 ≤ d ∧ d ≤ 14) ∧ (9 ≤ d → 0 < cycSumPure d linkL) := by
  dsimp only
  set d := T'.graph.degree D0.fst
  have hd5 : 5 ≤ d := hI6.minDeg D0.fst
  by_cases hd9 : 9 ≤ d
  · have hOut0 : (∑ i ∈ Finset.range d, outTransfer T' ((⇑T'.rotation.next)^[i] D0)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply outTransfer_eq_zero_of_deg_gt_8
      rw [iterate_next_fst]; omega
    have hNetIn : dartNet T' (φ_66 T') D0.fst =
        ∑ i ∈ Finset.range d, outTransfer T' (dartW T' D0 i) := by
      rw [dartNet_eq_sum_sectors T' D0, hOut0, sub_zero]
    let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D0 u)
    have hlk59 : ∀ u, 5 ≤ lk u ∧ lk u ≤ 9 := fun u => clampedDeg_bounds hI6.minDeg _
    let Lfin (u : ℕ) : Fin 5 := ⟨lk (u % d) - 5, by have := hlk59 (u % d); omega⟩
    have hLper : ∀ u, Lfin (u + d) = Lfin u := fun u => by
      simp only [Lfin, Nat.add_mod_right]
    have hSectorRaw : ∀ i < d,
        outTransfer T' (dartW T' D0 i) ≤
          cp3125Data.getD
            ((lk ((i + d - 2) % d) - 5) * 625 +
             (lk ((i + d - 1) % d) - 5) * 125 +
             (lk i - 5) * 25 +
             (lk ((i + 1) % d) - 5) * 5 +
             (lk ((i + 2) % d) - 5)) 0 := by
      intro i hi
      have hSecEq := outTransfer_inSector_eq_w10 hI6.triangulated hI6.minDeg D0 hd9 hi
      dsimp only at hSecEq
      rw [hSecEq]
      exact sector_bound_gen rules66.toList KarpPure66.karp_pure_kernel_ok
        (lk ((i + d - 2) % d)) (lk ((i + d - 1) % d)) (lk i)
        (lk ((i + 1) % d)) (lk ((i + 2) % d))
        (hlk59 _) (hlk59 _) (hlk59 _) (hlk59 _) (hlk59 _)
        (T'.assignOf D0 _ 10 _)
        (assignOf_bounds hI6.minDeg D0 _ 10 _)
    have hLinkGet : ∀ u < d, (linkListOf T' D0).getD u 5 = lk u := by
      intro u hu
      unfold linkListOf List.getD
      have hu' : u < ((List.range d).map fun j => clampedDeg T' (oneRing T' D0 j)).length := by
        simp [hu]
      rw [List.getElem?_eq_getElem hu']
      simp [lk]
    have hCycBound : 10 * (6 - (d : ℤ)) + dartNet T' (φ_66 T') D0.fst ≤
        cycSumPure d (linkListOf T' D0) := by
      rw [hNetIn]
      exact cycSum_ge_of_sector_le cp3125Data d (linkListOf T' D0)
        (fun i => outTransfer T' (dartW T' D0 i))
        (fun i hi => by
          rw [hLinkGet ((i + d - 2) % d) (Nat.mod_lt _ (by omega)),
              hLinkGet ((i + d - 1) % d) (Nat.mod_lt _ (by omega)),
              hLinkGet i hi,
              hLinkGet ((i + 1) % d) (Nat.mod_lt _ (by omega)),
              hLinkGet ((i + 2) % d) (Nat.mod_lt _ (by omega))]
          exact hSectorRaw i hi)
    have hSectorCpVal : ∀ i < d,
        outTransfer T' (dartW T' D0 i) ≤
          cpVal (Lfin ((i + d - 2) % d)) (Lfin ((i + d - 1) % d))
            (Lfin i) (Lfin ((i + 1) % d)) (Lfin ((i + 2) % d)) := by
      intro i hi
      set a := Lfin ((i + d - 2) % d)
      set b := Lfin ((i + d - 1) % d)
      set c := Lfin i
      set dd := Lfin ((i + 1) % d)
      set e := Lfin ((i + 2) % d)
      have hcp := cp3125_eq_cpVal a b c dd e
      have hidx_lt : a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val < cp3125Data.size := by
        rw [hcp.1]; omega
      have hget0 : cp3125Data.getD (a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val) 0 =
          cpVal a b c dd e := by
        rw [array_getD_congr_default cp3125Data hidx_lt 0 (-999999), hcp.2]
      have hidx_eq :
          (lk ((i + d - 2) % d) - 5) * 625 +
          (lk ((i + d - 1) % d) - 5) * 125 +
          (lk i - 5) * 25 +
          (lk ((i + 1) % d) - 5) * 5 +
          (lk ((i + 2) % d) - 5) =
          a.val * 625 + b.val * 125 + c.val * 25 + dd.val * 5 + e.val := by
        simp only [a, b, c, dd, e, Lfin, Nat.mod_mod, Nat.mod_eq_of_lt hi]
      have hraw := hSectorRaw i hi
      rw [hidx_eq, hget0] at hraw
      exact hraw
    have hNetLeCp : dartNet T' (φ_66 T') D0.fst ≤
        ∑ j ∈ Finset.range d,
          cpVal (Lfin j) (Lfin (j + 1)) (Lfin (j + 2)) (Lfin (j + 3)) (Lfin (j + 4)) := by
      rw [hNetIn]
      have h1 : (∑ i ∈ Finset.range d, outTransfer T' (dartW T' D0 i)) ≤
          ∑ i ∈ Finset.range d,
            cpVal (Lfin ((i + d - 2) % d)) (Lfin ((i + d - 1) % d))
              (Lfin i) (Lfin ((i + 1) % d)) (Lfin ((i + 2) % d)) :=
        Finset.sum_le_sum fun i hi => hSectorCpVal i (Finset.mem_range.mp hi)
      have hbij : (∑ j ∈ Finset.range d,
          cpVal (Lfin j) (Lfin (j + 1)) (Lfin (j + 2)) (Lfin (j + 3)) (Lfin (j + 4))) =
          ∑ i ∈ Finset.range d,
            cpVal (Lfin ((i + d - 2) % d)) (Lfin ((i + d - 1) % d))
              (Lfin i) (Lfin ((i + 1) % d)) (Lfin ((i + 2) % d)) := by
        refine Finset.sum_bij (fun j _ => (j + 2) % d) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro j1 hj1 j2 hj2 heq
          have hj1' : j1 < d := Finset.mem_range.mp hj1
          have hj2' : j2 < d := Finset.mem_range.mp hj2
          have := congrArg (fun x => (x + d - 2) % d) heq
          rwa [(mod_shift_identities hd9 hj1').1, (mod_shift_identities hd9 hj2').1] at this
        · intro i hi
          have hi' : i < d := Finset.mem_range.mp hi
          refine ⟨(i + d - 2) % d, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          have heq : i + d - 2 + 2 = i + d := by omega
          rw [Nat.add_mod ((i + d - 2) % d), Nat.mod_mod, ← Nat.add_mod,
              heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi']
        · intro j hj
          have hj' : j < d := Finset.mem_range.mp hj
          have hLmod : ∀ u, Lfin (u % d) = Lfin u := fun u => by simp [Lfin]
          obtain ⟨h0, h1', h3', h4'⟩ := mod_shift_identities hd9 hj'
          rw [h0, h1', h3', h4', hLmod (j + 1), hLmod (j + 2), hLmod (j + 3), hLmod (j + 4)]
      rwa [hbij]
    have hd14 : d ≤ 14 := by
      by_contra hgt
      have hd15 : 15 ≤ d := by omega
      have hnonpos := (karp_tail_eliminates_deg_ge_15 d hd15 Lfin hLper _ hNetLeCp).2
      omega
    exact ⟨⟨hd5, hd14⟩, fun _ => by omega⟩
  · exact ⟨⟨hd5, by omega⟩, fun h => absurd h hd9⟩


theorem verifyEmbPure_req_bounds {d : ℕ} {link : List ℕ}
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
      rw [hcfg] at hemb
      dsimp only at hemb
      split_ifs at hemb with hok
      simp only [Option.some.injEq] at hemb
      rw [← hemb, List.mem_filterMap] at hmem
      obtain ⟨a, ha_range, hreq⟩ := hmem
      have ha_lt : a < cfg.m := List.mem_range.mp ha_range
      -- Extract (rfOpts.getD a none).isSome = true from hok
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
        intro f
        unfold List.getD
        have ha' : a < ((List.range cfg.m).map f).length := by simp [ha_lt]
        rw [List.getElem?_eq_getElem ha']; simp
      rw [hmapGet] at hrfSome
      set hv := ec.phi.toList.getD a 999999
      set g := cfg.deg.toList.getD a 0
      unfold reqOfHvPure at hreq
      by_cases h1 : (decide (1 + d ≤ hv) && decide (hv < 1 + 2 * d)) = true
      · rw [if_pos h1] at hreq
        simp only [Option.some.injEq, Prod.mk.injEq] at hreq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        unfold rfRowPure at hrfSome
        rw [if_neg (by rw [beq_iff_eq]; omega),
            if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
            if_pos (by simp [h1.1, h1.2])] at hrfSome
        by_cases hg58 : (decide (5 ≤ g) && decide (g ≤ 8)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg58
          exact ⟨Or.inl ⟨by omega, by omega⟩, by omega, by omega⟩
        · rw [if_neg hg58] at hrfSome; simp at hrfSome
      · rw [if_neg h1] at hreq
        by_cases h2 : (decide (1 + 2 * d ≤ hv) && decide (hv < 1 + 5 * d)) = true
        · rw [if_pos h2] at hreq
          simp only [Option.some.injEq, Prod.mk.injEq] at hreq
          have h2Num := h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2Num
          unfold rfRowPure at hrfSome
          rw [if_neg (by rw [beq_iff_eq]; omega),
              if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
              if_neg h1, if_pos h2] at hrfSome
          by_cases hg58 : (decide (5 ≤ g) && decide (g ≤ 8)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg58
            exact ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩
          · rw [if_neg hg58] at hrfSome; simp at hrfSome
        · rw [if_neg h2] at hreq; cases hreq


/-! ## 6. Pure-Kernel Dihedral Wildcard Discharging Bridge -/

private theorem list_map_range_getD {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  have hi' : i < ((List.range n).map f).length := by simp [hi]
  simp only [List.getD, List.getElem?_eq_getElem hi', List.getElem_map, List.getElem_range,
    Option.getD_some]

private theorem rules66_posNoR2 :
    ∀ p ∈ rules66.toList, WildcardCore.rulePosNoR2 p = true := by
  decide +kernel

private theorem sphericalMap_mirror_mirror {m : ℕ} (T : SphericalMap m) :
    T.mirror.mirror = T := by
  cases T with
  | mk G R hF =>
    cases R with
    | mk nxt nf nc =>
      cases nxt
      rfl

private theorem condsSatPure_eq_local (α : ℕ → ℕ) :
    ∀ (cs : List Cond), condsSatPure α cs = WildcardCore.condsSatPureLocal α cs
  | [] => rfl
  | c :: rest => by
    simp only [condsSatPure, WildcardCore.condsSatPureLocal, condsSatPure_eq_local α rest]

private theorem evalInstList_eq_local (α : ℕ → ℕ) :
    ∀ (l : List InstPure), evalInstList α l = WildcardCore.evalInstListLocal α l
  | [] => rfl
  | I :: rest => by
    simp only [evalInstList, WildcardCore.evalInstListLocal, condsSatPure_eq_local,
      evalInstList_eq_local α rest]

private theorem evalInAllGen_le_small {d : ℕ} (hd5 : 5 ≤ d)
    {link : List ℕ} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : ℕ → ℕ} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    {sp : List WildcardCore.Iv}
    (hsp : ∀ i < d, (WildcardCore.getIv sp i).1 ≤ link.getD i 0 ∧
      link.getD i 0 ≤ (WildcardCore.getIv sp i).2) :
    ∀ (is : List ℕ), (∀ i ∈ is, i < d) →
      (buildInAllGen rules66.toList d link is).2 = [] ∧
      WildcardCore.evalInstListLocal α (buildInAllGen rules66.toList d link is).1 ≤
        (WildcardCore.evalAllInSmall (WildcardCore.valAt d link α)
          (is.map fun i => WildcardCore.selectBuckets
            (WildcardCore.getIv sp i).1 (WildcardCore.getIv sp i).2
            ((WildcardCore.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ)
  | [], _ => by simp [buildInAllGen, WildcardCore.evalInstListLocal, WildcardCore.evalAllInSmall]
  | i :: rest, his => by
    have hi : i < d := his i List.mem_cons_self
    have h1 := WildcardCore.compileInBuckets_sound hd5 hlen h59 hα hi (hsp i hi)
      rules66.toList rules66_mem_valid rules66_posNoR2
    have h2 := evalInAllGen_le_small hd5 hlen h59 hα hsp rest
      (fun j hj => his j (List.mem_cons_of_mem _ hj))
    unfold buildInAllGen
    rcases hb1 : buildInSectorPure d link i rules66.toList with ⟨p1, m1⟩
    rcases hb2 : buildInAllGen rules66.toList d link rest with ⟨p2, m2⟩
    rw [hb1] at h1; rw [hb2] at h2
    dsimp only at h1 h2 ⊢
    refine ⟨by simp [h1.1, h2.1], ?_⟩
    have happ : ∀ l1 l2 : List InstPure,
        WildcardCore.evalInstListLocal α (l1 ++ l2) =
          WildcardCore.evalInstListLocal α l1 + WildcardCore.evalInstListLocal α l2 := by
      intro l1 l2
      rw [← evalInstList_eq_local, ← evalInstList_eq_local, ← evalInstList_eq_local,
          evalInstList_append]
    rw [happ, List.map_cons, WildcardCore.evalAllInSmall]
    omega

private theorem dartNet_le_small {m : ℕ} {T' : SphericalMap m}
    (hI6' : ClaimGlue.Internally6 T') (D' : T'.Dart)
    (hd5 : 5 ≤ T'.graph.degree D'.fst) (hd8 : T'.graph.degree D'.fst ≤ 8)
    {sp : List WildcardCore.Iv}
    (hsp : ∀ i < T'.graph.degree D'.fst,
      (WildcardCore.getIv sp i).1 ≤ (linkListOf T' D').getD i 0 ∧
      (linkListOf T' D').getD i 0 ≤ (WildcardCore.getIv sp i).2) :
    let d := T'.graph.degree D'.fst
    let link := linkListOf T' D'
    let α := assignOf T' D' link d id
    dartNet T' (φ_66 T') D'.fst ≤
      (WildcardCore.evalAllInSmall (WildcardCore.valAt d link α) ((List.range d).map fun i =>
        WildcardCore.selectBuckets (WildcardCore.getIv sp i).1 (WildcardCore.getIv sp i).2
          ((WildcardCore.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
      (WildcardCore.evalOutList (WildcardCore.valAt d link α)
        (WildcardCore.compileOutRules d rules66.toList) : ℤ) := by
  dsimp only
  set d := T'.graph.degree D'.fst
  set link := linkListOf T' D'
  set α := assignOf T' D' link d id
  have hlen : link.length = d := by simp [link, linkListOf, d]
  have h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9 := by
    intro u hu
    have hu' : u < link.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
    simpa [link, linkListOf, d] using clampedDeg_bounds hI6'.minDeg (oneRing T' D' u)
  have hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9 := assignOf_bounds hI6'.minDeg D' link d id
  have hNet := dartNet_eq_buildUbGen hI6'.triangulated hI6'.minDeg D' (by omega)
  dsimp only at hNet
  have hOut := WildcardCore.compileOutRules_sound hd5 hd8 hlen h59 hα
    rules66.toList rules66_mem_valid rules66_posNoR2
  have hIn := evalInAllGen_le_small hd5 hlen h59 hα hsp (List.range d)
    (fun i hi => List.mem_range.mp hi)
  have hcond : (5 ≤ d && d ≤ 8) = true := by simp [hd5, hd8]
  unfold buildUbGen at hNet
  rw [if_pos hcond] at hNet
  rcases hbo : buildOutAllPure d link rules66.toList with ⟨po, mo⟩
  rcases hbi : buildInAllGen rules66.toList d link (List.range d) with ⟨pi, mi⟩
  rw [hbo] at hOut hNet; rw [hbi] at hIn hNet
  dsimp only at hOut hIn hNet
  rw [hOut.1, hIn.1, List.nil_append, List.append_nil] at hNet
  rw [evalInstList_eq_local, evalInstList_eq_local] at hNet
  change dartNet T' (φ_66 T') D'.fst =
    WildcardCore.evalInstListLocal α pi - WildcardCore.evalInstListLocal α mo at hNet
  omega

private theorem wild_cp3Nat_eq_karp (b c dd : Fin 5) :
    WildcardCore.cp3Nat b.val c.val dd.val = KarpPure66.cp3Nat b.val c.val dd.val := by
  fin_cases b <;> fin_cases c <;> fin_cases dd <;> decide

private theorem sum_Ico_le_evalLargeSuffix (d : ℕ) (v : ℕ → ℕ)
    (aiFull : List (List WildcardCore.InRule)) (f : ℕ → ℤ) :
    ∀ (rem k : ℕ),
      (∀ i, k ≤ i → i < k + rem →
        f i ≤ (min (WildcardCore.evalInSec v (aiFull.getD i []))
          (WildcardCore.cp3Nat (v ((i + d - 1) % d) - 5) (v i - 5) (v ((i + 1) % d) - 5)) : ℤ)) →
      ∑ i ∈ Finset.Ico k (k + rem), f i ≤
        (WildcardCore.evalLargeSuffix d v aiFull rem k : ℤ)
  | 0, k, _ => by simp [WildcardCore.evalLargeSuffix]
  | rem + 1, k, hf => by
    have hsplit : Finset.Ico k (k + (rem + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + rem)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk := hf k (le_refl _) (by omega)
    have hrest := sum_Ico_le_evalLargeSuffix d v aiFull f rem (k + 1)
      (fun i hi1 hi2 => hf i (by omega) (by omega))
    simp only [WildcardCore.evalLargeSuffix]
    omega

private theorem dartNet_le_large {m : ℕ} {T' : SphericalMap m}
    (hI6' : ClaimGlue.Internally6 T') (D' : T'.Dart)
    (hd9 : 9 ≤ T'.graph.degree D'.fst) (hd14 : T'.graph.degree D'.fst ≤ 14)
    {sp : List WildcardCore.Iv}
    (hsp : ∀ i < T'.graph.degree D'.fst,
      (WildcardCore.getIv sp i).1 ≤ (linkListOf T' D').getD i 0 ∧
      (linkListOf T' D').getD i 0 ≤ (WildcardCore.getIv sp i).2) :
    let d := T'.graph.degree D'.fst
    let link := linkListOf T' D'
    let α := assignOf T' D' link d id
    dartNet T' (φ_66 T') D'.fst ≤
      (WildcardCore.evalLargeSuffix d (WildcardCore.valAt d link α) ((List.range d).map fun i =>
        WildcardCore.selectBuckets (WildcardCore.getIv sp i).1 (WildcardCore.getIv sp i).2
          ((WildcardCore.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) := by
  dsimp only
  set d := T'.graph.degree D'.fst
  set link := linkListOf T' D'
  set α := assignOf T' D' link d id
  have hd5 : 5 ≤ d := by omega
  have hlen : link.length = d := by simp [link, linkListOf, d]
  have hLinkGet : ∀ u < d, link.getD u 0 = clampedDeg T' (oneRing T' D' u) := by
    intro u hu
    have hu' : u < link.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
    simp [link, linkListOf, d]
  have h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9 := by
    intro u hu; rw [hLinkGet u hu]; exact clampedDeg_bounds hI6'.minDeg _
  have hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9 := assignOf_bounds hI6'.minDeg D' link d id
  have hOut0 : (∑ i ∈ Finset.range d, outTransfer T' ((⇑T'.rotation.next)^[i] D')) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply outTransfer_eq_zero_of_deg_gt_8
    rw [iterate_next_fst]; omega
  have hNetIn : dartNet T' (φ_66 T') D'.fst =
      ∑ i ∈ Finset.range d, outTransfer T' (dartW T' D' i) := by
    rw [dartNet_eq_sum_sectors T' D', hOut0, sub_zero]
  have hIco : Finset.range d = Finset.Ico 0 (0 + d) := by
    ext x; simp only [Finset.mem_range, Finset.mem_Ico]; omega
  rw [hNetIn, hIco]
  apply sum_Ico_le_evalLargeSuffix
  intro i _ hi
  have hi_d : i < d := by omega
  -- Bound 1: incoming buckets at sector i
  have hIn1 : outTransfer T' (dartW T' D' i) ≤
      (WildcardCore.evalInSec (WildcardCore.valAt d link α)
        (((List.range d).map fun j =>
          WildcardCore.selectBuckets (WildcardCore.getIv sp j).1 (WildcardCore.getIv sp j).2
            ((WildcardCore.compileInBuckets d rules66.toList).getD j ([], [], [], []))).getD i []) : ℤ) := by
    have hgetAi : (((List.range d).map fun j =>
        WildcardCore.selectBuckets (WildcardCore.getIv sp j).1 (WildcardCore.getIv sp j).2
          ((WildcardCore.compileInBuckets d rules66.toList).getD j ([], [], [], []))).getD i []) =
        WildcardCore.selectBuckets (WildcardCore.getIv sp i).1 (WildcardCore.getIv sp i).2
          ((WildcardCore.compileInBuckets d rules66.toList).getD i ([], [], [], [])) := by
      unfold List.getD
      rw [List.getElem?_map, List.getElem?_range hi_d]; rfl
    rw [hgetAi]
    have hLinkGet5 : ∀ u < d, link.getD u 5 = clampedDeg T' (oneRing T' D' u) := by
      intro u hu
      have hu' : u < link.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
      simp [link, linkListOf]
    have h59_5 : ∀ u < d, 5 ≤ link.getD u 5 ∧ link.getD u 5 ≤ 9 := by
      intro u hu; rw [hLinkGet5 u hu]; exact clampedDeg_bounds hI6'.minDeg _
    have hEq := buildInSectorPure_eval_eq D' d link id i rules66.toList (fun p hp =>
      fitRulePure_incoming_iff hI6'.triangulated hI6'.minDeg D' d link id i
        hd5 (by omega) hi_d hlen h59_5
        (by unfold clampedDeg; simp [d])
        (fun h => by omega)
        rfl
        (by
          dsimp only [id]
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
          rw [Nat.add_mod ((i + 1) % d), Nat.mod_mod, ← Nat.add_mod, show i + 1 + 1 = i + 2 by omega])
        (fun u hu => by
          have hu_lt : u < d := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl
            · exact Nat.mod_lt _ (by omega)
            · exact Nat.mod_lt _ (by omega)
            · exact hi_d
            · exact Nat.mod_lt _ (by omega)
            · exact Nat.mod_lt _ (by omega)
          exact hLinkGet u hu_lt)
        (rules66_mem_valid p hp))
    dsimp only at hEq
    have hB := WildcardCore.compileInBuckets_sound hd5 hlen h59 hα hi_d (hsp i hi_d)
      rules66.toList rules66_mem_valid rules66_posNoR2
    rw [hB.1] at hEq
    simp only [evalInstList] at hEq
    rw [evalInstList_eq_local] at hEq
    have hOutEq : outTransfer T' (dartW T' D' i) = outTransferList T' (dartW T' D' i) rules66.toList := rfl
    change WildcardCore.evalInstListLocal α (buildInSectorPure d link i rules66.toList).1 - 0 =
      outTransferList T' (dartW T' D' i) rules66.toList at hEq
    omega
  -- Bound 2: Karp 3-gram cp3Nat at sector i
  have hIn2 : outTransfer T' (dartW T' D' i) ≤
      (WildcardCore.cp3Nat
        (WildcardCore.valAt d link α ((i + d - 1) % d) - 5)
        (WildcardCore.valAt d link α i - 5)
        (WildcardCore.valAt d link α ((i + 1) % d) - 5) : ℤ) := by
    let lk (u : ℕ) : ℕ := clampedDeg T' (oneRing T' D' u)
    have hlk59 : ∀ u, 5 ≤ lk u ∧ lk u ≤ 9 := fun u => clampedDeg_bounds hI6'.minDeg _
    have hSecEq := outTransfer_inSector_eq_w10 hI6'.triangulated hI6'.minDeg D' hd9 hi_d
    dsimp only at hSecEq
    have hRaw : outTransfer T' (dartW T' D' i) ≤
        cp3125Data.getD
          ((lk ((i + d - 2) % d) - 5) * 625 +
           (lk ((i + d - 1) % d) - 5) * 125 +
           (lk i - 5) * 25 +
           (lk ((i + 1) % d) - 5) * 5 +
           (lk ((i + 2) % d) - 5)) 0 := by
      rw [hSecEq]
      exact sector_bound_gen rules66.toList KarpPure66.karp_pure_kernel_ok
        (lk ((i + d - 2) % d)) (lk ((i + d - 1) % d)) (lk i)
        (lk ((i + 1) % d)) (lk ((i + 2) % d))
        (hlk59 _) (hlk59 _) (hlk59 _) (hlk59 _) (hlk59 _)
        (T'.assignOf D' _ 10 _)
        (assignOf_bounds hI6'.minDeg D' _ 10 _)
    let aF : Fin 5 := ⟨lk ((i + d - 2) % d) - 5, by have := hlk59 ((i + d - 2) % d); omega⟩
    let bF : Fin 5 := ⟨lk ((i + d - 1) % d) - 5, by have := hlk59 ((i + d - 1) % d); omega⟩
    let cF : Fin 5 := ⟨lk i - 5, by have := hlk59 i; omega⟩
    let dF : Fin 5 := ⟨lk ((i + 1) % d) - 5, by have := hlk59 ((i + 1) % d); omega⟩
    let eF : Fin 5 := ⟨lk ((i + 2) % d) - 5, by have := hlk59 ((i + 2) % d); omega⟩
    have h3125 := (cp3125_eq_cpVal aF bF cF dF eF).2
    have hidxLt : aF.val * 625 + bF.val * 125 + cF.val * 25 + dF.val * 5 + eF.val < cp3125Data.size := by
      rw [(cp3125_eq_cpVal aF bF cF dF eF).1]; omega
    have hget0 : cp3125Data.getD (aF.val * 625 + bF.val * 125 + cF.val * 25 + dF.val * 5 + eF.val) 0 =
        cp3125Data.getD (aF.val * 625 + bF.val * 125 + cF.val * 25 + dF.val * 5 + eF.val) (-999999) := by
      simp [Array.getD, hidxLt]
    have hcpEq : (KarpPure66.cp3Nat bF.val cF.val dF.val : ℤ) = cpVal aF bF cF dF eF :=
      cp3Nat_eq_cpVal bF cF dF aF eF
    have hValB : WildcardCore.valAt d link α ((i + d - 1) % d) = lk ((i + d - 1) % d) := by
      rw [WildcardCore.valAt_spoke hlen (Nat.mod_lt _ (by omega)), hLinkGet _ (Nat.mod_lt _ (by omega))]
    have hValC : WildcardCore.valAt d link α i = lk i := by
      rw [WildcardCore.valAt_spoke hlen hi_d, hLinkGet i hi_d]
    have hValD : WildcardCore.valAt d link α ((i + 1) % d) = lk ((i + 1) % d) := by
      rw [WildcardCore.valAt_spoke hlen (Nat.mod_lt _ (by omega)), hLinkGet _ (Nat.mod_lt _ (by omega))]
    rw [hValB, hValC, hValD]
    have hCpSame : WildcardCore.cp3Nat bF.val cF.val dF.val = KarpPure66.cp3Nat bF.val cF.val dF.val :=
      wild_cp3Nat_eq_karp bF cF dF
    have hCpInt : (WildcardCore.cp3Nat (lk ((i + d - 1) % d) - 5) (lk i - 5) (lk ((i + 1) % d) - 5) : ℤ) =
        cpVal aF bF cF dF eF := by
      change (WildcardCore.cp3Nat bF.val cF.val dF.val : ℤ) = _
      rw [hCpSame, hcpEq]
    rw [hCpInt, ← h3125, ← hget0]
    exact hRaw
  exact le_min hIn1 hIn2

private theorem exists_wildcard_emb_of_deg {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {d : ℕ} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (hCanon : isCanonLinkPure (linkListOf T' D0) = true)
    (hPos : 0 < 10 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_66 T') D0.fst)
    (hCyc9 : 9 ≤ d → 0 < cycSumPure d (linkListOf T' D0))
    {depHb depEmb : ℕ}
    (outR : List WildcardCore.OutRule) (inB : List WildcardCore.SecBuckets)
    (embs : List WildcardCore.EmbWildItem) (embT : WildcardCore.BinTrie (List WildcardCore.CondIv))
    (allPairs : List (List WildcardCore.Iv × WildcardCore.B2Tree))
    (hbT : WildcardCore.BinTrie (List WildcardCore.Iv))
    (coverTree : WildcardCore.SpokeCoverTree)
    (hOutR : (WildcardCore.compileOutRules d rules66.toList == outR) = true)
    (hInB : (WildcardCore.compileInBuckets d rules66.toList == inB) = true)
    (hEmbT : WildcardCore.embTrieMatches embT (WildcardCore.halvesOf depEmb) embs = true)
    (hEmbs : WildcardCore.checkEmbListTrie d WildcardCore.cfgTrie10 embs = true)
    (hHbT : WildcardCore.hbTrieMatches hbT (WildcardCore.halvesOf depHb) allPairs = true)
    (hCover : WildcardCore.verifyCoverTree d allPairs.length (WildcardCore.halvesOf depHb) hbT
      (List.replicate d (5, 9)) coverTree = true)
    (hAllPairs : allPairs.all (fun p => WildcardCore.checkHyperbracelet d embs.length
      (WildcardCore.halvesOf depEmb) (List.replicate (4 * d) (5, 9)) outR inB embT p.1 p.2) = true) :
    ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
      ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
        T''.graph.degree D'.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          verifyEmbPure (T''.graph.degree D'.fst)
            ((List.range (T''.graph.degree D'.fst)).map fun j =>
              min (T''.graph.degree (oneRing T'' D' j)) 9)
            activeCfgs633 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
  have hlen0 : (linkListOf T' D0).length = d := by simp [linkListOf, hdEq]
  have h59_0 : ∀ u < d, 5 ≤ (linkListOf T' D0).getD u 0 ∧ (linkListOf T' D0).getD u 0 ≤ 9 := by
    intro u hu
    have hu' : u < (linkListOf T' D0).length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
    simpa [linkListOf, hdEq] using clampedDeg_bounds hI6'.minDeg (oneRing T' D0 u)
  obtain ⟨hid, hhid, rot, hrot, isRev, _, hspIn⟩ :=
    WildcardCore.wildcard_cover_extract hd5 depHb allPairs hbT coverTree hHbT hCover
      hlen0 h59_0 hCanon hCyc9
  have hmemPair : allPairs.getD hid ([], .Z) ∈ allPairs := by
    simp only [List.getD, List.getElem?_eq_getElem hhid, Option.getD_some]
    exact List.getElem_mem hhid
  have hCheckHb := List.all_eq_true.mp hAllPairs _ hmemPair
  -- Apply dihedral transformation (rot, isRev) to (T', D0)
  let er : T'.Dart := (⇑T'.rotation.next)^[rot] D0
  have her_fst : er.fst = D0.fst := iterate_next_fst T' rot D0
  have her_deg : T'.graph.degree er.fst = d := by rw [her_fst, hdEq]
  have finishAt : ∀ (T'' : SphericalMap m) (hT'' : T'' = T ∨ T'' = T.mirror)
      (hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
      T''.graph.degree D'.fst = d →
      0 < 10 * (6 - (T''.graph.degree D'.fst : ℤ)) + dartNet T'' (φ_66 T'') D'.fst →
      (∀ i < d, (linkListOf T'' D').getD i 0 =
        (linkListOf T' D0).getD (WildcardCore.dihIdxFast d rot isRev i) 0) →
      ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
        ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
          T''.graph.degree D'.fst ≤ 14 ∧
          ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
            verifyEmbPure (T''.graph.degree D'.fst)
              ((List.range (T''.graph.degree D'.fst)).map fun j =>
                min (T''.graph.degree (oneRing T'' D' j)) 9)
              activeCfgs633 ec = some reqs ∧
            ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
    intro T'' hT'' hI6'' D' hdeg' hPos' hLinkEq
    have hlen' : (linkListOf T'' D').length = d := by simp [linkListOf, hdeg']
    have h59' : ∀ u < d, 5 ≤ (linkListOf T'' D').getD u 0 ∧ (linkListOf T'' D').getD u 0 ≤ 9 := by
      intro u hu
      have hu' : u < (linkListOf T'' D').length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hu', Option.getD_some]
      simpa [linkListOf, hdeg'] using clampedDeg_bounds hI6''.minDeg (oneRing T'' D' u)
    have hspIn' : ∀ i < d,
        (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).1 ≤ (linkListOf T'' D').getD i 0 ∧
        (linkListOf T'' D').getD i 0 ≤ (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).2 := by
      intro i hi; rw [hLinkEq i hi]; exact hspIn i hi
    set α' := assignOf T'' D' (linkListOf T'' D') d id
    have hPosSmall : d ≤ 8 → 0 < 10 * (6 - (d : ℤ)) +
        (WildcardCore.evalAllInSmall (WildcardCore.valAt d (linkListOf T'' D') α')
          ((List.range d).map fun i =>
            WildcardCore.selectBuckets (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).1
              (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).2
              ((WildcardCore.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
        (WildcardCore.evalOutList (WildcardCore.valAt d (linkListOf T'' D') α')
          (WildcardCore.compileOutRules d rules66.toList) : ℤ) := by
      intro hd8
      have hsp' : ∀ i < T''.graph.degree D'.fst,
          (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).1 ≤ (linkListOf T'' D').getD i 0 ∧
          (linkListOf T'' D').getD i 0 ≤ (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).2 := by
        rw [hdeg']; exact hspIn'
      have hle := dartNet_le_small hI6'' D' (by omega) (by omega) hsp'
      dsimp only at hle
      rw [hdeg'] at hle hPos'
      change dartNet T'' (φ_66 T'') D'.fst ≤
        (WildcardCore.evalAllInSmall (WildcardCore.valAt d (linkListOf T'' D') α')
          ((List.range d).map fun i =>
            WildcardCore.selectBuckets (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).1
              (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).2
              ((WildcardCore.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
        (WildcardCore.evalOutList (WildcardCore.valAt d (linkListOf T'' D') α')
          (WildcardCore.compileOutRules d rules66.toList) : ℤ) at hle
      omega
    have hPosLarge : 9 ≤ d → 0 < 10 * (6 - (d : ℤ)) +
        (WildcardCore.evalLargeSuffix d (WildcardCore.valAt d (linkListOf T'' D') α')
          ((List.range d).map fun i =>
            WildcardCore.selectBuckets (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).1
              (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).2
              ((WildcardCore.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) := by
      intro hd9
      have hsp' : ∀ i < T''.graph.degree D'.fst,
          (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).1 ≤ (linkListOf T'' D').getD i 0 ∧
          (linkListOf T'' D').getD i 0 ≤ (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).2 := by
        rw [hdeg']; exact hspIn'
      have hle := dartNet_le_large hI6'' D' (by omega) (by omega) hsp'
      dsimp only at hle
      rw [hdeg'] at hle hPos'
      change dartNet T'' (φ_66 T'') D'.fst ≤
        (WildcardCore.evalLargeSuffix d (WildcardCore.valAt d (linkListOf T'' D') α')
          ((List.range d).map fun i =>
            WildcardCore.selectBuckets (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).1
              (WildcardCore.getIv (allPairs.getD hid ([], .Z)).1 i).2
              ((WildcardCore.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) at hle
      omega
    obtain ⟨ec, reqPure, hpure, hαSat⟩ :=
      WildcardCore.wildcard_hb_sound hd5 hd14 depEmb outR inB embs embT
        hOutR hInB hEmbT hEmbs hCheckHb hlen' h59' hspIn'
        (assignOf_bounds hI6''.minDeg D' (linkListOf T'' D') d id) hPosSmall hPosLarge
    have hSatPure : ∀ vc degReq, (vc, degReq) ∈ reqPure → b2VarDeg T'' D' vc = degReq := by
      intro vc degReq hmemP
      have hαEq : α' vc = degReq := hαSat vc degReq hmemP
      obtain ⟨hvcRange, _, hdeg8⟩ := verifyEmbPure_req_bounds (by omega) hpure hmemP
      have hminEq : α' vc = min (walkB2VarDeg T'' D' vc) 9 :=
        assignOf_id_eq_walkB2VarDeg T'' D' (linkListOf T'' D') d hvcRange
      have hwEq : walkB2VarDeg T'' D' vc = b2VarDeg T'' D' vc := rfl
      rw [hminEq, hwEq] at hαEq
      omega
    refine ⟨T'', hT'', hI6'', D', by omega, ec, reqPure, ?_, hSatPure⟩
    simpa [hdeg', linkListOf, clampedDeg] using hpure
  cases isRev with
  | false =>
    apply finishAt T' hT'Choice hI6' er her_deg (by rw [her_fst]; exact hPos)
    intro i hi
    unfold linkListOf
    rw [her_deg, hdEq, list_map_range_getD _ hi]
    have hidxLt : WildcardCore.dihIdxFast d rot false i < d := by
      unfold WildcardCore.dihIdxFast
      simp only [Bool.false_eq_true, ite_false]
      split_ifs with h
      · exact Nat.blt_eq.mp h
      · omega
    rw [list_map_range_getD _ hidxLt, oneRing_iter_dart, ← oneRing_mod T' D0 (i + rot), hdEq]
    congr 2
    unfold WildcardCore.dihIdxFast
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (Nat.blt_eq.mp h)
    · have hge : d ≤ i + rot := by
        by_contra hlt; exact h (Nat.blt_eq.mpr (by omega))
      have : i + rot = (i + rot - d) + d := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  | true =>
    have hT'MChoice : T'.mirror = T ∨ T'.mirror = T.mirror := by
      rcases hT'Choice with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (sphericalMap_mirror_mirror T)
    have hI6'M : ClaimGlue.Internally6 T'.mirror := by
      rcases hT'Choice with rfl | rfl
      · exact hInt6M
      · rw [sphericalMap_mirror_mirror T]; exact hInt6
    let erM : T'.mirror.Dart := toMirrorDart T' er
    have herM_fst : erM.fst = D0.fst := her_fst
    have herM_deg : T'.mirror.graph.degree erM.fst = d := by
      change T'.graph.degree er.fst = d; exact her_deg
    have hPosM : 0 < 10 * (6 - (T'.mirror.graph.degree erM.fst : ℤ)) +
        dartNet T'.mirror (φ_66 T'.mirror) erM.fst := by
      rw [herM_deg, herM_fst, dartNet_φ66_mirror hI6'.triangulated hI6'.minDeg D0.fst]
      rw [hdEq] at hPos
      exact hPos
    apply finishAt T'.mirror hT'MChoice hI6'M erM herM_deg hPosM
    intro i hi
    unfold linkListOf
    rw [herM_deg, hdEq, list_map_range_getD _ hi]
    have hidxLt : WildcardCore.dihIdxFast d rot true i < d := by
      unfold WildcardCore.dihIdxFast
      simp only [ite_true]
      split_ifs with h0 hle
      · exact hrot
      · omega
      · have hgt : rot < i := by
          by_contra hle'; exact hle (Nat.ble_eq.mpr (by omega))
        omega
    rw [list_map_range_getD _ hidxLt]
    have hcl : ∀ v, clampedDeg T'.mirror v = clampedDeg T' v := fun _ => rfl
    rw [hcl, oneRing_mirror, her_deg, oneRing_iter_dart, ← oneRing_mod T' D0, hdEq]
    congr 2
    unfold WildcardCore.dihIdxFast
    simp only [ite_true]
    rw [Nat.mod_eq_of_lt hi]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.beq_refl, ite_true, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt hrot]
    · have hne0 : (i.beq 0 = true) ↔ False := by simp [Nat.beq_eq, hi0]
      rw [if_neg (by rw [hne0]; exact id)]
      rw [Nat.mod_eq_of_lt (show d - i < d by omega)]
      split_ifs with hle
      · have hle' : i ≤ rot := Nat.ble_eq.mp hle
        have : d - i + rot = (rot - i) + d := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hgt : rot < i := by
          by_contra hle'; exact hle (Nat.ble_eq.mpr (by omega))
        have : d - i + rot = rot + d - i := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]

/-- **Main Pure 2-Ball Discharging Soundness Theorem (`verifyEmbPure`)**:
Directly matches `EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure`!
100% pure-kernel (`by decide +kernel`, 0 `native_decide`) via dihedral wildcard hyperbracelets. -/
theorem exists_satisfied_embPure_of_internally6 {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror) :
    ∃ (T' : SphericalMap m), (T' = T ∨ T' = T.mirror) ∧
      ∃ (_hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart),
        T'.graph.degree D0.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          verifyEmbPure (T'.graph.degree D0.fst)
            ((List.range (T'.graph.degree D0.fst)).map fun j =>
              min (T'.graph.degree (oneRing T' D0 j)) 9)
            activeCfgs633 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T' D0 vc = gr := by
  obtain ⟨T', hT'Choice, hI6', D0, hCanon, hPos⟩ := exists_canon_pos_dart T hInt6 hInt6M
  obtain ⟨⟨hd5, hd14⟩, hCyc9⟩ := dartNet_le_cycSum_and_deg_le_14 hI6' D0 hPos
  rcases (show T'.graph.degree D0.fst = 5 ∨ T'.graph.degree D0.fst = 6 ∨
          T'.graph.degree D0.fst = 7 ∨ T'.graph.degree D0.fst = 8 ∨
          T'.graph.degree D0.fst = 9 ∨ T'.graph.degree D0.fst = 10 ∨
          T'.graph.degree D0.fst = 11 ∨ T'.graph.degree D0.fst = 12 ∨
          T'.graph.degree D0.fst = 13 ∨ T'.graph.degree D0.fst = 14 by omega) with
    hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD05.outR WildD05.inB WildD05.embs WildD05.embT
      WildD05.allPairs WildD05.hbT WildD05.coverTree WildD05.outR_ok WildD05.inB_ok
      WildD05.embT_ok WildD05.ok_embs WildD05.hbT_ok WildD05.ok_cover
      (by simpa [WildD05.hbCheck, WildD05.embs_len] using WildD05.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD06.outR WildD06.inB WildD06.embs WildD06.embT
      WildD06.allPairs WildD06.hbT WildD06.coverTree WildD06.outR_ok WildD06.inB_ok
      WildD06.embT_ok WildD06.ok_embs WildD06.hbT_ok WildD06.ok_cover
      (by simpa [WildD06.hbCheck, WildD06.embs_len] using WildD06.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD07.outR WildD07.inB WildD07.embs WildD07.embT
      WildD07.allPairs WildD07.hbT WildD07.coverTree WildD07.outR_ok WildD07.inB_ok
      WildD07.embT_ok WildD07.ok_embs WildD07.hbT_ok WildD07.ok_cover
      (by simpa [WildD07.hbCheck, WildD07.embs_len] using WildD07.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD08.outR WildD08.inB WildD08.embs WildD08.embT
      WildD08.allPairs WildD08.hbT WildD08.coverTree WildD08.outR_ok WildD08.inB_ok
      WildD08.embT_ok WildD08.ok_embs WildD08.hbT_ok WildD08.ok_cover
      (by simpa [WildD08.hbCheck, WildD08.embs_len] using WildD08.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD09.outR WildD09.inB WildD09.embs WildD09.embT
      WildD09.allPairs WildD09.hbT WildD09.coverTree WildD09.outR_ok WildD09.inB_ok
      WildD09.embT_ok WildD09.ok_embs WildD09.hbT_ok WildD09.ok_cover
      (by simpa [WildD09.hbCheck, WildD09.embs_len] using WildD09.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD10.outR WildD10.inB WildD10.embs WildD10.embT
      WildD10.allPairs WildD10.hbT WildD10.coverTree WildD10.outR_ok WildD10.inB_ok
      WildD10.embT_ok WildD10.ok_embs WildD10.hbT_ok WildD10.ok_cover
      (by simpa [WildD10.hbCheck, WildD10.embs_len] using WildD10.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD11.outR WildD11.inB WildD11.embs WildD11.embT
      WildD11.allPairs WildD11.hbT WildD11.coverTree WildD11.outR_ok WildD11.inB_ok
      WildD11.embT_ok WildD11.ok_embs WildD11.hbT_ok WildD11.ok_cover
      (by simpa [WildD11.hbCheck, WildD11.embs_len] using WildD11.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD12.outR WildD12.inB WildD12.embs WildD12.embT
      WildD12.allPairs WildD12.hbT WildD12.coverTree WildD12.outR_ok WildD12.inB_ok
      WildD12.embT_ok WildD12.ok_embs WildD12.hbT_ok WildD12.ok_cover
      (by simpa [WildD12.hbCheck, WildD12.embs_len] using WildD12.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD13.outR WildD13.inB WildD13.embs WildD13.embT
      WildD13.allPairs WildD13.hbT WildD13.coverTree WildD13.outR_ok WildD13.inB_ok
      WildD13.embT_ok WildD13.ok_embs WildD13.hbT_ok WildD13.ok_cover
      (by simpa [WildD13.hbCheck, WildD13.embs_len] using WildD13.allPairs_ok)
  · exact exists_wildcard_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos (by simpa [hd] using hCyc9) WildD14.outR WildD14.inB WildD14.embs WildD14.embT
      WildD14.allPairs WildD14.hbT WildD14.coverTree WildD14.outR_ok WildD14.inB_ok
      WildD14.embT_ok WildD14.ok_embs WildD14.hbT_ok WildD14.ok_cover
      (by simpa [WildD14.hbCheck, WildD14.embs_len] using WildD14.allPairs_ok)

end SimpleGraph.SphericalMap


