import Window2BallRigidity
import SphericalKirchhoffKarp
import EmbWitnessB2Geometry
import DischargingWalkEval
import KarpPure66
import DampedB2Soundness
import H9CircularDPSoundness
import H9Deg05
import DampedDeg06
import DampedDeg07
import DampedDeg08
import DampedDeg09
import H9Deg10
import H9Deg11
import H9Deg12
import H9Deg13
import H9Deg14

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


/-! ## 6. Pure-Kernel Unified 1-Root Damped-Envelope Discharging Bridge -/

private theorem list_map_range_getD {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  have hi' : i < ((List.range n).map f).length := by simp [hi]
  simp only [List.getD, List.getElem?_eq_getElem hi', List.getElem_map, List.getElem_range,
    Option.getD_some]

private theorem rules66_posNoR2 :
    ∀ p ∈ rules66.toList, DampedB2Core.rulePosNoR2 p = true :=
  List.all_eq_true.mp DampedB2Core.rules66_pos_noR2_ok

private theorem sphericalMap_mirror_mirror {m : ℕ} (T : SphericalMap m) :
    T.mirror.mirror = T := by
  cases T with
  | mk G R hF =>
    cases R with
    | mk nxt nf nc =>
      cases nxt
      rfl

private theorem condsSatPure_eq_local (α : ℕ → ℕ) :
    ∀ (cs : List Cond), condsSatPure α cs = DampedB2Core.condsSatPureLocal α cs
  | [] => rfl
  | c :: rest => by
    simp only [condsSatPure, DampedB2Core.condsSatPureLocal, condsSatPure_eq_local α rest]

private theorem evalInstList_eq_local (α : ℕ → ℕ) :
    ∀ (l : List InstPure), evalInstList α l = DampedB2Core.evalInstListLocal α l
  | [] => rfl
  | I :: rest => by
    simp only [evalInstList, DampedB2Core.evalInstListLocal, condsSatPure_eq_local,
      evalInstList_eq_local α rest]

private theorem evalInAllGen_le_small {d : ℕ} (hd5 : 5 ≤ d)
    {link : List ℕ} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : ℕ → ℕ} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    {sp : List DampedB2Core.Iv}
    (hsp : ∀ i < d, (DampedB2Core.getIv sp i).1 ≤ link.getD i 0 ∧
      link.getD i 0 ≤ (DampedB2Core.getIv sp i).2) :
    ∀ (is : List ℕ), (∀ i ∈ is, i < d) →
      (buildInAllGen rules66.toList d link is).2 = [] ∧
      DampedB2Core.evalInstListLocal α (buildInAllGen rules66.toList d link is).1 ≤
        (DampedB2Core.evalAllInSmall (DampedB2Core.valAt d link α)
          (is.map fun i => DampedB2Core.selectBuckets
            (DampedB2Core.getIv sp i).1 (DampedB2Core.getIv sp i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ)
  | [], _ => by simp [buildInAllGen, DampedB2Core.evalInstListLocal, DampedB2Core.evalAllInSmall]
  | i :: rest, his => by
    have hi : i < d := his i List.mem_cons_self
    have h1 := DampedB2Core.compileInBuckets_sound hd5 hlen h59 hα hi (hsp i hi)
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
        DampedB2Core.evalInstListLocal α (l1 ++ l2) =
          DampedB2Core.evalInstListLocal α l1 + DampedB2Core.evalInstListLocal α l2 := by
      intro l1 l2
      rw [← evalInstList_eq_local, ← evalInstList_eq_local, ← evalInstList_eq_local,
          evalInstList_append]
    rw [happ, List.map_cons, DampedB2Core.evalAllInSmall]
    omega

private theorem dartNet_le_small {m : ℕ} {T' : SphericalMap m}
    (hI6' : ClaimGlue.Internally6 T') (D' : T'.Dart)
    (hd5 : 5 ≤ T'.graph.degree D'.fst) (hd8 : T'.graph.degree D'.fst ≤ 8)
    {sp : List DampedB2Core.Iv}
    (hsp : ∀ i < T'.graph.degree D'.fst,
      (DampedB2Core.getIv sp i).1 ≤ (linkListOf T' D').getD i 0 ∧
      (linkListOf T' D').getD i 0 ≤ (DampedB2Core.getIv sp i).2) :
    let d := T'.graph.degree D'.fst
    let link := linkListOf T' D'
    let α := assignOf T' D' link d id
    dartNet T' (φ_66 T') D'.fst ≤
      (DampedB2Core.evalAllInSmall (DampedB2Core.valAt d link α) ((List.range d).map fun i =>
        DampedB2Core.selectBuckets (DampedB2Core.getIv sp i).1 (DampedB2Core.getIv sp i).2
          ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
      (DampedB2Core.evalOutList (DampedB2Core.valAt d link α)
        (DampedB2Core.compileOutRules d rules66.toList) : ℤ) := by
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
  have hOut := DampedB2Core.compileOutRules_sound hd5 hd8 hlen h59 hα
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
    DampedB2Core.evalInstListLocal α pi - DampedB2Core.evalInstListLocal α mo at hNet
  omega

private theorem damped_cp3Nat_eq_karp (b c dd : Fin 5) :
    DampedB2Core.cp3Nat b.val c.val dd.val = KarpPure66.cp3Nat b.val c.val dd.val := by
  fin_cases b <;> fin_cases c <;> fin_cases dd <;> decide

private theorem sum_Ico_le_evalLargeSuffix (d : ℕ) (v : ℕ → ℕ)
    (aiFull : List (List DampedB2Core.InRule)) (f : ℕ → ℤ) :
    ∀ (rem k : ℕ),
      (∀ i, k ≤ i → i < k + rem →
        f i ≤ (min (DampedB2Core.evalInSec v (aiFull.getD i []))
          (DampedB2Core.cp3Nat (v ((i + d - 1) % d) - 5) (v i - 5) (v ((i + 1) % d) - 5)) : ℤ)) →
      ∑ i ∈ Finset.Ico k (k + rem), f i ≤
        (DampedB2Core.evalLargeSuffix d v aiFull rem k : ℤ)
  | 0, k, _ => by simp [DampedB2Core.evalLargeSuffix]
  | rem + 1, k, hf => by
    have hsplit : Finset.Ico k (k + (rem + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + rem)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk := hf k (le_refl _) (by omega)
    have hrest := sum_Ico_le_evalLargeSuffix d v aiFull f rem (k + 1)
      (fun i hi1 hi2 => hf i (by omega) (by omega))
    simp only [DampedB2Core.evalLargeSuffix]
    omega

private theorem dartNet_le_large {m : ℕ} {T' : SphericalMap m}
    (hI6' : ClaimGlue.Internally6 T') (D' : T'.Dart)
    (hd9 : 9 ≤ T'.graph.degree D'.fst) (hd14 : T'.graph.degree D'.fst ≤ 14)
    {sp : List DampedB2Core.Iv}
    (hsp : ∀ i < T'.graph.degree D'.fst,
      (DampedB2Core.getIv sp i).1 ≤ (linkListOf T' D').getD i 0 ∧
      (linkListOf T' D').getD i 0 ≤ (DampedB2Core.getIv sp i).2) :
    let d := T'.graph.degree D'.fst
    let link := linkListOf T' D'
    let α := assignOf T' D' link d id
    dartNet T' (φ_66 T') D'.fst ≤
      (DampedB2Core.evalLargeSuffix d (DampedB2Core.valAt d link α) ((List.range d).map fun i =>
        DampedB2Core.selectBuckets (DampedB2Core.getIv sp i).1 (DampedB2Core.getIv sp i).2
          ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) := by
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
      (DampedB2Core.evalInSec (DampedB2Core.valAt d link α)
        (((List.range d).map fun j =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv sp j).1 (DampedB2Core.getIv sp j).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD j ([], [], [], []))).getD i []) : ℤ) := by
    have hgetAi : (((List.range d).map fun j =>
        DampedB2Core.selectBuckets (DampedB2Core.getIv sp j).1 (DampedB2Core.getIv sp j).2
          ((DampedB2Core.compileInBuckets d rules66.toList).getD j ([], [], [], []))).getD i []) =
        DampedB2Core.selectBuckets (DampedB2Core.getIv sp i).1 (DampedB2Core.getIv sp i).2
          ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], [])) := by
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
    have hB := DampedB2Core.compileInBuckets_sound hd5 hlen h59 hα hi_d (hsp i hi_d)
      rules66.toList rules66_mem_valid rules66_posNoR2
    rw [hB.1] at hEq
    simp only [evalInstList] at hEq
    rw [evalInstList_eq_local] at hEq
    have hOutEq : outTransfer T' (dartW T' D' i) = outTransferList T' (dartW T' D' i) rules66.toList := rfl
    change DampedB2Core.evalInstListLocal α (buildInSectorPure d link i rules66.toList).1 - 0 =
      outTransferList T' (dartW T' D' i) rules66.toList at hEq
    omega
  -- Bound 2: Karp 3-gram cp3Nat at sector i
  have hIn2 : outTransfer T' (dartW T' D' i) ≤
      (DampedB2Core.cp3Nat
        (DampedB2Core.valAt d link α ((i + d - 1) % d) - 5)
        (DampedB2Core.valAt d link α i - 5)
        (DampedB2Core.valAt d link α ((i + 1) % d) - 5) : ℤ) := by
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
    have hValB : DampedB2Core.valAt d link α ((i + d - 1) % d) = lk ((i + d - 1) % d) := by
      rw [DampedB2Core.valAt_spoke hlen (Nat.mod_lt _ (by omega)), hLinkGet _ (Nat.mod_lt _ (by omega))]
    have hValC : DampedB2Core.valAt d link α i = lk i := by
      rw [DampedB2Core.valAt_spoke hlen hi_d, hLinkGet i hi_d]
    have hValD : DampedB2Core.valAt d link α ((i + 1) % d) = lk ((i + 1) % d) := by
      rw [DampedB2Core.valAt_spoke hlen (Nat.mod_lt _ (by omega)), hLinkGet _ (Nat.mod_lt _ (by omega))]
    rw [hValB, hValC, hValD]
    have hCpSame : DampedB2Core.cp3Nat bF.val cF.val dF.val = KarpPure66.cp3Nat bF.val cF.val dF.val :=
      damped_cp3Nat_eq_karp bF cF dF
    have hCpInt : (DampedB2Core.cp3Nat (lk ((i + d - 1) % d) - 5) (lk i - 5) (lk ((i + 1) % d) - 5) : ℤ) =
        cpVal aF bF cF dF eF := by
      change (DampedB2Core.cp3Nat bF.val cF.val dF.val : ℤ) = _
      rw [hCpSame, hcpEq]
    rw [hCpInt, ← h3125, ← hget0]
    exact hRaw
  exact le_min hIn1 hIn2


private theorem rotW_iter_dart {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) (rot i r : ℕ) :
    rotW T' ((⇑T'.rotation.next)^[rot] D0) i r = rotW T' D0 (i + rot) r := by
  have hd : dartW T' ((⇑T'.rotation.next)^[rot] D0) i = dartW T' D0 (i + rot) := by
    apply Dart.ext; apply Prod.ext
    · exact oneRing_iter_dart T' D0 rot i
    · exact iterate_next_fst T' rot D0
  unfold rotW; rw [hd]

private theorem rotW_mod {m : ℕ} (T' : SphericalMap m) (D0 : T'.Dart) (i r : ℕ) :
    rotW T' D0 (i % T'.graph.degree D0.fst) r = rotW T' D0 i r := by
  have hd : dartW T' D0 (i % T'.graph.degree D0.fst) = dartW T' D0 i := by
    apply Dart.ext; apply Prod.ext
    · exact oneRing_mod T' D0 i
    · rfl
  unfold rotW; rw [hd]

private theorem divMod3Fast_spec (n : ℕ) :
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
      dsimp only
      omega

/-- Shared dihedral geometric bridge (used by both Stratum A `H9CircularDP` and Stratum B dihedral `.E`):
converts a dihedral embedding hit `evalCondIvDihV d rot isRev (valAt d link0 α0) (reqsOfEmbItem e) = true`
into a re-anchored `(T'', D')` (`T'' ∈ {T, T.mirror}`) satisfying `verifyEmbPure` and all `b2VarDeg` constraints. -/
private theorem embPure_of_evalCondIvDihV {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {d : ℕ} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (embs : List DampedB2Core.EmbWildItem)
    (hEmbs : DampedB2Core.checkEmbListTrie d DampedB2Core.cfgTrie10 embs = true)
    {eid rot : ℕ} {isRev : Bool}
    (heid : eid < embs.length) (hrot : rot < d)
    (hevalDih : DampedB2Core.evalCondIvDihV d rot isRev
      (DampedB2Core.valAt d (linkListOf T' D0) (assignOf T' D0 (linkListOf T' D0) d id))
      (DampedB2Core.reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true) :
    ∃ (T'' : SphericalMap m), (T'' = T ∨ T'' = T.mirror) ∧
      ∃ (_hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
        T''.graph.degree D'.fst ≤ 14 ∧
        ∃ (ec : EmbCert) (reqs : List (ℕ × ℕ)),
          verifyEmbPure (T''.graph.degree D'.fst)
            ((List.range (T''.graph.degree D'.fst)).map fun j =>
              min (T''.graph.degree (oneRing T'' D' j)) 9)
            activeCfgs633 ec = some reqs ∧
          ∀ vc gr, (vc, gr) ∈ reqs → b2VarDeg T'' D' vc = gr := by
  let e := embs.getD eid (0, [], false, [], [], [])
  have heMem : e ∈ embs := by
    simp only [e, List.getD, List.getElem?_eq_getElem heid, Option.getD_some]
    exact List.getElem_mem heid
  have hchkE : DampedB2Core.checkOneEmbTrie d DampedB2Core.cfgTrie10 e = true :=
    DampedB2Core.checkEmbListTrie_mem hEmbs e heMem
  let v0 := DampedB2Core.valAt d (linkListOf T' D0) (assignOf T' D0 (linkListOf T' D0) d id)
  have hlen0 : (linkListOf T' D0).length = d := by simp [linkListOf, hdEq]
  have hlink0_get : ∀ u < d, (linkListOf T' D0).getD u 0 = clampedDeg T' (oneRing T' D0 u) := by
    intro u hu
    unfold linkListOf; rw [hdEq]; exact list_map_range_getD _ hu
  have hv0_sp : ∀ u < d, v0 u = clampedDeg T' (oneRing T' D0 u) := by
    intro u hu; dsimp only [v0]; rw [DampedB2Core.valAt_spoke hlen0 hu, hlink0_get u hu]
  have hv0_hat : ∀ i < d, v0 (d + i) = clampedDeg T' (rotW T' D0 ((i + 1) % d) 2) := by
    intro i hi
    have hlt2 : d + i < 2 * d := by omega
    have hnotd : ¬ (d + i < d) := by omega
    dsimp only [v0]; unfold DampedB2Core.valAt
    simp only [hnotd, hlt2, ite_false, ite_true, Nat.add_sub_cancel_left]
    unfold assignOf varVert
    rw [if_pos (by omega)]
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
    have hsub : 2 * d + 3 * i + r - 2 * d = 3 * i + r := by omega
    rw [hsub]
    unfold assignOf varVert
    rw [if_neg (by omega), if_pos (by omega)]
    dsimp only [id]
    have hsub2 : 200 + (3 * i + r) - 200 = 3 * i + r := by omega
    have hdiv : (3 * i + r) / 3 = i := by omega
    have hmod : (3 * i + r) % 3 = r := by omega
    rw [hsub2, hdiv, hmod]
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
            verifyEmbPure (T''.graph.degree D'.fst)
              ((List.range (T''.graph.degree D'.fst)).map fun j =>
                min (T''.graph.degree (oneRing T'' D' j)) 9)
              activeCfgs633 ec = some reqs ∧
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
        intro cs
        induction cs with
        | nil => intro _; rfl
        | cons c rest ih =>
          rcases c with ⟨k, clo, chi⟩
          intro hc
          unfold DampedB2Core.evalCondIvDihV at hc
          cases hcd : DampedB2Core.dihB2CoordV d rot isRev v0 k with
          | none => rw [hcd] at hc; cases hc
          | some tk =>
            rw [hcd] at hc
            unfold DampedB2Core.evalCondIv
            rw [hvalEq k tk hcd]
            by_cases hsat : (Nat.ble clo (v0 tk) && Nat.ble (v0 tk) chi) = true
            · simp only [hsat, ite_true] at hc ⊢
              exact ih hc
            · have hf : (Nat.ble clo (v0 tk) && Nat.ble (v0 tk) chi) = false := Bool.eq_false_iff.mpr hsat
              simp [hf] at hc
      exact hgen _ hevalDih
    obtain ⟨reqPure, hpure, hαSat⟩ := DampedB2Core.checkOneEmbTrie_sound hd5 hd14 hchkE hlen' h59' heval'
    have hSatPure : ∀ vc degReq, (vc, degReq) ∈ reqPure → b2VarDeg T'' D' vc = degReq := by
      intro vc degReq hmemP
      have hαEq : α' vc = degReq := hαSat vc degReq hmemP
      obtain ⟨hvcRange, _, hdeg8⟩ := verifyEmbPure_req_bounds (by omega) hpure hmemP
      have hminEq : α' vc = min (walkB2VarDeg T'' D' vc) 9 :=
        assignOf_id_eq_walkB2VarDeg T'' D' (linkListOf T'' D') d hvcRange
      have hwEq : walkB2VarDeg T'' D' vc = b2VarDeg T'' D' vc := rfl
      rw [hminEq, hwEq] at hαEq
      omega
    refine ⟨T'', hT'', hI6'', D', by omega, DampedB2Core.toEmbCert e, reqPure, ?_, hSatPure⟩
    simpa [hdeg', linkListOf, clampedDeg] using hpure
  cases isRev with
  | false =>
    apply finishDih T' hT'Choice hI6' er her_deg
    have hlenE : (linkListOf T' er).length = d := by simp [linkListOf, her_deg]
    have honeR : ∀ i < d, oneRing T' er i = oneRing T' D0 (DampedB2Core.dihIdxFast d rot false i) := by
      intro i hi
      rw [oneRing_iter_dart, ← oneRing_mod T' D0 (i + rot), hdEq]
      congr 1
      rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot false hi]; rfl
    have hrotR : ∀ i < d, ∀ r, rotW T' er i r = rotW T' D0 (DampedB2Core.dihIdxFast d rot false i) r := by
      intro i hi r
      rw [rotW_iter_dart, ← rotW_mod T' D0 (i + rot) r, hdEq]
      congr 1
      rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot false hi]; rfl
    intro k tk hcd
    unfold DampedB2Core.dihB2CoordV at hcd
    by_cases hk1 : k < d
    · simp only [Nat.blt_eq.mpr hk1, ite_true, Option.some.injEq] at hcd
      subst hcd
      have htk : DampedB2Core.dihIdxFast d rot false k < d := DampedB2Core.dihIdxFast_lt (by omega) hrot false hk1
      rw [DampedB2Core.valAt_spoke hlenE hk1, hv0_sp _ htk]
      unfold linkListOf; rw [her_deg, list_map_range_getD _ hk1, honeR k hk1]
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
        rw [rotW_iter_dart, ← rotW_mod T' D0 ((i + 1) % d + rot) 2, hdEq]
        congr 2
        rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot false hi]
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      · have hk2f : Nat.blt k (2 * d) = false := Bool.eq_false_iff.mpr fun hc => hk2 (Nat.blt_eq.mp hc)
        simp only [hk2f, Bool.false_eq_true, ite_false] at hcd
        by_cases hk3 : k < 5 * d
        · simp only [Nat.blt_eq.mpr hk3, ite_true, Bool.not_false, Option.some.injEq] at hcd
          obtain ⟨hdiv, hmod⟩ := divMod3Fast_spec (k - 2 * d)
          rcases hdm : DampedB2Core.divMod3Fast (k - 2 * d) with ⟨i, r⟩
          rw [hdm] at hdiv hmod hcd
          dsimp only at hdiv hmod hcd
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
      · exact Or.inl (sphericalMap_mirror_mirror T)
    have hI6'M : ClaimGlue.Internally6 T'.mirror := by
      rcases hT'Choice with rfl | rfl
      · exact hInt6M
      · rw [sphericalMap_mirror_mirror T]; exact hInt6
    let erM : T'.mirror.Dart := toMirrorDart T' er
    have herM_fst : erM.fst = D0.fst := her_fst
    have herM_deg : T'.mirror.graph.degree erM.fst = d := by
      change T'.graph.degree er.fst = d; exact her_deg
    apply finishDih T'.mirror hT'MChoice hI6'M erM herM_deg
    have hlenM : (linkListOf T'.mirror erM).length = d := by
      unfold linkListOf; rw [herM_deg]; simp
    have hcl : ∀ x, clampedDeg T'.mirror x = clampedDeg T' x := fun _ => rfl
    have hdegM : ∀ x, T'.mirror.graph.degree x = T'.graph.degree x := fun _ => rfl
    have hModMirr : ∀ i < d, ((d - i % d) % d + rot) % d = DampedB2Core.dihIdxFast d rot true i := by
      intro i hi
      rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot true hi]
      rw [Nat.mod_eq_of_lt hi]
      by_cases hi0 : i = 0
      · subst hi0; simp [Nat.mod_eq_of_lt hrot]
      · rw [Nat.mod_eq_of_lt (show d - i < d by omega)]
        congr 1; omega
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
      unfold linkListOf; rw [herM_deg, list_map_range_getD _ hk1, hcl, honeM k hk1]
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
        -- Use `rotW_mirror` + `rotW_shared_apex`!
        have hrm := rotW_mirror T' er ((i + 1) % d) 2
        dsimp only at hrm
        rw [her_deg] at hrm
        set sj' := (d - (i + 1) % d % d) % d
        set g := T'.graph.degree (oneRing T' er sj')
        have hg5 : 5 ≤ g := hI6'.minDeg _
        have hmod2 : (g - 2 % g) % g = g - 2 := by
          rw [Nat.mod_eq_of_lt (show 2 < g by omega), Nat.mod_eq_of_lt (show g - 2 < g by omega)]
        change rotW T'.mirror erM ((i + 1) % d) 2 = rotW T' er sj' ((g - 2 % g) % g) at hrm
        rw [hrm, hmod2, ← rotW_shared_apex hI6'.triangulated er sj' (by omega) (by omega), her_deg,
            rotW_iter_dart, ← rotW_mod T' D0 ((sj' + 1) % d + rot) 2, hdEq]
        congr 2
        rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot true (Nat.mod_lt _ (by omega))]
        rw [Nat.mod_mod]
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
          obtain ⟨hdiv, hmod⟩ := divMod3Fast_spec (k - 2 * d)
          rcases hdm : DampedB2Core.divMod3Fast (k - 2 * d) with ⟨i, r⟩
          rw [hdm] at hdiv hmod hcd
          dsimp only at hdiv hmod hcd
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
            -- Apply `rotW_mirror` on `(er, i)`!
            have hrm := rotW_mirror T' er i (if r = 0 then 3 else if r = 1 then 4 else v0 ni - 3)
            dsimp only at hrm
            rw [her_deg] at hrm
            have hRingEq : oneRing T' er ((d - i % d) % d) = oneRing T' D0 ni := by
              rw [oneRing_iter_dart, ← oneRing_mod T' D0, hdEq, hModMirr i hi]
            have hRotEq : ∀ s, rotW T' er ((d - i % d) % d) s = rotW T' D0 ni s := by
              intro s; rw [rotW_iter_dart, ← rotW_mod T' D0, hdEq, hModMirr i hi]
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

/-- Stratum A (`d ∈ {5, 10, 11, 12, 13, 14}`): witness-free pure-kernel Circular FST DP discharging
(zero `B2Node` trees, zero gauges, minimal H9 canonical dihedral dictionary). -/
private theorem exists_h9_dp_emb_of_deg {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {d : ℕ} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (hCanon : isCanonLinkPure (linkListOf T' D0) = true)
    (hPos : 0 < 10 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_66 T') D0.fst)
    (outR : List DampedB2Core.OutRule) (inB : List DampedB2Core.SecBuckets)
    (embs : List DampedB2Core.EmbWildItem)
    (hOutR : (DampedB2Core.compileOutRules d rules66.toList == outR) = true)
    (hInB : (DampedB2Core.compileInBuckets d rules66.toList == inB) = true)
    (hEmbs : DampedB2Core.checkEmbListTrie d DampedB2Core.cfgTrie10 embs = true)
    (hDP : H9CircularDP.checkDegDP d outR inB embs = true) :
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
  have hrepGet : ∀ n j, j < n → DampedB2Core.getIv (List.replicate n (5, 9)) j = (5, 9) := by
    intro n; induction n with
    | zero => intro _ hj; cases hj
    | succ n ih =>
      intro j hj; cases j with
      | zero => rfl
      | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  have hsp0 : ∀ i < T'.graph.degree D0.fst,
      (DampedB2Core.getIv (List.replicate d (5, 9)) i).1 ≤ (linkListOf T' D0).getD i 0 ∧
      (linkListOf T' D0).getD i 0 ≤ (DampedB2Core.getIv (List.replicate d (5, 9)) i).2 := by
    intro i hi
    have hi' : i < d := by omega
    rw [hrepGet d i hi']
    exact h59_0 i hi'
  set α0 := assignOf T' D0 (linkListOf T' D0) d id
  have hPosSmall0 : d ≤ 8 → 0 < 10 * (6 - (d : ℤ)) +
      (DampedB2Core.evalAllInSmall (DampedB2Core.valAt d (linkListOf T' D0) α0)
        ((List.range d).map fun i =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv (List.replicate d (5, 9)) i).1
            (DampedB2Core.getIv (List.replicate d (5, 9)) i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
      (DampedB2Core.evalOutList (DampedB2Core.valAt d (linkListOf T' D0) α0)
        (DampedB2Core.compileOutRules d rules66.toList) : ℤ) := by
    intro hd8
    have hle := dartNet_le_small hI6' D0 (by omega) (by omega) hsp0
    dsimp only at hle
    rw [hdEq] at hle hPos
    change dartNet T' (φ_66 T') D0.fst ≤
      (DampedB2Core.evalAllInSmall (DampedB2Core.valAt d (linkListOf T' D0) α0)
        ((List.range d).map fun i =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv (List.replicate d (5, 9)) i).1
            (DampedB2Core.getIv (List.replicate d (5, 9)) i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
      (DampedB2Core.evalOutList (DampedB2Core.valAt d (linkListOf T' D0) α0)
        (DampedB2Core.compileOutRules d rules66.toList) : ℤ) at hle
    omega
  have hPosLarge0 : 9 ≤ d → 0 < 10 * (6 - (d : ℤ)) +
      (DampedB2Core.evalLargeSuffix d (DampedB2Core.valAt d (linkListOf T' D0) α0)
        ((List.range d).map fun i =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv (List.replicate d (5, 9)) i).1
            (DampedB2Core.getIv (List.replicate d (5, 9)) i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) := by
    intro hd9
    have hle := dartNet_le_large hI6' D0 (by omega) (by omega) hsp0
    dsimp only at hle
    rw [hdEq] at hle hPos
    change dartNet T' (φ_66 T') D0.fst ≤
      (DampedB2Core.evalLargeSuffix d (DampedB2Core.valAt d (linkListOf T' D0) α0)
        ((List.range d).map fun i =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv (List.replicate d (5, 9)) i).1
            (DampedB2Core.getIv (List.replicate d (5, 9)) i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) at hle
    omega
  obtain ⟨eid, heid, rot, hrot, isRev, hevalDih⟩ :=
    H9CircularDP.h9_circularDP_extract hd5 hd14 outR inB embs hOutR hInB hDP
      hlen0 h59_0 hCanon (assignOf_bounds hI6'.minDeg D0 (linkListOf T' D0) d id) hPosSmall0 hPosLarge0
  exact embPure_of_evalCondIvDihV T hInt6 hInt6M T' hT'Choice hI6' D0 hdEq hd5 hd14 embs hEmbs
    heid hrot hevalDih

private theorem exists_damped_emb_of_deg {m : ℕ} (T : SphericalMap m)
    (hInt6 : ClaimGlue.Internally6 T) (hInt6M : ClaimGlue.Internally6 T.mirror)
    (T' : SphericalMap m) (hT'Choice : T' = T ∨ T' = T.mirror)
    (hI6' : ClaimGlue.Internally6 T') (D0 : T'.Dart)
    {d : ℕ} (hdEq : T'.graph.degree D0.fst = d) (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (hCanon : isCanonLinkPure (linkListOf T' D0) = true)
    (hPos : 0 < 10 * (6 - (T'.graph.degree D0.fst : ℤ)) + dartNet T' (φ_66 T') D0.fst)
    {depEmb depGauge : ℕ}
    (outR : List DampedB2Core.OutRule) (inB : List DampedB2Core.SecBuckets)
    (embs : List DampedB2Core.EmbWildItem) (embT : DampedB2Core.BinTrie (List DampedB2Core.CondIv))
    (allGauges : List (List DampedB2Core.Iv × DampedB2Core.B2Node))
    (gaugeT : DampedB2Core.BinTrie (List DampedB2Core.Iv))
    (rootNode : DampedB2Core.B2Node)
    (hOutR : (DampedB2Core.compileOutRules d rules66.toList == outR) = true)
    (hInB : (DampedB2Core.compileInBuckets d rules66.toList == inB) = true)
    (hEmbT : DampedB2Core.embTrieMatches embT (DampedB2Core.halvesOf depEmb) embs = true)
    (hEmbs : DampedB2Core.checkEmbListTrie d DampedB2Core.cfgTrie10 embs = true)
    (hGaugeT : DampedB2Core.gaugeTrieMatches gaugeT (DampedB2Core.halvesOf depGauge) allGauges = true)
    (hRoot : DampedB2Core.checkRootB2 d embs.length allGauges.length
      (DampedB2Core.halvesOf depEmb) embT (DampedB2Core.halvesOf depGauge) gaugeT
      (List.replicate d (5, 9)) (List.replicate (4 * d) (5, 9)) outR inB rootNode = true)
    (hAllGauges : allGauges.all (fun p => DampedB2Core.checkGaugeCheckpoint d embs.length
      (DampedB2Core.halvesOf depEmb) (List.replicate (4 * d) (5, 9)) outR inB embT p.1 p.2) = true) :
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
  have hrepGet : ∀ n j, j < n → DampedB2Core.getIv (List.replicate n (5, 9)) j = (5, 9) := by
    intro n; induction n with
    | zero => intro _ hj; cases hj
    | succ n ih =>
      intro j hj; cases j with
      | zero => rfl
      | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  have hsp0 : ∀ i < T'.graph.degree D0.fst,
      (DampedB2Core.getIv (List.replicate d (5, 9)) i).1 ≤ (linkListOf T' D0).getD i 0 ∧
      (linkListOf T' D0).getD i 0 ≤ (DampedB2Core.getIv (List.replicate d (5, 9)) i).2 := by
    intro i hi
    have hi' : i < d := by omega
    rw [hrepGet d i hi']
    exact h59_0 i hi'
  set α0 := assignOf T' D0 (linkListOf T' D0) d id
  have hPosSmall0 : d ≤ 8 → 0 < 10 * (6 - (d : ℤ)) +
      (DampedB2Core.evalAllInSmall (DampedB2Core.valAt d (linkListOf T' D0) α0)
        ((List.range d).map fun i =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv (List.replicate d (5, 9)) i).1
            (DampedB2Core.getIv (List.replicate d (5, 9)) i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
      (DampedB2Core.evalOutList (DampedB2Core.valAt d (linkListOf T' D0) α0)
        (DampedB2Core.compileOutRules d rules66.toList) : ℤ) := by
    intro hd8
    have hle := dartNet_le_small hI6' D0 (by omega) (by omega) hsp0
    dsimp only at hle
    rw [hdEq] at hle hPos
    change dartNet T' (φ_66 T') D0.fst ≤
      (DampedB2Core.evalAllInSmall (DampedB2Core.valAt d (linkListOf T' D0) α0)
        ((List.range d).map fun i =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv (List.replicate d (5, 9)) i).1
            (DampedB2Core.getIv (List.replicate d (5, 9)) i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
      (DampedB2Core.evalOutList (DampedB2Core.valAt d (linkListOf T' D0) α0)
        (DampedB2Core.compileOutRules d rules66.toList) : ℤ) at hle
    omega
  have hPosLarge0 : 9 ≤ d → 0 < 10 * (6 - (d : ℤ)) +
      (DampedB2Core.evalLargeSuffix d (DampedB2Core.valAt d (linkListOf T' D0) α0)
        ((List.range d).map fun i =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv (List.replicate d (5, 9)) i).1
            (DampedB2Core.getIv (List.replicate d (5, 9)) i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) := by
    intro hd9
    have hle := dartNet_le_large hI6' D0 (by omega) (by omega) hsp0
    dsimp only at hle
    rw [hdEq] at hle hPos
    change dartNet T' (φ_66 T') D0.fst ≤
      (DampedB2Core.evalLargeSuffix d (DampedB2Core.valAt d (linkListOf T' D0) α0)
        ((List.range d).map fun i =>
          DampedB2Core.selectBuckets (DampedB2Core.getIv (List.replicate d (5, 9)) i).1
            (DampedB2Core.getIv (List.replicate d (5, 9)) i).2
            ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) at hle
    omega
  rcases DampedB2Core.damped_root_extract hd5 hd14 depEmb depGauge
      outR inB embs embT allGauges gaugeT rootNode
      hOutR hInB hEmbT hEmbs hGaugeT hRoot hlen0 h59_0 hCanon
      (assignOf_bounds hI6'.minDeg D0 (linkListOf T' D0) d id) hPosSmall0 hPosLarge0 with
    ⟨eid, heid, rotE, hrotE, isRevE, hevalE⟩ | ⟨gid, hgid, rot, hrot, isRev, _, hspIn⟩
  · exact embPure_of_evalCondIvDihV T hInt6 hInt6M T' hT'Choice hI6' D0 hdEq hd5 hd14 embs hEmbs
      heid hrotE hevalE
  · have hmemGauge : allGauges.getD gid ([], .Z) ∈ allGauges := by
      simp only [List.getD, List.getElem?_eq_getElem hgid, Option.getD_some]
      exact List.getElem_mem hgid
    have hCheckG := List.all_eq_true.mp hAllGauges _ hmemGauge
    let er : T'.Dart := (⇑T'.rotation.next)^[rot] D0
    have her_fst : er.fst = D0.fst := iterate_next_fst T' rot D0
    have her_deg : T'.graph.degree er.fst = d := by rw [her_fst, hdEq]
    have finishAt : ∀ (T'' : SphericalMap m) (hT'' : T'' = T ∨ T'' = T.mirror)
        (hI6'' : ClaimGlue.Internally6 T'') (D' : T''.Dart),
        T''.graph.degree D'.fst = d →
        0 < 10 * (6 - (T''.graph.degree D'.fst : ℤ)) + dartNet T'' (φ_66 T'') D'.fst →
        (∀ i < d, (linkListOf T'' D').getD i 0 =
          (linkListOf T' D0).getD (DampedB2Core.dihIdxFast d rot isRev i) 0) →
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
          (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).1 ≤ (linkListOf T'' D').getD i 0 ∧
          (linkListOf T'' D').getD i 0 ≤ (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).2 := by
        intro i hi; rw [hLinkEq i hi]; exact hspIn i hi
      set α' := assignOf T'' D' (linkListOf T'' D') d id
      have hPosSmall : d ≤ 8 → 0 < 10 * (6 - (d : ℤ)) +
          (DampedB2Core.evalAllInSmall (DampedB2Core.valAt d (linkListOf T'' D') α')
            ((List.range d).map fun i =>
              DampedB2Core.selectBuckets (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).1
                (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).2
                ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
          (DampedB2Core.evalOutList (DampedB2Core.valAt d (linkListOf T'' D') α')
            (DampedB2Core.compileOutRules d rules66.toList) : ℤ) := by
        intro hd8
        have hsp' : ∀ i < T''.graph.degree D'.fst,
            (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).1 ≤ (linkListOf T'' D').getD i 0 ∧
            (linkListOf T'' D').getD i 0 ≤ (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).2 := by
          rw [hdeg']; exact hspIn'
        have hle := dartNet_le_small hI6'' D' (by omega) (by omega) hsp'
        dsimp only at hle
        rw [hdeg'] at hle hPos'
        change dartNet T'' (φ_66 T'') D'.fst ≤
          (DampedB2Core.evalAllInSmall (DampedB2Core.valAt d (linkListOf T'' D') α')
            ((List.range d).map fun i =>
              DampedB2Core.selectBuckets (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).1
                (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).2
                ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) : ℤ) -
          (DampedB2Core.evalOutList (DampedB2Core.valAt d (linkListOf T'' D') α')
            (DampedB2Core.compileOutRules d rules66.toList) : ℤ) at hle
        omega
      have hPosLarge : 9 ≤ d → 0 < 10 * (6 - (d : ℤ)) +
          (DampedB2Core.evalLargeSuffix d (DampedB2Core.valAt d (linkListOf T'' D') α')
            ((List.range d).map fun i =>
              DampedB2Core.selectBuckets (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).1
                (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).2
                ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) := by
        intro hd9
        have hsp' : ∀ i < T''.graph.degree D'.fst,
            (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).1 ≤ (linkListOf T'' D').getD i 0 ∧
            (linkListOf T'' D').getD i 0 ≤ (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).2 := by
          rw [hdeg']; exact hspIn'
        have hle := dartNet_le_large hI6'' D' (by omega) (by omega) hsp'
        dsimp only at hle
        rw [hdeg'] at hle hPos'
        change dartNet T'' (φ_66 T'') D'.fst ≤
          (DampedB2Core.evalLargeSuffix d (DampedB2Core.valAt d (linkListOf T'' D') α')
            ((List.range d).map fun i =>
              DampedB2Core.selectBuckets (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).1
                (DampedB2Core.getIv (allGauges.getD gid ([], .Z)).1 i).2
                ((DampedB2Core.compileInBuckets d rules66.toList).getD i ([], [], [], []))) d 0 : ℤ) at hle
        omega
      obtain ⟨eid, heid, rotE, hrotE, isRevE, hevalE⟩ :=
        DampedB2Core.damped_gauge_sound hd5 hd14 depEmb outR inB embs embT
          hOutR hInB hEmbT hEmbs hCheckG hlen' h59' hspIn'
          (assignOf_bounds hI6''.minDeg D' (linkListOf T'' D') d id) hPosSmall hPosLarge
      exact embPure_of_evalCondIvDihV T hInt6 hInt6M T'' hT'' hI6'' D' hdeg' hd5 hd14 embs hEmbs
        heid hrotE hevalE
    cases isRev with
    | false =>
      apply finishAt T' hT'Choice hI6' er her_deg (by rw [her_fst]; exact hPos)
      intro i hi
      unfold linkListOf
      rw [her_deg, hdEq, list_map_range_getD _ hi]
      have hidxLt : DampedB2Core.dihIdxFast d rot false i < d :=
        DampedB2Core.dihIdxFast_lt (by omega) hrot false hi
      rw [list_map_range_getD _ hidxLt, oneRing_iter_dart, ← oneRing_mod T' D0 (i + rot), hdEq]
      congr 2
      rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot false hi]; rfl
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
      have hidxLt : DampedB2Core.dihIdxFast d rot true i < d :=
        DampedB2Core.dihIdxFast_lt (by omega) hrot true hi
      rw [list_map_range_getD _ hidxLt]
      have hcl : ∀ v, clampedDeg T'.mirror v = clampedDeg T' v := fun _ => rfl
      rw [hcl, oneRing_mirror, her_deg, oneRing_iter_dart, ← oneRing_mod T' D0, hdEq]
      congr 2
      rw [DampedB2Core.dihIdxFast_eq_mod (by omega) hrot true hi]
      rw [Nat.mod_eq_of_lt hi]
      by_cases hi0 : i = 0
      · subst hi0; simp [Nat.mod_eq_of_lt hrot]
      · rw [Nat.mod_eq_of_lt (show d - i < d by omega)]
        congr 1; omega

/-- **Main Pure 2-Ball Discharging Soundness Theorem (`verifyEmbPure`)**:
Directly matches `EmbWitnessToRotOcc.hasRotOcc_of_verifyEmbPure`!
100% pure-kernel (`by decide +kernel`, 0 `native_decide`):
- Stratum A (`d ∈ {5, 10, 11, 12, 13, 14}`): witness-free Circular FST DP (`H9CircularDP`) with `48` canonical patterns;
- Stratum B (`d ∈ {6, 7, 8, 9}`): dihedral damped-envelope B2 trees (`DampedB2Core`) with `822` canonical patterns
  (`870` canonical dihedral patterns total across all 10 degrees). -/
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
  obtain ⟨⟨hd5, hd14⟩, _hCyc9⟩ := dartNet_le_cycSum_and_deg_le_14 hI6' D0 hPos
  rcases (show T'.graph.degree D0.fst = 5 ∨ T'.graph.degree D0.fst = 6 ∨
          T'.graph.degree D0.fst = 7 ∨ T'.graph.degree D0.fst = 8 ∨
          T'.graph.degree D0.fst = 9 ∨ T'.graph.degree D0.fst = 10 ∨
          T'.graph.degree D0.fst = 11 ∨ T'.graph.degree D0.fst = 12 ∨
          T'.graph.degree D0.fst = 13 ∨ T'.graph.degree D0.fst = 14 by omega) with
    hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact exists_h9_dp_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos H9D05.outR H9D05.inB H9D05.embs
      H9D05.outR_ok H9D05.inB_ok H9D05.ok_embs H9D05.ok_dp
  · exact exists_damped_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos DampedD06.outR DampedD06.inB DampedD06.embs DampedD06.embT
      DampedD06.allGauges DampedD06.gaugeT DampedD06.rootNode
      DampedD06.outR_ok DampedD06.inB_ok DampedD06.embT_ok DampedD06.ok_embs
      DampedD06.gaugeT_ok DampedD06.ok_root
      (by simpa [DampedD06.gaugeCheck] using DampedD06.allGauges_ok)
  · exact exists_damped_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos DampedD07.outR DampedD07.inB DampedD07.embs DampedD07.embT
      DampedD07.allGauges DampedD07.gaugeT DampedD07.rootNode
      DampedD07.outR_ok DampedD07.inB_ok DampedD07.embT_ok DampedD07.ok_embs
      DampedD07.gaugeT_ok DampedD07.ok_root
      (by simpa [DampedD07.gaugeCheck] using DampedD07.allGauges_ok)
  · exact exists_damped_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos DampedD08.outR DampedD08.inB DampedD08.embs DampedD08.embT
      DampedD08.allGauges DampedD08.gaugeT DampedD08.rootNode
      DampedD08.outR_ok DampedD08.inB_ok DampedD08.embT_ok DampedD08.ok_embs
      DampedD08.gaugeT_ok DampedD08.ok_root
      (by simpa [DampedD08.gaugeCheck] using DampedD08.allGauges_ok)
  · exact exists_damped_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos DampedD09.outR DampedD09.inB DampedD09.embs DampedD09.embT
      DampedD09.allGauges DampedD09.gaugeT DampedD09.rootNode
      DampedD09.outR_ok DampedD09.inB_ok DampedD09.embT_ok DampedD09.ok_embs
      DampedD09.gaugeT_ok DampedD09.ok_root
      (by simpa [DampedD09.gaugeCheck] using DampedD09.allGauges_ok)
  · exact exists_h9_dp_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos H9D10.outR H9D10.inB H9D10.embs
      H9D10.outR_ok H9D10.inB_ok H9D10.ok_embs H9D10.ok_dp
  · exact exists_h9_dp_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos H9D11.outR H9D11.inB H9D11.embs
      H9D11.outR_ok H9D11.inB_ok H9D11.ok_embs H9D11.ok_dp
  · exact exists_h9_dp_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos H9D12.outR H9D12.inB H9D12.embs
      H9D12.outR_ok H9D12.inB_ok H9D12.ok_embs H9D12.ok_dp
  · exact exists_h9_dp_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos H9D13.outR H9D13.inB H9D13.embs
      H9D13.outR_ok H9D13.inB_ok H9D13.ok_embs H9D13.ok_dp
  · exact exists_h9_dp_emb_of_deg T hInt6 hInt6M T' hT'Choice hI6' D0 hd (by omega) (by omega)
      hCanon hPos H9D14.outR H9D14.inB H9D14.embs
      H9D14.outR_ok H9D14.inB_ok H9D14.ok_embs H9D14.ok_dp

end SimpleGraph.SphericalMap
