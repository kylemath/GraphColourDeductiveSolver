import TangleCore
import FastTangleBridge
import PureTangleKempe
import K3SynthMarked200

/-!
# PureTangleSoundness: Deductive Soundness of `PureTangleKempe`

Connects the zero-snapshot structural-recursive bit-parallel Kempe & tangle certificate verifiers in
`PureTangleKempe` (`checkPureLinearDCert`, `checkPureBowtieDCert`, `checkPureTraceDCert`,
`checkPureLinearCCert`, `checkPureLinearCFCert`, `checkPureLinearCMCert`) to
`DCheck.GoodT (DCheck.matchTableN 10)` and `TangleEngine.TangleDEntry` / `TangleCEntryF` /
`TangleCEntryM`, routing all 633 configurations deductively through `seedK3` synthesis:
- `K3SynthDict79.dict79Exec_valid_from_seedK3` (`hValid` genuinely load-bearing on all 627
  linear/bowtie words),
- `K3SynthMarked200.wheelDict4_valid_from_seedK3` (closed cyclic 2-pole wheel-sector traces on all
  6 buried wheels `cf_11, 20, 99, 104, 108, 240`, with zero `confDfs`/`evalConfG0` fallback),
- `K3SynthMarked200.mdict200_valid_from_seedK3` (all 200 distinct marked C-quotient atoms across all
  384 C-reducible configurations, with zero `capHasExt`/`bimodHasExt` DFS fallback),
- `kempeStepFast_eq_kempeStep` & `runKempeLoopFast_eq_runKempeLoop` (`StrideOp` + `buildPeriodicPack`
  zero-snapshot Kempe loop equivalence),
with **zero `native_decide`**, **zero `sorry`**, **zero `partial`**, and **zero custom axioms**.
-/

namespace PureTangleSoundness

open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine
open FastTangleBridge PureTangleKempe KempeSlide

/-! ## 1. Pure Structural Checkers Equivalence (`Sym`, `Loop`, `RR`, `FoldSafeX`) -/

private theorem toList_contains_eq_decide_mem (arr : Array Nat) (x : Nat) :
    arr.toList.contains x = decide (x ∈ arr) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, Array.mem_toList_iff, decide_eq_true_eq]

private theorem list_contains_eq_decide_mem (l : List Nat) (x : Nat) :
    l.contains x = decide (x ∈ l) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq]

private theorem decide_mem_toList (arr : Array Nat) (x : Nat) :
    decide (x ∈ arr.toList) = decide (x ∈ arr) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Array.mem_toList_iff]

private theorem array_all_eq_toList_all {α : Type} (arr : Array α) (p : α → Bool) :
    arr.all p = arr.toList.all p := by
  rw [Bool.eq_iff_iff, Array.all_eq_true, List.all_eq_true]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hx)
    exact h i hi
  · intro h i hi
    exact h arr[i] (Array.mem_toList_iff.2 (Array.getElem_mem hi))

theorem pureCheckSym_eq (cf : FastTangleExec.Conf) :
    pureCheckSym cf = FastTangleExec.checkSym cf := by
  unfold pureCheckSym FastTangleExec.checkSym
  congr 1; funext a; congr 1; funext b
  rw [toList_contains_eq_decide_mem, toList_contains_eq_decide_mem]

theorem pureCheckLoop_eq (cf : FastTangleExec.Conf) :
    pureCheckLoop cf = FastTangleExec.checkLoop cf := by
  unfold pureCheckLoop FastTangleExec.checkLoop
  congr 1; funext a
  rw [toList_contains_eq_decide_mem]

theorem pureCheckRR_eq (cf : FastTangleExec.Conf) :
    pureCheckRR cf = FastTangleExec.checkRR cf := by
  unfold pureCheckRR FastTangleExec.checkRR
  congr 1; funext a
  rw [array_all_eq_toList_all]

private theorem pureExclB_eq (cf : FastTangleExec.Conf) (p q : Nat) :
    pureExclB cf p q = FastTangleExec.exclB cf p q := by
  unfold pureExclB FastTangleExec.exclB
  congr 1; congr 1; funext c
  rw [toList_contains_eq_decide_mem, toList_contains_eq_decide_mem]
  congr 2
  congr 1; funext a
  rw [toList_contains_eq_decide_mem]

private theorem pairwiseNe_eq : ∀ (l : List Nat),
    pairwiseNe l = decide (l.Pairwise (· ≠ ·))
  | [] => rfl
  | x :: xs => by
      rw [pairwiseNe, pairwiseNe_eq xs, Bool.eq_iff_iff]
      simp only [List.pairwise_cons, Bool.and_eq_true, List.all_eq_true,
        bne_iff_ne, decide_eq_true_eq]

private theorem pureCycCertB_eq (cf : FastTangleExec.Conf) (p q : Nat) (path : List Nat) (j : Nat) :
    pureCycCertB cf p q path j = FastTangleExec.cycCertB cf p q path j := by
  unfold pureCycCertB FastTangleExec.cycCertB
  simp only [pairwiseNe_eq, list_contains_eq_decide_mem, decide_mem_toList]

private theorem getLast?_eq_some_getLast! : ∀ (p : List Nat), p ≠ [] →
    p.getLast? = some p.getLast!
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: zs, _ => getLast?_eq_some_getLast! (y :: zs) (List.cons_ne_nil y zs)

private theorem pureExtendP_eq (cf : FastTangleExec.Conf) (ps : List (List Nat))
    (hne : ∀ p ∈ ps, p ≠ []) :
    pureExtendP cf ps = FastTangleExec.extendP cf ps := by
  unfold pureExtendP FastTangleExec.extendP
  apply List.flatMap_congr
  intro p hp
  rw [getLast?_eq_some_getLast! p (hne p hp)]

private theorem extendP_nonempty (cf : FastTangleExec.Conf) (ps : List (List Nat)) :
    ∀ q ∈ FastTangleExec.extendP cf ps, q ≠ [] := by
  intro q hq
  unfold FastTangleExec.extendP at hq
  rw [List.mem_flatMap] at hq
  obtain ⟨p, _, hx⟩ := hq
  rw [List.mem_map] at hx
  obtain ⟨x, _, rfl⟩ := hx
  exact List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil x [])

private theorem pureCandP_eq (cf : FastTangleExec.Conf) :
    pureCandP cf = FastTangleExec.candP cf := by
  unfold pureCandP FastTangleExec.candP
  dsimp only
  have hp1 : ∀ p ∈ (List.range cf.m).map (fun c => [c]), p ≠ [] := by
    intro p hp; rw [List.mem_map] at hp; obtain ⟨c, _, rfl⟩ := hp; exact List.cons_ne_nil c []
  have he2 : pureExtendP cf ((List.range cf.m).map (fun c => [c])) =
      FastTangleExec.extendP cf ((List.range cf.m).map (fun c => [c])) :=
    pureExtendP_eq cf _ hp1
  rw [he2]
  have hp2 := extendP_nonempty cf ((List.range cf.m).map (fun c => [c]))
  have he3 : pureExtendP cf (FastTangleExec.extendP cf ((List.range cf.m).map (fun c => [c]))) =
      FastTangleExec.extendP cf (FastTangleExec.extendP cf ((List.range cf.m).map (fun c => [c]))) :=
    pureExtendP_eq cf _ hp2
  rw [he3]
  have hp3 := extendP_nonempty cf (FastTangleExec.extendP cf ((List.range cf.m).map (fun c => [c])))
  rw [pureExtendP_eq cf _ hp3]

private theorem pureCycEx_eq (cf : FastTangleExec.Conf) (p q : Nat) :
    pureCycEx cf p q = FastTangleExec.cycEx cf p q := by
  unfold pureCycEx FastTangleExec.cycEx
  rw [pureCandP_eq]
  congr 1; funext path; congr 1; funext j
  exact pureCycCertB_eq cf p q path j

theorem pureFoldSafeX_eq (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) :
    pureFoldSafeX cf eqR eqI lbl = FastTangleExec.foldSafeX cf eqR eqI lbl := by
  unfold pureFoldSafeX FastTangleExec.foldSafeX
  dsimp only
  congr 1; funext a
  rw [array_all_eq_toList_all, array_all_eq_toList_all]
  simp only [pureExclB_eq, pureCycEx_eq]

/-! ## 2. $S_4$ Color-Permutation & `canon` Invariance of `GoodT` -/

/-- Apply a color map `π : Fin 4 → Fin 4` to positions `0 .. r - 1` of a ring code `k`. -/
def permCode (π : Fin 4 → Fin 4) (r k : Nat) : Nat :=
  DCheck.R2.code (fun t => (π ⟨DCheck.col k t, DCheck.S1.col_lt k t⟩).val) r

theorem col_permCode (π : Fin 4 → Fin 4) (r k t : Nat) (ht : t < r) :
    DCheck.col (permCode π r k) t = (π ⟨DCheck.col k t, DCheck.S1.col_lt k t⟩).val :=
  DCheck.R2.col_code _ (fun _ => Fin.isLt _) r t ht

theorem permCode_high (π : Fin 4 → Fin 4) (r k j : Nat) (hj : 2 * r ≤ j) :
    (permCode π r k).testBit j = false :=
  DCheck.R2.code_high _ (fun _ => Fin.isLt _) r j hj

theorem xor_lt_four {a b : Nat} (ha : a < 4) (hb : b < 4) : a ^^^ b < 4 := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl <;>
  decide

private def evalTbl4 (a0 a1 a2 a3 x : Nat) : Nat :=
  match x with
  | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private def checkAllBij4Xor : Bool :=
  (List.range 4).all fun a0 =>
  (List.range 4).all fun a1 =>
  (List.range 4).all fun a2 =>
  (List.range 4).all fun a3 =>
    !decide (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3) ||
    ((List.range 4).all fun x =>
     (List.range 4).all fun y =>
       (evalTbl4 a0 a1 a2 a3 x ^^^ evalTbl4 a0 a1 a2 a3 y) ==
       (evalTbl4 a0 a1 a2 a3 (x ^^^ y) ^^^ a0))

private theorem checkAllBij4Xor_true : checkAllBij4Xor = true := by decide +kernel

private theorem evalTbl4_eq_pi (π : Fin 4 → Fin 4) (z : Fin 4) :
    evalTbl4 (π 0).val (π 1).val (π 2).val (π 3).val z.val = (π z).val := by
  rcases z with ⟨vz, hvz⟩
  rcases (show vz = 0 ∨ vz = 1 ∨ vz = 2 ∨ vz = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- Every bijection on `Fin 4` is automatically $\mathbb{F}_2^2$-affine with respect to `^^^`! -/
theorem bij_fin4_xor (π : Fin 4 → Fin 4) (hbij : Function.Bijective π) (x y : Fin 4) :
    (π x).val ^^^ (π y).val =
      (π ⟨x.val ^^^ y.val, xor_lt_four x.isLt y.isLt⟩).val ^^^ (π 0).val := by
  have hall := checkAllBij4Xor_true
  simp only [checkAllBij4Xor, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hall
  have hinst := hall (π 0).val (π 0).isLt (π 1).val (π 1).isLt
    (π 2).val (π 2).isLt (π 3).val (π 3).isLt
  rcases hinst with hfalse | hok
  · exfalso; apply hfalse
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro h; have := hbij.1 (Fin.ext h); cases this)
  · have hxy := hok x.val x.isLt y.val y.isLt
    rw [evalTbl4_eq_pi π x, evalTbl4_eq_pi π y,
        evalTbl4_eq_pi π ⟨x.val ^^^ y.val, xor_lt_four x.isLt y.isLt⟩] at hxy
    exact hxy

private theorem extAux_permCode (π : Fin 4 → Fin 4) (hbij : Function.Bijective π)
    (cf : DCheck.Conf) (k : Nat)
    (hr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r) :
    ∀ (f : Nat) (cols : Array (Fin 4)),
      cols.size + f = cf.m →
      DCheck.extAux cf k f (cols.map Fin.val) = true →
      DCheck.extAux cf (permCode π cf.r k) f (cols.map fun c => (π c).val) = true
  | 0, _, _, _ => rfl
  | f + 1, cols, hsz, hext => by
      simp only [DCheck.extAux, Array.size_map, List.any_eq_true, Bool.and_eq_true,
        Array.all_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq] at hext ⊢
      obtain ⟨x, hxmem, ⟨hra, hia⟩, hrec⟩ := hext
      have hxlt : x < 4 := by simp at hxmem; omega
      let fx : Fin 4 := ⟨x, hxlt⟩
      refine ⟨(π fx).val, ?_, ⟨?_, ?_⟩, ?_⟩
      · have hlt := (π fx).isLt
        rcases (show (π fx).val = 0 ∨ (π fx).val = 1 ∨ (π fx).val = 2 ∨ (π fx).val = 3 by omega)
          with h | h | h | h <;> simp [h]
      · intro idx hidx
        have htlt : (cf.ringAdj[cols.size]!)[idx] < cf.r :=
          hr cols.size (by omega) _ (Array.getElem_mem hidx)
        rw [col_permCode π cf.r k _ htlt]
        intro heq
        have hfx := hbij.1 (Fin.ext heq)
        exact hra idx hidx (congrArg Fin.val hfx)
      · intro idx hidx
        rcases hia idx hidx with hge | hne
        · exact Or.inl hge
        · by_cases hb : (cf.intAdj[cols.size]!)[idx] < cols.size
          · right
            rw [getElem!_pos (cols.map Fin.val) _ (by simpa using hb), Array.getElem_map] at hne
            rw [getElem!_pos (cols.map (fun c => (π c).val)) _ (by simpa using hb), Array.getElem_map]
            intro heq
            exact hne (congrArg Fin.val (hbij.1 (Fin.ext heq)))
          · exact Or.inl (by omega)
      · have hpush1 : (cols.map Fin.val).push x = (cols.push fx).map Fin.val := by
          rw [Array.map_push]
        have hpush2 : (cols.map (fun c => (π c).val)).push (π fx).val =
            (cols.push fx).map (fun c => (π c).val) := by
          rw [Array.map_push]
        rw [hpush1] at hrec
        rw [hpush2]
        exact extAux_permCode π hbij cf k hr f (cols.push fx) (by simp; omega) hrec

theorem extendsQ_permCode (π : Fin 4 → Fin 4) (hbij : Function.Bijective π)
    (cf : DCheck.Conf) (k : Nat)
    (hr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r)
    (hext : DCheck.extendsQ cf k = true) :
    DCheck.extendsQ cf (permCode π cf.r k) = true := by
  unfold DCheck.extendsQ at hext ⊢
  simpa using extAux_permCode π hbij cf k hr cf.m #[] (Nat.zero_add cf.m) (by simpa using hext)

private theorem cst_permCode (π : Fin 4 → Fin 4) (hbij : Function.Bijective π) (r k : Nat) :
    ∀ i, i ≤ r →
      (∀ c : Fin 4, (DCheck.S1.cst (permCode π r k) i).1[(π c).val]! = (DCheck.S1.cst k i).1[c.val]!) ∧
      (DCheck.S1.cst (permCode π r k) i).2 = (DCheck.S1.cst k i).2
  | 0, _ => by
      refine ⟨fun c => ?_, rfl⟩
      rw [DCheck.S1.cst, DCheck.S1.cst, DCheck.S1.init4 _ (π c).isLt, DCheck.S1.init4 _ c.isLt]
  | i + 1, hle => by
      have hi : i < r := by omega
      obtain ⟨hmp, h2⟩ := cst_permCode π hbij r k i (by omega)
      simp only [DCheck.S1.cst, DCheck.S1.cstep, col_permCode π r k i hi]
      set ci : Fin 4 := ⟨DCheck.col k i, DCheck.S1.col_lt k i⟩
      have hci : (DCheck.S1.cst (permCode π r k) i).1[(π ci).val]! = (DCheck.S1.cst k i).1[ci.val]! :=
        hmp ci
      have hsz1 : (DCheck.S1.cst (permCode π r k) i).1.size = 4 := (DCheck.S1.cinv _ i).1
      have hsz2 : (DCheck.S1.cst k i).1.size = 4 := (DCheck.S1.cinv _ i).1
      rw [hci, h2]
      split
      · refine ⟨fun c => ?_, rfl⟩
        dsimp only
        rw [DCheck.S1.get_set!, DCheck.S1.get_set!, hsz1, hsz2]
        by_cases heq : ci = c
        · subst heq
          rw [ite_eq_left ⟨rfl, (π ci).isLt⟩, ite_eq_left ⟨rfl, ci.isLt⟩]
        · have hpne : (π ci).val ≠ (π c).val := fun h => heq (hbij.1 (Fin.ext h))
          have hcne : ci.val ≠ c.val := fun h => heq (Fin.ext h)
          rw [ite_eq_right (fun h => hpne h.1), ite_eq_right (fun h => hcne h.1)]
          exact hmp c
      · exact ⟨hmp, rfl⟩

theorem canon_permCode_eq (π : Fin 4 → Fin 4) (hbij : Function.Bijective π) (r k : Nat) :
    DCheck.canon r (permCode π r k) = DCheck.canon r k := by
  rw [DCheck.S1.canon_eq, DCheck.S1.canon_eq, (cst_permCode π hbij r k r (Nat.le_refl r)).2]

theorem transitions_permCode_eq (π : Fin 4 → Fin 4) (hbij : Function.Bijective π)
    (r k th : Nat) (h1 : 1 ≤ th) (h3 : th ≤ 3) :
    DCheck.transitions r (permCode π r k) ((π ⟨th, by omega⟩).val ^^^ (π 0).val) =
      DCheck.transitions r k th := by
  set th' := (π ⟨th, by omega⟩).val ^^^ (π 0).val
  unfold DCheck.transitions
  apply Array.ext'
  rw [Array.toList_filter, Array.toList_filter, Array.toList_range]
  apply List.filter_congr
  intro v hv
  have hvlt : v < r := List.mem_range.1 hv
  have hv1lt : (v + 1) % r < r := Nat.mod_lt _ (by omega)
  rw [col_permCode π r k v hvlt, col_permCode π r k ((v + 1) % r) hv1lt]
  let cv : Fin 4 := ⟨DCheck.col k v, DCheck.S1.col_lt k v⟩
  let cw : Fin 4 := ⟨DCheck.col k ((v + 1) % r), DCheck.S1.col_lt k ((v + 1) % r)⟩
  let d : Fin 4 := ⟨cv.val ^^^ cw.val, xor_lt_four cv.isLt cw.isLt⟩
  have haff : (π cv).val ^^^ (π cw).val = (π d).val ^^^ (π 0).val :=
    bij_fin4_xor π hbij cv cw
  dsimp only
  rw [haff]
  have hd0 : ((π d).val ^^^ (π 0).val != 0) = (d.val != 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    constructor
    · intro h heq
      have hd_eq : d = 0 := Fin.ext heq
      rw [hd_eq, Nat.xor_self] at h
      exact h rfl
    · intro h heq
      have hp : (π d).val = (π 0).val := by
        have := congrArg (· ^^^ (π 0).val) heq
        simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
      exact h (congrArg Fin.val (hbij.1 (Fin.ext hp)))
  have hdth : ((π d).val ^^^ (π 0).val != th') = (d.val != th) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    constructor
    · intro h heq
      have hd_eq : d = ⟨th, by omega⟩ := Fin.ext heq
      rw [hd_eq] at h
      exact h rfl
    · intro h heq
      have hp : (π d).val = (π ⟨th, by omega⟩).val := by
        have := congrArg (· ^^^ (π 0).val) heq
        simpa [th', Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
      exact h (congrArg Fin.val (hbij.1 (Fin.ext hp)))
  rw [hd0, hdth]

theorem col_xor (a b t : Nat) :
    DCheck.col (a ^^^ b) t = DCheck.col a t ^^^ DCheck.col b t := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2
  · have h1 := DCheck.R2.testBit_col (a ^^^ b) (2 * t + j)
    have h2 := DCheck.R2.testBit_col a (2 * t + j)
    have h3 := DCheck.R2.testBit_col b (2 * t + j)
    have hdiv : (2 * t + j) / 2 = t := by omega
    have hmod : (2 * t + j) % 2 = j := by omega
    rw [hdiv, hmod] at h1 h2 h3
    rw [← h1, Nat.testBit_xor, h2, h3, ← Nat.testBit_xor]
  · have hca := DCheck.S1.col_lt (a ^^^ b) t
    have hcb := xor_lt_four (DCheck.S1.col_lt a t) (DCheck.S1.col_lt b t)
    rw [DCheck.S1.testBit_ge_of_lt_pow (m := 2) hca (by omega),
        DCheck.S1.testBit_ge_of_lt_pow (m := 2) hcb (by omega)]

theorem col_flipMask (r k th s : Nat) (lab : Array Nat) (hth : th < 4)
    (v : Nat) (hv : v < r) :
    DCheck.col (DCheck.flipMask r k th lab s) v =
      if lab[DCheck.arcOf (DCheck.transitions r k th) v]! ≠ 0 ∧
         s.testBit (lab[DCheck.arcOf (DCheck.transitions r k th) v]! - 1) = true
      then th else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2
  · have ht := DCheck.R2.testBit_col (DCheck.flipMask r k th lab s) (2 * v + j)
    have hdiv : (2 * v + j) / 2 = v := by omega
    have hmod : (2 * v + j) % 2 = j := by omega
    rw [hdiv, hmod] at ht
    rw [← ht, DCheck.S1.flipMask_testBit r k th s lab hth (2 * v + j), hdiv, hmod]
    simp only [hv, decide_true, Bool.true_and]
    by_cases hc : lab[DCheck.arcOf (DCheck.transitions r k th) v]! ≠ 0 ∧
        s.testBit (lab[DCheck.arcOf (DCheck.transitions r k th) v]! - 1) = true
    · simp [hc.1, hc.2]
    · rw [ite_eq_right hc]
      simp only [Nat.zero_testBit, Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq]
      intro h1
      exact False.elim (hc h1)
  · have hc1 := DCheck.S1.col_lt (DCheck.flipMask r k th lab s) v
    rw [DCheck.S1.testBit_ge_of_lt_pow (m := 2) hc1 (by omega)]
    split
    · exact (DCheck.S1.testBit_ge_of_lt_pow (m := 2) hth (by omega)).symm
    · simp

theorem permCode_flipMask_eq (π : Fin 4 → Fin 4) (hbij : Function.Bijective π)
    (r k th s : Nat) (lab : Array Nat) (h1 : 1 ≤ th) (h3 : th ≤ 3) :
    permCode π r k ^^^ DCheck.flipMask r (permCode π r k) ((π ⟨th, by omega⟩).val ^^^ (π 0).val) lab s =
      permCode π r (k ^^^ DCheck.flipMask r k th lab s) := by
  set th' := (π ⟨th, by omega⟩).val ^^^ (π 0).val
  have hth' : th' < 4 := xor_lt_four (π ⟨th, by omega⟩).isLt (π 0).isLt
  have htr : DCheck.transitions r (permCode π r k) th' = DCheck.transitions r k th :=
    transitions_permCode_eq π hbij r k th h1 h3
  apply DCheck.R2.code_ext _ _ r
  · intro j hj
    rw [Nat.testBit_xor, permCode_high π r k j hj,
        DCheck.S1.flipMask_testBit r _ th' s lab hth' j]
    have : ¬ (j / 2 < r) := by omega
    simp [this]
  · exact permCode_high π r _
  · intro v hv
    rw [col_xor, col_permCode π r k v hv, col_permCode π r _ v hv,
        col_flipMask r (permCode π r k) th' s lab hth' v hv, htr]
    have hcx : (⟨DCheck.col (k ^^^ DCheck.flipMask r k th lab s) v,
        DCheck.S1.col_lt _ v⟩ : Fin 4) =
        ⟨DCheck.col k v ^^^ DCheck.col (DCheck.flipMask r k th lab s) v,
          xor_lt_four (DCheck.S1.col_lt k v) (DCheck.S1.col_lt _ v)⟩ :=
      Fin.ext (col_xor k (DCheck.flipMask r k th lab s) v)
    rw [hcx]
    by_cases hc : lab[DCheck.arcOf (DCheck.transitions r k th) v]! ≠ 0 ∧
        s.testBit (lab[DCheck.arcOf (DCheck.transitions r k th) v]! - 1) = true
    · rw [ite_eq_left hc]
      have hfm : (⟨DCheck.col k v ^^^ DCheck.col (DCheck.flipMask r k th lab s) v,
          xor_lt_four (DCheck.S1.col_lt k v) (DCheck.S1.col_lt _ v)⟩ : Fin 4) =
          ⟨DCheck.col k v ^^^ th, xor_lt_four (DCheck.S1.col_lt k v) (by omega)⟩ := by
        apply Fin.ext; dsimp only
        rw [col_flipMask r k th s lab (by omega) v hv, ite_eq_left hc]
      rw [hfm]
      have haff := bij_fin4_xor π hbij ⟨DCheck.col k v, DCheck.S1.col_lt k v⟩ ⟨th, by omega⟩
      have h1' := congrArg (· ^^^ (π 0).val) haff
      simpa [th', Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1'
    · rw [ite_eq_right hc, Nat.xor_zero]
      have hfm : (⟨DCheck.col k v ^^^ DCheck.col (DCheck.flipMask r k th lab s) v,
          xor_lt_four (DCheck.S1.col_lt k v) (DCheck.S1.col_lt _ v)⟩ : Fin 4) =
          ⟨DCheck.col k v, DCheck.S1.col_lt k v⟩ := by
        apply Fin.ext; dsimp only
        rw [col_flipMask r k th s lab (by omega) v hv, ite_eq_right hc, Nat.xor_zero]
      rw [hfm]

theorem GoodT_perm {mt : Array (Array (Array Nat))} {cf : DCheck.Conf}
    (hr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r)
    (π : Fin 4 → Fin 4) (hbij : Function.Bijective π) {k : Nat}
    (hk : DCheck.GoodT mt cf k) :
    DCheck.GoodT mt cf (permCode π cf.r k) := by
  cases hk with
  | base k hext =>
      exact DCheck.GoodT.base _ (extendsQ_permCode π hbij cf k hr hext)
  | step k th h1 h3 hT w hw hstep =>
      set th' := (π ⟨th, by omega⟩).val ^^^ (π 0).val
      have hth'_lt : th' < 4 := xor_lt_four (π ⟨th, by omega⟩).isLt (π 0).isLt
      have hth'_pos : 1 ≤ th' := by
        have hne : (π ⟨th, by omega⟩).val ≠ (π 0).val := by
          intro h; have := hbij.1 (Fin.ext h); injection this with h'; omega
        rcases (show (π ⟨th, by omega⟩).val = 0 ∨ (π ⟨th, by omega⟩).val = 1 ∨
            (π ⟨th, by omega⟩).val = 2 ∨ (π ⟨th, by omega⟩).val = 3 by have := (π ⟨th, by omega⟩).isLt; omega)
          with hA | hA | hA | hA <;>
        rcases (show (π 0).val = 0 ∨ (π 0).val = 1 ∨ (π 0).val = 2 ∨ (π 0).val = 3 by have := (π 0).isLt; omega)
          with hB | hB | hB | hB <;>
        (try (exfalso; apply hne; omega)) <;>
        (show 1 ≤ (π ⟨th, by omega⟩).val ^^^ (π 0).val; rw [hA, hB]; decide)
      have htr : DCheck.transitions cf.r (permCode π cf.r k) th' = DCheck.transitions cf.r k th :=
        transitions_permCode_eq π hbij cf.r k th h1 h3
      refine DCheck.GoodT.step (permCode π cf.r k) th' hth'_pos (by omega)
        (by rw [htr]; exact hT) w
        (by rw [htr]; exact hw) ?_
      intro lab hlab
      rw [htr] at hlab
      have hflip : permCode π cf.r k ^^^ DCheck.flipMask cf.r (permCode π cf.r k) th' lab (w lab) =
          permCode π cf.r (k ^^^ DCheck.flipMask cf.r k th lab (w lab)) :=
        permCode_flipMask_eq π hbij cf.r k th (w lab) lab h1 h3
      rw [hflip, canon_permCode_eq π hbij]
      exact hstep lab hlab

theorem GoodT_canon {mt : Array (Array (Array Nat))} {cf : DCheck.Conf}
    (hr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r)
    {k : Nat} (hkhigh : ∀ j, 2 * cf.r ≤ j → k.testBit j = false)
    (hk : DCheck.GoodT mt cf k) :
    DCheck.GoodT mt cf (DCheck.canon cf.r k) := by
  have hkcode : k = DCheck.R2.code (DCheck.col k) cf.r := by
    apply DCheck.R2.code_ext _ _ cf.r hkhigh
      (DCheck.R2.code_high _ (DCheck.S1.col_lt k) cf.r)
    intro t ht
    exact (DCheck.R2.col_code _ (DCheck.S1.col_lt k) cf.r t ht).symm
  obtain ⟨g, hginj, hcan⟩ := DCheck.R2.canon_rename cf.r (DCheck.col k) (DCheck.S1.col_lt k)
  have hbij : Function.Bijective g := Finite.injective_iff_bijective.1 hginj
  rw [hkcode] at hk ⊢
  rw [hcan]
  have hp : DCheck.R2.code (fun t => (g ⟨DCheck.col k t % 4, Nat.mod_lt _ (by decide)⟩).val) cf.r =
      permCode g cf.r (DCheck.R2.code (DCheck.col k) cf.r) := by
    apply DCheck.R2.code_ext _ _ cf.r
      (DCheck.R2.code_high _ (fun _ => Fin.isLt _) cf.r)
      (permCode_high g cf.r _)
    intro t ht
    rw [DCheck.R2.col_code _ (fun _ => Fin.isLt _) cf.r t ht, col_permCode g cf.r _ t ht]
    exact congrArg (fun z : Fin 4 => (g z).val) (Fin.ext (by
      dsimp only
      rw [DCheck.R2.col_code _ (DCheck.S1.col_lt k) cf.r t ht,
          Nat.mod_eq_of_lt (DCheck.S1.col_lt k t)]))
  rw [hp]
  exact GoodT_perm hr g hbij hk

theorem ringColourings_props (r : Nat) (hr : 2 ≤ r) (k : Nat) (hk : k ∈ DCheck.ringColourings r) :
    DCheck.col k 0 = 0 ∧
    (∀ j, 2 * r ≤ j → k.testBit j = false) ∧
    (∀ i, i < r → DCheck.col k i ≠ DCheck.col k ((i + 1) % r)) ∧
    DCheck.canon r k = k := by
  revert k hk
  unfold DCheck.ringColourings
  refine DCheck.S1.forIn_range_bind 1 r _ _ _
    (fun i (cur : Array (Nat × Nat)) =>
      ∀ ku ∈ cur,
        DCheck.col ku.1 0 = 0 ∧
        ku.2 ≤ 4 ∧
        1 ≤ ku.2 ∧
        (∀ j, 2 * i ≤ j → ku.1.testBit j = false) ∧
        (∀ t, t + 1 < i → DCheck.col ku.1 t ≠ DCheck.col ku.1 (t + 1)) ∧
        (i = r → DCheck.col ku.1 (r - 1) ≠ DCheck.col ku.1 0) ∧
        (DCheck.S1.cst ku.1 i).2 = (ku.2, ku.1) ∧
        (∀ c, c < 4 → (DCheck.S1.cst ku.1 i).1[c]! = if c < ku.2 then c else 4))
    (fun (res : Array Nat) =>
      ∀ k ∈ res,
        DCheck.col k 0 = 0 ∧
        (∀ j, 2 * r ≤ j → k.testBit j = false) ∧
        (∀ i, i < r → DCheck.col k i ≠ DCheck.col k ((i + 1) % r)) ∧
        DCheck.canon r k = k) ?_ ?_ ?_
  · intro ku hku
    simp only [List.mem_toArray, List.mem_singleton] at hku
    subst hku
    refine ⟨rfl, by omega, by omega, fun j _ => Nat.zero_testBit j,
      fun t ht => by omega, fun h => by omega, ?_, ?_⟩
    · rfl
    · intro c hc
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  · intro cur hcur k hk
    rw [show max 1 r = r by omega] at hcur
    obtain ⟨ku, hku, rfl⟩ := Array.mem_map.1 hk
    obtain ⟨hc0, _, _, hhigh, hstep, hwrap, hcst, _⟩ := hcur ku hku
    refine ⟨hc0, hhigh, ?_, ?_⟩
    · intro i hi
      by_cases hi1 : i + 1 < r
      · rw [Nat.mod_eq_of_lt hi1]; exact hstep i hi1
      · have hir : i = r - 1 := by omega
        subst hir
        rw [show (r - 1 + 1) % r = 0 by rw [show r - 1 + 1 = r by omega, Nat.mod_self]]
        exact hwrap rfl
    · rw [DCheck.S1.canon_eq, hcst]
  · intro i cur hi1 hir hcur
    refine DCheck.S1.forIn_array_bind cur #[] _ _
      (fun _ (nxt : Array (Nat × Nat)) =>
        ∀ ku' ∈ nxt,
          DCheck.col ku'.1 0 = 0 ∧
          ku'.2 ≤ 4 ∧
          1 ≤ ku'.2 ∧
          (∀ j, 2 * (i + 1) ≤ j → ku'.1.testBit j = false) ∧
          (∀ t, t + 1 < i + 1 → DCheck.col ku'.1 t ≠ DCheck.col ku'.1 (t + 1)) ∧
          (i + 1 = r → DCheck.col ku'.1 (r - 1) ≠ DCheck.col ku'.1 0) ∧
          (DCheck.S1.cst ku'.1 (i + 1)).2 = (ku'.2, ku'.1) ∧
          (∀ d, d < 4 → (DCheck.S1.cst ku'.1 (i + 1)).1[d]! = if d < ku'.2 then d else 4))
      _ (fun _ h => by simp at h) (fun _ hx => hx) ?_
    intro pre ku post acc hlist hacc
    have hku_mem : ku ∈ cur := by
      rw [← Array.mem_toList_iff, hlist]; simp
    obtain ⟨hc0, hu4, hu1, hhigh, hstep, _, hcst, hmp⟩ := hcur ku hku_mem
    rcases ku with ⟨k0, used⟩
    dsimp only at hc0 hu4 hu1 hhigh hstep hcst hmp ⊢
    refine DCheck.S1.forIn_range_bind 0 (min 4 (used + 1)) acc _ _
      (fun _ (nxt : Array (Nat × Nat)) =>
        ∀ ku' ∈ nxt,
          DCheck.col ku'.1 0 = 0 ∧
          ku'.2 ≤ 4 ∧
          1 ≤ ku'.2 ∧
          (∀ j, 2 * (i + 1) ≤ j → ku'.1.testBit j = false) ∧
          (∀ t, t + 1 < i + 1 → DCheck.col ku'.1 t ≠ DCheck.col ku'.1 (t + 1)) ∧
          (i + 1 = r → DCheck.col ku'.1 (r - 1) ≠ DCheck.col ku'.1 0) ∧
          (DCheck.S1.cst ku'.1 (i + 1)).2 = (ku'.2, ku'.1) ∧
          (∀ d, d < 4 → (DCheck.S1.cst ku'.1 (i + 1)).1[d]! = if d < ku'.2 then d else 4))
      _ hacc (fun _ hx => hx) ?_
    intro c nxt _ hc_lt hnxt
    split
    · rename_i hcond
      simp only [DCheck.S1.stepOK_yield]
      intro ku' hku'
      rcases Array.mem_push.1 hku' with hprev | rfl
      · exact hnxt ku' hprev
      · have hc4 : c < 4 := by omega
        dsimp only
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at hcond
        have hc0' : DCheck.col (k0 ||| (c <<< (2 * i))) 0 = 0 := by
          rw [DCheck.S1.col_or_low _ _ _ 0 (by omega), hc0]
        have hhigh' : ∀ j, 2 * (i + 1) ≤ j → (k0 ||| (c <<< (2 * i))).testBit j = false :=
          DCheck.S1.or_high k0 c i hc4 hhigh
        have htop : DCheck.col (k0 ||| (c <<< (2 * i))) i = c :=
          DCheck.S1.col_or_top k0 c i hc4 hhigh
        have hcst_eq : DCheck.S1.cst (k0 ||| (c <<< (2 * i))) i = DCheck.S1.cst k0 i := by
          have : ∀ s, s ≤ i → DCheck.S1.cst (k0 ||| (c <<< (2 * i))) s = DCheck.S1.cst k0 s := by
            intro s
            induction s with
            | zero => intro _; rfl
            | succ s ih =>
                intro hs
                simp only [DCheck.S1.cst, DCheck.S1.cstep, ih (by omega),
                  DCheck.S1.col_or_low k0 c i s (by omega)]
          exact this i (Nat.le_refl i)
        have hu4' : (if (c == used) = true then used + 1 else used) ≤ 4 := by
          by_cases hbe : (c == used) = true
          · have hce := Nat.eq_of_beq_eq_true hbe; rw [ite_eq_left hbe]; omega
          · rw [ite_eq_right hbe]; omega
        have hu1' : 1 ≤ (if (c == used) = true then used + 1 else used) := by
          by_cases hbe : (c == used) = true
          · rw [ite_eq_left hbe]; omega
          · rw [ite_eq_right hbe]; omega
        refine ⟨hc0', hu4', hu1', hhigh', ?_, ?_, ?_, ?_⟩
        · intro t ht
          by_cases hti : t + 1 < i
          · rw [DCheck.S1.col_or_low _ _ _ t (by omega),
                DCheck.S1.col_or_low _ _ _ (t + 1) (by omega)]
            exact hstep t hti
          · have hteq : t = i - 1 := by omega
            subst hteq
            rw [show i - 1 + 1 = i by omega, htop, DCheck.S1.col_or_low _ _ _ (i - 1) (by omega)]
            exact Ne.symm hcond.1
        · intro hir'
          have hri : r - 1 = i := by omega
          rw [hri, htop, hc0']
          rcases hcond.2 with hne | hne0
          · exact absurd hir' hne
          · rw [hc0] at hne0; exact hne0
        · simp only [DCheck.S1.cst, DCheck.S1.cstep, hcst_eq, htop, hmp c hc4, hcst]
          by_cases hcu : c = used
          · subst hcu; simp
          · have hclt : c < used := by omega
            simp [hclt, hcu, show c ≠ 4 by omega]
        · intro d hd
          have hsz_mp : (DCheck.S1.cst k0 i).1.size = 4 := (DCheck.S1.cinv k0 i).1
          simp only [DCheck.S1.cst, DCheck.S1.cstep, hcst_eq, htop, hmp c hc4, hcst]
          by_cases hcu : c = used
          · subst hcu
            simp only [lt_irrefl, ↓reduceIte, beq_self_eq_true]
            rw [DCheck.S1.get_set!, hsz_mp]
            by_cases hdu : d = c
            · subst hdu; simp [hd]
            · rw [ite_eq_right (fun h => hdu h.1.symm), hmp d hd]
              by_cases hdl : d < c
              · simp [hdl, show d < c + 1 by omega]
              · simp [hdl, show ¬ d < c + 1 by omega]
          · have hclt : c < used := by omega
            simp [hclt, hcu, show c ≠ 4 by omega, hmp d hd]
    · simpa using hnxt

/-! ## 3. Bitmasks (`repUnit`, `combMask`), Ternary Ring Bijection, `cm`/`prop`, & $S_3$ Swaps -/

theorem pow3_eq_pow (n : Nat) : pow3 n = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow3, ih, Nat.pow_succ, Nat.mul_comm]

theorem pow3_pos (n : Nat) : 0 < pow3 n := by
  rw [pow3_eq_pow]; exact Nat.pos_of_ne_zero (by positivity)

theorem or_shiftLeft_eq_add {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : k ≤ i
  · have ha_false : a.testBit i = false := DCheck.S1.testBit_ge_of_lt_pow ha hi
    rw [ha_false, Bool.false_or, decide_eq_true hi, Bool.true_and]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hi]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  · have hlt : i < k := by omega
    rw [decide_eq_false hi, Bool.false_and, Bool.or_false,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have heven : (b * 2 ^ (k - i)) % 2 = 0 := by
      have hk1 : k - i = (k - i - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_mod_left _ 2
    rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]

private def geomOr (P : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomOr P n ||| (1 <<< (n * P))

private theorem testBit_geomOr (P : Nat) (hP : 0 < P) :
    ∀ (n i : Nat), (geomOr P n).testBit i = decide (i / P < n ∧ i % P = 0)
  | 0, _ => by simp [geomOr]
  | n + 1, i => by
      rw [geomOr, Nat.testBit_or, testBit_geomOr P hP n i,
          Nat.one_shiftLeft, Nat.testBit_two_pow]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hlt, hmod⟩ | rfl)
        · exact ⟨by omega, hmod⟩
        · exact ⟨by rw [Nat.mul_div_cancel _ hP]; omega, Nat.mul_mod_left n P⟩
      · rintro ⟨hlt, hmod⟩
        by_cases hlt' : i / P < n
        · exact Or.inl ⟨hlt', hmod⟩
        · right
          have heq : i / P = n := by omega
          have hdm := Nat.div_add_mod i P
          rw [heq, hmod, Nat.add_zero, Nat.mul_comm] at hdm
          exact hdm

private theorem geomOr_lt (P : Nat) (hP : 0 < P) (n : Nat) : geomOr P n < 2 ^ (n * P) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_geomOr P hP n i, decide_eq_false_iff_not]
  rintro ⟨hlt, _⟩
  have hdiv : n ≤ i / P := (Nat.le_div_iff_mul_le hP).2 hi
  omega

private theorem geomOr_add (P : Nat) (hP : 0 < P) (a b : Nat) :
    (geomOr P a ||| (geomOr P b <<< (a * P))) = geomOr P (a + b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_geomOr P hP a i,
      testBit_geomOr P hP (a + b) i, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨hlt, hmod⟩ | ⟨hge, hb⟩)
    · exact ⟨by omega, hmod⟩
    · rw [testBit_geomOr P hP b, decide_eq_true_eq] at hb
      have hsub_div : (i - a * P) / P = i / P - a := by
        have h1 : i = (i - a * P) + a * P := by omega
        conv_rhs => rw [h1, Nat.add_mul_div_right _ _ hP, Nat.add_sub_cancel]
      have hsub_mod : (i - a * P) % P = i % P := by
        have h1 : i = (i - a * P) + a * P := by omega
        conv_rhs => rw [h1, Nat.add_mul_mod_self_right]
      exact ⟨by omega, by omega⟩
  · rintro ⟨hlt, hmod⟩
    by_cases ha : i / P < a
    · exact Or.inl ⟨ha, hmod⟩
    · right
      have hge_div : a ≤ i / P := by omega
      have hge : a * P ≤ i := (Nat.le_div_iff_mul_le hP).1 hge_div
      refine ⟨hge, ?_⟩
      rw [testBit_geomOr P hP b, decide_eq_true_eq]
      have hsub_div : (i - a * P) / P = i / P - a := by
        have h1 : i = (i - a * P) + a * P := by omega
        conv_rhs => rw [h1, Nat.add_mul_div_right _ _ hP, Nat.add_sub_cancel]
      have hsub_mod : (i - a * P) % P = i % P := by
        have h1 : i = (i - a * P) + a * P := by omega
        conv_rhs => rw [h1, Nat.add_mul_mod_self_right]
      exact ⟨by omega, by omega⟩

private theorem repUnitAux_eq_geomOr (P : Nat) (hP : 0 < P) :
    ∀ (fuel c k a : Nat), c < 2 ^ fuel →
      repUnitAux fuel c (geomOr P k) (k * P) (geomOr P a) (a * P) = geomOr P (a + c * k)
  | 0, c, k, a, hc => by
      have hc0 : c = 0 := by simp at hc; exact hc
      subst hc0; simp [repUnitAux]
  | fuel + 1, c, k, a, hc => by
      unfold repUnitAux
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hne : (c == 0) = false := beq_false_of_ne hc0
        rw [hne]
        dsimp only
        have hc2_lt : c / 2 < 2 ^ fuel := by
          rw [Nat.pow_succ] at hc; omega
        have hcur2 : (geomOr P k ||| (geomOr P k <<< (k * P))) = geomOr P ((2 * k)) := by
          rw [geomOr_add P hP k k, Nat.two_mul]
        have hspan2 : k * P * 2 = (2 * k) * P := by ring
        by_cases hodd : c % 2 = 1
        · have hbodd : (c % 2 == 1) = true := beq_iff_eq.2 hodd
          rw [hbodd]
          simp only [↓reduceIte]
          rw [geomOr_add P hP a k, show a * P + k * P = (a + k) * P by ring]
          by_cases hc2_0 : c / 2 = 0
          · have hbc2 : (c / 2 == 0) = true := beq_iff_eq.2 hc2_0
            rw [hbc2]
            have hceq : c = 1 := by omega
            subst hceq; simp
          · have hbc2 : (c / 2 == 0) = false := beq_false_of_ne hc2_0
            rw [hbc2, hcur2, hspan2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [repUnitAux_eq_geomOr P hP fuel (c / 2) (2 * k) (a + k) hc2_lt]
            congr 1
            have hdm : 2 * (c / 2) + 1 = c := by have := Nat.div_add_mod c 2; omega
            calc (a + k) + (c / 2) * (2 * k)
                = a + (2 * (c / 2) + 1) * k := by ring
              _ = a + c * k := by rw [hdm]
        · have hbeven : (c % 2 == 1) = false := by
            apply beq_false_of_ne; omega
          rw [hbeven]
          have hc2_0 : c / 2 ≠ 0 := by omega
          have hbc2 : (c / 2 == 0) = false := beq_false_of_ne hc2_0
          rw [hbc2, hcur2, hspan2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [repUnitAux_eq_geomOr P hP fuel (c / 2) (2 * k) a hc2_lt]
          congr 1
          have hdm : 2 * (c / 2) = c := by have := Nat.div_add_mod c 2; omega
          calc a + (c / 2) * (2 * k)
              = a + (2 * (c / 2)) * k := by ring
            _ = a + c * k := by rw [hdm]

theorem repUnit_eq_geomOr (P count : Nat) (hP : 0 < P) (hcnt : count < 2 ^ 64) :
    repUnit P count = geomOr P count := by
  unfold repUnit
  by_cases h0 : count = 0
  · subst h0; rfl
  · rw [beq_false_of_ne h0]
    conv_lhs =>
      rw [show repUnitAux 64 count 1 P 0 0 =
        repUnitAux 64 count (geomOr P 1) (1 * P) (geomOr P 0) (0 * P) by simp [geomOr]]
    rw [repUnitAux_eq_geomOr P hP 64 count 1 0 hcnt]
    simp

private def combOr (P w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => combOr P w n ||| (((1 <<< w) - 1) <<< (n * P))

private theorem testBit_combOr (P w : Nat) (hP : 0 < P) (hwP : w ≤ P) :
    ∀ (n i : Nat), (combOr P w n).testBit i = decide (i / P < n ∧ i % P < w)
  | 0, _ => by simp [combOr]
  | n + 1, i => by
      rw [combOr, Nat.testBit_or, testBit_combOr P w hP hwP n i,
          Nat.testBit_shiftLeft, Nat.shiftLeft_eq 1 w, Nat.one_mul,
          Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hlt, hmod⟩ | ⟨hge, hsub⟩)
        · exact ⟨by omega, hmod⟩
        · have hdiv_eq : i / P = n := by
            apply Nat.le_antisymm
            · have hsp : (n + 1) * P = n * P + P := Nat.succ_mul n P
              have : i < (n + 1) * P := by omega
              exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this) |> Nat.lt_succ_iff.1
            · exact (Nat.le_div_iff_mul_le hP).2 hge
          have hdm := Nat.div_add_mod i P
          rw [hdiv_eq, Nat.mul_comm P n] at hdm
          exact ⟨by omega, by omega⟩
      · rintro ⟨hlt, hmod⟩
        by_cases hn : i / P < n
        · exact Or.inl ⟨hn, hmod⟩
        · right
          have hdiv_eq : i / P = n := by omega
          have hdm := Nat.div_add_mod i P
          rw [hdiv_eq, Nat.mul_comm P n] at hdm
          exact ⟨by omega, by omega⟩

private theorem combOr_lt (P w : Nat) (hP : 0 < P) (hwP : w ≤ P) (n : Nat) :
    combOr P w n < 2 ^ (n * P) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_combOr P w hP hwP n i, decide_eq_false_iff_not]
  rintro ⟨hlt, _⟩
  have hdiv : n ≤ i / P := (Nat.le_div_iff_mul_le hP).2 hi
  omega

private theorem geomOr_mul_mask_eq_combOr (P w : Nat) (hP : 0 < P) (hwP : w ≤ P) :
    ∀ n, geomOr P n * ((1 <<< w) - 1) = combOr P w n
  | 0 => by simp [geomOr, combOr]
  | n + 1 => by
      have hg : geomOr P (n + 1) = geomOr P n + 2 ^ (n * P) := by
        rw [geomOr, or_shiftLeft_eq_add (geomOr_lt P hP n), Nat.one_mul]
      have hc : combOr P w (n + 1) = combOr P w n + ((1 <<< w) - 1) * 2 ^ (n * P) := by
        rw [combOr, or_shiftLeft_eq_add (combOr_lt P w hP hwP n)]
      rw [hg, Nat.add_mul, geomOr_mul_mask_eq_combOr P w hP hwP n, hc, Nat.mul_comm (2 ^ (n * P))]

theorem testBit_combMask (P w count : Nat) (hP : 0 < P) (hwP : w ≤ P)
    (hcnt : count < 2 ^ 64) (i : Nat) :
    (combMask P w count).testBit i = decide (i / P < count ∧ i % P < w) := by
  unfold combMask
  by_cases h0 : count = 0 ∨ w = 0
  · rcases h0 with rfl | rfl <;> simp
  · have h01 : count ≠ 0 := fun h => h0 (Or.inl h)
    have h02 : w ≠ 0 := fun h => h0 (Or.inr h)
    have hb : (count == 0 || w == 0) = false := by
      simp [beq_false_of_ne h01, beq_false_of_ne h02]
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [repUnit_eq_geomOr P count hP hcnt, geomOr_mul_mask_eq_combOr P w hP hwP count,
        testBit_combOr P w hP hwP count i]

/-! ### 3.2 Ternary Ring-Code Bijection (`stepAt`, `colOfIdx`, `codeOfIdx`, `idxOfCode`) -/

def stepAt (idx t : Nat) : Nat := ((idx / pow3 t) % 3) + 1

def colOfIdx (idx : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => colOfIdx idx v ^^^ stepAt idx v

def codeOfIdx (r idx : Nat) : Nat := DCheck.R2.code (colOfIdx idx) r

def idxOfCode (k : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => idxOfCode k d + ((DCheck.col k d ^^^ DCheck.col k (d + 1)) - 1) * pow3 d

theorem stepAt_pos (idx t : Nat) : 1 ≤ stepAt idx t := by
  unfold stepAt; omega

theorem stepAt_le_three (idx t : Nat) : stepAt idx t ≤ 3 := by
  unfold stepAt; omega

theorem colOfIdx_lt (idx : Nat) : ∀ v, colOfIdx idx v < 4
  | 0 => by simp [colOfIdx]
  | v + 1 => xor_lt_four (colOfIdx_lt idx v) (by have := stepAt_le_three idx v; omega)

theorem col_codeOfIdx (r idx v : Nat) (hv : v < r) :
    DCheck.col (codeOfIdx r idx) v = colOfIdx idx v :=
  DCheck.R2.col_code (colOfIdx idx) (colOfIdx_lt idx) r v hv

theorem codeOfIdx_high (r idx j : Nat) (hj : 2 * r ≤ j) :
    (codeOfIdx r idx).testBit j = false :=
  DCheck.R2.code_high (colOfIdx idx) (colOfIdx_lt idx) r j hj

theorem colOfIdx_step_ne (idx v : Nat) : colOfIdx idx v ≠ colOfIdx idx (v + 1) := by
  intro heq
  have h1 := stepAt_pos idx v
  have h2 := stepAt_le_three idx v
  have h3 := colOfIdx_lt idx v
  change colOfIdx idx v = colOfIdx idx v ^^^ stepAt idx v at heq
  generalize colOfIdx idx v = cv at h3 heq
  generalize stepAt idx v = sv at h1 h2 heq
  rcases (show cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with rfl | rfl | rfl <;>
  cases heq

theorem codeOfIdx_proper {r idx : Nat} (hr : 2 ≤ r) (hlast : colOfIdx idx (r - 1) ≠ 0) :
    ∀ i, i < r → DCheck.col (codeOfIdx r idx) i ≠ DCheck.col (codeOfIdx r idx) ((i + 1) % r) := by
  intro i hi
  rw [col_codeOfIdx r idx i hi, col_codeOfIdx r idx ((i + 1) % r) (Nat.mod_lt _ (by omega))]
  by_cases hi1 : i + 1 < r
  · rw [Nat.mod_eq_of_lt hi1]; exact colOfIdx_step_ne idx i
  · have hir : i = r - 1 := by omega
    subst hir
    rw [show (r - 1 + 1) % r = 0 by rw [show r - 1 + 1 = r by omega, Nat.mod_self]]
    exact hlast

theorem stepAt_mod_pow3 (idx t m : Nat) (htm : t < m) :
    stepAt (idx % pow3 m) t = stepAt idx t := by
  unfold stepAt
  have hm : pow3 m = pow3 t * (3 * pow3 (m - 1 - t)) := by
    rw [pow3_eq_pow, pow3_eq_pow, pow3_eq_pow]
    calc 3 ^ m = 3 ^ (t + (1 + (m - 1 - t))) := by congr 1; omega
      _ = 3 ^ t * (3 * 3 ^ (m - 1 - t)) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hdiv_mod : ((idx % pow3 m) / pow3 t) % 3 = (idx / pow3 t) % 3 := by
    have hdm := Nat.div_add_mod idx (pow3 m)
    have hsum : idx = idx % pow3 m + ((idx / pow3 m) * pow3 (m - 1 - t) * 3) * pow3 t := by
      have h1 : pow3 m * (idx / pow3 m) = ((idx / pow3 m) * pow3 (m - 1 - t) * 3) * pow3 t := by
        rw [hm]; ring
      linarith
    conv_rhs =>
      rw [hsum, Nat.add_mul_div_right _ _ (pow3_pos t), Nat.add_mul_mod_self_right]
  rw [hdiv_mod]

theorem colOfIdx_mod_pow3 (idx m : Nat) :
    ∀ v, v ≤ m → colOfIdx (idx % pow3 m) v = colOfIdx idx v
  | 0, _ => rfl
  | v + 1, hle => by
      simp only [colOfIdx, colOfIdx_mod_pow3 idx m v (by omega),
        stepAt_mod_pow3 idx v m (by omega)]

theorem idxOfCode_lt (k : Nat) :
    ∀ d, (∀ t, t < d → DCheck.col k t ≠ DCheck.col k (t + 1)) → idxOfCode k d < pow3 d
  | 0, _ => pow3_pos 0
  | d + 1, hne => by
      have ih := idxOfCode_lt k d (fun t ht => hne t (by omega))
      have hd_ne := hne d (Nat.lt_succ_self d)
      have hc1 := DCheck.S1.col_lt k d
      have hc2 := DCheck.S1.col_lt k (d + 1)
      set x := DCheck.col k d ^^^ DCheck.col k (d + 1)
      have hxor_lt : x - 1 < 3 := by
        have hxl : x < 4 := xor_lt_four hc1 hc2
        omega
      have hp3 : pow3 (d + 1) = 3 * pow3 d := rfl
      show idxOfCode k d + (x - 1) * pow3 d < pow3 (d + 1)
      rw [hp3]
      have hle2 : (x - 1) * pow3 d ≤ 2 * pow3 d :=
        Nat.mul_le_mul_right (pow3 d) (by omega)
      omega

theorem stepAt_idxOfCode (k : Nat) :
    ∀ d, (∀ t, t < d → DCheck.col k t ≠ DCheck.col k (t + 1)) →
      ∀ t, t < d → stepAt (idxOfCode k d) t = (DCheck.col k t ^^^ DCheck.col k (t + 1))
  | 0, _, _, ht => by omega
  | d + 1, hne, t, ht => by
      have ih_lt := idxOfCode_lt k d (fun s hs => hne s (by omega))
      have hd_ne := hne d (Nat.lt_succ_self d)
      have hc1 := DCheck.S1.col_lt k d
      have hc2 := DCheck.S1.col_lt k (d + 1)
      have hxor_pos : 1 ≤ DCheck.col k d ^^^ DCheck.col k (d + 1) := by
        rcases (show DCheck.col k d = 0 ∨ DCheck.col k d = 1 ∨ DCheck.col k d = 2 ∨ DCheck.col k d = 3 by omega)
          with a | a | a | a <;>
        rcases (show DCheck.col k (d + 1) = 0 ∨ DCheck.col k (d + 1) = 1 ∨
            DCheck.col k (d + 1) = 2 ∨ DCheck.col k (d + 1) = 3 by omega)
          with b | b | b | b <;>
        (try (exfalso; apply hd_ne; omega)) <;>
        (rw [a, b]; decide)
      have hxor_lt : (DCheck.col k d ^^^ DCheck.col k (d + 1)) - 1 < 3 := by
        have := xor_lt_four hc1 hc2; omega
      by_cases htd : t < d
      · have hmod : idxOfCode k (d + 1) % pow3 d = idxOfCode k d := by
          show (idxOfCode k d + ((DCheck.col k d ^^^ DCheck.col k (d + 1)) - 1) * pow3 d) % pow3 d =
            idxOfCode k d
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ih_lt]
        rw [← stepAt_mod_pow3 (idxOfCode k (d + 1)) t d htd, hmod]
        exact stepAt_idxOfCode k d (fun s hs => hne s (by omega)) t htd
      · have hteq : t = d := by omega
        subst hteq
        show (((idxOfCode k t + ((DCheck.col k t ^^^ DCheck.col k (t + 1)) - 1) * pow3 t) / pow3 t) % 3) + 1 =
          DCheck.col k t ^^^ DCheck.col k (t + 1)
        rw [Nat.add_mul_div_right _ _ (pow3_pos t), Nat.div_eq_of_lt ih_lt, Nat.zero_add,
            Nat.mod_eq_of_lt hxor_lt]
        omega

theorem colOfIdx_idxOfCode {r k : Nat} (hc0 : DCheck.col k 0 = 0)
    (hne : ∀ t, t + 1 < r → DCheck.col k t ≠ DCheck.col k (t + 1)) :
    ∀ v, v < r → colOfIdx (idxOfCode k (r - 1)) v = DCheck.col k v
  | 0, _ => hc0.symm
  | v + 1, hv => by
      rw [colOfIdx, colOfIdx_idxOfCode hc0 hne v (by omega),
          stepAt_idxOfCode k (r - 1) (fun t ht => hne t (by omega)) v (by omega)]
      have h1 := DCheck.S1.col_lt k v
      have h2 := DCheck.S1.col_lt k (v + 1)
      rcases (show DCheck.col k v = 0 ∨ DCheck.col k v = 1 ∨ DCheck.col k v = 2 ∨ DCheck.col k v = 3 by omega)
        with a | a | a | a <;>
      rcases (show DCheck.col k (v + 1) = 0 ∨ DCheck.col k (v + 1) = 1 ∨
          DCheck.col k (v + 1) = 2 ∨ DCheck.col k (v + 1) = 3 by omega)
        with b | b | b | b <;>
      (rw [a, b]; decide)

theorem codeOfIdx_idxOfCode {r k : Nat} (hc0 : DCheck.col k 0 = 0)
    (hhigh : ∀ j, 2 * r ≤ j → k.testBit j = false)
    (hne : ∀ t, t + 1 < r → DCheck.col k t ≠ DCheck.col k (t + 1)) :
    codeOfIdx r (idxOfCode k (r - 1)) = k := by
  apply DCheck.R2.code_ext _ _ r (codeOfIdx_high r _) hhigh
  intro v hv
  rw [col_codeOfIdx r _ v hv, colOfIdx_idxOfCode hc0 hne v hv]

theorem idxOfCode_codeOfIdx (r idx : Nat) (hr : 1 ≤ r) (hidx : idx < pow3 (r - 1)) :
    idxOfCode (codeOfIdx r idx) (r - 1) = idx := by
  suffices ∀ d, d ≤ r - 1 → idxOfCode (codeOfIdx r idx) d = idx % pow3 d by
    rw [this (r - 1) (Nat.le_refl _), Nat.mod_eq_of_lt hidx]
  intro d
  induction d with
  | zero =>
      intro _
      have hp0 : pow3 0 = 1 := rfl
      rw [idxOfCode, hp0, Nat.mod_one]
  | succ d ih =>
      intro hd
      rw [idxOfCode, ih (by omega), col_codeOfIdx r idx d (by omega),
          col_codeOfIdx r idx (d + 1) (by omega)]
      have hstep_xor : colOfIdx idx d ^^^ colOfIdx idx (d + 1) = stepAt idx d := by
        have hc := colOfIdx_lt idx d
        have hs1 := stepAt_pos idx d
        have hs3 := stepAt_le_three idx d
        change colOfIdx idx d ^^^ (colOfIdx idx d ^^^ stepAt idx d) = stepAt idx d
        generalize colOfIdx idx d = cd at hc ⊢
        generalize stepAt idx d = sd at hs1 hs3 ⊢
        rcases (show cd = 0 ∨ cd = 1 ∨ cd = 2 ∨ cd = 3 by omega) with rfl | rfl | rfl | rfl <;>
        rcases (show sd = 1 ∨ sd = 2 ∨ sd = 3 by omega) with rfl | rfl | rfl <;>
        rfl
      rw [hstep_xor]
      unfold stepAt
      have hp : pow3 (d + 1) = pow3 d * 3 := by
        rw [pow3_eq_pow, pow3_eq_pow, Nat.pow_succ]
      rw [Nat.add_sub_cancel, hp]
      have h1 := Nat.mod_mul_right_div_self idx (pow3 d) 3
      have h2 := Nat.div_add_mod (idx % (pow3 d * 3)) (pow3 d)
      have h3 : (idx % (pow3 d * 3)) % pow3 d = idx % pow3 d := Nat.mod_mul_right_mod idx (pow3 d) 3
      rw [h1, h3] at h2
      linarith

/-! ### 3.3 `buildColMasks` and `prop` Bitset Specification -/

private theorem buildColMasksAux_spec :
    ∀ (rem t : Nat) (cm : List (List Nat)),
      cm.length = t →
      1 ≤ t →
      (∀ v, v < t → (cm.reverse.getD v []).length = 4 ∧
        ∀ c, c < 4 → ∀ idx, ((cm.reverse.getD v []).getD c 0).testBit idx =
          decide (idx < pow3 (t - 1) ∧ colOfIdx idx v = c)) →
      let res := buildColMasksAux rem t (pow3 (t - 1)) cm
      res.length = t + rem ∧
      ∀ v, v < t + rem → (res.getD v []).length = 4 ∧
        ∀ c, c < 4 → ∀ idx, ((res.getD v []).getD c 0).testBit idx =
          decide (idx < pow3 (t + rem - 1) ∧ colOfIdx idx v = c)
  | 0, t, cm, hlen, _, hinv => by
      dsimp only [buildColMasksAux]
      exact ⟨by rw [List.length_reverse, hlen, Nat.add_zero],
             fun v hv => hinv v (by omega)⟩
  | rem + 1, t, cm, hlen, ht1, hinv => by
      set w := pow3 (t - 1)
      have hw_pos : 0 < w := pow3_pos (t - 1)
      have hne_cm : cm ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      have hprev_eq : cm.headD [1, 0, 0, 0] = cm.reverse.getD (t - 1) [] := by
        rcases cm with _ | ⟨hd, tl⟩
        · exact absurd rfl hne_cm
        · simp only [List.headD_cons, List.reverse_cons]
          have htl_len : tl.reverse.length = t - 1 := by
            simp only [List.length_cons] at hlen; rw [List.length_reverse]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp [htl_len]
      let prev := cm.headD [1, 0, 0, 0]
      let newT := [0, 1, 2, 3].map fun targetC =>
        [1, 2, 3].foldl (fun acc s =>
          let src := prev.getD (targetC ^^^ s) 0
          acc ||| (src <<< ((s - 1) * w))) 0
      let cm' := cm.map fun row =>
        row.map fun mm => mm ||| (mm <<< w) ||| (mm <<< (2 * w))
      have hlen' : (newT :: cm').length = t + 1 := by simp [cm', hlen]
      have hrev' : (newT :: cm').reverse = cm'.reverse ++ [newT] := List.reverse_cons
      have hw3 : 3 * w = pow3 t := by
        rw [pow3_eq_pow, show w = pow3 (t - 1) from rfl, pow3_eq_pow]
        calc 3 * 3 ^ (t - 1) = 3 ^ (1 + (t - 1)) := by rw [Nat.pow_add, Nat.pow_one]
          _ = 3 ^ t := by congr 1; omega
      have hinv' : ∀ v, v < t + 1 → ((newT :: cm').reverse.getD v []).length = 4 ∧
          ∀ c, c < 4 → ∀ idx, (((newT :: cm').reverse.getD v []).getD c 0).testBit idx =
            decide (idx < pow3 t ∧ colOfIdx idx v = c) := by
        intro v hv
        rw [hrev']
        have hcm'_len : cm'.reverse.length = t := by simp [cm', hlen]
        by_cases hvt : v < t
        · have hget_v : (cm'.reverse ++ [newT]).getD v [] =
              (cm.reverse.getD v []).map (fun mm => mm ||| (mm <<< w) ||| (mm <<< (2 * w))) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
            simp only [cm', ← List.map_reverse]
            rw [List.getElem?_map, List.getD_eq_getElem?_getD]
            cases cm.reverse[v]? <;> simp
          rw [hget_v]
          obtain ⟨hl4, hbit⟩ := hinv v hvt
          refine ⟨by rw [List.length_map, hl4], fun c hc idx => ?_⟩
          have hc_lt : c < (cm.reverse.getD v []).length := by omega
          have hget_c : ((cm.reverse.getD v []).map
              (fun mm => mm ||| (mm <<< w) ||| (mm <<< (2 * w)))).getD c 0 =
              (let mm := (cm.reverse.getD v []).getD c 0
               mm ||| (mm <<< w) ||| (mm <<< (2 * w))) := by
            set row := cm.reverse.getD v []
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hc_lt, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hc_lt]
            rfl
          rw [hget_c, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft,
              Nat.testBit_shiftLeft, hbit c hc idx, Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ((⟨hlt, hcol⟩ | ⟨hge1, h1⟩) | ⟨hge2, h2⟩)
            · exact ⟨by rw [← hw3]; omega, hcol⟩
            · rw [hbit c hc (idx - w), decide_eq_true_eq] at h1
              have hmod : (idx - w) % w = idx % w := by
                have heq : idx = (idx - w) + 1 * w := by omega
                conv_rhs => rw [heq, Nat.add_mul_mod_self_right]
              have hcol : colOfIdx idx v = c := by
                rw [← colOfIdx_mod_pow3 idx (t - 1) v (by omega)]
                change colOfIdx (idx % w) v = c
                rw [← hmod, colOfIdx_mod_pow3 (idx - w) (t - 1) v (by omega)]
                exact h1.2
              exact ⟨by rw [← hw3]; omega, hcol⟩
            · rw [hbit c hc (idx - 2 * w), decide_eq_true_eq] at h2
              have hmod : (idx - 2 * w) % w = idx % w := by
                have heq : idx = (idx - 2 * w) + 2 * w := by omega
                conv_rhs => rw [heq, Nat.add_mul_mod_self_right]
              have hcol : colOfIdx idx v = c := by
                rw [← colOfIdx_mod_pow3 idx (t - 1) v (by omega)]
                change colOfIdx (idx % w) v = c
                rw [← hmod, colOfIdx_mod_pow3 (idx - 2 * w) (t - 1) v (by omega)]
                exact h2.2
              exact ⟨by rw [← hw3]; omega, hcol⟩
          · rintro ⟨hlt3, hcol⟩
            rw [← hw3] at hlt3
            have hmod_lt : idx % w < w := Nat.mod_lt _ hw_pos
            by_cases h0 : idx < w
            · exact Or.inl (Or.inl ⟨h0, hcol⟩)
            · by_cases h1 : idx < 2 * w
              · left; right
                refine ⟨by omega, ?_⟩
                rw [hbit c hc (idx - w), decide_eq_true_eq]
                have hsub_eq : idx - w = idx % w := by
                  have hdiv : idx / w = 1 := by
                    apply Nat.le_antisymm
                    · exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
                    · exact (Nat.le_div_iff_mul_le hw_pos).2 (by omega)
                  have hdm := Nat.div_add_mod idx w
                  rw [hdiv] at hdm; omega
                rw [hsub_eq]
                exact ⟨hmod_lt, by rw [colOfIdx_mod_pow3 idx (t - 1) v (by omega)]; exact hcol⟩
              · right
                refine ⟨by omega, ?_⟩
                rw [hbit c hc (idx - 2 * w), decide_eq_true_eq]
                have hsub_eq : idx - 2 * w = idx % w := by
                  have hdiv : idx / w = 2 := by
                    apply Nat.le_antisymm
                    · exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
                    · exact (Nat.le_div_iff_mul_le hw_pos).2 (by omega)
                  have hdm := Nat.div_add_mod idx w
                  rw [hdiv] at hdm; omega
                rw [hsub_eq]
                exact ⟨hmod_lt, by rw [colOfIdx_mod_pow3 idx (t - 1) v (by omega)]; exact hcol⟩
        · have hveq : v = t := by omega
          rw [hveq]
          have hget_t : (cm'.reverse ++ [newT]).getD t [] = newT := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
            simp [hcm'_len]
          rw [hget_t]
          obtain ⟨_, hprev_bit⟩ := hinv (t - 1) (by omega)
          refine ⟨by simp [newT], fun c hc idx => ?_⟩
          have hnewT_c : newT.getD c 0 =
              (((prev.getD (c ^^^ 1) 0 <<< 0) |||
                (prev.getD (c ^^^ 2) 0 <<< w)) |||
                (prev.getD (c ^^^ 3) 0 <<< (2 * w))) := by
            rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp [newT]
          rw [hnewT_c]
          simp only [prev, hprev_eq, Nat.shiftLeft_zero, Nat.testBit_or, Nat.testBit_shiftLeft]
          rw [hprev_bit (c ^^^ 1) (xor_lt_four hc (by decide)) idx,
              Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          have ht_step : colOfIdx idx t = colOfIdx idx (t - 1) ^^^ stepAt idx (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega]
            rfl
          constructor
          · rintro ((⟨hlt, hc1⟩ | ⟨hge1, h1⟩) | ⟨hge2, h2⟩)
            · have hs1 : stepAt idx (t - 1) = 1 := by
                unfold stepAt; change (idx / w) % 3 + 1 = 1
                rw [Nat.div_eq_of_lt hlt]
              refine ⟨by rw [← hw3]; omega, ?_⟩
              rw [ht_step, hc1, hs1]
              rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
            · rw [hprev_bit (c ^^^ 2) (xor_lt_four hc (by decide)) (idx - w),
                  decide_eq_true_eq] at h1
              have hlt2 : idx < 2 * w := by omega
              have hdiv1 : idx / w = 1 := by
                apply Nat.le_antisymm
                · exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
                · exact (Nat.le_div_iff_mul_le hw_pos).2 (by omega)
              have hsub_mod : idx - w = idx % w := by
                have hdm := Nat.div_add_mod idx w; rw [hdiv1] at hdm; omega
              have hs2 : stepAt idx (t - 1) = 2 := by
                unfold stepAt; change (idx / w) % 3 + 1 = 2; rw [hdiv1]
              have hc_prev : colOfIdx idx (t - 1) = c ^^^ 2 := by
                rw [← colOfIdx_mod_pow3 idx (t - 1) (t - 1) (Nat.le_refl _)]
                change colOfIdx (idx % w) (t - 1) = c ^^^ 2
                rw [← hsub_mod]; exact h1.2
              refine ⟨by rw [← hw3]; omega, ?_⟩
              rw [ht_step, hc_prev, hs2]
              rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
            · rw [hprev_bit (c ^^^ 3) (xor_lt_four hc (by decide)) (idx - 2 * w),
                  decide_eq_true_eq] at h2
              have hlt3 : idx < 3 * w := by omega
              have hdiv2 : idx / w = 2 := by
                apply Nat.le_antisymm
                · exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
                · exact (Nat.le_div_iff_mul_le hw_pos).2 hge2
              have hsub_mod : idx - 2 * w = idx % w := by
                have hdm := Nat.div_add_mod idx w; rw [hdiv2] at hdm; omega
              have hs3 : stepAt idx (t - 1) = 3 := by
                unfold stepAt; change (idx / w) % 3 + 1 = 3; rw [hdiv2]
              have hc_prev : colOfIdx idx (t - 1) = c ^^^ 3 := by
                rw [← colOfIdx_mod_pow3 idx (t - 1) (t - 1) (Nat.le_refl _)]
                change colOfIdx (idx % w) (t - 1) = c ^^^ 3
                rw [← hsub_mod]; exact h2.2
              refine ⟨by rw [← hw3]; omega, ?_⟩
              rw [ht_step, hc_prev, hs3]
              rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
          · rintro ⟨hlt3, hcol⟩
            rw [← hw3] at hlt3
            have hxor_inv : ∀ s, s ≤ 3 → colOfIdx idx (t - 1) ^^^ s = c →
                colOfIdx idx (t - 1) = c ^^^ s := by
              intro s hs3 heq
              have hprev4 := colOfIdx_lt idx (t - 1)
              rcases (show colOfIdx idx (t - 1) = 0 ∨ colOfIdx idx (t - 1) = 1 ∨
                  colOfIdx idx (t - 1) = 2 ∨ colOfIdx idx (t - 1) = 3 by omega)
                with a | a | a | a <;>
              rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with b | b | b | b <;>
              rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with d0 | d0 | d0 | d0 <;>
              (rw [a, b, d0] at heq ⊢; try cases heq; try rfl)
            by_cases h0 : idx < w
            · left; left
              have hs1 : stepAt idx (t - 1) = 1 := by
                unfold stepAt; change (idx / w) % 3 + 1 = 1; rw [Nat.div_eq_of_lt h0]
              rw [ht_step, hs1] at hcol
              exact ⟨h0, hxor_inv 1 (by decide) hcol⟩
            · by_cases h1 : idx < 2 * w
              · left; right
                have hdiv1 : idx / w = 1 := by
                  apply Nat.le_antisymm
                  · exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
                  · exact (Nat.le_div_iff_mul_le hw_pos).2 (by omega)
                have hsub_eq : idx - w = idx % w := by
                  have hdm := Nat.div_add_mod idx w; rw [hdiv1] at hdm; omega
                have hs2 : stepAt idx (t - 1) = 2 := by
                  unfold stepAt; change (idx / w) % 3 + 1 = 2; rw [hdiv1]
                rw [ht_step, hs2] at hcol
                refine ⟨by omega, ?_⟩
                rw [hprev_bit (c ^^^ 2) (xor_lt_four hc (by decide)) (idx - w),
                    decide_eq_true_eq, hsub_eq]
                exact ⟨Nat.mod_lt _ hw_pos, by
                  rw [colOfIdx_mod_pow3 idx (t - 1) (t - 1) (Nat.le_refl _)]
                  exact hxor_inv 2 (by decide) hcol⟩
              · right
                have hdiv2 : idx / w = 2 := by
                  apply Nat.le_antisymm
                  · exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
                  · exact (Nat.le_div_iff_mul_le hw_pos).2 (by omega)
                have hsub_eq : idx - 2 * w = idx % w := by
                  have hdm := Nat.div_add_mod idx w; rw [hdiv2] at hdm; omega
                have hs3 : stepAt idx (t - 1) = 3 := by
                  unfold stepAt; change (idx / w) % 3 + 1 = 3; rw [hdiv2]
                rw [ht_step, hs3] at hcol
                refine ⟨by omega, ?_⟩
                rw [hprev_bit (c ^^^ 3) (xor_lt_four hc (by decide)) (idx - 2 * w),
                    decide_eq_true_eq, hsub_eq]
                exact ⟨Nat.mod_lt _ hw_pos, by
                  rw [colOfIdx_mod_pow3 idx (t - 1) (t - 1) (Nat.le_refl _)]
                  exact hxor_inv 3 (by decide) hcol⟩
      have hrec := buildColMasksAux_spec rem (t + 1) (newT :: cm') hlen' (by omega) hinv'
      dsimp only at hrec
      have heq_tot : t + 1 + rem = t + (rem + 1) := by omega
      have ht1_sub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
      rw [ht1_sub, ← hw3, heq_tot] at hrec
      unfold buildColMasksAux
      change let res := buildColMasksAux rem (t + 1) (w * 3) (newT :: cm'); _
      rw [show w * 3 = 3 * w by ring]
      exact hrec

theorem buildColMasks_spec (r : Nat) (hr : 1 ≤ r) :
    (buildColMasks r).length = r ∧
    ∀ v, v < r → ((buildColMasks r).getD v []).length = 4 ∧
      ∀ c, c < 4 → ∀ idx, (((buildColMasks r).getD v []).getD c 0).testBit idx =
        decide (idx < pow3 (r - 1) ∧ colOfIdx idx v = c) := by
  unfold buildColMasks
  have hbase : ∀ v, v < 1 → (([[1, 0, 0, 0]] : List (List Nat)).reverse.getD v []).length = 4 ∧
      ∀ c, c < 4 → ∀ idx, ((([[1, 0, 0, 0]] : List (List Nat)).reverse.getD v []).getD c 0).testBit idx =
        decide (idx < pow3 0 ∧ colOfIdx idx v = c) := by
    intro v hv
    have hv0 : v = 0 := by omega
    subst hv0
    refine ⟨rfl, fun c hc idx => ?_⟩
    have hp0 : pow3 0 = 1 := rfl
    rw [hp0]
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
    · simp only [List.reverse_singleton, List.getD_cons_zero, colOfIdx]
      by_cases hi : idx = 0
      · subst hi; rfl
      · have hgt : 1 ≤ idx := by omega
        rw [DCheck.S1.testBit_ge_of_lt_pow (s := 1) (m := 1) (by decide) hgt]
        simp [show ¬ idx < 1 by omega]
    · simp [colOfIdx]
    · simp [colOfIdx]
    · simp [colOfIdx]
  have h := buildColMasksAux_spec (r - 1) 1 [[1, 0, 0, 0]] rfl (Nat.le_refl 1) hbase
  dsimp only at h
  have hr_eq : 1 + (r - 1) = r := by omega
  rw [hr_eq] at h
  exact h

theorem testBit_ringCtx_cm (r v c idx : Nat) (hr : 1 ≤ r) (hv : v < r) (hc : c < 4) :
    (((buildRingCtx r).cm.getD v []).getD c 0).testBit idx =
      decide (idx < pow3 (r - 1) ∧ colOfIdx idx v = c) := by
  have hcm : (buildRingCtx r).cm = buildColMasks r := rfl
  rw [hcm]
  exact ((buildColMasks_spec r hr).2 v hv).2 c hc idx

theorem testBit_ringCtx_prop (r idx : Nat) (hr : 1 ≤ r) :
    (buildRingCtx r).prop.testBit idx =
      decide (idx < pow3 (r - 1) ∧ colOfIdx idx (r - 1) ≠ 0) := by
  have hprop : (buildRingCtx r).prop =
      (((buildColMasks r).getD (r - 1) [0, 0, 0, 0]).getD 1 0 |||
       ((buildColMasks r).getD (r - 1) [0, 0, 0, 0]).getD 2 0 |||
       ((buildColMasks r).getD (r - 1) [0, 0, 0, 0]).getD 3 0) := rfl
  have hgetD_eq : (buildColMasks r).getD (r - 1) [0, 0, 0, 0] =
      (buildColMasks r).getD (r - 1) [] := by
    have hlen := (buildColMasks_spec r hr).1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
    rfl
  rw [hprop, hgetD_eq, Nat.testBit_or, Nat.testBit_or]
  have hspec := (buildColMasks_spec r hr).2 (r - 1) (by omega)
  rw [hspec.2 1 (by decide) idx, hspec.2 2 (by decide) idx, hspec.2 3 (by decide) idx,
      Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  have hlt4 := colOfIdx_lt idx (r - 1)
  omega

/-! ### 3.4 $S_3$ Ternary Digit Swaps (`combSwap213`, `combSwap321`) -/

def perm213 (c : Fin 4) : Fin 4 :=
  match c.val with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 3

def perm321 (c : Fin 4) : Fin 4 :=
  match c.val with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | _ => 1

theorem perm213_bijective : Function.Bijective perm213 := by
  refine Finite.injective_iff_bijective.1 ?_
  intro x y hxy
  rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
  rcases (show vx = 0 ∨ vx = 1 ∨ vx = 2 ∨ vx = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show vy = 0 ∨ vy = 1 ∨ vy = 2 ∨ vy = 3 by omega) with rfl | rfl | rfl | rfl <;>
  cases hxy <;> rfl

theorem perm321_bijective : Function.Bijective perm321 := by
  refine Finite.injective_iff_bijective.1 ?_
  intro x y hxy
  rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
  rcases (show vx = 0 ∨ vx = 1 ∨ vx = 2 ∨ vx = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show vy = 0 ∨ vy = 1 ∨ vy = 2 ∨ vy = 3 by omega) with rfl | rfl | rfl | rfl <;>
  cases hxy <;> rfl

/-- Swap ternary digit at position `pos` (`w = pow3 pos`) according to `(0 1)` (`s`: `1 ↔ 2`). -/
def swapDigit213 (w idx : Nat) : Nat :=
  let dig := (idx / w) % 3
  if dig == 0 then idx + w
  else if dig == 1 then idx - w
  else idx

/-- Swap ternary digit at position `pos` (`w = pow3 pos`) according to `(0 2)` (`s`: `1 ↔ 3`). -/
def swapDigit321 (w idx : Nat) : Nat :=
  let dig := (idx / w) % 3
  if dig == 0 then idx + 2 * w
  else if dig == 2 then idx - 2 * w
  else idx

def swapIdx213Aux : Nat → Nat → Nat → Nat
  | 0, _, idx => idx
  | i + 1, w, idx => swapDigit213 w (swapIdx213Aux i (3 * w) idx)

def swapIdx213 (d idx : Nat) : Nat := swapIdx213Aux d 1 idx

def swapIdx321Aux : Nat → Nat → Nat → Nat
  | 0, _, idx => idx
  | i + 1, w, idx => swapDigit321 w (swapIdx321Aux i (3 * w) idx)

def swapIdx321 (d idx : Nat) : Nat := swapIdx321Aux d 1 idx

private theorem swapDigit213_props {w m idx : Nat} (hw : 0 < w) (_hm : 0 < m)
    (hidx : idx < 3 * w * m) :
    swapDigit213 w idx < 3 * w * m ∧
    swapDigit213 w (swapDigit213 w idx) = idx ∧
    (swapDigit213 w idx) % w = idx % w ∧
    (swapDigit213 w idx) / (3 * w) = idx / (3 * w) ∧
    ((swapDigit213 w idx) / w) % 3 =
      (if (idx / w) % 3 = 0 then 1 else if (idx / w) % 3 = 1 then 0 else 2) := by
  unfold swapDigit213
  dsimp only
  have hq : idx = (idx / (3 * w)) * (3 * w) + ((idx / w) % 3) * w + idx % w := by
    have h1 := Nat.div_add_mod idx w
    have h2 := Nat.div_add_mod (idx / w) 3
    calc idx = w * (3 * (idx / w / 3) + (idx / w) % 3) + idx % w := by rw [h2]; exact h1.symm
      _ = (idx / (3 * w)) * (3 * w) + ((idx / w) % 3) * w + idx % w := by
          rw [Nat.div_div_eq_div_mul, show 3 * w = w * 3 by ring]; ring
  have hmod_lt : idx % w < w := Nat.mod_lt _ hw
  have hq_lt : idx / (3 * w) < m :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by linarith)
  have hdig3 : (idx / w) % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases (show (idx / w) % 3 = 0 ∨ (idx / w) % 3 = 1 ∨ (idx / w) % 3 = 2 by omega)
    with hd | hd | hd
  · have hb0 : ((idx / w) % 3 == 0) = true := beq_iff_eq.2 hd
    simp only [hb0, ↓reduceIte]
    have hdiv_add : (idx + w) / w = idx / w + 1 := Nat.add_div_right idx hw
    have hmod1 : ((idx + w) / w) % 3 = 1 := by rw [hdiv_add, Nat.add_mod, hd]
    have hb0' : (((idx + w) / w) % 3 == 0) = false := by rw [hmod1]; rfl
    have hb1' : (((idx + w) / w) % 3 == 1) = true := by rw [hmod1]; rfl
    simp only [hb0', hb1', Bool.false_eq_true, ↓reduceIte]
    rw [hd, Nat.zero_mul, Nat.add_zero] at hq
    have hlt_new : idx + w < 3 * w * m := by
      have hle_m : (idx / (3 * w)) * (3 * w) + 3 * w ≤ m * (3 * w) := by
        calc (idx / (3 * w)) * (3 * w) + 3 * w = (idx / (3 * w) + 1) * (3 * w) := by ring
          _ ≤ m * (3 * w) := Nat.mul_le_mul_right _ hq_lt
      linarith
    have hdiv3_new : (idx + w) / (3 * w) = idx / (3 * w) := by
      have hsum : idx + w = (w + idx % w) + (idx / (3 * w)) * (3 * w) := by omega
      rw [hsum, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact ⟨hlt_new, Nat.add_sub_cancel idx w, Nat.add_mod_right idx w, hdiv3_new, by simp [hd, hmod1]⟩
  · have hb0 : ((idx / w) % 3 == 0) = false := by rw [hd]; rfl
    have hb1 : ((idx / w) % 3 == 1) = true := beq_iff_eq.2 hd
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
    rw [hd, Nat.one_mul] at hq
    have hge_w : w ≤ idx := by omega
    have hdiv_sub : (idx - w) / w = idx / w - 1 := by
      have heq : idx = (idx - w) + w := by omega
      conv_rhs => rw [heq, Nat.add_div_right _ hw, Nat.add_sub_cancel]
    have hmod0 : ((idx - w) / w) % 3 = 0 := by
      have h2 := Nat.div_add_mod (idx / w) 3
      rw [hd] at h2
      have heq : idx / w - 1 = 3 * (idx / w / 3) := by omega
      rw [hdiv_sub, heq, Nat.mul_mod_right]
    have hb0' : (((idx - w) / w) % 3 == 0) = true := by rw [hmod0]; rfl
    simp only [hb0', ↓reduceIte]
    have hmod_sub : (idx - w) % w = idx % w := by
      have heq : idx = (idx - w) + w := by omega
      conv_rhs => rw [heq, Nat.add_mod_right]
    have hdiv3_sub : (idx - w) / (3 * w) = idx / (3 * w) := by
      have hsum : idx - w = idx % w + (idx / (3 * w)) * (3 * w) := by omega
      rw [hsum, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact ⟨by omega, by omega, hmod_sub, hdiv3_sub, by simp [hd, hmod0]⟩
  · have hb0 : ((idx / w) % 3 == 0) = false := by rw [hd]; rfl
    have hb1 : ((idx / w) % 3 == 1) = false := by rw [hd]; rfl
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hidx, by simp, by simp, by simp, by simp [hd]⟩

private theorem swapDigit321_props {w m idx : Nat} (hw : 0 < w) (_hm : 0 < m)
    (hidx : idx < 3 * w * m) :
    swapDigit321 w idx < 3 * w * m ∧
    swapDigit321 w (swapDigit321 w idx) = idx ∧
    (swapDigit321 w idx) % w = idx % w ∧
    (swapDigit321 w idx) / (3 * w) = idx / (3 * w) ∧
    ((swapDigit321 w idx) / w) % 3 =
      (if (idx / w) % 3 = 0 then 2 else if (idx / w) % 3 = 2 then 0 else 1) := by
  unfold swapDigit321
  dsimp only
  have hq : idx = (idx / (3 * w)) * (3 * w) + ((idx / w) % 3) * w + idx % w := by
    have h1 := Nat.div_add_mod idx w
    have h2 := Nat.div_add_mod (idx / w) 3
    calc idx = w * (3 * (idx / w / 3) + (idx / w) % 3) + idx % w := by rw [h2]; exact h1.symm
      _ = (idx / (3 * w)) * (3 * w) + ((idx / w) % 3) * w + idx % w := by
          rw [Nat.div_div_eq_div_mul, show 3 * w = w * 3 by ring]; ring
  have hmod_lt : idx % w < w := Nat.mod_lt _ hw
  have hq_lt : idx / (3 * w) < m :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by linarith)
  have hdig3 : (idx / w) % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases (show (idx / w) % 3 = 0 ∨ (idx / w) % 3 = 1 ∨ (idx / w) % 3 = 2 by omega)
    with hd | hd | hd
  · have hb0 : ((idx / w) % 3 == 0) = true := beq_iff_eq.2 hd
    simp only [hb0, ↓reduceIte]
    have hdiv_add : (idx + 2 * w) / w = idx / w + 2 :=
      Nat.add_mul_div_right idx 2 hw
    have hmod2 : ((idx + 2 * w) / w) % 3 = 2 := by rw [hdiv_add, Nat.add_mod, hd]
    have hb0' : (((idx + 2 * w) / w) % 3 == 0) = false := by rw [hmod2]; rfl
    have hb2' : (((idx + 2 * w) / w) % 3 == 2) = true := by rw [hmod2]; rfl
    simp only [hb0', hb2', Bool.false_eq_true, ↓reduceIte]
    rw [hd, Nat.zero_mul, Nat.add_zero] at hq
    have hlt_new : idx + 2 * w < 3 * w * m := by
      have hle_m : (idx / (3 * w)) * (3 * w) + 3 * w ≤ m * (3 * w) := by
        calc (idx / (3 * w)) * (3 * w) + 3 * w = (idx / (3 * w) + 1) * (3 * w) := by ring
          _ ≤ m * (3 * w) := Nat.mul_le_mul_right _ hq_lt
      linarith
    have hdiv3_new : (idx + 2 * w) / (3 * w) = idx / (3 * w) := by
      have hsum : idx + 2 * w = (2 * w + idx % w) + (idx / (3 * w)) * (3 * w) := by omega
      rw [hsum, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact ⟨hlt_new, Nat.add_sub_cancel idx (2 * w), Nat.add_mul_mod_self_right idx 2 w,
           hdiv3_new, by simp [hd, hmod2]⟩
  · have hb0 : ((idx / w) % 3 == 0) = false := by rw [hd]; rfl
    have hb2 : ((idx / w) % 3 == 2) = false := by rw [hd]; rfl
    simp only [hb0, hb2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hidx, by simp, by simp, by simp, by simp [hd]⟩
  · have hb0 : ((idx / w) % 3 == 0) = false := by rw [hd]; rfl
    have hb2 : ((idx / w) % 3 == 2) = true := beq_iff_eq.2 hd
    simp only [hb0, hb2, Bool.false_eq_true, ↓reduceIte]
    rw [hd] at hq
    set prod := (idx / (3 * w)) * (3 * w)
    have hge_2w : 2 * w ≤ idx := by omega
    have hdiv_sub : (idx - 2 * w) / w = idx / w - 2 := by
      have heq : idx = (idx - 2 * w) + 2 * w := by omega
      conv_rhs => rw [heq, Nat.add_mul_div_right _ 2 hw, Nat.add_sub_cancel]
    have hmod0 : ((idx - 2 * w) / w) % 3 = 0 := by
      have h2 := Nat.div_add_mod (idx / w) 3
      rw [hd] at h2
      have heq : idx / w - 2 = 3 * (idx / w / 3) := by omega
      rw [hdiv_sub, heq, Nat.mul_mod_right]
    have hb0' : (((idx - 2 * w) / w) % 3 == 0) = true := by rw [hmod0]; rfl
    simp only [hb0', ↓reduceIte]
    have hmod_sub : (idx - 2 * w) % w = idx % w := by
      have heq : idx = (idx - 2 * w) + 2 * w := by omega
      conv_rhs => rw [heq, Nat.add_mul_mod_self_right]
    have hdiv3_sub : (idx - 2 * w) / (3 * w) = idx / (3 * w) := by
      have hsum : idx - 2 * w = idx % w + (idx / (3 * w)) * (3 * w) := by omega
      rw [hsum, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact ⟨by omega, by omega, hmod_sub, hdiv3_sub, by simp [hd, hmod0]⟩

private theorem idx_decomp_3w (w idx : Nat) :
    idx = (idx / (3 * w)) * (3 * w) + ((idx / w) % 3) * w + idx % w := by
  have h1 := Nat.div_add_mod idx w
  have h2 := Nat.div_add_mod (idx / w) 3
  calc idx = w * (3 * (idx / w / 3) + (idx / w) % 3) + idx % w := by rw [h2]; exact h1.symm
    _ = (idx / (3 * w)) * (3 * w) + ((idx / w) % 3) * w + idx % w := by
        rw [Nat.div_div_eq_div_mul, show 3 * w = w * 3 by ring]; ring

private theorem mod_three_mul (w idx : Nat) :
    idx % (3 * w) = ((idx / w) % 3) * w + idx % w := by
  have hq := idx_decomp_3w w idx
  have h3 := Nat.div_add_mod idx (3 * w)
  linarith

private theorem combSwap213One_testBit (w m X idx : Nat) (hw : 0 < w) (_hm : 0 < m)
    (hm64 : m < 2 ^ 64) (hidx : idx < 3 * w * m) :
    let c0 := combMask (3 * w) w m
    let c2 := (c0 <<< w) <<< w
    (((X &&& c0) <<< w) ||| ((X >>> w) &&& c0) ||| (X &&& c2)).testBit idx =
      X.testBit (swapDigit213 w idx) := by
  intro c0 c2
  have hc0 : ∀ j, c0.testBit j = decide (j / (3 * w) < m ∧ j % (3 * w) < w) :=
    testBit_combMask (3 * w) w m (by positivity) (by omega) hm64
  have hq := idx_decomp_3w w idx
  have hmod3w := mod_three_mul w idx
  have hrem_lt : idx % w < w := Nat.mod_lt _ hw
  have hq_lt : idx / (3 * w) < m :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by linarith)
  have hdig3 : (idx / w) % 3 < 3 := Nat.mod_lt _ (by decide)
  dsimp only [c2]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  unfold swapDigit213
  dsimp only
  rcases (show (idx / w) % 3 = 0 ∨ (idx / w) % 3 = 1 ∨ (idx / w) % 3 = 2 by omega)
    with hd | hd | hd
  · have hb0 : ((idx / w) % 3 == 0) = true := beq_iff_eq.2 hd
    simp only [hb0, ↓reduceIte]
    rw [hd, Nat.zero_mul, Nat.add_zero] at hq
    have hm_idx : idx % (3 * w) < w := by rw [hmod3w, hd]; omega
    have hmid : c0.testBit idx = true := by rw [hc0 idx, decide_eq_true ⟨hq_lt, hm_idx⟩]
    cases hq0 : idx / (3 * w) with
    | zero =>
        rw [hq0, Nat.zero_mul, Nat.zero_add] at hq
        simp [hmid, show ¬ idx ≥ w by omega, Nat.add_comm w idx]
    | succ q' =>
        rw [hq0] at hq
        have h3w_succ : (q' + 1) * (3 * w) = q' * (3 * w) + 3 * w := Nat.succ_mul q' (3 * w)
        have hsub1 : idx - w = (2 * w + idx % w) + q' * (3 * w) := by omega
        have hsub2 : idx - w - w = (w + idx % w) + q' * (3 * w) := by omega
        have hm1 : ¬ ((idx - w) % (3 * w) < w) := by
          rw [hsub1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hm2 : ¬ ((idx - w - w) % (3 * w) < w) := by
          rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        simp [hmid, show idx ≥ w by omega, show idx - w ≥ w by omega,
              hc0 (idx - w), hm1, hc0 (idx - w - w), hm2, Nat.add_comm w idx]
  · have hb0 : ((idx / w) % 3 == 0) = false := by rw [hd]; rfl
    have hb1 : ((idx / w) % 3 == 1) = true := beq_iff_eq.2 hd
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
    rw [hd, Nat.one_mul] at hq
    have hge_w : w ≤ idx := by omega
    have hm_idx : ¬ (idx % (3 * w) < w) := by rw [hmod3w, hd]; omega
    have hsub1 : idx - w = idx % w + (idx / (3 * w)) * (3 * w) := by omega
    have hsub_div : (idx - w) / (3 * w) < m := by
      rw [hsub1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      exact hq_lt
    have hsub_mod : (idx - w) % (3 * w) < w := by
      rw [hsub1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact hrem_lt
    cases hq0 : idx / (3 * w) with
    | zero =>
        rw [hq0, Nat.zero_mul, Nat.zero_add] at hq
        simp [hge_w, show ¬ idx - w ≥ w by omega,
              hc0 (idx - w), hsub_div, hsub_mod, hc0 idx, hm_idx]
    | succ q' =>
        rw [hq0] at hq
        have h3w_succ : (q' + 1) * (3 * w) = q' * (3 * w) + 3 * w := Nat.succ_mul q' (3 * w)
        have hsub2 : idx - w - w = (2 * w + idx % w) + q' * (3 * w) := by omega
        have hm2 : ¬ ((idx - w - w) % (3 * w) < w) := by
          rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        simp [hge_w, show idx - w ≥ w by omega,
              hc0 (idx - w), hsub_div, hsub_mod, hc0 idx, hm_idx,
              hc0 (idx - w - w), hm2]
  · have hb0 : ((idx / w) % 3 == 0) = false := by rw [hd]; rfl
    have hb1 : ((idx / w) % 3 == 1) = false := by rw [hd]; rfl
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
    rw [hd] at hq
    set prod := (idx / (3 * w)) * (3 * w)
    have hge_2w : 2 * w ≤ idx := by omega
    have hm_idx : ¬ (idx % (3 * w) < w) := by rw [hmod3w, hd]; omega
    have hsub1 : idx - w = (w + idx % w) + (idx / (3 * w)) * (3 * w) := by omega
    have hsub_mod : ¬ ((idx - w) % (3 * w) < w) := by
      rw [hsub1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hsub2 : idx - w - w = idx % w + (idx / (3 * w)) * (3 * w) := by omega
    have hsub2_div : (idx - w - w) / (3 * w) < m := by
      rw [hsub2, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      exact hq_lt
    have hsub2_mod : (idx - w - w) % (3 * w) < w := by
      rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact hrem_lt
    simp [show idx ≥ w by omega, show idx - w ≥ w by omega,
          hc0 (idx - w), hsub_mod, hc0 idx, hm_idx,
          hc0 (idx - w - w), hsub2_div, hsub2_mod]

private theorem combSwap321One_testBit (w m X idx : Nat) (hw : 0 < w) (_hm : 0 < m)
    (hm64 : m < 2 ^ 64) (hidx : idx < 3 * w * m) :
    let c0 := combMask (3 * w) w m
    let c1 := c0 <<< w
    (((X &&& c0) <<< (2 * w)) ||| (X &&& c1) ||| ((X >>> (2 * w)) &&& c0)).testBit idx =
      X.testBit (swapDigit321 w idx) := by
  intro c0 c1
  have hc0 : ∀ j, c0.testBit j = decide (j / (3 * w) < m ∧ j % (3 * w) < w) :=
    testBit_combMask (3 * w) w m (by positivity) (by omega) hm64
  have hq := idx_decomp_3w w idx
  have hmod3w := mod_three_mul w idx
  have hrem_lt : idx % w < w := Nat.mod_lt _ hw
  have hq_lt : idx / (3 * w) < m :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by linarith)
  have hdig3 : (idx / w) % 3 < 3 := Nat.mod_lt _ (by decide)
  dsimp only [c1]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  unfold swapDigit321
  dsimp only
  rcases (show (idx / w) % 3 = 0 ∨ (idx / w) % 3 = 1 ∨ (idx / w) % 3 = 2 by omega)
    with hd | hd | hd
  · have hb0 : ((idx / w) % 3 == 0) = true := beq_iff_eq.2 hd
    simp only [hb0, ↓reduceIte]
    rw [hd, Nat.zero_mul, Nat.add_zero] at hq
    have hm_idx : idx % (3 * w) < w := by rw [hmod3w, hd]; omega
    cases hq0 : idx / (3 * w) with
    | zero =>
        rw [hq0, Nat.zero_mul, Nat.zero_add] at hq
        simp [show ¬ idx ≥ 2 * w by omega, show ¬ idx ≥ w by omega,
              hc0 idx, hq_lt, hm_idx, Nat.add_comm (2 * w) idx]
    | succ q' =>
        rw [hq0] at hq
        have h3w_succ : (q' + 1) * (3 * w) = q' * (3 * w) + 3 * w := Nat.succ_mul q' (3 * w)
        have hsub1 : idx - w = (2 * w + idx % w) + q' * (3 * w) := by omega
        have hsub2 : idx - 2 * w = (w + idx % w) + q' * (3 * w) := by omega
        have hm1 : ¬ ((idx - w) % (3 * w) < w) := by
          rw [hsub1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hm2 : ¬ ((idx - 2 * w) % (3 * w) < w) := by
          rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        simp [show idx ≥ 2 * w by omega, show idx ≥ w by omega,
              hc0 (idx - 2 * w), hm2, hc0 (idx - w), hm1,
              hc0 idx, hq_lt, hm_idx, Nat.add_comm (2 * w) idx]
  · have hb0 : ((idx / w) % 3 == 0) = false := by rw [hd]; rfl
    have hb2 : ((idx / w) % 3 == 2) = false := by rw [hd]; rfl
    simp only [hb0, hb2, Bool.false_eq_true, ↓reduceIte]
    rw [hd, Nat.one_mul] at hq
    have hge_w : w ≤ idx := by omega
    have hm_idx : ¬ (idx % (3 * w) < w) := by rw [hmod3w, hd]; omega
    have hsub1 : idx - w = idx % w + (idx / (3 * w)) * (3 * w) := by omega
    have hsub_div : (idx - w) / (3 * w) < m := by
      rw [hsub1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      exact hq_lt
    have hsub_mod : (idx - w) % (3 * w) < w := by
      rw [hsub1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact hrem_lt
    cases hq0 : idx / (3 * w) with
    | zero =>
        rw [hq0, Nat.zero_mul, Nat.zero_add] at hq
        simp [show ¬ idx ≥ 2 * w by omega, hge_w,
              hc0 (idx - w), hsub_div, hsub_mod, hc0 idx, hm_idx]
    | succ q' =>
        rw [hq0] at hq
        have h3w_succ : (q' + 1) * (3 * w) = q' * (3 * w) + 3 * w := Nat.succ_mul q' (3 * w)
        have hsub2 : idx - 2 * w = (2 * w + idx % w) + q' * (3 * w) := by omega
        have hm2 : ¬ ((idx - 2 * w) % (3 * w) < w) := by
          rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        simp [show idx ≥ 2 * w by omega, hge_w,
              hc0 (idx - 2 * w), hm2,
              hc0 (idx - w), hsub_div, hsub_mod, hc0 idx, hm_idx]
  · have hb0 : ((idx / w) % 3 == 0) = false := by rw [hd]; rfl
    have hb2 : ((idx / w) % 3 == 2) = true := beq_iff_eq.2 hd
    simp only [hb0, hb2, Bool.false_eq_true, ↓reduceIte]
    rw [hd] at hq
    set prod := (idx / (3 * w)) * (3 * w)
    have hge_2w : 2 * w ≤ idx := by omega
    have hm_idx : ¬ (idx % (3 * w) < w) := by rw [hmod3w, hd]; omega
    have hsub1 : idx - w = (w + idx % w) + (idx / (3 * w)) * (3 * w) := by omega
    have hsub_mod : ¬ ((idx - w) % (3 * w) < w) := by
      rw [hsub1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hsub2 : idx - 2 * w = idx % w + (idx / (3 * w)) * (3 * w) := by omega
    have hsub2_div : (idx - 2 * w) / (3 * w) < m := by
      rw [hsub2, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      exact hq_lt
    have hsub2_mod : (idx - 2 * w) % (3 * w) < w := by
      rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact hrem_lt
    simp [hge_2w, show idx ≥ w by omega,
          hc0 (idx - 2 * w), hsub2_div, hsub2_mod,
          hc0 (idx - w), hsub_mod, hc0 idx, hm_idx]

private theorem combSwap213Aux_spec :
    ∀ (rem pos p3arg X : Nat),
      rem + pos ≤ 30 →
      (rem = 0 ∨ p3arg = pow3 (rem - 1)) →
      ∀ idx, idx < pow3 (pos + rem) →
        swapIdx213Aux rem (pow3 pos) idx < pow3 (pos + rem) ∧
        (swapIdx213Aux rem (pow3 pos) idx) % pow3 pos = idx % pow3 pos ∧
        (∀ t, pos ≤ t → t < pos + rem →
          stepAt (swapIdx213Aux rem (pow3 pos) idx) t =
            (perm213 ⟨stepAt idx t, by have := stepAt_le_three idx t; omega⟩).val) ∧
        (combSwap213Loop (buildSwapStepsAux rem (pow3 pos) p3arg) X).testBit idx =
          X.testBit (swapIdx213Aux rem (pow3 pos) idx)
  | 0, _, _, _, _, _, idx, hidx => ⟨hidx, rfl, fun _ h1 h2 => by omega, rfl⟩
  | rem + 1, pos, p3arg, X, hbound, hp3arg, idx, hidx => by
      have hp3_eq : p3arg = pow3 rem := by
        rcases hp3arg with h0 | heq
        · cases h0
        · simpa using heq
      subst hp3_eq
      have hw : 0 < pow3 pos := pow3_pos pos
      have hm : 0 < pow3 rem := pow3_pos rem
      have hm64 : pow3 rem < 2 ^ 64 := by
        rw [pow3_eq_pow]
        have hle : rem ≤ 30 := by omega
        calc 3 ^ rem ≤ 3 ^ 30 := Nat.pow_le_pow_right (by decide) hle
          _ < 2 ^ 64 := by decide
      have hp_tot : pow3 (pos + (rem + 1)) = 3 * pow3 pos * pow3 rem := by
        rw [pow3_eq_pow, pow3_eq_pow, pow3_eq_pow]
        calc 3 ^ (pos + (rem + 1)) = 3 ^ 1 * 3 ^ pos * 3 ^ rem := by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
          _ = 3 * 3 ^ pos * 3 ^ rem := by simp
      have hp_div : rem = 0 ∨ pow3 rem / 3 = pow3 (rem - 1) := by
        cases rem with
        | zero => exact Or.inl rfl
        | succ r' =>
            right
            show (3 * pow3 r') / 3 = pow3 r'
            exact Nat.mul_div_right (pow3 r') (by decide)
      have hw_next : 3 * pow3 pos = pow3 (pos + 1) := rfl
      have htot_eq : pos + 1 + rem = pos + (rem + 1) := by omega
      let c0 := combMask (3 * pow3 pos) (pow3 pos) (pow3 rem)
      let c1 := c0 <<< pow3 pos
      let c2 := c1 <<< pow3 pos
      let X1 := ((X &&& c0) <<< pow3 pos) ||| ((X >>> pow3 pos) &&& c0) ||| (X &&& c2)
      have ih := combSwap213Aux_spec rem (pos + 1) (pow3 rem / 3) X1 (by omega) hp_div idx
        (by rw [htot_eq]; exact hidx)
      rcases ih with ⟨ih_lt, ih_mod, ih_step, ih_bit⟩
      set y := swapIdx213Aux rem (pow3 (pos + 1)) idx
      have hy_lt : y < 3 * pow3 pos * pow3 rem := by rw [← hp_tot, ← htot_eq]; exact ih_lt
      have hs := swapDigit213_props hw hm hy_lt
      refine ⟨by change swapDigit213 (pow3 pos) y < _; rw [hp_tot]; exact hs.1, ?_, ?_, ?_⟩
      · change (swapDigit213 (pow3 pos) y) % pow3 pos = idx % pow3 pos
        rw [hs.2.2.1]
        have h1 : y % pow3 (pos + 1) = idx % pow3 (pos + 1) := ih_mod
        have h2 : pow3 (pos + 1) = pow3 pos * 3 := by
          rw [pow3_eq_pow, pow3_eq_pow, Nat.pow_succ]
        rw [h2] at h1
        have := congrArg (· % pow3 pos) h1
        simpa [Nat.mod_mul_right_mod] using this
      · intro t ht1 ht2
        change stepAt (swapDigit213 (pow3 pos) y) t = _
        by_cases htp : t = pos
        · subst htp
          unfold stepAt
          rw [hs.2.2.2.2]
          have hy_dig : (y / pow3 t) % 3 = (idx / pow3 t) % 3 := by
            have h1 := stepAt_mod_pow3 y t (t + 1) (Nat.lt_succ_self t)
            have h2 := stepAt_mod_pow3 idx t (t + 1) (Nat.lt_succ_self t)
            rw [ih_mod] at h1
            unfold stepAt at h1 h2
            omega
          rw [hy_dig]
          have hd3 : (idx / pow3 t) % 3 < 3 := Nat.mod_lt _ (by decide)
          rcases (show (idx / pow3 t) % 3 = 0 ∨ (idx / pow3 t) % 3 = 1 ∨ (idx / pow3 t) % 3 = 2 by omega)
            with hd | hd | hd <;> simp [hd, perm213]
        · have ht_gt : pos + 1 ≤ t := by omega
          have hdiv_t : (swapDigit213 (pow3 pos) y) / pow3 t = y / pow3 t := by
            have hp_split : pow3 t = (3 * pow3 pos) * pow3 (t - (pos + 1)) := by
              rw [pow3_eq_pow, pow3_eq_pow, pow3_eq_pow]
              rw [show (3 : Nat) * 3 ^ pos = 3 ^ (pos + 1) by rw [Nat.pow_succ, Nat.mul_comm],
                  ← Nat.pow_add, Nat.add_sub_of_le ht_gt]
            rw [hp_split,
                ← Nat.div_div_eq_div_mul (swapDigit213 (pow3 pos) y) (3 * pow3 pos),
                ← Nat.div_div_eq_div_mul y (3 * pow3 pos), hs.2.2.2.1]
          have hstep_eq : stepAt (swapDigit213 (pow3 pos) y) t = stepAt y t := by
            unfold stepAt; rw [hdiv_t]
          rw [hstep_eq]
          exact ih_step t ht_gt (by omega)
      · change (combSwap213Loop (buildSwapStepsAux rem (3 * pow3 pos) (pow3 rem / 3)) X1).testBit idx =
          X.testBit (swapDigit213 (pow3 pos) y)
        rw [hw_next, ih_bit]
        exact combSwap213One_testBit (pow3 pos) (pow3 rem) X y hw hm hm64 hy_lt

private theorem combSwap321Aux_spec :
    ∀ (rem pos p3arg X : Nat),
      rem + pos ≤ 30 →
      (rem = 0 ∨ p3arg = pow3 (rem - 1)) →
      ∀ idx, idx < pow3 (pos + rem) →
        swapIdx321Aux rem (pow3 pos) idx < pow3 (pos + rem) ∧
        (swapIdx321Aux rem (pow3 pos) idx) % pow3 pos = idx % pow3 pos ∧
        (∀ t, pos ≤ t → t < pos + rem →
          stepAt (swapIdx321Aux rem (pow3 pos) idx) t =
            (perm321 ⟨stepAt idx t, by have := stepAt_le_three idx t; omega⟩).val) ∧
        (combSwap321Loop (buildSwapStepsAux rem (pow3 pos) p3arg) X).testBit idx =
          X.testBit (swapIdx321Aux rem (pow3 pos) idx)
  | 0, _, _, _, _, _, idx, hidx => ⟨hidx, rfl, fun _ h1 h2 => by omega, rfl⟩
  | rem + 1, pos, p3arg, X, hbound, hp3arg, idx, hidx => by
      have hp3_eq : p3arg = pow3 rem := by
        rcases hp3arg with h0 | heq
        · cases h0
        · simpa using heq
      subst hp3_eq
      have hw : 0 < pow3 pos := pow3_pos pos
      have hm : 0 < pow3 rem := pow3_pos rem
      have hm64 : pow3 rem < 2 ^ 64 := by
        rw [pow3_eq_pow]
        have hle : rem ≤ 30 := by omega
        calc 3 ^ rem ≤ 3 ^ 30 := Nat.pow_le_pow_right (by decide) hle
          _ < 2 ^ 64 := by decide
      have hp_tot : pow3 (pos + (rem + 1)) = 3 * pow3 pos * pow3 rem := by
        rw [pow3_eq_pow, pow3_eq_pow, pow3_eq_pow]
        calc 3 ^ (pos + (rem + 1)) = 3 ^ 1 * 3 ^ pos * 3 ^ rem := by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
          _ = 3 * 3 ^ pos * 3 ^ rem := by simp
      have hp_div : rem = 0 ∨ pow3 rem / 3 = pow3 (rem - 1) := by
        cases rem with
        | zero => exact Or.inl rfl
        | succ r' =>
            right
            show (3 * pow3 r') / 3 = pow3 r'
            exact Nat.mul_div_right (pow3 r') (by decide)
      have hw_next : 3 * pow3 pos = pow3 (pos + 1) := rfl
      have htot_eq : pos + 1 + rem = pos + (rem + 1) := by omega
      let c0 := combMask (3 * pow3 pos) (pow3 pos) (pow3 rem)
      let c1 := c0 <<< pow3 pos
      let X1 := ((X &&& c0) <<< (2 * pow3 pos)) ||| (X &&& c1) ||| ((X >>> (2 * pow3 pos)) &&& c0)
      have ih := combSwap321Aux_spec rem (pos + 1) (pow3 rem / 3) X1 (by omega) hp_div idx
        (by rw [htot_eq]; exact hidx)
      rcases ih with ⟨ih_lt, ih_mod, ih_step, ih_bit⟩
      set y := swapIdx321Aux rem (pow3 (pos + 1)) idx
      have hy_lt : y < 3 * pow3 pos * pow3 rem := by rw [← hp_tot, ← htot_eq]; exact ih_lt
      have hs := swapDigit321_props hw hm hy_lt
      refine ⟨by change swapDigit321 (pow3 pos) y < _; rw [hp_tot]; exact hs.1, ?_, ?_, ?_⟩
      · change (swapDigit321 (pow3 pos) y) % pow3 pos = idx % pow3 pos
        rw [hs.2.2.1]
        have h1 : y % pow3 (pos + 1) = idx % pow3 (pos + 1) := ih_mod
        have h2 : pow3 (pos + 1) = pow3 pos * 3 := by
          rw [pow3_eq_pow, pow3_eq_pow, Nat.pow_succ]
        rw [h2] at h1
        have := congrArg (· % pow3 pos) h1
        simpa [Nat.mod_mul_right_mod] using this
      · intro t ht1 ht2
        change stepAt (swapDigit321 (pow3 pos) y) t = _
        by_cases htp : t = pos
        · subst htp
          unfold stepAt
          rw [hs.2.2.2.2]
          have hy_dig : (y / pow3 t) % 3 = (idx / pow3 t) % 3 := by
            have h1 := stepAt_mod_pow3 y t (t + 1) (Nat.lt_succ_self t)
            have h2 := stepAt_mod_pow3 idx t (t + 1) (Nat.lt_succ_self t)
            rw [ih_mod] at h1
            unfold stepAt at h1 h2
            omega
          rw [hy_dig]
          have hd3 : (idx / pow3 t) % 3 < 3 := Nat.mod_lt _ (by decide)
          rcases (show (idx / pow3 t) % 3 = 0 ∨ (idx / pow3 t) % 3 = 1 ∨ (idx / pow3 t) % 3 = 2 by omega)
            with hd | hd | hd <;> simp [hd, perm321]
        · have ht_gt : pos + 1 ≤ t := by omega
          have hdiv_t : (swapDigit321 (pow3 pos) y) / pow3 t = y / pow3 t := by
            have hp_split : pow3 t = (3 * pow3 pos) * pow3 (t - (pos + 1)) := by
              rw [pow3_eq_pow, pow3_eq_pow, pow3_eq_pow]
              rw [show (3 : Nat) * 3 ^ pos = 3 ^ (pos + 1) by rw [Nat.pow_succ, Nat.mul_comm],
                  ← Nat.pow_add, Nat.add_sub_of_le ht_gt]
            rw [hp_split,
                ← Nat.div_div_eq_div_mul (swapDigit321 (pow3 pos) y) (3 * pow3 pos),
                ← Nat.div_div_eq_div_mul y (3 * pow3 pos), hs.2.2.2.1]
          have hstep_eq : stepAt (swapDigit321 (pow3 pos) y) t = stepAt y t := by
            unfold stepAt; rw [hdiv_t]
          rw [hstep_eq]
          exact ih_step t ht_gt (by omega)
      · change (combSwap321Loop (buildSwapStepsAux rem (3 * pow3 pos) (pow3 rem / 3)) X1).testBit idx =
          X.testBit (swapDigit321 (pow3 pos) y)
        rw [hw_next, ih_bit]
        exact combSwap321One_testBit (pow3 pos) (pow3 rem) X y hw hm hm64 hy_lt

theorem swapIdx213_spec {d idx : Nat} (hd : d ≤ 30) (hidx : idx < pow3 d) (X : Nat) :
    swapIdx213 d idx < pow3 d ∧
    (∀ v, v ≤ d → colOfIdx (swapIdx213 d idx) v =
      (perm213 ⟨colOfIdx idx v, colOfIdx_lt idx v⟩).val) ∧
    (combSwap213 (buildSwapSteps d) X).testBit idx = X.testBit (swapIdx213 d idx) := by
  have h := combSwap213Aux_spec d 0 (pow3 (d - 1)) X (by omega) (Or.inr rfl) idx (by simpa using hidx)
  simp only [Nat.zero_add] at h
  have hp0 : pow3 0 = 1 := rfl
  rw [hp0] at h
  rcases h with ⟨hlt, _, hstep, hbit⟩
  refine ⟨hlt, ?_, ?_⟩
  · intro v hv
    induction v with
    | zero => rfl
    | succ v ih =>
        rw [colOfIdx, ih (by omega), show stepAt (swapIdx213 d idx) v = _ from hstep v (Nat.zero_le v) (by omega)]
        have haff := bij_fin4_xor perm213 perm213_bijective
          ⟨colOfIdx idx v, colOfIdx_lt idx v⟩
          ⟨stepAt idx v, by have := stepAt_le_three idx v; omega⟩
        have hp0_z : (perm213 0).val = 0 := rfl
        rw [hp0_z, Nat.xor_zero] at haff
        exact haff
  · unfold combSwap213 buildSwapSteps
    by_cases hX : X = 0
    · subst hX; simp
    · rw [beq_false_of_ne hX]; exact hbit

theorem swapIdx321_spec {d idx : Nat} (hd : d ≤ 30) (hidx : idx < pow3 d) (X : Nat) :
    swapIdx321 d idx < pow3 d ∧
    (∀ v, v ≤ d → colOfIdx (swapIdx321 d idx) v =
      (perm321 ⟨colOfIdx idx v, colOfIdx_lt idx v⟩).val) ∧
    (combSwap321 (buildSwapSteps d) X).testBit idx = X.testBit (swapIdx321 d idx) := by
  have h := combSwap321Aux_spec d 0 (pow3 (d - 1)) X (by omega) (Or.inr rfl) idx (by simpa using hidx)
  simp only [Nat.zero_add] at h
  have hp0 : pow3 0 = 1 := rfl
  rw [hp0] at h
  rcases h with ⟨hlt, _, hstep, hbit⟩
  refine ⟨hlt, ?_, ?_⟩
  · intro v hv
    induction v with
    | zero => rfl
    | succ v ih =>
        rw [colOfIdx, ih (by omega), show stepAt (swapIdx321 d idx) v = _ from hstep v (Nat.zero_le v) (by omega)]
        have haff := bij_fin4_xor perm321 perm321_bijective
          ⟨colOfIdx idx v, colOfIdx_lt idx v⟩
          ⟨stepAt idx v, by have := stepAt_le_three idx v; omega⟩
        have hp0_z : (perm321 0).val = 0 := rfl
        rw [hp0_z, Nat.xor_zero] at haff
        exact haff
  · unfold combSwap321 buildSwapSteps
    by_cases hX : X = 0
    · subst hX; simp
    · rw [beq_false_of_ne hX]; exact hbit

theorem codeOfIdx_swapIdx213 {r idx : Nat} (hr1 : 1 ≤ r) (hr30 : r - 1 ≤ 30)
    (hidx : idx < pow3 (r - 1)) :
    codeOfIdx r (swapIdx213 (r - 1) idx) = permCode perm213 r (codeOfIdx r idx) := by
  have hs := (swapIdx213_spec hr30 hidx 0).2.1
  apply DCheck.R2.code_ext _ _ r (codeOfIdx_high r _) (permCode_high perm213 r _)
  intro v hv
  rw [col_codeOfIdx r _ v hv, col_permCode perm213 r _ v hv, hs v (by omega)]
  exact congrArg (fun z : Fin 4 => (perm213 z).val) (Fin.ext (col_codeOfIdx r idx v hv).symm)

theorem codeOfIdx_swapIdx321 {r idx : Nat} (hr1 : 1 ≤ r) (hr30 : r - 1 ≤ 30)
    (hidx : idx < pow3 (r - 1)) :
    codeOfIdx r (swapIdx321 (r - 1) idx) = permCode perm321 r (codeOfIdx r idx) := by
  have hs := (swapIdx321_spec hr30 hidx 0).2.1
  apply DCheck.R2.code_ext _ _ r (codeOfIdx_high r _) (permCode_high perm321 r _)
  intro v hv
  rw [col_codeOfIdx r _ v hv, col_permCode perm321 r _ v hv, hs v (by omega)]
  exact congrArg (fun z : Fin 4 => (perm321 z).val) (Fin.ext (col_codeOfIdx r idx v hv).symm)

/-! ## 4. Bit-Parallel Configuration & Word Evaluators (`evalConfG0`, `evalGluingWordMask`, `evalBowtieWordMask`, `evalMarkedWordMask`) -/

private theorem length_setNth {α : Type} (n : Nat) (v : α) (xs : List α) :
    (setNth n v xs).length = xs.length := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons _ xs ih => cases n <;> simp [setNth, ih]

private theorem getD_setNth_any :
    ∀ (n : Nat) (v : Nat) (xs : List Nat) (j d : Nat),
      (setNth n v xs).getD j d = if n < xs.length ∧ j = n then v else xs.getD j d
  | _, _, [], _, _ => by simp [setNth]
  | 0, v, _ :: xs, 0, _ => by simp [setNth]
  | 0, v, _ :: xs, j + 1, d => by simp [setNth]
  | n + 1, v, x :: xs, 0, d => by simp [setNth]
  | n + 1, v, _ :: xs, j + 1, d => by
      simp only [setNth, List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right,
        Nat.succ.injEq]
      exact getD_setNth_any n v xs j d

private theorem containsPair_eq (ps : List (Nat × Nat)) (a b : Nat) :
    containsPair ps a b = ps.contains (a, b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨x, y⟩
      unfold containsPair at ih ⊢
      simp only [List.any_cons, List.contains_cons, ih]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

private theorem symContainsPair_eq (ps : List (Nat × Nat)) (a b : Nat) :
    symContainsPair ps a b = (ps.contains (a, b) || ps.contains (b, a)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨x, y⟩
      unfold symContainsPair at ih ⊢
      simp only [List.any_cons, List.contains_cons, ih]
      have h1 : (x == a && y == b) = ((a, b) == (x, y)) := by
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]; tauto
      have h2 : (x == b && y == a) = ((b, a) == (x, y)) := by
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]; tauto
      rw [h1, h2]
      cases ((a, b) == (x, y)) <;> cases ((b, a) == (x, y)) <;>
        cases ps.contains (a, b) <;> cases ps.contains (b, a) <;> rfl

private theorem testBit_foldl_or {α : Type} (f : α → Nat) (idx : Nat) :
    ∀ (xs : List α) (init : Nat),
      (xs.foldl (fun acc x => acc ||| f x) init).testBit idx = true ↔
        init.testBit idx = true ∨ ∃ x ∈ xs, (f x).testBit idx = true
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, testBit_foldl_or f idx xs, Nat.testBit_or, Bool.or_eq_true,
        List.mem_cons, exists_eq_or_imp, or_assoc]

private theorem testBit_zip_and (xs ys : List Nat) (init idx : Nat) (hlen : xs.length = ys.length) :
    ((xs.zip ys).foldl (fun acc (a, b) => acc ||| (a &&& b)) init).testBit idx = true ↔
      init.testBit idx = true ∨
      ∃ j, j < xs.length ∧ (xs.getD j 0).testBit idx = true ∧ (ys.getD j 0).testBit idx = true := by
  induction xs generalizing ys init with
  | nil => cases ys <;> simp at hlen ⊢
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.zip_cons_cons, List.foldl_cons]
          rw [ih ys _ (by simpa using hlen)]
          simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
            List.length_cons]
          constructor
          · rintro ((hinit | ⟨hx, hy⟩) | ⟨j, hj, hxj, hyj⟩)
            · exact Or.inl hinit
            · exact Or.inr ⟨0, Nat.zero_lt_succ _, hx, hy⟩
            · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hxj, hyj⟩
          · rintro (hinit | ⟨_ | j, hj, hxj, hyj⟩)
            · exact Or.inl (Or.inl hinit)
            · exact Or.inl (Or.inr ⟨hxj, hyj⟩)
            · exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, hxj, hyj⟩

private theorem getD_array_toList {α : Type} [Inhabited α] (arr : Array α) (i : Nat) (d : α)
    (hi : i < arr.size) : arr.toList.getD i d = arr[i]! := by
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, getElem?_pos arr i hi, Option.getD_some,
      getElem!_pos arr i hi]

private theorem getD_toList_map_toList (arr : Array (Array Nat)) (a : Nat) (ha : a < arr.size) :
    (arr.toList.map Array.toList).getD a [] = (arr[a]!).toList := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      getElem?_pos arr a ha, Option.map_some, Option.getD_some, getElem!_pos arr a ha]

private theorem getD_replicate_zero : ∀ (n j : Nat), (List.replicate n 0).getD j 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, j + 1 => getD_replicate_zero n j

private theorem foldl_bit_mono {α : Type} {len : Nat} (f : List Nat → α → List Nat) (j idx : Nat)
    (hmono : ∀ (r : List Nat) (x : α), r.length = len →
      (r.getD j 0).testBit idx = true → ((f r x).getD j 0).testBit idx = true)
    (hlen : ∀ (r : List Nat) (x : α), r.length = len → (f r x).length = len) :
    ∀ (xs : List α) (r : List Nat), r.length = len →
      (r.getD j 0).testBit idx = true → ((xs.foldl f r).getD j 0).testBit idx = true
  | [], _r, _, h => h
  | x :: xs, r, hrlen, h =>
      foldl_bit_mono f j idx hmono hlen xs (f r x) (hlen r x hrlen) (hmono r x hrlen h)

private theorem foldl_bit_length {α : Type} (f : List Nat → α → List Nat) (len : Nat)
    (hlen : ∀ (r : List Nat) (x : α), r.length = len → (f r x).length = len) :
    ∀ (xs : List α) (r : List Nat), r.length = len → (xs.foldl f r).length = len
  | [], _r, hr => hr
  | x :: xs, r, hr => foldl_bit_length f len hlen xs (f r x) (hlen r x hr)

private theorem foldl_bit_witness {α : Type} (f : List Nat → α → List Nat) (len j idx : Nat)
    (hlen : ∀ (r : List Nat) (x : α), r.length = len → (f r x).length = len) :
    ∀ (xs : List α) (r : List Nat),
      r.length = len →
      (r.getD j 0).testBit idx = false →
      ((xs.foldl f r).getD j 0).testBit idx = true →
      ∃ x ∈ xs, ∃ rAcc : List Nat,
        rAcc.length = len ∧
        (rAcc.getD j 0).testBit idx = false ∧
        ((f rAcc x).getD j 0).testBit idx = true
  | [], r, _, h0, h1 => by rw [List.foldl_nil, h0] at h1; cases h1
  | x :: xs, r, hrlen, h0, h1 => by
      simp only [List.foldl_cons] at h1
      cases hfx : ((f r x).getD j 0).testBit idx
      · obtain ⟨y, hy, rAcc, hrAcc, hf, ht⟩ :=
          foldl_bit_witness f len j idx hlen xs (f r x) (hlen r x hrlen) hfx h1
        exact ⟨y, List.mem_cons.2 (Or.inr hy), rAcc, hrAcc, hf, ht⟩
      · exact ⟨x, List.mem_cons.2 (Or.inl rfl), r, hrlen, h0, hfx⟩

private theorem foldl_ringForbid_spec {r idx c a : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (hc : c < 4) (gMap : Nat → Nat) (eqL : List (Nat × Nat)) :
    ∀ (adj : List Nat) (init : Nat),
      (∀ t ∈ adj, gMap t < r) →
      (init.testBit idx = true → (buildRingCtx r).prop.testBit idx = true) →
      ((adj.foldl (fun acc t =>
        let gt := gMap t
        let mask := ((buildRingCtx r).cm.getD gt []).getD c 0
        if containsPair eqL t a then acc &&& mask
        else acc &&& ((buildRingCtx r).prop ^^^ mask)) init).testBit idx = true ↔
       (init.testBit idx = true ∧
        ∀ t ∈ adj,
          (eqL.contains (t, a) = true → colOfIdx idx (gMap t) = c) ∧
          (eqL.contains (t, a) = false → colOfIdx idx (gMap t) ≠ c)))
  | [], init, _, _ => by simp
  | t :: ts, init, hadj, hprop => by
      simp only [List.foldl_cons]
      have ht_lt : gMap t < r := hadj t (List.mem_cons.2 (Or.inl rfl))
      let mask := ((buildRingCtx r).cm.getD (gMap t) []).getD c 0
      let step := if containsPair eqL t a then init &&& mask else init &&& ((buildRingCtx r).prop ^^^ mask)
      have hmask : mask.testBit idx = decide (colOfIdx idx (gMap t) = c) := by
        dsimp only [mask]
        rw [testBit_ringCtx_cm r (gMap t) c idx (by omega) ht_lt hc, Bool.eq_iff_iff]
        simp [hidx]
      have hstep_prop : step.testBit idx = true → (buildRingCtx r).prop.testBit idx = true := by
        intro hs
        dsimp only [step] at hs
        split at hs <;> simp only [Nat.testBit_and, Bool.and_eq_true] at hs <;> exact hprop hs.1
      have hstep_iff : step.testBit idx = true ↔
          init.testBit idx = true ∧
          ((eqL.contains (t, a) = true → colOfIdx idx (gMap t) = c) ∧
           (eqL.contains (t, a) = false → colOfIdx idx (gMap t) ≠ c)) := by
        dsimp only [step]
        rw [containsPair_eq]
        cases heq : eqL.contains (t, a)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Nat.testBit_xor,
            Bool.and_eq_true, bne_iff_ne, hmask, true_imp_iff, false_imp_iff, true_and]
          constructor
          · rintro ⟨hi, hne⟩
            rw [hprop hi] at hne
            exact ⟨hi, of_decide_eq_false (by cases h : decide (colOfIdx idx (gMap t) = c) <;> simp_all)⟩
          · rintro ⟨hi, hne⟩
            rw [hprop hi, decide_eq_false hne]
            exact ⟨hi, by decide⟩
        · simp only [↓reduceIte, Nat.testBit_and, Bool.and_eq_true, hmask, decide_eq_true_eq,
            true_imp_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, fun h => by cases h⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      rw [foldl_ringForbid_spec hr hidx hc gMap eqL ts step
        (fun t' ht' => hadj t' (List.mem_cons.2 (Or.inr ht'))) hstep_prop, hstep_iff]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem getD_map_0123 (f : Nat → Nat) (c : Nat) (hc : c < 4) :
    ([0, 1, 2, 3].map f).getD c 0 = f c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

private theorem getD_zipIdx_map {α β : Type} (f : α × Nat → β) :
    ∀ (xs : List α) (start a : Nat) (d : β) (dA : α),
      a < xs.length →
      ((xs.zipIdx start).map f).getD a d = f (xs.getD a dA, start + a)
  | [], _, _, _, _, ha => by simp at ha
  | x :: _, start, 0, _, _, _ => by simp
  | _ :: xs, start, a + 1, d, dA, ha => by
      simp only [List.zipIdx_cons, List.map_cons, List.getD_cons_succ, List.length_cons,
        Nat.add_lt_add_iff_right] at ha ⊢
      rw [getD_zipIdx_map f xs (start + 1) a d dA ha]
      congr 1
      simp [Nat.add_assoc, Nat.add_comm 1 a]

private theorem getD_zip_eq {α β : Type} :
    ∀ (xs : List α) (ys : List β) (a : Nat) (dAB : α × β) (dA : α) (dB : β),
      a < xs.length → a < ys.length →
      (xs.zip ys).getD a dAB = (xs.getD a dA, ys.getD a dB)
  | [], _, _, _, _, _, hx, _ => by simp at hx
  | _, [], _, _, _, _, _, hy => by simp at hy
  | x :: _, y :: _, 0, _, _, _, _, _ => rfl
  | _ :: xs, _ :: ys, a + 1, dAB, dA, dB, hx, hy =>
      getD_zip_eq xs ys a dAB dA dB (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem testBit_capForbid {r idx a c : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (hc : c < 4) (ringMap : List Nat) (eqR : List (Nat × Nat)) (ringAdj : List (List Nat))
    (ha : a < ringAdj.length)
    (hadj : ∀ t ∈ ringAdj.getD a [], ringMap.getD t 0 < r) :
    (((capForbid (buildRingCtx r).cm (buildRingCtx r).prop ringMap eqR ringAdj).getD a []).getD c 0).testBit idx = true ↔
      ((buildRingCtx r).prop.testBit idx = true ∧
       ∀ t ∈ ringAdj.getD a [],
         (eqR.contains (t, a) = true → colOfIdx idx (ringMap.getD t 0) = c) ∧
         (eqR.contains (t, a) = false → colOfIdx idx (ringMap.getD t 0) ≠ c)) := by
  have hrow : (capForbid (buildRingCtx r).cm (buildRingCtx r).prop ringMap eqR ringAdj).getD a [] =
      [0, 1, 2, 3].map fun c =>
        (ringAdj.getD a []).foldl (fun acc t =>
          let gt := ringMap.getD t 0
          let mask := ((buildRingCtx r).cm.getD gt []).getD c 0
          if containsPair eqR t a then acc &&& mask
          else acc &&& ((buildRingCtx r).prop ^^^ mask)) (buildRingCtx r).prop := by
    unfold capForbid
    simpa using getD_zipIdx_map _ ringAdj 0 a ([] : List Nat) ([] : List Nat) ha
  rw [hrow, getD_map_0123 _ c hc]
  exact foldl_ringForbid_spec hr hidx hc (fun t => ringMap.getD t 0) eqR
    (ringAdj.getD a []) (buildRingCtx r).prop hadj (fun h => h)

private theorem testBit_bimodForbid {r idx a c : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (hc : c < 4) (topMap botMap : List Nat) (eqT eqB : List (Nat × Nat))
    (topAdj botAdj : List (List Nat))
    (haT : a < topAdj.length) (haB : a < botAdj.length)
    (hTop : ∀ t ∈ topAdj.getD a [], topMap.getD t 0 < r)
    (hBot : ∀ t ∈ botAdj.getD a [], botMap.getD t 0 < r) :
    (((bimodForbid (buildRingCtx r).cm (buildRingCtx r).prop topMap botMap eqT eqB topAdj botAdj).getD a []).getD c 0).testBit idx = true ↔
      ((buildRingCtx r).prop.testBit idx = true ∧
       (∀ t ∈ topAdj.getD a [],
         (eqT.contains (t, a) = true → colOfIdx idx (topMap.getD t 0) = c) ∧
         (eqT.contains (t, a) = false → colOfIdx idx (topMap.getD t 0) ≠ c)) ∧
       (∀ t ∈ botAdj.getD a [],
         (eqB.contains (t, a) = true → colOfIdx idx (botMap.getD t 0) = c) ∧
         (eqB.contains (t, a) = false → colOfIdx idx (botMap.getD t 0) ≠ c))) := by
  have haZ : a < (topAdj.zip botAdj).length := by simp [List.length_zip, haT, haB]
  let rowFn : (List Nat × List Nat) × Nat → List Nat := fun ((tAdj, bAdj), a') =>
    [0, 1, 2, 3].map fun c' =>
      let a1 := tAdj.foldl (fun acc t =>
        let gt := topMap.getD t 0
        let mask := ((buildRingCtx r).cm.getD gt []).getD c' 0
        if containsPair eqT t a' then acc &&& mask
        else acc &&& ((buildRingCtx r).prop ^^^ mask)) (buildRingCtx r).prop
      bAdj.foldl (fun acc t =>
        let gt := botMap.getD t 0
        let mask := ((buildRingCtx r).cm.getD gt []).getD c' 0
        if containsPair eqB t a' then acc &&& mask
        else acc &&& ((buildRingCtx r).prop ^^^ mask)) a1
  have hrow : (bimodForbid (buildRingCtx r).cm (buildRingCtx r).prop topMap botMap eqT eqB topAdj botAdj).getD a [] =
      rowFn ((topAdj.getD a [], botAdj.getD a []), a) := by
    unfold bimodForbid
    have hz := getD_zipIdx_map rowFn (topAdj.zip botAdj) 0 a [] ([], []) haZ
    rw [getD_zip_eq topAdj botAdj a ([], []) [] [] haT haB, Nat.zero_add] at hz
    exact hz
  rw [hrow]
  dsimp only [rowFn]
  rw [getD_map_0123 _ c hc]
  have hf1 := foldl_ringForbid_spec (a := a) hr hidx hc (fun t => topMap.getD t 0) eqT
    (topAdj.getD a []) (buildRingCtx r).prop hTop (fun h => h)
  have hf2 := foldl_ringForbid_spec (a := a) hr hidx hc (fun t => botMap.getD t 0) eqB
    (botAdj.getD a []) _ hBot (fun h => (hf1.1 h).1)
  rw [hf2, hf1, and_assoc]

/-! ### 4.1 List & Extension Helpers -/

private theorem getD_append_left (xs ys : List Nat) (i d : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_self (xs : List Nat) (c d : Nat) :
    (xs ++ [c]).getD xs.length d = c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem extCAux_nil_eq_extAux' (cf : DCheck.Conf) (k : Nat) :
    ∀ f (cols : Array Nat), DCheck.extCAux cf [] [] k f cols = DCheck.extAux cf k f cols
  | 0, _ => rfl
  | f + 1, cols => by
      unfold DCheck.extCAux DCheck.extAux
      dsimp only
      congr 1; funext x; congr 1
      exact extCAux_nil_eq_extAux' cf k f (cols.push x)


/-! ### 4.2 `capDfs`, `capPinchDfs`, and `bimodDfs` Soundness & Completeness -/

private theorem capDfs_length (poleU poleV : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      (capDfs poleU poleV intAdj eqI forbid rem cols cur res).length = res.length
  | 0, cols, cur, res => by
      cases cur with
      | zero => rfl
      | succ _ => exact length_setNth _ _ res
  | rem + 1, cols, cur, res => by
      cases cur with
      | zero => rfl
      | succ c' =>
          unfold capDfs
          exact foldl_bit_length _ res.length
            (fun r c hr => by
              dsimp only
              split
              · rw [capDfs_length poleU poleV intAdj eqI forbid rem]; exact hr
              · exact hr)
            [0, 1, 2, 3] res rfl

private theorem capDfs_mono (poleU poleV : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) (j idx : Nat) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      (res.getD j 0).testBit idx = true →
      ((capDfs poleU poleV intAdj eqI forbid rem cols cur res).getD j 0).testBit idx = true
  | 0, cols, cur, res, h => by
      cases cur with
      | zero => exact h
      | succ c' =>
          change ((setNth _ _ res).getD j 0).testBit idx = true
          rw [getD_setNth_any]
          split
          · rename_i hcond
            rw [← hcond.2, Nat.testBit_or, h, Bool.true_or]
          · exact h
  | rem + 1, cols, cur, res, h => by
      cases cur with
      | zero => exact h
      | succ c' =>
          unfold capDfs
          exact foldl_bit_mono (len := res.length) _ j idx
            (fun r c _ hr => by
              dsimp only; split
              · exact capDfs_mono poleU poleV intAdj eqI forbid j idx rem _ _ r hr
              · exact hr)
            (fun r c hr => by
              dsimp only; split
              · rw [capDfs_length]; exact hr
              · exact hr)
            [0, 1, 2, 3] res rfl h

private theorem capDfs_sound (poleU poleV : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) (j idx m : Nat)
    (hpu : poleU < m) (hpv : poleV < m) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      cols.length + rem = m →
      res.length = 16 →
      (∀ i, i < cols.length → cols.getD i 4 < 4) →
      (res.getD j 0).testBit idx = false →
      ((capDfs poleU poleV intAdj eqI forbid rem cols cur res).getD j 0).testBit idx = true →
      j < 16 ∧ cur.testBit idx = true ∧
      ∃ full : List Nat,
        full.length = m ∧
        (∀ i, i < cols.length → full.getD i 4 = cols.getD i 4) ∧
        (∀ a, a < m → full.getD a 4 < 4) ∧
        (full.getD poleU 0) * 4 + (full.getD poleV 0) = j ∧
        (∀ a, cols.length ≤ a → a < m →
          ((forbid.getD a []).getD (full.getD a 4) 0).testBit idx = true ∧
          ∀ b ∈ intAdj.getD a [], b < a →
            (symContainsPair eqI b a = true → full.getD b 4 = full.getD a 4) ∧
            (symContainsPair eqI b a = false → full.getD b 4 ≠ full.getD a 4))
  | 0, cols, cur, res, hsz, hrlen, hlt, hres0, hbit => by
      cases cur with
      | zero => change (res.getD j 0).testBit idx = true at hbit; rw [hres0] at hbit; cases hbit
      | succ c' =>
          change ((setNth ((cols.getD poleU 0) * 4 + (cols.getD poleV 0)) _ res).getD j 0).testBit idx = true at hbit
          rw [getD_setNth_any] at hbit
          split at hbit
          · rename_i hcond
            rcases hcond with ⟨hj_lt, rfl⟩
            rw [hrlen] at hj_lt
            rw [Nat.testBit_or, hres0, Bool.false_or] at hbit
            exact ⟨hj_lt, hbit, cols, by omega, fun _ _ => rfl, fun a ha => hlt a (by omega),
              rfl, fun a h1 h2 => by omega⟩
          · rw [hres0] at hbit; cases hbit
  | rem + 1, cols, cur, res, hsz, hrlen, hlt, hres0, hbit => by
      cases cur with
      | zero => change (res.getD j 0).testBit idx = true at hbit; rw [hres0] at hbit; cases hbit
      | succ c' =>
          let stepFn := fun (rAcc : List Nat) (c : Nat) =>
            let a := cols.length
            let adj := intAdj.getD a []
            let forbA := forbid.getD a []
            let okInt := adj.all fun b =>
              b >= a || (if symContainsPair eqI b a then cols.getD b 4 == c else cols.getD b 4 != c)
            if okInt then
              capDfs poleU poleV intAdj eqI forbid rem (cols ++ [c]) ((c' + 1) &&& forbA.getD c 0) rAcc
            else rAcc
          have hlen_fn : ∀ r c, r.length = 16 → (stepFn r c).length = 16 := by
            intro r c hr; dsimp only [stepFn]; split
            · rw [capDfs_length]; exact hr
            · exact hr
          obtain ⟨c, hc_mem, rAcc, hrAcc, hf0, ht1⟩ :=
            foldl_bit_witness stepFn 16 j idx hlen_fn [0, 1, 2, 3] res hrlen hres0 hbit
          have hc_lt : c < 4 := TangleEngine.mem_0123_lt hc_mem
          dsimp only [stepFn] at ht1
          split at ht1
          · rename_i hok
            have hlt' : ∀ i, i < (cols ++ [c]).length → (cols ++ [c]).getD i 4 < 4 := by
              intro i hi; rw [List.length_append, List.length_singleton] at hi
              by_cases h : i < cols.length
              · rw [getD_append_left _ _ _ _ h]; exact hlt i h
              · rw [show i = cols.length by omega, getD_append_self]; exact hc_lt
            obtain ⟨hj16, hcur_and, full, hflen, hfpre, hflt, hpole, hfok⟩ :=
              capDfs_sound poleU poleV intAdj eqI forbid j idx m hpu hpv rem (cols ++ [c]) _ rAcc
                (by rw [List.length_append, List.length_singleton]; omega) hrAcc hlt' hf0 ht1
            rw [Nat.testBit_and, Bool.and_eq_true] at hcur_and
            refine ⟨hj16, hcur_and.1, full, hflen,
              fun i hi => by
                rw [hfpre i (by rw [List.length_append]; omega), getD_append_left _ _ _ _ hi],
              hflt, hpole, ?_⟩
            intro a ha1 ha2
            by_cases ha_eq : a = cols.length
            · subst ha_eq
              have hfa : full.getD cols.length 4 = c := by
                rw [hfpre cols.length (by simp), getD_append_self]
              rw [hfa]
              refine ⟨hcur_and.2, fun b hb hbl => ?_⟩
              rw [List.all_eq_true] at hok
              have hb_ok := hok b hb
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hb_ok
              rcases hb_ok with hge | hcond
              · omega
              · rw [hfpre b (by simp; omega), getD_append_left _ _ _ _ hbl]
                cases hs : symContainsPair eqI b cols.length
                · rw [hs] at hcond; simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hcond
                  exact ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => hcond⟩
                · rw [hs] at hcond; simp only [↓reduceIte, beq_iff_eq] at hcond
                  exact ⟨fun _ => hcond, fun h => False.elim (Bool.false_ne_true h.symm)⟩
            · exact hfok a (by simp; omega) ha2
          · rw [hf0] at ht1; cases ht1

private theorem getD_0_eq_getD_4 : ∀ (xs : List Nat) (i : Nat), i < xs.length → xs.getD i 0 = xs.getD i 4
  | [], _, hi => by simp at hi
  | x :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => getD_0_eq_getD_4 xs i (Nat.lt_of_succ_lt_succ hi)

private theorem capDfs_complete (poleU poleV : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) (idx m : Nat)
    (full : Nat → TangleEngine.Col4)
    (hpu : poleU < m) (hpv : poleV < m) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      cols.length + rem = m →
      res.length = 16 →
      cur.testBit idx = true →
      (∀ i, i < cols.length → cols.getD i 4 = (full i).val) →
      (∀ a, cols.length ≤ a → a < m →
        ((forbid.getD a []).getD (full a).val 0).testBit idx = true ∧
        ∀ b ∈ intAdj.getD a [], b < a →
          (symContainsPair eqI b a = true → (full b).val = (full a).val) ∧
          (symContainsPair eqI b a = false → (full b).val ≠ (full a).val)) →
      ((capDfs poleU poleV intAdj eqI forbid rem cols cur res).getD
        ((full poleU).val * 4 + (full poleV).val) 0).testBit idx = true
  | 0, cols, cur, res, hsz, hrlen, hcur, hpre, _ => by
      cases cur with
      | zero => simp at hcur
      | succ c' =>
          have hclen : cols.length = m := by omega
          have hu_eq : cols.getD poleU 0 = (full poleU).val := by
            rw [getD_0_eq_getD_4 cols poleU (by omega), hpre poleU (by omega)]
          have hv_eq : cols.getD poleV 0 = (full poleV).val := by
            rw [getD_0_eq_getD_4 cols poleV (by omega), hpre poleV (by omega)]
          let j := (full poleU).val * 4 + (full poleV).val
          have hj_lt : j < res.length := by
            rw [hrlen]; have := (full poleU).isLt; have := (full poleV).isLt; dsimp only [j]; omega
          change ((setNth ((cols.getD poleU 0) * 4 + (cols.getD poleV 0)) _ res).getD j 0).testBit idx = true
          rw [hu_eq, hv_eq, getD_setNth_any, ite_eq_left ⟨hj_lt, rfl⟩, Nat.testBit_or, hcur, Bool.or_true]
  | rem + 1, cols, cur, res, hsz, hrlen, hcur, hpre, hok => by
      cases cur with
      | zero => simp at hcur
      | succ c' =>
          let a := cols.length
          have ha_lt : a < m := by omega
          let c0 := (full a).val
          let j := (full poleU).val * 4 + (full poleV).val
          let stepFn := fun (rAcc : List Nat) (c : Nat) =>
            let adj := intAdj.getD a []
            let forbA := forbid.getD a []
            let okInt := adj.all fun b =>
              b >= a || (if symContainsPair eqI b a then cols.getD b 4 == c else cols.getD b 4 != c)
            if okInt then
              capDfs poleU poleV intAdj eqI forbid rem (cols ++ [c]) ((c' + 1) &&& forbA.getD c 0) rAcc
            else rAcc
          have hlen_fn : ∀ r c, r.length = 16 → (stepFn r c).length = 16 := by
            intro r c hr; dsimp only [stepFn]; split
            · rw [capDfs_length]; exact hr
            · exact hr
          have hmono_fn : ∀ r c, r.length = 16 → (r.getD j 0).testBit idx = true →
              ((stepFn r c).getD j 0).testBit idx = true := by
            intro r c _ hr; dsimp only [stepFn]; split
            · exact capDfs_mono _ _ _ _ _ _ _ _ _ _ _ hr
            · exact hr
          have hit_c0 : ∀ r : List Nat, r.length = 16 → ((stepFn r c0).getD j 0).testBit idx = true := by
            intro r hr
            dsimp only [stepFn]
            have hok_c0 : ((intAdj.getD a []).all fun b =>
                b >= a || (if symContainsPair eqI b a then cols.getD b 4 == c0 else cols.getD b 4 != c0)) = true := by
              rw [List.all_eq_true]
              intro b hb
              rw [Bool.or_eq_true]
              by_cases hbl : b < a
              · right
                have hbi := (hok a (Nat.le_refl a) ha_lt).2 b hb hbl
                rw [hpre b hbl]
                cases hs : symContainsPair eqI b a
                · simp [c0, hbi.2 hs]
                · simp [c0, hbi.1 hs]
              · left; exact decide_eq_true (by omega)
            rw [ite_eq_left hok_c0]
            have hcur_next : (((c' + 1) &&& (forbid.getD a []).getD c0 0)).testBit idx = true := by
              rw [Nat.testBit_and, Bool.and_eq_true]
              exact ⟨hcur, (hok a (Nat.le_refl a) ha_lt).1⟩
            exact capDfs_complete poleU poleV intAdj eqI forbid idx m full hpu hpv rem (cols ++ [c0]) _ r
              (by rw [List.length_append, List.length_singleton]; omega) hr hcur_next
              (fun i hi => by
                rw [List.length_append, List.length_singleton] at hi
                by_cases h : i < a
                · rw [getD_append_left _ _ _ _ h]; exact hpre i h
                · have heq : i = a := by omega
                  subst heq; exact getD_append_self cols c0 4)
              (fun a' ha1 ha2 => hok a' (by simp at ha1; omega) ha2)
          have hmem : c0 ∈ ([0, 1, 2, 3] : List Nat) := TangleEngine.lt4_mem_0123 (full a).isLt
          have hfold_hit : ∀ (xs : List Nat) (r : List Nat), r.length = 16 → c0 ∈ xs →
              ((xs.foldl stepFn r).getD j 0).testBit idx = true := by
            intro xs
            induction xs with
            | nil => intro _ _ hm; cases hm
            | cons x xs ih =>
                intro r hr hm
                simp only [List.foldl_cons]
                rcases List.mem_cons.1 hm with heq | hrest
                · subst heq
                  exact foldl_bit_mono stepFn j idx hmono_fn hlen_fn xs (stepFn r c0)
                    (hlen_fn r c0 hr) (hit_c0 r hr)
                · exact ih (stepFn r x) (hlen_fn r x hr) hrest
          exact hfold_hit [0, 1, 2, 3] res hrlen hmem

private theorem capPinchDfs_length (intAdj forbid : List (List Nat)) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      (capPinchDfs intAdj forbid rem cols cur res).length = res.length
  | 0, cols, cur, res => by
      cases cur with
      | zero => rfl
      | succ _ => exact length_setNth _ _ res
  | rem + 1, cols, cur, res => by
      cases cur with
      | zero => rfl
      | succ _ =>
          unfold capPinchDfs
          exact foldl_bit_length _ res.length
            (fun r c hr => by
              dsimp only; split
              · rw [capPinchDfs_length]; exact hr
              · exact hr)
            [0, 1, 2, 3] res rfl

private theorem capPinchDfs_sound (intAdj forbid : List (List Nat)) (j idx m : Nat)
    (hm3 : 3 ≤ m) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      cols.length + rem = m →
      res.length = 4 →
      (∀ i, i < cols.length → cols.getD i 4 < 4) →
      (res.getD j 0).testBit idx = false →
      ((capPinchDfs intAdj forbid rem cols cur res).getD j 0).testBit idx = true →
      j < 4 ∧ cur.testBit idx = true ∧
      ∃ full : List Nat,
        full.length = m ∧
        (∀ i, i < cols.length → full.getD i 4 = cols.getD i 4) ∧
        (∀ a, a < m → full.getD a 4 < 4) ∧
        full.getD 2 0 = j ∧
        (∀ a, cols.length ≤ a → a < m →
          ((forbid.getD a []).getD (full.getD a 4) 0).testBit idx = true ∧
          ∀ b ∈ intAdj.getD a [], b < a → full.getD b 4 ≠ full.getD a 4)
  | 0, cols, cur, res, hsz, hrlen, hlt, hres0, hbit => by
      cases cur with
      | zero => change (res.getD j 0).testBit idx = true at hbit; rw [hres0] at hbit; cases hbit
      | succ c' =>
          change ((setNth (cols.getD 2 0) _ res).getD j 0).testBit idx = true at hbit
          rw [getD_setNth_any] at hbit
          split at hbit
          · rename_i hcond
            rcases hcond with ⟨hj_lt, rfl⟩
            rw [hrlen] at hj_lt
            rw [Nat.testBit_or, hres0, Bool.false_or] at hbit
            exact ⟨hj_lt, hbit, cols, by omega, fun _ _ => rfl, fun a ha => hlt a (by omega),
              rfl, fun a h1 h2 => by omega⟩
          · rw [hres0] at hbit; cases hbit
  | rem + 1, cols, cur, res, hsz, hrlen, hlt, hres0, hbit => by
      cases cur with
      | zero => change (res.getD j 0).testBit idx = true at hbit; rw [hres0] at hbit; cases hbit
      | succ c' =>
          let stepFn := fun (rAcc : List Nat) (c : Nat) =>
            let a := cols.length
            let adj := intAdj.getD a []
            let forbA := forbid.getD a []
            let okInt := adj.all fun b => b >= a || cols.getD b 4 != c
            if okInt then
              capPinchDfs intAdj forbid rem (cols ++ [c]) ((c' + 1) &&& forbA.getD c 0) rAcc
            else rAcc
          have hlen_fn : ∀ r c, r.length = 4 → (stepFn r c).length = 4 := by
            intro r c hr; dsimp only [stepFn]; split
            · rw [capPinchDfs_length]; exact hr
            · exact hr
          obtain ⟨c, hc_mem, rAcc, hrAcc, hf0, ht1⟩ :=
            foldl_bit_witness stepFn 4 j idx hlen_fn [0, 1, 2, 3] res hrlen hres0 hbit
          have hc_lt : c < 4 := TangleEngine.mem_0123_lt hc_mem
          dsimp only [stepFn] at ht1
          split at ht1
          · rename_i hok
            have hlt' : ∀ i, i < (cols ++ [c]).length → (cols ++ [c]).getD i 4 < 4 := by
              intro i hi; rw [List.length_append, List.length_singleton] at hi
              by_cases h : i < cols.length
              · rw [getD_append_left _ _ _ _ h]; exact hlt i h
              · rw [show i = cols.length by omega, getD_append_self]; exact hc_lt
            obtain ⟨hj4, hcur_and, full, hflen, hfpre, hflt, hp2, hfok⟩ :=
              capPinchDfs_sound intAdj forbid j idx m hm3 rem (cols ++ [c]) _ rAcc
                (by rw [List.length_append, List.length_singleton]; omega) hrAcc hlt' hf0 ht1
            rw [Nat.testBit_and, Bool.and_eq_true] at hcur_and
            refine ⟨hj4, hcur_and.1, full, hflen,
              fun i hi => by
                rw [hfpre i (by rw [List.length_append]; omega), getD_append_left _ _ _ _ hi],
              hflt, hp2, ?_⟩
            intro a ha1 ha2
            by_cases ha_eq : a = cols.length
            · subst ha_eq
              have hfa : full.getD cols.length 4 = c := by
                rw [hfpre cols.length (by simp), getD_append_self]
              rw [hfa]
              refine ⟨hcur_and.2, fun b hb hbl => ?_⟩
              rw [List.all_eq_true] at hok
              have hb_ok := hok b hb
              simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hb_ok
              rcases hb_ok with hge | hne
              · omega
              · rw [hfpre b (by simp; omega), getD_append_left _ _ _ _ hbl]; exact hne
            · exact hfok a (by simp; omega) ha2
          · rw [hf0] at ht1; cases ht1

private theorem bimodDfs_length (lu1 lv1 lu2 lv2 cu1 cv1 : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      (bimodDfs lu1 lv1 lu2 lv2 cu1 cv1 intAdj eqI forbid rem cols cur res).length = res.length
  | 0, cols, cur, res => by
      cases cur with
      | zero => rfl
      | succ _ => exact length_setNth _ _ res
  | rem + 1, cols, cur, res => by
      cases cur with
      | zero => rfl
      | succ _ =>
          unfold bimodDfs
          exact foldl_bit_length _ res.length
            (fun r c hr => by
              dsimp only; split
              · rw [bimodDfs_length]; exact hr
              · exact hr)
            _ res rfl

private theorem bimodDfs_mono (lu1 lv1 lu2 lv2 cu1 cv1 : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) (j idx : Nat) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      (res.getD j 0).testBit idx = true →
      ((bimodDfs lu1 lv1 lu2 lv2 cu1 cv1 intAdj eqI forbid rem cols cur res).getD j 0).testBit idx = true
  | 0, cols, cur, res, h => by
      cases cur with
      | zero => exact h
      | succ _ =>
          change ((setNth _ _ res).getD j 0).testBit idx = true
          rw [getD_setNth_any]
          split
          · rename_i hcond
            rw [← hcond.2, Nat.testBit_or, h, Bool.true_or]
          · exact h
  | rem + 1, cols, cur, res, h => by
      cases cur with
      | zero => exact h
      | succ _ =>
          unfold bimodDfs
          exact foldl_bit_mono (len := res.length) _ j idx
            (fun r c _ hr => by
              dsimp only; split
              · exact bimodDfs_mono _ _ _ _ _ _ _ _ _ _ _ rem _ _ r hr
              · exact hr)
            (fun r c hr => by
              dsimp only; split
              · rw [bimodDfs_length]; exact hr
              · exact hr)
            _ res rfl h

private theorem bimodCands_mem_sound {a lu1 lv1 cu1 cv1 c : Nat}
    (hcu1 : cu1 < 4) (hcv1 : cv1 < 4)
    (hm : c ∈ (if a == lu1 && a == lv1 then if cu1 == cv1 then [cu1] else []
               else if a == lu1 then [cu1]
               else if a == lv1 then [cv1]
               else [0, 1, 2, 3])) :
    c < 4 ∧ (a = lu1 → c = cu1) ∧ (a = lv1 → c = cv1) := by
  by_cases hu : a = lu1 <;> by_cases hv : a = lv1
  · subst hu; simp only [hv, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hm
    by_cases hc : cu1 = cv1
    · subst hc; simp at hm; subst hm; exact ⟨hcu1, fun _ => rfl, fun _ => rfl⟩
    · simp [hc] at hm
  · subst hu; have hb : (a == lv1) = false := beq_false_of_ne hv
    simp [hb] at hm; subst hm; exact ⟨hcu1, fun _ => rfl, fun h => absurd h hv⟩
  · subst hv; have hb : (a == lu1) = false := beq_false_of_ne hu
    simp [hb] at hm; subst hm; exact ⟨hcv1, fun h => absurd h hu, fun _ => rfl⟩
  · have hb1 : (a == lu1) = false := beq_false_of_ne hu
    have hb2 : (a == lv1) = false := beq_false_of_ne hv
    simp [hb1, hb2] at hm
    exact ⟨by omega, fun h => absurd h hu, fun h => absurd h hv⟩

private theorem bimodCands_mem_complete (a lu1 lv1 : Nat) (full : Nat → TangleEngine.Col4) :
    (full a).val ∈
      (if a == lu1 && a == lv1 then if (full lu1).val == (full lv1).val then [(full lu1).val] else []
       else if a == lu1 then [(full lu1).val]
       else if a == lv1 then [(full lv1).val]
       else [0, 1, 2, 3]) := by
  by_cases hu : a = lu1 <;> by_cases hv : a = lv1
  · subst hu; rw [hv]; simp
  · subst hu; have hb : (a == lv1) = false := beq_false_of_ne hv; simp [hb]
  · subst hv; have hb : (a == lu1) = false := beq_false_of_ne hu; simp [hb]
  · have hb1 : (a == lu1) = false := beq_false_of_ne hu
    have hb2 : (a == lv1) = false := beq_false_of_ne hv
    simp [hb1, hb2, TangleEngine.lt4_mem_0123 (full a).isLt]

private theorem bimodDfs_sound (lu1 lv1 lu2 lv2 cu1 cv1 : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) (j idx m : Nat)
    (hlu1 : lu1 < m) (hlv1 : lv1 < m) (hlu2 : lu2 < m) (hlv2 : lv2 < m)
    (hcu1 : cu1 < 4) (hcv1 : cv1 < 4) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      cols.length + rem = m →
      res.length = 16 →
      (∀ i, i < cols.length → cols.getD i 4 < 4) →
      (res.getD j 0).testBit idx = false →
      ((bimodDfs lu1 lv1 lu2 lv2 cu1 cv1 intAdj eqI forbid rem cols cur res).getD j 0).testBit idx = true →
      j < 16 ∧ cur.testBit idx = true ∧
      ∃ full : List Nat,
        full.length = m ∧
        (∀ i, i < cols.length → full.getD i 4 = cols.getD i 4) ∧
        (∀ a, a < m → full.getD a 4 < 4) ∧
        (full.getD lu2 0) * 4 + (full.getD lv2 0) = j ∧
        (cols.length ≤ lu1 → full.getD lu1 4 = cu1) ∧
        (cols.length ≤ lv1 → full.getD lv1 4 = cv1) ∧
        (∀ a, cols.length ≤ a → a < m →
          ((forbid.getD a []).getD (full.getD a 4) 0).testBit idx = true ∧
          ∀ b ∈ intAdj.getD a [], b < a →
            (symContainsPair eqI b a = true → full.getD b 4 = full.getD a 4) ∧
            (symContainsPair eqI b a = false → full.getD b 4 ≠ full.getD a 4))
  | 0, cols, cur, res, hsz, hrlen, hlt, hres0, hbit => by
      cases cur with
      | zero => change (res.getD j 0).testBit idx = true at hbit; rw [hres0] at hbit; cases hbit
      | succ c' =>
          change ((setNth ((cols.getD lu2 0) * 4 + (cols.getD lv2 0)) _ res).getD j 0).testBit idx = true at hbit
          rw [getD_setNth_any] at hbit
          split at hbit
          · rename_i hcond
            rcases hcond with ⟨hj_lt, rfl⟩
            rw [hrlen] at hj_lt
            rw [Nat.testBit_or, hres0, Bool.false_or] at hbit
            exact ⟨hj_lt, hbit, cols, by omega, fun _ _ => rfl, fun a ha => hlt a (by omega),
              rfl, fun h => by omega, fun h => by omega, fun a h1 h2 => by omega⟩
          · rw [hres0] at hbit; cases hbit
  | rem + 1, cols, cur, res, hsz, hrlen, hlt, hres0, hbit => by
      cases cur with
      | zero => change (res.getD j 0).testBit idx = true at hbit; rw [hres0] at hbit; cases hbit
      | succ c' =>
          let a := cols.length
          let cands :=
            if a == lu1 && a == lv1 then if cu1 == cv1 then [cu1] else []
            else if a == lu1 then [cu1]
            else if a == lv1 then [cv1]
            else [0, 1, 2, 3]
          let stepFn := fun (rAcc : List Nat) (c : Nat) =>
            let adj := intAdj.getD a []
            let forbA := forbid.getD a []
            let okInt := adj.all fun b =>
              b >= a || (if symContainsPair eqI b a then cols.getD b 4 == c else cols.getD b 4 != c)
            if okInt then
              bimodDfs lu1 lv1 lu2 lv2 cu1 cv1 intAdj eqI forbid rem (cols ++ [c]) ((c' + 1) &&& forbA.getD c 0) rAcc
            else rAcc
          have hlen_fn : ∀ r c, r.length = 16 → (stepFn r c).length = 16 := by
            intro r c hr; dsimp only [stepFn]; split
            · rw [bimodDfs_length]; exact hr
            · exact hr
          obtain ⟨c, hc_mem, rAcc, hrAcc, hf0, ht1⟩ :=
            foldl_bit_witness stepFn 16 j idx hlen_fn cands res hrlen hres0 hbit
          obtain ⟨hc_lt, hc_u1, hc_v1⟩ := bimodCands_mem_sound hcu1 hcv1 hc_mem
          dsimp only [stepFn] at ht1
          split at ht1
          · rename_i hok
            have hlt' : ∀ i, i < (cols ++ [c]).length → (cols ++ [c]).getD i 4 < 4 := by
              intro i hi; rw [List.length_append, List.length_singleton] at hi
              by_cases h : i < cols.length
              · rw [getD_append_left _ _ _ _ h]; exact hlt i h
              · rw [show i = cols.length by omega, getD_append_self]; exact hc_lt
            obtain ⟨hj16, hcur_and, full, hflen, hfpre, hflt, hpole, hfu1, hfv1, hfok⟩ :=
              bimodDfs_sound lu1 lv1 lu2 lv2 cu1 cv1 intAdj eqI forbid j idx m
                hlu1 hlv1 hlu2 hlv2 hcu1 hcv1 rem (cols ++ [c]) _ rAcc
                (by rw [List.length_append, List.length_singleton]; omega) hrAcc hlt' hf0 ht1
            rw [Nat.testBit_and, Bool.and_eq_true] at hcur_and
            refine ⟨hj16, hcur_and.1, full, hflen,
              fun i hi => by
                rw [hfpre i (by rw [List.length_append]; omega), getD_append_left _ _ _ _ hi],
              hflt, hpole, ?_, ?_, ?_⟩
            · intro hle
              by_cases heq : cols.length = lu1
              · rw [← heq, hfpre cols.length (by simp), getD_append_self]; exact hc_u1 heq
              · exact hfu1 (by simp; omega)
            · intro hle
              by_cases heq : cols.length = lv1
              · rw [← heq, hfpre cols.length (by simp), getD_append_self]; exact hc_v1 heq
              · exact hfv1 (by simp; omega)
            · intro a' ha1 ha2
              by_cases ha_eq : a' = cols.length
              · subst ha_eq
                have hfa : full.getD cols.length 4 = c := by
                  rw [hfpre cols.length (by simp), getD_append_self]
                rw [hfa]
                refine ⟨hcur_and.2, fun b hb hbl => ?_⟩
                rw [List.all_eq_true] at hok
                have hb_ok := hok b hb
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hb_ok
                rcases hb_ok with hge | hcond
                · omega
                · rw [hfpre b (by simp; omega), getD_append_left _ _ _ _ hbl]
                  dsimp only [a] at hcond
                  cases hs : symContainsPair eqI b cols.length
                  · rw [hs] at hcond; simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hcond
                    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => hcond⟩
                  · rw [hs] at hcond; simp only [↓reduceIte, beq_iff_eq] at hcond
                    exact ⟨fun _ => hcond, fun h => False.elim (Bool.false_ne_true h.symm)⟩
              · exact hfok a' (by simp; omega) ha2
          · rw [hf0] at ht1; cases ht1

private theorem bimodDfs_complete (lu1 lv1 lu2 lv2 : Nat) (intAdj : List (List Nat))
    (eqI : List (Nat × Nat)) (forbid : List (List Nat)) (idx m : Nat)
    (full : Nat → TangleEngine.Col4)
    (hlu2 : lu2 < m) (hlv2 : lv2 < m) :
    ∀ (rem : Nat) (cols : List Nat) (cur : Nat) (res : List Nat),
      cols.length + rem = m →
      res.length = 16 →
      cur.testBit idx = true →
      (∀ i, i < cols.length → cols.getD i 4 = (full i).val) →
      (∀ a, cols.length ≤ a → a < m →
        ((forbid.getD a []).getD (full a).val 0).testBit idx = true ∧
        ∀ b ∈ intAdj.getD a [], b < a →
          (symContainsPair eqI b a = true → (full b).val = (full a).val) ∧
          (symContainsPair eqI b a = false → (full b).val ≠ (full a).val)) →
      ((bimodDfs lu1 lv1 lu2 lv2 (full lu1).val (full lv1).val intAdj eqI forbid rem cols cur res).getD
        ((full lu2).val * 4 + (full lv2).val) 0).testBit idx = true
  | 0, cols, cur, res, hsz, hrlen, hcur, hpre, _ => by
      cases cur with
      | zero => simp at hcur
      | succ c' =>
          have hu_eq : cols.getD lu2 0 = (full lu2).val := by
            rw [getD_0_eq_getD_4 cols lu2 (by omega), hpre lu2 (by omega)]
          have hv_eq : cols.getD lv2 0 = (full lv2).val := by
            rw [getD_0_eq_getD_4 cols lv2 (by omega), hpre lv2 (by omega)]
          let j := (full lu2).val * 4 + (full lv2).val
          have hj_lt : j < res.length := by
            rw [hrlen]; have := (full lu2).isLt; have := (full lv2).isLt; dsimp only [j]; omega
          change ((setNth ((cols.getD lu2 0) * 4 + (cols.getD lv2 0)) _ res).getD j 0).testBit idx = true
          rw [hu_eq, hv_eq, getD_setNth_any, ite_eq_left ⟨hj_lt, rfl⟩, Nat.testBit_or, hcur, Bool.or_true]
  | rem + 1, cols, cur, res, hsz, hrlen, hcur, hpre, hok => by
      cases cur with
      | zero => simp at hcur
      | succ c' =>
          let a := cols.length
          have ha_lt : a < m := by omega
          let c0 := (full a).val
          let j := (full lu2).val * 4 + (full lv2).val
          let cands :=
            if a == lu1 && a == lv1 then if (full lu1).val == (full lv1).val then [(full lu1).val] else []
            else if a == lu1 then [(full lu1).val]
            else if a == lv1 then [(full lv1).val]
            else [0, 1, 2, 3]
          let stepFn := fun (rAcc : List Nat) (c : Nat) =>
            let adj := intAdj.getD a []
            let forbA := forbid.getD a []
            let okInt := adj.all fun b =>
              b >= a || (if symContainsPair eqI b a then cols.getD b 4 == c else cols.getD b 4 != c)
            if okInt then
              bimodDfs lu1 lv1 lu2 lv2 (full lu1).val (full lv1).val intAdj eqI forbid rem
                (cols ++ [c]) ((c' + 1) &&& forbA.getD c 0) rAcc
            else rAcc
          have hlen_fn : ∀ r c, r.length = 16 → (stepFn r c).length = 16 := by
            intro r c hr; dsimp only [stepFn]; split
            · rw [bimodDfs_length]; exact hr
            · exact hr
          have hmono_fn : ∀ r c, r.length = 16 → (r.getD j 0).testBit idx = true →
              ((stepFn r c).getD j 0).testBit idx = true := by
            intro r c _ hr; dsimp only [stepFn]; split
            · exact bimodDfs_mono _ _ _ _ _ _ _ _ _ _ _ rem _ _ r hr
            · exact hr
          have hit_c0 : ∀ r : List Nat, r.length = 16 → ((stepFn r c0).getD j 0).testBit idx = true := by
            intro r hr
            dsimp only [stepFn]
            have hok_c0 : ((intAdj.getD a []).all fun b =>
                b >= a || (if symContainsPair eqI b a then cols.getD b 4 == c0 else cols.getD b 4 != c0)) = true := by
              rw [List.all_eq_true]
              intro b hb
              rw [Bool.or_eq_true]
              by_cases hbl : b < a
              · right
                have hbi := (hok a (Nat.le_refl a) ha_lt).2 b hb hbl
                rw [hpre b hbl]
                cases hs : symContainsPair eqI b a
                · simp [c0, hbi.2 hs]
                · simp [c0, hbi.1 hs]
              · left; exact decide_eq_true (by omega)
            rw [ite_eq_left hok_c0]
            have hcur_next : (((c' + 1) &&& (forbid.getD a []).getD c0 0)).testBit idx = true := by
              rw [Nat.testBit_and, Bool.and_eq_true]
              exact ⟨hcur, (hok a (Nat.le_refl a) ha_lt).1⟩
            exact bimodDfs_complete lu1 lv1 lu2 lv2 intAdj eqI forbid idx m full hlu2 hlv2 rem
              (cols ++ [c0]) _ r
              (by rw [List.length_append, List.length_singleton]; omega) hr hcur_next
              (fun i hi => by
                rw [List.length_append, List.length_singleton] at hi
                by_cases h : i < a
                · rw [getD_append_left _ _ _ _ h]; exact hpre i h
                · have heq : i = a := by omega
                  subst heq; exact getD_append_self cols c0 4)
              (fun a' ha1 ha2 => hok a' (by simp at ha1; omega) ha2)
          have hmem : c0 ∈ cands := bimodCands_mem_complete a lu1 lv1 full
          have hfold_hit : ∀ (xs : List Nat) (r : List Nat), r.length = 16 → c0 ∈ xs →
              ((xs.foldl stepFn r).getD j 0).testBit idx = true := by
            intro xs
            induction xs with
            | nil => intro _ _ hm; cases hm
            | cons x xs ih =>
                intro r hr hm
                simp only [List.foldl_cons]
                rcases List.mem_cons.1 hm with heq | hrest
                · subst heq
                  exact foldl_bit_mono stepFn j idx hmono_fn hlen_fn xs (stepFn r c0)
                    (hlen_fn r c0 hr) (hit_c0 r hr)
                · exact ih (stepFn r x) (hlen_fn r x hr) hrest
          exact hfold_hit cands res hrlen hmem

/-! ### 4.3 Atom Vector Specs & Word Evaluators (`evalGluingWordMask`, `evalBowtieWordMask`, `evalMarkedWordMask`) -/

private theorem checkCapAtomBounds_orient (C : FastTangleExec.CapAtomSpec) (tau : Bool)
    (hB : checkCapAtomBounds C = true) :
    let Co := C.orient tau
    Co.mLocal ≤ Co.ringAdj.size ∧
    Co.mLocal ≤ Co.intAdj.size ∧
    Co.poleU < Co.mLocal ∧
    Co.poleV < Co.mLocal ∧
    (∀ a, a < Co.mLocal → ∀ t ∈ Co.ringAdj[a]!, t < Co.nRing) := by
  simp only [checkCapAtomBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Array.mem_toList_iff] at hB
  rcases hB with ⟨⟨⟨⟨hrs, his⟩, hpu⟩, hpv⟩, hadj⟩
  cases tau with
  | false =>
      dsimp only [FastTangleExec.CapAtomSpec.orient, Bool.not_false, ↓reduceIte]
      exact ⟨hrs, his, hpu, hpv, fun a ha t ht => (hadj a ha).1 t ht⟩
  | true =>
      simp only [FastTangleExec.CapAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simpa using hrs, his, hpv, hpu, fun a ha t ht => ?_⟩
      rw [getElem!_pos _ a (by simpa using Nat.lt_of_lt_of_le ha hrs), Array.getElem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := Array.mem_map.1 ht
      rw [← getElem!_pos C.ringAdj a (Nat.lt_of_lt_of_le ha hrs)] at ht0
      have := (hadj a ha).1 t0 ht0
      omega

private theorem checkBimodAtomBounds_orient (M : FastTangleExec.BimodAtomSpec) (tau : Bool)
    (hB : checkBimodAtomBounds M = true) :
    let Mo := M.orient tau
    Mo.mLocal ≤ Mo.topAdj.size ∧
    Mo.mLocal ≤ Mo.botAdj.size ∧
    Mo.mLocal ≤ Mo.intAdj.size ∧
    Mo.lu1 < Mo.mLocal ∧ Mo.lv1 < Mo.mLocal ∧
    Mo.lu2 < Mo.mLocal ∧ Mo.lv2 < Mo.mLocal ∧
    (∀ a, a < Mo.mLocal → ∀ t ∈ Mo.topAdj[a]!, t < Mo.nTop) ∧
    (∀ a, a < Mo.mLocal → ∀ t ∈ Mo.botAdj[a]!, t < Mo.nBot) := by
  simp only [checkBimodAtomBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Array.mem_toList_iff] at hB
  rcases hB with ⟨⟨⟨⟨⟨⟨⟨hts, hbs⟩, his⟩, hu1⟩, hv1⟩, hu2⟩, hv2⟩, hadj⟩
  cases tau with
  | false =>
      dsimp only [FastTangleExec.BimodAtomSpec.orient, Bool.not_false, ↓reduceIte]
      exact ⟨hts, hbs, his, hu1, hv1, hu2, hv2,
        fun a ha t ht => ((hadj a ha).1.1 t ht),
        fun a ha t ht => ((hadj a ha).1.2 t ht)⟩
  | true =>
      simp only [FastTangleExec.BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simpa using hbs, by simpa using hts, his, hv1, hu1, hv2, hu2,
        fun a ha t ht => ?_, fun a ha t ht => ?_⟩
      · rw [getElem!_pos _ a (by simpa using Nat.lt_of_lt_of_le ha hbs), Array.getElem_map] at ht
        obtain ⟨t0, ht0, rfl⟩ := Array.mem_map.1 ht
        rw [← getElem!_pos M.botAdj a (Nat.lt_of_lt_of_le ha hbs)] at ht0
        have := (hadj a ha).1.2 t0 ht0
        omega
      · rw [getElem!_pos _ a (by simpa using Nat.lt_of_lt_of_le ha hts), Array.getElem_map] at ht
        obtain ⟨t0, ht0, rfl⟩ := Array.mem_map.1 ht
        rw [← getElem!_pos M.topAdj a (Nat.lt_of_lt_of_le ha hts)] at ht0
        have := (hadj a ha).1.1 t0 ht0
        omega

private theorem capMaskVec_length (ctx : RingCtx) (C : FastTangleExec.CapAtomSpec) (tau : Bool)
    (ringMap : List Nat) (eqR eqI : List (Nat × Nat)) :
    (capMaskVec ctx C tau ringMap eqR eqI).length = 16 := by
  unfold capMaskVec
  rw [capDfs_length]; simp

private theorem capPinchVec_length (ctx : RingCtx) (C : FastTangleExec.CapAtomSpec) (tau : Bool)
    (ringMap : List Nat) :
    (capPinchVec ctx C tau ringMap).length = 4 := by
  unfold capPinchVec
  rw [capPinchDfs_length]; simp

private theorem capMaskVec_sound {r idx j : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (C : FastTangleExec.CapAtomSpec) (tau : Bool) (ringMap : Array Nat)
    (eqR eqI : List (Nat × Nat))
    (hB : checkCapAtomBounds C = true)
    (hrm_sz : ringMap.size = (C.orient tau).nRing)
    (hrm_lt : ∀ s, s < ringMap.size → ringMap[s]! < r)
    (hbit : ((capMaskVec (buildRingCtx r) C tau ringMap.toList eqR eqI).getD j 0).testBit idx = true) :
    let Co := C.toTE.orient tau
    let arcCode := TangleEngine.sliceCode Co.nRing (fun s => ringMap[s]!) (codeOfIdx r idx)
    j < 16 ∧
    ∃ cols : Nat → TangleEngine.Col4,
      (cols Co.poleU).val * 4 + (cols Co.poleV).val = j ∧
      TangleEngine.CapValidCol Co eqR eqI arcCode cols := by
  have hO := checkCapAtomBounds_orient C tau hB
  rcases hO with ⟨hrs, his, hpu, hpv, hring_lt⟩
  unfold capMaskVec at hbit
  have hrep0 : ((List.replicate 16 0).getD j 0).testBit idx = false := by
    rw [getD_replicate_zero]; simp
  obtain ⟨hj16, _, full, hflen, _, hflt, hpole, hfok⟩ :=
    capDfs_sound (C.orient tau).poleU (C.orient tau).poleV
      ((C.orient tau).intAdj.toList.map Array.toList) eqI
      (capForbid (buildRingCtx r).cm (buildRingCtx r).prop ringMap.toList eqR
        ((C.orient tau).ringAdj.toList.map Array.toList))
      j idx (C.orient tau).mLocal hpu hpv (C.orient tau).mLocal [] (buildRingCtx r).prop
      (List.replicate 16 0) (by simp) (by simp) (by simp) hrep0 hbit
  let cols : Nat → TangleEngine.Col4 := fun a =>
    if ha : a < (C.orient tau).mLocal then ⟨full.getD a 4, hflt a ha⟩ else 0
  have hcols_val : ∀ a (ha : a < (C.orient tau).mLocal), (cols a).val = full.getD a 4 :=
    fun a ha => by simp [cols, ha]
  have hCo : C.toTE.orient tau = (C.orient tau).toTE := FastTangleBridge.CapAtomSpec_orient_toTE C tau
  intro Co arcCode
  refine ⟨hj16, cols, ?_, ?_, ?_⟩
  · have hpu' : Co.poleU = (C.orient tau).poleU := by dsimp [Co]; rw [hCo]; rfl
    have hpv' : Co.poleV = (C.orient tau).poleV := by dsimp [Co]; rw [hCo]; rfl
    rw [hpu', hpv', hcols_val _ hpu, hcols_val _ hpv,
        ← getD_0_eq_getD_4 full _ (by omega), ← getD_0_eq_getD_4 full _ (by omega)]
    exact hpole
  · intro a ha t ht
    have hm_eq : Co.mLocal = (C.orient tau).mLocal := by dsimp [Co]; rw [hCo]; rfl
    have hra_eq : Co.ringAdj = (C.orient tau).ringAdj := by dsimp [Co]; rw [hCo]; rfl
    have hnr_eq : Co.nRing = (C.orient tau).nRing := by dsimp [Co]; rw [hCo]; rfl
    rw [hm_eq] at ha; rw [hra_eq] at ht
    have ha_ra : a < (C.orient tau).ringAdj.size := Nat.lt_of_lt_of_le ha hrs
    have hforb := (hfok a (Nat.zero_le a) ha).1
    have hlen_ra : a < ((C.orient tau).ringAdj.toList.map Array.toList).length := by simp [ha_ra]
    have hadj_lt : ∀ s ∈ ((C.orient tau).ringAdj.toList.map Array.toList).getD a [],
        ringMap.toList.getD s 0 < r := by
      rw [getD_toList_map_toList _ a ha_ra]
      intro s hs
      have hs_lt : s < (C.orient tau).nRing := hring_lt a ha s (Array.mem_toList_iff.1 hs)
      rw [getD_array_toList ringMap s 0 (by omega)]
      exact hrm_lt s (by omega)
    have htf := (testBit_capForbid hr hidx (hflt a ha) _ _ _ hlen_ra hadj_lt).1 hforb
    rw [getD_toList_map_toList _ a ha_ra] at htf
    have ht_lt : t < (C.orient tau).nRing := hring_lt a ha t ht
    have ht_mem : t ∈ ((C.orient tau).ringAdj[a]!).toList := Array.mem_toList_iff.2 ht
    have h1 := htf.2 t ht_mem
    rw [getD_array_toList ringMap t 0 (by omega)] at h1
    have hcol_arc : (TangleEngine.colFin arcCode t).val = colOfIdx idx (ringMap[t]!) := by
      show DCheck.col arcCode t = _
      dsimp only [arcCode]
      rw [TangleEngine.col_sliceCode _ _ _ t (by omega),
          col_codeOfIdx r idx _ (hrm_lt t (by omega))]
    exact ⟨fun hc => Fin.ext (by rw [hcol_arc, hcols_val a ha]; exact h1.1 hc),
           fun hc he => h1.2 hc (by have := congrArg Fin.val he; rwa [hcol_arc, hcols_val a ha] at this)⟩
  · intro a ha b hb hba
    have hm_eq : Co.mLocal = (C.orient tau).mLocal := by dsimp [Co]; rw [hCo]; rfl
    have hia_eq : Co.intAdj = (C.orient tau).intAdj := by dsimp [Co]; rw [hCo]; rfl
    rw [hm_eq] at ha; rw [hia_eq] at hb
    have ha_ia : a < (C.orient tau).intAdj.size := Nat.lt_of_lt_of_le ha his
    have hint := (hfok a (Nat.zero_le a) ha).2
    rw [getD_toList_map_toList _ a ha_ia] at hint
    have hb_mem : b ∈ ((C.orient tau).intAdj[a]!).toList := Array.mem_toList_iff.2 hb
    have hb_lt : b < (C.orient tau).mLocal := by omega
    have hbi := hint b hb_mem hba
    rw [symContainsPair_eq] at hbi
    exact ⟨fun hc => Fin.ext (by rw [hcols_val b hb_lt, hcols_val a ha]; exact hbi.1 hc),
           fun hc he => hbi.2 hc (by have := congrArg Fin.val he; rwa [hcols_val b hb_lt, hcols_val a ha] at this)⟩

private theorem capMaskVec_complete {r idx : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (hprop : (buildRingCtx r).prop.testBit idx = true)
    (C : FastTangleExec.CapAtomSpec) (tau : Bool) (ringMap : Array Nat)
    (eqR eqI : List (Nat × Nat))
    (hB : checkCapAtomBounds C = true)
    (hrm_sz : ringMap.size = (C.orient tau).nRing)
    (hrm_lt : ∀ s, s < ringMap.size → ringMap[s]! < r)
    (cols : Nat → TangleEngine.Col4)
    (hV : TangleEngine.CapValidCol (C.toTE.orient tau) eqR eqI
      (TangleEngine.sliceCode (C.toTE.orient tau).nRing (fun s => ringMap[s]!) (codeOfIdx r idx)) cols) :
    ((capMaskVec (buildRingCtx r) C tau ringMap.toList eqR eqI).getD
      ((cols (C.toTE.orient tau).poleU).val * 4 + (cols (C.toTE.orient tau).poleV).val) 0).testBit idx = true := by
  have hO := checkCapAtomBounds_orient C tau hB
  rcases hO with ⟨hrs, his, hpu, hpv, hring_lt⟩
  have hCo : C.toTE.orient tau = (C.orient tau).toTE := FastTangleBridge.CapAtomSpec_orient_toTE C tau
  have hpu' : (C.toTE.orient tau).poleU = (C.orient tau).poleU := by rw [hCo]; rfl
  have hpv' : (C.toTE.orient tau).poleV = (C.orient tau).poleV := by rw [hCo]; rfl
  rw [hpu', hpv']
  unfold capMaskVec
  refine capDfs_complete (C.orient tau).poleU (C.orient tau).poleV
    ((C.orient tau).intAdj.toList.map Array.toList) eqI
    (capForbid (buildRingCtx r).cm (buildRingCtx r).prop ringMap.toList eqR
      ((C.orient tau).ringAdj.toList.map Array.toList))
    idx (C.orient tau).mLocal cols hpu hpv (C.orient tau).mLocal [] (buildRingCtx r).prop
    (List.replicate 16 0) (by simp) (by simp) hprop (by simp) ?_
  intro a _ ha
  have hm_eq : (C.toTE.orient tau).mLocal = (C.orient tau).mLocal := by rw [hCo]; rfl
  have hra_eq : (C.toTE.orient tau).ringAdj = (C.orient tau).ringAdj := by rw [hCo]; rfl
  have hia_eq : (C.toTE.orient tau).intAdj = (C.orient tau).intAdj := by rw [hCo]; rfl
  have hnr_eq : (C.toTE.orient tau).nRing = (C.orient tau).nRing := by rw [hCo]; rfl
  have ha_ra : a < (C.orient tau).ringAdj.size := Nat.lt_of_lt_of_le ha hrs
  have ha_ia : a < (C.orient tau).intAdj.size := Nat.lt_of_lt_of_le ha his
  refine ⟨?_, ?_⟩
  · have hlen_ra : a < ((C.orient tau).ringAdj.toList.map Array.toList).length := by simp [ha_ra]
    have hadj_lt : ∀ s ∈ ((C.orient tau).ringAdj.toList.map Array.toList).getD a [],
        ringMap.toList.getD s 0 < r := by
      rw [getD_toList_map_toList _ a ha_ra]
      intro s hs
      have hs_lt : s < (C.orient tau).nRing := hring_lt a ha s (Array.mem_toList_iff.1 hs)
      rw [getD_array_toList ringMap s 0 (by omega)]
      exact hrm_lt s (by omega)
    rw [testBit_capForbid hr hidx (cols a).isLt _ _ _ hlen_ra hadj_lt]
    refine ⟨hprop, ?_⟩
    rw [getD_toList_map_toList _ a ha_ra]
    intro t ht_mem
    have ht : t ∈ (C.orient tau).ringAdj[a]! := Array.mem_toList_iff.1 ht_mem
    have ht_lt : t < (C.orient tau).nRing := hring_lt a ha t ht
    rw [getD_array_toList ringMap t 0 (by omega)]
    have hvt := hV.1 a (by omega) t (by rwa [hra_eq])
    have hcol_arc : (TangleEngine.colFin
        (TangleEngine.sliceCode (C.toTE.orient tau).nRing (fun s => ringMap[s]!) (codeOfIdx r idx)) t).val =
        colOfIdx idx (ringMap[t]!) := by
      show DCheck.col _ t = _
      rw [TangleEngine.col_sliceCode _ _ _ t (by omega),
          col_codeOfIdx r idx _ (hrm_lt t (by omega))]
    exact ⟨fun hc => by rw [← hcol_arc]; exact congrArg Fin.val (hvt.1 hc),
           fun hc he => hvt.2 hc (Fin.ext (by rw [hcol_arc]; exact he))⟩
  · rw [getD_toList_map_toList _ a ha_ia]
    intro b hb_mem hba
    have hb : b ∈ (C.orient tau).intAdj[a]! := Array.mem_toList_iff.1 hb_mem
    have hvb := hV.2 a (by omega) b (by rwa [hia_eq]) hba
    rw [symContainsPair_eq]
    exact ⟨fun hc => congrArg Fin.val (hvb.1 hc),
           fun hc he => hvb.2 hc (Fin.ext he)⟩

private theorem capPinchVec_sound {r idx j : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (C : FastTangleExec.CapAtomSpec) (tau : Bool) (ringMap : Array Nat)
    (hB : checkCapAtomBounds C = true)
    (hm3 : 3 ≤ (C.orient tau).mLocal)
    (hrm_sz : ringMap.size = (C.orient tau).nRing)
    (hrm_lt : ∀ s, s < ringMap.size → ringMap[s]! < r)
    (hbit : ((capPinchVec (buildRingCtx r) C tau ringMap.toList).getD j 0).testBit idx = true) :
    let Co := C.toTE.orient tau
    let arcCode := TangleEngine.sliceCode Co.nRing (fun s => ringMap[s]!) (codeOfIdx r idx)
    j < 4 ∧
    ∃ cols : Nat → TangleEngine.Col4,
      (cols 2).val = j ∧
      TangleEngine.CapValidCol Co [] [] arcCode cols := by
  have hO := checkCapAtomBounds_orient C tau hB
  rcases hO with ⟨hrs, his, _, _, hring_lt⟩
  unfold capPinchVec at hbit
  have hrep0 : ((List.replicate 4 0).getD j 0).testBit idx = false := by
    rw [getD_replicate_zero]; simp
  obtain ⟨hj4, _, full, hflen, _, hflt, hp2, hfok⟩ :=
    capPinchDfs_sound ((C.orient tau).intAdj.toList.map Array.toList)
      (capForbid (buildRingCtx r).cm (buildRingCtx r).prop ringMap.toList []
        ((C.orient tau).ringAdj.toList.map Array.toList))
      j idx (C.orient tau).mLocal hm3 (C.orient tau).mLocal [] (buildRingCtx r).prop
      (List.replicate 4 0) (by simp) (by simp) (by simp) hrep0 hbit
  let cols : Nat → TangleEngine.Col4 := fun a =>
    if ha : a < (C.orient tau).mLocal then ⟨full.getD a 4, hflt a ha⟩ else 0
  have hcols_val : ∀ a (ha : a < (C.orient tau).mLocal), (cols a).val = full.getD a 4 :=
    fun a ha => by simp [cols, ha]
  have hCo : C.toTE.orient tau = (C.orient tau).toTE := FastTangleBridge.CapAtomSpec_orient_toTE C tau
  intro Co arcCode
  refine ⟨hj4, cols, ?_, ?_, ?_⟩
  · rw [hcols_val 2 (by omega), ← getD_0_eq_getD_4 full 2 (by omega)]
    exact hp2
  · intro a ha t ht
    have hm_eq : Co.mLocal = (C.orient tau).mLocal := by dsimp [Co]; rw [hCo]; rfl
    have hra_eq : Co.ringAdj = (C.orient tau).ringAdj := by dsimp [Co]; rw [hCo]; rfl
    have hnr_eq : Co.nRing = (C.orient tau).nRing := by dsimp [Co]; rw [hCo]; rfl
    rw [hm_eq] at ha; rw [hra_eq] at ht
    have ha_ra : a < (C.orient tau).ringAdj.size := Nat.lt_of_lt_of_le ha hrs
    have hforb := (hfok a (Nat.zero_le a) ha).1
    have hlen_ra : a < ((C.orient tau).ringAdj.toList.map Array.toList).length := by simp [ha_ra]
    have hadj_lt : ∀ s ∈ ((C.orient tau).ringAdj.toList.map Array.toList).getD a [],
        ringMap.toList.getD s 0 < r := by
      rw [getD_toList_map_toList _ a ha_ra]
      intro s hs
      have hs_lt : s < (C.orient tau).nRing := hring_lt a ha s (Array.mem_toList_iff.1 hs)
      rw [getD_array_toList ringMap s 0 (by omega)]
      exact hrm_lt s (by omega)
    have htf := (testBit_capForbid hr hidx (hflt a ha) _ _ _ hlen_ra hadj_lt).1 hforb
    rw [getD_toList_map_toList _ a ha_ra] at htf
    have ht_lt : t < (C.orient tau).nRing := hring_lt a ha t ht
    have ht_mem : t ∈ ((C.orient tau).ringAdj[a]!).toList := Array.mem_toList_iff.2 ht
    have h1 := htf.2 t ht_mem
    rw [getD_array_toList ringMap t 0 (by omega)] at h1
    have hcol_arc : (TangleEngine.colFin arcCode t).val = colOfIdx idx (ringMap[t]!) := by
      show DCheck.col arcCode t = _
      dsimp only [arcCode]
      rw [TangleEngine.col_sliceCode _ _ _ t (by omega),
          col_codeOfIdx r idx _ (hrm_lt t (by omega))]
    exact ⟨fun hc => by simp at hc,
           fun _ he => h1.2 rfl (by have := congrArg Fin.val he; rwa [hcol_arc, hcols_val a ha] at this)⟩
  · intro a ha b hb hba
    have hm_eq : Co.mLocal = (C.orient tau).mLocal := by dsimp [Co]; rw [hCo]; rfl
    have hia_eq : Co.intAdj = (C.orient tau).intAdj := by dsimp [Co]; rw [hCo]; rfl
    rw [hm_eq] at ha; rw [hia_eq] at hb
    have ha_ia : a < (C.orient tau).intAdj.size := Nat.lt_of_lt_of_le ha his
    have hint := (hfok a (Nat.zero_le a) ha).2
    rw [getD_toList_map_toList _ a ha_ia] at hint
    have hb_mem : b ∈ ((C.orient tau).intAdj[a]!).toList := Array.mem_toList_iff.2 hb
    have hb_lt : b < (C.orient tau).mLocal := by omega
    exact ⟨fun hc => by simp at hc,
           fun _ he => hint b hb_mem hba (by have := congrArg Fin.val he; rwa [hcols_val b hb_lt, hcols_val a ha] at this)⟩

private theorem mem_zipIdx_iff :
    ∀ (xs : List Nat) (start cur1 j1 : Nat),
      (cur1, j1) ∈ xs.zipIdx start ↔
        ∃ off, off < xs.length ∧ j1 = start + off ∧ cur1 = xs.getD off 0
  | [], _, _, _ => by simp
  | x :: xs, start, cur1, j1 => by
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, mem_zipIdx_iff xs (start + 1)]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨off, hoff, rfl, rfl⟩)
        · exact ⟨0, Nat.zero_lt_succ _, by omega, rfl⟩
        · exact ⟨off + 1, Nat.succ_lt_succ hoff, by omega, rfl⟩
      · rintro ⟨_ | off, hoff, rfl, rfl⟩
        · exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr ⟨off, Nat.lt_of_succ_lt_succ hoff, by omega, rfl⟩

private theorem bimodStepVec_length (ctx : RingCtx) (M : FastTangleExec.BimodAtomSpec) (tau : Bool)
    (topMap botMap : List Nat) (inMask : List Nat) (eqT eqB eqI : List (Nat × Nat)) :
    (bimodStepVec ctx M tau topMap botMap inMask eqT eqB eqI).length = 16 := by
  unfold bimodStepVec
  exact foldl_bit_length _ 16
    (fun r p hr => by
      rcases p with ⟨cur1, idx1⟩
      dsimp only; split
      · exact hr
      · rw [bimodDfs_length]; exact hr)
    _ (List.replicate 16 0) (by simp)

private theorem bimodStepVec_sound {r idx j2 : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (M : FastTangleExec.BimodAtomSpec) (tau : Bool) (topMap botMap : Array Nat)
    (inMask : List Nat) (eqT eqB eqI : List (Nat × Nat))
    (hin_len : inMask.length = 16)
    (hB : checkBimodAtomBounds M = true)
    (htm_sz : topMap.size = (M.orient tau).nTop)
    (hbm_sz : botMap.size = (M.orient tau).nBot)
    (htm_lt : ∀ s, s < topMap.size → topMap[s]! < r)
    (hbm_lt : ∀ s, s < botMap.size → botMap[s]! < r)
    (hbit : ((bimodStepVec (buildRingCtx r) M tau topMap.toList botMap.toList inMask eqT eqB eqI).getD j2 0).testBit idx = true) :
    let Mo := M.toTE.orient tau
    let topCode := TangleEngine.sliceCode Mo.nTop (fun s => topMap[s]!) (codeOfIdx r idx)
    let botCode := TangleEngine.sliceCode Mo.nBot (fun s => botMap[s]!) (codeOfIdx r idx)
    j2 < 16 ∧
    ∃ (j1 : Nat) (cols : Nat → TangleEngine.Col4),
      j1 < 16 ∧
      (inMask.getD j1 0).testBit idx = true ∧
      (cols Mo.lu1).val * 4 + (cols Mo.lv1).val = j1 ∧
      (cols Mo.lu2).val * 4 + (cols Mo.lv2).val = j2 ∧
      TangleEngine.BimodValidCol Mo eqT eqB eqI topCode botCode cols := by
  have hO := checkBimodAtomBounds_orient M tau hB
  rcases hO with ⟨hts, hbs, his, hu1, hv1, hu2, hv2, htop_lt, hbot_lt⟩
  unfold bimodStepVec at hbit
  let Mo0 := M.orient tau
  let forbid := bimodForbid (buildRingCtx r).cm (buildRingCtx r).prop topMap.toList botMap.toList
    eqT eqB (Mo0.topAdj.toList.map Array.toList) (Mo0.botAdj.toList.map Array.toList)
  let intAdjL := Mo0.intAdj.toList.map Array.toList
  let outerFn := fun (outAcc : List Nat) (p : Nat × Nat) =>
    let (cur1, idx1) := p
    if cur1 == 0 then outAcc
    else bimodDfs Mo0.lu1 Mo0.lv1 Mo0.lu2 Mo0.lv2 (idx1 / 4) (idx1 % 4) intAdjL eqI forbid Mo0.mLocal [] cur1 outAcc
  have hlen_fn : ∀ rAcc p, rAcc.length = 16 → (outerFn rAcc p).length = 16 := by
    intro rAcc p hrAcc; rcases p with ⟨cur1, idx1⟩; dsimp only [outerFn]; split
    · exact hrAcc
    · rw [bimodDfs_length]; exact hrAcc
  have hrep0 : ((List.replicate 16 0).getD j2 0).testBit idx = false := by
    rw [getD_replicate_zero]; simp
  obtain ⟨⟨cur1, j1⟩, hmem_zip, rAcc, hrAcc, hf0, ht1⟩ :=
    foldl_bit_witness outerFn 16 j2 idx hlen_fn inMask.zipIdx (List.replicate 16 0) (by simp) hrep0 hbit
  obtain ⟨off, hoff, rfl, hcur1_eq⟩ := (mem_zipIdx_iff inMask 0 cur1 j1).1 hmem_zip
  simp only [Nat.zero_add] at *
  have hj1_lt : off < 16 := by omega
  dsimp only [outerFn] at ht1
  split at ht1
  · rw [hf0] at ht1; cases ht1
  · obtain ⟨hj2_lt, hcur1_bit, full, hflen, _, hflt, hpole2, hfu1, hfv1, hfok⟩ :=
      bimodDfs_sound Mo0.lu1 Mo0.lv1 Mo0.lu2 Mo0.lv2 (off / 4) (off % 4) intAdjL eqI forbid
        j2 idx Mo0.mLocal hu1 hv1 hu2 hv2 (by omega) (by omega)
        Mo0.mLocal [] cur1 rAcc (by simp) hrAcc (by simp) hf0 ht1
    let cols : Nat → TangleEngine.Col4 := fun a =>
      if ha : a < Mo0.mLocal then ⟨full.getD a 4, hflt a ha⟩ else 0
    have hcols_val : ∀ a (ha : a < Mo0.mLocal), (cols a).val = full.getD a 4 :=
      fun a ha => by simp [cols, ha]
    have hMo : M.toTE.orient tau = (M.orient tau).toTE := FastTangleBridge.BimodAtomSpec_orient_toTE M tau
    let Mo := M.toTE.orient tau
    let topCode := TangleEngine.sliceCode Mo.nTop (fun s => topMap[s]!) (codeOfIdx r idx)
    let botCode := TangleEngine.sliceCode Mo.nBot (fun s => botMap[s]!) (codeOfIdx r idx)
    refine ⟨hj2_lt, off, cols, hj1_lt, hcur1_eq ▸ hcur1_bit, ?_, ?_, ?_, ?_, ?_⟩
    · have hu1' : Mo.lu1 = Mo0.lu1 := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      have hv1' : Mo.lv1 = Mo0.lv1 := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      rw [hu1', hv1', hcols_val _ hu1, hcols_val _ hv1, hfu1 (Nat.zero_le _), hfv1 (Nat.zero_le _)]
      omega
    · have hu2' : Mo.lu2 = Mo0.lu2 := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      have hv2' : Mo.lv2 = Mo0.lv2 := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      dsimp only [Mo0] at hflen
      rw [hu2', hv2', hcols_val _ hu2, hcols_val _ hv2,
          ← getD_0_eq_getD_4 full _ (by omega), ← getD_0_eq_getD_4 full _ (by omega)]
      exact hpole2
    · intro a ha t ht
      have hm_eq : Mo.mLocal = Mo0.mLocal := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      have hta_eq : Mo.topAdj = Mo0.topAdj := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      have hnt_eq : Mo.nTop = Mo0.nTop := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      rw [hm_eq] at ha; rw [hta_eq] at ht
      have ha_ta : a < Mo0.topAdj.size := Nat.lt_of_lt_of_le ha hts
      have ha_ba : a < Mo0.botAdj.size := Nat.lt_of_lt_of_le ha hbs
      have hforb := (hfok a (Nat.zero_le a) ha).1
      have hlen_ta : a < (Mo0.topAdj.toList.map Array.toList).length := by simp [ha_ta]
      have hlen_ba : a < (Mo0.botAdj.toList.map Array.toList).length := by simp [ha_ba]
      have hTop_lt : ∀ s ∈ (Mo0.topAdj.toList.map Array.toList).getD a [], topMap.toList.getD s 0 < r := by
        rw [getD_toList_map_toList _ a ha_ta]
        intro s hs; have hst : s < (M.orient tau).nTop := htop_lt a ha s (Array.mem_toList_iff.1 hs)
        rw [getD_array_toList topMap s 0 (by omega)]; exact htm_lt s (by omega)
      have hBot_lt : ∀ s ∈ (Mo0.botAdj.toList.map Array.toList).getD a [], botMap.toList.getD s 0 < r := by
        rw [getD_toList_map_toList _ a ha_ba]
        intro s hs; have hsb : s < (M.orient tau).nBot := hbot_lt a ha s (Array.mem_toList_iff.1 hs)
        rw [getD_array_toList botMap s 0 (by omega)]; exact hbm_lt s (by omega)
      have hbf := (testBit_bimodForbid hr hidx (hflt a ha) _ _ _ _ _ _ hlen_ta hlen_ba hTop_lt hBot_lt).1 hforb
      rw [getD_toList_map_toList _ a ha_ta] at hbf
      have ht_lt : t < (M.orient tau).nTop := htop_lt a ha t ht
      have ht_mem : t ∈ (Mo0.topAdj[a]!).toList := Array.mem_toList_iff.2 ht
      have h1 := hbf.2.1 t ht_mem
      rw [getD_array_toList topMap t 0 (by omega)] at h1
      have hcol_top : (TangleEngine.colFin topCode t).val = colOfIdx idx (topMap[t]!) := by
        show DCheck.col topCode t = _
        dsimp only [topCode]
        rw [TangleEngine.col_sliceCode _ _ _ t (by rw [hnt_eq]; exact ht_lt),
            col_codeOfIdx r idx _ (htm_lt t (by omega))]
      exact ⟨fun hc => Fin.ext (by rw [hcol_top, hcols_val a ha]; exact h1.1 hc),
             fun hc he => h1.2 hc (by have := congrArg Fin.val he; rwa [hcol_top, hcols_val a ha] at this)⟩
    · intro a ha t ht
      have hm_eq : Mo.mLocal = Mo0.mLocal := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      have hba_eq : Mo.botAdj = Mo0.botAdj := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      have hnb_eq : Mo.nBot = Mo0.nBot := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      rw [hm_eq] at ha; rw [hba_eq] at ht
      have ha_ta : a < Mo0.topAdj.size := Nat.lt_of_lt_of_le ha hts
      have ha_ba : a < Mo0.botAdj.size := Nat.lt_of_lt_of_le ha hbs
      have hforb := (hfok a (Nat.zero_le a) ha).1
      have hlen_ta : a < (Mo0.topAdj.toList.map Array.toList).length := by simp [ha_ta]
      have hlen_ba : a < (Mo0.botAdj.toList.map Array.toList).length := by simp [ha_ba]
      have hTop_lt : ∀ s ∈ (Mo0.topAdj.toList.map Array.toList).getD a [], topMap.toList.getD s 0 < r := by
        rw [getD_toList_map_toList _ a ha_ta]
        intro s hs; have hst : s < (M.orient tau).nTop := htop_lt a ha s (Array.mem_toList_iff.1 hs)
        rw [getD_array_toList topMap s 0 (by omega)]; exact htm_lt s (by omega)
      have hBot_lt : ∀ s ∈ (Mo0.botAdj.toList.map Array.toList).getD a [], botMap.toList.getD s 0 < r := by
        rw [getD_toList_map_toList _ a ha_ba]
        intro s hs; have hsb : s < (M.orient tau).nBot := hbot_lt a ha s (Array.mem_toList_iff.1 hs)
        rw [getD_array_toList botMap s 0 (by omega)]; exact hbm_lt s (by omega)
      have hbf := (testBit_bimodForbid hr hidx (hflt a ha) _ _ _ _ _ _ hlen_ta hlen_ba hTop_lt hBot_lt).1 hforb
      rw [getD_toList_map_toList _ a ha_ba] at hbf
      have ht_lt : t < (M.orient tau).nBot := hbot_lt a ha t ht
      have ht_mem : t ∈ (Mo0.botAdj[a]!).toList := Array.mem_toList_iff.2 ht
      have h1 := hbf.2.2 t ht_mem
      rw [getD_array_toList botMap t 0 (by omega)] at h1
      have hcol_bot : (TangleEngine.colFin botCode t).val = colOfIdx idx (botMap[t]!) := by
        show DCheck.col botCode t = _
        dsimp only [botCode]
        rw [TangleEngine.col_sliceCode _ _ _ t (by rw [hnb_eq]; exact ht_lt),
            col_codeOfIdx r idx _ (hbm_lt t (by omega))]
      exact ⟨fun hc => Fin.ext (by rw [hcol_bot, hcols_val a ha]; exact h1.1 hc),
             fun hc he => h1.2 hc (by have := congrArg Fin.val he; rwa [hcol_bot, hcols_val a ha] at this)⟩
    · intro a ha b hb hba
      have hm_eq : Mo.mLocal = Mo0.mLocal := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      have hia_eq : Mo.intAdj = Mo0.intAdj := by dsimp [Mo, Mo0]; rw [hMo]; rfl
      rw [hm_eq] at ha; rw [hia_eq] at hb
      have ha_ia : a < Mo0.intAdj.size := Nat.lt_of_lt_of_le ha his
      have hint := (hfok a (Nat.zero_le a) ha).2
      rw [getD_toList_map_toList _ a ha_ia] at hint
      have hb_mem : b ∈ (Mo0.intAdj[a]!).toList := Array.mem_toList_iff.2 hb
      have hb_lt : b < Mo0.mLocal := by omega
      have hbi := hint b hb_mem hba
      rw [symContainsPair_eq] at hbi
      exact ⟨fun hc => Fin.ext (by rw [hcols_val b hb_lt, hcols_val a ha]; exact hbi.1 hc),
             fun hc he => hbi.2 hc (by have := congrArg Fin.val he; rwa [hcols_val b hb_lt, hcols_val a ha] at this)⟩

private theorem bimodStepVec_complete {r idx : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (hprop : (buildRingCtx r).prop.testBit idx = true)
    (M : FastTangleExec.BimodAtomSpec) (tau : Bool) (topMap botMap : Array Nat)
    (inMask : List Nat) (eqT eqB eqI : List (Nat × Nat))
    (hin_len : inMask.length = 16)
    (hB : checkBimodAtomBounds M = true)
    (htm_sz : topMap.size = (M.orient tau).nTop)
    (hbm_sz : botMap.size = (M.orient tau).nBot)
    (htm_lt : ∀ s, s < topMap.size → topMap[s]! < r)
    (hbm_lt : ∀ s, s < botMap.size → botMap[s]! < r)
    (cols : Nat → TangleEngine.Col4)
    (hin_hit : (inMask.getD ((cols (M.toTE.orient tau).lu1).val * 4 + (cols (M.toTE.orient tau).lv1).val) 0).testBit idx = true)
    (hV : TangleEngine.BimodValidCol (M.toTE.orient tau) eqT eqB eqI
      (TangleEngine.sliceCode (M.toTE.orient tau).nTop (fun s => topMap[s]!) (codeOfIdx r idx))
      (TangleEngine.sliceCode (M.toTE.orient tau).nBot (fun s => botMap[s]!) (codeOfIdx r idx)) cols) :
    ((bimodStepVec (buildRingCtx r) M tau topMap.toList botMap.toList inMask eqT eqB eqI).getD
      ((cols (M.toTE.orient tau).lu2).val * 4 + (cols (M.toTE.orient tau).lv2).val) 0).testBit idx = true := by
  have hO := checkBimodAtomBounds_orient M tau hB
  rcases hO with ⟨hts, hbs, his, hu1, hv1, hu2, hv2, htop_lt, hbot_lt⟩
  have hMo : M.toTE.orient tau = (M.orient tau).toTE := FastTangleBridge.BimodAtomSpec_orient_toTE M tau
  let Mo0 := M.orient tau
  have hu1' : (M.toTE.orient tau).lu1 = Mo0.lu1 := by dsimp [Mo0]; rw [hMo]; rfl
  have hv1' : (M.toTE.orient tau).lv1 = Mo0.lv1 := by dsimp [Mo0]; rw [hMo]; rfl
  have hu2' : (M.toTE.orient tau).lu2 = Mo0.lu2 := by dsimp [Mo0]; rw [hMo]; rfl
  have hv2' : (M.toTE.orient tau).lv2 = Mo0.lv2 := by dsimp [Mo0]; rw [hMo]; rfl
  rw [hu1', hv1'] at hin_hit
  rw [hu2', hv2']
  unfold bimodStepVec
  let forbid := bimodForbid (buildRingCtx r).cm (buildRingCtx r).prop topMap.toList botMap.toList
    eqT eqB (Mo0.topAdj.toList.map Array.toList) (Mo0.botAdj.toList.map Array.toList)
  let intAdjL := Mo0.intAdj.toList.map Array.toList
  let j1 := (cols Mo0.lu1).val * 4 + (cols Mo0.lv1).val
  let j2 := (cols Mo0.lu2).val * 4 + (cols Mo0.lv2).val
  let cur1 := inMask.getD j1 0
  let outerFn := fun (outAcc : List Nat) (p : Nat × Nat) =>
    let (c1, idx1) := p
    if c1 == 0 then outAcc
    else bimodDfs Mo0.lu1 Mo0.lv1 Mo0.lu2 Mo0.lv2 (idx1 / 4) (idx1 % 4) intAdjL eqI forbid Mo0.mLocal [] c1 outAcc
  have hlen_fn : ∀ rAcc p, rAcc.length = 16 → (outerFn rAcc p).length = 16 := by
    intro rAcc p hrAcc; rcases p with ⟨c1, idx1⟩; dsimp only [outerFn]; split
    · exact hrAcc
    · rw [bimodDfs_length]; exact hrAcc
  have hmono_fn : ∀ rAcc p, rAcc.length = 16 → (rAcc.getD j2 0).testBit idx = true →
      ((outerFn rAcc p).getD j2 0).testBit idx = true := by
    intro rAcc p _ hrAcc; rcases p with ⟨c1, idx1⟩; dsimp only [outerFn]; split
    · exact hrAcc
    · exact bimodDfs_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrAcc
  have hj1_lt : j1 < inMask.length := by
    rw [hin_len]; have := (cols Mo0.lu1).isLt; have := (cols Mo0.lv1).isLt; dsimp only [j1]; omega
  have hmem_p : (cur1, j1) ∈ inMask.zipIdx :=
    (mem_zipIdx_iff inMask 0 cur1 j1).2 ⟨j1, hj1_lt, by omega, rfl⟩
  have hit_p : ∀ rAcc : List Nat, rAcc.length = 16 → ((outerFn rAcc (cur1, j1)).getD j2 0).testBit idx = true := by
    intro rAcc hrAcc
    dsimp only [outerFn]
    have hcur1_ne : (cur1 == 0) = false := by
      cases h : cur1 == 0
      · rfl
      · have heq := beq_iff_eq.1 h; dsimp only [cur1, j1] at heq; rw [heq] at hin_hit; simp at hin_hit
    rw [hcur1_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdiv : j1 / 4 = (cols Mo0.lu1).val := by
      have := (cols Mo0.lu1).isLt; have := (cols Mo0.lv1).isLt; dsimp only [j1]; omega
    have hmod : j1 % 4 = (cols Mo0.lv1).val := by
      have := (cols Mo0.lu1).isLt; have := (cols Mo0.lv1).isLt; dsimp only [j1]; omega
    rw [hdiv, hmod]
    refine bimodDfs_complete Mo0.lu1 Mo0.lv1 Mo0.lu2 Mo0.lv2 intAdjL eqI forbid idx Mo0.mLocal
      cols hu2 hv2 Mo0.mLocal [] cur1 rAcc (by simp) hrAcc hin_hit (by simp) ?_
    intro a _ ha
    have hm_eq : (M.toTE.orient tau).mLocal = Mo0.mLocal := by dsimp [Mo0]; rw [hMo]; rfl
    have hta_eq : (M.toTE.orient tau).topAdj = Mo0.topAdj := by dsimp [Mo0]; rw [hMo]; rfl
    have hba_eq : (M.toTE.orient tau).botAdj = Mo0.botAdj := by dsimp [Mo0]; rw [hMo]; rfl
    have hia_eq : (M.toTE.orient tau).intAdj = Mo0.intAdj := by dsimp [Mo0]; rw [hMo]; rfl
    have hnt_eq : (M.toTE.orient tau).nTop = (M.orient tau).nTop := by rw [hMo]; rfl
    have hnb_eq : (M.toTE.orient tau).nBot = (M.orient tau).nBot := by rw [hMo]; rfl
    have ha_ta : a < Mo0.topAdj.size := Nat.lt_of_lt_of_le ha hts
    have ha_ba : a < Mo0.botAdj.size := Nat.lt_of_lt_of_le ha hbs
    have ha_ia : a < Mo0.intAdj.size := Nat.lt_of_lt_of_le ha his
    refine ⟨?_, ?_⟩
    · have hlen_ta : a < (Mo0.topAdj.toList.map Array.toList).length := by simp [ha_ta]
      have hlen_ba : a < (Mo0.botAdj.toList.map Array.toList).length := by simp [ha_ba]
      have hTop_lt : ∀ s ∈ (Mo0.topAdj.toList.map Array.toList).getD a [], topMap.toList.getD s 0 < r := by
        rw [getD_toList_map_toList _ a ha_ta]
        intro s hs; have hst : s < (M.orient tau).nTop := htop_lt a ha s (Array.mem_toList_iff.1 hs)
        rw [getD_array_toList topMap s 0 (by omega)]; exact htm_lt s (by omega)
      have hBot_lt : ∀ s ∈ (Mo0.botAdj.toList.map Array.toList).getD a [], botMap.toList.getD s 0 < r := by
        rw [getD_toList_map_toList _ a ha_ba]
        intro s hs; have hsb : s < (M.orient tau).nBot := hbot_lt a ha s (Array.mem_toList_iff.1 hs)
        rw [getD_array_toList botMap s 0 (by omega)]; exact hbm_lt s (by omega)
      rw [testBit_bimodForbid hr hidx (cols a).isLt _ _ _ _ _ _ hlen_ta hlen_ba hTop_lt hBot_lt]
      refine ⟨hprop, ?_, ?_⟩
      · rw [getD_toList_map_toList _ a ha_ta]
        intro t ht_mem
        have ht : t ∈ Mo0.topAdj[a]! := Array.mem_toList_iff.1 ht_mem
        have ht_lt : t < (M.orient tau).nTop := htop_lt a ha t ht
        rw [getD_array_toList topMap t 0 (by omega)]
        have hvt := hV.1 a (by omega) t (by rwa [hta_eq])
        have hcol_top : (TangleEngine.colFin
            (TangleEngine.sliceCode (M.toTE.orient tau).nTop (fun s => topMap[s]!) (codeOfIdx r idx)) t).val =
            colOfIdx idx (topMap[t]!) := by
          show DCheck.col _ t = _
          rw [TangleEngine.col_sliceCode _ _ _ t (by omega), col_codeOfIdx r idx _ (htm_lt t (by omega))]
        exact ⟨fun hc => by rw [← hcol_top]; exact congrArg Fin.val (hvt.1 hc),
               fun hc he => hvt.2 hc (Fin.ext (by rw [hcol_top]; exact he))⟩
      · rw [getD_toList_map_toList _ a ha_ba]
        intro t ht_mem
        have ht : t ∈ Mo0.botAdj[a]! := Array.mem_toList_iff.1 ht_mem
        have ht_lt : t < (M.orient tau).nBot := hbot_lt a ha t ht
        rw [getD_array_toList botMap t 0 (by omega)]
        have hvb := hV.2.1 a (by omega) t (by rwa [hba_eq])
        have hcol_bot : (TangleEngine.colFin
            (TangleEngine.sliceCode (M.toTE.orient tau).nBot (fun s => botMap[s]!) (codeOfIdx r idx)) t).val =
            colOfIdx idx (botMap[t]!) := by
          show DCheck.col _ t = _
          rw [TangleEngine.col_sliceCode _ _ _ t (by omega), col_codeOfIdx r idx _ (hbm_lt t (by omega))]
        exact ⟨fun hc => by rw [← hcol_bot]; exact congrArg Fin.val (hvb.1 hc),
               fun hc he => hvb.2 hc (Fin.ext (by rw [hcol_bot]; exact he))⟩
    · dsimp only [intAdjL]
      rw [getD_toList_map_toList _ a ha_ia]
      intro b hb_mem hba
      have hb : b ∈ Mo0.intAdj[a]! := Array.mem_toList_iff.1 hb_mem
      have hvbi := hV.2.2 a (by omega) b (by rwa [hia_eq]) hba
      rw [symContainsPair_eq]
      exact ⟨fun hc => congrArg Fin.val (hvbi.1 hc),
             fun hc he => hvbi.2 hc (Fin.ext he)⟩
  have hfold_hit : ∀ (ps : List (Nat × Nat)) (rAcc : List Nat),
      rAcc.length = 16 → (cur1, j1) ∈ ps → ((ps.foldl outerFn rAcc).getD j2 0).testBit idx = true := by
    intro ps
    induction ps with
    | nil => intro _ _ hm; cases hm
    | cons p ps ih =>
        intro rAcc hrAcc hm
        simp only [List.foldl_cons]
        rcases List.mem_cons.1 hm with heq | hrest
        · subst heq
          exact foldl_bit_mono outerFn j2 idx hmono_fn hlen_fn ps
            (outerFn rAcc (cur1, j1)) (hlen_fn rAcc (cur1, j1) hrAcc) (hit_p rAcc hrAcc)
        · exact ih (outerFn rAcc p) (hlen_fn rAcc p hrAcc) hrest
  exact hfold_hit inMask.zipIdx (List.replicate 16 0) (by simp) hmem_p

/-! ### 4.4 Word-Level Soundness & Completeness (`evalGluingWordMask`, `evalBowtieWordMask`, `evalMarkedWordMask`) -/

private theorem array_getD_eq_getElem! {α : Type} [Inhabited α] (arr : Array α) (i : Nat)
    (hi : i < arr.size) : arr.getD i default = arr[i]! := by
  simp [Array.getD, hi]

private theorem list_drop_succ {α : Type} [Inhabited α] :
    ∀ (xs : List α) (off : Nat), off < xs.length →
      xs.drop off = xs.getD off default :: xs.drop (off + 1)
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: xs, off + 1, h => list_drop_succ xs off (Nat.lt_of_succ_lt_succ h)

private theorem array_toList_drop_succ {α : Type} [Inhabited α] (arr : Array α) (off : Nat)
    (hoff : off < arr.size) :
    arr.toList.drop off = arr[off]! :: arr.toList.drop (off + 1) := by
  rw [list_drop_succ arr.toList off (by simpa using hoff), getD_array_toList arr off default hoff]

private theorem foldGluingMids_drop (ctx : RingCtx) (dict : FastTangleExec.PrimeDict)
    (mids : Array (Nat × Bool)) (tms bms : Array (Array Nat))
    (htms : tms.size = mids.size) (hbms : bms.size = mids.size) :
    ∀ (rem off : Nat) (mask : List Nat),
      off + rem = mids.size →
      foldGluingMids ctx dict (mids.toList.drop off) (tms.toList.drop off) (bms.toList.drop off) mask =
        (List.range' off rem).foldl (fun m i =>
          let (mIdx, mTau) := mids[i]!
          let M := dict.bimods.getD mIdx default
          bimodStepVec ctx M mTau (tms[i]!).toList (bms[i]!).toList m [] [] []) mask
  | 0, off, mask, hsz => by
      have hoff : off = mids.size := by omega
      subst hoff
      have hd : mids.toList.drop mids.size = [] := by simp
      rw [hd]; rfl
  | rem + 1, off, mask, hsz => by
      have hoff : off < mids.size := by omega
      rw [array_toList_drop_succ mids off hoff,
          array_toList_drop_succ tms off (by omega),
          array_toList_drop_succ bms off (by omega)]
      rcases hm : mids[off]! with ⟨mIdx, mTau⟩
      simp only [foldGluingMids, List.range'_succ, List.foldl_cons, hm]
      exact foldGluingMids_drop ctx dict mids tms bms htms hbms rem (off + 1) _ (by omega)

private theorem foldGluingMids_eq_foldl (ctx : RingCtx) (dict : FastTangleExec.PrimeDict)
    (mids : Array (Nat × Bool)) (tms bms : Array (Array Nat))
    (htms : tms.size = mids.size) (hbms : bms.size = mids.size) (mask : List Nat) :
    foldGluingMids ctx dict mids.toList tms.toList bms.toList mask =
      (List.range mids.size).foldl (fun m i =>
        let (mIdx, mTau) := mids[i]!
        let M := dict.bimods.getD mIdx default
        bimodStepVec ctx M mTau (tms[i]!).toList (bms[i]!).toList m [] [] []) mask := by
  rw [List.range_eq_range']
  simpa using foldGluingMids_drop ctx dict mids tms bms htms hbms mids.size 0 mask (Nat.zero_add _)

private theorem foldMarkedMids_drop (ctx : RingCtx) (dict : FastTangleExec.PrimeDict)
    (mids : Array (Nat × Bool)) (tms bms : Array (Array Nat))
    (eqTs eqBs eqIs : Array (List (Nat × Nat)))
    (htms : tms.size = mids.size) (hbms : bms.size = mids.size)
    (heqT : eqTs.size = mids.size) (heqB : eqBs.size = mids.size) (heqI : eqIs.size = mids.size) :
    ∀ (rem off : Nat) (mask : List Nat),
      off + rem = mids.size →
      foldMarkedMids ctx dict (mids.toList.drop off) (tms.toList.drop off) (bms.toList.drop off)
        (eqTs.toList.drop off) (eqBs.toList.drop off) (eqIs.toList.drop off) mask =
        (List.range' off rem).foldl (fun m i =>
          let (mIdx, mTau) := mids[i]!
          let M := dict.bimods.getD mIdx default
          bimodStepVec ctx M mTau (tms[i]!).toList (bms[i]!).toList m
            (eqTs[i]!) (eqBs[i]!) (eqIs[i]!)) mask
  | 0, off, mask, hsz => by
      have hoff : off = mids.size := by omega
      subst hoff
      have hd : mids.toList.drop mids.size = [] := by simp
      rw [hd]; rfl
  | rem + 1, off, mask, hsz => by
      have hoff : off < mids.size := by omega
      rw [array_toList_drop_succ mids off hoff,
          array_toList_drop_succ tms off (by omega),
          array_toList_drop_succ bms off (by omega),
          array_toList_drop_succ eqTs off (by omega),
          array_toList_drop_succ eqBs off (by omega),
          array_toList_drop_succ eqIs off (by omega)]
      rcases hm : mids[off]! with ⟨mIdx, mTau⟩
      simp only [foldMarkedMids, List.range'_succ, List.foldl_cons, hm]
      exact foldMarkedMids_drop ctx dict mids tms bms eqTs eqBs eqIs
        htms hbms heqT heqB heqI rem (off + 1) _ (by omega)

private theorem foldMarkedMids_eq_foldl (ctx : RingCtx) (dict : FastTangleExec.PrimeDict)
    (mids : Array (Nat × Bool)) (tms bms : Array (Array Nat))
    (eqTs eqBs eqIs : Array (List (Nat × Nat)))
    (htms : tms.size = mids.size) (hbms : bms.size = mids.size)
    (heqT : eqTs.size = mids.size) (heqB : eqBs.size = mids.size) (heqI : eqIs.size = mids.size)
    (mask : List Nat) :
    foldMarkedMids ctx dict mids.toList tms.toList bms.toList
      eqTs.toList eqBs.toList eqIs.toList mask =
      (List.range mids.size).foldl (fun m i =>
        let (mIdx, mTau) := mids[i]!
        let M := dict.bimods.getD mIdx default
        bimodStepVec ctx M mTau (tms[i]!).toList (bms[i]!).toList m
          (eqTs[i]!) (eqBs[i]!) (eqIs[i]!)) mask := by
  rw [List.range_eq_range']
  simpa using foldMarkedMids_drop ctx dict mids tms bms eqTs eqBs eqIs
    htms hbms heqT heqB heqI mids.size 0 mask (Nat.zero_add _)

private theorem checkRingEdgeInSlotFrom_spec' (minX : Nat) (intMap ringMap : Array Nat)
    (ringAdj : Array (Array Nat)) (mLocal nRing k a t : Nat) (lam : Nat → Nat)
    (cols : Nat → TangleEngine.Col4)
    (hsz : intMap.size = mLocal)
    (hl : ∀ x, minX ≤ x → x < mLocal → lam (intMap[x]!) = (cols x).val)
    (hV : ∀ x, x < mLocal → ∀ tLoc ∈ ringAdj[x]!,
      tLoc < nRing ∧ DCheck.col (TangleEngine.sliceCode nRing (fun s => ringMap[s]!) k) tLoc ≠ (cols x).val)
    (hc : TangleEngine.checkRingEdgeInSlotFrom minX intMap ringMap ringAdj a t = true) :
    DCheck.col k t ≠ lam a := by
  simp only [TangleEngine.checkRingEdgeInSlotFrom, List.any_eq_true, List.mem_range,
    Array.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨x, hx, ⟨hmin, hxa⟩, idx, hidx, hrt⟩ := hc
  have hx' : x < mLocal := by omega
  obtain ⟨htLoc_lt, hne⟩ := hV x hx' _ (Array.getElem_mem hidx)
  rw [← hxa, hl x hmin hx', ← hrt, ← TangleEngine.col_sliceCode nRing (fun s => ringMap[s]!) k _ htLoc_lt]
  exact hne

private theorem checkIntEdgeInSlotFrom_spec' (minX : Nat) (intMap : Array Nat)
    (intAdj : Array (Array Nat)) (mLocal a b : Nat) (lam : Nat → Nat)
    (cols : Nat → TangleEngine.Col4)
    (hsz : intMap.size = mLocal)
    (hl : ∀ x, minX ≤ x → x < mLocal → lam (intMap[x]!) = (cols x).val)
    (hV : ∀ x, x < mLocal → ∀ y ∈ intAdj[x]!, y < x → cols y ≠ cols x)
    (hc : TangleEngine.checkIntEdgeInSlotFrom minX intMap intAdj a b = true) :
    lam b ≠ lam a := by
  simp only [TangleEngine.checkIntEdgeInSlotFrom, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨xa, hxa, ⟨hmina, haeq⟩, xb, hxb, ⟨hminb, hbeq⟩, hedge⟩ := hc
  have hxa' : xa < mLocal := by omega
  have hxb' : xb < mLocal := by omega
  rw [← haeq, ← hbeq, hl xa hmina hxa', hl xb hminb hxb']
  rcases hedge with ⟨hlt, hmem⟩ | ⟨hlt, hmem⟩
  · have hne := hV xa hxa' xb (Array.contains_iff_mem.1 hmem) hlt
    exact fun h => hne (Fin.ext h)
  · have hne := hV xb hxb' xa (Array.contains_iff_mem.1 hmem) hlt
    exact fun h => hne (Fin.ext h.symm)

private theorem foldl_bimodStepVec_chain {r idx : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (dict : FastTangleExec.PrimeDict) (W : FastTangleExec.GluingWordSpec)
    (initM : List Nat) (hinit_len : initM.length = 16)
    (hmIdx : ∀ i, i < W.mids.size → (W.mids[i]!).1 < dict.bimods.size)
    (hmB : ∀ i, i < W.mids.size → checkBimodAtomBounds (dict.bimods[(W.mids[i]!).1]!) = true)
    (htSz : ∀ i, i < W.mids.size →
      (W.emb.mTopMaps[i]!).size = ((dict.bimods[(W.mids[i]!).1]!).orient (W.mids[i]!).2).nTop)
    (hbSz : ∀ i, i < W.mids.size →
      (W.emb.mBotMaps[i]!).size = ((dict.bimods[(W.mids[i]!).1]!).orient (W.mids[i]!).2).nBot)
    (htLt : ∀ i, i < W.mids.size → ∀ s, s < (W.emb.mTopMaps[i]!).size → (W.emb.mTopMaps[i]!)[s]! < r)
    (hbLt : ∀ i, i < W.mids.size → ∀ s, s < (W.emb.mBotMaps[i]!).size → (W.emb.mBotMaps[i]!)[s]! < r) :
    ∀ (len jF : Nat), len ≤ W.mids.size →
      (((List.range len).foldl (fun m i =>
        let (mIdx, mTau) := W.mids[i]!
        let M := dict.bimods.getD mIdx default
        bimodStepVec (buildRingCtx r) M mTau (W.emb.mTopMaps[i]!).toList
          (W.emb.mBotMaps[i]!).toList m [] [] []) initM).getD jF 0).testBit idx = true →
      ∃ (pIdx : Nat → Nat) (colsM : Nat → Nat → TangleEngine.Col4),
        (initM.getD (pIdx 0) 0).testBit idx = true ∧
        pIdx len = jF ∧
        (∀ i, i < len →
          let (mIdx, mTau) := W.mids[i]!
          let Mo := (dict.bimods[mIdx]!).toTE.orient mTau
          let topCode := TangleEngine.sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) (codeOfIdx r idx)
          let botCode := TangleEngine.sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) (codeOfIdx r idx)
          (colsM i Mo.lu1).val * 4 + (colsM i Mo.lv1).val = pIdx i ∧
          (colsM i Mo.lu2).val * 4 + (colsM i Mo.lv2).val = pIdx (i + 1) ∧
          TangleEngine.BimodValidCol Mo [] [] [] topCode botCode (colsM i))
  | 0, jF, _, hbit =>
      ⟨fun _ => jF, fun _ _ => 0, hbit, rfl, fun _ hi => by omega⟩
  | len + 1, jF, hle, hbit => by
      have hlen_lt : len < W.mids.size := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hbit
      have hprev_len : ∀ l, ((List.range l).foldl (fun m i =>
          let (mIdx, mTau) := W.mids[i]!
          let M := dict.bimods.getD mIdx default
          bimodStepVec (buildRingCtx r) M mTau (W.emb.mTopMaps[i]!).toList
            (W.emb.mBotMaps[i]!).toList m [] [] []) initM).length = 16 := by
        intro l; induction l with
        | zero => exact hinit_len
        | succ l ihl =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rcases W.mids[l]! with ⟨mi, mt⟩
            exact bimodStepVec_length _ _ _ _ _ _ _ _ _
      rcases hm_eq : W.mids[len]! with ⟨mIdx, mTau⟩
      dsimp only at hbit
      rw [hm_eq] at hbit
      have hmi : mIdx < dict.bimods.size := by have := hmIdx len hlen_lt; rwa [hm_eq] at this
      rw [array_getD_eq_getElem! dict.bimods mIdx hmi] at hbit
      have hb_bound : checkBimodAtomBounds dict.bimods[mIdx]! = true := by
        have := hmB len hlen_lt; rwa [hm_eq] at this
      have htsz : (W.emb.mTopMaps[len]!).size = (dict.bimods[mIdx]!.orient mTau).nTop := by
        have := htSz len hlen_lt; rwa [hm_eq] at this
      have hbsz : (W.emb.mBotMaps[len]!).size = (dict.bimods[mIdx]!.orient mTau).nBot := by
        have := hbSz len hlen_lt; rwa [hm_eq] at this
      obtain ⟨_, j1, colsL, _, hprev_hit, hp1, hp2, hVL⟩ :=
        bimodStepVec_sound hr hidx dict.bimods[mIdx]! mTau (W.emb.mTopMaps[len]!) (W.emb.mBotMaps[len]!)
          _ [] [] [] (hprev_len len) hb_bound htsz hbsz (htLt len hlen_lt) (hbLt len hlen_lt) hbit
      obtain ⟨pIdx, colsM, hInit, hPeq, hRest⟩ :=
        foldl_bimodStepVec_chain hr hidx dict W initM hinit_len hmIdx hmB htSz hbSz htLt hbLt
          len j1 (by omega) hprev_hit
      refine ⟨fun s => if s ≤ len then pIdx s else jF,
              fun s => if s < len then colsM s else colsL,
              hInit, by simp, fun i hi => ?_⟩
      by_cases hil : i < len
      · have h1 : i ≤ len := by omega
        have h2 : i + 1 ≤ len := by omega
        simpa [hil, h1, h2] using hRest i hil
      · have hieq : i = len := by omega
        subst hieq
        have hle1 : ¬ (i + 1 ≤ i) := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.le_refl, hle1]
        rw [hm_eq, hPeq]
        exact ⟨hp1, hp2, hVL⟩

private theorem isProperOpenArc_of_contig (r : Nat) (ringMap : Array Nat) (nArc k : Nat)
    (hk : ∀ i, i < r → DCheck.col k i ≠ DCheck.col k ((i + 1) % r))
    (hc : FastTangleExec.checkContigRingArc r ringMap nArc = true) :
    TangleEngine.isProperOpenArc nArc (TangleEngine.sliceCode nArc (fun s => ringMap[s]!) k) = true := by
  simp only [FastTangleExec.checkContigRingArc, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc] at hc
  obtain ⟨_, hlt, hadj⟩ := hc
  apply TangleEngine.isProperOpenArc_of_proper
  intro s hs
  rw [TangleEngine.col_sliceCode _ _ _ s (by omega), TangleEngine.col_sliceCode _ _ _ (s + 1) hs]
  rcases hadj s (by omega) with huv | hvu
  · rw [huv]; exact hk _ (hlt s (by omega))
  · rw [hvu]; exact (hk _ (hlt (s + 1) hs)).symm

theorem checkWordContigArcs_of_checkMarkedWordEmbed {dict : FastTangleExec.PrimeDict}
    {W : FastTangleExec.GluingWordSpec} {ms : FastTangleExec.MarkedSlotArgs}
    {eqR eqI : List (Nat × Nat)} {cf : FastTangleExec.Conf}
    (hMEmb : FastTangleExec.checkMarkedWordEmbed dict W ms eqR eqI cf = true) :
    checkWordContigArcs dict W cf = true := by
  simp only [FastTangleExec.checkMarkedWordEmbed, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true, List.all_eq_true, List.mem_range, and_assoc] at hMEmb
  obtain ⟨hlIdx, hrIdx, hmIdx, _, _, _, _, _, _, _,
    hContL, hContR, _, _, _, _, _, _, _, _, hMids⟩ := hMEmb
  unfold checkWordContigArcs
  rw [array_getD_eq_getElem! dict.capsL W.lIdx hlIdx,
      array_getD_eq_getElem! dict.capsR W.rIdx hrIdx]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨hContL, hContR⟩, fun i hi => ?_⟩
  have hm := hMids i hi
  rcases hm_eq : W.mids[i]! with ⟨mIdx, mTau⟩
  dsimp only
  rw [hm_eq] at hm
  dsimp only at hm ⊢
  have hmi : mIdx < dict.bimods.size := by
    have := hmIdx i hi; rw [← getElem!_pos W.mids i hi, hm_eq] at this; exact this
  rw [array_getD_eq_getElem! dict.bimods mIdx hmi]
  exact ⟨hm.1, hm.2.1⟩

/-- **3A-1 (`LinearD` & `LinearC` base)**: Routes `evalGluingWordMask` deductively through
`TangleEngine.lookupCapOp_complete` + `lookupBimodOp_complete` + `evalGluingWord_imp_extendsQ`,
making `hValid : FastTangleExec.checkPrimeDictValid dict = true` (`seedK3`) 100% load-bearing! -/
theorem evalGluingWordMask_sound {dict : FastTangleExec.PrimeDict}
    {W : FastTangleExec.GluingWordSpec} {cf : FastTangleExec.Conf} {idx : Nat}
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hShape : checkConfShape cf = true)
    (hBounds : checkWordBounds dict W = true)
    (hEmb : FastTangleExec.checkWordEmbed dict W cf = true)
    (hContig : checkWordContigArcs dict W cf = true)
    (hidx : idx < pow3 (cf.r - 1))
    (hlast : colOfIdx idx (cf.r - 1) ≠ 0)
    (hG0 : (evalGluingWordMask (buildRingCtx cf.r) dict W).testBit idx = true) :
    DCheck.extendsQ (DCheck.Conf.of18 cf.to18) (codeOfIdx cf.r idx) = true := by
  have hr2 : 2 ≤ cf.r := by
    simp only [checkConfShape, Bool.and_eq_true, decide_eq_true_eq] at hShape
    exact hShape.1.1.1.1.1.2
  have hkProp := codeOfIdx_proper hr2 hlast
  have hValidTE : TangleEngine.checkPrimeDictValid dict.toTE = true := by
    rwa [FastTangleBridge.checkPrimeDictValid_eq]
  have hEmbTE : TangleEngine.checkWordEmbed dict.toTE W.toTE cf.to18 = true := by
    rwa [FastTangleBridge.checkWordEmbed_eq]
  have hEmbTE0 := hEmbTE
  simp only [checkWordBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.mem_toList_iff] at hBounds
  rcases hBounds with ⟨⟨⟨⟨⟨hlIdxB, hrIdxB⟩, hmIdxB⟩, hlBounds⟩, hrBounds⟩, hmBounds⟩
  simp only [TangleEngine.checkWordEmbed, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, and_assoc] at hEmbTE
  dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.GluingWordSpec.toTE,
    FastTangleExec.WordEmbed.toTE, FastTangleExec.Conf.to18] at hEmbTE
  simp only [Array.size_map,
    FastTangleBridge.getElem!_map_eq dict.capsL FastTangleExec.CapAtomSpec.toTE rfl,
    FastTangleBridge.getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
    FastTangleBridge.getElem!_map_eq dict.bimods FastTangleExec.BimodAtomSpec.toTE rfl] at hEmbTE
  obtain ⟨hlIdx, hrIdx, hmIdx, htm_sz, hbm_sz, _, _, _,
    hlRSz, hlRLt, _, _, hrRSz, hrRLt, _, _,
    _, _, _, _, _, _, hMids, _, _⟩ := hEmbTE
  simp only [checkWordContigArcs, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    array_getD_eq_getElem! dict.capsL W.lIdx hlIdx,
    array_getD_eq_getElem! dict.capsR W.rIdx hrIdx] at hContig
  rcases hContig with ⟨⟨hContL, hContR⟩, hContM⟩
  unfold evalGluingWordMask at hG0
  dsimp only at hG0
  rw [array_getD_eq_getElem! dict.capsL W.lIdx hlIdx,
      array_getD_eq_getElem! dict.capsR W.rIdx hrIdx,
      foldGluingMids_eq_foldl _ _ _ _ _ htm_sz hbm_sz] at hG0
  have hfinal_len : ((List.range W.mids.size).foldl (fun m i =>
      let (mIdx, mTau) := W.mids[i]!
      let M := dict.bimods.getD mIdx default
      bimodStepVec (buildRingCtx cf.r) M mTau (W.emb.mTopMaps[i]!).toList
        (W.emb.mBotMaps[i]!).toList m [] [] [])
      (capMaskVec (buildRingCtx cf.r) dict.capsL[W.lIdx]! W.lTau W.emb.lRingMap.toList [] [])).length = 16 := by
    induction W.mids.size with
    | zero => exact capMaskVec_length _ _ _ _ _ _
    | succ l _ =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases W.mids[l]! with ⟨mi, mt⟩
        exact bimodStepVec_length _ _ _ _ _ _ _ _ _
  have hrM_len : (capMaskVec (buildRingCtx cf.r) dict.capsR[W.rIdx]! W.rTau W.emb.rRingMap.toList [] []).length = 16 :=
    capMaskVec_length _ _ _ _ _ _
  rw [testBit_zip_and _ _ 0 idx (by rw [hfinal_len, hrM_len])] at hG0
  rcases hG0 with h0 | ⟨jF, _, hFHit, hRHit⟩
  · simp at h0
  have hmIdx_i : ∀ i, i < W.mids.size → (W.mids[i]!).1 < dict.bimods.size := by
    intro i hi; rw [getElem!_pos W.mids i hi]; exact hmIdx i hi
  have hmB_i : ∀ i, i < W.mids.size → checkBimodAtomBounds dict.bimods[(W.mids[i]!).1]! = true := by
    intro i hi; exact hmBounds (W.mids[i]!) (by rw [getElem!_pos W.mids i hi]; exact Array.getElem_mem hi)
  have htSz_i : ∀ i, i < W.mids.size →
      (W.emb.mTopMaps[i]!).size = (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nTop := by
    intro i hi
    have h := (hMids i hi).1
    rw [FastTangleBridge.BimodAtomSpec_orient_toTE] at h; exact h
  have hbSz_i : ∀ i, i < W.mids.size →
      (W.emb.mBotMaps[i]!).size = (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nBot := by
    intro i hi
    have h := (hMids i hi).2.2.1
    rw [FastTangleBridge.BimodAtomSpec_orient_toTE] at h; exact h
  have htLt_i : ∀ i, i < W.mids.size → ∀ s, s < (W.emb.mTopMaps[i]!).size → (W.emb.mTopMaps[i]!)[s]! < cf.r := by
    intro i hi s hs; rw [getElem!_pos _ s hs]; exact (hMids i hi).2.1 s hs
  have hbLt_i : ∀ i, i < W.mids.size → ∀ s, s < (W.emb.mBotMaps[i]!).size → (W.emb.mBotMaps[i]!)[s]! < cf.r := by
    intro i hi s hs; rw [getElem!_pos _ s hs]; exact (hMids i hi).2.2.2.1 s hs
  obtain ⟨pIdx, colsM, hLHit, hPeq, hMValid⟩ :=
    foldl_bimodStepVec_chain hr2 hidx dict W _ (capMaskVec_length _ _ _ _ _ _)
      hmIdx_i hmB_i htSz_i hbSz_i htLt_i hbLt_i W.mids.size jF (Nat.le_refl _) hFHit
  have hlRSz' : W.emb.lRingMap.size = (dict.capsL[W.lIdx]!.orient W.lTau).nRing := by
    rw [FastTangleBridge.CapAtomSpec_orient_toTE] at hlRSz; exact hlRSz
  have hrRSz' : W.emb.rRingMap.size = (dict.capsR[W.rIdx]!.orient W.rTau).nRing := by
    rw [FastTangleBridge.CapAtomSpec_orient_toTE] at hrRSz; exact hrRSz
  obtain ⟨hp0_lt, colsL, hLPole, hVL⟩ :=
    capMaskVec_sound hr2 hidx dict.capsL[W.lIdx]! W.lTau W.emb.lRingMap [] [] hlBounds hlRSz'
      (fun s hs => by rw [getElem!_pos _ s hs]; exact hlRLt s hs) hLHit
  obtain ⟨hjF_lt, colsR, hRPole, hVR⟩ :=
    capMaskVec_sound hr2 hidx dict.capsR[W.rIdx]! W.rTau W.emb.rRingMap [] [] hrBounds hrRSz'
      (fun s hs => by rw [getElem!_pos _ s hs]; exact hrRLt s hs) hRHit
  -- Deductive K3 dictionary lookup completeness (`hValidTE` load-bearing!):
  have hlValid : TangleEngine.checkCapAtomValid dict.capsL[W.lIdx]!.toTE = true := by
    simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
    have := hValidTE.1.1 W.lIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hlIdx)
    simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.capsL W.lIdx hlIdx] using this
  have hrValid : TangleEngine.checkCapAtomValid dict.capsR[W.rIdx]!.toTE = true := by
    simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
    have := hValidTE.2 W.rIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hrIdx)
    simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.capsR W.rIdx hrIdx] using this
  set k := codeOfIdx cf.r idx
  have hnL : (dict.capsL[W.lIdx]!.orient W.lTau).nRing = dict.capsL[W.lIdx]!.toTE.nRing := by
    cases W.lTau <;> rfl
  have hnR : (dict.capsR[W.rIdx]!.orient W.rTau).nRing = dict.capsR[W.rIdx]!.toTE.nRing := by
    cases W.rTau <;> rfl
  have hnLo : (dict.capsL[W.lIdx]!.toTE.orient W.lTau).nRing = dict.capsL[W.lIdx]!.toTE.nRing := by
    cases W.lTau <;> rfl
  have hnRo : (dict.capsR[W.rIdx]!.toTE.orient W.rTau).nRing = dict.capsR[W.rIdx]!.toTE.nRing := by
    cases W.rTau <;> rfl
  have hlProp : TangleEngine.isProperOpenArc dict.capsL[W.lIdx]!.toTE.nRing
      (TangleEngine.sliceCode (dict.capsL[W.lIdx]!.toTE.orient W.lTau).nRing (fun s => W.emb.lRingMap[s]!) k) = true := by
    rw [hnLo]; exact isProperOpenArc_of_contig cf.r W.emb.lRingMap _ k hkProp (hnL ▸ hContL)
  have hrProp : TangleEngine.isProperOpenArc dict.capsR[W.rIdx]!.toTE.nRing
      (TangleEngine.sliceCode (dict.capsR[W.rIdx]!.toTE.orient W.rTau).nRing (fun s => W.emb.rRingMap[s]!) k) = true := by
    rw [hnRo]; exact isProperOpenArc_of_contig cf.r W.emb.rRingMap _ k hkProp (hnR ▸ hContR)
  have hL_op := TangleEngine.lookupCapOp_complete dict.capsL[W.lIdx]!.toTE hlValid W.lTau _ hlProp colsL hVL
  have hR_op := TangleEngine.lookupCapOp_complete dict.capsR[W.rIdx]!.toTE hrValid W.rTau _ hrProp colsR hVR
  have hpIdx_lt : ∀ i, i ≤ W.mids.size → pIdx i < 16 := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; exact hp0_lt
    · have hm := (hMValid (i - 1) (by omega)).2.1
      rw [show i - 1 + 1 = i by omega] at hm
      let Mo := (dict.bimods[(W.mids[i - 1]!).1]!).toTE.orient (W.mids[i - 1]!).2
      have := (colsM (i - 1) Mo.lu2).isLt
      have := (colsM (i - 1) Mo.lv2).isLt
      omega
  let pColU : (i : Nat) → i ≤ W.mids.size → TangleEngine.Col4 := fun i hi =>
    ⟨pIdx i / 4, by have := hpIdx_lt i hi; omega⟩
  let pColV : (i : Nat) → i ≤ W.mids.size → TangleEngine.Col4 := fun i hi =>
    ⟨pIdx i % 4, by have := hpIdx_lt i hi; omega⟩
  have hChain : ∀ len (hle : len ≤ W.mids.size),
      ((List.range len).foldl (fun mask i =>
        let (mIdx, mTau) := W.mids[i]!
        let M := dict.bimods[mIdx]!.toTE
        let Mo := M.orient mTau
        let topCode := TangleEngine.sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
        let botCode := TangleEngine.sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
        TangleEngine.applyTrans (TangleEngine.lookupBimodOp M mTau topCode botCode) mask)
        (TangleEngine.lookupCapOp dict.capsL[W.lIdx]!.toTE W.lTau
          (TangleEngine.sliceCode (dict.capsL[W.lIdx]!.toTE.orient W.lTau).nRing
            (fun s => W.emb.lRingMap[s]!) k))) (pColU len hle) (pColV len hle) = true := by
    intro len
    induction len with
    | zero =>
        intro hle
        dsimp only [List.range_zero, List.foldl_nil]
        have hu : colsL (dict.capsL[W.lIdx]!.toTE.orient W.lTau).poleU = pColU 0 hle := by
          apply Fin.ext; dsimp [pColU]
          have := (colsL (dict.capsL[W.lIdx]!.toTE.orient W.lTau).poleU).isLt
          have := (colsL (dict.capsL[W.lIdx]!.toTE.orient W.lTau).poleV).isLt; omega
        have hv : colsL (dict.capsL[W.lIdx]!.toTE.orient W.lTau).poleV = pColV 0 hle := by
          apply Fin.ext; dsimp [pColV]
          have := (colsL (dict.capsL[W.lIdx]!.toTE.orient W.lTau).poleU).isLt
          have := (colsL (dict.capsL[W.lIdx]!.toTE.orient W.lTau).poleV).isLt; omega
        rwa [← hu, ← hv]
    | succ len ih =>
        intro hle
        have hlen_lt : len < W.mids.size := by omega
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases hm_eq : W.mids[len]! with ⟨mIdx, mTau⟩
        dsimp only
        rw [TangleEngine.applyTrans_iff]
        refine ⟨pColU len (by omega), pColV len (by omega), ih (by omega), ?_⟩
        have hmi : mIdx < dict.bimods.size := by have := hmIdx_i len hlen_lt; rwa [hm_eq] at this
        have hbValid : TangleEngine.checkBimodAtomValid dict.bimods[mIdx]!.toTE = true := by
          simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
          have := hValidTE.1.2 mIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hmi)
          simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.bimods mIdx hmi] using this
        have hcm := hContM len hlen_lt
        rw [hm_eq, array_getD_eq_getElem! dict.bimods mIdx hmi] at hcm
        have hMo_eq := FastTangleBridge.BimodAtomSpec_orient_toTE dict.bimods[mIdx]! mTau
        have hnt : (dict.bimods[mIdx]!.toTE.orient mTau).nTop = (dict.bimods[mIdx]!.orient mTau).nTop := by
          rw [hMo_eq]; rfl
        have hnb : (dict.bimods[mIdx]!.toTE.orient mTau).nBot = (dict.bimods[mIdx]!.orient mTau).nBot := by
          rw [hMo_eq]; rfl
        have htP := isProperOpenArc_of_contig cf.r (W.emb.mTopMaps[len]!) _ k hkProp (hnt.symm ▸ hcm.1)
        have hbP := isProperOpenArc_of_contig cf.r (W.emb.mBotMaps[len]!) _ k hkProp (hnb.symm ▸ hcm.2)
        have hmv := hMValid len hlen_lt
        rw [hm_eq] at hmv; dsimp only at hmv
        have hop := TangleEngine.lookupBimodOp_complete dict.bimods[mIdx]!.toTE hbValid mTau _ _
          htP hbP (colsM len) hmv.2.2
        have e1 : colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lu1 = pColU len (by omega) := by
          apply Fin.ext; dsimp [pColU]
          have := (colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lu1).isLt
          have := (colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lv1).isLt
          have := hmv.1; omega
        have e2 : colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lv1 = pColV len (by omega) := by
          apply Fin.ext; dsimp [pColV]
          have := (colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lu1).isLt
          have := (colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lv1).isLt
          have := hmv.1; omega
        have e3 : colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lu2 = pColU (len + 1) hle := by
          apply Fin.ext; dsimp [pColU]
          have := (colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lu2).isLt
          have := (colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lv2).isLt
          have := hmv.2.1; omega
        have e4 : colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lv2 = pColV (len + 1) hle := by
          apply Fin.ext; dsimp [pColV]
          have := (colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lu2).isLt
          have := (colsM len (dict.bimods[mIdx]!.toTE.orient mTau).lv2).isLt
          have := hmv.2.1; omega
        rwa [← e1, ← e2, ← e3, ← e4]
  have hEvalTE : TangleEngine.evalGluingWord dict.toTE W.toTE k = true := by
    unfold TangleEngine.evalGluingWord
    dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.GluingWordSpec.toTE,
      FastTangleExec.WordEmbed.toTE]
    simp only [FastTangleBridge.getElem!_map_eq dict.capsL FastTangleExec.CapAtomSpec.toTE rfl,
      FastTangleBridge.getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
      FastTangleBridge.getElem!_map_eq dict.bimods FastTangleExec.BimodAtomSpec.toTE rfl]
    rw [TangleEngine.pairContract_iff]
    refine ⟨pColU W.mids.size (Nat.le_refl _), pColV W.mids.size (Nat.le_refl _),
      hChain W.mids.size (Nat.le_refl _), ?_⟩
    have er1 : colsR (dict.capsR[W.rIdx]!.toTE.orient W.rTau).poleU = pColU W.mids.size (Nat.le_refl _) := by
      apply Fin.ext; dsimp [pColU]; rw [hPeq]
      have := (colsR (dict.capsR[W.rIdx]!.toTE.orient W.rTau).poleU).isLt
      have := (colsR (dict.capsR[W.rIdx]!.toTE.orient W.rTau).poleV).isLt; omega
    have er2 : colsR (dict.capsR[W.rIdx]!.toTE.orient W.rTau).poleV = pColV W.mids.size (Nat.le_refl _) := by
      apply Fin.ext; dsimp [pColV]; rw [hPeq]
      have := (colsR (dict.capsR[W.rIdx]!.toTE.orient W.rTau).poleU).isLt
      have := (colsR (dict.capsR[W.rIdx]!.toTE.orient W.rTau).poleV).isLt; omega
    rwa [← er1, ← er2]
  have hExt18 := TangleEngine.evalGluingWord_imp_extendsQ dict.toTE W.toTE cf.to18 hValidTE hEmbTE0 k hEvalTE
  rwa [DCheck.extendsQ18_eq] at hExt18

/-- Helper for `3A-2`: if `C` satisfies `checkCapIsolatedEar C = true` and `checkCapEarStructure C.toTE = true`,
any valid cap coloring with `cols 2 = cp` recolors poles `(0, 1)` to `earWitnessPair` and hits `pinchMaskOfCap`! -/
private theorem pinchMaskOfCap_of_isolatedEar (C : FastTangleExec.CapAtomSpec)
    (hValid : TangleEngine.checkCapAtomValid C.toTE = true)
    (hEar : TangleEngine.checkCapEarStructure C.toTE = true)
    (hIso : checkCapIsolatedEar C = true)
    (arcCode : Nat) (hProp : TangleEngine.isProperOpenArc C.nRing arcCode = true)
    (cols : Nat → TangleEngine.Col4)
    (hVC : TangleEngine.CapValidCol (C.toTE.orient false) [] [] arcCode cols) :
    TangleEngine.pinchMaskOfCap C.toTE false arcCode (cols 2) = true := by
  simp only [checkCapIsolatedEar, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true', and_assoc] at hIso
  obtain ⟨hm3, hn2, hpu0, hpv1, hra0, hra1, _, _, _, _, _, _, hia_hi⟩ := hIso
  simp only [TangleEngine.checkCapEarStructure, Bool.and_eq_true, decide_eq_true_eq] at hEar
  have hr2_0 : 0 ∈ C.ringAdj[2]! := Array.contains_iff_mem.1 hEar.1.1.1.2
  have hr2_n1 : C.nRing - 1 ∈ C.ringAdj[2]! := Array.contains_iff_mem.1 hEar.1.1.2
  have hCo : C.toTE.orient false = C.toTE := rfl
  have hne0 : cols 2 ≠ TangleEngine.colFin arcCode 0 :=
    Ne.symm ((hVC.1 2 (by show 2 < C.mLocal; omega) 0 hr2_0).2 rfl)
  have hnen1 : cols 2 ≠ TangleEngine.colFin arcCode (C.nRing - 1) :=
    Ne.symm ((hVC.1 2 (by show 2 < C.mLocal; omega) (C.nRing - 1) hr2_n1).2 rfl)
  unfold TangleEngine.pinchMaskOfCap
  have hn_eq : (C.toTE.orient false).nRing = C.nRing := rfl
  rw [hn_eq]
  dsimp only
  have hcond_f : ((cols 2 == TangleEngine.colFin arcCode 0) ||
      (cols 2 == TangleEngine.colFin arcCode (C.nRing - 1))) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hne0, hnen1⟩
  rw [hcond_f]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hspec := TangleEngine.earWitnessPair_spec
    (TangleEngine.colFin arcCode 0) (TangleEngine.colFin arcCode (C.nRing - 1)) (cols 2) hne0 hnen1
  generalize TangleEngine.earWitnessPair
    (TangleEngine.colFin arcCode 0) (TangleEngine.colFin arcCode (C.nRing - 1)) (cols 2) = p at hspec ⊢
  rcases p with ⟨cu, cv⟩
  rcases hspec with ⟨hcuv, hcu0, hcup, hcvn1, hcvp, _⟩
  let cols' : Nat → TangleEngine.Col4 := fun x =>
    if x = 0 then cu else if x = 1 then cv else cols x
  have hVC' : TangleEngine.CapValidCol (C.toTE.orient false) [] [] arcCode cols' := by
    refine ⟨?_, ?_⟩
    · intro x hx t ht
      change x < C.mLocal at hx
      change t ∈ C.ringAdj[x]! at ht
      refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; rw [hra0] at ht
        have ht0 : t = 0 := by simpa using ht
        subst ht0; simp [cols', Ne.symm hcu0]
      · by_cases hx1 : x = 1
        · subst hx1; rw [hra1] at ht
          have htn1 : t = C.nRing - 1 := by simpa using ht
          subst htn1; simp [cols', hx0, Ne.symm hcvn1]
        · dsimp [cols']; rw [ite_eq_right hx0, ite_eq_right hx1]
          exact (hVC.1 x hx t ht).2 rfl
    · intro x hx y hy hyx
      change x < C.mLocal at hx
      change y ∈ C.intAdj[x]! at hy
      refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x by omega) with rfl | rfl | rfl | hx3
      · omega
      · have hy0 : y = 0 := by omega
        subst hy0; simp [cols', hcuv]
      · rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
        · simp [cols', hcup]
        · simp [cols', hcvp]
      · have hhi := hia_hi (x - 3) (by omega)
        rw [show x - 3 + 3 = x by omega] at hhi
        have hy_ne0 : y ≠ 0 := by
          intro h0; subst h0
          have hm : (0 : Nat) ∈ (C.intAdj[x]!).toList := Array.mem_toList_iff.2 hy
          have hc : (C.intAdj[x]!).toList.contains 0 = true := List.contains_iff_mem.2 hm
          rw [hhi.1] at hc; cases hc
        have hy_ne1 : y ≠ 1 := by
          intro h1; subst h1
          have hm : (1 : Nat) ∈ (C.intAdj[x]!).toList := Array.mem_toList_iff.2 hy
          have hc : (C.intAdj[x]!).toList.contains 1 = true := List.contains_iff_mem.2 hm
          rw [hhi.2] at hc; cases hc
        dsimp [cols']
        rw [ite_eq_right hy_ne0, ite_eq_right hy_ne1, ite_eq_right (by omega : x ≠ 0), ite_eq_right (by omega : x ≠ 1)]
        exact (hVC.2 x hx y hy hyx).2 rfl
  have hop := TangleEngine.lookupCapOp_complete C.toTE hValid false arcCode hProp cols' hVC'
  have hu_eq : cols' (C.toTE.orient false).poleU = cu := by
    show cols' C.poleU = cu; rw [hpu0]; rfl
  have hv_eq : cols' (C.toTE.orient false).poleV = cv := by
    show cols' C.poleV = cv; rw [hpv1]; rfl
  rwa [← hu_eq, ← hv_eq]

/-- **3A-2 (`BowtieD`)**: Routes `evalBowtieWordMask` deductively through
`pinchMaskOfCap_of_isolatedEar` + `TangleEngine.evalBowtieWord_imp_extendsQ`,
making `hValid : FastTangleExec.checkPrimeDictValid dict = true` (`seedK3`) 100% load-bearing! -/
theorem evalBowtieWordMask_sound {dict : FastTangleExec.PrimeDict}
    {B : FastTangleExec.BowtieWordSpec} {cf : FastTangleExec.Conf} {idx : Nat}
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hShape : checkConfShape cf = true)
    (hBounds : checkBowtieBounds dict B = true)
    (hEmb : FastTangleExec.checkBowtieEmbed dict B cf = true)
    (hContigEar : checkBowtieContigAndEar dict B cf = true)
    (hidx : idx < pow3 (cf.r - 1))
    (hlast : colOfIdx idx (cf.r - 1) ≠ 0)
    (hG0 : (evalBowtieWordMask (buildRingCtx cf.r) dict B).testBit idx = true) :
    DCheck.extendsQ (DCheck.Conf.of18 cf.to18) (codeOfIdx cf.r idx) = true := by
  have hr2 : 2 ≤ cf.r := by
    simp only [checkConfShape, Bool.and_eq_true, decide_eq_true_eq] at hShape
    exact hShape.1.1.1.1.1.2
  have hkProp := codeOfIdx_proper hr2 hlast
  have hValidTE : TangleEngine.checkPrimeDictValid dict.toTE = true := by
    rwa [FastTangleBridge.checkPrimeDictValid_eq]
  have hEmbTE : TangleEngine.checkBowtieEmbed dict.toTE B.toTE cf.to18 = true := by
    rwa [FastTangleBridge.checkBowtieEmbed_eq]
  have hEmbTE0 := hEmbTE
  simp only [checkBowtieBounds, Bool.and_eq_true, decide_eq_true_eq] at hBounds
  rcases hBounds with ⟨⟨⟨hr1B, hr2B⟩, hB1⟩, hB2⟩
  simp only [checkBowtieContigAndEar, Bool.and_eq_true, Bool.not_eq_true',
    array_getD_eq_getElem! dict.capsR B.rIdx1 hr1B,
    array_getD_eq_getElem! dict.capsR B.rIdx2 hr2B] at hContigEar
  rcases hContigEar with ⟨⟨htau1, htau2⟩, ⟨⟨hIso1, hIso2⟩, hCont1⟩, hCont2⟩
  simp only [TangleEngine.checkBowtieEmbed, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, and_assoc] at hEmbTE
  dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.BowtieWordSpec.toTE,
    FastTangleExec.Conf.to18] at hEmbTE
  simp only [Array.size_map,
    FastTangleBridge.getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl] at hEmbTE
  obtain ⟨hr1, hr2_idx, _, _, hEar1, hEar2, hr1Sz, hr1Lt,
    _, _, hr2Sz, hr2Lt, _, _, _, _, _, _, _, _⟩ := hEmbTE
  unfold evalBowtieWordMask at hG0
  dsimp only at hG0
  rw [array_getD_eq_getElem! dict.capsR B.rIdx1 hr1,
      array_getD_eq_getElem! dict.capsR B.rIdx2 hr2_idx,
      htau1, htau2] at hG0
  rw [testBit_zip_and _ _ 0 idx (by rw [capPinchVec_length, capPinchVec_length])] at hG0
  rcases hG0 with h0 | ⟨cpVal, _, hHit1, hHit2⟩
  · simp at h0
  rw [htau1] at hr1Sz; rw [htau2] at hr2Sz
  have hm3_1 : 3 ≤ (dict.capsR[B.rIdx1]!.orient false).mLocal := by
    simp only [TangleEngine.checkCapEarStructure, Bool.and_eq_true, decide_eq_true_eq] at hEar1
    exact hEar1.1.1.1.1.1.1.1.1
  have hm3_2 : 3 ≤ (dict.capsR[B.rIdx2]!.orient false).mLocal := by
    simp only [TangleEngine.checkCapEarStructure, Bool.and_eq_true, decide_eq_true_eq] at hEar2
    exact hEar2.1.1.1.1.1.1.1.1
  obtain ⟨hcp_lt, cols1, hc1, hVC1⟩ :=
    capPinchVec_sound hr2 hidx dict.capsR[B.rIdx1]! false B.rRingMap1 hB1 hm3_1 hr1Sz
      (fun s hs => by rw [getElem!_pos _ s hs]; exact hr1Lt s hs) hHit1
  obtain ⟨_, cols2, hc2, hVC2⟩ :=
    capPinchVec_sound hr2 hidx dict.capsR[B.rIdx2]! false B.rRingMap2 hB2 hm3_2 hr2Sz
      (fun s hs => by rw [getElem!_pos _ s hs]; exact hr2Lt s hs) hHit2
  have hV1 : TangleEngine.checkCapAtomValid dict.capsR[B.rIdx1]!.toTE = true := by
    simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
    have := hValidTE.2 B.rIdx1 (by simpa [FastTangleExec.PrimeDict.toTE] using hr1)
    simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.capsR B.rIdx1 hr1] using this
  have hV2 : TangleEngine.checkCapAtomValid dict.capsR[B.rIdx2]!.toTE = true := by
    simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
    have := hValidTE.2 B.rIdx2 (by simpa [FastTangleExec.PrimeDict.toTE] using hr2_idx)
    simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.capsR B.rIdx2 hr2_idx] using this
  set k := codeOfIdx cf.r idx
  have hProp1 := isProperOpenArc_of_contig cf.r B.rRingMap1 dict.capsR[B.rIdx1]!.nRing k hkProp hCont1
  have hProp2 := isProperOpenArc_of_contig cf.r B.rRingMap2 dict.capsR[B.rIdx2]!.nRing k hkProp hCont2
  have hp1 := pinchMaskOfCap_of_isolatedEar dict.capsR[B.rIdx1]! hV1 hEar1 hIso1 _ hProp1 cols1 hVC1
  have hp2 := pinchMaskOfCap_of_isolatedEar dict.capsR[B.rIdx2]! hV2 hEar2 hIso2 _ hProp2 cols2 hVC2
  have hc12 : cols2 2 = cols1 2 := Fin.ext (by rw [hc1, hc2])
  rw [hc12] at hp2
  have hEvalTE : TangleEngine.evalBowtieWord dict.toTE B.toTE k = true := by
    unfold TangleEngine.evalBowtieWord
    dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.BowtieWordSpec.toTE]
    simp only [FastTangleBridge.getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
      htau1, htau2, List.any_eq_true, Bool.and_eq_true]
    refine ⟨cols1 2, ?_, hp1, hp2⟩
    rcases cols1 2 with ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [TangleEngine.fin4List]
  have hExt18 := TangleEngine.evalBowtieWord_imp_extendsQ dict.toTE B.toTE cf.to18 hValidTE hEmbTE0 k hEvalTE
  rwa [DCheck.extendsQ18_eq] at hExt18

/-- Helper for `3B`: `foldTraceSteps` reduces to `List.range` `foldl`. -/
private theorem foldTraceSteps_drop (ctx : RingCtx) (wdict : Array FastTangleExec.BimodAtomSpec)
    (steps : Array TraceStep) :
    ∀ (rem off : Nat) (mask : List Nat),
      off + rem = steps.size →
      foldTraceSteps ctx wdict (steps.toList.drop off) mask =
        (List.range' off rem).foldl (fun m i =>
          let st := steps[i]!
          let M := wdict.getD st.bIdx default
          bimodStepVec ctx M false st.topMap.toList [] m [] [] []) mask
  | 0, off, mask, hsz => by
      have hoff : off = steps.size := by omega
      subst hoff
      have hd : steps.toList.drop steps.size = [] := by simp
      rw [hd]; rfl
  | rem + 1, off, mask, hsz => by
      have hoff : off < steps.size := by omega
      rw [array_toList_drop_succ steps off hoff]
      simp only [foldTraceSteps, List.range'_succ, List.foldl_cons]
      exact foldTraceSteps_drop ctx wdict steps rem (off + 1) _ (by omega)

private theorem foldTraceSteps_eq_foldl (ctx : RingCtx) (wdict : Array FastTangleExec.BimodAtomSpec)
    (steps : Array TraceStep) (mask : List Nat) :
    foldTraceSteps ctx wdict steps.toList mask =
      (List.range steps.size).foldl (fun m i =>
        let st := steps[i]!
        let M := wdict.getD st.bIdx default
        bimodStepVec ctx M false st.topMap.toList [] m [] [] []) mask := by
  rw [List.range_eq_range']
  simpa using foldTraceSteps_drop ctx wdict steps steps.size 0 mask (Nat.zero_add _)

private theorem foldl_trace_chain {r idx : Nat} (hr : 2 ≤ r) (hidx : idx < pow3 (r - 1))
    (wdict : Array FastTangleExec.BimodAtomSpec) (steps : Array TraceStep)
    (initM : List Nat) (hinit_len : initM.length = 16)
    (hbIdx : ∀ i, i < steps.size → steps[i]!.bIdx < wdict.size)
    (hmB : ∀ i, i < steps.size → checkBimodAtomBounds wdict[steps[i]!.bIdx]! = true)
    (hnb0 : ∀ i, i < steps.size → wdict[steps[i]!.bIdx]!.nBot = 0)
    (htSz : ∀ i, i < steps.size → steps[i]!.topMap.size = wdict[steps[i]!.bIdx]!.nTop)
    (htLt : ∀ i, i < steps.size → ∀ s, s < steps[i]!.topMap.size → steps[i]!.topMap[s]! < r) :
    ∀ (len jF : Nat), len ≤ steps.size →
      (((List.range len).foldl (fun m i =>
        let st := steps[i]!
        let M := wdict.getD st.bIdx default
        bimodStepVec (buildRingCtx r) M false st.topMap.toList [] m [] [] []) initM).getD jF 0).testBit idx = true →
      ∃ (pIdx : Nat → Nat) (colsRaw : Nat → Nat → TangleEngine.Col4),
        pIdx 0 < 16 ∧
        (initM.getD (pIdx 0) 0).testBit idx = true ∧
        pIdx len = jF ∧
        (∀ i, i < len →
          let st := steps[i]!
          let M := wdict[st.bIdx]!.toTE
          let topCode := TangleEngine.sliceCode M.nTop (fun s => st.topMap[s]!) (codeOfIdx r idx)
          let botCode := TangleEngine.sliceCode M.nBot (fun s => (#[] : Array Nat)[s]!) (codeOfIdx r idx)
          pIdx (i + 1) < 16 ∧
          (colsRaw i M.lu1).val * 4 + (colsRaw i M.lv1).val = pIdx i ∧
          (colsRaw i M.lu2).val * 4 + (colsRaw i M.lv2).val = pIdx (i + 1) ∧
          TangleEngine.BimodValidCol M [] [] [] topCode botCode (colsRaw i))
  | 0, jF, _, hbit => by
      dsimp only [List.range_zero, List.foldl_nil] at hbit
      have hjF_lt : jF < 16 := by
        by_contra hge
        have h0 : initM.getD jF 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [h0] at hbit; simp at hbit
      exact ⟨fun _ => jF, fun _ _ => 0, hjF_lt, hbit, rfl, fun _ hi => by omega⟩
  | len + 1, jF, hle, hbit => by
      have hlen_lt : len < steps.size := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hbit
      dsimp only at hbit
      have hprev_len : ∀ l, ((List.range l).foldl (fun m i =>
          let st := steps[i]!
          let M := wdict.getD st.bIdx default
          bimodStepVec (buildRingCtx r) M false st.topMap.toList [] m [] [] []) initM).length = 16 := by
        intro l; induction l with
        | zero => exact hinit_len
        | succ l _ =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact bimodStepVec_length _ _ _ _ _ _ _ _ _
      rw [array_getD_eq_getElem! wdict steps[len]!.bIdx (hbIdx len hlen_lt)] at hbit
      have hempty_toList : ([] : List Nat) = (#[] : Array Nat).toList := rfl
      rw [hempty_toList] at hbit
      obtain ⟨hjF_lt, j1, colsL, hj1_lt, hprev_hit, hp1, hp2, hVL⟩ :=
        bimodStepVec_sound hr hidx wdict[steps[len]!.bIdx]! false steps[len]!.topMap #[]
          _ [] [] [] (hprev_len len) (hmB len hlen_lt)
          (by simpa [FastTangleExec.BimodAtomSpec.orient] using htSz len hlen_lt)
          (by simp [FastTangleExec.BimodAtomSpec.orient, hnb0 len hlen_lt])
          (htLt len hlen_lt) (by simp) hbit
      obtain ⟨pIdx, colsRaw, hp0_lt, hInit, hPeq, hRest⟩ :=
        foldl_trace_chain hr hidx wdict steps initM hinit_len hbIdx hmB hnb0 htSz htLt
          len j1 (by omega) hprev_hit
      refine ⟨fun s => if s ≤ len then pIdx s else jF,
              fun s => if s < len then colsRaw s else colsL,
              hp0_lt, hInit, by simp, fun i hi => ?_⟩
      by_cases hil : i < len
      · have h1 : i ≤ len := by omega
        have h2 : i + 1 ≤ len := by omega
        simpa [hil, h1, h2] using hRest i hil
      · have hieq : i = len := by omega
        subst hieq
        have hle1 : ¬ (i + 1 ≤ i) := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.le_refl, hle1]
        rw [hPeq]
        exact ⟨hjF_lt, hp1, hp2, hVL⟩

private theorem traceFollowBack_eq (wdict : Array FastTangleExec.BimodAtomSpec)
    (steps : Array TraceStep) (colsK3 : Nat → Nat → TangleEngine.Col4)
    (hL : 1 ≤ steps.size)
    (hGlue : ∀ i, i < steps.size →
      let M := wdict[steps[i]!.bIdx]!
      let prev := (i + steps.size - 1) % steps.size
      let Mprev := wdict[steps[prev]!.bIdx]!
      colsK3 i M.lu1 = colsK3 prev Mprev.lu2 ∧
      colsK3 i M.lv1 = colsK3 prev Mprev.lv2)
    (target : Nat × Nat) :
    ∀ (fuel : Nat) (cur : Nat × Nat),
      cur.1 < steps.size →
      traceFollowBack wdict steps target fuel cur = true →
      colsK3 cur.1 cur.2 = colsK3 target.1 target.2
  | 0, cur, _, hfb => by
      unfold traceFollowBack at hfb
      rw [beq_iff_eq] at hfb; rw [hfb]
  | fuel + 1, ⟨i, x⟩, hi, hfb => by
      unfold traceFollowBack at hfb
      by_cases heq : ((i, x) == target) = true
      · rw [beq_iff_eq] at heq; cases heq; rfl
      · rw [ite_eq_right heq] at hfb
        dsimp only at hfb
        have hprev_lt : (i + steps.size - 1) % steps.size < steps.size := Nat.mod_lt _ (by omega)
        have hgl := hGlue i hi
        dsimp only at hgl
        by_cases hxu : (x == wdict[steps[i]!.bIdx]!.lu1) = true
        · rw [ite_eq_left hxu] at hfb
          rw [beq_iff_eq.1 hxu, hgl.1]
          exact traceFollowBack_eq wdict steps colsK3 hL hGlue target fuel _ hprev_lt hfb
        · rw [ite_eq_right hxu] at hfb
          by_cases hxv : (x == wdict[steps[i]!.bIdx]!.lv1) = true
          · rw [ite_eq_left hxv] at hfb
            rw [beq_iff_eq.1 hxv, hgl.2]
            exact traceFollowBack_eq wdict steps colsK3 hL hGlue target fuel _ hprev_lt hfb
          · rw [ite_eq_right hxv] at hfb; cases hfb

/-- **3B (`TraceD` — 6 Buried Wheels)**: Synthesizes valid configuration extensions for closed
cyclic wheel-sector traces deductively from `hWValid : wdict.all checkBimodAtomValid = true`
(`K3SynthMarked200.wheelDict4_valid_from_seedK3`) via `lookupBimodOp_complete` → `lookupBimodOp_sound`
and `traceFollowBack_eq`! -/
theorem evalTraceWordMask_sound {wdict : Array FastTangleExec.BimodAtomSpec}
    {T : TraceWordSpec} {cf : FastTangleExec.Conf} {idx : Nat}
    (hWValid : wdict.all FastTangleExec.checkBimodAtomValid = true)
    (hShape : checkConfShape cf = true)
    (hBounds : checkTraceBounds wdict T = true)
    (hEmb : checkTraceEmbed wdict T cf = true)
    (hidx : idx < pow3 (cf.r - 1))
    (hlast : colOfIdx idx (cf.r - 1) ≠ 0)
    (hG0 : (evalTraceWordMask (buildRingCtx cf.r) wdict T).testBit idx = true) :
    DCheck.extendsQ (DCheck.Conf.of18 cf.to18) (codeOfIdx cf.r idx) = true := by
  have hr2 : 2 ≤ cf.r := by
    simp only [checkConfShape, Bool.and_eq_true, decide_eq_true_eq] at hShape
    exact hShape.1.1.1.1.1.2
  have hkProp := codeOfIdx_proper hr2 hlast
  simp only [checkTraceBounds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Array.mem_toList_iff] at hBounds
  rcases hBounds with ⟨hL_pos, hStBounds⟩
  simp only [checkTraceEmbed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Array.mem_toList_iff, and_assoc] at hEmb
  obtain ⟨_, hown_sz, hStEmb, hOwnBack, hCfCov⟩ := hEmb
  set L := T.steps.size
  unfold evalTraceWordMask at hG0
  dsimp only at hG0
  rw [testBit_foldl_or] at hG0
  rcases hG0 with h0 | ⟨p0, hp0_mem, hp0_hit⟩
  · simp at h0
  rw [List.mem_range] at hp0_mem
  rw [foldTraceSteps_eq_foldl] at hp0_hit
  have hbIdx : ∀ i, i < L → T.steps[i]!.bIdx < wdict.size := fun i hi => (hStEmb i hi).1
  have hmB : ∀ i, i < L → checkBimodAtomBounds wdict[T.steps[i]!.bIdx]! = true := by
    intro i hi
    exact (hStBounds T.steps[i]! (by rw [getElem!_pos T.steps i hi]; exact Array.getElem_mem hi)).1.2
  have hnb0 : ∀ i, i < L → wdict[T.steps[i]!.bIdx]!.nBot = 0 := fun i hi => (hStEmb i hi).2.1
  have htSz : ∀ i, i < L → T.steps[i]!.topMap.size = wdict[T.steps[i]!.bIdx]!.nTop := by
    intro i hi
    have hc := (hStEmb i hi).2.2.1
    simp only [FastTangleExec.checkContigRingArc, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1
  have htLt : ∀ i, i < L → ∀ s, s < T.steps[i]!.topMap.size → T.steps[i]!.topMap[s]! < cf.r := by
    intro i hi s hs
    have hc := (hStEmb i hi).2.2.1
    simp only [FastTangleExec.checkContigRingArc, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
    exact hc.1.2 s (by rw [← hc.1.1]; exact hs)
  have hinit_len : (setNth p0 (buildRingCtx cf.r).prop (List.replicate 16 0)).length = 16 := by
    rw [length_setNth]; simp
  obtain ⟨pIdx, colsRaw, hpIdx0_lt, hInitHit, hPeqL, hRawValid⟩ :=
    foldl_trace_chain hr2 hidx wdict T.steps _ hinit_len hbIdx hmB hnb0 htSz htLt L p0 (Nat.le_refl _) hp0_hit
  have hpIdx0_eq : pIdx 0 = p0 := by
    rw [getD_setNth_any] at hInitHit
    split at hInitHit
    · rename_i hc; exact hc.2
    · rw [getD_replicate_zero] at hInitHit; simp at hInitHit
  have hpIdx_lt : ∀ i, i ≤ L → pIdx i < 16 := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; exact hpIdx0_lt
    · have hm := (hRawValid (i - 1) (by omega)).1
      rwa [show i - 1 + 1 = i by omega] at hm
  set k := codeOfIdx cf.r idx
  -- K3 round-trip on every step `i < L` via `lookupBimodOp_complete` -> `lookupBimodOp_sound`!
  have hK3Step : ∀ i (hi : i < L),
      let st := T.steps[i]!
      let M := wdict[st.bIdx]!.toTE
      let topCode := TangleEngine.sliceCode M.nTop (fun s => st.topMap[s]!) k
      let botCode := TangleEngine.sliceCode M.nBot (fun s => (#[] : Array Nat)[s]!) k
      ∃ cols : Nat → TangleEngine.Col4,
        cols M.lu1 = ⟨pIdx i / 4, by have := hpIdx_lt i (by omega); omega⟩ ∧
        cols M.lv1 = ⟨pIdx i % 4, by have := hpIdx_lt i (by omega); omega⟩ ∧
        cols M.lu2 = ⟨pIdx (i + 1) / 4, by have := hpIdx_lt (i + 1) (by omega); omega⟩ ∧
        cols M.lv2 = ⟨pIdx (i + 1) % 4, by have := hpIdx_lt (i + 1) (by omega); omega⟩ ∧
        TangleEngine.BimodValidCol M [] [] [] topCode botCode cols := by
    intro i hi
    have hVi_exec : FastTangleExec.checkBimodAtomValid wdict[T.steps[i]!.bIdx]! = true := by
      rw [Array.all_eq_true] at hWValid
      have hbi := hbIdx i hi
      rw [getElem!_pos wdict _ hbi]
      exact hWValid _ hbi
    have hVi : TangleEngine.checkBimodAtomValid wdict[T.steps[i]!.bIdx]!.toTE = true := by
      rwa [FastTangleBridge.checkBimodAtomValid_eq]
    have htP := isProperOpenArc_of_contig cf.r T.steps[i]!.topMap _ k hkProp (hStEmb i hi).2.2.1
    have hbP : TangleEngine.isProperOpenArc (wdict[T.steps[i]!.bIdx]!.toTE.orient false).nBot
        (TangleEngine.sliceCode wdict[T.steps[i]!.bIdx]!.toTE.nBot (fun s => (#[] : Array Nat)[s]!) k) = true := by
      have h0 : wdict[T.steps[i]!.bIdx]!.toTE.nBot = 0 := hnb0 i hi
      show TangleEngine.isProperOpenArc wdict[T.steps[i]!.bIdx]!.toTE.nBot _ = true
      rw [h0]; rfl
    have hrv := hRawValid i hi
    dsimp only at hrv
    have hop := TangleEngine.lookupBimodOp_complete wdict[T.steps[i]!.bIdx]!.toTE hVi false _ _
      htP hbP (colsRaw i) hrv.2.2.2
    have e1 : colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lu1 = ⟨pIdx i / 4, by have := hpIdx_lt i (by omega); omega⟩ := by
      apply Fin.ext; dsimp only
      have := (colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lu1).isLt
      have := (colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lv1).isLt
      have := hrv.2.1; omega
    have e2 : colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lv1 = ⟨pIdx i % 4, by have := hpIdx_lt i (by omega); omega⟩ := by
      apply Fin.ext; dsimp only
      have := (colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lu1).isLt
      have := (colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lv1).isLt
      have := hrv.2.1; omega
    have e3 : colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lu2 = ⟨pIdx (i + 1) / 4, by have := hpIdx_lt (i + 1) (by omega); omega⟩ := by
      apply Fin.ext; dsimp only
      have := (colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lu2).isLt
      have := (colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lv2).isLt
      have := hrv.2.2.1; omega
    have e4 : colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lv2 = ⟨pIdx (i + 1) % 4, by have := hpIdx_lt (i + 1) (by omega); omega⟩ := by
      apply Fin.ext; dsimp only
      have := (colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lu2).isLt
      have := (colsRaw i wdict[T.steps[i]!.bIdx]!.toTE.lv2).isLt
      have := hrv.2.2.1; omega
    rw [show (wdict[T.steps[i]!.bIdx]!.toTE.orient false) = wdict[T.steps[i]!.bIdx]!.toTE from rfl] at hop
    rw [e1, e2, e3, e4] at hop
    exact TangleEngine.lookupBimodOp_sound wdict[T.steps[i]!.bIdx]!.toTE hVi false _ _ _ _ _ _ hop
  classical
  let colsK3 : Nat → Nat → TangleEngine.Col4 := fun i x =>
    if hi : i < L then Classical.choose (hK3Step i hi) x else 0
  have hK3_spec : ∀ i (hi : i < L),
      let st := T.steps[i]!
      let M := wdict[st.bIdx]!.toTE
      let topCode := TangleEngine.sliceCode M.nTop (fun s => st.topMap[s]!) k
      let botCode := TangleEngine.sliceCode M.nBot (fun s => (#[] : Array Nat)[s]!) k
      colsK3 i M.lu1 = ⟨pIdx i / 4, by have := hpIdx_lt i (by omega); omega⟩ ∧
      colsK3 i M.lv1 = ⟨pIdx i % 4, by have := hpIdx_lt i (by omega); omega⟩ ∧
      colsK3 i M.lu2 = ⟨pIdx (i + 1) / 4, by have := hpIdx_lt (i + 1) (by omega); omega⟩ ∧
      colsK3 i M.lv2 = ⟨pIdx (i + 1) % 4, by have := hpIdx_lt (i + 1) (by omega); omega⟩ ∧
      TangleEngine.BimodValidCol M [] [] [] topCode botCode (colsK3 i) := by
    intro i hi
    have hc_eq : colsK3 i = Classical.choose (hK3Step i hi) := by
      funext x; dsimp [colsK3]; exact dite_eq_left hi
    dsimp only
    rw [hc_eq]
    exact Classical.choose_spec (hK3Step i hi)
  have hGlue : ∀ i, i < L →
      let M := wdict[T.steps[i]!.bIdx]!
      let prev := (i + L - 1) % L
      let Mprev := wdict[T.steps[prev]!.bIdx]!
      colsK3 i M.lu1 = colsK3 prev Mprev.lu2 ∧
      colsK3 i M.lv1 = colsK3 prev Mprev.lv2 := by
    intro i hi
    set prev := (i + L - 1) % L
    have hprev_lt : prev < L := Nat.mod_lt _ (by omega)
    have hs_cur := hK3_spec i hi
    have hs_prev := hK3_spec prev hprev_lt
    dsimp only at hs_cur hs_prev ⊢
    have hp_eq : pIdx i = pIdx (prev + 1) := by
      by_cases hi0 : i = 0
      · subst hi0
        have hpv : prev = L - 1 := by
          dsimp [prev]; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hpv, show L - 1 + 1 = L by omega, hpIdx0_eq, hPeqL]
      · have hpv : prev = i - 1 := by
          dsimp [prev]
          rw [show i + L - 1 = (i - 1) + 1 * L by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hpv, show i - 1 + 1 = i by omega]
    refine ⟨?_, ?_⟩
    · apply Fin.ext
      change (colsK3 i wdict[T.steps[i]!.bIdx]!.toTE.lu1).val =
             (colsK3 prev wdict[T.steps[prev]!.bIdx]!.toTE.lu2).val
      rw [hs_cur.1, hs_prev.2.2.1]; dsimp only; rw [hp_eq]
    · apply Fin.ext
      change (colsK3 i wdict[T.steps[i]!.bIdx]!.toTE.lv1).val =
             (colsK3 prev wdict[T.steps[prev]!.bIdx]!.toTE.lv2).val
      rw [hs_cur.2.1, hs_prev.2.2.2.1]; dsimp only; rw [hp_eq]
  let lam : Nat → Nat := fun a =>
    let (s, x) := T.owner[a]!
    (colsK3 s x).val
  have hlam_lt : ∀ a, lam a < 4 := fun a => (colsK3 _ _).isLt
  have hAgree : ∀ i, i < L → ∀ x, x < wdict[T.steps[i]!.bIdx]!.mLocal →
      lam (T.steps[i]!.intMap[x]!) = (colsK3 i x).val := by
    intro i hi x hx
    have hfb := (hStEmb i hi).2.2.2.2.2 x hx
    have heq := traceFollowBack_eq wdict T.steps colsK3 hL_pos hGlue (T.owner[T.steps[i]!.intMap[x]!]!) L (i, x) hi hfb
    dsimp only [lam]
    exact congrArg Fin.val heq.symm
  dsimp only [DCheck.extendsQ]
  rw [← extCAux_nil_eq_extAux']
  refine DCheck.CG.extCAux_complete (DCheck.Conf.of18 cf.to18) [] [] k lam hlam_lt
    ?_ ?_ cf.m #[] (by simp; rfl) (by simp)
  · intro a ha t ht
    dsimp only [DCheck.Conf.of18, FastTangleExec.Conf.to18] at ha ht ⊢
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    have hcov := (hCfCov a ha).1 t ht
    rw [List.any_eq_true] at hcov
    obtain ⟨i, hi_mem, hslot⟩ := hcov
    rw [List.mem_range] at hi_mem
    have hO := checkBimodAtomBounds_orient wdict[T.steps[i]!.bIdx]! false (hmB i hi_mem)
    have hspec_i := hK3_spec i hi_mem
    dsimp only at hspec_i
    have him_sz : T.steps[i]!.intMap.size = wdict[T.steps[i]!.bIdx]!.mLocal :=
      (hStEmb i hi_mem).2.2.2.1
    have hslot_te : TangleEngine.checkRingEdgeInSlotFrom 0 T.steps[i]!.intMap T.steps[i]!.topMap
        wdict[T.steps[i]!.bIdx]!.toTE.topAdj a t = true := hslot
    exact checkRingEdgeInSlotFrom_spec' 0 T.steps[i]!.intMap T.steps[i]!.topMap
      wdict[T.steps[i]!.bIdx]!.toTE.topAdj wdict[T.steps[i]!.bIdx]!.mLocal wdict[T.steps[i]!.bIdx]!.nTop
      k a t lam (colsK3 i) him_sz (fun x _ hx => hAgree i hi_mem x hx)
      (fun x hx tLoc htLoc => ⟨hO.2.2.2.2.2.2.2.1 x hx tLoc htLoc,
        fun he => (hspec_i.2.2.2.2.1 x hx tLoc htLoc).2 rfl (Fin.ext he)⟩) hslot_te
  · intro a ha b hb hba
    dsimp only [DCheck.Conf.of18, FastTangleExec.Conf.to18] at ha hb ⊢
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    have hcov := (hCfCov a ha).2 b hb
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hcov
    rcases hcov with hge | ⟨i, hi_mem, hslot⟩
    · omega
    · have hspec_i := hK3_spec i hi_mem
      dsimp only at hspec_i
      have him_sz : T.steps[i]!.intMap.size = wdict[T.steps[i]!.bIdx]!.mLocal :=
        (hStEmb i hi_mem).2.2.2.1
      have hslot_te : TangleEngine.checkIntEdgeInSlotFrom 0 T.steps[i]!.intMap
          wdict[T.steps[i]!.bIdx]!.toTE.intAdj a b = true := hslot
      exact checkIntEdgeInSlotFrom_spec' 0 T.steps[i]!.intMap wdict[T.steps[i]!.bIdx]!.toTE.intAdj
        wdict[T.steps[i]!.bIdx]!.mLocal a b lam (colsK3 i) him_sz
        (fun x _ hx => hAgree i hi_mem x hx)
        (fun x hx y hy hyx => (hspec_i.2.2.2.2.2.2 x hx y hy hyx).2 rfl) hslot_te

private theorem slotRingCompat_pullback_k3 {n : Nat} (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat))
    (ρ : Nat → Fin n) (c : Fin n → Fin 4) (lam : Fin cf.to18.m → Fin 4)
    (hX : XCompat (DCheck.Conf.of18 cf.to18) eqR eqI ρ c lam)
    (g : Fin 4 → Fin 4) (hg : Function.Injective g) (kCan : Nat)
    (hkCol : ∀ t, t < cf.r → DCheck.col kCan t = (g (c (ρ t))).val)
    (intMap ringMap : Array Nat) (mLocal nArc : Nat)
    (slotRingAdj : Array (Array Nat)) (slotEqR : List (Nat × Nat))
    (hContig : FastTangleExec.checkContigRingArc cf.r ringMap nArc = true)
    (hRC : FastTangleExec.checkSlotRingCompat cf eqR intMap ringMap mLocal slotRingAdj slotEqR = true)
    (hArcLt : ∀ x, x < mLocal → ∀ tLoc ∈ slotRingAdj[x]!, tLoc < nArc) :
    let globalCol : Nat → TangleEngine.Col4 := fun a => if ha : a < cf.to18.m then g (lam ⟨a, ha⟩) else 0
    ∀ x, x < mLocal → ∀ tLoc ∈ slotRingAdj[x]!,
      (slotEqR.contains (tLoc, x) = true →
        TangleEngine.colFin (TangleEngine.sliceCode nArc (fun s => ringMap[s]!) kCan) tLoc = globalCol (intMap[x]!)) ∧
      (slotEqR.contains (tLoc, x) = false →
        TangleEngine.colFin (TangleEngine.sliceCode nArc (fun s => ringMap[s]!) kCan) tLoc ≠ globalCol (intMap[x]!)) := by
  intro globalCol x hx tLoc htLoc
  have htLoc_lt := hArcLt x hx tLoc htLoc
  simp only [FastTangleExec.checkContigRingArc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc] at hContig
  have ht_lt : ringMap[tLoc]! < cf.r := hContig.2.1 tLoc htLoc_lt
  simp only [FastTangleExec.checkSlotRingCompat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range, beq_iff_eq] at hRC
  obtain ⟨hax, hrx⟩ := hRC.2 x hx
  obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 htLoc
  obtain ⟨hmem_cf, heq_c⟩ := hrx idx hidx
  have hat : ringAdjOf (DCheck.Conf.of18 cf.to18) ⟨intMap[x]!, hax⟩ (ringMap[(slotRingAdj[x]!)[idx]]!) = true :=
    decide_eq_true (Array.contains_iff_mem.1 hmem_cf)
  have hx1 := hX.1 ⟨intMap[x]!, hax⟩ _ hat
  have hcol_eq : TangleEngine.colFin (TangleEngine.sliceCode nArc (fun s => ringMap[s]!) kCan) ((slotRingAdj[x]!)[idx]) =
      g (c (ρ (ringMap[(slotRingAdj[x]!)[idx]]!))) := by
    apply Fin.ext; show DCheck.col (TangleEngine.sliceCode nArc (fun s => ringMap[s]!) kCan) _ = _
    rw [TangleEngine.col_sliceCode _ _ _ _ htLoc_lt, hkCol _ ht_lt]
  have hg_eq : globalCol (intMap[x]!) = g (lam ⟨intMap[x]!, hax⟩) := dite_eq_left hax
  rw [hcol_eq, hg_eq]
  exact ⟨fun hc => congrArg g (hx1.1 (heq_c ▸ hc)),
         fun hc hge => hx1.2 (heq_c ▸ hc) (hg hge)⟩

private theorem slotIntCompat_pullback_k3 {n : Nat} (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat))
    (ρ : Nat → Fin n) (c : Fin n → Fin 4) (lam : Fin cf.to18.m → Fin 4)
    (hX : XCompat (DCheck.Conf.of18 cf.to18) eqR eqI ρ c lam)
    (g : Fin 4 → Fin 4) (hg : Function.Injective g)
    (intMap : Array Nat) (mLocal : Nat)
    (slotIntAdj : Array (Array Nat)) (slotEqI : List (Nat × Nat))
    (hIC : FastTangleExec.checkSlotIntCompat cf eqI intMap mLocal slotIntAdj slotEqI = true) :
    let globalCol : Nat → TangleEngine.Col4 := fun a => if ha : a < cf.to18.m then g (lam ⟨a, ha⟩) else 0
    ∀ x, x < mLocal → ∀ y ∈ slotIntAdj[x]!, y < x →
      ((slotEqI.contains (y, x) || slotEqI.contains (x, y)) = true →
        globalCol (intMap[y]!) = globalCol (intMap[x]!)) ∧
      ((slotEqI.contains (y, x) || slotEqI.contains (x, y)) = false →
        globalCol (intMap[y]!) ≠ globalCol (intMap[x]!)) := by
  intro globalCol x hx y hy hyx
  simp only [FastTangleExec.checkSlotIntCompat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range] at hIC
  obtain ⟨hax, hix⟩ := hIC.2 x hx
  obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 hy
  have hiy := hix idx hidx
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hiy
  rcases hiy with hge | ⟨⟨hby, hmem_cf⟩, heq_c⟩
  · omega
  · have hab : intAdjOf (DCheck.Conf.of18 cf.to18) ⟨intMap[x]!, hax⟩ ⟨intMap[(slotIntAdj[x]!)[idx]]!, hby⟩ = true :=
      decide_eq_true (Array.contains_iff_mem.1 hmem_cf)
    have hx2 := hX.2 ⟨intMap[x]!, hax⟩ ⟨intMap[(slotIntAdj[x]!)[idx]]!, hby⟩ hab
    have hgx : globalCol (intMap[x]!) = g (lam ⟨intMap[x]!, hax⟩) := dite_eq_left hax
    have hgy : globalCol (intMap[(slotIntAdj[x]!)[idx]]!) = g (lam ⟨intMap[(slotIntAdj[x]!)[idx]]!, hby⟩) := dite_eq_left hby
    rw [hgx, hgy]
    exact ⟨fun hc => congrArg g (hx2.1 (heq_c ▸ hc)),
           fun hc hge' => hx2.2 (heq_c ▸ hc) (hg hge')⟩

/-- **3C-1 (`evalMarkedWordK3` completeness on `XCompat`, `0` DFS fallback)**:
Any `XCompat` witness evaluates to `true` under `K3SynthMarked200.evalMarkedWordK3`! -/
theorem evalMarkedWordK3_complete_XCompat {n : Nat} {T G : SphericalMap n} {ρ : Nat → Fin n}
    (dict : FastTangleExec.PrimeDict) (md : K3SynthMarked200.MarkedK3Dict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (eqR eqI : List (Nat × Nat)) (cf : FastTangleExec.Conf) (hr2 : 2 ≤ cf.to18.r)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hMValid : K3SynthMarked200.checkMarkedK3Dict dict md = true)
    (hMSlots : K3SynthMarked200.checkWordMarkedInK3Dict md W ms = true)
    (hBounds : checkWordBounds dict W = true)
    (hMEmb : FastTangleExec.checkMarkedWordEmbed dict W ms eqR eqI cf = true)
    {ι : Fin cf.to18.m → Fin n}
    (O : ConfigOccW T G cf.to18.r cf.to18.m ρ ι
      (intAdjOf (DCheck.Conf.of18 cf.to18)) (ringAdjOf (DCheck.Conf.of18 cf.to18)))
    {c : Fin n → Fin 4} (hc : KempeSlide.ProperOff G.graph O.hole c) (lam : Fin cf.to18.m → Fin 4)
    (hX : XCompat (DCheck.Conf.of18 cf.to18) eqR eqI ρ c lam) :
    K3SynthMarked200.evalMarkedWordK3 dict md W ms
      (DCheck.canon cf.to18.r (DCheck.R2.code (ringSeq ρ c) cf.to18.r)) = true := by
  have hr_eq : cf.to18.r = cf.r := rfl
  have hr2' : 2 ≤ cf.r := hr2
  set kCan := DCheck.canon cf.to18.r (DCheck.R2.code (ringSeq ρ c) cf.to18.r)
  obtain ⟨g, hg, heq⟩ := DCheck.R2.canon_rename cf.to18.r (ringSeq ρ c) (ringSeq_lt ρ c)
  have hkCol : ∀ t, t < cf.r → DCheck.col kCan t = (g (c (ρ t))).val := by
    intro t ht
    have e1 : (⟨ringSeq ρ c t % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c (ρ t) :=
      Fin.ext (Nat.mod_eq_of_lt (c (ρ t)).isLt)
    show DCheck.col (DCheck.canon cf.to18.r (DCheck.R2.code (ringSeq ρ c) cf.to18.r)) t = _
    rw [heq, DCheck.R2.col_code (fun t => (g ⟨ringSeq ρ c t % 4, Nat.mod_lt _ (by decide)⟩).val)
      (fun _ => Fin.isLt _) cf.to18.r t ht]
    exact congrArg (fun x => (g x).val) e1
  have hkProp : ∀ i, i < cf.r → DCheck.col kCan i ≠ DCheck.col kCan ((i + 1) % cf.r) := by
    intro i hi
    rw [hkCol i hi, hkCol ((i + 1) % cf.r) (Nat.mod_lt _ (by omega))]
    intro h
    have hce : c (ρ i) = c (ρ ((i + 1) % cf.r)) := hg (Fin.ext h)
    by_cases hi1 : i + 1 < cf.r
    · rw [Nat.mod_eq_of_lt hi1] at hce; exact O.ring_proper hc i hce
    · rw [show (i + 1) % cf.r = 0 by rw [show i + 1 = cf.r by omega, Nat.mod_self]] at hce
      exact O.ring_proper_wrap hc i (by rw [hr_eq]; omega) hce
  simp only [checkWordBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.mem_toList_iff] at hBounds
  rcases hBounds with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hlBounds⟩, hrBounds⟩, hmBounds⟩
  have hValidTE : TangleEngine.checkPrimeDictValid dict.toTE = true := by
    rwa [FastTangleBridge.checkPrimeDictValid_eq]
  simp only [K3SynthMarked200.checkMarkedK3Dict, Bool.and_eq_true] at hMValid
  rcases hMValid with ⟨⟨hMLValid, hMBValid⟩, hMRValid⟩
  simp only [K3SynthMarked200.checkWordMarkedInK3Dict, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at hMSlots
  rcases hMSlots with ⟨⟨hSlotL, hSlotR⟩, hSlotM⟩
  simp only [FastTangleExec.checkMarkedWordEmbed, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, and_assoc] at hMEmb
  obtain ⟨hlIdx, hrIdx, hmIdx, _, _, _, _, _, _, _,
    hContL, hContR, hRCL, hICL, hRCR, hICR, hLPu, hLPv, hRPu, hRPv, hMids⟩ := hMEmb
  have hlValid : TangleEngine.checkCapAtomValid dict.capsL[W.lIdx]!.toTE = true := by
    simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
    have := hValidTE.1.1 W.lIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hlIdx)
    simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.capsL W.lIdx hlIdx] using this
  have hrValid : TangleEngine.checkCapAtomValid dict.capsR[W.rIdx]!.toTE = true := by
    simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
    have := hValidTE.2 W.rIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hrIdx)
    simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.capsR W.rIdx hrIdx] using this
  let globalCol : Nat → TangleEngine.Col4 := fun a => if ha : a < cf.to18.m then g (lam ⟨a, ha⟩) else 0
  let CL := dict.capsL[W.lIdx]!.toTE.orient W.lTau
  let CR := dict.capsR[W.rIdx]!.toTE.orient W.rTau
  have hCL_eq := FastTangleBridge.CapAtomSpec_orient_toTE dict.capsL[W.lIdx]! W.lTau
  have hCR_eq := FastTangleBridge.CapAtomSpec_orient_toTE dict.capsR[W.rIdx]! W.rTau
  have hLHit : K3SynthMarked200.evalMarkedCapSlotK3 dict.capsL md.capsL W.lIdx W.lTau ms.lEqR ms.lEqI
      (TangleEngine.sliceCode CL.nRing (fun s => W.emb.lRingMap[s]!) kCan)
      (globalCol (W.emb.polePairs[0]!).1) (globalCol (W.emb.polePairs[0]!).2) = true := by
    have hpu_eq : CL.poleU = (dict.capsL[W.lIdx]!.orient W.lTau).poleU := by dsimp [CL]; rw [hCL_eq]; rfl
    have hpv_eq : CL.poleV = (dict.capsL[W.lIdx]!.orient W.lTau).poleV := by dsimp [CL]; rw [hCL_eq]; rfl
    have hnr_eq : CL.nRing = (dict.capsL[W.lIdx]!.orient W.lTau).nRing := by dsimp [CL]; rw [hCL_eq]; rfl
    have hm_eq : CL.mLocal = (dict.capsL[W.lIdx]!.orient W.lTau).mLocal := by dsimp [CL]; rw [hCL_eq]; rfl
    have hra_eq : CL.ringAdj = (dict.capsL[W.lIdx]!.orient W.lTau).ringAdj := by dsimp [CL]; rw [hCL_eq]; rfl
    have hia_eq : CL.intAdj = (dict.capsL[W.lIdx]!.orient W.lTau).intAdj := by dsimp [CL]; rw [hCL_eq]; rfl
    rw [← hLPu, ← hLPv, ← hpu_eq, ← hpv_eq]
    refine K3SynthMarked200.evalMarkedCapSlotK3_complete hlValid hMLValid hSlotL
      (by dsimp [CL]; rw [hnr_eq]; exact isProperOpenArc_of_contig cf.r W.emb.lRingMap _ kCan hkProp hContL)
      (fun x => globalCol (W.emb.lIntMap[x]!)) ⟨?_, ?_⟩
    · show ∀ x < CL.mLocal, ∀ tLoc ∈ CL.ringAdj[x]!, _
      rw [hm_eq, hra_eq, hnr_eq]
      exact slotRingCompat_pullback_k3 cf eqR eqI ρ c lam hX g hg kCan hkCol
        W.emb.lIntMap W.emb.lRingMap _ _ _ ms.lEqR hContL hRCL
        (checkCapAtomBounds_orient _ W.lTau hlBounds).2.2.2.2
    · show ∀ x < CL.mLocal, ∀ y ∈ CL.intAdj[x]!, _
      rw [hm_eq, hia_eq]
      exact slotIntCompat_pullback_k3 cf eqR eqI ρ c lam hX g hg
        W.emb.lIntMap _ _ ms.lEqI hICL
  have hRHit : K3SynthMarked200.evalMarkedCapSlotK3 dict.capsR md.capsR W.rIdx W.rTau ms.rEqR ms.rEqI
      (TangleEngine.sliceCode CR.nRing (fun s => W.emb.rRingMap[s]!) kCan)
      (globalCol (W.emb.polePairs[W.mids.size]!).1) (globalCol (W.emb.polePairs[W.mids.size]!).2) = true := by
    have hpu_eq : CR.poleU = (dict.capsR[W.rIdx]!.orient W.rTau).poleU := by dsimp [CR]; rw [hCR_eq]; rfl
    have hpv_eq : CR.poleV = (dict.capsR[W.rIdx]!.orient W.rTau).poleV := by dsimp [CR]; rw [hCR_eq]; rfl
    have hnr_eq : CR.nRing = (dict.capsR[W.rIdx]!.orient W.rTau).nRing := by dsimp [CR]; rw [hCR_eq]; rfl
    have hm_eq : CR.mLocal = (dict.capsR[W.rIdx]!.orient W.rTau).mLocal := by dsimp [CR]; rw [hCR_eq]; rfl
    have hra_eq : CR.ringAdj = (dict.capsR[W.rIdx]!.orient W.rTau).ringAdj := by dsimp [CR]; rw [hCR_eq]; rfl
    have hia_eq : CR.intAdj = (dict.capsR[W.rIdx]!.orient W.rTau).intAdj := by dsimp [CR]; rw [hCR_eq]; rfl
    rw [← hRPu, ← hRPv, ← hpu_eq, ← hpv_eq]
    refine K3SynthMarked200.evalMarkedCapSlotK3_complete hrValid hMRValid hSlotR
      (by dsimp [CR]; rw [hnr_eq]; exact isProperOpenArc_of_contig cf.r W.emb.rRingMap _ kCan hkProp hContR)
      (fun x => globalCol (W.emb.rIntMap[x]!)) ⟨?_, ?_⟩
    · show ∀ x < CR.mLocal, ∀ tLoc ∈ CR.ringAdj[x]!, _
      rw [hm_eq, hra_eq, hnr_eq]
      exact slotRingCompat_pullback_k3 cf eqR eqI ρ c lam hX g hg kCan hkCol
        W.emb.rIntMap W.emb.rRingMap _ _ _ ms.rEqR hContR hRCR
        (checkCapAtomBounds_orient _ W.rTau hrBounds).2.2.2.2
    · show ∀ x < CR.mLocal, ∀ y ∈ CR.intAdj[x]!, _
      rw [hm_eq, hia_eq]
      exact slotIntCompat_pullback_k3 cf eqR eqI ρ c lam hX g hg
        W.emb.rIntMap _ _ ms.rEqI hICR
  have hChain : ∀ len, len ≤ W.mids.size →
      ((List.range len).foldl (fun mask i =>
        let (mIdx, mTau) := W.mids[i]!
        let Mo := (dict.bimods[mIdx]!.toTE).orient mTau
        let topCode := TangleEngine.sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) kCan
        let botCode := TangleEngine.sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) kCan
        TangleEngine.applyTrans
          (K3SynthMarked200.evalMarkedBimodSlotK3 dict.bimods md.bimods mIdx mTau
            (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) mask)
        (K3SynthMarked200.evalMarkedCapSlotK3 dict.capsL md.capsL W.lIdx W.lTau ms.lEqR ms.lEqI
          (TangleEngine.sliceCode CL.nRing (fun s => W.emb.lRingMap[s]!) kCan)))
        (globalCol (W.emb.polePairs[len]!).1) (globalCol (W.emb.polePairs[len]!).2) = true := by
    intro len
    induction len with
    | zero => intro _; exact hLHit
    | succ len ih =>
        intro hle
        have hlen : len < W.mids.size := by omega
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases hm_pair : W.mids[len]! with ⟨mIdx, mTau⟩
        dsimp only
        rw [TangleEngine.applyTrans_iff]
        refine ⟨globalCol (W.emb.polePairs[len]!).1, globalCol (W.emb.polePairs[len]!).2, ih (by omega), ?_⟩
        have hm_i := hMids len hlen
        have hsl_i := hSlotM len hlen
        rw [hm_pair] at hm_i hsl_i
        dsimp only at hm_i hsl_i ⊢
        obtain ⟨hContT, hContB, hRCT, hRCB, hICM, imu1, imv1, imu2, imv2⟩ := hm_i
        have hmi : mIdx < dict.bimods.size := by
          have := hmIdx len hlen; rw [← getElem!_pos W.mids len hlen, hm_pair] at this; exact this
        have hbValid : TangleEngine.checkBimodAtomValid dict.bimods[mIdx]!.toTE = true := by
          simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
          have := hValidTE.1.2 mIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hmi)
          simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.bimods mIdx hmi] using this
        have hbBounds : checkBimodAtomBounds dict.bimods[mIdx]! = true := by
          have hmem : (mIdx, mTau) ∈ W.mids := by
            rw [← hm_pair, getElem!_pos W.mids len hlen]; exact Array.getElem_mem hlen
          exact hmBounds (mIdx, mTau) hmem
        have hMo_eq := FastTangleBridge.BimodAtomSpec_orient_toTE dict.bimods[mIdx]! mTau
        let Mo := dict.bimods[mIdx]!.toTE.orient mTau
        have hu1_eq : Mo.lu1 = (dict.bimods[mIdx]!.orient mTau).lu1 := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hv1_eq : Mo.lv1 = (dict.bimods[mIdx]!.orient mTau).lv1 := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hu2_eq : Mo.lu2 = (dict.bimods[mIdx]!.orient mTau).lu2 := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hv2_eq : Mo.lv2 = (dict.bimods[mIdx]!.orient mTau).lv2 := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hnt_eq : Mo.nTop = (dict.bimods[mIdx]!.orient mTau).nTop := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hnb_eq : Mo.nBot = (dict.bimods[mIdx]!.orient mTau).nBot := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hm_eq : Mo.mLocal = (dict.bimods[mIdx]!.orient mTau).mLocal := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hta_eq : Mo.topAdj = (dict.bimods[mIdx]!.orient mTau).topAdj := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hba_eq : Mo.botAdj = (dict.bimods[mIdx]!.orient mTau).botAdj := by dsimp [Mo]; rw [hMo_eq]; rfl
        have hia_eq : Mo.intAdj = (dict.bimods[mIdx]!.orient mTau).intAdj := by dsimp [Mo]; rw [hMo_eq]; rfl
        rw [← imu1, ← imv1, ← imu2, ← imv2, ← hu1_eq, ← hv1_eq, ← hu2_eq, ← hv2_eq]
        refine K3SynthMarked200.evalMarkedBimodSlotK3_complete hbValid hMBValid hsl_i
          (hnt_eq ▸ isProperOpenArc_of_contig cf.r (W.emb.mTopMaps[len]!) _ kCan hkProp hContT)
          (hnb_eq ▸ isProperOpenArc_of_contig cf.r (W.emb.mBotMaps[len]!) _ kCan hkProp hContB)
          (fun x => globalCol ((W.emb.mIntMaps[len]!)[x]!)) ⟨?_, ?_, ?_⟩
        · show ∀ x < Mo.mLocal, ∀ tLoc ∈ Mo.topAdj[x]!, _
          rw [hm_eq, hta_eq, hnt_eq]
          exact slotRingCompat_pullback_k3 cf eqR eqI ρ c lam hX g hg kCan hkCol
            (W.emb.mIntMaps[len]!) (W.emb.mTopMaps[len]!) _ _ _ (ms.mEqT[len]!) hContT hRCT
            (checkBimodAtomBounds_orient _ mTau hbBounds).2.2.2.2.2.2.2.1
        · show ∀ x < Mo.mLocal, ∀ tLoc ∈ Mo.botAdj[x]!, _
          rw [hm_eq, hba_eq, hnb_eq]
          exact slotRingCompat_pullback_k3 cf eqR eqI ρ c lam hX g hg kCan hkCol
            (W.emb.mIntMaps[len]!) (W.emb.mBotMaps[len]!) _ _ _ (ms.mEqB[len]!) hContB hRCB
            (checkBimodAtomBounds_orient _ mTau hbBounds).2.2.2.2.2.2.2.2
        · show ∀ x < Mo.mLocal, ∀ y ∈ Mo.intAdj[x]!, _
          rw [hm_eq, hia_eq]
          exact slotIntCompat_pullback_k3 cf eqR eqI ρ c lam hX g hg
            (W.emb.mIntMaps[len]!) _ _ (ms.mEqI[len]!) hICM
  unfold K3SynthMarked200.evalMarkedWordK3
  dsimp only
  rw [TangleEngine.pairContract_iff]
  exact ⟨_, _, hChain W.mids.size (Nat.le_refl _), hRHit⟩

/-- **3C-2 (`evalMarkedWordMask` completeness from `evalMarkedWordK3`, `0` DFS fallback)**:
Routes `evalMarkedWordK3` into bit-parallel `evalMarkedWordMask` purely via
`K3SynthMarked200.evalMarkedCapSlotK3_sound` and `evalMarkedBimodSlotK3_sound`! -/
theorem evalMarkedWordMask_of_evalMarkedWordK3 {dict : FastTangleExec.PrimeDict}
    {md : K3SynthMarked200.MarkedK3Dict}
    {W : FastTangleExec.GluingWordSpec} {ms : FastTangleExec.MarkedSlotArgs}
    {cf : FastTangleExec.Conf} {eqR eqI : List (Nat × Nat)} {k : Nat}
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hMValid : K3SynthMarked200.checkMarkedK3Dict dict md = true)
    (hShape : checkConfShape cf = true)
    (hBounds : checkWordBounds dict W = true)
    (hMEmb : FastTangleExec.checkMarkedWordEmbed dict W ms eqR eqI cf = true)
    (hk : k ∈ DCheck.ringColourings cf.to18.r)
    (heval : K3SynthMarked200.evalMarkedWordK3 dict md W ms k = true) :
    (evalMarkedWordMask (buildRingCtx cf.r) dict W ms).testBit (idxOfCode k (cf.r - 1)) = true := by
  have hr2 : 2 ≤ cf.r := by
    simp only [checkConfShape, Bool.and_eq_true, decide_eq_true_eq] at hShape
    exact hShape.1.1.1.1.1.2
  have hkProps := ringColourings_props cf.r hr2 k hk
  rcases hkProps with ⟨hk0, hkHigh, hkProp, _⟩
  have hstep_ne : ∀ t, t + 1 < cf.r → DCheck.col k t ≠ DCheck.col k (t + 1) := by
    intro t ht; have h := hkProp t (by omega); rwa [Nat.mod_eq_of_lt ht] at h
  set idx := idxOfCode k (cf.r - 1)
  have hidx : idx < pow3 (cf.r - 1) := idxOfCode_lt k (cf.r - 1) (fun t ht => hstep_ne t (by omega))
  have hk_eq : codeOfIdx cf.r idx = k := codeOfIdx_idxOfCode hk0 hkHigh hstep_ne
  have hcol_last : colOfIdx idx (cf.r - 1) ≠ 0 := by
    rw [colOfIdx_idxOfCode hk0 hstep_ne (cf.r - 1) (by omega), ← hk0]
    have h := hkProp (cf.r - 1) (by omega)
    rwa [show (cf.r - 1 + 1) % cf.r = 0 by rw [show cf.r - 1 + 1 = cf.r by omega, Nat.mod_self]] at h
  have hprop_bit : (buildRingCtx cf.r).prop.testBit idx = true := by
    rw [testBit_ringCtx_prop cf.r idx (by omega), decide_eq_true ⟨hidx, hcol_last⟩]
  simp only [checkWordBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.mem_toList_iff] at hBounds
  rcases hBounds with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hlBounds⟩, hrBounds⟩, hmBounds⟩
  have hValidTE : TangleEngine.checkPrimeDictValid dict.toTE = true := by
    rwa [FastTangleBridge.checkPrimeDictValid_eq]
  simp only [K3SynthMarked200.checkMarkedK3Dict, Bool.and_eq_true] at hMValid
  rcases hMValid with ⟨⟨hMLValid, hMBValid⟩, hMRValid⟩
  simp only [FastTangleExec.checkMarkedWordEmbed, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, and_assoc] at hMEmb
  obtain ⟨hlIdx, hrIdx, hmIdx, htm_sz, hbm_sz, _, heqT_sz, heqB_sz, heqI_sz, _,
    hContL, hContR, _, _, _, _, _, _, _, _, hMids⟩ := hMEmb
  have hlValid : TangleEngine.checkCapAtomValid dict.capsL[W.lIdx]!.toTE = true := by
    simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
    have := hValidTE.1.1 W.lIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hlIdx)
    simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.capsL W.lIdx hlIdx] using this
  have hrValid : TangleEngine.checkCapAtomValid dict.capsR[W.rIdx]!.toTE = true := by
    simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
    have := hValidTE.2 W.rIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hrIdx)
    simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.capsR W.rIdx hrIdx] using this
  unfold K3SynthMarked200.evalMarkedWordK3 at heval
  dsimp only at heval
  rw [TangleEngine.pairContract_iff] at heval
  obtain ⟨cuF, cvF, hChain, hRHit⟩ := heval
  rw [← hk_eq] at hChain hRHit
  simp only [FastTangleExec.checkContigRingArc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hContL hContR
  obtain ⟨colsR, hRu, hRv, hVR⟩ :=
    K3SynthMarked200.evalMarkedCapSlotK3_sound hrValid hMRValid hRHit
  have hrVecHit : ((capMaskVec (buildRingCtx cf.r) dict.capsR[W.rIdx]! W.rTau W.emb.rRingMap.toList
      ms.rEqR ms.rEqI).getD (cuF.val * 4 + cvF.val) 0).testBit idx = true := by
    rw [← hRu, ← hRv]
    exact capMaskVec_complete hr2 hidx hprop_bit dict.capsR[W.rIdx]! W.rTau W.emb.rRingMap
      ms.rEqR ms.rEqI hrBounds hContR.1.1 (fun s hs => hContR.1.2 s (by rw [← hContR.1.1]; exact hs)) colsR hVR
  let initM := capMaskVec (buildRingCtx cf.r) dict.capsL[W.lIdx]! W.lTau W.emb.lRingMap.toList ms.lEqR ms.lEqI
  have hStepComplete : ∀ len, len ≤ W.mids.size → ∀ (cu cv : TangleEngine.Col4),
      ((List.range len).foldl (fun mask i =>
        let (mIdx, mTau) := W.mids[i]!
        let Mo := (dict.bimods[mIdx]!.toTE).orient mTau
        let topCode := TangleEngine.sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) (codeOfIdx cf.r idx)
        let botCode := TangleEngine.sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) (codeOfIdx cf.r idx)
        TangleEngine.applyTrans
          (K3SynthMarked200.evalMarkedBimodSlotK3 dict.bimods md.bimods mIdx mTau
            (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) mask)
        (K3SynthMarked200.evalMarkedCapSlotK3 dict.capsL md.capsL W.lIdx W.lTau ms.lEqR ms.lEqI
          (TangleEngine.sliceCode (dict.capsL[W.lIdx]!.toTE.orient W.lTau).nRing
            (fun s => W.emb.lRingMap[s]!) (codeOfIdx cf.r idx)))) cu cv = true →
      (((List.range len).foldl (fun m i =>
        let (mIdx, mTau) := W.mids[i]!
        let M := dict.bimods.getD mIdx default
        bimodStepVec (buildRingCtx cf.r) M mTau (W.emb.mTopMaps[i]!).toList (W.emb.mBotMaps[i]!).toList m
          (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!)) initM).getD (cu.val * 4 + cv.val) 0).testBit idx = true := by
    intro len
    induction len with
    | zero =>
        intro _ cu cv hHitL
        dsimp only [List.range_zero, List.foldl_nil] at hHitL ⊢
        obtain ⟨colsL, hLu, hLv, hVL⟩ :=
          K3SynthMarked200.evalMarkedCapSlotK3_sound hlValid hMLValid hHitL
        rw [← hLu, ← hLv]
        exact capMaskVec_complete hr2 hidx hprop_bit dict.capsL[W.lIdx]! W.lTau W.emb.lRingMap
          ms.lEqR ms.lEqI hlBounds hContL.1.1 (fun s hs => hContL.1.2 s (by rw [← hContL.1.1]; exact hs)) colsL hVL
    | succ len ih =>
        intro hle cu cv hHitM
        have hlen_lt : len < W.mids.size := by omega
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hHitM ⊢
        rcases hm_eq : W.mids[len]! with ⟨mIdx, mTau⟩
        dsimp only at hHitM ⊢
        rw [TangleEngine.applyTrans_iff] at hHitM
        obtain ⟨cuP, cvP, hPrev, hStep⟩ := hHitM
        have hPrevVec := ih (by omega) cuP cvP hPrev
        have hmi : mIdx < dict.bimods.size := by
          have := hmIdx len hlen_lt; rw [← getElem!_pos W.mids len hlen_lt, hm_eq] at this; exact this
        have hbValid : TangleEngine.checkBimodAtomValid dict.bimods[mIdx]!.toTE = true := by
          simp only [TangleEngine.checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValidTE
          have := hValidTE.1.2 mIdx (by simpa [FastTangleExec.PrimeDict.toTE] using hmi)
          simpa [FastTangleExec.PrimeDict.toTE, getElem!_pos dict.bimods mIdx hmi] using this
        have hbBounds : checkBimodAtomBounds dict.bimods[mIdx]! = true := by
          have hmem : (mIdx, mTau) ∈ W.mids := by
            rw [← hm_eq, getElem!_pos W.mids len hlen_lt]; exact Array.getElem_mem hlen_lt
          exact hmBounds (mIdx, mTau) hmem
        rw [hm_eq] at hStep
        dsimp only at hStep
        obtain ⟨colsM, e1, e2, e3, e4, hVM⟩ :=
          K3SynthMarked200.evalMarkedBimodSlotK3_sound hbValid hMBValid hStep
        rw [array_getD_eq_getElem! dict.bimods mIdx hmi, ← e3, ← e4]
        have hm_len := hMids len hlen_lt
        rw [hm_eq] at hm_len
        dsimp only at hm_len
        rcases hm_len with ⟨hContT, hContB, _, _, _, _, _, _, _⟩
        simp only [FastTangleExec.checkContigRingArc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          List.mem_range, decide_eq_true_eq] at hContT hContB
        have hprev_len : ∀ l, ((List.range l).foldl (fun m i =>
            let (mIdx, mTau) := W.mids[i]!
            let M := dict.bimods.getD mIdx default
            bimodStepVec (buildRingCtx cf.r) M mTau (W.emb.mTopMaps[i]!).toList (W.emb.mBotMaps[i]!).toList m
              (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!)) initM).length = 16 := by
          intro l; induction l with
          | zero => exact capMaskVec_length _ _ _ _ _ _
          | succ l _ =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              rcases W.mids[l]! with ⟨mi, mt⟩
              exact bimodStepVec_length _ _ _ _ _ _ _ _ _
        exact bimodStepVec_complete hr2 hidx hprop_bit dict.bimods[mIdx]! mTau
          (W.emb.mTopMaps[len]!) (W.emb.mBotMaps[len]!) _
          (ms.mEqT[len]!) (ms.mEqB[len]!) (ms.mEqI[len]!) (hprev_len len) hbBounds hContT.1.1 hContB.1.1
          (fun s hs => hContT.1.2 s (by rw [← hContT.1.1]; exact hs))
          (fun s hs => hContB.1.2 s (by rw [← hContB.1.1]; exact hs))
          colsM (by rw [e1, e2]; exact hPrevVec) hVM
  have hFinalVecHit := hStepComplete W.mids.size (Nat.le_refl _) cuF cvF hChain
  unfold evalMarkedWordMask
  dsimp only
  rw [array_getD_eq_getElem! dict.capsL W.lIdx hlIdx,
      array_getD_eq_getElem! dict.capsR W.rIdx hrIdx,
      foldMarkedMids_eq_foldl _ _ _ _ _ _ _ _ htm_sz hbm_sz heqT_sz heqB_sz heqI_sz]
  have hfinal_len : ((List.range W.mids.size).foldl (fun m i =>
      let (mIdx, mTau) := W.mids[i]!
      let M := dict.bimods.getD mIdx default
      bimodStepVec (buildRingCtx cf.r) M mTau (W.emb.mTopMaps[i]!).toList (W.emb.mBotMaps[i]!).toList m
        (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!)) initM).length = 16 := by
    clear hFinalVecHit hStepComplete
    induction W.mids.size with
    | zero => exact capMaskVec_length _ _ _ _ _ _
    | succ l _ =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases W.mids[l]! with ⟨mi, mt⟩
        exact bimodStepVec_length _ _ _ _ _ _ _ _ _
  have hrM_len : (capMaskVec (buildRingCtx cf.r) dict.capsR[W.rIdx]! W.rTau W.emb.rRingMap.toList
      ms.rEqR ms.rEqI).length = 16 := capMaskVec_length _ _ _ _ _ _
  rw [testBit_zip_and _ _ 0 idx (by rw [hfinal_len, hrM_len])]
  refine Or.inr ⟨cuF.val * 4 + cvF.val, ?_, hFinalVecHit, hrVecHit⟩
  rw [hfinal_len]
  have := cuF.isLt; have := cvF.isLt; omega

/-! ## 5. `pascalRows`, `PackSteps`, & Forward/Inverse Pascal Transform -/

/-! ### 5.1 `pascalRows` (`Nat.choose`) -/

private theorem nextPascalRowAux_spec :
    ∀ (xs : List Nat) (t off prev : Nat),
      off + xs.length = t →
      prev = Nat.choose t off →
      (∀ j, xs.getD j 0 = Nat.choose t (off + 1 + j)) →
      (nextPascalRowAux prev xs).length = xs.length + 1 ∧
      (∀ j, (nextPascalRowAux prev xs).getD j 0 = Nat.choose (t + 1) (off + 1 + j))
  | [], t, off, prev, hlen, _, _ => by
      have hoff : off = t := by simp at hlen; omega
      subst hoff
      refine ⟨rfl, fun j => ?_⟩
      cases j with
      | zero => simp [nextPascalRowAux]
      | succ j =>
          simp only [nextPascalRowAux, List.getD_cons_succ, List.getD_nil]
          exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | x :: xs, t, off, prev, hlen, hprev, hxs => by
      have hx : x = Nat.choose t (off + 1) := by
        simpa [Nat.add_zero] using hxs 0
      obtain ⟨ih_len, ih_get⟩ :=
        nextPascalRowAux_spec xs t (off + 1) x (by simp at hlen ⊢; omega) hx
          (fun j => by
            have hj := hxs (j + 1)
            simp only [List.getD_cons_succ] at hj
            rw [hj]; congr 1; omega)
      refine ⟨by simp [nextPascalRowAux, ih_len], fun j => ?_⟩
      cases j with
      | zero =>
          simp only [nextPascalRowAux, List.getD_cons_zero, Nat.add_zero, hprev, hx]
          exact (Nat.choose_succ_succ t off).symm
      | succ j =>
          simp only [nextPascalRowAux, List.getD_cons_succ, ih_get j]
          congr 1; omega

private theorem nextPascalRow_spec (cur : List Nat) (t : Nat)
    (hlen : cur.length = t + 1)
    (hget : ∀ k, cur.getD k 0 = Nat.choose t k) :
    (nextPascalRow cur).length = t + 2 ∧
    (∀ k, (nextPascalRow cur).getD k 0 = Nat.choose (t + 1) k) := by
  cases cur with
  | nil => simp at hlen
  | cons x xs =>
      have hxs_len : xs.length = t := by simp at hlen; omega
      have hx : x = 1 := by simpa using hget 0
      obtain ⟨hlen', hget'⟩ :=
        nextPascalRowAux_spec xs t 0 x (by omega)
          (by rw [hx, Nat.choose_zero_right])
          (fun j => by
            have hj := hget (j + 1)
            simp only [List.getD_cons_succ] at hj
            rw [hj]; congr 1; omega)
      refine ⟨by simp [nextPascalRow, hlen', hxs_len], fun k => ?_⟩
      cases k with
      | zero => simp [nextPascalRow, hx]
      | succ k =>
          simp only [nextPascalRow, List.getD_cons_succ]
          rw [hget' k]; congr 1; omega

private theorem pascalRowsAux_spec :
    ∀ (rem t : Nat) (cur : List Nat),
      cur.length = t + 1 →
      (∀ k, cur.getD k 0 = Nat.choose t k) →
      (pascalRowsAux rem cur).length = rem + 1 ∧
      (∀ s, s ≤ rem →
        ((pascalRowsAux rem cur).getD s []).length = t + s + 1 ∧
        ∀ k, ((pascalRowsAux rem cur).getD s []).getD k 0 = Nat.choose (t + s) k)
  | 0, t, cur, hlen, hget => by
      refine ⟨rfl, fun s hs => ?_⟩
      have hs0 : s = 0 := by omega
      subst hs0
      simpa [pascalRowsAux] using ⟨hlen, hget⟩
  | rem + 1, t, cur, hlen, hget => by
      obtain ⟨hlen', hget'⟩ := nextPascalRow_spec cur t hlen hget
      obtain ⟨ih_len, ih_row⟩ := pascalRowsAux_spec rem (t + 1) (nextPascalRow cur) hlen' hget'
      refine ⟨by simp [pascalRowsAux, ih_len], fun s hs => ?_⟩
      cases s with
      | zero => simpa [pascalRowsAux] using ⟨hlen, hget⟩
      | succ s =>
          have h := ih_row s (by omega)
          simpa [pascalRowsAux, show t + 1 + s = t + (s + 1) by omega] using h

theorem pascalRows_spec (d : Nat) :
    (pascalRows d).length = d + 1 ∧
    ∀ t, t ≤ d →
      ((pascalRows d).getD t []).length = t + 1 ∧
      ∀ k, ((pascalRows d).getD t []).getD k 0 = Nat.choose t k := by
  unfold pascalRows
  have hbase : ∀ k, ([1] : List Nat).getD k 0 = Nat.choose 0 k := by
    intro k; cases k with
    | zero => rfl
    | succ k => simp
  obtain ⟨h1, h2⟩ := pascalRowsAux_spec d 0 [1] rfl hbase
  refine ⟨h1, fun t ht => ?_⟩
  simpa using h2 t ht

/-! ### 5.2 `PackSteps`: `testBit_applyPack` and `testBit_applyUnpack` -/

private theorem packOneStep_inRange {W stride nb X q d r : Nat}
    (hW : 1 ≤ W) (hWs : W < stride) (hnb : 2 ≤ nb) (hnb64 : nb ≤ 2 ^ 63)
    (hq : q < (nb + 1) / 2) (hd : d < 2) (hr : r < W) (hb : 2 * q + d < nb) :
    let gap := stride - W
    let mEven := combMask (2 * stride) W ((nb + 1) / 2)
    let mOddTarget := combMask (2 * stride) W (nb / 2) <<< W
    ((X &&& mEven) ||| ((X >>> gap) &&& mOddTarget)).testBit (q * (2 * stride) + (d * W + r)) =
      X.testBit ((2 * q + d) * stride + r) := by
  intro gap mEven mOddTarget
  have hmE : ∀ j, mEven.testBit j = decide (j / (2 * stride) < (nb + 1) / 2 ∧ j % (2 * stride) < W) :=
    testBit_combMask (2 * stride) W ((nb + 1) / 2) (by omega) (by omega) (by omega)
  have hmO : ∀ j, (combMask (2 * stride) W (nb / 2)).testBit j =
      decide (j / (2 * stride) < nb / 2 ∧ j % (2 * stride) < W) :=
    testBit_combMask (2 * stride) W (nb / 2) (by omega) (by omega) (by omega)
  dsimp only [mOddTarget, gap]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · simp only [Nat.zero_mul, Nat.zero_add]
    set pos := q * (2 * stride) + r
    have hj_eq : pos = r + q * (2 * stride) := by dsimp [pos]; ring
    have hdiv : pos / (2 * stride) = q := by
      rw [hj_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : pos % (2 * stride) = r := by
      rw [hj_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmE_true : mEven.testBit pos = true := by
      rw [hmE, hdiv, hmod, decide_eq_true ⟨hq, hr⟩]
    have hrhs_false : (X.testBit (stride - W + pos) &&
        (decide (pos ≥ W) && (combMask (2 * stride) W (nb / 2)).testBit (pos - W))) = false := by
      cases q with
      | zero =>
          have hltW : ¬ (pos ≥ W) := by dsimp [pos]; omega
          rw [decide_eq_false hltW, Bool.false_and, Bool.and_false]
      | succ q' =>
          have hsub : pos - W = (2 * stride - W + r) + q' * (2 * stride) := by
            dsimp [pos]
            have : (q' + 1) * (2 * stride) = q' * (2 * stride) + 2 * stride := Nat.succ_mul _ _
            omega
          have hmO_false : (combMask (2 * stride) W (nb / 2)).testBit (pos - W) = false := by
            rw [hmO, decide_eq_false_iff_not]
            rintro ⟨_, hlt⟩
            rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hlt
            omega
          rw [hmO_false, Bool.and_false, Bool.and_false]
    rw [hmE_true, Bool.and_true, hrhs_false, Bool.or_false]
    congr 1; dsimp [pos]; ring
  · simp only [Nat.one_mul]
    set pos := q * (2 * stride) + (W + r)
    have hj_eq : pos = (W + r) + q * (2 * stride) := by dsimp [pos]; ring
    have hmE_false : mEven.testBit pos = false := by
      rw [hmE, decide_eq_false_iff_not]
      rintro ⟨_, hlt⟩
      rw [hj_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hlt
      omega
    have hsub : pos - W = r + q * (2 * stride) := by dsimp [pos]; omega
    have hdivO : (pos - W) / (2 * stride) = q := by
      rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmodO : (pos - W) % (2 * stride) = r := by
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hq_odd : q < nb / 2 := by omega
    have hgeW : pos ≥ W := by dsimp [pos]; omega
    have hmO_true : (combMask (2 * stride) W (nb / 2)).testBit (pos - W) = true := by
      rw [hmO, hdivO, hmodO, decide_eq_true ⟨hq_odd, hr⟩]
    rw [hmE_false, Bool.and_false, Bool.false_or, decide_eq_true hgeW, hmO_true,
        Bool.true_and, Bool.and_true]
    congr 1
    dsimp [pos]
    have hmul : q * (2 * stride) = 2 * q * stride := by ring
    have hmul2 : (2 * q + 1) * stride = 2 * q * stride + stride := by ring
    omega

private theorem packOneStep_clean {W stride nb X : Nat}
    (hW : 1 ≤ W) (hWs : W < stride) (hnb : 2 ≤ nb) (hnb64 : nb ≤ 2 ^ 63)
    (_hX : ∀ j, X.testBit j = true → j / stride < nb ∧ j % stride < W) :
    let gap := stride - W
    let mEven := combMask (2 * stride) W ((nb + 1) / 2)
    let mOddTarget := combMask (2 * stride) W (nb / 2) <<< W
    let X' := (X &&& mEven) ||| ((X >>> gap) &&& mOddTarget)
    ∀ j, X'.testBit j = true →
      j / (2 * stride) < (nb + 1) / 2 ∧
      j % (2 * stride) < 2 * W ∧
      2 * (j / (2 * stride)) + (j % (2 * stride)) / W < nb := by
  intro gap mEven mOddTarget X' j hj
  have hmE := testBit_combMask (2 * stride) W ((nb + 1) / 2) (by omega) (by omega) (by omega)
  have hmO := testBit_combMask (2 * stride) W (nb / 2) (by omega) (by omega) (by omega)
  dsimp only [X', mOddTarget, gap] at hj
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
  rcases hj with ⟨_, hm1⟩ | ⟨_, hgeW, hm2⟩
  · rw [hmE, decide_eq_true_eq] at hm1
    refine ⟨hm1.1, by omega, ?_⟩
    rw [Nat.div_eq_of_lt hm1.2]
    omega
  · rw [hmO, decide_eq_true_eq] at hm2
    have hdecomp := Nat.div_add_mod (j - W) (2 * stride)
    set qO := (j - W) / (2 * stride)
    set rO := (j - W) % (2 * stride)
    have hrO_lt : rO < W := hm2.2
    have hqO_lt : qO < nb / 2 := hm2.1
    have hj_eq : j = (W + rO) + qO * (2 * stride) := by
      rw [Nat.mul_comm (2 * stride) qO] at hdecomp
      omega
    have hdiv : j / (2 * stride) = qO := by
      rw [hj_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : j % (2 * stride) = W + rO := by
      rw [hj_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod_div : (W + rO) / W = 1 := by
      have h1 : W + rO = rO + 1 * W := by omega
      rw [h1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrO_lt, Nat.zero_add]
    rw [hdiv, hmod, hmod_div]
    exact ⟨by omega, by omega, by omega⟩

private theorem applyPackAux_spec :
    ∀ (fuel nb W stride X : Nat),
      1 ≤ W → W ≤ stride → 1 ≤ nb → nb ≤ 2 ^ fuel → fuel ≤ 32 →
      (∀ b r, b < nb → r < W →
        (applyPackLoop (buildPackStepsAux fuel nb W stride) X).testBit (b * W + r) =
          X.testBit (b * stride + r)) ∧
      ((∀ j, X.testBit j = true → j / stride < nb ∧ j % stride < W) →
        ∀ i, nb * W ≤ i →
          (applyPackLoop (buildPackStepsAux fuel nb W stride) X).testBit i = false)
  | 0, nb, W, stride, X, hW, hWs, hnb, hpow, _ => by
      have hnb1 : nb = 1 := by simp at hpow; omega
      subst hnb1
      refine ⟨fun b r hb _ => ?_, fun hX i hi => ?_⟩
      · have hb0 : b = 0 := by omega
        subst hb0; simp [buildPackStepsAux, applyPackLoop]
      · simp only [buildPackStepsAux, applyPackLoop, Nat.one_mul] at hi ⊢
        cases hbit : X.testBit i
        · rfl
        · obtain ⟨hq, hr⟩ := hX i hbit
          have hdm := Nat.div_add_mod i stride
          have hq0 : i / stride = 0 := Nat.lt_one_iff.1 hq
          rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
          omega
  | fuel + 1, nb, W, stride, X, hW, hWs, hnb, hpow, hfuel => by
      unfold buildPackStepsAux
      by_cases hstop : (decide (nb ≤ 1) || (W == stride)) = true
      · rw [ite_eq_left hstop]
        simp only [applyPackLoop, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hstop ⊢
        rcases hstop with hnb1 | hWeq
        · have heq1 : nb = 1 := by omega
          subst heq1
          refine ⟨fun b r hb _ => ?_, fun hX i hi => ?_⟩
          · have hb0 : b = 0 := by omega
            subst hb0; simp
          · cases hbit : X.testBit i
            · rfl
            · obtain ⟨hq, hr⟩ := hX i hbit
              have hdm := Nat.div_add_mod i stride
              have hq0 : i / stride = 0 := Nat.lt_one_iff.1 hq
              rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
              omega
        · subst hWeq
          refine ⟨fun _ _ _ _ => rfl, fun hX i hi => ?_⟩
          cases hbit : X.testBit i
          · rfl
          · obtain ⟨hq, _⟩ := hX i hbit
            have := (Nat.div_lt_iff_lt_mul (by omega)).1 hq
            omega
      · rw [ite_eq_right hstop]
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hstop
        have hnb2 : 2 ≤ nb := by omega
        have hWlt : W < stride := by omega
        have hpow_half : (nb + 1) / 2 ≤ 2 ^ fuel := by
          rw [Nat.pow_succ] at hpow; omega
        have hnb64 : nb ≤ 2 ^ 63 := by
          calc nb ≤ 2 ^ (fuel + 1) := hpow
            _ ≤ 2 ^ 33 := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ 2 ^ 63 := by decide
        let gap := stride - W
        let mEven := combMask (2 * stride) W ((nb + 1) / 2)
        let mOddTarget := combMask (2 * stride) W (nb / 2) <<< W
        let X' := (X &&& mEven) ||| ((X >>> gap) &&& mOddTarget)
        change (∀ b r, b < nb → r < W →
            (applyPackLoop (buildPackStepsAux fuel ((nb + 1) / 2) (W * 2) (stride * 2)) X').testBit (b * W + r) =
              X.testBit (b * stride + r)) ∧
          ((∀ j, X.testBit j = true → j / stride < nb ∧ j % stride < W) →
            ∀ i, nb * W ≤ i →
              (applyPackLoop (buildPackStepsAux fuel ((nb + 1) / 2) (W * 2) (stride * 2)) X').testBit i = false)
        obtain ⟨ih_in, ih_out⟩ :=
          applyPackAux_spec fuel ((nb + 1) / 2) (W * 2) (stride * 2) X'
            (by omega) (by omega) (by omega) hpow_half (by omega)
        refine ⟨?_, ?_⟩
        · intro b r hb hr
          let q := b / 2
          let d := b % 2
          have hq : q < (nb + 1) / 2 := by dsimp [q]; omega
          have hd : d < 2 := Nat.mod_lt b (by decide)
          have hb_eq : 2 * q + d = b := Nat.div_add_mod b 2
          have hdW : d * W + r < W * 2 := by
            rcases (show d = 0 ∨ d = 1 by omega) with hd0 | hd1
            · rw [hd0]; omega
            · rw [hd1]; omega
          have hidx_eq : b * W + r = q * (W * 2) + (d * W + r) := by
            calc b * W + r = (2 * q + d) * W + r := by rw [hb_eq]
              _ = q * (W * 2) + (d * W + r) := by ring
          rw [hidx_eq, ih_in q (d * W + r) hq hdW, show stride * 2 = 2 * stride by ring]
          dsimp only [X']
          rw [packOneStep_inRange hW hWlt hnb2 hnb64 hq hd hr (by omega), hb_eq]
        · intro hX i hi
          have hclean := packOneStep_clean hW hWlt hnb2 hnb64 hX
          have hX'_clean : ∀ j, X'.testBit j = true →
              j / (stride * 2) < (nb + 1) / 2 ∧ j % (stride * 2) < W * 2 := by
            intro j hj
            obtain ⟨c1, c2, _⟩ := hclean j hj
            rw [show stride * 2 = 2 * stride by ring, show W * 2 = 2 * W by ring]
            exact ⟨c1, c2⟩
          by_cases hi_big : ((nb + 1) / 2) * (W * 2) ≤ i
          · exact ih_out hX'_clean i hi_big
          · have hq : i / (W * 2) < (nb + 1) / 2 :=
              (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
            have hr' : i % (W * 2) < W * 2 := Nat.mod_lt _ (by omega)
            have hi_eq : i = (i / (W * 2)) * (W * 2) + i % (W * 2) := by
              have hdm := Nat.div_add_mod i (W * 2)
              rw [Nat.mul_comm] at hdm
              exact hdm.symm
            rw [hi_eq, ih_in (i / (W * 2)) (i % (W * 2)) hq hr']
            cases hbit : X'.testBit (i / (W * 2) * (stride * 2) + i % (W * 2))
            · rfl
            · obtain ⟨_, _, hbound⟩ := hclean _ hbit
              have hj_eq : i / (W * 2) * (stride * 2) + i % (W * 2) =
                  (i % (W * 2)) + (i / (W * 2)) * (2 * stride) := by ring
              have hdiv_j : (i / (W * 2) * (stride * 2) + i % (W * 2)) / (2 * stride) = i / (W * 2) := by
                rw [hj_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
              have hmod_j : (i / (W * 2) * (stride * 2) + i % (W * 2)) % (2 * stride) = i % (W * 2) := by
                rw [hj_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              rw [hdiv_j, hmod_j] at hbound
              have hdmW := Nat.div_add_mod (i % (W * 2)) W
              have hltW : (i % (W * 2)) % W < W := Nat.mod_lt _ (by omega)
              set q0 := i / (W * 2)
              set r0 := i % (W * 2)
              set d0 := r0 / W
              set rem0 := r0 % W
              have hi_lin : i = (2 * q0 + d0) * W + rem0 := by
                calc i = q0 * (W * 2) + (W * d0 + rem0) := by rw [hdmW]; exact hi_eq
                  _ = (2 * q0 + d0) * W + rem0 := by ring
              have hle : (2 * q0 + d0 + 1) * W ≤ nb * W := Nat.mul_le_mul_right W hbound
              have hmul1 : (2 * q0 + d0 + 1) * W = (2 * q0 + d0) * W + W := by ring
              omega

theorem testBit_applyPack {nb W stride X : Nat}
    (hW : 1 ≤ W) (hWs : W ≤ stride) (hnb : 1 ≤ nb) (hnb32 : nb ≤ 2 ^ 32) :
    (∀ b r, b < nb → r < W →
      (applyPack (buildPackSteps nb W stride) X).testBit (b * W + r) =
        X.testBit (b * stride + r)) ∧
    ((∀ j, X.testBit j = true → j / stride < nb ∧ j % stride < W) →
      ∀ i, nb * W ≤ i →
        (applyPack (buildPackSteps nb W stride) X).testBit i = false) := by
  unfold applyPack
  by_cases hX0 : X = 0
  · subst hX0
    simp
  · rw [beq_false_of_ne hX0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold buildPackSteps
    by_cases hstop : (decide (nb ≤ 1) || (W == stride)) = true
    · rw [ite_eq_left hstop]
      simp only [applyPackLoop, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hstop ⊢
      rcases hstop with hnb1 | hWeq
      · have heq1 : nb = 1 := by omega
        subst heq1
        refine ⟨fun b r hb _ => ?_, fun hX i hi => ?_⟩
        · have hb0 : b = 0 := by omega
          subst hb0; simp
        · cases hbit : X.testBit i
          · rfl
          · obtain ⟨hq, hr⟩ := hX i hbit
            have hdm := Nat.div_add_mod i stride
            have hq0 : i / stride = 0 := Nat.lt_one_iff.1 hq
            rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm; omega
      · subst hWeq
        refine ⟨fun _ _ _ _ => rfl, fun hX i hi => ?_⟩
        cases hbit : X.testBit i
        · rfl
        · obtain ⟨hq, _⟩ := hX i hbit
          have := (Nat.div_lt_iff_lt_mul (by omega)).1 hq; omega
    · rw [ite_eq_right hstop]
      exact applyPackAux_spec 32 nb W stride X hW hWs hnb hnb32 (Nat.le_refl 32)

private def unpackRec : PackSteps → Nat → Nat
  | .nil, x => x
  | .cons gap mEven mOddTarget rest, x =>
      let y := unpackRec rest x
      (y &&& mEven) ||| ((y &&& mOddTarget) <<< gap)

private theorem applyUnpackLoop_reverseAux :
    ∀ (s acc : PackSteps) (x : Nat),
      applyUnpackLoop (PackSteps.reverseAux s acc) x = applyUnpackLoop acc (unpackRec s x)
  | .nil, acc, x => rfl
  | .cons gap mEven mOddTarget rest, acc, x => by
      simp only [PackSteps.reverseAux, applyUnpackLoop_reverseAux rest, applyUnpackLoop, unpackRec]

private theorem applyUnpackLoop_reverse (s : PackSteps) (x : Nat) :
    applyUnpackLoop s.reverse x = unpackRec s x :=
  applyUnpackLoop_reverseAux s .nil x

private theorem unpackRecAux_spec :
    ∀ (fuel nb W stride X : Nat),
      1 ≤ W → W ≤ stride → 1 ≤ nb → nb ≤ 2 ^ fuel → fuel ≤ 32 →
      (∀ i, nb * W ≤ i → X.testBit i = false) →
      ∀ j, (unpackRec (buildPackStepsAux fuel nb W stride) X).testBit j =
        if j / stride < nb ∧ j % stride < W then X.testBit ((j / stride) * W + j % stride)
        else false
  | 0, nb, W, stride, X, hW, hWs, hnb, hpow, _, hX, j => by
      have hnb1 : nb = 1 := by simp at hpow; omega
      subst hnb1
      simp only [buildPackStepsAux, unpackRec]
      by_cases hj : j / stride < 1 ∧ j % stride < W
      · rw [ite_eq_left hj]
        have hq0 : j / stride = 0 := Nat.lt_one_iff.1 hj.1
        have hdm := Nat.div_add_mod j stride
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
        rw [hq0, Nat.zero_mul, Nat.zero_add, hdm]
      · rw [ite_eq_right hj]
        have hgeW : W ≤ j := by
          by_contra hlt
          exact hj ⟨by rw [Nat.div_eq_of_lt (by omega)]; omega,
                    by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
        exact hX j (by simpa using hgeW)
  | fuel + 1, nb, W, stride, X, hW, hWs, hnb, hpow, hfuel, hX, j => by
      unfold buildPackStepsAux
      by_cases hstop : (decide (nb ≤ 1) || (W == stride)) = true
      · rw [ite_eq_left hstop]
        simp only [unpackRec, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hstop ⊢
        rcases hstop with hnb1 | hWeq
        · have heq1 : nb = 1 := by omega
          subst heq1
          by_cases hj : j / stride < 1 ∧ j % stride < W
          · rw [ite_eq_left hj]
            have hq0 : j / stride = 0 := Nat.lt_one_iff.1 hj.1
            have hdm := Nat.div_add_mod j stride
            rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
            rw [hq0, Nat.zero_mul, Nat.zero_add, hdm]
          · rw [ite_eq_right hj]
            have hgeW : W ≤ j := by
              by_contra hlt
              exact hj ⟨by rw [Nat.div_eq_of_lt (by omega)]; omega,
                        by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
            exact hX j (by simpa using hgeW)
        · subst hWeq
          by_cases hj : j / W < nb ∧ j % W < W
          · rw [ite_eq_left hj]
            have hdm := Nat.div_add_mod j W
            rw [Nat.mul_comm] at hdm; rw [hdm]
          · rw [ite_eq_right hj]
            have hrW : j % W < W := Nat.mod_lt _ (by omega)
            have hq_ge : nb ≤ j / W := by omega
            have hge : nb * W ≤ j := (Nat.le_div_iff_mul_le (by omega)).1 hq_ge
            exact hX j hge
      · rw [ite_eq_right hstop]
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hstop
        have hnb2 : 2 ≤ nb := by omega
        have hWlt : W < stride := by omega
        have hpow_half : (nb + 1) / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hpow; omega
        have hnb64 : nb ≤ 2 ^ 63 := by
          calc nb ≤ 2 ^ (fuel + 1) := hpow
            _ ≤ 2 ^ 33 := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ 2 ^ 63 := by decide
        have hX_half : ∀ i, ((nb + 1) / 2) * (W * 2) ≤ i → X.testBit i = false := by
          intro i hi
          apply hX i
          have hle : nb * W ≤ ((nb + 1) / 2) * (W * 2) := by
            have h2 : nb ≤ 2 * ((nb + 1) / 2) := by omega
            calc nb * W ≤ (2 * ((nb + 1) / 2)) * W := Nat.mul_le_mul_right W h2
              _ = ((nb + 1) / 2) * (W * 2) := by ring
          omega
        have ih := unpackRecAux_spec fuel ((nb + 1) / 2) (W * 2) (stride * 2) X
          (by omega) (by omega) (by omega) hpow_half (by omega) hX_half
        let Y := unpackRec (buildPackStepsAux fuel ((nb + 1) / 2) (W * 2) (stride * 2)) X
        let gap := stride - W
        let mEven := combMask (2 * stride) W ((nb + 1) / 2)
        let mOddTarget := combMask (2 * stride) W (nb / 2) <<< W
        change ((Y &&& mEven) ||| ((Y &&& mOddTarget) <<< gap)).testBit j = _
        have hmE := testBit_combMask (2 * stride) W ((nb + 1) / 2) (by omega) (by omega) (by omega)
        have hmO := testBit_combMask (2 * stride) W (nb / 2) (by omega) (by omega) (by omega)
        dsimp only [mOddTarget, gap]
        simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
        have hdm_s := Nat.div_add_mod j stride
        set b := j / stride
        set rem := j % stride
        have hrem_lt : rem < stride := Nat.mod_lt j (by omega)
        have hdm_b := Nat.div_add_mod b 2
        set q := b / 2
        set d := b % 2
        have hd2 : d < 2 := Nat.mod_lt b (by decide)
        have hd_stride_lt : d * stride + rem < 2 * stride := by
          rcases (show d = 0 ∨ d = 1 by omega) with hd0 | hd1
          · rw [hd0]; omega
          · rw [hd1]; omega
        have hj_2s : j = (d * stride + rem) + q * (2 * stride) := by
          calc j = stride * (2 * q + d) + rem := by rw [hdm_b]; exact hdm_s.symm
            _ = (d * stride + rem) + q * (2 * stride) := by ring
        have hdiv_2s : j / (2 * stride) = q := by
          rw [hj_2s, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd_stride_lt, Nat.zero_add]
        have hmod_2s : j % (2 * stride) = d * stride + rem := by
          rw [hj_2s, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_stride_lt]
        rcases (show d = 0 ∨ d = 1 by omega) with hd0 | hd1
        · have hb_even : b = 2 * q := by omega
          have hodd_false : (decide (j ≥ stride - W) &&
              (Y.testBit (j - (stride - W)) &&
                (decide (j - (stride - W) ≥ W) &&
                  (combMask (2 * stride) W (nb / 2)).testBit (j - (stride - W) - W)))) = false := by
            by_cases hge1 : j ≥ stride - W
            · by_cases hge2 : j - (stride - W) ≥ W
              · cases hq_c : q with
                | zero =>
                    have hj_eq0 : j = rem := by
                      rw [hd0, hq_c] at hj_2s; simpa using hj_2s
                    omega
                | succ q' =>
                    have hj_eq_succ : j = rem + (q' * (2 * stride) + 2 * stride) := by
                      rw [hd0, hq_c, Nat.zero_mul, Nat.zero_add, Nat.succ_mul] at hj_2s
                      exact hj_2s
                    have hsub_tot : j - (stride - W) - W = (stride + rem) + q' * (2 * stride) := by
                      omega
                    have hmod_bad : ¬ ((j - (stride - W) - W) % (2 * stride) < W) := by
                      rw [hsub_tot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
                    simp [hge1, hge2, hmO, hmod_bad]
              · simp [hge1, hge2]
            · simp [hge1]
          rw [hodd_false, Bool.or_false]
          rw [hmE j, hdiv_2s, hmod_2s, hd0, Nat.zero_mul, Nat.zero_add]
          by_cases hj_ok : b < nb ∧ rem < W
          · rw [ite_eq_left hj_ok]
            have hq_lt : q < (nb + 1) / 2 := by omega
            rw [decide_eq_true ⟨hq_lt, hj_ok.2⟩, Bool.and_true]
            dsimp only [Y]
            rw [ih j, show stride * 2 = 2 * stride by ring, show W * 2 = 2 * W by ring,
                hdiv_2s, hmod_2s, hd0, Nat.zero_mul, Nat.zero_add,
                ite_eq_left ⟨hq_lt, by omega⟩]
            congr 1; rw [hb_even]; ring
          · rw [ite_eq_right hj_ok]
            have hnot : ¬ (q < (nb + 1) / 2 ∧ rem < W) := by
              intro ⟨h1, h2⟩; exact hj_ok ⟨by omega, h2⟩
            rw [decide_eq_false hnot, Bool.and_false]
        · have hb_odd : b = 2 * q + 1 := by omega
          have hmE_false : mEven.testBit j = false := by
            rw [hmE j, hdiv_2s, hmod_2s, hd1, Nat.one_mul]
            exact decide_eq_false (by omega)
          rw [hmE_false, Bool.and_false, Bool.false_or]
          have hj_eq_odd : j = (stride + rem) + q * (2 * stride) := by
            rw [hd1, Nat.one_mul] at hj_2s; exact hj_2s
          have hge1 : j ≥ stride - W := by omega
          have hge2 : j - (stride - W) ≥ W := by omega
          have hsub1 : j - (stride - W) = (W + rem) + q * (2 * stride) := by omega
          have hsub2 : j - (stride - W) - W = rem + q * (2 * stride) := by omega
          have hdivO : (j - (stride - W) - W) / (2 * stride) = q := by
            rw [hsub2, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmodO : (j - (stride - W) - W) % (2 * stride) = rem := by
            rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          simp only [decide_eq_true hge1, decide_eq_true hge2, Bool.true_and, hmO, hdivO, hmodO]
          by_cases hj_ok : b < nb ∧ rem < W
          · rw [ite_eq_left hj_ok]
            have hq_odd : q < nb / 2 := by omega
            have hq_even : q < (nb + 1) / 2 := by omega
            rw [decide_eq_true ⟨hq_odd, hj_ok.2⟩, Bool.and_true]
            dsimp only [Y]
            have hdivY : (j - (stride - W)) / (stride * 2) = q := by
              rw [show stride * 2 = 2 * stride by ring, hsub1,
                  Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hmodY : (j - (stride - W)) % (stride * 2) = W + rem := by
              rw [show stride * 2 = 2 * stride by ring, hsub1,
                  Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [ih (j - (stride - W)), hdivY, hmodY, ite_eq_left ⟨hq_even, by omega⟩]
            congr 1; rw [hb_odd]; ring
          · rw [ite_eq_right hj_ok]
            have hnot : ¬ (q < nb / 2 ∧ rem < W) := by
              intro ⟨h1, h2⟩; exact hj_ok ⟨by omega, h2⟩
            rw [decide_eq_false hnot, Bool.and_false]

theorem testBit_applyUnpack {nb W stride X : Nat}
    (hW : 1 ≤ W) (hWs : W ≤ stride) (hnb : 1 ≤ nb) (hnb32 : nb ≤ 2 ^ 32)
    (hX : ∀ i, nb * W ≤ i → X.testBit i = false) (j : Nat) :
    (applyUnpack (buildPackSteps nb W stride).reverse X).testBit j =
      if j / stride < nb ∧ j % stride < W then X.testBit ((j / stride) * W + j % stride)
      else false := by
  unfold applyUnpack
  by_cases hX0 : X = 0
  · subst hX0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, ite_self]
  · rw [beq_false_of_ne hX0]
    simp only [Bool.false_eq_true, ↓reduceIte, applyUnpackLoop_reverse]
    unfold buildPackSteps
    by_cases hstop : (decide (nb ≤ 1) || (W == stride)) = true
    · rw [ite_eq_left hstop]
      simp only [unpackRec, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hstop ⊢
      rcases hstop with hnb1 | hWeq
      · have heq1 : nb = 1 := by omega
        subst heq1
        by_cases hj : j / stride < 1 ∧ j % stride < W
        · rw [ite_eq_left hj]
          have hq0 : j / stride = 0 := Nat.lt_one_iff.1 hj.1
          have hdm := Nat.div_add_mod j stride
          rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
          rw [hq0, Nat.zero_mul, Nat.zero_add, hdm]
        · rw [ite_eq_right hj]
          have hgeW : W ≤ j := by
            by_contra hlt
            exact hj ⟨by rw [Nat.div_eq_of_lt (by omega)]; omega,
                      by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
          exact hX j (by simpa using hgeW)
      · subst hWeq
        by_cases hj : j / W < nb ∧ j % W < W
        · rw [ite_eq_left hj]
          have hdm := Nat.div_add_mod j W
          rw [Nat.mul_comm] at hdm; rw [hdm]
        · rw [ite_eq_right hj]
          have hrW : j % W < W := Nat.mod_lt _ (by omega)
          have hq_ge : nb ≤ j / W := by omega
          have hge : nb * W ≤ j := (Nat.le_div_iff_mul_le (by omega)).1 hq_ge
          exact hX j hge
    · rw [ite_eq_right hstop]
      exact unpackRecAux_spec 32 nb W stride X hW hWs hnb hnb32 (Nat.le_refl 32) hX j

/-! ### 5.3 Pascal-Comb Coordinate Bijection (`pascalDecomp` / `pascalComp`) & Ring Transitions -/

/-- Recursive Pascal-Comb coordinate `(k, c, u)` of `idx < pow3 t`. -/
def pascalDecomp : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (0, 0, 0)
  | t + 1, idx =>
      let (k, c, u) := pascalDecomp t (idx % pow3 t)
      let dt := (idx / pow3 t) % 3
      if dt == 0 then (k, c, u)
      else if dt == 1 then (k + 1, Nat.choose t (k + 1) + c, u)
      else (k + 1, Nat.choose t (k + 1) + c, u + (1 <<< k))

/-- Inverse Pascal-Comb map reconstructing `idx < pow3 t` from `(k, c, u)`. -/
def pascalComp : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _ + 1, 0, _, _ => 0
  | t + 1, k + 1, c, u =>
      let c0 := Nat.choose t (k + 1)
      if c < c0 then pascalComp t (k + 1) c u
      else
        let dt := 1 + (u / (1 <<< k)) % 2
        dt * pow3 t + pascalComp t k (c - c0) (u % (1 <<< k))

/-- Sorted list of positions `v < t` where `stepAt idx v ≠ 1` (`stepAt idx v ∈ {2, 3}`). -/
def nonOnePos : Nat → Nat → List Nat
  | 0, _ => []
  | t + 1, idx =>
      let prev := nonOnePos t (idx % pow3 t)
      if (idx / pow3 t) % 3 == 0 then prev else prev ++ [t]

/-- Popcount of the lowest `k` bits of `u`. -/
def popcountK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => (u % 2) + popcountK k (u / 2)

theorem choose_le_two_pow : ∀ (t k : Nat), Nat.choose t k ≤ 2 ^ t
  | 0, 0 => by decide
  | 0, _ + 1 => by simp
  | t + 1, 0 => by simp [Nat.one_le_two_pow]
  | t + 1, k + 1 => by
      have hcs : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) := Nat.choose_succ_succ t k
      rw [hcs, Nat.pow_succ]
      have h1 := choose_le_two_pow t k
      have h2 := choose_le_two_pow t (k + 1)
      omega

theorem pascalDecomp_bounds :
    ∀ (t idx : Nat),
      let r := pascalDecomp t idx
      r.1 ≤ t ∧ r.2.1 < Nat.choose t r.1 ∧ r.2.2 < 1 <<< r.1
  | 0, _ => by simp [pascalDecomp]
  | t + 1, idx => by
      have ih := pascalDecomp_bounds t (idx % pow3 t)
      dsimp only [pascalDecomp]
      rcases hdec : pascalDecomp t (idx % pow3 t) with ⟨k, c, u⟩
      rw [hdec] at ih
      dsimp only at ih ⊢
      have hshift_succ : 1 <<< (k + 1) = 2 * (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
      have hcs : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) := Nat.choose_succ_succ t k
      set dt := (idx / pow3 t) % 3
      have hdt3 : dt < 3 := Nat.mod_lt _ (by decide)
      rcases (show dt = 0 ∨ dt = 1 ∨ dt = 2 by omega) with hd | hd | hd
      · rw [hd]
        change k ≤ t + 1 ∧ c < (t + 1).choose k ∧ u < 1 <<< k
        refine ⟨by omega, ?_, ih.2.2⟩
        cases k with
        | zero => simp at ih ⊢; omega
        | succ k' =>
            have hcs' : (t + 1).choose (k' + 1) = t.choose k' + t.choose (k' + 1) := Nat.choose_succ_succ t k'
            rw [hcs']; omega
      · rw [hd]
        change k + 1 ≤ t + 1 ∧ t.choose (k + 1) + c < (t + 1).choose (k + 1) ∧ u < 1 <<< (k + 1)
        rw [hcs, hshift_succ]
        exact ⟨by omega, by omega, by omega⟩
      · rw [hd]
        change k + 1 ≤ t + 1 ∧ t.choose (k + 1) + c < (t + 1).choose (k + 1) ∧ u + (1 <<< k) < 1 <<< (k + 1)
        rw [hcs, hshift_succ]
        exact ⟨by omega, by omega, by omega⟩

theorem pascalComp_lt :
    ∀ (t k c u : Nat), k ≤ t → c < Nat.choose t k → u < 1 <<< k →
      pascalComp t k c u < pow3 t
  | 0, _, _, _, _, _, _ => pow3_pos 0
  | t + 1, 0, _, _, _, _, _ => pow3_pos (t + 1)
  | t + 1, k + 1, c, u, hk, hc, hu => by
      unfold pascalComp
      by_cases hlt : c < Nat.choose t (k + 1)
      · rw [ite_eq_left hlt]
        have hkt : k + 1 ≤ t := by
          by_contra hgt
          have : Nat.choose t (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          omega
        have ih := pascalComp_lt t (k + 1) c u hkt hlt hu
        have hp : pow3 (t + 1) = 3 * pow3 t := rfl
        have hp_pos := pow3_pos t
        omega
      · rw [ite_eq_right hlt]
        have hcs : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) := Nat.choose_succ_succ t k
        rw [hcs] at hc
        have hsub : c - Nat.choose t (k + 1) < Nat.choose t k := by omega
        have hkpos : 0 < 1 <<< k := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos k
        have hu_mod : u % (1 <<< k) < 1 <<< k := Nat.mod_lt _ hkpos
        have ih := pascalComp_lt t k (c - Nat.choose t (k + 1)) (u % (1 <<< k)) (by omega) hsub hu_mod
        have hdt : 1 + (u / (1 <<< k)) % 2 ≤ 2 := by
          have := Nat.mod_lt (u / (1 <<< k)) (by decide : 0 < 2)
          omega
        have hp : pow3 (t + 1) = 3 * pow3 t := rfl
        have hmul : (1 + (u / (1 <<< k)) % 2) * pow3 t ≤ 2 * pow3 t :=
          Nat.mul_le_mul_right (pow3 t) hdt
        dsimp only
        omega

private theorem pascalComp_zero_k : ∀ t c u, pascalComp t 0 c u = 0
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem pascalDecomp_pascalComp :
    ∀ (t k c u : Nat), k ≤ t → c < Nat.choose t k → u < 1 <<< k →
      pascalDecomp t (pascalComp t k c u) = (k, c, u)
  | 0, k, c, u, hk, hc, hu => by
      have hk0 : k = 0 := by omega
      subst hk0
      have hc0 : c = 0 := by simp at hc; omega
      have hu0 : u = 0 := by simp at hu; omega
      subst hc0; subst hu0; rfl
  | t + 1, 0, c, u, _, hc, hu => by
      have hc0 : c = 0 := by simp at hc; omega
      have hu0 : u = 0 := by simp at hu; omega
      subst hc0; subst hu0
      unfold pascalComp pascalDecomp
      simp only [Nat.zero_mod, Nat.zero_div]
      change pascalDecomp t 0 = (0, 0, 0)
      have hpc0 := pascalDecomp_pascalComp t 0 0 0 (Nat.zero_le t) (by simp) (by simp)
      rw [pascalComp_zero_k] at hpc0
      exact hpc0
  | t + 1, k + 1, c, u, hk, hc, hu => by
      unfold pascalComp
      by_cases hlt : c < Nat.choose t (k + 1)
      · rw [ite_eq_left hlt]
        have hkt : k + 1 ≤ t := by
          by_contra hgt
          have : Nat.choose t (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          omega
        have hlo := pascalComp_lt t (k + 1) c u hkt hlt hu
        have ih := pascalDecomp_pascalComp t (k + 1) c u hkt hlt hu
        unfold pascalDecomp
        rw [Nat.mod_eq_of_lt hlo, Nat.div_eq_of_lt hlo, ih]
        rfl
      · rw [ite_eq_right hlt]
        dsimp only
        have hcs : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) := Nat.choose_succ_succ t k
        rw [hcs] at hc
        have hsub : c - Nat.choose t (k + 1) < Nat.choose t k := by omega
        have hkpos : 0 < 1 <<< k := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos k
        have hu_mod : u % (1 <<< k) < 1 <<< k := Nat.mod_lt _ hkpos
        have hshift_succ : 1 <<< (k + 1) = (1 <<< k) * 2 := by
          simp [Nat.shiftLeft_eq, Nat.pow_succ]
        have hu_div_lt : u / (1 <<< k) < 2 :=
          (Nat.div_lt_iff_lt_mul hkpos).2 (by rw [Nat.mul_comm, ← hshift_succ]; exact hu)
        have hu_div_mod : (u / (1 <<< k)) % 2 = u / (1 <<< k) := Nat.mod_eq_of_lt hu_div_lt
        set lo := pascalComp t k (c - Nat.choose t (k + 1)) (u % (1 <<< k))
        have hlo : lo < pow3 t := pascalComp_lt t k _ _ (by omega) hsub hu_mod
        have ih : pascalDecomp t lo = (k, c - Nat.choose t (k + 1), u % (1 <<< k)) :=
          pascalDecomp_pascalComp t k _ _ (by omega) hsub hu_mod
        set dt := 1 + (u / (1 <<< k)) % 2
        have hsum_eq : dt * pow3 t + lo = lo + dt * pow3 t := Nat.add_comm _ _
        have hmod_p3 : (dt * pow3 t + lo) % pow3 t = lo := by
          rw [hsum_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
        have hdiv_p3 : (dt * pow3 t + lo) / pow3 t = dt := by
          rw [hsum_eq, Nat.add_mul_div_right _ _ (pow3_pos t), Nat.div_eq_of_lt hlo, Nat.zero_add]
        unfold pascalDecomp
        rw [hmod_p3, hdiv_p3, ih]
        dsimp only
        have hc_add : Nat.choose t (k + 1) + (c - Nat.choose t (k + 1)) = c := by omega
        have hdm_u := Nat.div_add_mod u (1 <<< k)
        rcases (show u / (1 <<< k) = 0 ∨ u / (1 <<< k) = 1 by omega) with hd0 | hd1
        · have hdt1 : dt = 1 := by dsimp [dt]; rw [hu_div_mod, hd0]
          rw [hdt1]
          change (k + 1, t.choose (k + 1) + (c - t.choose (k + 1)), u % (1 <<< k)) = (k + 1, c, u)
          rw [hd0, Nat.mul_zero, Nat.zero_add] at hdm_u
          rw [hc_add, hdm_u]
        · have hdt2 : dt = 2 := by dsimp [dt]; rw [hu_div_mod, hd1]
          rw [hdt2]
          change (k + 1, t.choose (k + 1) + (c - t.choose (k + 1)), u % (1 <<< k) + (1 <<< k)) = (k + 1, c, u)
          rw [hd1, Nat.mul_one] at hdm_u
          have hu_add : u % (1 <<< k) + (1 <<< k) = u := by omega
          rw [hc_add, hu_add]

theorem pascalComp_pascalDecomp :
    ∀ (t idx : Nat), idx < pow3 t →
      let r := pascalDecomp t idx
      pascalComp t r.1 r.2.1 r.2.2 = idx
  | 0, idx, hidx => by
      have hp0 : pow3 0 = 1 := rfl
      rw [hp0] at hidx
      dsimp only [pascalDecomp, pascalComp]
      omega
  | t + 1, idx, hidx => by
      have hlo_lt : idx % pow3 t < pow3 t := Nat.mod_lt _ (pow3_pos t)
      have ih := pascalComp_pascalDecomp t (idx % pow3 t) hlo_lt
      have hb := pascalDecomp_bounds t (idx % pow3 t)
      rcases hdec : pascalDecomp t (idx % pow3 t) with ⟨k, c, u⟩
      rw [hdec] at ih hb
      dsimp only at ih hb
      have hp : pow3 (t + 1) = pow3 t * 3 := by
        show 3 * pow3 t = pow3 t * 3; ring
      have hdiv_lt : idx / pow3 t < 3 :=
        (Nat.div_lt_iff_lt_mul (pow3_pos t)).2 (by rw [Nat.mul_comm, ← hp]; exact hidx)
      have hdt_eq : (idx / pow3 t) % 3 = idx / pow3 t := Nat.mod_eq_of_lt hdiv_lt
      have hdm := Nat.div_add_mod idx (pow3 t)
      unfold pascalDecomp
      rw [hdec, hdt_eq]
      dsimp only
      have hkpos : 0 < 1 <<< k := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos k
      rcases (show idx / pow3 t = 0 ∨ idx / pow3 t = 1 ∨ idx / pow3 t = 2 by omega) with hd | hd | hd
      · rw [hd]
        change pascalComp (t + 1) k c u = idx
        rw [hd, Nat.mul_zero, Nat.zero_add] at hdm
        cases k with
        | zero =>
            rw [pascalComp_zero_k] at ih
            rw [pascalComp_zero_k]
            omega
        | succ k' =>
            unfold pascalComp
            rw [ite_eq_left hb.2.1, ih, hdm]
      · rw [hd]
        change pascalComp (t + 1) (k + 1) (t.choose (k + 1) + c) u = idx
        unfold pascalComp
        have hge : ¬ (Nat.choose t (k + 1) + c < Nat.choose t (k + 1)) := by omega
        rw [ite_eq_right hge, Nat.add_sub_cancel_left,
            Nat.div_eq_of_lt hb.2.2, Nat.mod_eq_of_lt hb.2.2, ih]
        dsimp only
        rw [hd, Nat.mul_one] at hdm
        omega
      · rw [hd]
        change pascalComp (t + 1) (k + 1) (t.choose (k + 1) + c) (u + (1 <<< k)) = idx
        unfold pascalComp
        have hge : ¬ (Nat.choose t (k + 1) + c < Nat.choose t (k + 1)) := by omega
        have hu_sum : u + (1 <<< k) = u + 1 * (1 <<< k) := by omega
        have hu_div : (u + (1 <<< k)) / (1 <<< k) = 1 := by
          rw [hu_sum, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hb.2.2, Nat.zero_add]
        have hu_mod : (u + (1 <<< k)) % (1 <<< k) = u := by
          rw [hu_sum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb.2.2]
        rw [ite_eq_right hge, Nat.add_sub_cancel_left, hu_div, hu_mod, ih]
        dsimp only
        rw [hd, Nat.mul_comm (pow3 t) 2] at hdm
        omega

private theorem popcountK_shift :
    ∀ (m x : Nat), x < 1 <<< m →
      popcountK (m + 1) x = popcountK m x ∧
      popcountK (m + 1) (x + (1 <<< m)) = popcountK m x + 1
  | 0, x, hx => by
      have hx0 : x = 0 := by simp at hx; omega
      subst hx0
      simp [popcountK]
  | m' + 1, x, hx => by
      have hsh : 1 <<< (m' + 1) = (1 <<< m') * 2 := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]
      have hx2 : x / 2 < 1 <<< m' :=
        (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← hsh]; exact hx)
      obtain ⟨ih1, ih2⟩ := popcountK_shift m' (x / 2) hx2
      have hadd_mod : (x + (1 <<< (m' + 1))) % 2 = x % 2 := by
        rw [hsh, Nat.add_mul_mod_self_right]
      have hadd_div : (x + (1 <<< (m' + 1))) / 2 = x / 2 + (1 <<< m') := by
        rw [hsh, Nat.add_mul_div_right _ _ (by decide)]
      unfold popcountK
      rw [ih1, hadd_mod, hadd_div, ih2]
      exact ⟨rfl, by omega⟩

/-- Structural properties linking `pascalDecomp t idx`, `nonOnePos t idx`, `u`'s bits, and `colOfIdx idx t`. -/
theorem pascalDecomp_ring_props :
    ∀ (t idx : Nat),
      let r := pascalDecomp t idx
      let pos := nonOnePos t idx
      pos.length = r.1 ∧
      pos = (List.range t).filter (fun v => stepAt idx v != 1) ∧
      (∀ m, m < r.1 → r.2.2.testBit m = decide (stepAt idx (pos.getD m 0) = 3)) ∧
      (colOfIdx idx t) / 2 = r.1 % 2 ∧
      (colOfIdx idx t) % 2 = ((t - r.1) + popcountK r.1 r.2.2) % 2
  | 0, idx => by
      simp [pascalDecomp, nonOnePos, colOfIdx, popcountK]
  | t + 1, idx => by
      have ih := pascalDecomp_ring_props t (idx % pow3 t)
      have hb := pascalDecomp_bounds t (idx % pow3 t)
      rcases hdec : pascalDecomp t (idx % pow3 t) with ⟨k, c, u⟩
      rw [hdec] at ih hb
      dsimp only at ih hb
      rcases ih with ⟨hlen, hflt, hbits, hcol_div, hcol_mod⟩
      set pos0 := nonOnePos t (idx % pow3 t)
      have hpos0_def : nonOnePos t (idx % pow3 t) = pos0 := rfl
      have hstep_low : ∀ v, v < t → stepAt (idx % pow3 t) v = stepAt idx v :=
        fun v hv => stepAt_mod_pow3 idx v t hv
      have hflt_eq : (List.range t).filter (fun v => stepAt (idx % pow3 t) v != 1) =
          (List.range t).filter (fun v => stepAt idx v != 1) := by
        apply List.filter_congr
        intro v hv
        rw [hstep_low v (List.mem_range.1 hv)]
      rw [hflt_eq] at hflt
      have hcol_low : colOfIdx (idx % pow3 t) t = colOfIdx idx t :=
        colOfIdx_mod_pow3 idx t t (Nat.le_refl t)
      rw [hcol_low] at hcol_div hcol_mod
      have hcol_lt4 : colOfIdx idx t < 4 := colOfIdx_lt idx t
      obtain ⟨hpop0, hpop1⟩ := popcountK_shift k u hb.2.2
      unfold pascalDecomp nonOnePos
      rw [hdec, hpos0_def]
      dsimp only
      set dt := (idx / pow3 t) % 3
      have hdt3 : dt < 3 := Nat.mod_lt _ (by decide)
      have hstep_t : stepAt idx t = dt + 1 := rfl
      have hcol_next : colOfIdx idx (t + 1) = colOfIdx idx t ^^^ (dt + 1) := rfl
      have hxor_div_mod : ∀ x < 4,
          ((x ^^^ 1) / 2 = x / 2 ∧ (x ^^^ 1) % 2 = (x % 2 + 1) % 2) ∧
          ((x ^^^ 2) / 2 = (x / 2 + 1) % 2 ∧ (x ^^^ 2) % 2 = x % 2) ∧
          ((x ^^^ 3) / 2 = (x / 2 + 1) % 2 ∧ (x ^^^ 3) % 2 = (x % 2 + 1) % 2) := by
        intro x hx
        rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      obtain ⟨⟨hx1d, hx1m⟩, ⟨hx2d, hx2m⟩, ⟨hx3d, hx3m⟩⟩ := hxor_div_mod (colOfIdx idx t) hcol_lt4
      have hpos_lt : ∀ m, m < k → pos0.getD m 0 < t := by
        intro m hm
        have hm_len : m < pos0.length := by omega
        set v0 := pos0.getD m 0
        have hmem : v0 ∈ pos0 := by
          dsimp [v0]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
          exact List.getElem_mem hm_len
        rw [hflt, List.mem_filter, List.mem_range] at hmem
        exact hmem.1
      have hkt : k ≤ t := hb.1
      rcases (show dt = 0 ∨ dt = 1 ∨ dt = 2 by omega) with hd | hd | hd
      · rw [hd]
        change pos0.length = k ∧
          pos0 = (List.range (t + 1)).filter (fun v => stepAt idx v != 1) ∧
          (∀ m, m < k → u.testBit m = decide (stepAt idx (pos0.getD m 0) = 3)) ∧
          (colOfIdx idx (t + 1)) / 2 = k % 2 ∧
          (colOfIdx idx (t + 1)) % 2 = ((t + 1 - k) + popcountK k u) % 2
        refine ⟨hlen, ?_, ?_, ?_, ?_⟩
        · rw [List.range_succ, List.filter_append, ← hflt]
          simp [hstep_t, hd]
        · intro m hm
          rw [hbits m hm, hstep_low _ (hpos_lt m hm)]
        · rw [hcol_next, hd, hx1d, hcol_div]
        · rw [hcol_next, hd, hx1m, hcol_mod]; omega
      · rw [hd]
        change (pos0 ++ [t]).length = k + 1 ∧
          (pos0 ++ [t]) = (List.range (t + 1)).filter (fun v => stepAt idx v != 1) ∧
          (∀ m, m < k + 1 → u.testBit m = decide (stepAt idx ((pos0 ++ [t]).getD m 0) = 3)) ∧
          (colOfIdx idx (t + 1)) / 2 = (k + 1) % 2 ∧
          (colOfIdx idx (t + 1)) % 2 = ((t + 1 - (k + 1)) + popcountK (k + 1) u) % 2
        refine ⟨by rw [List.length_append, hlen]; rfl, ?_, ?_, ?_, ?_⟩
        · rw [List.range_succ, List.filter_append, ← hflt]
          simp [hstep_t, hd]
        · intro m hm
          by_cases hmk : m < k
          · have hget_app : (pos0 ++ [t]).getD m 0 = pos0.getD m 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                  ← List.getD_eq_getElem?_getD]
            rw [hget_app, hbits m hmk, hstep_low _ (hpos_lt m hmk)]
          · have hmeq : m = k := by omega
            subst hmeq
            have hget_last : (pos0 ++ [t]).getD pos0.length 0 = t := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
              simp
            rw [← hlen, hget_last, hlen]
            have hu_high : u.testBit m = false :=
              DCheck.S1.testBit_ge_of_lt_pow (by simpa [Nat.shiftLeft_eq] using hb.2.2) (Nat.le_refl m)
            rw [hu_high, hstep_t, hd]; rfl
        · rw [hcol_next, hd, hx2d, hcol_div]; omega
        · rw [hcol_next, hd, hx2m, hcol_mod, hpop0]; omega
      · rw [hd]
        change (pos0 ++ [t]).length = k + 1 ∧
          (pos0 ++ [t]) = (List.range (t + 1)).filter (fun v => stepAt idx v != 1) ∧
          (∀ m, m < k + 1 → (u + (1 <<< k)).testBit m = decide (stepAt idx ((pos0 ++ [t]).getD m 0) = 3)) ∧
          (colOfIdx idx (t + 1)) / 2 = (k + 1) % 2 ∧
          (colOfIdx idx (t + 1)) % 2 = ((t + 1 - (k + 1)) + popcountK (k + 1) (u + (1 <<< k))) % 2
        refine ⟨by rw [List.length_append, hlen]; rfl, ?_, ?_, ?_, ?_⟩
        · rw [List.range_succ, List.filter_append, ← hflt]
          simp [hstep_t, hd]
        · intro m hm
          have hpow_k : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
          have hu_or : u + (1 <<< k) = u ||| (1 <<< k) := by
            rw [or_shiftLeft_eq_add (by rw [← hpow_k]; exact hb.2.2), Nat.one_mul, ← hpow_k]
          rw [hu_or, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
          by_cases hmk : m < k
          · have hget_app : (pos0 ++ [t]).getD m 0 = pos0.getD m 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                  ← List.getD_eq_getElem?_getD]
            rw [decide_eq_false (by omega), Bool.or_false, hget_app,
                hbits m hmk, hstep_low _ (hpos_lt m hmk)]
          · have hmeq : m = k := by omega
            subst hmeq
            have hget_last : (pos0 ++ [t]).getD pos0.length 0 = t := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
              simp
            rw [decide_eq_true rfl, Bool.or_true, ← hlen, hget_last, hstep_t, hd]; rfl
        · rw [hcol_next, hd, hx3d, hcol_div]; omega
        · rw [hcol_next, hd, hx3m, hcol_mod, hpop1]; omega

/-- If two indices `idx1, idx2 < pow3 t` have the same non-`1` step positions (`stepAt idx1 v = 1 ↔ stepAt idx2 v = 1`),
    then `pascalDecomp` assigns them the EXACT SAME `(k, c)`! -/
theorem pascalDecomp_same_kc :
    ∀ (t idx1 idx2 : Nat),
      (∀ v, v < t → (stepAt idx1 v = 1 ↔ stepAt idx2 v = 1)) →
      (pascalDecomp t idx1).1 = (pascalDecomp t idx2).1 ∧
      (pascalDecomp t idx1).2.1 = (pascalDecomp t idx2).2.1
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | t + 1, idx1, idx2, hiff => by
      have hlow : ∀ v, v < t → (stepAt (idx1 % pow3 t) v = 1 ↔ stepAt (idx2 % pow3 t) v = 1) := by
        intro v hv
        rw [stepAt_mod_pow3 idx1 v t hv, stepAt_mod_pow3 idx2 v t hv]
        exact hiff v (by omega)
      obtain ⟨ihk, ihc⟩ := pascalDecomp_same_kc t (idx1 % pow3 t) (idx2 % pow3 t) hlow
      rcases h1 : pascalDecomp t (idx1 % pow3 t) with ⟨k1, c1, u1⟩
      rcases h2 : pascalDecomp t (idx2 % pow3 t) with ⟨k2, c2, u2⟩
      rw [h1, h2] at ihk ihc
      dsimp only at ihk ihc
      subst ihk; subst ihc
      have ht := hiff t (Nat.lt_succ_self t)
      unfold stepAt at ht
      unfold pascalDecomp
      rw [h1, h2]
      dsimp only
      by_cases hd0 : (idx1 / pow3 t) % 3 = 0
      · have hd0' : (idx2 / pow3 t) % 3 = 0 := by omega
        simp [hd0, hd0']
      · have hd0' : (idx2 / pow3 t) % 3 ≠ 0 := by omega
        have hb1 : ((idx1 / pow3 t) % 3 == 0) = false := beq_false_of_ne hd0
        have hb2 : ((idx2 / pow3 t) % 3 == 0) = false := beq_false_of_ne hd0'
        rw [hb1, hb2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> exact ⟨rfl, rfl⟩

/-! ### 5.4 `forwardPascal_spec` and `inversePascal_spec` -/

private def mkFwdRow (d t k : Nat) : FwdRow :=
  let p3Rem := pow3 (d - 1 - t)
  let ckRow := (pascalRows d).getD t []
  let ck := ckRow.getD k 0
  let kShift := 1 <<< k
  let bw := kShift * ck
  let ms := combMask (3 * bw) bw p3Rem
  let packBw3 := buildPackSteps p3Rem bw (3 * bw)
  let nUnits := ck * p3Rem
  let unpackU := (buildPackSteps nUnits kShift (kShift * 2)).reverse
  { bw, kShift, ms, packBw3, unpackU }

private def mkFwdMerge (d t kp0 : Nat) : FwdMerge :=
  let p3Rem := pow3 (d - 1 - t)
  let ckRow := (pascalRows d).getD t []
  let kp := kp0 + 1
  let w0 := (ckRow.getD kp 0) <<< kp
  let w1 := (ckRow.getD (kp - 1) 0) <<< kp
  let wtot := w0 + w1
  { w0
    unpack0 := (buildPackSteps p3Rem w0 wtot).reverse
    unpack1 := (buildPackSteps p3Rem w1 wtot).reverse }

private def mkFwdStep (d t : Nat) : FwdStep :=
  { rows := (List.range (t + 1)).map (mkFwdRow d t)
    merges := (List.range t).map (mkFwdMerge d t) }

private def mkInvSplit (d idx kp0 : Nat) : InvSplit :=
  let t := d - 1 - idx
  let p3Rem := pow3 idx
  let prevC := (pascalRows d).getD t []
  let kp := kp0 + 1
  let w0 := (prevC.getD kp 0) <<< kp
  let w1 := (prevC.getD (kp - 1) 0) <<< kp
  let wtot := w0 + w1
  { w0
    mk0 := combMask wtot w0 p3Rem
    mk1 := combMask wtot w1 p3Rem <<< w0
    pack0 := buildPackSteps p3Rem w0 wtot
    pack1 := buildPackSteps p3Rem w1 wtot }

private def mkInvBuild (d idx k : Nat) : InvBuild :=
  let t := d - 1 - idx
  let p3Rem := pow3 idx
  let prevC := (pascalRows d).getD t []
  let ck := prevC.getD k 0
  let kShift := 1 <<< k
  let bw := kShift * ck
  let nUnits := ck * p3Rem
  let mEven := combMask (2 * kShift) kShift nUnits
  let mOdd := mEven <<< kShift
  { bw
    kShift
    mEven
    mOdd
    packU := buildPackSteps nUnits kShift (2 * kShift)
    unpackBw3 := (buildPackSteps p3Rem bw (3 * bw)).reverse }

private def mkInvStep (d idx : Nat) : InvStep :=
  let t := d - 1 - idx
  { t
    splits := (List.range t).map (mkInvSplit d idx)
    builds := (List.range (t + 1)).map (mkInvBuild d idx) }

private theorem ringCtx_fwdSteps_eq (r : Nat) :
    (buildRingCtx r).fwdSteps = (List.range (r - 1)).map (mkFwdStep (r - 1)) := rfl

private theorem ringCtx_invSteps_eq (r : Nat) :
    (buildRingCtx r).invSteps = (List.range (r - 1)).map (mkInvStep (r - 1)) := rfl

private theorem choose_mul_pow3_le_32 {d t k : Nat} (hd : d ≤ 13) (ht : t < d) :
    Nat.choose t k * pow3 (d - 1 - t) ≤ 2 ^ 32 := by
  have h1 : Nat.choose t k ≤ 2 ^ t := choose_le_two_pow t k
  have h2 : (2 : Nat) ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
  calc Nat.choose t k * pow3 (d - 1 - t)
      ≤ 3 ^ t * 3 ^ (d - 1 - t) := by rw [pow3_eq_pow]; exact Nat.mul_le_mul (le_trans h1 h2) (Nat.le_refl _)
    _ = 3 ^ (d - 1) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ 3 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2 ^ 32 := by decide

private theorem pow3_le_32 {n : Nat} (hn : n ≤ 13) : pow3 n ≤ 2 ^ 32 := by
  rw [pow3_eq_pow]
  calc 3 ^ n ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide) hn
    _ ≤ 2 ^ 32 := by decide

/-- Stage-`t` invariant of `forwardPascal` / `inversePascal`:
    `A` has length `t + 1`, out-of-range bits are `0`, and in-range bit `(hi, c, u)` of `A[k]`
    equals `f (hi * pow3 t + pascalComp t k c u)`. -/
private def PascalStageInv (d t : Nat) (f : Nat → Bool) (A : List Nat) : Prop :=
  A.length = t + 1 ∧
  (∀ k, k ≤ t → ∀ j, pow3 (d - t) * (Nat.choose t k * (1 <<< k)) ≤ j →
    (A.getD k 0).testBit j = false) ∧
  (∀ hi k c u, hi < pow3 (d - t) → k ≤ t → c < Nat.choose t k → u < 1 <<< k →
    (A.getD k 0).testBit (hi * (Nat.choose t k * (1 <<< k)) + (c * (1 <<< k) + u)) =
      f (hi * pow3 t + pascalComp t k c u))

private theorem fwdStepCell_spec {d t k : Nat} {f : Nat → Bool} {ak : Nat}
    (hd : d ≤ 13) (ht : t < d) (hk : k ≤ t)
    (_hak_high : ∀ j, pow3 (d - t) * (Nat.choose t k * (1 <<< k)) ≤ j → ak.testBit j = false)
    (hak_val : ∀ hi c u, hi < pow3 (d - t) → c < Nat.choose t k → u < 1 <<< k →
      ak.testBit (hi * (Nat.choose t k * (1 <<< k)) + (c * (1 <<< k) + u)) =
        f (hi * pow3 t + pascalComp t k c u)) :
    let (x1, yk) := fwdStepCell (mkFwdRow d t k) ak
    let p3Rem := pow3 (d - 1 - t)
    let w0 := Nat.choose t k * (1 <<< k)
    let w1 := Nat.choose t k * (1 <<< (k + 1))
    (∀ j, p3Rem * w0 ≤ j → x1.testBit j = false) ∧
    (∀ hi' c u, hi' < p3Rem → c < Nat.choose t k → u < 1 <<< k →
      x1.testBit (hi' * w0 + (c * (1 <<< k) + u)) =
        f ((3 * hi') * pow3 t + pascalComp t k c u)) ∧
    (∀ j, p3Rem * w1 ≤ j → yk.testBit j = false) ∧
    (∀ hi' c u', hi' < p3Rem → c < Nat.choose t k → u' < 1 <<< (k + 1) →
      yk.testBit (hi' * w1 + (c * (1 <<< (k + 1)) + u')) =
        f ((3 * hi' + (1 + u' / (1 <<< k))) * pow3 t + pascalComp t k c (u' % (1 <<< k)))) := by
  set p3Rem := pow3 (d - 1 - t)
  set ck := Nat.choose t k
  set kShift := 1 <<< k
  set bw := kShift * ck
  have hck_eq : ((pascalRows d).getD t []).getD k 0 = ck :=
    ((pascalRows_spec d).2 t (by omega)).2 k
  have hck_pos : 1 ≤ ck := Nat.choose_pos hk
  have hkS_pos : 1 ≤ kShift := by
    dsimp [kShift]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hbw_pos : 1 ≤ bw := Nat.mul_pos hkS_pos hck_pos
  have hp3_pos : 1 ≤ p3Rem := pow3_pos (d - 1 - t)
  have hp3_32 : p3Rem ≤ 2 ^ 32 := pow3_le_32 (by omega)
  have hp3_64 : p3Rem < 2 ^ 64 := by omega
  have hnU_pos : 1 ≤ ck * p3Rem := Nat.mul_pos hck_pos hp3_pos
  have hnU_32 : ck * p3Rem ≤ 2 ^ 32 := choose_mul_pow3_le_32 hd ht
  have hbw_comm : ck * kShift = bw := Nat.mul_comm ck kShift
  have hp3_step : pow3 (d - t) = 3 * p3Rem := by
    have hsub : d - t = (d - 1 - t) + 1 := by omega
    rw [hsub]; rfl
  have hkS_succ : 1 <<< (k + 1) = kShift * 2 := by
    dsimp [kShift]; simp [Nat.shiftLeft_eq, Nat.pow_succ]
  unfold fwdStepCell mkFwdRow
  dsimp only
  rw [hck_eq]
  by_cases hak0 : ak = 0
  · subst hak0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, true_and, implies_true]
    refine ⟨?_, ?_⟩
    · intro hi' c u hhi' hc hu
      have hhi : 3 * hi' < pow3 (d - t) := by rw [hp3_step]; omega
      have h0 := hak_val (3 * hi') c u hhi hc hu
      simpa using h0.symm
    · intro hi' c u' hhi' hc hu'
      have hu_div_lt : u' / kShift < 2 :=
        (Nat.div_lt_iff_lt_mul hkS_pos).2 (by rw [Nat.mul_comm, ← hkS_succ]; exact hu')
      have hhi : 3 * hi' + (1 + u' / kShift) < pow3 (d - t) := by rw [hp3_step]; omega
      have hu_mod : u' % kShift < kShift := Nat.mod_lt _ hkS_pos
      have h0 := hak_val (3 * hi' + (1 + u' / kShift)) c (u' % kShift) hhi hc hu_mod
      simpa using h0.symm
  · rw [beq_false_of_ne hak0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set ms := combMask (3 * bw) bw p3Rem
    have hms : ∀ j, ms.testBit j = decide (j / (3 * bw) < p3Rem ∧ j % (3 * bw) < bw) :=
      testBit_combMask (3 * bw) bw p3Rem (by omega) (by omega) hp3_64
    have hclean_ms : ∀ Y j, (Y &&& ms).testBit j = true → j / (3 * bw) < p3Rem ∧ j % (3 * bw) < bw := by
      intro Y j hj
      rw [Nat.testBit_and, hms j, Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.2
    obtain ⟨hx1_in, hx1_out⟩ :=
      testBit_applyPack (nb := p3Rem) (W := bw) (stride := 3 * bw) (X := ak &&& ms)
        hbw_pos (by omega) hp3_pos hp3_32
    obtain ⟨hx2_in, hx2_out⟩ :=
      testBit_applyPack (nb := p3Rem) (W := bw) (stride := 3 * bw) (X := (ak >>> bw) &&& ms)
        hbw_pos (by omega) hp3_pos hp3_32
    obtain ⟨hx3_in, hx3_out⟩ :=
      testBit_applyPack (nb := p3Rem) (W := bw) (stride := 3 * bw) (X := (ak >>> (2 * bw)) &&& ms)
        hbw_pos (by omega) hp3_pos hp3_32
    set x1 := applyPack (buildPackSteps p3Rem bw (3 * bw)) (ak &&& ms)
    set x2 := applyPack (buildPackSteps p3Rem bw (3 * bw)) ((ak >>> bw) &&& ms)
    set x3 := applyPack (buildPackSteps p3Rem bw (3 * bw)) ((ak >>> (2 * bw)) &&& ms)
    have hx1_high : ∀ j, p3Rem * bw ≤ j → x1.testBit j = false := hx1_out (hclean_ms ak)
    have hx2_high : ∀ j, p3Rem * bw ≤ j → x2.testBit j = false := hx2_out (hclean_ms (ak >>> bw))
    have hx3_high : ∀ j, p3Rem * bw ≤ j → x3.testBit j = false := hx3_out (hclean_ms (ak >>> (2 * bw)))
    have hnU_bw : (ck * p3Rem) * kShift = p3Rem * bw := by dsimp [bw]; ring
    have hu2 := testBit_applyUnpack (nb := ck * p3Rem) (W := kShift) (stride := kShift * 2) (X := x2)
      hkS_pos (by omega) hnU_pos hnU_32 (by rw [hnU_bw]; exact hx2_high)
    have hu3 := testBit_applyUnpack (nb := ck * p3Rem) (W := kShift) (stride := kShift * 2) (X := x3)
      hkS_pos (by omega) hnU_pos hnU_32 (by rw [hnU_bw]; exact hx3_high)
    have hx_dt : ∀ hi' c u, hi' < p3Rem → c < ck → u < kShift →
        x1.testBit (hi' * bw + (c * kShift + u)) = f ((3 * hi') * pow3 t + pascalComp t k c u) ∧
        x2.testBit (hi' * bw + (c * kShift + u)) = f ((3 * hi' + 1) * pow3 t + pascalComp t k c u) ∧
        x3.testBit (hi' * bw + (c * kShift + u)) = f ((3 * hi' + 2) * pow3 t + pascalComp t k c u) := by
      intro hi' c u hhi' hc hu
      have hr_lt : c * kShift + u < bw := by
        have hle : (c + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc
        have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul c kShift
        rw [hbw_comm] at hle; omega
      set pos := hi' * (3 * bw) + (c * kShift + u)
      have hpos_eq : pos = (c * kShift + u) + hi' * (3 * bw) := by dsimp [pos]; ring
      have hms_pos : ms.testBit pos = true := by
        rw [hms pos, hpos_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
            Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
            decide_eq_true ⟨hhi', hr_lt⟩]
      refine ⟨?_, ?_, ?_⟩
      · rw [hx1_in hi' _ hhi' hr_lt, Nat.testBit_and, show hi' * (3 * bw) + (c * kShift + u) = pos from rfl,
            hms_pos, Bool.and_true]
        have hidx : pos = (3 * hi') * (ck * kShift) + (c * kShift + u) := by
          dsimp [pos, bw]; ring
        rw [hidx]
        exact hak_val (3 * hi') c u (by rw [hp3_step]; omega) hc hu
      · rw [hx2_in hi' _ hhi' hr_lt, Nat.testBit_and, show hi' * (3 * bw) + (c * kShift + u) = pos from rfl,
            hms_pos, Bool.and_true, Nat.testBit_shiftRight]
        have hidx : bw + pos = (3 * hi' + 1) * (ck * kShift) + (c * kShift + u) := by
          dsimp [pos, bw]; ring
        rw [hidx]
        exact hak_val (3 * hi' + 1) c u (by rw [hp3_step]; omega) hc hu
      · rw [hx3_in hi' _ hhi' hr_lt, Nat.testBit_and, show hi' * (3 * bw) + (c * kShift + u) = pos from rfl,
            hms_pos, Bool.and_true, Nat.testBit_shiftRight]
        have hidx : 2 * bw + pos = (3 * hi' + 2) * (ck * kShift) + (c * kShift + u) := by
          dsimp [pos, bw]; ring
        rw [hidx]
        exact hak_val (3 * hi' + 2) c u (by rw [hp3_step]; omega) hc hu
    refine ⟨by rw [hbw_comm]; exact hx1_high,
            fun hi' c u hhi' hc hu => by rw [hbw_comm]; exact (hx_dt hi' c u hhi' hc hu).1,
            ?_, ?_⟩
    · intro j hj
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, hu2 j]
      have hw1_eq : p3Rem * (ck * (1 <<< (k + 1))) = (ck * p3Rem) * (kShift * 2) := by
        rw [hkS_succ]; ring
      rw [hw1_eq] at hj
      have hdiv_ge : ck * p3Rem ≤ j / (kShift * 2) := (Nat.le_div_iff_mul_le (by omega)).2 hj
      rw [ite_eq_right (by omega), Bool.false_or]
      by_cases hgeS : kShift ≤ j
      · rw [decide_eq_true hgeS, Bool.true_and, hu3 (j - kShift), ite_eq_right]
        rintro ⟨hdiv_lt, hmod_lt⟩
        have hdm := Nat.div_add_mod (j - kShift) (kShift * 2)
        have hle : ((j - kShift) / (kShift * 2) + 1) * (kShift * 2) ≤ (ck * p3Rem) * (kShift * 2) :=
          Nat.mul_le_mul_right (kShift * 2) hdiv_lt
        have h1 : ((j - kShift) / (kShift * 2) + 1) * (kShift * 2) =
            (kShift * 2) * ((j - kShift) / (kShift * 2)) + kShift * 2 := by ring
        omega
      · rw [decide_eq_false hgeS, Bool.false_and]
    · intro hi' c u' hhi' hc hu'
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      set b := hi' * ck + c
      have hb_lt : b < ck * p3Rem := by
        dsimp [b]
        have hle : (hi' + 1) * ck ≤ p3Rem * ck := Nat.mul_le_mul_right ck hhi'
        have h1 : (hi' + 1) * ck = hi' * ck + ck := Nat.succ_mul hi' ck
        have h2 : p3Rem * ck = ck * p3Rem := Nat.mul_comm _ _
        omega
      set pos := hi' * (ck * (1 <<< (k + 1))) + (c * (1 <<< (k + 1)) + u')
      have hpos_b : pos = u' + b * (kShift * 2) := by
        dsimp [pos, b]; rw [hkS_succ]; ring
      have hu'_lt2 : u' < kShift * 2 := by rw [← hkS_succ]; exact hu'
      have hdiv_pos : pos / (kShift * 2) = b := by
        rw [hpos_b, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu'_lt2, Nat.zero_add]
      have hmod_pos : pos % (kShift * 2) = u' := by
        rw [hpos_b, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu'_lt2]
      have hb_idx : ∀ u0, b * kShift + u0 = hi' * bw + (c * kShift + u0) := by
        intro u0; dsimp [b, bw]; ring
      by_cases hu_low : u' < kShift
      · have hdiv_u0 : u' / kShift = 0 := Nat.div_eq_of_lt hu_low
        have hmod_u0 : u' % kShift = u' := Nat.mod_eq_of_lt hu_low
        rw [hu2 pos, hdiv_pos, hmod_pos, ite_eq_left ⟨hb_lt, hu_low⟩]
        have hrhs_false : (decide (pos ≥ kShift) && (applyUnpack (buildPackSteps (ck * p3Rem) kShift (kShift * 2)).reverse x3).testBit (pos - kShift)) = false := by
          cases hb_c : b with
          | zero =>
              have hpos0 : pos = u' := by rw [hb_c] at hpos_b; simpa using hpos_b
              rw [decide_eq_false (by omega), Bool.false_and]
          | succ b' =>
              have hsub_pos : pos - kShift = (kShift + u') + b' * (kShift * 2) := by
                rw [hb_c, Nat.succ_mul] at hpos_b; omega
              have hmod_bad : ¬ ((pos - kShift) % (kShift * 2) < kShift) := by
                rw [hsub_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
              rw [hu3 (pos - kShift), ite_eq_right (fun h => hmod_bad h.2), Bool.and_false]
        rw [hrhs_false, Bool.or_false, hb_idx u', (hx_dt hi' c u' hhi' hc hu_low).2.1,
            hdiv_u0, hmod_u0, Nat.add_zero]
      · have hu_ge : kShift ≤ u' := by omega
        have hdiv_u1 : u' / kShift = 1 := by
          apply Nat.le_antisymm
          · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hkS_pos).2 (by rw [Nat.mul_comm, ← hkS_succ]; exact hu'))
          · exact (Nat.le_div_iff_mul_le hkS_pos).2 (by rw [Nat.one_mul]; exact hu_ge)
        have hmod_u1 : u' % kShift = u' - kShift := by
          have hdm := Nat.div_add_mod u' kShift
          rw [hdiv_u1, Nat.mul_one] at hdm; omega
        rw [hu2 pos, hdiv_pos, hmod_pos, ite_eq_right (fun h => hu_low h.2), Bool.false_or]
        have hpos_ge : kShift ≤ pos := by omega
        have hsub_pos : pos - kShift = (u' - kShift) + b * (kShift * 2) := by omega
        have hdiv_sub : (pos - kShift) / (kShift * 2) = b := by
          rw [hsub_pos, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod_sub : (pos - kShift) % (kShift * 2) = u' - kShift := by
          rw [hsub_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [decide_eq_true hpos_ge, Bool.true_and, hu3 (pos - kShift), hdiv_sub, hmod_sub,
            ite_eq_left ⟨hb_lt, by omega⟩, hb_idx (u' - kShift),
            (hx_dt hi' c (u' - kShift) hhi' hc (by omega)).2.2,
            hdiv_u1, hmod_u1]

private theorem pascalComp_succ_succ (t k c u : Nat) :
    pascalComp (t + 1) (k + 1) c u =
      if c < Nat.choose t (k + 1) then pascalComp t (k + 1) c u
      else (1 + (u / (1 <<< k)) % 2) * pow3 t + pascalComp t k (c - Nat.choose t (k + 1)) (u % (1 <<< k)) := rfl

private theorem fwdMergeOne_spec {d t kp0 : Nat} {f : Nat → Bool} {x1 prevY : Nat}
    (hd : d ≤ 13) (ht : t < d) (hkp0 : kp0 < t)
    (hx1_high : ∀ j, pow3 (d - 1 - t) * (Nat.choose t (kp0 + 1) * (1 <<< (kp0 + 1))) ≤ j →
      x1.testBit j = false)
    (hx1_val : ∀ hi' c u, hi' < pow3 (d - 1 - t) → c < Nat.choose t (kp0 + 1) → u < 1 <<< (kp0 + 1) →
      x1.testBit (hi' * (Nat.choose t (kp0 + 1) * (1 <<< (kp0 + 1))) + (c * (1 <<< (kp0 + 1)) + u)) =
        f ((3 * hi') * pow3 t + pascalComp t (kp0 + 1) c u))
    (hy_high : ∀ j, pow3 (d - 1 - t) * (Nat.choose t kp0 * (1 <<< (kp0 + 1))) ≤ j →
      prevY.testBit j = false)
    (hy_val : ∀ hi' c u, hi' < pow3 (d - 1 - t) → c < Nat.choose t kp0 → u < 1 <<< (kp0 + 1) →
      prevY.testBit (hi' * (Nat.choose t kp0 * (1 <<< (kp0 + 1))) + (c * (1 <<< (kp0 + 1)) + u)) =
        f ((3 * hi' + (1 + u / (1 <<< kp0))) * pow3 t + pascalComp t kp0 c (u % (1 <<< kp0)))) :
    let mg := mkFwdMerge d t kp0
    let mid := applyUnpack mg.unpack0 x1 ||| (applyUnpack mg.unpack1 prevY <<< mg.w0)
    let p3Rem := pow3 (d - 1 - t)
    let kp := kp0 + 1
    let wtot := Nat.choose (t + 1) kp * (1 <<< kp)
    (∀ j, p3Rem * wtot ≤ j → mid.testBit j = false) ∧
    (∀ hi' c u, hi' < p3Rem → c < Nat.choose (t + 1) kp → u < 1 <<< kp →
      mid.testBit (hi' * wtot + (c * (1 <<< kp) + u)) =
        f (hi' * pow3 (t + 1) + pascalComp (t + 1) kp c u)) := by
  set p3Rem := pow3 (d - 1 - t)
  set kp := kp0 + 1
  set kShift := 1 <<< kp
  set w0 := Nat.choose t kp * kShift
  set w1 := Nat.choose t kp0 * kShift
  set wtot := w0 + w1
  have hpr := (pascalRows_spec d).2 t (by omega)
  have hck0 : ((pascalRows d).getD t []).getD kp 0 = Nat.choose t kp := hpr.2 kp
  have hck1 : ((pascalRows d).getD t []).getD (kp - 1) 0 = Nat.choose t kp0 := by
    show ((pascalRows d).getD t []).getD kp0 0 = Nat.choose t kp0
    exact hpr.2 kp0
  have hsh0 : Nat.choose t kp <<< kp = w0 := by
    dsimp [w0, kShift]; simp [Nat.shiftLeft_eq]
  have hsh1 : Nat.choose t kp0 <<< kp = w1 := by
    dsimp [w1, kShift]; simp [Nat.shiftLeft_eq]
  have hcs : Nat.choose (t + 1) kp = Nat.choose t kp + Nat.choose t kp0 := by
    dsimp [kp]; rw [Nat.choose_succ_succ, Nat.add_comm]
  have hwtot_eq : Nat.choose (t + 1) kp * kShift = wtot := by
    dsimp [wtot, w0, w1]; rw [hcs, Nat.add_mul]
  have hkS_pos : 1 ≤ kShift := by
    dsimp [kShift]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hw0_pos : 1 ≤ w0 := Nat.mul_pos (Nat.choose_pos (by omega)) hkS_pos
  have hw1_pos : 1 ≤ w1 := Nat.mul_pos (Nat.choose_pos (by omega)) hkS_pos
  have hp3_pos : 1 ≤ p3Rem := pow3_pos (d - 1 - t)
  have hp3_32 : p3Rem ≤ 2 ^ 32 := pow3_le_32 (by omega)
  have hu0 := testBit_applyUnpack (nb := p3Rem) (W := w0) (stride := wtot) (X := x1)
    hw0_pos (by omega) hp3_pos hp3_32 hx1_high
  have hu1 := testBit_applyUnpack (nb := p3Rem) (W := w1) (stride := wtot) (X := prevY)
    hw1_pos (by omega) hp3_pos hp3_32 hy_high
  dsimp only [mkFwdMerge]
  rw [hck0, hck1, hsh0, hsh1, hwtot_eq]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hu0 j]
    have hdiv_ge : p3Rem ≤ j / wtot := (Nat.le_div_iff_mul_le (by omega)).2 hj
    rw [ite_eq_right (by omega), Bool.false_or]
    by_cases hge : w0 ≤ j
    · rw [decide_eq_true hge, Bool.true_and, hu1 (j - w0), ite_eq_right]
      rintro ⟨hdiv_lt, hmod_lt⟩
      have hdm := Nat.div_add_mod (j - w0) wtot
      have hle : ((j - w0) / wtot + 1) * wtot ≤ p3Rem * wtot :=
        Nat.mul_le_mul_right wtot hdiv_lt
      have h1 : ((j - w0) / wtot + 1) * wtot = wtot * ((j - w0) / wtot) + (w0 + w1) := by
        dsimp [wtot]; ring
      omega
    · rw [decide_eq_false hge, Bool.false_and]
  · intro hi' c u hhi' hc hu
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hc_tot : c * kShift + u < wtot := by
      have hle : (c + 1) * kShift ≤ Nat.choose (t + 1) kp * kShift := Nat.mul_le_mul_right kShift hc
      have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul c kShift
      rw [hwtot_eq] at hle; omega
    set pos := hi' * wtot + (c * kShift + u)
    have hpos_eq : pos = (c * kShift + u) + hi' * wtot := by dsimp [pos]; ring
    have hdiv_pos : pos / wtot = hi' := by
      rw [hpos_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc_tot, Nat.zero_add]
    have hmod_pos : pos % wtot = c * kShift + u := by
      rw [hpos_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_tot]
    by_cases hc_low : c < Nat.choose t kp
    · have hr0_lt : c * kShift + u < w0 := by
        have hle : (c + 1) * kShift ≤ Nat.choose t kp * kShift := Nat.mul_le_mul_right kShift hc_low
        have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul c kShift
        dsimp [w0]; omega
      rw [hu0 pos, hdiv_pos, hmod_pos, ite_eq_left ⟨hhi', hr0_lt⟩]
      have hrhs_false : (decide (pos ≥ w0) &&
          (applyUnpack (buildPackSteps p3Rem w1 wtot).reverse prevY).testBit (pos - w0)) = false := by
        cases hhi_c : hi' with
        | zero =>
            have hpos0 : pos = c * kShift + u := by rw [hhi_c] at hpos_eq; simpa using hpos_eq
            rw [decide_eq_false (by omega), Bool.false_and]
        | succ hi0 =>
            have hsub_pos : pos - w0 = (w1 + (c * kShift + u)) + hi0 * wtot := by
              rw [hhi_c, Nat.succ_mul] at hpos_eq
              dsimp [wtot] at hpos_eq ⊢; omega
            have hmod_bad : ¬ ((pos - w0) % wtot < w1) := by
              rw [hsub_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [wtot]; omega)]
              omega
            rw [hu1 (pos - w0), ite_eq_right (fun h => hmod_bad h.2), Bool.and_false]
      rw [hrhs_false, Bool.or_false, hx1_val hi' c u hhi' hc_low hu]
      dsimp [kp]
      rw [pascalComp_succ_succ, ite_eq_left hc_low]
      congr 1
      show (3 * hi') * pow3 t + _ = hi' * (3 * pow3 t) + _
      ring
    · have hc_ge : Nat.choose t kp ≤ c := by omega
      have hc_sub_lt : c - Nat.choose t kp < Nat.choose t kp0 := by omega
      have hr0_ge : w0 ≤ c * kShift + u := by
        have hle : Nat.choose t kp * kShift ≤ c * kShift := Nat.mul_le_mul_right kShift hc_ge
        dsimp [w0]; omega
      rw [hu0 pos, hdiv_pos, hmod_pos, ite_eq_right (by omega), Bool.false_or]
      have hpos_ge : w0 ≤ pos := by dsimp [pos]; omega
      have hsub_c : c * kShift + u - w0 = (c - Nat.choose t kp) * kShift + u := by
        have h1 : c = Nat.choose t kp + (c - Nat.choose t kp) := by omega
        conv_lhs => rw [h1, Nat.add_mul]
        dsimp [w0]; omega
      have hr1_lt : (c - Nat.choose t kp) * kShift + u < w1 := by
        have hle : (c - Nat.choose t kp + 1) * kShift ≤ Nat.choose t kp0 * kShift :=
          Nat.mul_le_mul_right kShift hc_sub_lt
        have h1 : (c - Nat.choose t kp + 1) * kShift = (c - Nat.choose t kp) * kShift + kShift :=
          Nat.succ_mul _ kShift
        dsimp [w1]; omega
      have hsub_pos : pos - w0 = ((c - Nat.choose t kp) * kShift + u) + hi' * wtot := by
        dsimp [pos]; omega
      have hdiv_sub : (pos - w0) / wtot = hi' := by
        rw [hsub_pos, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by dsimp [wtot]; omega), Nat.zero_add]
      have hmod_sub : (pos - w0) % wtot = (c - Nat.choose t kp) * kShift + u := by
        rw [hsub_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [wtot]; omega)]
      rw [decide_eq_true hpos_ge, Bool.true_and, hu1 (pos - w0), hdiv_sub, hmod_sub,
          ite_eq_left ⟨hhi', hr1_lt⟩, hy_val hi' (c - Nat.choose t kp) u hhi' hc_sub_lt hu]
      dsimp [kp]
      rw [pascalComp_succ_succ, ite_eq_right hc_low]
      have hk0_pos : 0 < 1 <<< kp0 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos kp0
      have hsh_succ : 1 <<< (kp0 + 1) = (1 <<< kp0) * 2 := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]
      have hu_div_lt : u / (1 <<< kp0) < 2 :=
        (Nat.div_lt_iff_lt_mul hk0_pos).2 (by rw [Nat.mul_comm, ← hsh_succ]; exact hu)
      have hu_div_mod : (u / (1 <<< kp0)) % 2 = u / (1 <<< kp0) := Nat.mod_eq_of_lt hu_div_lt
      rw [hu_div_mod]
      congr 1
      set dt := 1 + u / (1 <<< kp0)
      show (3 * hi' + dt) * pow3 t + _ = hi' * (3 * pow3 t) + (dt * pow3 t + _)
      ring

private theorem fwdStepTail_spec :
    ∀ (len off d t : Nat) (f : Nat → Bool) (prevY : Nat) (A : List Nat),
      d ≤ 13 → t < d → off + len = t →
      PascalStageInv d t f A →
      (∀ j, pow3 (d - 1 - t) * (Nat.choose t off * (1 <<< (off + 1))) ≤ j →
        prevY.testBit j = false) →
      (∀ hi' c u, hi' < pow3 (d - 1 - t) → c < Nat.choose t off → u < 1 <<< (off + 1) →
        prevY.testBit (hi' * (Nat.choose t off * (1 <<< (off + 1))) + (c * (1 <<< (off + 1)) + u)) =
          f ((3 * hi' + (1 + u / (1 <<< off))) * pow3 t + pascalComp t off c (u % (1 <<< off)))) →
      let out := fwdStepTail prevY
        ((List.range len).map (fun i => mkFwdRow d t (off + 1 + i)))
        ((List.range len).map (fun i => mkFwdMerge d t (off + i)))
        (A.drop (off + 1))
      out.length = len + 1 ∧
      ∀ idx, idx ≤ len →
        let kp := off + 1 + idx
        (∀ j, pow3 (d - 1 - t) * (Nat.choose (t + 1) kp * (1 <<< kp)) ≤ j →
          (out.getD idx 0).testBit j = false) ∧
        (∀ hi' c u, hi' < pow3 (d - 1 - t) → c < Nat.choose (t + 1) kp → u < 1 <<< kp →
          (out.getD idx 0).testBit (hi' * (Nat.choose (t + 1) kp * (1 <<< kp)) + (c * (1 <<< kp) + u)) =
            f (hi' * pow3 (t + 1) + pascalComp (t + 1) kp c u))
  | 0, off, d, t, f, prevY, A, _hd, _ht, hoff, hInv, hy_high, hy_val => by
      have hoff_eq : off = t := by omega
      subst hoff_eq
      have hdrop_nil : A.drop (off + 1) = [] := List.drop_eq_nil_of_le (by rw [hInv.1])
      simp only [List.range_zero, List.map_nil, hdrop_nil, fwdStepTail]
      refine ⟨rfl, fun idx hidx => ?_⟩
      have hidx0 : idx = 0 := by omega
      subst hidx0
      simp only [Nat.add_zero, List.getD_cons_zero, Nat.choose_self]
      rw [Nat.choose_self] at hy_high hy_val
      refine ⟨hy_high, fun hi' c u hhi' hc hu => ?_⟩
      have hc0 : c = 0 := by omega
      subst hc0
      rw [hy_val hi' 0 u hhi' (by decide) hu, pascalComp_succ_succ]
      have hcz : Nat.choose off (off + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz, ite_eq_right (by omega), Nat.sub_zero]
      have hk0_pos : 0 < 1 <<< off := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos off
      have hsh_succ : 1 <<< (off + 1) = (1 <<< off) * 2 := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]
      have hu_div_lt : u / (1 <<< off) < 2 :=
        (Nat.div_lt_iff_lt_mul hk0_pos).2 (by rw [Nat.mul_comm, ← hsh_succ]; exact hu)
      rw [Nat.mod_eq_of_lt hu_div_lt]
      congr 1
      set dt := 1 + u / (1 <<< off)
      show (3 * hi' + dt) * pow3 off + _ = hi' * (3 * pow3 off) + (dt * pow3 off + _)
      ring
  | len + 1, off, d, t, f, prevY, A, hd, ht, hoff, hInv, hy_high, hy_val => by
      have hoff_lt : off < t := by omega
      have hA_len : off + 1 < A.length := by rw [hInv.1]; omega
      have hdrop_cons : A.drop (off + 1) = A.getD (off + 1) 0 :: A.drop ((off + 1) + 1) := by
        rw [List.drop_eq_getElem_cons hA_len, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hA_len]
        rfl
      have hrows_cons : (List.range (len + 1)).map (fun i => mkFwdRow d t (off + 1 + i)) =
          mkFwdRow d t (off + 1) :: (List.range len).map (fun i => mkFwdRow d t ((off + 1) + 1 + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons rfl ?_
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp_apply]; congr 1; omega
      have hmerges_cons : (List.range (len + 1)).map (fun i => mkFwdMerge d t (off + i)) =
          mkFwdMerge d t off :: (List.range len).map (fun i => mkFwdMerge d t ((off + 1) + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons rfl ?_
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp_apply]; congr 1; omega
      have hcell := fwdStepCell_spec (d := d) (t := t) (k := off + 1) (f := f) (ak := A.getD (off + 1) 0)
        hd ht (by omega) (hInv.2.1 (off + 1) (by omega))
        (fun hi c u hhi hc hu => hInv.2.2 hi (off + 1) c u hhi (by omega) hc hu)
      dsimp only at hcell
      rcases hcell with ⟨hx1_high, hx1_val, hyk_high, hyk_val⟩
      set cy := fwdStepCell (mkFwdRow d t (off + 1)) (A.getD (off + 1) 0)
      have hmg := fwdMergeOne_spec hd ht hoff_lt hx1_high hx1_val hy_high hy_val
      dsimp only at hmg
      have ih := fwdStepTail_spec len (off + 1) d t f cy.2 A hd ht (by omega) hInv hyk_high hyk_val
      dsimp only at ih
      rw [hrows_cons, hmerges_cons, hdrop_cons]
      unfold fwdStepTail
      set mid0 := applyUnpack (mkFwdMerge d t off).unpack0 cy.1 |||
        (applyUnpack (mkFwdMerge d t off).unpack1 prevY <<< (mkFwdMerge d t off).w0)
      set tail0 := fwdStepTail cy.2
        ((List.range len).map (fun i => mkFwdRow d t ((off + 1) + 1 + i)))
        ((List.range len).map (fun i => mkFwdMerge d t ((off + 1) + i)))
        (List.drop ((off + 1) + 1) A)
      change (mid0 :: tail0).length = len + 1 + 1 ∧ _
      refine ⟨by rw [List.length_cons, ih.1], fun idx hidx => ?_⟩
      cases idx with
      | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          exact hmg
      | succ idx' =>
          simp only [List.getD_cons_succ, show off + 1 + (idx' + 1) = (off + 1) + 1 + idx' by omega]
          exact ih.2 idx' (by omega)

private theorem fwdStepExec_spec {d t : Nat} {f : Nat → Bool} {A : List Nat}
    (hd : d ≤ 13) (ht : t < d) (hInv : PascalStageInv d t f A) :
    PascalStageInv d (t + 1) f (fwdStepExec (mkFwdStep d t) A) := by
  have hA_pos : 0 < A.length := by rw [hInv.1]; omega
  have hA_cons : A = A.getD 0 0 :: A.drop (0 + 1) := by
    rcases A with _ | ⟨a0, as⟩
    · simp at hA_pos
    · rfl
  have hrows_cons : (mkFwdStep d t).rows =
      mkFwdRow d t 0 :: (List.range t).map (fun i => mkFwdRow d t (0 + 1 + i)) := by
    dsimp [mkFwdStep]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    apply List.map_congr_left
    intro i _; dsimp only [Function.comp_apply]; congr 1; omega
  have hmerges_eq : (mkFwdStep d t).merges =
      (List.range t).map (fun i => mkFwdMerge d t (0 + i)) := by
    dsimp [mkFwdStep]
    apply List.map_congr_left; intro i _; congr 1; omega
  have hcell0 := fwdStepCell_spec (d := d) (t := t) (k := 0) (f := f) (ak := A.getD 0 0)
    hd ht (Nat.zero_le t) (hInv.2.1 0 (Nat.zero_le t))
    (fun hi c u hhi hc hu => hInv.2.2 hi 0 c u hhi (Nat.zero_le t) hc hu)
  dsimp only at hcell0
  rcases hcell0 with ⟨hx10_high, hx10_val, hy0_high, hy0_val⟩
  set c0 := fwdStepCell (mkFwdRow d t 0) (A.getD 0 0)
  have htail := fwdStepTail_spec t 0 d t f c0.2 A hd ht (Nat.zero_add t) hInv hy0_high hy0_val
  dsimp only at htail
  have hexec : fwdStepExec (mkFwdStep d t) A =
      c0.1 :: fwdStepTail c0.2
        ((List.range t).map (fun i => mkFwdRow d t (0 + 1 + i)))
        ((List.range t).map (fun i => mkFwdMerge d t (0 + i)))
        (A.drop (0 + 1)) := by
    unfold fwdStepExec
    rw [hrows_cons, hmerges_eq]
    conv_lhs => rw [hA_cons]
  rw [hexec]
  have hd_sub : d - (t + 1) = d - 1 - t := by omega
  refine ⟨by rw [List.length_cons, htail.1], ?_, ?_⟩
  · intro k hk j hj
    rw [hd_sub] at hj
    cases k with
    | zero =>
        simp only [List.getD_cons_zero]
        simpa using hx10_high j (by simpa using hj)
    | succ idx =>
        simp only [List.getD_cons_succ]
        exact (htail.2 idx (by omega)).1 j (by simpa [show 0 + 1 + idx = idx + 1 by omega] using hj)
  · intro hi k c u hhi hk hc hu
    rw [hd_sub] at hhi
    cases k with
    | zero =>
        simp only [List.getD_cons_zero]
        have hc0_z : c = 0 := by simp at hc; omega
        have hu0_z : u = 0 := by simp at hu; omega
        subst hc0_z; subst hu0_z
        have hv := hx10_val hi 0 0 hhi (by simp) (by simp)
        simp only [Nat.choose_zero_right, Nat.shiftLeft_zero, Nat.mul_one, Nat.zero_add,
          pascalComp_zero_k] at hv ⊢
        rw [hv]
        congr 1
        show (3 * hi) * pow3 t = hi * (3 * pow3 t)
        ring
    | succ idx =>
        simp only [List.getD_cons_succ]
        have hv := (htail.2 idx (by omega)).2 hi c u hhi
          (by simpa [show 0 + 1 + idx = idx + 1 by omega] using hc)
          (by simpa [show 0 + 1 + idx = idx + 1 by omega] using hu)
        simpa [show 0 + 1 + idx = idx + 1 by omega] using hv

private theorem fwdLoop_append (xs ys : List FwdStep) (A : List Nat) :
    fwdLoop (xs ++ ys) A = fwdLoop ys (fwdLoop xs A) := by
  induction xs generalizing A with
  | nil => rfl
  | cons s xs ih => simp [fwdLoop, ih]

theorem forwardPascal_spec {r B : Nat} (hr2 : 2 ≤ r) (hr14 : r ≤ 14)
    (hB_high : ∀ j, pow3 (r - 1) ≤ j → B.testBit j = false) :
    let d := r - 1
    let A := forwardPascal (buildRingCtx r) B
    A.length = d + 1 ∧
    (∀ k, k ≤ d → ∀ j, Nat.choose d k * (1 <<< k) ≤ j → (A.getD k 0).testBit j = false) ∧
    (∀ k c u, k ≤ d → c < Nat.choose d k → u < 1 <<< k →
      (A.getD k 0).testBit (c * (1 <<< k) + u) = B.testBit (pascalComp d k c u)) := by
  set d := r - 1
  have hd13 : d ≤ 13 := by omega
  suffices ∀ s, s ≤ d → PascalStageInv d s B.testBit (fwdLoop ((List.range s).map (mkFwdStep d)) [B]) by
    have hfin := this d (Nat.le_refl d)
    unfold forwardPascal
    rw [ringCtx_fwdSteps_eq r]
    change let A := fwdLoop ((List.range d).map (mkFwdStep d)) [B]; _
    have hp0 : pow3 (d - d) = 1 := by rw [Nat.sub_self]; rfl
    refine ⟨hfin.1, ?_, ?_⟩
    · intro k hk j hj
      exact hfin.2.1 k hk j (by rw [hp0, Nat.one_mul]; exact hj)
    · intro k c u hk hc hu
      have hv := hfin.2.2 0 k c u (by rw [hp0]; decide) hk hc hu
      simpa using hv
  intro s
  induction s with
  | zero =>
      intro _
      simp only [List.range_zero, List.map_nil, fwdLoop]
      refine ⟨rfl, ?_, ?_⟩
      · intro k hk j hj
        have hk0 : k = 0 := by omega
        subst hk0
        exact hB_high j (by simpa using hj)
      · intro hi k c u hhi hk hc hu
        have hk0 : k = 0 := by omega
        subst hk0
        have hc0 : c = 0 := by simp at hc; omega
        have hu0 : u = 0 := by simp at hu; omega
        subst hc0; subst hu0
        simp [pow3, pascalComp]
  | succ s ih =>
      intro hs
      rw [List.range_succ, List.map_append, List.map_singleton, fwdLoop_append]
      simp only [fwdLoop]
      exact fwdStepExec_spec hd13 (by omega) (ih (by omega))

private theorem invSplitOne_spec {d idx kp0 : Nat} {f : Nat → Bool} {aNext : Nat}
    (hd : d ≤ 13) (hidx : idx < d) (hkp0 : kp0 < d - 1 - idx)
    (_ha_high : ∀ j, pow3 idx * (Nat.choose (d - 1 - idx + 1) (kp0 + 1) * (1 <<< (kp0 + 1))) ≤ j →
      aNext.testBit j = false)
    (ha_val : ∀ hi' c u, hi' < pow3 idx → c < Nat.choose (d - 1 - idx + 1) (kp0 + 1) →
      u < 1 <<< (kp0 + 1) →
      aNext.testBit (hi' * (Nat.choose (d - 1 - idx + 1) (kp0 + 1) * (1 <<< (kp0 + 1))) +
        (c * (1 <<< (kp0 + 1)) + u)) =
        f (hi' * pow3 (d - 1 - idx + 1) + pascalComp (d - 1 - idx + 1) (kp0 + 1) c u)) :
    let sp := mkInvSplit d idx kp0
    let yk := applyPack sp.pack1 ((aNext &&& sp.mk1) >>> sp.w0)
    let x1Next := applyPack sp.pack0 (aNext &&& sp.mk0)
    let t := d - 1 - idx
    let p3Rem := pow3 idx
    let kp := kp0 + 1
    let w0 := Nat.choose t kp * (1 <<< kp)
    let w1 := Nat.choose t kp0 * (1 <<< kp)
    (∀ j, p3Rem * w0 ≤ j → x1Next.testBit j = false) ∧
    (∀ hi' c u, hi' < p3Rem → c < Nat.choose t kp → u < 1 <<< kp →
      x1Next.testBit (hi' * w0 + (c * (1 <<< kp) + u)) =
        f ((3 * hi') * pow3 t + pascalComp t kp c u)) ∧
    (∀ j, p3Rem * w1 ≤ j → yk.testBit j = false) ∧
    (∀ hi' c u, hi' < p3Rem → c < Nat.choose t kp0 → u < 1 <<< kp →
      yk.testBit (hi' * w1 + (c * (1 <<< kp) + u)) =
        f ((3 * hi' + (1 + u / (1 <<< kp0))) * pow3 t + pascalComp t kp0 c (u % (1 <<< kp0)))) := by
  set t := d - 1 - idx
  set p3Rem := pow3 idx
  set kp := kp0 + 1
  set kShift := 1 <<< kp
  set w0 := Nat.choose t kp * kShift
  set w1 := Nat.choose t kp0 * kShift
  set wtot := w0 + w1
  have hpr := (pascalRows_spec d).2 t (by omega)
  have hck0 : ((pascalRows d).getD t []).getD kp 0 = Nat.choose t kp := hpr.2 kp
  have hck1 : ((pascalRows d).getD t []).getD (kp - 1) 0 = Nat.choose t kp0 := by
    show ((pascalRows d).getD t []).getD kp0 0 = Nat.choose t kp0
    exact hpr.2 kp0
  have hsh0 : Nat.choose t kp <<< kp = w0 := by
    dsimp [w0, kShift]; simp [Nat.shiftLeft_eq]
  have hsh1 : Nat.choose t kp0 <<< kp = w1 := by
    dsimp [w1, kShift]; simp [Nat.shiftLeft_eq]
  have hcs : Nat.choose (t + 1) kp = Nat.choose t kp + Nat.choose t kp0 := by
    dsimp [kp]; rw [Nat.choose_succ_succ, Nat.add_comm]
  have hwtot_eq : Nat.choose (t + 1) kp * kShift = wtot := by
    dsimp [wtot, w0, w1]; rw [hcs, Nat.add_mul]
  have hkS_pos : 1 ≤ kShift := by
    dsimp [kShift]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hw0_pos : 1 ≤ w0 := Nat.mul_pos (Nat.choose_pos (by omega)) hkS_pos
  have hw1_pos : 1 ≤ w1 := Nat.mul_pos (Nat.choose_pos (by omega)) hkS_pos
  have hp3_pos : 1 ≤ p3Rem := pow3_pos idx
  have hp3_32 : p3Rem ≤ 2 ^ 32 := pow3_le_32 (by omega)
  have hp3_64 : p3Rem < 2 ^ 64 := by omega
  have hmk0 := testBit_combMask wtot w0 p3Rem (by omega) (by omega) hp3_64
  have hmk1_base := testBit_combMask wtot w1 p3Rem (by omega) (by omega) hp3_64
  set mk0 := combMask wtot w0 p3Rem
  set mk1 := combMask wtot w1 p3Rem <<< w0
  obtain ⟨hp0_in, hp0_out⟩ :=
    testBit_applyPack (nb := p3Rem) (W := w0) (stride := wtot) (X := aNext &&& mk0)
      hw0_pos (by omega) hp3_pos hp3_32
  obtain ⟨hp1_in, hp1_out⟩ :=
    testBit_applyPack (nb := p3Rem) (W := w1) (stride := wtot) (X := (aNext &&& mk1) >>> w0)
      hw1_pos (by omega) hp3_pos hp3_32
  dsimp only [mkInvSplit]
  rw [hck0, hck1, hsh0, hsh1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hp0_out
    intro j hj
    rw [Nat.testBit_and, hmk0 j, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact hj.2
  · intro hi' c u hhi' hc hu
    have hr0_lt : c * kShift + u < w0 := by
      have hle : (c + 1) * kShift ≤ Nat.choose t kp * kShift := Nat.mul_le_mul_right kShift hc
      have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul c kShift
      dsimp [w0]; omega
    set pos := hi' * wtot + (c * kShift + u)
    have hpos_eq : pos = (c * kShift + u) + hi' * wtot := by dsimp [pos]; ring
    have hmk0_pos : mk0.testBit pos = true := by
      rw [hmk0 pos, hpos_eq, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by dsimp [wtot]; omega), Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [wtot]; omega),
          decide_eq_true ⟨hhi', hr0_lt⟩]
    rw [hp0_in hi' _ hhi' hr0_lt, Nat.testBit_and,
        show hi' * wtot + (c * kShift + u) = pos from rfl, hmk0_pos, Bool.and_true]
    have hpos_a : pos = hi' * (Nat.choose (t + 1) kp * kShift) + (c * kShift + u) := by
      dsimp [pos]; rw [hwtot_eq]
    rw [hpos_a, ha_val hi' c u hhi' (by rw [hcs]; omega) hu]
    dsimp [kp]
    rw [pascalComp_succ_succ, ite_eq_left hc]
    congr 1
    show hi' * (3 * pow3 t) + _ = (3 * hi') * pow3 t + _
    ring
  · apply hp1_out
    intro j hj
    dsimp only [mk1] at hj
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
        Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
    have hsub : w0 + j - w0 = j := by omega
    rw [hsub, hmk1_base j, decide_eq_true_eq] at hj
    exact hj.2.2
  · intro hi' c u hhi' hc hu
    have hr1_lt : c * kShift + u < w1 := by
      have hle : (c + 1) * kShift ≤ Nat.choose t kp0 * kShift := Nat.mul_le_mul_right kShift hc
      have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul c kShift
      dsimp [w1]; omega
    set pos1 := hi' * wtot + (c * kShift + u)
    have hpos1_eq : pos1 = (c * kShift + u) + hi' * wtot := by dsimp [pos1]; ring
    have hmk1_pos : (combMask wtot w1 p3Rem).testBit pos1 = true := by
      rw [hmk1_base pos1, hpos1_eq, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by dsimp [wtot]; omega), Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp [wtot]; omega),
          decide_eq_true ⟨hhi', hr1_lt⟩]
    rw [hp1_in hi' _ hhi' hr1_lt, Nat.testBit_shiftRight, Nat.testBit_and]
    dsimp only [mk1]
    rw [Nat.testBit_shiftLeft, show hi' * wtot + (c * kShift + u) = pos1 from rfl,
        decide_eq_true (by omega), Bool.true_and,
        show w0 + pos1 - w0 = pos1 by omega, hmk1_pos, Bool.and_true]
    set c' := Nat.choose t kp + c
    have hw0_pos1 : w0 + pos1 = hi' * (Nat.choose (t + 1) kp * kShift) + (c' * kShift + u) := by
      dsimp [pos1, c', w0]; rw [hwtot_eq]; ring
    rw [hw0_pos1, ha_val hi' c' u hhi' (by dsimp [c']; rw [hcs]; omega) hu]
    dsimp [kp, c']
    rw [pascalComp_succ_succ, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have hk0_pos : 0 < 1 <<< kp0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos kp0
    have hsh_succ : 1 <<< (kp0 + 1) = (1 <<< kp0) * 2 := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]
    have hu_div_lt : u / (1 <<< kp0) < 2 :=
      (Nat.div_lt_iff_lt_mul hk0_pos).2 (by rw [Nat.mul_comm, ← hsh_succ]; exact hu)
    rw [Nat.mod_eq_of_lt hu_div_lt]
    congr 1
    set dt := 1 + u / (1 <<< kp0)
    show hi' * (3 * pow3 t) + (dt * pow3 t + _) = (3 * hi' + dt) * pow3 t + _
    ring

private theorem invBuildOne_spec {d idx k : Nat} {f : Nat → Bool} {x1 yk : Nat}
    (hd : d ≤ 13) (hidx : idx < d) (hk : k ≤ d - 1 - idx)
    (hx1_high : ∀ j, pow3 idx * (Nat.choose (d - 1 - idx) k * (1 <<< k)) ≤ j → x1.testBit j = false)
    (hx1_val : ∀ hi' c u, hi' < pow3 idx → c < Nat.choose (d - 1 - idx) k → u < 1 <<< k →
      x1.testBit (hi' * (Nat.choose (d - 1 - idx) k * (1 <<< k)) + (c * (1 <<< k) + u)) =
        f ((3 * hi') * pow3 (d - 1 - idx) + pascalComp (d - 1 - idx) k c u))
    (_hy_high : ∀ j, pow3 idx * (Nat.choose (d - 1 - idx) k * (1 <<< (k + 1))) ≤ j → yk.testBit j = false)
    (hy_val : ∀ hi' c u', hi' < pow3 idx → c < Nat.choose (d - 1 - idx) k → u' < 1 <<< (k + 1) →
      yk.testBit (hi' * (Nat.choose (d - 1 - idx) k * (1 <<< (k + 1))) + (c * (1 <<< (k + 1)) + u')) =
        f ((3 * hi' + (1 + u' / (1 <<< k))) * pow3 (d - 1 - idx) +
          pascalComp (d - 1 - idx) k c (u' % (1 <<< k)))) :
    let t := d - 1 - idx
    let out := invBuildOne (mkInvBuild d idx k) x1 yk
    (∀ j, pow3 (d - t) * (Nat.choose t k * (1 <<< k)) ≤ j → out.testBit j = false) ∧
    (∀ hi c u, hi < pow3 (d - t) → c < Nat.choose t k → u < 1 <<< k →
      out.testBit (hi * (Nat.choose t k * (1 <<< k)) + (c * (1 <<< k) + u)) =
        f (hi * pow3 t + pascalComp t k c u)) := by
  set t := d - 1 - idx
  set p3Rem := pow3 idx
  have hp3_eq : pow3 (d - 1 - t) = p3Rem := by
    have : d - 1 - t = idx := by omega
    rw [this]
  have hp3_step : pow3 (d - t) = 3 * p3Rem := by
    have : d - t = idx + 1 := by omega
    rw [this]; rfl
  set ck := Nat.choose t k
  set kShift := 1 <<< k
  set bw := kShift * ck
  have hbw_comm : ck * kShift = bw := Nat.mul_comm ck kShift
  have hck_eq : ((pascalRows d).getD t []).getD k 0 = ck :=
    ((pascalRows_spec d).2 t (by omega)).2 k
  have hck_pos : 1 ≤ ck := Nat.choose_pos hk
  have hkS_pos : 1 ≤ kShift := by
    dsimp [kShift]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hbw_pos : 1 ≤ bw := Nat.mul_pos hkS_pos hck_pos
  have hp3_pos : 1 ≤ p3Rem := pow3_pos idx
  have hp3_32 : p3Rem ≤ 2 ^ 32 := pow3_le_32 (by omega)
  have hnU_pos : 1 ≤ ck * p3Rem := Nat.mul_pos hck_pos hp3_pos
  have hnU_32 : ck * p3Rem ≤ 2 ^ 32 := by
    rw [← hp3_eq]; exact choose_mul_pow3_le_32 hd (by omega)
  have hnU_64 : ck * p3Rem < 2 ^ 64 := by omega
  have hkS_succ : 1 <<< (k + 1) = 2 * kShift := by
    dsimp [kShift]; simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
  set mEven := combMask (2 * kShift) kShift (ck * p3Rem)
  set mOdd := mEven <<< kShift
  have hmE := testBit_combMask (2 * kShift) kShift (ck * p3Rem) (by omega) (by omega) hnU_64
  obtain ⟨hx2_in, hx2_out⟩ :=
    testBit_applyPack (nb := ck * p3Rem) (W := kShift) (stride := 2 * kShift) (X := yk &&& mEven)
      hkS_pos (by omega) hnU_pos hnU_32
  obtain ⟨hx3_in, hx3_out⟩ :=
    testBit_applyPack (nb := ck * p3Rem) (W := kShift) (stride := 2 * kShift) (X := (yk &&& mOdd) >>> kShift)
      hkS_pos (by omega) hnU_pos hnU_32
  set x2 := applyPack (buildPackSteps (ck * p3Rem) kShift (2 * kShift)) (yk &&& mEven)
  set x3 := applyPack (buildPackSteps (ck * p3Rem) kShift (2 * kShift)) ((yk &&& mOdd) >>> kShift)
  have hnU_bw : (ck * p3Rem) * kShift = p3Rem * bw := by dsimp [bw]; ring
  have hx1_bw : ∀ j, p3Rem * bw ≤ j → x1.testBit j = false := by
    rw [← hbw_comm]; exact hx1_high
  have hx2_bw : ∀ j, p3Rem * bw ≤ j → x2.testBit j = false := by
    rw [← hnU_bw]
    apply hx2_out
    intro j hj
    rw [Nat.testBit_and, hmE j, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact hj.2
  have hx3_bw : ∀ j, p3Rem * bw ≤ j → x3.testBit j = false := by
    rw [← hnU_bw]
    apply hx3_out
    intro j hj
    dsimp only [mOdd] at hj
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
        Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
    have hsub : kShift + j - kShift = j := by omega
    rw [hsub, hmE j, decide_eq_true_eq] at hj
    exact hj.2.2
  have hu1 := testBit_applyUnpack (nb := p3Rem) (W := bw) (stride := 3 * bw) (X := x1)
    hbw_pos (by omega) hp3_pos hp3_32 hx1_bw
  have hu2 := testBit_applyUnpack (nb := p3Rem) (W := bw) (stride := 3 * bw) (X := x2)
    hbw_pos (by omega) hp3_pos hp3_32 hx2_bw
  have hu3 := testBit_applyUnpack (nb := p3Rem) (W := bw) (stride := 3 * bw) (X := x3)
    hbw_pos (by omega) hp3_pos hp3_32 hx3_bw
  have hx23_val : ∀ hi' c u, hi' < p3Rem → c < ck → u < kShift →
      x2.testBit (hi' * bw + (c * kShift + u)) = f ((3 * hi' + 1) * pow3 t + pascalComp t k c u) ∧
      x3.testBit (hi' * bw + (c * kShift + u)) = f ((3 * hi' + 2) * pow3 t + pascalComp t k c u) := by
    intro hi' c u hhi' hc hu
    set b := hi' * ck + c
    have hb_lt : b < ck * p3Rem := by
      dsimp [b]
      have hle : (hi' + 1) * ck ≤ p3Rem * ck := Nat.mul_le_mul_right ck hhi'
      have h1 : (hi' + 1) * ck = hi' * ck + ck := Nat.succ_mul hi' ck
      have h2 : p3Rem * ck = ck * p3Rem := Nat.mul_comm _ _
      omega
    have hb_idx : hi' * bw + (c * kShift + u) = b * kShift + u := by dsimp [b, bw]; ring
    set pos := b * (2 * kShift) + u
    have hpos_eq : pos = u + b * (2 * kShift) := by dsimp [pos]; ring
    have hmE_pos : mEven.testBit pos = true := by
      rw [hmE pos, hpos_eq, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega), Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
          decide_eq_true ⟨hb_lt, hu⟩]
    refine ⟨?_, ?_⟩
    · rw [hb_idx, hx2_in b u hb_lt hu, Nat.testBit_and,
          show b * (2 * kShift) + u = pos from rfl, hmE_pos, Bool.and_true]
      have hpos_yk : pos = hi' * (ck * (1 <<< (k + 1))) + (c * (1 <<< (k + 1)) + u) := by
        dsimp [pos, b]; rw [hkS_succ]; ring
      rw [hpos_yk, hy_val hi' c u hhi' hc (by rw [hkS_succ]; omega),
          Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu, Nat.add_zero]
    · rw [hb_idx, hx3_in b u hb_lt hu, Nat.testBit_shiftRight, Nat.testBit_and]
      dsimp only [mOdd]
      rw [Nat.testBit_shiftLeft, show b * (2 * kShift) + u = pos from rfl,
          decide_eq_true (by omega), Bool.true_and,
          show kShift + pos - kShift = pos by omega, hmE_pos, Bool.and_true]
      have hpos_yk : kShift + pos = hi' * (ck * (1 <<< (k + 1))) + (c * (1 <<< (k + 1)) + (u + kShift)) := by
        dsimp [pos, b]; rw [hkS_succ]; ring
      have hu_div : (u + kShift) / kShift = 1 := by
        rw [show u + kShift = u + 1 * kShift by omega, Nat.add_mul_div_right _ _ hkS_pos,
            Nat.div_eq_of_lt hu, Nat.zero_add]
      have hu_mod : (u + kShift) % kShift = u := by
        rw [show u + kShift = u + 1 * kShift by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
      rw [hpos_yk, hy_val hi' c (u + kShift) hhi' hc (by rw [hkS_succ]; omega), hu_div, hu_mod]
  unfold invBuildOne mkInvBuild
  dsimp only
  rw [hck_eq]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [hp3_step, hbw_comm] at hj
    have hj_3bw : p3Rem * (3 * bw) ≤ j := by
      have : (3 * p3Rem) * bw = p3Rem * (3 * bw) := by ring
      omega
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, hu1 j]
    have hdiv_ge : p3Rem ≤ j / (3 * bw) := (Nat.le_div_iff_mul_le (by omega)).2 hj_3bw
    rw [ite_eq_right (by omega), Bool.false_or]
    have hshift_out : ∀ s, 1 ≤ s → s ≤ 2 →
        (decide (j ≥ s * bw) &&
          (if (j - s * bw) / (3 * bw) < p3Rem ∧ (j - s * bw) % (3 * bw) < bw then
            (if s = 1 then x2 else x3).testBit ((j - s * bw) / (3 * bw) * bw + (j - s * bw) % (3 * bw))
           else false)) = false := by
      intro s hs1 hs2
      by_cases hge : s * bw ≤ j
      · rw [decide_eq_true hge, Bool.true_and, ite_eq_right]
        rintro ⟨hdiv_lt, hmod_lt⟩
        have hdm := Nat.div_add_mod (j - s * bw) (3 * bw)
        have hle : ((j - s * bw) / (3 * bw) + 1) * (3 * bw) ≤ p3Rem * (3 * bw) :=
          Nat.mul_le_mul_right (3 * bw) hdiv_lt
        have h1 : ((j - s * bw) / (3 * bw) + 1) * (3 * bw) =
            (3 * bw) * ((j - s * bw) / (3 * bw)) + 3 * bw := by ring
        have hs_le : s * bw ≤ 2 * bw := Nat.mul_le_mul_right bw hs2
        omega
      · rw [decide_eq_false hge, Bool.false_and]
    have hs1 := hshift_out 1 (by decide) (by decide)
    have hs2 := hshift_out 2 (by decide) (by decide)
    simp only [Nat.one_mul, ↓reduceIte] at hs1
    simp only [show ¬ (2 : Nat) = 1 by decide, ↓reduceIte] at hs2
    rw [hu2 (j - bw), hs1, Bool.false_or, hu3 (j - 2 * bw), hs2]
  · intro hi c u hhi hc hu
    rw [hp3_step] at hhi
    have hdm_hi := Nat.div_add_mod hi 3
    set hi' := hi / 3
    set dt := hi % 3
    have hhi'_lt : hi' < p3Rem :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.mul_comm]; exact hhi)
    have hdt_lt : dt < 3 := Nat.mod_lt _ (by decide)
    have hr_lt : c * kShift + u < bw := by
      have hle : (c + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc
      have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul c kShift
      rw [hbw_comm] at hle; omega
    set pos := hi * (ck * kShift) + (c * kShift + u)
    have hpos_3 : pos = (dt * bw + (c * kShift + u)) + hi' * (3 * bw) := by
      dsimp [pos]; rw [hbw_comm, ← hdm_hi]; ring
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    rcases (show dt = 0 ∨ dt = 1 ∨ dt = 2 by omega) with hd0 | hd1 | hd2
    · have hhi_eq : hi = 3 * hi' := by omega
      have hpos0 : pos = (c * kShift + u) + hi' * (3 * bw) := by
        rw [hd0, Nat.zero_mul, Nat.zero_add] at hpos_3; exact hpos_3
      have hdiv0 : pos / (3 * bw) = hi' := by
        rw [hpos0, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod0 : pos % (3 * bw) = c * kShift + u := by
        rw [hpos0, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hu1 pos, hdiv0, hmod0, ite_eq_left ⟨hhi'_lt, hr_lt⟩]
      have h2_false : (decide (pos ≥ bw) && (applyUnpack (buildPackSteps p3Rem bw (3 * bw)).reverse x2).testBit (pos - bw)) = false := by
        cases hhi_c : hi' with
        | zero =>
            have hpz : pos = c * kShift + u := by rw [hhi_c] at hpos0; simpa using hpos0
            rw [decide_eq_false (by omega), Bool.false_and]
        | succ hi0 =>
            have hsub : pos - bw = (2 * bw + (c * kShift + u)) + hi0 * (3 * bw) := by
              rw [hhi_c, Nat.succ_mul] at hpos0; omega
            have hbad : ¬ ((pos - bw) % (3 * bw) < bw) := by
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hu2 (pos - bw), ite_eq_right (fun h => hbad h.2), Bool.and_false]
      have h3_false : (decide (pos ≥ 2 * bw) && (applyUnpack (buildPackSteps p3Rem bw (3 * bw)).reverse x3).testBit (pos - 2 * bw)) = false := by
        cases hhi_c : hi' with
        | zero =>
            have hpz : pos = c * kShift + u := by rw [hhi_c] at hpos0; simpa using hpos0
            rw [decide_eq_false (by omega), Bool.false_and]
        | succ hi0 =>
            have hsub : pos - 2 * bw = (bw + (c * kShift + u)) + hi0 * (3 * bw) := by
              rw [hhi_c, Nat.succ_mul] at hpos0; omega
            have hbad : ¬ ((pos - 2 * bw) % (3 * bw) < bw) := by
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hu3 (pos - 2 * bw), ite_eq_right (fun h => hbad h.2), Bool.and_false]
      rw [h2_false, h3_false, Bool.or_false, Bool.or_false, ← hbw_comm,
          hx1_val hi' c u hhi'_lt hc hu, ← hhi_eq]
    · have hhi_eq : hi = 3 * hi' + 1 := by omega
      have hpos1 : pos = (bw + (c * kShift + u)) + hi' * (3 * bw) := by
        rw [hd1, Nat.one_mul] at hpos_3; exact hpos_3
      have hbad1 : ¬ (pos % (3 * bw) < bw) := by
        rw [hpos1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hu1 pos, ite_eq_right (fun h => hbad1 h.2), Bool.false_or]
      have hge1 : bw ≤ pos := by omega
      have hsub1 : pos - bw = (c * kShift + u) + hi' * (3 * bw) := by omega
      have hdiv1 : (pos - bw) / (3 * bw) = hi' := by
        rw [hsub1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod1 : (pos - bw) % (3 * bw) = c * kShift + u := by
        rw [hsub1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [decide_eq_true hge1, Bool.true_and, hu2 (pos - bw), hdiv1, hmod1, ite_eq_left ⟨hhi'_lt, hr_lt⟩]
      have h3_false : (decide (pos ≥ 2 * bw) && (applyUnpack (buildPackSteps p3Rem bw (3 * bw)).reverse x3).testBit (pos - 2 * bw)) = false := by
        cases hhi_c : hi' with
        | zero =>
            have hpz : pos = bw + (c * kShift + u) := by rw [hhi_c] at hpos1; simpa using hpos1
            rw [decide_eq_false (by omega), Bool.false_and]
        | succ hi0 =>
            have hsub : pos - 2 * bw = (2 * bw + (c * kShift + u)) + hi0 * (3 * bw) := by
              rw [hhi_c, Nat.succ_mul] at hpos1; omega
            have hbad : ¬ ((pos - 2 * bw) % (3 * bw) < bw) := by
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hu3 (pos - 2 * bw), ite_eq_right (fun h => hbad h.2), Bool.and_false]
      rw [h3_false, Bool.or_false, (hx23_val hi' c u hhi'_lt hc hu).1, ← hhi_eq]
    · have hhi_eq : hi = 3 * hi' + 2 := by omega
      have hpos2 : pos = (2 * bw + (c * kShift + u)) + hi' * (3 * bw) := by
        rw [hd2] at hpos_3; exact hpos_3
      have hbad1 : ¬ (pos % (3 * bw) < bw) := by
        rw [hpos2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hge1 : bw ≤ pos := by omega
      have hsub1 : pos - bw = (bw + (c * kShift + u)) + hi' * (3 * bw) := by omega
      have hbad2 : ¬ ((pos - bw) % (3 * bw) < bw) := by
        rw [hsub1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hu1 pos, ite_eq_right (fun h => hbad1 h.2), Bool.false_or,
          decide_eq_true hge1, Bool.true_and, hu2 (pos - bw), ite_eq_right (fun h => hbad2 h.2),
          Bool.false_or]
      have hge2 : 2 * bw ≤ pos := by omega
      have hsub2 : pos - 2 * bw = (c * kShift + u) + hi' * (3 * bw) := by omega
      have hdiv2 : (pos - 2 * bw) / (3 * bw) = hi' := by
        rw [hsub2, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod2 : (pos - 2 * bw) % (3 * bw) = c * kShift + u := by
        rw [hsub2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [decide_eq_true hge2, Bool.true_and, hu3 (pos - 2 * bw), hdiv2, hmod2,
          ite_eq_left ⟨hhi'_lt, hr_lt⟩, (hx23_val hi' c u hhi'_lt hc hu).2, ← hhi_eq]

private theorem invStepLoop_spec :
    ∀ (len off d idx : Nat) (f : Nat → Bool) (x1 : Nat) (A : List Nat),
      d ≤ 13 → idx < d → off + len = d - 1 - idx →
      PascalStageInv d (d - 1 - idx + 1) f A →
      (∀ j, pow3 idx * (Nat.choose (d - 1 - idx) off * (1 <<< off)) ≤ j → x1.testBit j = false) →
      (∀ hi' c u, hi' < pow3 idx → c < Nat.choose (d - 1 - idx) off → u < 1 <<< off →
        x1.testBit (hi' * (Nat.choose (d - 1 - idx) off * (1 <<< off)) + (c * (1 <<< off) + u)) =
          f ((3 * hi') * pow3 (d - 1 - idx) + pascalComp (d - 1 - idx) off c u)) →
      let t := d - 1 - idx
      let out := invStepLoop x1
        ((List.range (len + 1)).map (fun i => mkInvBuild d idx (off + i)))
        ((List.range len).map (fun i => mkInvSplit d idx (off + i)))
        (A.drop (off + 1))
      out.length = len + 1 ∧
      ∀ m, m ≤ len →
        let k := off + m
        (∀ j, pow3 (d - t) * (Nat.choose t k * (1 <<< k)) ≤ j →
          (out.getD m 0).testBit j = false) ∧
        (∀ hi c u, hi < pow3 (d - t) → c < Nat.choose t k → u < 1 <<< k →
          (out.getD m 0).testBit (hi * (Nat.choose t k * (1 <<< k)) + (c * (1 <<< k) + u)) =
            f (hi * pow3 t + pascalComp t k c u))
  | 0, off, d, idx, f, x1, A, hd, hidx, hoff, hInv, hx1_high, hx1_val => by
      have hoff_eq : off = d - 1 - idx := by omega
      subst hoff_eq
      set t := d - 1 - idx
      have hA_len1 : t + 1 < A.length := by rw [hInv.1]; omega
      have hA_len2 : A.length ≤ t + 2 := by rw [hInv.1]
      have hdrop_one : A.drop (t + 1) = [A.getD (t + 1) 0] := by
        rw [List.drop_eq_getElem_cons hA_len1, List.drop_eq_nil_of_le hA_len2,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hA_len1]
        rfl
      have hbuilds_one : (List.range 1).map (fun i => mkInvBuild d idx (t + i)) =
          [mkInvBuild d idx t] := by simp
      have hp3_eq : pow3 (d - (t + 1)) = pow3 idx := by
        have : d - (t + 1) = idx := by omega
        rw [this]
      have hy_high : ∀ j, pow3 idx * (Nat.choose t t * (1 <<< (t + 1))) ≤ j →
          (A.getD (t + 1) 0).testBit j = false := by
        intro j hj
        apply hInv.2.1 (t + 1) (Nat.le_refl _) j
        rw [hp3_eq, Nat.choose_self]
        rw [Nat.choose_self] at hj
        exact hj
      have hy_val : ∀ hi' c u', hi' < pow3 idx → c < Nat.choose t t → u' < 1 <<< (t + 1) →
          (A.getD (t + 1) 0).testBit (hi' * (Nat.choose t t * (1 <<< (t + 1))) + (c * (1 <<< (t + 1)) + u')) =
            f ((3 * hi' + (1 + u' / (1 <<< t))) * pow3 t + pascalComp t t c (u' % (1 <<< t))) := by
        intro hi' c u' hhi' hc hu'
        have hc0 : c = 0 := by rw [Nat.choose_self] at hc; omega
        subst hc0
        have hv := hInv.2.2 hi' (t + 1) 0 u' (by rw [hp3_eq]; exact hhi') (Nat.le_refl _)
          (by rw [Nat.choose_self]; decide) hu'
        simp only [Nat.choose_self] at hv ⊢
        rw [hv, pascalComp_succ_succ]
        have hcz : Nat.choose t (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hcz, ite_eq_right (by omega), Nat.sub_zero]
        have hk0_pos : 0 < 1 <<< t := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos t
        have hsh_succ : 1 <<< (t + 1) = (1 <<< t) * 2 := by
          simp [Nat.shiftLeft_eq, Nat.pow_succ]
        have hu_div_lt : u' / (1 <<< t) < 2 :=
          (Nat.div_lt_iff_lt_mul hk0_pos).2 (by rw [Nat.mul_comm, ← hsh_succ]; exact hu')
        rw [Nat.mod_eq_of_lt hu_div_lt]
        congr 1
        set dt := 1 + u' / (1 <<< t)
        show hi' * (3 * pow3 t) + (dt * pow3 t + _) = (3 * hi' + dt) * pow3 t + _
        ring
      have hbd := invBuildOne_spec hd hidx (Nat.le_refl t) hx1_high hx1_val hy_high hy_val
      dsimp only at hbd
      rw [hbuilds_one, List.range_zero, List.map_nil, hdrop_one]
      simp only [invStepLoop]
      refine ⟨rfl, fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [Nat.add_zero, List.getD_cons_zero]
      exact hbd
  | len + 1, off, d, idx, f, x1, A, hd, hidx, hoff, hInv, hx1_high, hx1_val => by
      set t := d - 1 - idx
      have hoff_lt : off < t := by omega
      have hA_len : off + 1 < A.length := by rw [hInv.1]; omega
      have hdrop_cons : A.drop (off + 1) = A.getD (off + 1) 0 :: A.drop ((off + 1) + 1) := by
        rw [List.drop_eq_getElem_cons hA_len, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hA_len]
        rfl
      have hbuilds_cons : (List.range (len + 1 + 1)).map (fun i => mkInvBuild d idx (off + i)) =
          mkInvBuild d idx off :: (List.range (len + 1)).map (fun i => mkInvBuild d idx ((off + 1) + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons rfl ?_
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp_apply]; congr 1; omega
      have hsplits_cons : (List.range (len + 1)).map (fun i => mkInvSplit d idx (off + i)) =
          mkInvSplit d idx off :: (List.range len).map (fun i => mkInvSplit d idx ((off + 1) + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons rfl ?_
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp_apply]; congr 1; omega
      have hp3_eq : pow3 (d - (t + 1)) = pow3 idx := by
        have : d - (t + 1) = idx := by omega
        rw [this]
      have hsp := invSplitOne_spec (d := d) (idx := idx) (kp0 := off) (f := f) (aNext := A.getD (off + 1) 0)
        hd hidx hoff_lt
        (fun j hj => hInv.2.1 (off + 1) (by omega) j (by rw [hp3_eq]; exact hj))
        (fun hi' c u hhi' hc hu => hInv.2.2 hi' (off + 1) c u (by rw [hp3_eq]; exact hhi') (by omega) hc hu)
      dsimp only at hsp
      rcases hsp with ⟨hx1N_high, hx1N_val, hyk_high, hyk_val⟩
      set sp0 := mkInvSplit d idx off
      set yk := applyPack sp0.pack1 (((A.getD (off + 1) 0) &&& sp0.mk1) >>> sp0.w0)
      set x1Next := applyPack sp0.pack0 ((A.getD (off + 1) 0) &&& sp0.mk0)
      have hbd := invBuildOne_spec hd hidx (by omega) hx1_high hx1_val hyk_high hyk_val
      dsimp only at hbd
      have ih := invStepLoop_spec len (off + 1) d idx f x1Next A hd hidx (by omega) hInv hx1N_high hx1N_val
      dsimp only at ih
      rw [hbuilds_cons, hsplits_cons, hdrop_cons]
      simp only [invStepLoop]
      set head0 := invBuildOne (mkInvBuild d idx off) x1 yk
      set tail0 := invStepLoop x1Next
        ((List.range (len + 1)).map (fun i => mkInvBuild d idx ((off + 1) + i)))
        ((List.range len).map (fun i => mkInvSplit d idx ((off + 1) + i)))
        (A.drop ((off + 1) + 1))
      change (head0 :: tail0).length = len + 1 + 1 ∧ _
      refine ⟨by rw [List.length_cons, ih.1], fun m hm => ?_⟩
      cases m with
      | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          exact hbd
      | succ m' =>
          simp only [List.getD_cons_succ, show off + (m' + 1) = (off + 1) + m' by omega]
          exact ih.2 m' (by omega)

private theorem invStepExec_spec {d idx : Nat} {f : Nat → Bool} {A : List Nat}
    (hd : d ≤ 13) (hidx : idx < d)
    (hInv : PascalStageInv d (d - 1 - idx + 1) f A) :
    PascalStageInv d (d - 1 - idx) f (invStepExec (mkInvStep d idx) A) := by
  set t := d - 1 - idx
  have hA_pos : 0 < A.length := by rw [hInv.1]; omega
  have hA_cons : A = A.getD 0 0 :: A.drop (0 + 1) := by
    rcases A with _ | ⟨a0, as⟩
    · simp at hA_pos
    · rfl
  have hp3_eq : pow3 (d - (t + 1)) = pow3 idx := by
    have : d - (t + 1) = idx := by omega
    rw [this]
  have hx10_high : ∀ j, pow3 idx * (Nat.choose t 0 * (1 <<< 0)) ≤ j →
      (A.getD 0 0).testBit j = false := by
    intro j hj
    apply hInv.2.1 0 (Nat.zero_le _) j
    rw [hp3_eq]; simpa using hj
  have hx10_val : ∀ hi' c u, hi' < pow3 idx → c < Nat.choose t 0 → u < 1 <<< 0 →
      (A.getD 0 0).testBit (hi' * (Nat.choose t 0 * (1 <<< 0)) + (c * (1 <<< 0) + u)) =
        f ((3 * hi') * pow3 t + pascalComp t 0 c u) := by
    intro hi' c u hhi' hc hu
    have hc0 : c = 0 := by simp at hc; omega
    have hu0 : u = 0 := by simp at hu; omega
    subst hc0; subst hu0
    have hv := hInv.2.2 hi' 0 0 0 (by rw [hp3_eq]; exact hhi') (Nat.zero_le _) (by simp) (by simp)
    simp only [Nat.choose_zero_right, Nat.shiftLeft_zero, Nat.mul_one, Nat.zero_add,
      pascalComp_zero_k] at hv ⊢
    rw [hv]
    congr 1
    show hi' * (3 * pow3 t) = (3 * hi') * pow3 t
    ring
  have hloop := invStepLoop_spec t 0 d idx f (A.getD 0 0) A hd hidx (Nat.zero_add t) hInv hx10_high hx10_val
  dsimp only at hloop
  set outL := invStepLoop (A.getD 0 0)
    ((List.range (t + 1)).map (fun i => mkInvBuild d idx (0 + i)))
    ((List.range t).map (fun i => mkInvSplit d idx (0 + i)))
    (A.drop (0 + 1))
  have hbuilds_eq : (mkInvStep d idx).builds =
      (List.range (t + 1)).map (fun i => mkInvBuild d idx (0 + i)) := by
    dsimp [mkInvStep, t]
    apply List.map_congr_left; intro i _; congr 1; omega
  have hsplits_eq : (mkInvStep d idx).splits =
      (List.range t).map (fun i => mkInvSplit d idx (0 + i)) := by
    dsimp [mkInvStep, t]
    apply List.map_congr_left; intro i _; congr 1; omega
  have hexec : invStepExec (mkInvStep d idx) A = outL := by
    unfold invStepExec
    rw [hbuilds_eq, hsplits_eq]
    conv_lhs => rw [hA_cons]
  rw [hexec]
  refine ⟨hloop.1, ?_, ?_⟩
  · intro k hk j hj
    have h : ∀ j', pow3 (d - t) * (Nat.choose t (0 + k) * (1 <<< (0 + k))) ≤ j' →
        (outL.getD k 0).testBit j' = false := (hloop.2 k hk).1
    rw [Nat.zero_add] at h
    exact h j hj
  · intro hi k c u hhi hk hc hu
    have h : c < Nat.choose t (0 + k) → u < 1 <<< (0 + k) →
        (outL.getD k 0).testBit (hi * (Nat.choose t (0 + k) * (1 <<< (0 + k))) + (c * (1 <<< (0 + k)) + u)) =
          f (hi * pow3 t + pascalComp t (0 + k) c u) := (hloop.2 k hk).2 hi c u hhi
    rw [Nat.zero_add] at h
    exact h hc hu

private theorem invLoop_append (xs ys : List InvStep) (A : List Nat) :
    invLoop (xs ++ ys) A = invLoop ys (invLoop xs A) := by
  induction xs generalizing A with
  | nil => rfl
  | cons s xs ih => simp [invLoop, ih]

theorem inversePascal_spec {r : Nat} {A : List Nat} (hr2 : 2 ≤ r) (hr14 : r ≤ 14)
    (hlen : A.length = (r - 1) + 1)
    (hhigh : ∀ k, k ≤ r - 1 → ∀ j, Nat.choose (r - 1) k * (1 <<< k) ≤ j →
      (A.getD k 0).testBit j = false) :
    let d := r - 1
    let B' := inversePascal (buildRingCtx r) A
    (∀ j, pow3 d ≤ j → B'.testBit j = false) ∧
    (∀ idx, idx < pow3 d →
      let p := pascalDecomp d idx
      B'.testBit idx = (A.getD p.1 0).testBit (p.2.1 * (1 <<< p.1) + p.2.2)) := by
  set d := r - 1
  have hd13 : d ≤ 13 := by omega
  let f : Nat → Bool := fun idx =>
    let p := pascalDecomp d idx
    (A.getD p.1 0).testBit (p.2.1 * (1 <<< p.1) + p.2.2)
  have hInit : PascalStageInv d d f A := by
    have hp0 : pow3 (d - d) = 1 := by rw [Nat.sub_self]; rfl
    refine ⟨hlen, ?_, ?_⟩
    · intro k hk j hj
      rw [hp0, Nat.one_mul] at hj
      exact hhigh k hk j hj
    · intro hi k c u hhi hk hc hu
      rw [hp0] at hhi
      have hhi0 : hi = 0 := by omega
      subst hhi0
      simp only [Nat.zero_mul, Nat.zero_add]
      dsimp only [f]
      rw [pascalDecomp_pascalComp d k c u hk hc hu]
  have hSteps : ∀ s, s ≤ d →
      PascalStageInv d (d - s) f (invLoop ((List.range s).map (mkInvStep d)) A) := by
    intro s
    induction s with
    | zero =>
        intro _
        simpa [invLoop] using hInit
    | succ s ih =>
        intro hs
        rw [List.range_succ, List.map_append, List.map_singleton, invLoop_append]
        simp only [invLoop]
        have hprev := ih (by omega)
        have hsub_eq : d - s = d - 1 - s + 1 := by omega
        rw [hsub_eq] at hprev
        have hnext := invStepExec_spec hd13 (by omega) hprev
        have hsub_eq2 : d - 1 - s = d - (s + 1) := by omega
        rw [hsub_eq2] at hnext
        exact hnext
  have hFin := hSteps d (Nat.le_refl d)
  rw [Nat.sub_self] at hFin
  unfold inversePascal
  rw [ringCtx_invSteps_eq r]
  set outL := invLoop ((List.range d).map (mkInvStep d)) A
  have hout_cons : outL = [outL.getD 0 0] := by
    have hlen1 := hFin.1
    rcases outL with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp at hlen1
    · rfl
    · simp at hlen1
  rw [hout_cons]
  dsimp only
  refine ⟨?_, ?_⟩
  · intro j hj
    have h := hFin.2.1 0 (Nat.le_refl 0) j (by simpa using hj)
    rw [hout_cons] at h
    exact h
  · intro idx hidx
    have h := hFin.2.2 idx 0 0 0 (by simpa using hidx) (Nat.le_refl 0) (by simp) (by simp)
    rw [hout_cons] at h
    simpa [pow3, pascalComp, f] using h

/-! ## 6. `ButterflyXor`, Static Matching Tries (`p = 1..7`), `evalExLayer`, & Kempe Soundness -/

/-! ### 6.1 `repUnit * M`, `parityMaskEven`, `applyGenShifts`, `evalTrie3`, & Static Tries -/

private theorem geomOr_mul_spec (P M : Nat) (hP : 0 < P) (hM : M < 2 ^ P) :
    ∀ n, geomOr P n * M < 2 ^ (n * P) ∧
      ∀ i, (geomOr P n * M).testBit i = (decide (i / P < n) && M.testBit (i % P))
  | 0 => ⟨by simp [geomOr], fun _ => by simp [geomOr]⟩
  | n + 1 => by
      obtain ⟨ih_lt, ih_bit⟩ := geomOr_mul_spec P M hP hM n
      have hg : geomOr P (n + 1) = geomOr P n + 2 ^ (n * P) := by
        rw [geomOr, or_shiftLeft_eq_add (geomOr_lt P hP n), Nat.one_mul]
      have hmul_eq : geomOr P (n + 1) * M = geomOr P n * M + M * 2 ^ (n * P) := by
        rw [hg, Nat.add_mul, Nat.mul_comm (2 ^ (n * P)) M]
      have hbound : geomOr P (n + 1) * M < 2 ^ ((n + 1) * P) := by
        have h1 : (M + 1) * 2 ^ (n * P) ≤ 2 ^ P * 2 ^ (n * P) :=
          Nat.mul_le_mul_right _ hM
        have h2 : 2 ^ P * 2 ^ (n * P) = 2 ^ ((n + 1) * P) := by
          rw [← Nat.pow_add, Nat.succ_mul, Nat.add_comm]
        have h3 : geomOr P n * M + M * 2 ^ (n * P) < (M + 1) * 2 ^ (n * P) := by
          rw [Nat.succ_mul]; omega
        rw [hmul_eq]; omega
      have hor : geomOr P (n + 1) * M = (geomOr P n * M) ||| (M <<< (n * P)) := by
        rw [hmul_eq, ← or_shiftLeft_eq_add ih_lt]
      refine ⟨hbound, fun i => ?_⟩
      rw [hor, Nat.testBit_or, ih_bit i, Nat.testBit_shiftLeft]
      by_cases hlt : i / P < n
      · have hi_lt : i < n * P := (Nat.div_lt_iff_lt_mul hP).1 hlt
        rw [decide_eq_true hlt, decide_eq_true (by omega : i / P < n + 1),
            decide_eq_false (show ¬ (i ≥ n * P) by omega),
            Bool.true_and, Bool.false_and, Bool.or_false]
      · rw [decide_eq_false hlt, Bool.false_and, Bool.false_or]
        have hge : n * P ≤ i := (Nat.le_div_iff_mul_le hP).1 (by omega)
        rw [decide_eq_true hge, Bool.true_and]
        by_cases hlt1 : i / P < n + 1
        · have hdiv_eq : i / P = n := by omega
          have hdm := Nat.div_add_mod i P
          rw [hdiv_eq, Nat.mul_comm P n] at hdm
          have hsub : i - n * P = i % P := by omega
          rw [decide_eq_true hlt1, Bool.true_and, hsub]
        · rw [decide_eq_false hlt1, Bool.false_and]
          have hge1 : (n + 1) * P ≤ i := (Nat.le_div_iff_mul_le hP).1 (by omega)
          have hsub_ge : P ≤ i - n * P := by
            rw [Nat.succ_mul] at hge1; omega
          exact DCheck.S1.testBit_ge_of_lt_pow hM hsub_ge

theorem testBit_repUnit_mul {P count M : Nat} (hP : 0 < P) (hM : M < 2 ^ P)
    (hcnt : count < 2 ^ 64) (i : Nat) :
    ((repUnit P count) * M).testBit i = (decide (i / P < count) && M.testBit (i % P)) := by
  rw [repUnit_eq_geomOr P count hP hcnt]
  exact (geomOr_mul_spec P M hP hM count).2 i

private theorem parityMaskAux_spec (validPar : Nat) (hv : validPar < 2) :
    ∀ (rem t m : Nat),
      m < 2 ^ (2 ^ t) →
      (∀ u, u < 2 ^ t → m.testBit u = decide (popcountK t u % 2 = validPar)) →
      parityMaskAux rem (2 ^ t) m < 2 ^ (2 ^ (t + rem)) ∧
      ∀ u, u < 2 ^ (t + rem) →
        (parityMaskAux rem (2 ^ t) m).testBit u = decide (popcountK (t + rem) u % 2 = validPar)
  | 0, t, m, hm_lt, hm_bit => by
      simpa [parityMaskAux] using ⟨hm_lt, hm_bit⟩
  | rem + 1, t, m, hm_lt, hm_bit => by
      set span := 2 ^ t
      have hspan_sh : 1 <<< span = 2 ^ span := by simp [Nat.shiftLeft_eq]
      set comp := ((1 <<< span) - 1) ^^^ m
      have hcomp_lt : comp < 2 ^ span := by
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        dsimp [comp]
        rw [Nat.testBit_xor, hspan_sh, Nat.testBit_two_pow_sub_one,
            decide_eq_false (by omega), DCheck.S1.testBit_ge_of_lt_pow hm_lt hj]
        rfl
      set m' := m ||| (comp <<< span)
      have hspan2 : span * 2 = 2 ^ (t + 1) := by dsimp [span]; rw [Nat.pow_succ]
      have hm'_lt : m' < 2 ^ (2 ^ (t + 1)) := by
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        rw [← hspan2] at hj
        dsimp [m']
        rw [Nat.testBit_or, Nat.testBit_shiftLeft,
            DCheck.S1.testBit_ge_of_lt_pow hm_lt (by omega), Bool.false_or]
        by_cases hge : span ≤ j
        · rw [decide_eq_true hge, Bool.true_and]
          exact DCheck.S1.testBit_ge_of_lt_pow hcomp_lt (by omega)
        · rw [decide_eq_false hge, Bool.false_and]
      have hm'_bit : ∀ u, u < 2 ^ (t + 1) →
          m'.testBit u = decide (popcountK (t + 1) u % 2 = validPar) := by
        intro u hu
        rw [← hspan2] at hu
        dsimp [m', comp]
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have hspan_eq : 1 <<< t = span := by dsimp [span]; simp [Nat.shiftLeft_eq]
        by_cases hulow : u < span
        · obtain ⟨hp0, _⟩ := popcountK_shift t u (by rw [hspan_eq]; exact hulow)
          rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false,
              hm_bit u hulow, hp0]
        · have huge : span ≤ u := by omega
          set u0 := u - span
          have husub : u0 < span := by dsimp [u0]; omega
          have hu_add : u = u0 + (1 <<< t) := by dsimp [u0]; rw [hspan_eq]; omega
          obtain ⟨_, hp1⟩ := popcountK_shift t u0 (by rw [hspan_eq]; exact husub)
          rw [DCheck.S1.testBit_ge_of_lt_pow hm_lt huge, Bool.false_or,
              decide_eq_true huge, Bool.true_and, Nat.testBit_xor, hspan_sh,
              Nat.testBit_two_pow_sub_one, decide_eq_true husub, Bool.true_xor,
              hm_bit u0 husub, show popcountK (t + 1) u = popcountK t u0 + 1 by rw [hu_add, hp1]]
          rw [Bool.eq_iff_iff]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          omega
      have ih := parityMaskAux_spec validPar hv rem (t + 1) m' hm'_lt hm'_bit
      have htot : t + 1 + rem = t + (rem + 1) := by omega
      rw [htot] at ih
      unfold parityMaskAux
      change parityMaskAux rem (span * 2) m' < _ ∧ _
      rw [hspan2]
      exact ih

theorem parityMaskEven_spec {kBits validPar : Nat} (hk : 1 ≤ kBits) (hv : validPar < 2) :
    let halfW := 1 <<< (kBits - 1)
    parityMaskEven kBits validPar < 2 ^ halfW ∧
    ∀ u, u < halfW →
      (parityMaskEven kBits validPar).testBit u = decide (popcountK (kBits - 1) u % 2 = validPar) := by
  unfold parityMaskEven
  rw [beq_false_of_ne (by omega : kBits ≠ 0)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set m0 := if validPar == 0 then 1 else 0
  have hm0_lt : m0 < 2 ^ (2 ^ 0) := by
    dsimp [m0]; rcases (show validPar = 0 ∨ validPar = 1 by omega) with rfl | rfl <;> decide
  have hm0_bit : ∀ u, u < 2 ^ 0 → m0.testBit u = decide (popcountK 0 u % 2 = validPar) := by
    intro u hu
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0
    dsimp [m0, popcountK]
    rcases (show validPar = 0 ∨ validPar = 1 by omega) with rfl | rfl <;> rfl
  have h := parityMaskAux_spec validPar hv (kBits - 1) 0 m0 hm0_lt hm0_bit
  have hhw : 1 <<< (kBits - 1) = 2 ^ (kBits - 1) := by simp [Nat.shiftLeft_eq]
  simpa [hhw] using h

private theorem xor_two_pow_false {a b : Nat} (hfalse : a.testBit b = false) :
    a ^^^ (1 <<< b) = a + (1 <<< b) := by
  have hsh : 1 <<< b = 2 ^ b := by simp [Nat.shiftLeft_eq]
  have hbp : 0 < 2 ^ b := Nat.two_pow_pos b
  have h1 := Nat.div_add_mod a (2 ^ b)
  have h2 := Nat.div_add_mod (a / 2 ^ b) 2
  set q := (a / 2 ^ b) / 2
  set d := (a / 2 ^ b) % 2
  set r := a % 2 ^ b
  have hr : r < 2 ^ b := Nat.mod_lt _ hbp
  have hd : d < 2 := Nat.mod_lt _ (by decide)
  have ha_eq : a = r + d * 2 ^ b + q * (2 * 2 ^ b) := by
    calc a = 2 ^ b * (2 * q + d) + r := by rw [h2]; exact h1.symm
      _ = r + d * 2 ^ b + q * (2 * 2 ^ b) := by ring
  have hd0 : d = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hfalse
    dsimp [d]; omega
  have h_or1 : r + (1 + 2 * q) * 2 ^ b = r ||| ((1 + 2 * q) <<< b) :=
    (or_shiftLeft_eq_add hr).symm
  have h_or0 : r + (2 * q) * 2 ^ b = r ||| ((2 * q) <<< b) :=
    (or_shiftLeft_eq_add hr).symm
  have ha0 : a = r + (2 * q) * 2 ^ b := by rw [ha_eq, hd0]; ring
  have ha1 : a + 2 ^ b = r + (1 + 2 * q) * 2 ^ b := by rw [ha0]; ring
  have hsum : a + (1 <<< b) = (a ||| (1 <<< b)) := by
    rw [hsh, ha1, h_or1]
    conv_rhs => rw [ha0, h_or0]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_shiftLeft, Nat.testBit_two_pow]
    by_cases hjb : b ≤ j
    · rw [DCheck.S1.testBit_ge_of_lt_pow hr hjb, Bool.false_or, Bool.false_or,
          decide_eq_true hjb, Bool.true_and, Bool.true_and]
      by_cases hj_eq : j = b
      · subst hj_eq
        simp [Nat.testBit_zero]
      · rw [decide_eq_false (by omega), Bool.or_false]
        cases hdiff : j - b with
        | zero => omega
        | succ m =>
            have h1q : (1 + 2 * q) / 2 = q := by omega
            have h2q : (2 * q) / 2 = q := by omega
            rw [Nat.testBit_succ, Nat.testBit_succ, h1q, h2q]
    · rw [decide_eq_false hjb, decide_eq_false (by omega)]
      simp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hsum, Nat.testBit_xor, Nat.testBit_or]
  by_cases hib : i = b
  · subst hib
    rw [hfalse, hsh, Nat.testBit_two_pow_self]; rfl
  · rw [hsh, Nat.testBit_two_pow, decide_eq_false (Ne.symm hib), Bool.xor_false, Bool.or_false]

private theorem xor_two_pow_true {a b : Nat} (htrue : a.testBit b = true) :
    1 <<< b ≤ a ∧ a ^^^ (1 <<< b) = a - (1 <<< b) := by
  have hsh : 1 <<< b = 2 ^ b := by simp [Nat.shiftLeft_eq]
  have hbp : 0 < 2 ^ b := Nat.two_pow_pos b
  have h1 := Nat.div_add_mod a (2 ^ b)
  have h2 := Nat.div_add_mod (a / 2 ^ b) 2
  set q := (a / 2 ^ b) / 2
  set d := (a / 2 ^ b) % 2
  set r := a % 2 ^ b
  have hr : r < 2 ^ b := Nat.mod_lt _ hbp
  have ha_eq : a = r + d * 2 ^ b + q * (2 * 2 ^ b) := by
    calc a = 2 ^ b * (2 * q + d) + r := by rw [h2]; exact h1.symm
      _ = r + d * 2 ^ b + q * (2 * 2 ^ b) := by ring
  have hd1 : d = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htrue
    exact htrue
  have hge : 1 <<< b ≤ a := by rw [hsh, ha_eq, hd1]; omega
  refine ⟨hge, ?_⟩
  set a' := a - (1 <<< b)
  have ha'_add : a' + (1 <<< b) = a := Nat.sub_add_cancel hge
  have ha'_false : a'.testBit b = false := by
    have ha'_eq : a' = r + (2 * q) * 2 ^ b := by
      have : q * (2 * 2 ^ b) = (2 * q) * 2 ^ b := by ring
      dsimp [a']; rw [hsh, ha_eq, hd1]; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, ha'_eq,
        Nat.add_mul_div_right _ _ hbp, Nat.div_eq_of_lt hr, Nat.zero_add]
    simp
  rw [← ha'_add, ← xor_two_pow_false ha'_false, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def bitsToMask (bs : List Nat) : Nat :=
  bs.foldl (fun acc b => acc ^^^ (1 <<< b)) 0

private theorem bitsToMask_foldl_lt {kBits : Nat} :
    ∀ (bs : List Nat) (acc : Nat),
      acc < 1 <<< kBits → (∀ b ∈ bs, b < kBits) →
      bs.foldl (fun a b => a ^^^ (1 <<< b)) acc < 1 <<< kBits
  | [], acc, hacc, _ => hacc
  | b :: bs, acc, hacc, hall => by
      have hb : b < kBits := hall b List.mem_cons_self
      have hpow : 1 <<< kBits = 2 ^ kBits := by simp [Nat.shiftLeft_eq]
      have hnext : acc ^^^ (1 <<< b) < 1 <<< kBits := by
        rw [hpow] at hacc ⊢
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        rw [Nat.testBit_xor, DCheck.S1.testBit_ge_of_lt_pow hacc hj,
            Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false (by omega)]
        rfl
      exact bitsToMask_foldl_lt bs _ hnext (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem bitsToMask_lt {kBits : Nat} {bs : List Nat} (hall : ∀ b ∈ bs, b < kBits) :
    bitsToMask bs < 1 <<< kBits := by
  have hkpos : 0 < 1 <<< kBits := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos kBits
  exact bitsToMask_foldl_lt bs 0 hkpos hall

private theorem bitsToMask_foldl_xor (bs : List Nat) (acc : Nat) :
    bs.foldl (fun a b => a ^^^ (1 <<< b)) acc = acc ^^^ bitsToMask bs := by
  unfold bitsToMask
  suffices ∀ (xs : List Nat) (a0 a1 : Nat),
      xs.foldl (fun a b => a ^^^ (1 <<< b)) (a0 ^^^ a1) =
        a0 ^^^ xs.foldl (fun a b => a ^^^ (1 <<< b)) a1 by
    simpa [Nat.xor_zero] using this bs acc 0
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons b xs ih =>
      intro a0 a1
      simp only [List.foldl_cons]
      rw [Nat.xor_assoc, ih a0 (a1 ^^^ (1 <<< b))]

private def mkMbList (kBits nBlocks : Nat) : List Nat :=
  (List.range kBits).map fun b =>
    combMask (2 * (1 <<< b)) (1 <<< b) (nBlocks <<< (kBits - 1 - b))

private theorem oneBitButterfly_spec {kBits nBlocks b y : Nat}
    (_hnb : 1 ≤ nBlocks) (htot : nBlocks * (1 <<< kBits) < 2 ^ 64) (hb : b < kBits) :
    let bw := 1 <<< b
    let mb := (mkMbList kBits nBlocks).getD b 0
    let y' := ((y &&& mb) <<< bw) ||| ((y >>> bw) &&& mb)
    (∀ j, nBlocks * (1 <<< kBits) ≤ j → y'.testBit j = false) ∧
    (∀ c u, c < nBlocks → u < 1 <<< kBits →
      y'.testBit (c * (1 <<< kBits) + u) = y.testBit (c * (1 <<< kBits) + (u ^^^ bw))) := by
  set bw := 1 <<< b
  set cnt := nBlocks <<< (kBits - 1 - b)
  have hmb_get : (mkMbList kBits nBlocks).getD b 0 = combMask (2 * bw) bw cnt := by
    dsimp [mkMbList, bw, cnt]
    have hlen : b < (List.range kBits).length := by simp [hb]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
    simp
  have hbw_pos : 1 ≤ bw := by dsimp [bw]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hcnt_mul : cnt * (2 * bw) = nBlocks * (1 <<< kBits) := by
    dsimp [cnt, bw]
    simp only [Nat.shiftLeft_eq, Nat.one_mul]
    calc nBlocks * 2 ^ (kBits - 1 - b) * (2 * 2 ^ b)
        = nBlocks * (2 ^ (kBits - 1 - b) * 2 ^ (b + 1)) := by rw [Nat.pow_succ]; ring
      _ = nBlocks * 2 ^ kBits := by rw [← Nat.pow_add]; congr 2; omega
  have hcnt_64 : cnt < 2 ^ 64 := by
    have hle : cnt * 1 ≤ cnt * (2 * bw) := Nat.mul_le_mul_left cnt (by omega)
    omega
  have hmb := testBit_combMask (2 * bw) bw cnt (by omega) (by omega) hcnt_64
  set mb := combMask (2 * bw) bw cnt
  rw [hmb_get]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [← hcnt_mul] at hj
    have hnot_j : ¬ (j / (2 * bw) < cnt ∧ j % (2 * bw) < bw) := by
      rintro ⟨hdiv_lt, _⟩
      have := (Nat.div_lt_iff_lt_mul (by omega)).1 hdiv_lt
      omega
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
        hmb j, decide_eq_false hnot_j, Bool.and_false, Bool.or_false,
        Nat.testBit_shiftLeft]
    by_cases hge : bw ≤ j
    · rw [decide_eq_true hge, Bool.true_and, Nat.testBit_and, hmb (j - bw),
          decide_eq_false, Bool.and_false]
      rintro ⟨hdiv_lt, hmod_lt⟩
      have hdm := Nat.div_add_mod (j - bw) (2 * bw)
      have hle : ((j - bw) / (2 * bw) + 1) * (2 * bw) ≤ cnt * (2 * bw) :=
        Nat.mul_le_mul_right (2 * bw) hdiv_lt
      have h1 : ((j - bw) / (2 * bw) + 1) * (2 * bw) =
          (2 * bw) * ((j - bw) / (2 * bw)) + 2 * bw := by ring
      omega
    · rw [decide_eq_false hge, Bool.false_and]
  · intro c u hc hu
    set W := 1 <<< kBits
    have hW_split : W = (2 * bw) * (1 <<< (kBits - 1 - b)) := by
      dsimp [W, bw]
      simp only [Nat.shiftLeft_eq, Nat.one_mul]
      calc 2 ^ kBits = 2 ^ (b + 1) * 2 ^ (kBits - 1 - b) := by rw [← Nat.pow_add]; congr 1; omega
        _ = (2 * 2 ^ b) * 2 ^ (kBits - 1 - b) := by rw [Nat.pow_succ]; ring
    have hdm_u := Nat.div_add_mod u (2 * bw)
    set qu := u / (2 * bw)
    set ru := u % (2 * bw)
    have hru_lt : ru < 2 * bw := Nat.mod_lt _ (by omega)
    have hqu_lt : qu < 1 <<< (kBits - 1 - b) :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.mul_comm, ← hW_split]; exact hu)
    set blk := c * (1 <<< (kBits - 1 - b)) + qu
    have hblk_lt : blk < cnt := by
      dsimp [blk, cnt]
      rw [Nat.shiftLeft_eq]
      have hle : (c + 1) * 2 ^ (kBits - 1 - b) ≤ nBlocks * 2 ^ (kBits - 1 - b) :=
        Nat.mul_le_mul_right _ hc
      have h1 : (c + 1) * 2 ^ (kBits - 1 - b) = c * 2 ^ (kBits - 1 - b) + 2 ^ (kBits - 1 - b) :=
        Nat.succ_mul _ _
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at hqu_lt ⊢
      omega
    set pos := c * W + u
    have hpos_blk : pos = ru + blk * (2 * bw) := by
      dsimp [pos, blk]; rw [hW_split, ← hdm_u]; ring
    have hdiv_pos : pos / (2 * bw) = blk := by
      rw [hpos_blk, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hru_lt, Nat.zero_add]
    have hmod_pos : pos % (2 * bw) = ru := by
      rw [hpos_blk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hru_lt]
    rw [Nat.testBit_or,
        show ((y >>> bw) &&& mb).testBit pos = (y.testBit (bw + pos) && mb.testBit pos) by
          rw [Nat.testBit_and, Nat.testBit_shiftRight],
        hmb pos, hdiv_pos, hmod_pos]
    have hbw_pow : bw = 2 ^ b := by dsimp [bw]; simp [Nat.shiftLeft_eq]
    by_cases hru_low : ru < bw
    · have hu_bit : u.testBit b = false := by
        have hu_eq : u = ru + (2 * qu) * 2 ^ b := by
          rw [← hbw_pow]; calc u = (2 * bw) * qu + ru := hdm_u.symm
            _ = ru + (2 * qu) * bw := by ring
        rw [Nat.testBit_eq_decide_div_mod_eq, hu_eq,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos b),
            Nat.div_eq_of_lt (by rw [← hbw_pow]; exact hru_low), Nat.zero_add]
        simp
      have huxor : u ^^^ bw = u + bw := xor_two_pow_false hu_bit
      rw [decide_eq_true (p := blk < cnt ∧ ru < bw) ⟨hblk_lt, hru_low⟩, Bool.and_true,
          Nat.testBit_shiftLeft]
      have hlhs_false : (decide (pos ≥ bw) && (y &&& mb).testBit (pos - bw)) = false := by
        cases hblk_c : blk with
        | zero =>
            have hp0 : pos = ru := by rw [hblk_c] at hpos_blk; simpa using hpos_blk
            rw [decide_eq_false (by omega), Bool.false_and]
        | succ b0 =>
            have hsub : pos - bw = (bw + ru) + b0 * (2 * bw) := by
              rw [hblk_c, Nat.succ_mul] at hpos_blk; omega
            have hbad : ¬ ((pos - bw) % (2 * bw) < bw) := by
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            rw [Nat.testBit_and, hmb (pos - bw),
                decide_eq_false (p := (pos - bw) / (2 * bw) < cnt ∧ (pos - bw) % (2 * bw) < bw)
                  (fun h => hbad h.2),
                Bool.and_false, Bool.and_false]
      rw [hlhs_false, Bool.false_or, huxor]
      congr 1; dsimp [pos]; omega
    · have hu_bit : u.testBit b = true := by
        have hu_eq : u = (ru - bw) + (2 * qu + 1) * 2 ^ b := by
          rw [← hbw_pow]
          have : (2 * bw) * qu + ru = (ru - bw) + (2 * qu + 1) * bw := by
            have : (2 * qu + 1) * bw = (2 * bw) * qu + bw := by ring
            omega
          rw [← hdm_u, this]
        rw [Nat.testBit_eq_decide_div_mod_eq, hu_eq,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos b),
            Nat.div_eq_of_lt (by rw [← hbw_pow]; omega), Nat.zero_add]
        have : (2 * qu + 1) % 2 = 1 := by omega
        simp [this]
      obtain ⟨hu_ge, huxor⟩ := xor_two_pow_true hu_bit
      rw [decide_eq_false (p := blk < cnt ∧ ru < bw) (fun h => hru_low h.2),
          Bool.and_false, Bool.or_false, Nat.testBit_shiftLeft]
      have hpos_ge : bw ≤ pos := by dsimp [pos]; omega
      have hsub_pos : pos - bw = (ru - bw) + blk * (2 * bw) := by omega
      have hdiv_sub : (pos - bw) / (2 * bw) = blk := by
        rw [hsub_pos, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod_sub : (pos - bw) % (2 * bw) = ru - bw := by
        rw [hsub_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [decide_eq_true hpos_ge, Bool.true_and, Nat.testBit_and, hmb (pos - bw),
          hdiv_sub, hmod_sub, decide_eq_true ⟨hblk_lt, by omega⟩, Bool.and_true, huxor]
      congr 1; dsimp [pos]; omega

theorem applyGenShifts_spec {kBits nBlocks : Nat}
    (hnb : 1 ≤ nBlocks) (htot : nBlocks * (1 <<< kBits) < 2 ^ 64) :
    ∀ (bs : List Nat) (X : Nat),
      (∀ b ∈ bs, b < kBits) →
      ∀ c u, c < nBlocks → u < 1 <<< kBits →
        (applyGenShifts X (compileGenBits (mkMbList kBits nBlocks) bs)).testBit
          (c * (1 <<< kBits) + u) =
          X.testBit (c * (1 <<< kBits) + (u ^^^ bitsToMask bs))
  | [], X, _, c, u, _, _ => by
      simp [compileGenBits, applyGenShifts, bitsToMask]
  | b :: bs, X, hall, c, u, hc, hu => by
      have hb : b < kBits := hall b List.mem_cons_self
      have hbs : ∀ x ∈ bs, x < kBits := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      unfold compileGenBits applyGenShifts
      let X1 := ((X &&& (mkMbList kBits nBlocks).getD b 0) <<< (1 <<< b)) |||
        ((X >>> (1 <<< b)) &&& (mkMbList kBits nBlocks).getD b 0)
      have ih := applyGenShifts_spec hnb htot bs X1 hbs c u hc hu
      rw [ih]
      have hm_lt : bitsToMask bs < 1 <<< kBits := bitsToMask_lt hbs
      have hu_xor_lt : u ^^^ bitsToMask bs < 1 <<< kBits := by
        have hpow : 1 <<< kBits = 2 ^ kBits := by simp [Nat.shiftLeft_eq]
        rw [hpow] at hu hm_lt ⊢
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        rw [Nat.testBit_xor, DCheck.S1.testBit_ge_of_lt_pow hu hj,
            DCheck.S1.testBit_ge_of_lt_pow hm_lt hj]
        rfl
      have h1 := (oneBitButterfly_spec (y := X) hnb htot hb).2 c (u ^^^ bitsToMask bs) hc hu_xor_lt
      dsimp only [X1]
      rw [h1]
      congr 2
      conv_rhs =>
        unfold bitsToMask
        simp only [List.foldl_cons, Nat.zero_xor]
        rw [bitsToMask_foldl_xor]
      rw [Nat.xor_comm (1 <<< b) (bitsToMask bs), Nat.xor_assoc]

mutual
private theorem evalTrieNode3_mono (X surv j : Nat) :
    ∀ (node : TrieNode3), surv.testBit j = true → (evalTrieNode3 X surv node).testBit j = true
  | .node shifts isLeaf children, h => by
      unfold evalTrieNode3
      dsimp only
      split
      · exact h
      · apply evalTrieNodes3_mono
        cases isLeaf
        · exact h
        · simp only [↓reduceIte, Nat.testBit_or, h, Bool.true_or]

private theorem evalTrieNodes3_mono (X : Nat) :
    ∀ (nodes : List TrieNode3) (surv : Nat),
      surv.testBit j = true → (evalTrieNodes3 X nodes surv).testBit j = true
  | [], _, h => h
  | node :: rest, surv, h =>
      evalTrieNodes3_mono X rest _ (evalTrieNode3_mono X surv j node h)
end

mutual
private theorem evalTrieNode3_high (N X surv : Nat)
    (hX : ∀ j, N ≤ j → X.testBit j = false)
    (hS : ∀ j, N ≤ j → surv.testBit j = false) :
    ∀ (node : TrieNode3), ∀ j, N ≤ j → (evalTrieNode3 X surv node).testBit j = false
  | .node shifts isLeaf children, j, hj => by
      unfold evalTrieNode3
      dsimp only
      split
      · exact hS j hj
      · have hxN : ∀ i, N ≤ i → (X &&& applyGenShifts X shifts).testBit i = false := by
          intro i hi; rw [Nat.testBit_and, hX i hi, Bool.false_and]
        have hs1 : ∀ i, N ≤ i →
            (if isLeaf then surv ||| (X &&& applyGenShifts X shifts) else surv).testBit i = false := by
          intro i hi
          cases isLeaf
          · exact hS i hi
          · simp only [↓reduceIte, Nat.testBit_or, hS i hi, hxN i hi, Bool.or_self]
        exact evalTrieNodes3_high N _ children _ hxN hs1 j hj

private theorem evalTrieNodes3_high (N X : Nat) :
    ∀ (nodes : List TrieNode3) (surv : Nat),
      (∀ j, N ≤ j → X.testBit j = false) →
      (∀ j, N ≤ j → surv.testBit j = false) →
      ∀ j, N ≤ j → (evalTrieNodes3 X nodes surv).testBit j = false
  | [], _surv, _, hS, j, hj => hS j hj
  | node :: rest, surv, hX, hS, j, hj =>
      evalTrieNodes3_high N X rest _ hX (evalTrieNode3_high N X surv hX hS node) j hj
end

theorem evalTrie3_high {N U : Nat} (trie : List TrieNode3)
    (hU : ∀ j, N ≤ j → U.testBit j = false) :
    ∀ j, N ≤ j → (evalTrie3 U trie).testBit j = false := by
  unfold evalTrie3
  split
  · intro j _; exact Nat.zero_testBit j
  · exact evalTrieNodes3_high N U trie 0 hU (fun j _ => Nat.zero_testBit j)

def trie2HasLeafPath : List (List Nat) → List TrieNode2 → Bool
  | [], _ => false
  | [g], nodes =>
      nodes.any fun (.node b leaf _) => eqNatList b g && leaf
  | g :: g2 :: gs, nodes =>
      nodes.any fun (.node b _ sub) => eqNatList b g && trie2HasLeafPath (g2 :: gs) sub

def xorSubMask : List (List Nat) → Nat → Nat
  | [], _ => 0
  | g :: gs, sub =>
      let rest := xorSubMask gs (sub / 2)
      if sub % 2 == 1 then rest ^^^ bitsToMask g else rest

private theorem eqNatList_eq : ∀ (a b : List Nat), eqNatList a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
      simp only [eqNatList, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, eqNatList_eq xs ys h.2]

private theorem xorSubMask_lt {kBits : Nat} :
    ∀ (path : List (List Nat)) (sub : Nat),
      (∀ gs ∈ path, ∀ b ∈ gs, b < kBits) →
      xorSubMask path sub < 1 <<< kBits
  | [], _, _ => by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos kBits
  | g :: gs, sub, hall => by
      unfold xorSubMask
      have hr := xorSubMask_lt gs (sub / 2) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hg := bitsToMask_lt (hall g List.mem_cons_self)
      dsimp only
      split
      · have hpow : 1 <<< kBits = 2 ^ kBits := by simp [Nat.shiftLeft_eq]
        rw [hpow] at hr hg ⊢
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        rw [Nat.testBit_xor, DCheck.S1.testBit_ge_of_lt_pow hr hj,
            DCheck.S1.testBit_ge_of_lt_pow hg hj]
        rfl
      · exact hr

private theorem evalTrieNodes3_elim {kBits nBlocks : Nat}
    (hnb : 1 ≤ nBlocks) (htot : nBlocks * (1 <<< kBits) < 2 ^ 64) :
    ∀ (path : List (List Nat)) (nodes : List TrieNode2) (X surv c u : Nat),
      trie2HasLeafPath path nodes = true →
      (∀ gs ∈ path, ∀ b ∈ gs, b < kBits) →
      c < nBlocks → u < 1 <<< kBits →
      (evalTrieNodes3 X (compileTrieNodes (mkMbList kBits nBlocks) nodes) surv).testBit
        (c * (1 <<< kBits) + u) = false →
      ∃ sub, sub < 1 <<< path.length ∧
        X.testBit (c * (1 <<< kBits) + (u ^^^ xorSubMask path sub)) = false
  | [], _, _, _, _, _, hpath, _, _, _, _ => by simp [trie2HasLeafPath] at hpath
  | [g], nodes, X, surv, c, u, hpath, hall, hc, hu, hfalse => by
      induction nodes generalizing surv with
      | nil => simp [trie2HasLeafPath] at hpath
      | cons nd rest ih_nodes =>
          rcases nd with ⟨b, leaf, sub⟩
          simp only [trie2HasLeafPath, List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at hpath
          simp only [compileTrieNodes, compileTrieNode, evalTrieNodes3] at hfalse
          rcases hpath with ⟨heqb, hleaf⟩ | hrest
          · have hbg : b = g := eqNatList_eq b g heqb
            subst hbg; subst hleaf
            have hsurv'_false : (evalTrieNode3 X surv
                (.node (compileGenBits (mkMbList kBits nBlocks) b) true
                  (compileTrieNodes (mkMbList kBits nBlocks) sub))).testBit
                (c * (1 <<< kBits) + u) = false := by
              cases hbit : (evalTrieNode3 X surv _).testBit (c * (1 <<< kBits) + u)
              · rfl
              · have hm := evalTrieNodes3_mono (j := c * (1 <<< kBits) + u) X
                  (compileTrieNodes (mkMbList kBits nBlocks) rest) _ hbit
                rw [hm] at hfalse; cases hfalse
            unfold evalTrieNode3 at hsurv'_false
            dsimp only at hsurv'_false
            set xNext := X &&& applyGenShifts X (compileGenBits (mkMbList kBits nBlocks) b)
            have hxNext_false : xNext.testBit (c * (1 <<< kBits) + u) = false := by
              by_cases hx0 : (xNext == 0) = true
              · rw [Nat.eq_of_beq_eq_true hx0, Nat.zero_testBit]
              · rw [ite_eq_right hx0] at hsurv'_false
                cases hbit : xNext.testBit (c * (1 <<< kBits) + u)
                · rfl
                · have hs1 : (surv ||| xNext).testBit (c * (1 <<< kBits) + u) = true := by
                    rw [Nat.testBit_or, hbit, Bool.or_true]
                  have hm := evalTrieNodes3_mono (j := c * (1 <<< kBits) + u) xNext
                    (compileTrieNodes (mkMbList kBits nBlocks) sub) (surv ||| xNext) hs1
                  simp only [↓reduceIte] at hsurv'_false
                  rw [hm] at hsurv'_false; cases hsurv'_false
            dsimp only [xNext] at hxNext_false
            rw [Nat.testBit_and, Bool.and_eq_false_iff] at hxNext_false
            rcases hxNext_false with hX0 | hy0
            · refine ⟨0, by simp, ?_⟩
              simpa [xorSubMask] using hX0
            · refine ⟨1, by simp, ?_⟩
              rw [applyGenShifts_spec hnb htot b X (hall b List.mem_cons_self) c u hc hu] at hy0
              simpa [xorSubMask] using hy0
          · exact ih_nodes _ hrest hfalse
  | g :: g2 :: gs, nodes, X, surv, c, u, hpath, hall, hc, hu, hfalse => by
      induction nodes generalizing surv with
      | nil => simp [trie2HasLeafPath] at hpath
      | cons nd rest ih_nodes =>
          rcases nd with ⟨b, leaf, sub⟩
          simp only [trie2HasLeafPath, List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at hpath
          simp only [compileTrieNodes, compileTrieNode, evalTrieNodes3] at hfalse
          rcases hpath with ⟨heqb, hsub_path⟩ | hrest
          · have hbg : b = g := eqNatList_eq b g heqb
            subst hbg
            have hsurv'_false : (evalTrieNode3 X surv
                (.node (compileGenBits (mkMbList kBits nBlocks) b) leaf
                  (compileTrieNodes (mkMbList kBits nBlocks) sub))).testBit
                (c * (1 <<< kBits) + u) = false := by
              cases hbit : (evalTrieNode3 X surv _).testBit (c * (1 <<< kBits) + u)
              · rfl
              · have hm := evalTrieNodes3_mono (j := c * (1 <<< kBits) + u) X
                  (compileTrieNodes (mkMbList kBits nBlocks) rest) _ hbit
                rw [hm] at hfalse; cases hfalse
            unfold evalTrieNode3 at hsurv'_false
            dsimp only at hsurv'_false
            set xNext := X &&& applyGenShifts X (compileGenBits (mkMbList kBits nBlocks) b)
            have hall_tail : ∀ xs ∈ (g2 :: gs), ∀ x ∈ xs, x < kBits :=
              fun xs hxs => hall xs (List.mem_cons_of_mem _ hxs)
            have hb_ok : ∀ x ∈ b, x < kBits := hall b List.mem_cons_self
            obtain ⟨sub', hsub'_lt, hxN_sub⟩ :
                ∃ sub', sub' < 1 <<< (g2 :: gs).length ∧
                  xNext.testBit (c * (1 <<< kBits) + (u ^^^ xorSubMask (g2 :: gs) sub')) = false := by
              by_cases hx0 : (xNext == 0) = true
              · refine ⟨0, ?_, ?_⟩
                · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
                · rw [Nat.eq_of_beq_eq_true hx0, Nat.zero_testBit]
              · rw [ite_eq_right hx0] at hsurv'_false
                exact evalTrieNodes3_elim hnb htot (g2 :: gs) sub xNext _ c u
                  hsub_path hall_tail hc hu hsurv'_false
            have hm_lt : xorSubMask (g2 :: gs) sub' < 1 <<< kBits :=
              xorSubMask_lt (g2 :: gs) sub' hall_tail
            have hu'_lt : u ^^^ xorSubMask (g2 :: gs) sub' < 1 <<< kBits := by
              have hpow : 1 <<< kBits = 2 ^ kBits := by simp [Nat.shiftLeft_eq]
              rw [hpow] at hu hm_lt ⊢
              apply Nat.lt_pow_two_of_testBit
              intro j hj
              rw [Nat.testBit_xor, DCheck.S1.testBit_ge_of_lt_pow hu hj,
                  DCheck.S1.testBit_ge_of_lt_pow hm_lt hj]
              rfl
            have hsh_len : 1 <<< (b :: g2 :: gs).length = 2 * (1 <<< (g2 :: gs).length) := by
              simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
            dsimp only [xNext] at hxN_sub
            rw [Nat.testBit_and, Bool.and_eq_false_iff] at hxN_sub
            rcases hxN_sub with hX0 | hy0
            · refine ⟨2 * sub', by rw [hsh_len]; omega, ?_⟩
              have hdiv2 : (2 * sub') / 2 = sub' := Nat.mul_div_right sub' (by decide)
              have hmod2 : (2 * sub') % 2 = 0 := Nat.mul_mod_right 2 sub'
              simpa [xorSubMask, hdiv2, hmod2] using hX0
            · refine ⟨2 * sub' + 1, by rw [hsh_len]; omega, ?_⟩
              rw [applyGenShifts_spec hnb htot b X hb_ok c _ hc hu'_lt] at hy0
              have hdiv2 : (2 * sub' + 1) / 2 = sub' := by omega
              have hmod2 : (2 * sub' + 1) % 2 = 1 := by omega
              simpa [xorSubMask, hdiv2, hmod2, Nat.xor_assoc] using hy0
          · exact ih_nodes _ hrest hfalse

theorem evalTrie3_elim {kBits nBlocks U c u : Nat} {nodes : List TrieNode2} {path : List (List Nat)}
    (hnb : 1 ≤ nBlocks) (htot : nBlocks * (1 <<< kBits) < 2 ^ 64)
    (hpath : trie2HasLeafPath path nodes = true)
    (hall : ∀ gs ∈ path, ∀ b ∈ gs, b < kBits)
    (hc : c < nBlocks) (hu : u < 1 <<< kBits)
    (hfalse : (evalTrie3 U (compileTrieNodes (mkMbList kBits nBlocks) nodes)).testBit
      (c * (1 <<< kBits) + u) = false) :
    ∃ sub, sub < 1 <<< path.length ∧
      U.testBit (c * (1 <<< kBits) + (u ^^^ xorSubMask path sub)) = false := by
  unfold evalTrie3 at hfalse
  by_cases hU0 : (U == 0) = true
  · refine ⟨0, ?_, ?_⟩
    · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    · rw [Nat.eq_of_beq_eq_true hU0, Nat.zero_testBit]
  · rw [ite_eq_right hU0] at hfalse
    exact evalTrieNodes3_elim hnb htot path nodes U 0 c u hpath hall hc hu hfalse

/-! ### 6.2 `evalExLayer` Soundness and Static Matching Trie Coverage (`p = 1..7`) -/

def liftValid (kEx validPar uLow : Nat) : Nat :=
  if popcountK (kEx - 1) uLow % 2 == validPar then uLow else uLow + (1 <<< (kEx - 1))

theorem liftValid_props {kEx validPar uLow : Nat}
    (hk : 1 ≤ kEx) (hv : validPar < 2) (hu : uLow < 1 <<< (kEx - 1)) :
    liftValid kEx validPar uLow < 1 <<< kEx ∧
    liftValid kEx validPar uLow % (1 <<< (kEx - 1)) = uLow ∧
    popcountK kEx (liftValid kEx validPar uLow) % 2 = validPar := by
  have hsh : 1 <<< kEx = 2 * (1 <<< (kEx - 1)) := by
    conv_lhs => rw [show kEx = (kEx - 1) + 1 by omega]
    simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
  have hkpos : 0 < 1 <<< (kEx - 1) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
  obtain ⟨hp0, hp1⟩ := popcountK_shift (kEx - 1) uLow hu
  have hk_eq : kEx - 1 + 1 = kEx := by omega
  rw [hk_eq] at hp0 hp1
  unfold liftValid
  by_cases hp : (popcountK (kEx - 1) uLow % 2 == validPar) = true
  · rw [ite_eq_left hp]
    have hpeq := Nat.eq_of_beq_eq_true hp
    exact ⟨by rw [hsh]; omega, Nat.mod_eq_of_lt hu, by rw [hp0]; exact hpeq⟩
  · rw [ite_eq_right hp]
    have hpne : popcountK (kEx - 1) uLow % 2 ≠ validPar := fun h => hp (beq_iff_eq.2 h)
    have hmod : (uLow + (1 <<< (kEx - 1))) % (1 <<< (kEx - 1)) = uLow := by
      rw [show uLow + (1 <<< (kEx - 1)) = uLow + 1 * (1 <<< (kEx - 1)) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
    exact ⟨by rw [hsh]; omega, hmod, by rw [hp1]; omega⟩

theorem liftValid_unique {kEx validPar u : Nat}
    (hk : 1 ≤ kEx) (_hv : validPar < 2) (hu : u < 1 <<< kEx)
    (hpar : popcountK kEx u % 2 = validPar) :
    liftValid kEx validPar (u % (1 <<< (kEx - 1))) = u := by
  set halfW := 1 <<< (kEx - 1)
  have hkpos : 0 < halfW := by dsimp [halfW]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
  have hsh : 1 <<< kEx = 2 * halfW := by
    conv_lhs => rw [show kEx = (kEx - 1) + 1 by omega]
    dsimp [halfW]; simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
  have hdiv_lt : u / halfW < 2 := (Nat.div_lt_iff_lt_mul hkpos).2 (by rw [← hsh]; exact hu)
  have hmod_lt : u % halfW < halfW := Nat.mod_lt _ hkpos
  have hdm := Nat.div_add_mod u halfW
  obtain ⟨hp0, hp1⟩ := popcountK_shift (kEx - 1) (u % halfW) hmod_lt
  have hk_eq : kEx - 1 + 1 = kEx := by omega
  rw [hk_eq] at hp0 hp1
  unfold liftValid
  rcases Nat.lt_succ_iff_lt_or_eq.1 hdiv_lt with hd0_lt | hd1
  · have hd0 : u / halfW = 0 := Nat.lt_one_iff.1 hd0_lt
    have hu_eq : u % halfW = u := by rw [hd0] at hdm; simpa using hdm
    have hp_low : popcountK (kEx - 1) (u % halfW) % 2 = validPar := by
      rw [← hp0, hu_eq, hpar]
    rw [ite_eq_left (beq_iff_eq.2 hp_low), hu_eq]
  · have hu_eq : u = u % halfW + halfW := by rw [hd1, Nat.mul_one] at hdm; omega
    rw [hu_eq, hp1] at hpar
    have hpne : popcountK (kEx - 1) (u % halfW) % 2 ≠ validPar := by omega
    have hbf : (popcountK (kEx - 1) (u % halfW) % 2 == validPar) = false := beq_false_of_ne hpne
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hu_eq.symm

private def mkExLayer (d p : Nat) : ExLayer :=
  let cLast := (pascalRows d).getD d []
  let kBits := 2 * p - 1
  let kEx := 2 * p
  let nEx := cLast.getD kEx 0
  let n1 := d - kEx
  let validPar := 1 - (n1 % 2)
  let pm := parityMaskEven kEx validPar
  let halfW := 1 <<< (kEx - 1)
  let fullW := 1 <<< kEx
  let qm := ((1 <<< halfW) - 1) ^^^ pm
  let ru := repUnit fullW nEx
  let pAll := ru * pm
  let qAll := ru * qm
  let packEx := buildPackSteps nEx halfW fullW
  let mbEx := (List.range kBits).map fun b =>
    combMask (2 * (1 <<< b)) (1 <<< b) (nEx <<< (kBits - 1 - b))
  let trieEx := compileTrieNodes mbEx (getStaticTrie2 p false)
  { kEx, halfW, pAll, qAll, packEx, unpackEx := packEx.reverse, trieEx }

theorem evalExLayer_spec {d p ak : Nat}
    (hd : d ≤ 13) (hp1 : 1 ≤ p) (hkEx : 2 * p ≤ d)
    (_hak_high : ∀ j, Nat.choose d (2 * p) * (1 <<< (2 * p)) ≤ j → ak.testBit j = false) :
    let ex := mkExLayer d p
    let nEx := Nat.choose d (2 * p)
    let fullW := 1 <<< (2 * p)
    let halfW := 1 <<< (2 * p - 1)
    let validPar := 1 - ((d - 2 * p) % 2)
    (∀ j, nEx * fullW ≤ j → (evalExLayer ex ak).testBit j = false) ∧
    (∀ c u, c < nEx → u < fullW → popcountK (2 * p) u % 2 = validPar →
      (evalExLayer ex ak).testBit (c * fullW + u) = false →
      ∀ path, trie2HasLeafPath path (getStaticTrie2 p false) = true →
        (∀ gs ∈ path, ∀ b ∈ gs, b < 2 * p - 1) →
        ∃ sub, sub < 1 <<< path.length ∧
          ak.testBit (c * fullW +
            liftValid (2 * p) validPar ((u % halfW) ^^^ xorSubMask path sub)) = false) := by
  set kEx := 2 * p
  set kBits := 2 * p - 1
  set nEx := Nat.choose d kEx
  set halfW := 1 <<< kBits
  set fullW := 1 <<< kEx
  set validPar := 1 - ((d - kEx) % 2)
  have hpr := (pascalRows_spec d).2 d (Nat.le_refl d)
  have hnEx_eq : ((pascalRows d).getD d []).getD kEx 0 = nEx := hpr.2 kEx
  have hnEx_pos : 1 ≤ nEx := Nat.choose_pos hkEx
  have hnEx_le : nEx ≤ 2 ^ 13 := le_trans (choose_le_two_pow d kEx) (Nat.pow_le_pow_right (by decide) hd)
  have hnEx_32 : nEx ≤ 2 ^ 32 := by omega
  have hnEx_64 : nEx < 2 ^ 64 := by omega
  have hhw_pos : 1 ≤ halfW := by dsimp [halfW]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hfw_eq : fullW = 2 * halfW := by
    dsimp [fullW, halfW]
    conv_lhs => rw [show kEx = kBits + 1 by omega]
    simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
  have hv_lt2 : validPar < 2 := by dsimp [validPar]; omega
  obtain ⟨hpm_lt, hpm_bit⟩ := parityMaskEven_spec (kBits := kEx) (validPar := validPar) (by omega) hv_lt2
  change parityMaskEven kEx validPar < 2 ^ halfW at hpm_lt
  set pm := parityMaskEven kEx validPar
  set qm := ((1 <<< halfW) - 1) ^^^ pm
  have hhw_sh : 1 <<< halfW = 2 ^ halfW := by simp [Nat.shiftLeft_eq]
  have hqm_lt : qm < 2 ^ halfW := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    dsimp [qm]
    rw [Nat.testBit_xor, hhw_sh, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega),
        DCheck.S1.testBit_ge_of_lt_pow hpm_lt hj]
    rfl
  have hpm_lt_fw : pm < 2 ^ fullW :=
    lt_of_lt_of_le hpm_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hqm_lt_fw : qm < 2 ^ fullW :=
    lt_of_lt_of_le hqm_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hpAll_bit := testBit_repUnit_mul (P := fullW) (count := nEx) (M := pm) (by omega) hpm_lt_fw hnEx_64
  have hqAll_bit := testBit_repUnit_mul (P := fullW) (count := nEx) (M := qm) (by omega) hqm_lt_fw hnEx_64
  set pAll := repUnit fullW nEx * pm
  set qAll := repUnit fullW nEx * qm
  unfold evalExLayer mkExLayer
  dsimp only
  rw [hnEx_eq]
  by_cases hak0 : (ak == 0) = true
  · rw [ite_eq_left hak0]
    refine ⟨fun j _ => Nat.zero_testBit j, ?_⟩
    intro c u _ _ _ _ path _ _
    refine ⟨0, ?_, ?_⟩
    · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    · rw [Nat.eq_of_beq_eq_true hak0, Nat.zero_testBit]
  · rw [ite_eq_right hak0]
    set uEx := (ak &&& pAll) ||| ((ak >>> halfW) &&& qAll)
    obtain ⟨hpack_in, hpack_out⟩ :=
      testBit_applyPack (nb := nEx) (W := halfW) (stride := fullW) (X := uEx)
        hhw_pos (by omega) hnEx_pos hnEx_32
    have huEx_clean : ∀ j, uEx.testBit j = true → j / fullW < nEx ∧ j % fullW < halfW := by
      intro j hj
      dsimp only [uEx] at hj
      simp only [Nat.testBit_or, Nat.testBit_and, hpAll_bit j, hqAll_bit j,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
      rcases hj with ⟨_, hdiv, hpm_j⟩ | ⟨_, hdiv, hqm_j⟩
      · refine ⟨hdiv, ?_⟩
        by_contra hge
        have hf := DCheck.S1.testBit_ge_of_lt_pow hpm_lt (i := j % fullW) (by omega)
        rw [hpm_j] at hf; cases hf
      · refine ⟨hdiv, ?_⟩
        by_contra hge
        have hf := DCheck.S1.testBit_ge_of_lt_pow hqm_lt (i := j % fullW) (by omega)
        rw [hqm_j] at hf; cases hf
    set uExPacked := applyPack (buildPackSteps nEx halfW fullW) uEx
    have huExP_high : ∀ j, nEx * halfW ≤ j → uExPacked.testBit j = false := hpack_out huEx_clean
    set mbEx := mkMbList kBits nEx
    set sExPacked := evalTrie3 uExPacked (compileTrieNodes mbEx (getStaticTrie2 p false))
    have hsExP_high : ∀ j, nEx * halfW ≤ j → sExPacked.testBit j = false :=
      evalTrie3_high _ huExP_high
    have hunpack := testBit_applyUnpack (nb := nEx) (W := halfW) (stride := fullW) (X := sExPacked)
      hhw_pos (by omega) hnEx_pos hnEx_32 hsExP_high
    set sExUnpacked := applyUnpack (buildPackSteps nEx halfW fullW).reverse sExPacked
    refine ⟨?_, ?_⟩
    · intro j hj
      change ((sExUnpacked &&& pAll) ||| ((sExUnpacked &&& qAll) <<< halfW)).testBit j = false
      rw [Nat.testBit_or, Nat.testBit_and, hpAll_bit j,
          decide_eq_false (fun h => by have := (Nat.div_lt_iff_lt_mul (by omega)).1 h; omega),
          Bool.false_and, Bool.and_false, Bool.false_or, Nat.testBit_shiftLeft]
      by_cases hge : halfW ≤ j
      · rw [decide_eq_true hge, Bool.true_and, Nat.testBit_and, hqAll_bit (j - halfW),
            Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right
        by_cases hdiv_lt : (j - halfW) / fullW < nEx
        · right
          have hdm := Nat.div_add_mod (j - halfW) fullW
          have hle : ((j - halfW) / fullW + 1) * fullW ≤ nEx * fullW :=
            Nat.mul_le_mul_right fullW hdiv_lt
          have h1 : ((j - halfW) / fullW + 1) * fullW =
              fullW * ((j - halfW) / fullW) + 2 * halfW := by rw [← hfw_eq]; ring
          exact DCheck.S1.testBit_ge_of_lt_pow hqm_lt (by omega)
        · exact Or.inl hdiv_lt
      · rw [decide_eq_false hge, Bool.false_and]
    · intro c u hc hu hpar hout_false path hpath hall
      have htot_64 : nEx * halfW < 2 ^ 64 := by
        have hhw_le : halfW ≤ 2 ^ 13 := by
          dsimp [halfW]; rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (show kBits ≤ 13 by omega)
        calc nEx * halfW ≤ 2 ^ 13 * 2 ^ 13 := Nat.mul_le_mul hnEx_le hhw_le
          _ < 2 ^ 64 := by decide
      set uLow := u % halfW
      have huLow_lt : uLow < halfW := Nat.mod_lt _ (by omega)
      have hu_lift : liftValid kEx validPar uLow = u :=
        liftValid_unique (by omega) hv_lt2 hu hpar
      have hsEx_false : sExPacked.testBit (c * halfW + uLow) = false := by
        change ((sExUnpacked &&& pAll) ||| ((sExUnpacked &&& qAll) <<< halfW)).testBit (c * fullW + u) = false at hout_false
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hout_false
        by_cases hpar_low : popcountK kBits uLow % 2 = validPar
        · have hu_eq_low : u = uLow := by
            unfold liftValid at hu_lift
            have hk_sub : kEx - 1 = kBits := by omega
            have hbeq : (popcountK (kEx - 1) uLow % 2 == validPar) = true := by
              rw [hk_sub]; exact beq_iff_eq.2 hpar_low
            rw [ite_eq_left hbeq] at hu_lift
            exact hu_lift.symm
          have h1 := hout_false.1
          rw [hu_eq_low, Nat.testBit_and, hpAll_bit (c * fullW + uLow)] at h1
          have hpos_eq : c * fullW + uLow = uLow + c * fullW := Nat.add_comm _ _
          have hdiv_pos : (c * fullW + uLow) / fullW = c := by
            rw [hpos_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmod_pos : (c * fullW + uLow) % fullW = uLow := by
            rw [hpos_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hpm_true : pm.testBit uLow = true := by
            have hk_sub : kEx - 1 = kBits := by omega
            rw [hpm_bit uLow huLow_lt, hk_sub, decide_eq_true hpar_low]
          rw [hdiv_pos, hmod_pos, decide_eq_true hc, hpm_true, Bool.true_and, Bool.and_true] at h1
          dsimp only [sExUnpacked] at h1
          rw [hunpack (c * fullW + uLow), hdiv_pos, hmod_pos, ite_eq_left ⟨hc, huLow_lt⟩] at h1
          exact h1
        · have hu_eq_high : u = uLow + halfW := by
            unfold liftValid at hu_lift
            have hk_sub : kEx - 1 = kBits := by omega
            have hbeq : (popcountK (kEx - 1) uLow % 2 == validPar) = false := by
              rw [hk_sub]; exact beq_false_of_ne hpar_low
            rw [ite_eq_right (by rw [hbeq]; decide)] at hu_lift
            exact hu_lift.symm
          have h2 := hout_false.2
          have hge_hw : halfW ≤ c * fullW + u := by rw [hu_eq_high]; omega
          have hsub_hw : c * fullW + u - halfW = c * fullW + uLow := by rw [hu_eq_high]; omega
          rw [Nat.testBit_shiftLeft, decide_eq_true hge_hw, Bool.true_and, hsub_hw,
              Nat.testBit_and, hqAll_bit (c * fullW + uLow)] at h2
          have hpos_eq : c * fullW + uLow = uLow + c * fullW := Nat.add_comm _ _
          have hdiv_pos : (c * fullW + uLow) / fullW = c := by
            rw [hpos_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmod_pos : (c * fullW + uLow) % fullW = uLow := by
            rw [hpos_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hqm_true : qm.testBit uLow = true := by
            dsimp [qm]
            have hk_sub : kEx - 1 = kBits := by omega
            rw [Nat.testBit_xor, hhw_sh, Nat.testBit_two_pow_sub_one, decide_eq_true huLow_lt,
                hpm_bit uLow huLow_lt, hk_sub, decide_eq_false hpar_low]
            rfl
          rw [hdiv_pos, hmod_pos, decide_eq_true hc, hqm_true, Bool.true_and, Bool.and_true] at h2
          dsimp only [sExUnpacked] at h2
          rw [hunpack (c * fullW + uLow), hdiv_pos, hmod_pos, ite_eq_left ⟨hc, huLow_lt⟩] at h2
          exact h2
      obtain ⟨sub, hsub_lt, huExP_false⟩ :=
        evalTrie3_elim (kBits := kBits) (nBlocks := nEx) hnEx_pos htot_64 hpath hall hc huLow_lt hsEx_false
      refine ⟨sub, hsub_lt, ?_⟩
      set uLow' := uLow ^^^ xorSubMask path sub
      have hm_lt : xorSubMask path sub < halfW := xorSubMask_lt path sub hall
      have huLow'_lt : uLow' < halfW := by
        have hpow : halfW = 2 ^ kBits := by dsimp [halfW]; simp [Nat.shiftLeft_eq]
        rw [hpow] at huLow_lt hm_lt ⊢
        apply Nat.lt_pow_two_of_testBit
        intro j hj
        rw [Nat.testBit_xor, DCheck.S1.testBit_ge_of_lt_pow huLow_lt hj,
            DCheck.S1.testBit_ge_of_lt_pow hm_lt hj]
        rfl
      dsimp only [uExPacked] at huExP_false
      rw [hpack_in c uLow' hc huLow'_lt] at huExP_false
      dsimp only [uEx] at huExP_false
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at huExP_false
      have hpos'_eq : c * fullW + uLow' = uLow' + c * fullW := Nat.add_comm _ _
      have hdiv'_pos : (c * fullW + uLow') / fullW = c := by
        rw [hpos'_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod'_pos : (c * fullW + uLow') % fullW = uLow' := by
        rw [hpos'_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hk_sub : kEx - 1 = kBits := by omega
      unfold liftValid
      rw [hk_sub]
      by_cases hp' : (popcountK kBits uLow' % 2 == validPar) = true
      · rw [ite_eq_left hp']
        have h1 := huExP_false.1
        have hpm_true : pm.testBit uLow' = true := by
          rw [hpm_bit uLow' huLow'_lt, hk_sub, decide_eq_true (Nat.eq_of_beq_eq_true hp')]
        rw [Nat.testBit_and, hpAll_bit (c * fullW + uLow'), hdiv'_pos, hmod'_pos,
            decide_eq_true hc, hpm_true, Bool.true_and, Bool.and_true] at h1
        exact h1
      · rw [ite_eq_right hp']
        have h2 := huExP_false.2
        have hqm_true : qm.testBit uLow' = true := by
          dsimp [qm]
          rw [Nat.testBit_xor, hhw_sh, Nat.testBit_two_pow_sub_one, decide_eq_true huLow'_lt,
              hpm_bit uLow' huLow'_lt, hk_sub,
              decide_eq_false (fun h => hp' (beq_iff_eq.2 h))]
          rfl
        rw [Nat.testBit_and, hqAll_bit (c * fullW + uLow'), hdiv'_pos, hmod'_pos,
            decide_eq_true hc, hqm_true, Bool.true_and, Bool.and_true,
            Nat.testBit_shiftRight, show halfW + (c * fullW + uLow') = c * fullW + (uLow' + halfW) by ring] at h2
        exact h2

def flipsArc (lab : List Nat) (s j : Nat) : Bool :=
  let g := lab.getD j 0
  (g != 0) && s.testBit (g - 1)

def flipCubeMaskList (p : Nat) (lab : List Nat) (s : Nat) : Nat :=
  (List.range (2 * p - 1)).foldl (fun acc m =>
    if flipsArc lab s ((m + 2 * p - 1) % (2 * p)) != flipsArc lab s m then
      acc ||| (1 <<< m)
    else acc) 0

private theorem testBit_foldl_or_shift (f : Nat → Bool) :
    ∀ (xs : List Nat) (acc i : Nat),
      (xs.foldl (fun a m => if f m then a ||| (1 <<< m) else a) acc).testBit i =
        (acc.testBit i || (decide (i ∈ xs) && f i))
  | [], acc, i => by simp
  | m :: ms, acc, i => by
      simp only [List.foldl_cons, List.mem_cons]
      rw [testBit_foldl_or_shift f ms _ i]
      by_cases hfm : f m = true
      · rw [ite_eq_left hfm, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases him : i = m
        · subst him; simp [hfm]
        · simp [him, Ne.symm him]
      · rw [ite_eq_right hfm]
        have hff : f m = false := Bool.eq_false_iff.2 hfm
        by_cases him : i = m
        · subst him; simp [hff]
        · simp [him]

theorem testBit_flipCubeMaskList (p : Nat) (lab : List Nat) (s m : Nat) :
    (flipCubeMaskList p lab s).testBit m =
      (decide (m < 2 * p - 1) && (flipsArc lab s ((m + 2 * p - 1) % (2 * p)) != flipsArc lab s m)) := by
  unfold flipCubeMaskList
  rw [testBit_foldl_or_shift _ (List.range (2 * p - 1)) 0 m]
  simp [List.mem_range]

theorem flipCubeMaskList_lt (p : Nat) (lab : List Nat) (s : Nat) :
    flipCubeMaskList p lab s < 1 <<< (2 * p - 1) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.lt_pow_two_of_testBit
  intro m hm
  rw [testBit_flipCubeMaskList, decide_eq_false (by omega), Bool.false_and]

theorem flipCubeMaskList_zero (p : Nat) (lab : List Nat) :
    flipCubeMaskList p lab 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [testBit_flipCubeMaskList, Nat.zero_testBit]
  simp [flipsArc]

theorem flipCubeMaskList_xor (p : Nat) (lab : List Nat) (s1 s2 : Nat) :
    flipCubeMaskList p lab (s1 ^^^ s2) = flipCubeMaskList p lab s1 ^^^ flipCubeMaskList p lab s2 := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_xor, testBit_flipCubeMaskList, testBit_flipCubeMaskList, testBit_flipCubeMaskList]
  by_cases hm : m < 2 * p - 1
  · simp only [decide_eq_true hm, Bool.true_and]
    have hfl : ∀ j, flipsArc lab (s1 ^^^ s2) j = (flipsArc lab s1 j ^^ flipsArc lab s2 j) := by
      intro j; unfold flipsArc; dsimp only
      rw [Nat.testBit_xor]
      cases (lab.getD j 0 != 0) <;> simp
    rw [hfl, hfl]
    generalize flipsArc lab s1 ((m + 2 * p - 1) % (2 * p)) = a1
    generalize flipsArc lab s2 ((m + 2 * p - 1) % (2 * p)) = a2
    generalize flipsArc lab s1 m = b1
    generalize flipsArc lab s2 m = b2
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  · simp [hm]

private def reducePair (gs : Nat × Nat) : List (Nat × Nat) → Nat × Nat
  | [] => gs
  | (b, sb) :: bs =>
      let gs' := if (gs.1 &&& natLsb b) != 0 then (gs.1 ^^^ b, gs.2 ^^^ sb) else gs
      reducePair gs' bs

private def rrefInsertPair (gs : Nat × Nat) (basis : List (Nat × Nat)) : List (Nat × Nat) :=
  let (g', s') := reducePair gs basis
  if g' == 0 then basis
  else
    let l := natLsb g'
    let basis' := basis.map fun (b, sb) => if (b &&& l) != 0 then (b ^^^ g', sb ^^^ s') else (b, sb)
    (g', s') :: basis'

private def insertSortedPairByLsb (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if natLsb x.1 <= natLsb y.1 then x :: y :: ys else y :: insertSortedPairByLsb x ys

private def sortPairsByLsb : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertSortedPairByLsb x (sortPairsByLsb xs)

def buildWitnessPairs (p : Nat) (lab : List Nat) : List (List Nat × Nat) :=
  let gens := (List.range p).map fun b0 =>
    let s := 1 <<< b0
    (flipCubeMaskList p lab s, s)
  let basis := gens.foldl (fun acc gs => rrefInsertPair gs acc) []
  (sortPairsByLsb basis).map fun (g, s) => (natToBits g, s)

def xorSubS : List (List Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (_, s) :: rest, sub =>
      let r := xorSubS rest (sub / 2)
      if sub % 2 == 1 then r ^^^ s else r

private def checkStaticTriesCover : Bool :=
  [1, 2, 3, 4, 5, 6, 7].all fun p =>
    (FastTangleExec.ncm (2 * p) (List.range (2 * p))).all fun M =>
      let lab := (FastTangleExec.arcRegions (2 * p) M).toList
      let ws := buildWitnessPairs p lab
      let path := ws.map Prod.fst
      !ws.isEmpty &&
      trie2HasLeafPath path (getStaticTrie2 p true) &&
      trie2HasLeafPath path (getStaticTrie2 p false) &&
      ws.all (fun (bits, s) =>
        bits.all (· < 2 * p - 1) && (bitsToMask bits == flipCubeMaskList p lab s)) &&
      ((List.range (1 <<< ws.length)).drop 1).all (fun sub => decide (0 < xorSubS ws sub))

private theorem checkStaticTriesCover_true : checkStaticTriesCover = true := by decide +kernel

private theorem xorSubMask_eq_flipCubeMaskList (p : Nat) (lab : List Nat) :
    ∀ (ws : List (List Nat × Nat)) (sub : Nat),
      (∀ pair ∈ ws, bitsToMask pair.1 = flipCubeMaskList p lab pair.2) →
      xorSubMask (ws.map Prod.fst) sub = flipCubeMaskList p lab (xorSubS ws sub)
  | [], _, _ => by simp [xorSubMask, xorSubS, flipCubeMaskList_zero]
  | (bits, s) :: rest, sub, hws => by
      simp only [List.map_cons, xorSubMask, xorSubS]
      have ih := xorSubMask_eq_flipCubeMaskList p lab rest (sub / 2)
        (fun pair hp => hws pair (List.mem_cons_of_mem _ hp))
      have hhead : bitsToMask bits = flipCubeMaskList p lab s :=
        hws (bits, s) List.mem_cons_self
      split
      · rw [ih, hhead, flipCubeMaskList_xor]
      · exact ih

theorem staticTries_cover_matchTable {p : Nat} {isIn0 : Bool} {lab : Array Nat}
    (hp1 : 1 ≤ p) (hp7 : p ≤ 7) (hlab : lab ∈ (DCheck.matchTableN 10)[p]!) :
    let ws := buildWitnessPairs p lab.toList
    let path := ws.map Prod.fst
    trie2HasLeafPath path (getStaticTrie2 p isIn0) = true ∧
    (∀ gs ∈ path, ∀ b ∈ gs, b < 2 * p - 1) ∧
    (∀ sub, 0 < sub → sub < 1 <<< path.length →
      0 < xorSubS ws sub ∧
      xorSubMask path sub = flipCubeMaskList p lab.toList (xorSubS ws sub)) := by
  rw [FastTangleBridge.matchTableN_eq 10] at hlab
  have hsz : p < (FastTangleExec.matchTableN 10).size := by
    simp [FastTangleExec.matchTableN]; omega
  rw [getElem!_pos _ p hsz] at hlab
  simp only [FastTangleExec.matchTableN, Array.getElem_map, Array.getElem_range,
    List.mem_toArray, List.mem_map] at hlab
  obtain ⟨M, hM, hlab_eq⟩ := hlab
  subst hlab_eq
  have hall := checkStaticTriesCover_true
  have hp_mem : p ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat) := by
    rcases (show p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold checkStaticTriesCover at hall
  rw [List.all_eq_true] at hall
  have hp_ok := hall p hp_mem
  rw [List.all_eq_true] at hp_ok
  have hlab_ok := hp_ok M hM
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hlab_ok
  rcases hlab_ok with ⟨⟨⟨⟨_, htrie_in⟩, htrie_ex⟩, hws_all⟩, hsub_pos⟩
  set labL := (FastTangleExec.arcRegions (2 * p) M).toList
  set ws := buildWitnessPairs p labL
  refine ⟨?_, ?_, ?_⟩
  · cases isIn0
    · exact htrie_ex
    · exact htrie_in
  · intro gs hgs b hb
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.1 hgs
    exact (hws_all pair hpair).1 b hb
  · intro sub hpos hlt
    rw [List.length_map] at hlt
    have hmem_drop : sub ∈ (List.range (1 <<< ws.length)).drop 1 := by
      have hr : List.range (1 <<< ws.length) = 0 :: ((List.range (1 <<< ws.length)).drop 1) := by
        have hpos_len : 0 < 1 <<< ws.length := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
        rcases hlist : List.range (1 <<< ws.length) with _ | ⟨x, xs⟩
        · have := congrArg List.length hlist; simp at this
        · have hx0 : x = 0 := by
            have := congrArg (fun l => l[0]?) hlist
            simpa using this.symm
          subst hx0; rfl
      have hmem_r : sub ∈ List.range (1 <<< ws.length) := List.mem_range.2 hlt
      rw [hr, List.mem_cons] at hmem_r
      rcases hmem_r with rfl | htail
      · omega
      · exact htail
    refine ⟨hsub_pos sub hmem_drop, ?_⟩
    exact xorSubMask_eq_flipCubeMaskList p labL ws sub (fun pair hp => (hws_all pair hp).2)

/-! ### 6.3 `flipMask` Pascal-Coordinate Bridge, `oneTheta_sound`, & `runKempeLoop_sound` -/

def xorPerm (a : Fin 4) (x : Fin 4) : Fin 4 :=
  ⟨x.val ^^^ a.val, xor_lt_four x.isLt a.isLt⟩

theorem xorPerm_bijective (a : Fin 4) : Function.Bijective (xorPerm a) := by
  refine Finite.injective_iff_bijective.1 ?_
  intro x y hxy
  have hval : x.val ^^^ a.val = y.val ^^^ a.val := congrArg Fin.val hxy
  rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩; rcases a with ⟨va, ha⟩
  dsimp only at hval
  apply Fin.ext; dsimp only
  rcases (show vx = 0 ∨ vx = 1 ∨ vx = 2 ∨ vx = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show vy = 0 ∨ vy = 1 ∨ vy = 2 ∨ vy = 3 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show va = 0 ∨ va = 1 ∨ va = 2 ∨ va = 3 by omega) with rfl | rfl | rfl | rfl <;>
  cases hval <;> rfl

private theorem array_getElem!_eq_toList_getD (arr : Array Nat) (j : Nat) :
    arr[j]! = arr.toList.getD j 0 := by
  by_cases hj : j < arr.size
  · have hlen : j < arr.toList.length := by simpa using hj
    rw [getElem!_pos arr j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    rfl
  · have hlen : arr.toList.length ≤ j := by
      rw [Array.length_toList]; omega
    rw [getElem!_neg arr j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    rfl

private theorem col_flipMask_one_eq_flipsArc (r k s : Nat) (lab : Array Nat)
    (v : Nat) (hv : v < r) :
    DCheck.col (DCheck.flipMask r k 1 lab s) v =
      if flipsArc lab.toList s (DCheck.arcOf (DCheck.transitions r k 1) v) then 1 else 0 := by
  rw [col_flipMask r k 1 s lab (by decide) v hv]
  unfold flipsArc
  dsimp only
  rw [← array_getElem!_eq_toList_getD lab (DCheck.arcOf (DCheck.transitions r k 1) v)]
  set g := lab[DCheck.arcOf (DCheck.transitions r k 1) v]!
  by_cases hg : g = 0
  · rw [hg]; simp
  · have hgb : (g != 0) = true := bne_iff_ne.2 hg
    simp [hg, hgb]

private theorem pairwise_lt_range : ∀ n, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [List.range_succ, List.pairwise_append]
      exact ⟨pairwise_lt_range n, List.pairwise_singleton _ _,
        fun a ha b hb => by simp at ha hb; omega⟩

private theorem countLt_sorted :
    ∀ (L : List Nat), L.Pairwise (· < ·) →
      ∀ m, m < L.length →
        let v := L.getD m 0
        (L.filter (· < v)).length = m ∧
        (L.filter (· < v + 1)).length = m + 1
  | [], _, m, hm => by simp at hm
  | a :: rest, hsort, 0, _ => by
      obtain ⟨ha_lt, _⟩ := List.pairwise_cons.1 hsort
      dsimp only
      simp only [List.getD_cons_zero, List.filter_cons]
      have hf0 : rest.filter (· < a) = [] :=
        List.filter_eq_nil_iff.2 (fun y hy => by simp only [decide_eq_true_eq]; have := ha_lt y hy; omega)
      have hf1 : rest.filter (· < a + 1) = [] :=
        List.filter_eq_nil_iff.2 (fun y hy => by simp only [decide_eq_true_eq]; have := ha_lt y hy; omega)
      rw [hf0, hf1]
      simp
  | a :: rest, hsort, m + 1, hm => by
      obtain ⟨ha_lt, hrest_sort⟩ := List.pairwise_cons.1 hsort
      have hm_lt : m < rest.length := by simp at hm; omega
      obtain ⟨ih0, ih1⟩ := countLt_sorted rest hrest_sort m hm_lt
      dsimp only at ih0 ih1 ⊢
      set v := rest.getD m 0
      have hv_mem : v ∈ rest := by
        dsimp [v]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
        exact List.getElem_mem hm_lt
      have hav : a < v := ha_lt v hv_mem
      simp only [List.getD_cons_succ, List.filter_cons]
      change (if decide (a < v) then a :: rest.filter (· < v) else rest.filter (· < v)).length = m + 1 ∧
        (if decide (a < v + 1) then a :: rest.filter (· < v + 1) else rest.filter (· < v + 1)).length = m + 1 + 1
      rw [decide_eq_true hav, decide_eq_true (by omega : a < v + 1)]
      simp only [↓reduceIte, List.length_cons]
      exact ⟨by omega, by omega⟩

private theorem filter_succ_eq_of_not_mem (L : List Nat) (v : Nat) (hnot : v ∉ L) :
    L.filter (· < v + 1) = L.filter (· < v) := by
  apply List.filter_congr
  intro y hy
  have hne : y ≠ v := fun h => hnot (h ▸ hy)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

private theorem transitions_codeOfIdx_one {r idx : Nat}
    (hr2 : 2 ≤ r) (_hidx : idx < pow3 (r - 1)) (hlast : colOfIdx idx (r - 1) ≠ 0) :
    let d := r - 1
    let k := codeOfIdx r idx
    let pos := nonOnePos d idx
    let kCnt := (pascalDecomp d idx).1
    (DCheck.transitions r k 1).toList =
      if kCnt % 2 = 1 then pos ++ [d] else pos := by
  dsimp only
  set d := r - 1
  set k := codeOfIdx r idx
  set pos := nonOnePos d idx
  have hr_eq : r = d + 1 := by omega
  have hprops := pascalDecomp_ring_props d idx
  have hpos_flt : pos = (List.range d).filter (fun v => stepAt idx v != 1) := hprops.2.1
  have hcol_div : colOfIdx idx d / 2 = (pascalDecomp d idx).1 % 2 := hprops.2.2.2.1
  have hcol_lt4 : colOfIdx idx d < 4 := colOfIdx_lt idx d
  unfold DCheck.transitions
  rw [Array.toList_filter, Array.toList_range, hr_eq, List.range_succ, List.filter_append]
  have hlow_flt : (List.range d).filter (fun v =>
      let x := DCheck.col k v ^^^ DCheck.col k ((v + 1) % (d + 1))
      x != 0 && x != 1) = pos := by
    rw [hpos_flt]
    apply List.filter_congr
    intro v hv
    have hvd : v < d := List.mem_range.1 hv
    have hv1 : (v + 1) % (d + 1) = v + 1 := Nat.mod_eq_of_lt (by omega)
    dsimp only
    rw [hv1, col_codeOfIdx r idx v (by omega), col_codeOfIdx r idx (v + 1) (by omega)]
    change (let x := colOfIdx idx v ^^^ (colOfIdx idx v ^^^ stepAt idx v); (x != 0 && x != 1)) =
      (stepAt idx v != 1)
    have hc4 := colOfIdx_lt idx v
    have hs1 := stepAt_pos idx v
    have hs3 := stepAt_le_three idx v
    generalize colOfIdx idx v = cv at hc4 ⊢
    generalize stepAt idx v = sv at hs1 hs3 ⊢
    rcases (show cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with rfl | rfl | rfl <;>
    rfl
  rw [hlow_flt, List.filter_singleton]
  have hd_mod : (d + 1) % (d + 1) = 0 := Nat.mod_self (d + 1)
  dsimp only
  rw [hd_mod, col_codeOfIdx r idx d (by omega), col_codeOfIdx r idx 0 (by omega)]
  have hc0 : colOfIdx idx 0 = 0 := rfl
  rw [hc0, Nat.xor_zero]
  by_cases hk_odd : (pascalDecomp d idx).1 % 2 = 1
  · rw [ite_eq_left hk_odd]
    have hcd_ge2 : colOfIdx idx d = 2 ∨ colOfIdx idx d = 3 := by omega
    rcases hcd_ge2 with h | h <;> simp [h]
  · rw [ite_eq_right hk_odd]
    have hcd1 : colOfIdx idx d = 1 := by omega
    simp [hcd1]

private theorem flipMask_pascalDecomp_spec {r idx p : Nat}
    (hr2 : 2 ≤ r) (hidx : idx < pow3 (r - 1)) (hlast : colOfIdx idx (r - 1) ≠ 0)
    (hp1 : 1 ≤ p)
    (hk_case : (pascalDecomp (r - 1) idx).1 = 2 * p - 1 ∨ (pascalDecomp (r - 1) idx).1 = 2 * p)
    (lab : Array Nat) (s : Nat) :
    let d := r - 1
    let k := codeOfIdx r idx
    let k1 := k ^^^ DCheck.flipMask r k 1 lab s
    let c0 : Fin 4 := ⟨DCheck.col k1 0, DCheck.S1.col_lt k1 0⟩
    let idx' := idxOfCode (permCode (xorPerm c0) r k1) d
    let validPar := 1 - ((d - 2 * p) % 2)
    idx' < pow3 d ∧
    colOfIdx idx' d ≠ 0 ∧
    codeOfIdx r idx' = permCode (xorPerm c0) r k1 ∧
    ((pascalDecomp d idx).1 = 2 * p - 1 →
      pascalDecomp d idx' =
        (2 * p - 1, (pascalDecomp d idx).2.1,
         (pascalDecomp d idx).2.2 ^^^ flipCubeMaskList p lab.toList s)) ∧
    ((pascalDecomp d idx).1 = 2 * p →
      pascalDecomp d idx' =
        (2 * p, (pascalDecomp d idx).2.1,
         liftValid (2 * p) validPar
           (((pascalDecomp d idx).2.2 % (1 <<< (2 * p - 1))) ^^^ flipCubeMaskList p lab.toList s))) := by
  dsimp only
  set d := r - 1
  set k := codeOfIdx r idx
  set T := DCheck.transitions r k 1
  set k1 := k ^^^ DCheck.flipMask r k 1 lab s
  let c0 : Fin 4 := ⟨DCheck.col k1 0, DCheck.S1.col_lt k1 0⟩
  set k0 := permCode (xorPerm c0) r k1
  set idx' := idxOfCode k0 d
  have hprops := pascalDecomp_ring_props d idx
  have hb := pascalDecomp_bounds d idx
  set pos := nonOnePos d idx
  rcases hdec : pascalDecomp d idx with ⟨kCnt, c, u⟩
  rw [hdec] at hprops hb hk_case
  dsimp only at hprops hb hk_case
  rcases hprops with ⟨hpos_len, hpos_flt, hu_bits, hcol_div, _⟩
  have hT_list := transitions_codeOfIdx_one hr2 hidx hlast
  change T.toList = if (pascalDecomp d idx).1 % 2 = 1 then pos ++ [d] else pos at hT_list
  rw [hdec] at hT_list
  dsimp only at hT_list
  have hpos_lt_d : ∀ y ∈ pos, y < d := by
    intro y hy
    rw [hpos_flt, List.mem_filter, List.mem_range] at hy
    exact hy.1
  have hpos_sort : pos.Pairwise (· < ·) := by
    rw [hpos_flt]
    exact (pairwise_lt_range d).filter _
  have hT_size_2p : T.size = 2 * p := by
    rw [← Array.length_toList, hT_list]
    rcases hk_case with hk_in | hk_ex
    · have hodd : kCnt % 2 = 1 := by omega
      rw [ite_eq_left hodd, List.length_append, hpos_len, List.length_singleton]; omega
    · have heven : ¬ (kCnt % 2 = 1) := by omega
      rw [ite_eq_right heven, hpos_len]; omega
  have hT_sort : T.toList.Pairwise (· < ·) := by
    rw [hT_list]
    split
    · rw [List.pairwise_append]
      exact ⟨hpos_sort, List.pairwise_singleton _ _,
        fun x hx y hy => by simp at hy; subst hy; exact hpos_lt_d x hx⟩
    · exact hpos_sort
  have harc_size_eq : ∀ v, (T.filter (· < v)).size = (T.toList.filter (· < v)).length := by
    intro v
    rw [← Array.length_toList, Array.toList_filter]
  have hk1_high : ∀ j, 2 * r ≤ j → k1.testBit j = false := by
    intro j hj
    dsimp [k1]
    rw [Nat.testBit_xor, codeOfIdx_high r idx j hj,
        DCheck.S1.flipMask_testBit r k 1 s lab (by decide) j]
    have : ¬ (j / 2 < r) := by omega
    simp [this]
  have hk0_high : ∀ j, 2 * r ≤ j → k0.testBit j = false := permCode_high (xorPerm c0) r k1
  have hk0_col : ∀ v, v < r → DCheck.col k0 v = DCheck.col k1 v ^^^ DCheck.col k1 0 := by
    intro v hv
    dsimp [k0]
    rw [col_permCode (xorPerm c0) r k1 v hv]
    rfl
  have hk0_c0 : DCheck.col k0 0 = 0 := by
    rw [hk0_col 0 (by omega), Nat.xor_self]
  have hk1_col : ∀ v, v < r →
      DCheck.col k1 v = colOfIdx idx v ^^^ (if flipsArc lab.toList s (DCheck.arcOf T v) then 1 else 0) := by
    intro v hv
    dsimp [k1]
    rw [col_xor, col_codeOfIdx r idx v hv, col_flipMask_one_eq_flipsArc r k s lab v hv]
  have hxor4_cancel : ∀ a b x y : Nat, a < 4 → b < 4 → x < 4 → y < 4 →
      (a ^^^ x) ^^^ (b ^^^ y) = (a ^^^ b) ^^^ (x ^^^ y) := by
    intro a b x y ha hb hx hy
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rfl
  have hk0_diff : ∀ v, v < d →
      DCheck.col k0 v ^^^ DCheck.col k0 (v + 1) =
        stepAt idx v ^^^
          (if flipsArc lab.toList s (DCheck.arcOf T v) !=
              flipsArc lab.toList s (DCheck.arcOf T (v + 1)) then 1 else 0) := by
    intro v hv
    rw [hk0_col v (by omega), hk0_col (v + 1) (by omega),
        hxor4_cancel _ _ _ _ (DCheck.S1.col_lt k1 v) (DCheck.S1.col_lt k1 (v + 1))
          (DCheck.S1.col_lt k1 0) (DCheck.S1.col_lt k1 0),
        Nat.xor_self, Nat.xor_zero,
        hk1_col v (by omega), hk1_col (v + 1) (by omega)]
    have hc4 := colOfIdx_lt idx v
    have hs1 := stepAt_pos idx v
    have hs3 := stepAt_le_three idx v
    change (colOfIdx idx v ^^^ _) ^^^ ((colOfIdx idx v ^^^ stepAt idx v) ^^^ _) = _
    generalize flipsArc lab.toList s (DCheck.arcOf T v) = fv
    generalize flipsArc lab.toList s (DCheck.arcOf T (v + 1)) = fw
    generalize colOfIdx idx v = cv at hc4 ⊢
    generalize stepAt idx v = sv at hs1 hs3 ⊢
    cases fv <;> cases fw <;>
    rcases (show cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with rfl | rfl | rfl <;>
    rfl
  have harc_eq_of_step1 : ∀ v, v < d → stepAt idx v = 1 →
      DCheck.arcOf T (v + 1) = DCheck.arcOf T v := by
    intro v hv hs1
    have hv_not_pos : v ∉ pos := by
      rw [hpos_flt, List.mem_filter]
      rintro ⟨_, hne1⟩
      rw [hs1] at hne1; cases hne1
    have hv_not_T : v ∉ T.toList := by
      rw [hT_list]
      split
      · rw [List.mem_append, List.mem_singleton]
        rintro (hp | rfl)
        · exact hv_not_pos hp
        · omega
      · exact hv_not_pos
    unfold DCheck.arcOf
    rw [harc_size_eq (v + 1), harc_size_eq v, filter_succ_eq_of_not_mem T.toList v hv_not_T]
  have hk0_step_ne : ∀ v, v + 1 < r → DCheck.col k0 v ≠ DCheck.col k0 (v + 1) := by
    intro v hv1
    have hvd : v < d := by omega
    intro heq
    have hdiff := hk0_diff v hvd
    rw [heq, Nat.xor_self] at hdiff
    have hs1 := stepAt_pos idx v
    have hs3 := stepAt_le_three idx v
    by_cases hs_eq1 : stepAt idx v = 1
    · rw [hs_eq1, harc_eq_of_step1 v hvd hs_eq1] at hdiff
      simp at hdiff
    · generalize (flipsArc lab.toList s (DCheck.arcOf T v) !=
          flipsArc lab.toList s (DCheck.arcOf T (v + 1))) = b at hdiff
      rcases (show stepAt idx v = 2 ∨ stepAt idx v = 3 by omega) with hs | hs <;>
      cases b <;> (rw [hs] at hdiff; cases hdiff)
  have hidx'_lt : idx' < pow3 d :=
    idxOfCode_lt k0 d (fun v hv => hk0_step_ne v (by omega))
  have hk0_code : codeOfIdx r idx' = k0 :=
    codeOfIdx_idxOfCode hk0_c0 hk0_high hk0_step_ne
  have hstep_idx' : ∀ v, v < d →
      stepAt idx' v =
        stepAt idx v ^^^
          (if flipsArc lab.toList s (DCheck.arcOf T v) !=
              flipsArc lab.toList s (DCheck.arcOf T (v + 1)) then 1 else 0) := by
    intro v hv
    rw [stepAt_idxOfCode k0 d (fun t ht => hk0_step_ne t (by omega)) v hv]
    exact hk0_diff v hv
  have hsame_1 : ∀ v, v < d → (stepAt idx' v = 1 ↔ stepAt idx v = 1) := by
    intro v hv
    rw [hstep_idx' v hv]
    constructor
    · intro h
      by_contra hne1
      have hs1 := stepAt_pos idx v
      have hs3 := stepAt_le_three idx v
      generalize (flipsArc lab.toList s (DCheck.arcOf T v) !=
          flipsArc lab.toList s (DCheck.arcOf T (v + 1))) = b at h
      rcases (show stepAt idx v = 2 ∨ stepAt idx v = 3 by omega) with hs | hs <;>
      cases b <;> (rw [hs] at h; cases h)
    · intro hs1
      rw [hs1, harc_eq_of_step1 v hv hs1]
      simp
  obtain ⟨hk_eq_k', hc_eq_c'⟩ := pascalDecomp_same_kc d idx' idx hsame_1
  rw [hdec] at hk_eq_k' hc_eq_c'
  dsimp only at hk_eq_k' hc_eq_c'
  have hlast'_ne0 : colOfIdx idx' d ≠ 0 := by
    rw [colOfIdx_idxOfCode hk0_c0 hk0_step_ne d (by omega),
        hk0_col d (by omega), hk1_col d (by omega), hk1_col 0 (by omega)]
    have hc0_z : colOfIdx idx 0 = 0 := rfl
    rw [hc0_z, Nat.zero_xor]
    have hcd4 := colOfIdx_lt idx d
    by_cases hcd1 : colOfIdx idx d = 1
    · have heven : kCnt % 2 = 0 := by rw [← hcol_div, hcd1]
      have hT_pos : T.toList = pos := by
        rw [hT_list, ite_eq_right (by omega)]
      have hflt_d : T.toList.filter (· < d) = T.toList :=
        List.filter_eq_self.2 (fun y hy => by rw [hT_pos] at hy; exact decide_eq_true (hpos_lt_d y hy))
      have hflt_0 : T.toList.filter (· < 0) = [] :=
        List.filter_eq_nil_iff.2 (fun y _ => by simp)
      have harc_d0 : DCheck.arcOf T d = DCheck.arcOf T 0 := by
        unfold DCheck.arcOf
        rw [harc_size_eq d, harc_size_eq 0, hflt_d, hflt_0, Array.length_toList,
            List.length_nil, Nat.zero_add, hT_size_2p]
        have h1 : 2 * p + 2 * p - 1 = (2 * p - 1) + 1 * (2 * p) := by omega
        rw [h1, Nat.add_mul_mod_self_right]
      rw [hcd1, harc_d0]
      cases flipsArc lab.toList s (DCheck.arcOf T 0) <;> decide
    · generalize flipsArc lab.toList s (DCheck.arcOf T d) = fd
      generalize flipsArc lab.toList s (DCheck.arcOf T 0) = f0
      rcases (show colOfIdx idx d = 2 ∨ colOfIdx idx d = 3 by omega) with hcd | hcd <;>
      cases fd <;> cases f0 <;> (rw [hcd]; decide)
  have hprops' := pascalDecomp_ring_props d idx'
  have hb' := pascalDecomp_bounds d idx'
  rcases hdec' : pascalDecomp d idx' with ⟨kCnt', c', u'⟩
  rw [hdec'] at hprops' hb' hk_eq_k' hc_eq_c'
  dsimp only at hprops' hb' hk_eq_k' hc_eq_c'
  subst hk_eq_k'; subst hc_eq_c'
  rcases hprops' with ⟨_, hpos'_flt, hu'_bits, hcol'_div, hcol'_mod⟩
  have hpos'_eq : nonOnePos d idx' = pos := by
    rw [hpos'_flt, hpos_flt]
    apply List.filter_congr
    intro v hv
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    exact not_congr (hsame_1 v (List.mem_range.1 hv))
  rw [hpos'_eq] at hu'_bits
  have hu'_bit_low : ∀ m, m < 2 * p - 1 →
      u'.testBit m = (u.testBit m ^^ (flipCubeMaskList p lab.toList s).testBit m) := by
    intro m hm
    have hm_k : m < kCnt' := by rcases hk_case with h | h <;> omega
    have hm_T : m < T.toList.length := by rw [Array.length_toList, hT_size_2p]; omega
    have hv_eq_T : T.toList.getD m 0 = pos.getD m 0 := by
      rw [hT_list]
      split
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
      · rfl
    obtain ⟨hcnt0, hcnt1⟩ := countLt_sorted T.toList hT_sort m hm_T
    rw [hv_eq_T] at hcnt0 hcnt1
    set v := pos.getD m 0
    have hv_lt_d : v < d := by
      have hv_mem : v ∈ pos := by
        dsimp [v]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem (by omega)
      exact hpos_lt_d v hv_mem
    have hv_step_ne1 : stepAt idx v ≠ 1 := by
      have hv_mem : v ∈ pos := by
        dsimp [v]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem (by omega)
      rw [hpos_flt, List.mem_filter, bne_iff_ne] at hv_mem
      exact hv_mem.2
    have harc_v : DCheck.arcOf T v = (m + 2 * p - 1) % (2 * p) := by
      unfold DCheck.arcOf
      rw [harc_size_eq v, hcnt0, hT_size_2p]
    have harc_v1 : DCheck.arcOf T (v + 1) = m := by
      unfold DCheck.arcOf
      rw [harc_size_eq (v + 1), hcnt1, hT_size_2p]
      have h1 : m + 1 + 2 * p - 1 = m + 1 * (2 * p) := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hu'_bits m hm_k, hu_bits m hm_k, testBit_flipCubeMaskList, decide_eq_true hm, Bool.true_and,
        show pos.getD m 0 = v from rfl, hstep_idx' v hv_lt_d, harc_v, harc_v1]
    have hs1 := stepAt_pos idx v
    have hs3 := stepAt_le_three idx v
    generalize flipsArc lab.toList s ((m + 2 * p - 1) % (2 * p)) = fa
    generalize flipsArc lab.toList s m = fb
    rcases (show stepAt idx v = 2 ∨ stepAt idx v = 3 by omega) with hs | hs <;>
    cases fa <;> cases fb <;> (rw [hs]; rfl)
  dsimp only
  refine ⟨hidx'_lt, hlast'_ne0, hk0_code, ?_, ?_⟩
  · intro hk_in
    subst hk_in
    congr 2
    apply Nat.eq_of_testBit_eq
    intro m
    by_cases hm : m < 2 * p - 1
    · rw [Nat.testBit_xor, hu'_bit_low m hm]
    · have hpow : 1 <<< (2 * p - 1) = 2 ^ (2 * p - 1) := by simp [Nat.shiftLeft_eq]
      have hu'_lt2 : u' < 2 ^ (2 * p - 1) := by rw [← hpow]; exact hb'.2.2
      have hu_lt2 : u < 2 ^ (2 * p - 1) := by rw [← hpow]; exact hb.2.2
      have hfm_lt2 : flipCubeMaskList p lab.toList s < 2 ^ (2 * p - 1) := by
        rw [← hpow]; exact flipCubeMaskList_lt p lab.toList s
      rw [Nat.testBit_xor,
          DCheck.S1.testBit_ge_of_lt_pow hu'_lt2 (by omega),
          DCheck.S1.testBit_ge_of_lt_pow hu_lt2 (by omega),
          DCheck.S1.testBit_ge_of_lt_pow hfm_lt2 (by omega)]
      rfl
  · intro hk_ex
    subst hk_ex
    congr 2
    set halfW := 1 <<< (2 * p - 1)
    set validPar := 1 - ((d - 2 * p) % 2)
    have hpow_hw : halfW = 2 ^ (2 * p - 1) := by dsimp [halfW]; simp [Nat.shiftLeft_eq]
    have hu'_mod_eq : u' % halfW = (u % halfW) ^^^ flipCubeMaskList p lab.toList s := by
      apply Nat.eq_of_testBit_eq
      intro m
      rw [Nat.testBit_xor, hpow_hw, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hm : m < 2 * p - 1
      · rw [decide_eq_true hm, Bool.true_and, Bool.true_and, hu'_bit_low m hm]
      · have hfm_lt2 : flipCubeMaskList p lab.toList s < 2 ^ (2 * p - 1) := by
          rw [← hpow_hw]; exact flipCubeMaskList_lt p lab.toList s
        rw [decide_eq_false hm, Bool.false_and, Bool.false_and,
            DCheck.S1.testBit_ge_of_lt_pow hfm_lt2 (by omega)]
        rfl
    have hcol'_1 : colOfIdx idx' d = 1 := by
      have hc4 := colOfIdx_lt idx' d
      have hdiv0 : colOfIdx idx' d / 2 = 0 := by rw [hcol'_div]; omega
      omega
    have hpar' : popcountK (2 * p) u' % 2 = validPar := by
      rw [hcol'_1] at hcol'_mod
      dsimp [validPar]
      omega
    have hlift := liftValid_unique (kEx := 2 * p) (validPar := validPar) (u := u')
      (by omega) (by dsimp [validPar]; omega) hb'.2.2 hpar'
    have hsub_eq : 2 * p - 1 = (2 * p) - 1 := rfl
    change u' = liftValid (2 * p) validPar ((u % halfW) ^^^ flipCubeMaskList p lab.toList s)
    rw [← hu'_mod_eq]
    exact hlift.symm

private def mkPLayer (d p0 : Nat) : PLayer :=
  let cLast := (pascalRows d).getD d []
  let p := p0 + 1
  let kBits := 2 * p - 1
  let kIn := 2 * p - 1
  let nIn := cLast.getD kIn 0
  let mbIn := (List.range kBits).map fun b =>
    combMask (2 * (1 <<< b)) (1 <<< b) (nIn <<< (kBits - 1 - b))
  let trieIn := compileTrieNodes mbIn (getStaticTrie2 p true)
  let kEx := 2 * p
  let exOpt := if kEx <= d then some (mkExLayer d p) else none
  { kIn, trieIn, exOpt }

private theorem ringCtx_pLayers_eq (r : Nat) :
    (buildRingCtx r).pLayers = (List.range (r / 2)).map (mkPLayer (r - 1)) := rfl

private theorem oneThetaLayers_loop :
    ∀ (cnt off d : Nat) (A : List Nat),
      d ≤ 13 →
      A.length = d + 1 →
      off + cnt = (d + 1) / 2 →
      2 * off ≤ d →
      (∀ k, k ≤ d → ∀ j, Nat.choose d k * (1 <<< k) ≤ j → (A.getD k 0).testBit j = false) →
      let out := oneThetaLayers ((List.range cnt).map (fun i => mkPLayer d (off + i))) (A.drop (2 * off + 1))
      out.length = d - 2 * off ∧
      (∀ m, m < d - 2 * off →
        let k := 2 * off + 1 + m
        (∀ j, Nat.choose d k * (1 <<< k) ≤ j → (out.getD m 0).testBit j = false) ∧
        (m % 2 = 0 →
          out.getD m 0 =
            evalTrie3 (A.getD k 0)
              (compileTrieNodes (mkMbList k (Nat.choose d k)) (getStaticTrie2 (off + m / 2 + 1) true))) ∧
        (m % 2 = 1 →
          out.getD m 0 = evalExLayer (mkExLayer d (off + m / 2 + 1)) (A.getD k 0)))
  | 0, off, d, _, _, _, hsum, hoff_le, _ => by
      have hd_eq : d = 2 * off := by omega
      simp only [List.range_zero, List.map_nil, oneThetaLayers, List.length_nil]
      exact ⟨by omega, fun m hm => by omega⟩
  | cnt' + 1, off, d, A, hd13, hAlen, hsum, _, hA_high => by
      set p := off + 1
      set kIn := 2 * p - 1
      set kEx := 2 * p
      have hkIn_eq : kIn = 2 * off + 1 := by dsimp [kIn, p]; omega
      have hkEx_eq : kEx = 2 * off + 2 := by dsimp [kEx, p]; omega
      have hkIn_le : kIn ≤ d := by omega
      have hpr := (pascalRows_spec d).2 d (Nat.le_refl d)
      have hnIn_eq : ((pascalRows d).getD d []).getD kIn 0 = Nat.choose d kIn := hpr.2 kIn
      have hlayer_cons : (List.range (cnt' + 1)).map (fun i => mkPLayer d (off + i)) =
          mkPLayer d off :: (List.range cnt').map (fun i => mkPLayer d ((off + 1) + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
        congr 1; apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]; congr 1; omega
      have hdrop1 : A.drop (2 * off + 1) = A.getD kIn 0 :: A.drop (2 * off + 2) := by
        rw [hkIn_eq]; exact list_drop_succ A (2 * off + 1) (by omega)
      have htrieIn_eq : (mkPLayer d off).trieIn =
          compileTrieNodes (mkMbList kIn (Nat.choose d kIn)) (getStaticTrie2 p true) := by
        dsimp [mkPLayer, mkMbList, p, kIn]
        rw [hnIn_eq]
      have hsIn_high : ∀ j, Nat.choose d kIn * (1 <<< kIn) ≤ j →
          (evalTrie3 (A.getD kIn 0) (mkPLayer d off).trieIn).testBit j = false :=
        evalTrie3_high _ (hA_high kIn hkIn_le)
      by_cases hkEx_le : kEx ≤ d
      · have hexOpt_some : (mkPLayer d off).exOpt = some (mkExLayer d p) := by
          dsimp only [mkPLayer]
          exact ite_eq_left hkEx_le
        have hdrop2 : A.drop (2 * off + 2) = A.getD kEx 0 :: A.drop (2 * (off + 1) + 1) := by
          have h1 := list_drop_succ A (2 * off + 2) (by omega)
          rw [hkEx_eq, show 2 * (off + 1) + 1 = 2 * off + 3 by omega]
          exact h1
        have hex_high : ∀ j, Nat.choose d kEx * (1 <<< kEx) ≤ j →
            (evalExLayer (mkExLayer d p) (A.getD kEx 0)).testBit j = false :=
          (evalExLayer_spec hd13 (p := p) (by dsimp [p]; omega) hkEx_le (hA_high kEx hkEx_le)).1
        have ih := oneThetaLayers_loop cnt' (off + 1) d A hd13 hAlen (by omega) (by dsimp [kEx, p] at hkEx_le; omega) hA_high
        dsimp only at ih
        rw [hlayer_cons, hdrop1, hdrop2]
        simp only [oneThetaLayers]
        rw [hexOpt_some]
        set sIn := evalTrie3 (A.getD kIn 0) (mkPLayer d off).trieIn
        set sEx := evalExLayer (mkExLayer d p) (A.getD kEx 0)
        set tail := oneThetaLayers ((List.range cnt').map (fun i => mkPLayer d ((off + 1) + i)))
          (A.drop (2 * (off + 1) + 1))
        change (sIn :: sEx :: tail).length = d - 2 * off ∧ _
        refine ⟨by rw [List.length_cons, List.length_cons, ih.1]; omega, fun m hm => ?_⟩
        rcases m with _ | ⟨_ | m'⟩
        · simp only [Nat.add_zero, List.getD_cons_zero]
          refine ⟨by rw [← hkIn_eq]; exact hsIn_high, fun _ => ?_, fun h => by omega⟩
          dsimp [sIn]; rw [htrieIn_eq, hkIn_eq]
        · simp only [List.getD_cons_succ, List.getD_cons_zero, show 2 * off + 1 + 1 = kEx by omega]
          refine ⟨hex_high, fun h => by omega, fun _ => ?_⟩
          dsimp [sEx, p]
        · simp only [List.getD_cons_succ]
          have hm' := ih.2 m' (by omega)
          have hk_eq : 2 * off + 1 + (m' + 2) = 2 * (off + 1) + 1 + m' := by omega
          have hp_eq : off + (m' + 2) / 2 + 1 = (off + 1) + m' / 2 + 1 := by omega
          have hmod_eq : (m' + 2) % 2 = m' % 2 := by omega
          rw [hk_eq, hp_eq, hmod_eq]
          exact hm'
      · have hcnt0 : cnt' = 0 := by dsimp [kEx, p] at hkEx_le; omega
        subst hcnt0
        have hd_eq : d = 2 * off + 1 := by dsimp [kEx, p] at hkEx_le; omega
        have hexOpt_none : (mkPLayer d off).exOpt = none := by
          dsimp only [mkPLayer]
          exact ite_eq_right hkEx_le
        have hdrop2_nil : A.drop (2 * off + 2) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hlayer_cons, hdrop1, hdrop2_nil]
        simp only [List.range_zero, List.map_nil, oneThetaLayers]
        rw [hexOpt_none]
        set sIn := evalTrie3 (A.getD kIn 0) (mkPLayer d off).trieIn
        change [sIn].length = d - 2 * off ∧ _
        refine ⟨by simp only [List.length_singleton]; omega, fun m hm => ?_⟩
        have hm0 : m = 0 := by omega
        subst hm0
        simp only [Nat.add_zero, List.getD_cons_zero]
        refine ⟨by rw [← hkIn_eq]; exact hsIn_high, fun _ => ?_, fun h => by omega⟩
        dsimp [sIn]; rw [htrieIn_eq, hkIn_eq]

private theorem xorSubMask_zero : ∀ (path : List (List Nat)), xorSubMask path 0 = 0
  | [] => rfl
  | _ :: gs => by simp [xorSubMask, xorSubMask_zero gs]

theorem oneTheta_sound {cf : DCheck.Conf} {B : Nat}
    (hr2 : 2 ≤ cf.r) (hr14 : cf.r ≤ 14)
    (hrr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r)
    (hB_high : ∀ j, pow3 (cf.r - 1) ≤ j → B.testBit j = false)
    (hB_good : ∀ j, j < pow3 (cf.r - 1) → colOfIdx j (cf.r - 1) ≠ 0 → B.testBit j = false →
      DCheck.GoodT (DCheck.matchTableN 10) cf (codeOfIdx cf.r j)) :
    let B1 := oneTheta (buildRingCtx cf.r) B
    (∀ j, pow3 (cf.r - 1) ≤ j → B1.testBit j = false) ∧
    (∀ idx, idx < pow3 (cf.r - 1) → colOfIdx idx (cf.r - 1) ≠ 0 → B1.testBit idx = false →
      DCheck.GoodT (DCheck.matchTableN 10) cf (codeOfIdx cf.r idx)) := by
  set r := cf.r
  set d := r - 1
  have hd13 : d ≤ 13 := by omega
  obtain ⟨hA_len, hA_high, hA_val⟩ := forwardPascal_spec hr2 hr14 hB_high
  set A := forwardPascal (buildRingCtx r) B
  have hA_cons : A = A.getD 0 0 :: A.drop 1 := by
    have hpos : 0 < A.length := by rw [hA_len]; omega
    rcases A with _ | ⟨a0, as⟩
    · simp at hpos
    · rfl
  have hpLayers_eq : (buildRingCtx r).pLayers =
      (List.range (r / 2)).map (fun i => mkPLayer d (0 + i)) := by
    rw [ringCtx_pLayers_eq]
    apply List.map_congr_left; intro i _; congr 1; omega
  have hl := oneThetaLayers_loop (r / 2) 0 d A hd13 hA_len
    (by omega) (by omega) hA_high
  dsimp only at hl
  rw [← hpLayers_eq, show 2 * 0 + 1 = 1 by rfl, Nat.sub_zero] at hl
  set A' := A.getD 0 0 :: oneThetaLayers (buildRingCtx r).pLayers (A.drop 1)
  have hA'_len : A'.length = d + 1 := by
    dsimp [A']; rw [hl.1]
  have hA'_high : ∀ k, k ≤ d → ∀ j, Nat.choose d k * (1 <<< k) ≤ j → (A'.getD k 0).testBit j = false := by
    intro k hk
    cases k with
    | zero => exact hA_high 0 (Nat.zero_le d)
    | succ m =>
        dsimp [A']
        simp only [List.getD_cons_succ]
        have hm := (hl.2 m (by omega)).1
        simpa [show 2 * 0 + 1 + m = m + 1 by omega] using hm
  obtain ⟨hB1_high, hB1_val⟩ := inversePascal_spec hr2 hr14 hA'_len hA'_high
  have honeTheta_eq : oneTheta (buildRingCtx r) B = inversePascal (buildRingCtx r) A' := by
    unfold oneTheta
    change (match A with | [] => 0 | a0 :: aTail => inversePascal (buildRingCtx r) (a0 :: oneThetaLayers _ aTail)) = _
    conv_lhs => rw [hA_cons]
  rw [honeTheta_eq]
  refine ⟨hB1_high, ?_⟩
  intro idx hidx hlast hB1_false
  by_cases hB0 : B.testBit idx = false
  · exact hB_good idx hidx hlast hB0
  · have hB_true : B.testBit idx = true := Bool.eq_true_of_not_eq_false hB0
    have hinv_idx := hB1_val idx hidx
    dsimp only at hinv_idx
    rw [hB1_false] at hinv_idx
    have hA'_false : (let p0 := pascalDecomp d idx; (A'.getD p0.1 0).testBit (p0.2.1 * (1 <<< p0.1) + p0.2.2)) = false :=
      hinv_idx.symm
    have hcomp_idx := pascalComp_pascalDecomp d idx hidx
    have hb := pascalDecomp_bounds d idx
    have hprops := pascalDecomp_ring_props d idx
    rcases hdec : pascalDecomp d idx with ⟨kCnt, c, u⟩
    rw [hdec] at hA'_false hcomp_idx hb hprops
    dsimp only at hA'_false hcomp_idx hb hprops
    have hkCnt_pos : 1 ≤ kCnt := by
      by_contra hk0
      have hk_z : kCnt = 0 := by omega
      subst hk_z
      have hc0 : c = 0 := by simp at hb; omega
      have hu0 : u = 0 := by simp at hb; omega
      subst hc0; subst hu0
      dsimp [A'] at hA'_false
      have hB_eq := hA_val 0 0 0 (Nat.zero_le d) (by simp) (by simp)
      rw [hcomp_idx] at hB_eq
      simp only [List.getD_cons_zero, Nat.zero_mul, Nat.add_zero] at hA'_false hB_eq
      rw [hA'_false] at hB_eq
      rw [← hB_eq] at hB_true; cases hB_true
    set p := (kCnt + 1) / 2
    have hp1 : 1 ≤ p := by dsimp [p]; omega
    have hp7 : p ≤ 7 := by dsimp [p]; omega
    have hk_case : kCnt = 2 * p - 1 ∨ kCnt = 2 * p := by dsimp [p]; omega
    set k := codeOfIdx r idx
    have hT_size : (DCheck.transitions r k 1).size = 2 * p := by
      rw [← Array.length_toList, transitions_codeOfIdx_one hr2 hidx hlast, hdec]
      dsimp only
      rcases hk_case with hk_in | hk_ex
      · have hodd : kCnt % 2 = 1 := by omega
        rw [ite_eq_left hodd, List.length_append, hprops.1, List.length_singleton]; omega
      · have heven : ¬ (kCnt % 2 = 1) := by omega
        rw [ite_eq_right heven, hprops.1]; omega
    have hT_div : (DCheck.transitions r k 1).size / 2 = p := by rw [hT_size]; omega
    have hex : ∀ lab ∈ (DCheck.matchTableN 10)[p]!,
        ∃ s, 0 < s ∧ DCheck.GoodT (DCheck.matchTableN 10) cf
          (DCheck.canon r (k ^^^ DCheck.flipMask r k 1 lab s)) := by
      intro lab hlab
      rcases hk_case with hk_in | hk_ex
      · obtain ⟨hpath, hall, hsub_spec⟩ :=
          staticTries_cover_matchTable (p := p) (isIn0 := true) (lab := lab) hp1 hp7 hlab
        set ws := buildWitnessPairs p lab.toList
        set path := ws.map Prod.fst
        have hA'_in : A'.getD kCnt 0 =
            evalTrie3 (A.getD kCnt 0)
              (compileTrieNodes (mkMbList kCnt (Nat.choose d kCnt)) (getStaticTrie2 p true)) := by
          have hm : kCnt = (kCnt - 1) + 1 := by omega
          conv_lhs => rw [hm]; dsimp only [A', List.getD_cons_succ]
          have hlay := (hl.2 (kCnt - 1) (by omega)).2.1 (by omega)
          have hp_eq : 0 + (kCnt - 1) / 2 + 1 = p := by dsimp [p]; omega
          have hk_eq : 2 * 0 + 1 + (kCnt - 1) = kCnt := by omega
          rw [hk_eq, hp_eq] at hlay
          exact hlay
        rw [hA'_in] at hA'_false
        have hnB_pos : 1 ≤ Nat.choose d kCnt := Nat.choose_pos hb.1
        have htot_64 : Nat.choose d kCnt * (1 <<< kCnt) < 2 ^ 64 := by
          have h1 : Nat.choose d kCnt ≤ 2 ^ 13 :=
            le_trans (choose_le_two_pow d kCnt) (Nat.pow_le_pow_right (by decide) hd13)
          have h2 : 1 <<< kCnt ≤ 2 ^ 13 := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          calc Nat.choose d kCnt * (1 <<< kCnt) ≤ 2 ^ 13 * 2 ^ 13 := Nat.mul_le_mul h1 h2
            _ < 2 ^ 64 := by decide
        have hall' : ∀ gs ∈ path, ∀ b ∈ gs, b < kCnt := by
          rw [hk_in]; exact hall
        obtain ⟨sub, hsub_lt, hA_sub⟩ :=
          evalTrie3_elim hnB_pos htot_64 hpath hall' hb.2.1 hb.2.2 hA'_false
        have hsub_pos : 0 < sub := by
          by_contra h0
          have hz : sub = 0 := by omega
          subst hz
          rw [xorSubMask_zero, Nat.xor_zero, hA_val kCnt c u hb.1 hb.2.1 hb.2.2, hcomp_idx] at hA_sub
          rw [hA_sub] at hB_true; cases hB_true
        obtain ⟨hs_pos, hmask_eq⟩ := hsub_spec sub hsub_pos hsub_lt
        set s := xorSubS ws sub
        have hfspec := flipMask_pascalDecomp_spec hr2 hidx hlast hp1 (by rw [hdec]; exact Or.inl hk_in) lab s
        dsimp only at hfspec
        rcases hfspec with ⟨hidx'_lt, hlast', hk0_eq, hdec_in, _⟩
        have hd_in := hdec_in (by rw [hdec]; exact hk_in)
        rw [hdec] at hd_in
        dsimp only at hd_in
        set k1 := k ^^^ DCheck.flipMask r k 1 lab s
        let c0 : Fin 4 := ⟨DCheck.col k1 0, DCheck.S1.col_lt k1 0⟩
        set idx' := idxOfCode (permCode (xorPerm c0) r k1) d
        have hu'_lt : u ^^^ flipCubeMaskList p lab.toList s < 1 <<< kCnt := by
          have hb'_u := (pascalDecomp_bounds d idx').2.2
          rw [hd_in] at hb'_u; dsimp only at hb'_u; rw [hk_in]; exact hb'_u
        have hcomp' : pascalComp d kCnt c (u ^^^ flipCubeMaskList p lab.toList s) = idx' := by
          have hc' := pascalComp_pascalDecomp d idx' hidx'_lt
          rw [hd_in] at hc'; dsimp only at hc'
          rwa [hk_in]
        rw [hmask_eq, hA_val kCnt c _ hb.1 hb.2.1 hu'_lt, hcomp'] at hA_sub
        have hg' := hB_good idx' hidx'_lt hlast' hA_sub
        have hcan := GoodT_canon hrr (codeOfIdx_high r idx') hg'
        change DCheck.GoodT (DCheck.matchTableN 10) cf (DCheck.canon r (codeOfIdx r idx')) at hcan
        rw [hk0_eq, canon_permCode_eq (xorPerm c0) (xorPerm_bijective c0) r k1] at hcan
        exact ⟨s, hs_pos, hcan⟩
      · obtain ⟨hpath, hall, hsub_spec⟩ :=
          staticTries_cover_matchTable (p := p) (isIn0 := false) (lab := lab) hp1 hp7 hlab
        set ws := buildWitnessPairs p lab.toList
        set path := ws.map Prod.fst
        have hA'_ex : A'.getD kCnt 0 = evalExLayer (mkExLayer d p) (A.getD kCnt 0) := by
          have hm : kCnt = (kCnt - 1) + 1 := by omega
          conv_lhs => rw [hm]; dsimp only [A', List.getD_cons_succ]
          have hlay := (hl.2 (kCnt - 1) (by omega)).2.2 (by omega)
          have hp_eq : 0 + (kCnt - 1) / 2 + 1 = p := by dsimp [p]; omega
          have hk_eq : 2 * 0 + 1 + (kCnt - 1) = kCnt := by omega
          rw [hk_eq, hp_eq] at hlay
          exact hlay
        rw [hA'_ex] at hA'_false
        set validPar := 1 - ((d - 2 * p) % 2)
        have hcol_d_1 : colOfIdx idx d = 1 := by
          have hc4 := colOfIdx_lt idx d
          have hdiv0 : colOfIdx idx d / 2 = 0 := by rw [hprops.2.2.2.1, hk_ex]; omega
          omega
        have hu_par : popcountK (2 * p) u % 2 = validPar := by
          have hm := hprops.2.2.2.2
          rw [hcol_d_1, hk_ex] at hm
          dsimp [validPar]; omega
        have hex_spec := (evalExLayer_spec hd13 hp1 (by omega)
          (by rw [← hk_ex]; exact hA_high kCnt hb.1)).2
          c u (by rw [← hk_ex]; exact hb.2.1) (by rw [← hk_ex]; exact hb.2.2) hu_par
          (by rw [← hk_ex]; exact hA'_false) path hpath hall
        obtain ⟨sub, hsub_lt, hA_sub⟩ := hex_spec
        have hsub_pos : 0 < sub := by
          by_contra h0
          have hz : sub = 0 := by omega
          subst hz
          have hl_u : liftValid (2 * p) validPar (u % (1 <<< (2 * p - 1))) = u :=
            liftValid_unique (by omega) (by dsimp [validPar]; omega) (by rw [← hk_ex]; exact hb.2.2) hu_par
          rw [xorSubMask_zero, Nat.xor_zero, hl_u, ← hk_ex, hA_val kCnt c u hb.1 hb.2.1 hb.2.2, hcomp_idx] at hA_sub
          rw [hA_sub] at hB_true; cases hB_true
        obtain ⟨hs_pos, hmask_eq⟩ := hsub_spec sub hsub_pos hsub_lt
        set s := xorSubS ws sub
        have hfspec := flipMask_pascalDecomp_spec hr2 hidx hlast hp1 (by rw [hdec]; exact Or.inr hk_ex) lab s
        dsimp only at hfspec
        rcases hfspec with ⟨hidx'_lt, hlast', hk0_eq, _, hdec_ex⟩
        have hd_ex := hdec_ex (by rw [hdec]; exact hk_ex)
        rw [hdec] at hd_ex
        dsimp only at hd_ex
        set k1 := k ^^^ DCheck.flipMask r k 1 lab s
        let c0 : Fin 4 := ⟨DCheck.col k1 0, DCheck.S1.col_lt k1 0⟩
        set idx' := idxOfCode (permCode (xorPerm c0) r k1) d
        set u' := liftValid (2 * p) validPar ((u % (1 <<< (2 * p - 1))) ^^^ flipCubeMaskList p lab.toList s)
        have hu'_lt : u' < 1 <<< kCnt := by
          have hb'_u := (pascalDecomp_bounds d idx').2.2
          rw [hd_ex] at hb'_u; dsimp only at hb'_u; rw [hk_ex]; exact hb'_u
        have hcomp' : pascalComp d kCnt c u' = idx' := by
          have hc' := pascalComp_pascalDecomp d idx' hidx'_lt
          rw [hd_ex] at hc'; dsimp only at hc'
          rwa [hk_ex]
        rw [hmask_eq] at hA_sub
        have hA_sub' : (A.getD kCnt 0).testBit (c * (1 <<< kCnt) + u') = false := by
          simpa [hk_ex, u', validPar] using hA_sub
        rw [hA_val kCnt c u' hb.1 hb.2.1 hu'_lt, hcomp'] at hA_sub'
        have hg' := hB_good idx' hidx'_lt hlast' hA_sub'
        have hcan := GoodT_canon hrr (codeOfIdx_high r idx') hg'
        change DCheck.GoodT (DCheck.matchTableN 10) cf (DCheck.canon r (codeOfIdx r idx')) at hcan
        rw [hk0_eq, canon_permCode_eq (xorPerm c0) (xorPerm_bijective c0) r k1] at hcan
        exact ⟨s, hs_pos, hcan⟩
    classical
    let w : Array Nat → Nat := fun lab =>
      if h : lab ∈ (DCheck.matchTableN 10)[p]! then Classical.choose (hex lab h) else 1
    refine DCheck.GoodT.step k 1 (by decide) (by decide) (by rw [hT_size]; omega) w ?_ ?_
    · intro lab hlab
      rw [hT_div] at hlab
      dsimp only [w]
      simp only [hlab, ↓reduceDIte]
      exact (Classical.choose_spec (hex lab hlab)).1
    · intro lab hlab
      rw [hT_div] at hlab
      dsimp only [w]
      simp only [hlab, ↓reduceDIte]
      exact (Classical.choose_spec (hex lab hlab)).2

private theorem perm213_inv (x : Fin 4) : perm213 (perm213 x) = x := by
  rcases x with ⟨vx, hx⟩
  rcases (show vx = 0 ∨ vx = 1 ∨ vx = 2 ∨ vx = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

private theorem perm321_inv (x : Fin 4) : perm321 (perm321 x) = x := by
  rcases x with ⟨vx, hx⟩
  rcases (show vx = 0 ∨ vx = 1 ∨ vx = 2 ∨ vx = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

private theorem permCode_perm213_inv (r k : Nat) (hhigh : ∀ j, 2 * r ≤ j → k.testBit j = false) :
    permCode perm213 r (permCode perm213 r k) = k := by
  apply DCheck.R2.code_ext _ _ r (permCode_high perm213 r _) hhigh
  intro v hv
  rw [col_permCode perm213 r _ v hv]
  have h1 : (⟨DCheck.col (permCode perm213 r k) v, DCheck.S1.col_lt _ v⟩ : Fin 4) =
      perm213 ⟨DCheck.col k v, DCheck.S1.col_lt k v⟩ :=
    Fin.ext (col_permCode perm213 r k v hv)
  rw [h1, perm213_inv]

private theorem permCode_perm321_inv (r k : Nat) (hhigh : ∀ j, 2 * r ≤ j → k.testBit j = false) :
    permCode perm321 r (permCode perm321 r k) = k := by
  apply DCheck.R2.code_ext _ _ r (permCode_high perm321 r _) hhigh
  intro v hv
  rw [col_permCode perm321 r _ v hv]
  have h1 : (⟨DCheck.col (permCode perm321 r k) v, DCheck.S1.col_lt _ v⟩ : Fin 4) =
      perm321 ⟨DCheck.col k v, DCheck.S1.col_lt k v⟩ :=
    Fin.ext (col_permCode perm321 r k v hv)
  rw [h1, perm321_inv]

theorem kempeStep_sound {cf : DCheck.Conf} {B : Nat}
    (hr2 : 2 ≤ cf.r) (hr14 : cf.r ≤ 14)
    (hrr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r)
    (hB_high : ∀ j, pow3 (cf.r - 1) ≤ j → B.testBit j = false)
    (hB_good : ∀ j, j < pow3 (cf.r - 1) → colOfIdx j (cf.r - 1) ≠ 0 → B.testBit j = false →
      DCheck.GoodT (DCheck.matchTableN 10) cf (codeOfIdx cf.r j)) :
    let B' := kempeStep (buildRingCtx cf.r) B
    (∀ j, pow3 (cf.r - 1) ≤ j → B'.testBit j = false) ∧
    (∀ idx, idx < pow3 (cf.r - 1) → colOfIdx idx (cf.r - 1) ≠ 0 → B'.testBit idx = false →
      DCheck.GoodT (DCheck.matchTableN 10) cf (codeOfIdx cf.r idx)) := by
  set d := cf.r - 1
  obtain ⟨_, hs1_good⟩ := oneTheta_sound hr2 hr14 hrr hB_high hB_good
  set s1 := oneTheta (buildRingCtx cf.r) B
  have hsw_eq : (buildRingCtx cf.r).swapSteps = buildSwapSteps d := rfl
  refine ⟨?_, ?_⟩
  · intro j hj
    unfold kempeStep
    simp only [Nat.testBit_and, hB_high j hj, Bool.false_and]
  · intro idx hidx hlast hfalse
    unfold kempeStep at hfalse
    rw [hsw_eq] at hfalse
    simp only [Nat.testBit_and, Bool.and_eq_false_iff] at hfalse
    rcases hfalse with ((hB0 | hs1_0) | hs2_0) | hs3_0
    · exact hB_good idx hidx hlast hB0
    · exact hs1_good idx hidx hlast hs1_0
    · obtain ⟨hidx2, hcol2, hbit2⟩ := swapIdx213_spec (d := d) (idx := idx) (by omega) hidx s1
      rw [hbit2] at hs2_0
      have hlast2 : colOfIdx (swapIdx213 d idx) d ≠ 0 := by
        rw [hcol2 d (Nat.le_refl d)]
        have hc4 := colOfIdx_lt idx d
        rcases (show colOfIdx idx d = 1 ∨ colOfIdx idx d = 2 ∨ colOfIdx idx d = 3 by omega)
          with h | h | h <;> simp [h, perm213]
      have hg2 := hs1_good (swapIdx213 d idx) hidx2 hlast2 hs2_0
      rw [codeOfIdx_swapIdx213 (by omega) (by omega) hidx] at hg2
      have hg := GoodT_perm hrr perm213 perm213_bijective hg2
      rwa [permCode_perm213_inv cf.r _ (codeOfIdx_high cf.r idx)] at hg
    · obtain ⟨hidx3, hcol3, hbit3⟩ := swapIdx321_spec (d := d) (idx := idx) (by omega) hidx s1
      rw [hbit3] at hs3_0
      have hlast3 : colOfIdx (swapIdx321 d idx) d ≠ 0 := by
        rw [hcol3 d (Nat.le_refl d)]
        have hc4 := colOfIdx_lt idx d
        rcases (show colOfIdx idx d = 1 ∨ colOfIdx idx d = 2 ∨ colOfIdx idx d = 3 by omega)
          with h | h | h <;> simp [h, perm321]
      have hg3 := hs1_good (swapIdx321 d idx) hidx3 hlast3 hs3_0
      rw [codeOfIdx_swapIdx321 (by omega) (by omega) hidx] at hg3
      have hg := GoodT_perm hrr perm321 perm321_bijective hg3
      rwa [permCode_perm321_inv cf.r _ (codeOfIdx_high cf.r idx)] at hg

theorem runKempeLoop_sound {cf : DCheck.Conf} {target : Nat}
    (hr2 : 2 ≤ cf.r) (hr14 : cf.r ≤ 14)
    (hrr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r) :
    ∀ (fuel B : Nat),
      (∀ j, pow3 (cf.r - 1) ≤ j → B.testBit j = false) →
      (∀ j, j < pow3 (cf.r - 1) → colOfIdx j (cf.r - 1) ≠ 0 → B.testBit j = false →
        DCheck.GoodT (DCheck.matchTableN 10) cf (codeOfIdx cf.r j)) →
      runKempeLoop (buildRingCtx cf.r) target fuel B = true →
      ∀ idx, idx < pow3 (cf.r - 1) → colOfIdx idx (cf.r - 1) ≠ 0 → target.testBit idx = true →
        DCheck.GoodT (DCheck.matchTableN 10) cf (codeOfIdx cf.r idx)
  | 0, B, _, hB_good, hloop, idx, hidx, hlast, htarget => by
      unfold runKempeLoop at hloop
      have hz := Nat.eq_of_beq_eq_true hloop
      have hbit : (B &&& target).testBit idx = false := by rw [hz, Nat.zero_testBit]
      rw [Nat.testBit_and, htarget, Bool.and_true] at hbit
      exact hB_good idx hidx hlast hbit
  | fuel + 1, B, hB_high, hB_good, hloop, idx, hidx, hlast, htarget => by
      unfold runKempeLoop at hloop
      by_cases hdone : ((B &&& target) == 0) = true
      · have hz := Nat.eq_of_beq_eq_true hdone
        have hbit : (B &&& target).testBit idx = false := by rw [hz, Nat.zero_testBit]
        rw [Nat.testBit_and, htarget, Bool.and_true] at hbit
        exact hB_good idx hidx hlast hbit
      · rw [ite_eq_right hdone] at hloop
        dsimp only at hloop
        by_cases hfix : (kempeStep (buildRingCtx cf.r) B == B) = true
        · rw [ite_eq_left hfix] at hloop; cases hloop
        · rw [ite_eq_right hfix] at hloop
          obtain ⟨hnext_high, hnext_good⟩ := kempeStep_sound hr2 hr14 hrr hB_high hB_good
          exact runKempeLoop_sound hr2 hr14 hrr fuel (kempeStep (buildRingCtx cf.r) B)
            hnext_high hnext_good hloop idx hidx hlast htarget

/-! ### 6.4 Zero-Snapshot `StrideOp` + `PeriodicPack` Fast Kempe Equivalence -/

-- 1. Unified StrideOp theorem
theorem testBit_applyStride {nb w sIn sOut X : Nat}
    (hw : 1 ≤ w) (hwIn : w ≤ sIn) (hwOut : w ≤ sOut)
    (hnb : 1 ≤ nb) (hnb32 : nb ≤ 2 ^ 32)
    (hX : ∀ j, X.testBit j = true → j / sIn < nb ∧ j % sIn < w) (j : Nat) :
    (applyStride (buildStrideOp nb sIn sOut) X).testBit j =
      if j / sOut < nb ∧ j % sOut < w then X.testBit ((j / sOut) * sIn + j % sOut)
      else false := by
  unfold buildStrideOp applyStride
  by_cases hsle : sOut ≤ sIn
  · rw [ite_eq_left hsle]
    dsimp only
    obtain ⟨h_in, h_out⟩ := testBit_applyPack (nb := nb) (W := sOut) (stride := sIn) (X := X)
      (by omega) hsle hnb hnb32
    have hX_sOut : ∀ k, X.testBit k = true → k / sIn < nb ∧ k % sIn < sOut := by
      intro k hk; obtain ⟨h1, h2⟩ := hX k hk; exact ⟨h1, by omega⟩
    by_cases hj : j / sOut < nb ∧ j % sOut < w
    · rw [ite_eq_left hj]
      have hdm := Nat.div_add_mod j sOut
      have hj_eq : j = (j / sOut) * sOut + j % sOut := by rw [Nat.mul_comm] at hdm; exact hdm.symm
      conv_lhs => rw [hj_eq]
      exact h_in (j / sOut) (j % sOut) hj.1 (by omega)
    · rw [ite_eq_right hj]
      by_cases hq : j / sOut < nb
      · have hrem_lt : j % sOut < sOut := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod j sOut
        have hj_eq : j = (j / sOut) * sOut + j % sOut := by rw [Nat.mul_comm] at hdm; exact hdm.symm
        conv_lhs => rw [hj_eq]
        rw [h_in (j / sOut) (j % sOut) hq hrem_lt]
        cases hbit : X.testBit ((j / sOut) * sIn + j % sOut)
        · rfl
        · exfalso
          obtain ⟨_, hmod⟩ := hX _ hbit
          have heq_pos : (j / sOut) * sIn + j % sOut = (j % sOut) + (j / sOut) * sIn := by ring
          rw [heq_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
      · have hge : nb * sOut ≤ j := (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
        exact h_out hX_sOut j hge
  · rw [ite_eq_right hsle]
    dsimp only
    have hX_high : ∀ i, nb * sIn ≤ i → X.testBit i = false := by
      intro i hi
      cases hb : X.testBit i
      · rfl
      · exfalso
        obtain ⟨hq, _⟩ := hX i hb
        have := (Nat.div_lt_iff_lt_mul (by omega)).1 hq
        omega
    rw [testBit_applyUnpack (by omega) (by omega) hnb hnb32 hX_high j]
    by_cases hj : j / sOut < nb ∧ j % sOut < w
    · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, by omega⟩]
    · rw [ite_eq_right hj]
      by_cases hj' : j / sOut < nb ∧ j % sOut < sIn
      · rw [ite_eq_left hj']
        cases hb : X.testBit ((j / sOut) * sIn + j % sOut)
        · rfl
        · exfalso
          obtain ⟨_, hmod⟩ := hX _ hb
          have heq_pos : (j / sOut) * sIn + j % sOut = (j % sOut) + (j / sOut) * sIn := by ring
          rw [heq_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj'.2] at hmod
          exact hj ⟨hj'.1, hmod⟩
      · rw [ite_eq_right hj']

-- 2. Block-slice reduction for buildPeriodicPackAux
def blockSlice (P p X : Nat) : Nat := (X >>> (p * P)) % (2 ^ P)

theorem testBit_blockSlice (P p X r : Nat) :
    (blockSlice P p X).testBit r = (decide (r < P) && X.testBit (p * P + r)) := by
  unfold blockSlice
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_comm (p * P) r]

private theorem mask_lt_two_pow (X w : Nat) : (X &&& ((1 <<< w) - 1)) < 2 ^ w := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_and, Nat.shiftLeft_eq 1 w, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_false (by omega), Bool.and_false]

private theorem testBit_clip (X w i : Nat) :
    (X &&& ((1 <<< w) - 1)).testBit i = (X.testBit i && decide (i < w)) := by
  rw [Nat.testBit_and, Nat.shiftLeft_eq 1 w, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem periodicPackAux_spec :
    ∀ (fuel nb curW bw nB X : Nat),
      1 ≤ curW → 1 ≤ bw → 1 ≤ nb → (nb - 1) * curW < bw →
      1 ≤ nB → nB < 2 ^ 64 →
      (∀ j, nB * (3 * bw) ≤ j → X.testBit j = false) →
      (∀ p, p < nB → ∀ r, 2 * bw ≤ r → (blockSlice (3 * bw) p X).testBit r = false) →
      let stepsP := buildPeriodicPackAux fuel nb curW (2 * curW) (2 * bw) (repUnit (3 * bw) nB)
      let steps0 := buildPackStepsAux fuel nb curW (2 * curW)
      let out := applyPackLoop stepsP X
      (∀ j, nB * (3 * bw) ≤ j → out.testBit j = false) ∧
      (∀ p, p < nB → blockSlice (3 * bw) p out = applyPackLoop steps0 (blockSlice (3 * bw) p X))
  | 0, _, _, _, _, X, _, _, _, _, _, _, hX_hi, _ => by
      dsimp only [buildPeriodicPackAux, buildPackStepsAux, applyPackLoop]
      exact ⟨hX_hi, fun _ _ => rfl⟩
  | fuel + 1, nb, curW, bw, nB, X, hw, hbw, hnb, hspan, hnB, hnB64, hX_hi, hX_act => by
      unfold buildPeriodicPackAux buildPackStepsAux
      by_cases hstop : (decide (nb ≤ 1) || (curW == 2 * curW)) = true
      · rw [ite_eq_left hstop, ite_eq_left hstop]
        dsimp only [applyPackLoop]
        exact ⟨hX_hi, fun _ _ => rfl⟩
      · rw [ite_eq_right hstop, ite_eq_right hstop]
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hstop
        have hnb2 : 2 ≤ nb := by omega
        have hcurW_lt_bw : curW < bw := by
          have h1 : 1 * curW ≤ (nb - 1) * curW := Nat.mul_le_mul_right curW (by omega)
          omega
        set P := 3 * bw
        set gap := 2 * curW - curW
        have hgap_eq : gap = curW := by dsimp [gap]; omega
        set nEven := (nb + 1) / 2
        set nOdd := nb / 2
        set mE_raw := combMask (2 * (2 * curW)) curW nEven
        set mO_raw := combMask (2 * (2 * curW)) curW nOdd <<< curW
        set mE0 := mE_raw &&& ((1 <<< (2 * bw)) - 1)
        set mO0 := mO_raw &&& ((1 <<< (2 * bw - gap)) - 1)
        have hmE0_lt : mE0 < 2 ^ P :=
          lt_of_lt_of_le (mask_lt_two_pow mE_raw (2 * bw)) (Nat.pow_le_pow_right (by decide) (by dsimp [P]; omega))
        have hmO0_lt : mO0 < 2 ^ P :=
          lt_of_lt_of_le (mask_lt_two_pow mO_raw (2 * bw - gap)) (Nat.pow_le_pow_right (by decide) (by dsimp [P]; omega))
        have hrepE := testBit_repUnit_mul (P := P) (count := nB) (M := mE0) (by dsimp [P]; omega) hmE0_lt hnB64
        have hrepO := testBit_repUnit_mul (P := P) (count := nB) (M := mO0) (by dsimp [P]; omega) hmO0_lt hnB64
        set X1 := (X &&& (repUnit P nB * mE0)) ||| ((X >>> gap) &&& (repUnit P nB * mO0))
        have hX1_hi : ∀ j, nB * P ≤ j → X1.testBit j = false := by
          intro j hj
          have hdiv_ge : nB ≤ j / P := (Nat.le_div_iff_mul_le (by dsimp [P]; omega)).2 hj
          dsimp only [X1]
          rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, hrepE j, hrepO j]
          have hd : decide (j / P < nB) = false := decide_eq_false (by omega)
          simp [hd]
        have hX1_act : ∀ p, p < nB → ∀ r, 2 * bw ≤ r → (blockSlice P p X1).testBit r = false := by
          intro p hp r hr
          rw [testBit_blockSlice]
          by_cases hrP : r < P
          · rw [decide_eq_true hrP, Bool.true_and]
            dsimp only [X1]
            have hpos : p * P + r = r + p * P := by ring
            have hdiv : (p * P + r) / P = p := by
              rw [hpos, Nat.add_mul_div_right _ _ (by dsimp [P]; omega), Nat.div_eq_of_lt hrP, Nat.zero_add]
            have hmod : (p * P + r) % P = r := by
              rw [hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrP]
            rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, hrepE, hrepO, hdiv, hmod,
                decide_eq_true hp, Bool.true_and]
            dsimp only [mE0, mO0]
            rw [testBit_clip, testBit_clip]
            have hd1 : decide (r < 2 * bw) = false := decide_eq_false (by omega)
            have hd2 : decide (r < 2 * bw - gap) = false := decide_eq_false (by omega)
            simp [hd1, hd2]
          · simp [hrP]
        have hX1_slice : ∀ p, p < nB →
            blockSlice P p X1 =
              ((blockSlice P p X) &&& mE_raw) ||| (((blockSlice P p X) >>> gap) &&& mO_raw) := by
          intro p hp
          apply Nat.eq_of_testBit_eq
          intro r
          by_cases hr2bw : r < 2 * bw
          · have hrP : r < P := by dsimp [P]; omega
            rw [testBit_blockSlice, decide_eq_true hrP, Bool.true_and]
            dsimp only [X1]
            have hpos : p * P + r = r + p * P := by ring
            have hdiv : (p * P + r) / P = p := by
              rw [hpos, Nat.add_mul_div_right _ _ (by dsimp [P]; omega), Nat.div_eq_of_lt hrP, Nat.zero_add]
            have hmod : (p * P + r) % P = r := by
              rw [hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrP]
            simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
                hrepE, hrepO, hdiv, hmod, decide_eq_true hp, Bool.true_and]
            have hlhs1 : (X.testBit (p * P + r) && mE0.testBit r) =
                ((blockSlice P p X).testBit r && mE_raw.testBit r) := by
              dsimp only [mE0]
              rw [testBit_clip, decide_eq_true hr2bw, Bool.and_true,
                  testBit_blockSlice, decide_eq_true hrP, Bool.true_and]
            rw [hlhs1]
            congr 1
            by_cases hr_gap : r < 2 * bw - gap
            · have hrgP : gap + r < P := by dsimp [P]; omega
              dsimp only [mO0]
              rw [testBit_clip, decide_eq_true hr_gap, Bool.and_true,
                  testBit_blockSlice, decide_eq_true hrgP, Bool.true_and,
                  show gap + (p * P + r) = p * P + (gap + r) by ring]
            · dsimp only [mO0]
              rw [testBit_clip, decide_eq_false hr_gap, Bool.and_false, Bool.and_false,
                  hX_act p hp (gap + r) (by omega), Bool.false_and]
          · rw [hX1_act p hp r (by omega)]
            rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
                hX_act p hp r (by omega), hX_act p hp (gap + r) (by omega)]
            simp
        have hspan' : ((nb + 1) / 2 - 1) * (curW * 2) < bw := by
          have h1 : ((nb + 1) / 2 - 1) * 2 ≤ nb - 1 := by omega
          calc ((nb + 1) / 2 - 1) * (curW * 2)
              = (((nb + 1) / 2 - 1) * 2) * curW := by ring
            _ ≤ (nb - 1) * curW := Nat.mul_le_mul_right curW h1
            _ < bw := hspan
        have ih := periodicPackAux_spec fuel ((nb + 1) / 2) (curW * 2) bw nB X1
          (by omega) hbw (by omega) hspan' hnB hnB64 hX1_hi hX1_act
        dsimp only at ih ⊢
        dsimp only [applyPackLoop]
        have hmul2 : 2 * curW * 2 = 2 * (curW * 2) := by ring
        rw [hmul2]
        exact ⟨ih.1, fun p hp => by rw [ih.2 p hp, hX1_slice p hp]⟩

theorem periodicUnpackAux_spec :
    ∀ (fuel nb curW bw nB X : Nat),
      1 ≤ curW → 1 ≤ bw → 1 ≤ nb → nb ≤ 2 ^ fuel → fuel ≤ 32 → (nb - 1) * curW < bw →
      1 ≤ nB → nB < 2 ^ 64 →
      (∀ j, nB * (3 * bw) ≤ j → X.testBit j = false) →
      (∀ p, p < nB → ∀ r, bw ≤ r → (blockSlice (3 * bw) p X).testBit r = false) →
      (∀ p, p < nB → ∀ r, nb * curW ≤ r → (blockSlice (3 * bw) p X).testBit r = false) →
      let stepsP := buildPeriodicPackAux fuel nb curW (2 * curW) (2 * bw) (repUnit (3 * bw) nB)
      let steps0 := buildPackStepsAux fuel nb curW (2 * curW)
      let out := unpackRec stepsP X
      (∀ j, nB * (3 * bw) ≤ j → out.testBit j = false) ∧
      (∀ p, p < nB → blockSlice (3 * bw) p out = unpackRec steps0 (blockSlice (3 * bw) p X))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hX_hi, _, _ => by
      dsimp only [buildPeriodicPackAux, buildPackStepsAux, unpackRec]
      exact ⟨hX_hi, fun _ _ => rfl⟩
  | fuel + 1, nb, curW, bw, nB, X, hw, hbw, hnb, hpow, hfuel, hspan, hnB, hnB64, hX_hi, hX_bw, hX_nb => by
      unfold buildPeriodicPackAux buildPackStepsAux
      by_cases hstop : (decide (nb ≤ 1) || (curW == 2 * curW)) = true
      · rw [ite_eq_left hstop, ite_eq_left hstop]
        dsimp only [unpackRec]
        exact ⟨hX_hi, fun _ _ => rfl⟩
      · rw [ite_eq_right hstop, ite_eq_right hstop]
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hstop
        have hnb2 : 2 ≤ nb := by omega
        have hcurW_lt_bw : curW < bw := by
          have h1 : 1 * curW ≤ (nb - 1) * curW := Nat.mul_le_mul_right curW (by omega)
          omega
        have hpow' : (nb + 1) / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hpow; omega
        have hspan' : ((nb + 1) / 2 - 1) * (curW * 2) < bw := by
          have h1 : ((nb + 1) / 2 - 1) * 2 ≤ nb - 1 := by omega
          calc ((nb + 1) / 2 - 1) * (curW * 2)
              = (((nb + 1) / 2 - 1) * 2) * curW := by ring
            _ ≤ (nb - 1) * curW := Nat.mul_le_mul_right curW h1
            _ < bw := hspan
        have hX_nb' : ∀ p, p < nB → ∀ r, ((nb + 1) / 2) * (curW * 2) ≤ r → (blockSlice (3 * bw) p X).testBit r = false := by
          intro p hp r hr
          apply hX_nb p hp r
          have h1 : nb ≤ 2 * ((nb + 1) / 2) := by omega
          have h2 : nb * curW ≤ (2 * ((nb + 1) / 2)) * curW := Nat.mul_le_mul_right curW h1
          have h3 : (2 * ((nb + 1) / 2)) * curW = ((nb + 1) / 2) * (curW * 2) := by ring
          omega
        have ih := periodicUnpackAux_spec fuel ((nb + 1) / 2) (curW * 2) bw nB X
          (by omega) hbw (by omega) hpow' (by omega) hspan' hnB hnB64 hX_hi hX_bw hX_nb'
        dsimp only at ih ⊢
        dsimp only [unpackRec]
        have hmul2 : 2 * curW * 2 = 2 * (curW * 2) := by ring
        rw [hmul2]
        set P := 3 * bw
        set gap := 2 * curW - curW
        have hgap_eq : gap = curW := by dsimp [gap]; omega
        set nEven := (nb + 1) / 2
        set nOdd := nb / 2
        set mE_raw := combMask (2 * (2 * curW)) curW nEven
        set mO_raw := combMask (2 * (2 * curW)) curW nOdd <<< curW
        set mE0 := mE_raw &&& ((1 <<< (2 * bw)) - 1)
        set mO0 := mO_raw &&& ((1 <<< (2 * bw - gap)) - 1)
        have hmE0_lt : mE0 < 2 ^ P :=
          lt_of_lt_of_le (mask_lt_two_pow mE_raw (2 * bw)) (Nat.pow_le_pow_right (by decide) (by dsimp [P]; omega))
        have hmO0_lt : mO0 < 2 ^ P :=
          lt_of_lt_of_le (mask_lt_two_pow mO_raw (2 * bw - gap)) (Nat.pow_le_pow_right (by decide) (by dsimp [P]; omega))
        have hrepE := testBit_repUnit_mul (P := P) (count := nB) (M := mE0) (by dsimp [P]; omega) hmE0_lt hnB64
        have hrepO := testBit_repUnit_mul (P := P) (count := nB) (M := mO0) (by dsimp [P]; omega) hmO0_lt hnB64
        set Y := unpackRec (buildPeriodicPackAux fuel ((nb + 1) / 2) (curW * 2) (2 * (curW * 2)) (2 * bw) (repUnit P nB)) X
        set Y1 := (Y &&& (repUnit P nB * mE0)) ||| ((Y &&& (repUnit P nB * mO0)) <<< gap)
        have hYp_bounds : ∀ p, p < nB →
            (∀ r, 2 * bw ≤ r → ((blockSlice P p Y) &&& mE_raw).testBit r = false) ∧
            (∀ r, 2 * bw - gap ≤ r → ((blockSlice P p Y) &&& mO_raw).testBit r = false) := by
          intro p hp
          have hYeq := ih.2 p hp
          have hu_spec := unpackRecAux_spec fuel ((nb + 1) / 2) (curW * 2) (2 * (curW * 2))
            (blockSlice P p X) (by omega) (by omega) (by omega) hpow' (by omega) (hX_nb' p hp)
          have hnb64 : nb < 2 ^ 64 := by
            calc nb ≤ 2 ^ (fuel + 1) := hpow
              _ ≤ 2 ^ 33 := Nat.pow_le_pow_right (by decide) (by omega)
              _ < 2 ^ 64 := by decide
          have hmO_bit := testBit_combMask (2 * (2 * curW)) curW nOdd (by omega) (by omega) (by omega)
          refine ⟨?_, ?_⟩
          · intro r hr
            rw [Nat.testBit_and, hYeq, hu_spec r]
            by_cases hc : r / (2 * (curW * 2)) < (nb + 1) / 2 ∧ r % (2 * (curW * 2)) < curW * 2
            · rw [ite_eq_left hc]
              have hdm := Nat.div_add_mod r (2 * (curW * 2))
              set q := r / (2 * (curW * 2))
              set rem := r % (2 * (curW * 2))
              have hidx_bw : bw ≤ q * (curW * 2) + rem := by
                have h2 : 2 * (q * (curW * 2) + rem) = 2 * (curW * 2) * q + 2 * rem := by ring
                omega
              rw [hX_bw p hp _ hidx_bw, Bool.false_and]
            · rw [ite_eq_right hc, Bool.false_and]
          · intro r hr
            rw [Nat.testBit_and, hYeq, hu_spec r]
            by_cases hc : r / (2 * (curW * 2)) < (nb + 1) / 2 ∧ r % (2 * (curW * 2)) < curW * 2
            · rw [ite_eq_left hc]
              dsimp only [mO_raw]
              rw [Nat.testBit_shiftLeft]
              by_cases hgeW : r ≥ curW
              · rw [decide_eq_true hgeW, Bool.true_and, hmO_bit (r - curW)]
                by_cases hm : (r - curW) / (2 * (2 * curW)) < nOdd ∧ (r - curW) % (2 * (2 * curW)) < curW
                · rw [decide_eq_true hm, Bool.and_true]
                  have h4 : 2 * (curW * 2) = 2 * (2 * curW) := by ring
                  have hdm_sub := Nat.div_add_mod (r - curW) (2 * (2 * curW))
                  rw [Nat.mul_comm] at hdm_sub
                  set q0 := (r - curW) / (2 * (2 * curW))
                  set rem0 := (r - curW) % (2 * (2 * curW))
                  have hr_eq : r = (curW + rem0) + q0 * (2 * (2 * curW)) := by omega
                  have hdiv_r : r / (2 * (curW * 2)) = q0 := by
                    rw [h4, hr_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
                  have hmod_r : r % (2 * (curW * 2)) = curW + rem0 := by
                    rw [h4, hr_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hdiv_r, hmod_r]
                  have hidx_bw : bw ≤ q0 * (curW * 2) + (curW + rem0) := by
                    rw [hgap_eq] at hr
                    have h2 : 2 * (q0 * (curW * 2) + (curW + rem0)) =
                        q0 * (2 * (2 * curW)) + 2 * curW + 2 * rem0 := by ring
                    omega
                  exact hX_bw p hp _ hidx_bw
                · rw [decide_eq_false hm, Bool.and_false]
              · simp [hgeW]
            · rw [ite_eq_right hc, Bool.false_and]
        refine ⟨?_, ?_⟩
        · intro j hj
          have hdiv_ge : nB ≤ j / P := (Nat.le_div_iff_mul_le (by dsimp [P]; omega)).2 hj
          dsimp only [Y1]
          rw [Nat.testBit_or, Nat.testBit_and, hrepE j]
          have hd : decide (j / P < nB) = false := decide_eq_false (by omega)
          rw [hd, Bool.false_and, Bool.and_false, Bool.false_or, Nat.testBit_shiftLeft]
          by_cases hjg : j ≥ gap
          · rw [decide_eq_true hjg, Bool.true_and, Nat.testBit_and, hrepO (j - gap)]
            by_cases hdiv_lt : (j - gap) / P < nB
            · have hdm := Nat.div_add_mod (j - gap) P
              have hle : ((j - gap) / P + 1) * P ≤ nB * P := Nat.mul_le_mul_right P hdiv_lt
              have h1 : ((j - gap) / P + 1) * P = P * ((j - gap) / P) + 3 * bw := by dsimp [P]; ring
              dsimp only [mO0]
              rw [testBit_clip]
              have hd2 : decide ((j - gap) % P < 2 * bw - gap) = false := decide_eq_false (by omega)
              simp [hd2]
            · simp [hdiv_lt]
          · simp [hjg]
        · intro p hp
          apply Nat.eq_of_testBit_eq
          intro r
          set Yp := unpackRec (buildPackStepsAux fuel nEven (curW * 2) (2 * (curW * 2))) (blockSlice P p X)
          have hYeq : blockSlice P p Y = Yp := ih.2 p hp
          have hYb := hYp_bounds p hp
          rw [hYeq] at hYb
          by_cases hrP : r < P
          · rw [testBit_blockSlice, decide_eq_true hrP, Bool.true_and]
            dsimp only [Y1]
            have hpos : p * P + r = r + p * P := by ring
            have hdiv : (p * P + r) / P = p := by
              rw [hpos, Nat.add_mul_div_right _ _ (by dsimp [P]; omega), Nat.div_eq_of_lt hrP, Nat.zero_add]
            have hmod : (p * P + r) % P = r := by
              rw [hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrP]
            rw [Nat.testBit_or, Nat.testBit_and, hrepE, hdiv, hmod, decide_eq_true hp, Bool.true_and]
            rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
            have heven_eq : (Y.testBit (p * P + r) && mE0.testBit r) = (Yp &&& mE_raw).testBit r := by
              by_cases hr2 : r < 2 * bw
              · dsimp only [mE0]
                rw [testBit_clip, decide_eq_true hr2, Bool.and_true, Nat.testBit_and,
                    ← hYeq, testBit_blockSlice, decide_eq_true hrP, Bool.true_and]
              · dsimp only [mE0]
                rw [testBit_clip, decide_eq_false hr2, Bool.and_false, Bool.and_false, hYb.1 r (by omega)]
            rw [heven_eq]
            congr 1
            by_cases hrg : r ≥ gap
            · have hpPrg : p * P + r ≥ gap := by omega
              rw [decide_eq_true hpPrg, decide_eq_true hrg, Bool.true_and, Bool.true_and]
              have hsub_eq : p * P + r - gap = p * P + (r - gap) := by omega
              have hrg_lt : r - gap < P := by omega
              have hsub_pos : p * P + (r - gap) = (r - gap) + p * P := by ring
              have hdiv_sub : (p * P + (r - gap)) / P = p := by
                rw [hsub_pos, Nat.add_mul_div_right _ _ (by dsimp [P]; omega), Nat.div_eq_of_lt hrg_lt, Nat.zero_add]
              have hmod_sub : (p * P + (r - gap)) % P = r - gap := by
                rw [hsub_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrg_lt]
              rw [hsub_eq, Nat.testBit_and, hrepO, hdiv_sub, hmod_sub, decide_eq_true hp, Bool.true_and]
              by_cases hr2g : r - gap < 2 * bw - gap
              · dsimp only [mO0]
                rw [testBit_clip, decide_eq_true hr2g, Bool.and_true, Nat.testBit_and,
                    ← hYeq, testBit_blockSlice, decide_eq_true hrg_lt, Bool.true_and]
              · dsimp only [mO0]
                rw [testBit_clip, decide_eq_false hr2g, Bool.and_false, Bool.and_false, hYb.2 (r - gap) (by omega)]
            · rw [decide_eq_false hrg, Bool.false_and]
              by_cases hpPrg : p * P + r ≥ gap
              · rw [decide_eq_true hpPrg, Bool.true_and, Nat.testBit_and, hrepO]
                have hp_pos : 1 ≤ p := by
                  cases p with
                  | zero => simp at hpPrg; omega
                  | succ p' => omega
                have hsub_prev : p * P + r - gap = (P + r - gap) + (p - 1) * P := by
                  have hp1 : p * P = (p - 1) * P + P := by
                    conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.succ_mul]
                  omega
                have hrem_lt : P + r - gap < P := by omega
                have hmod_prev : (p * P + r - gap) % P = P + r - gap := by
                  rw [hsub_prev, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
                rw [hmod_prev]
                dsimp only [mO0]
                rw [testBit_clip]
                have hd2 : decide (P + r - gap < 2 * bw - gap) = false := decide_eq_false (by dsimp [P]; omega)
                simp [hd2]
              · simp [hpPrg]
          · rw [testBit_blockSlice, decide_eq_false hrP, Bool.false_and]
            rw [Nat.testBit_or, hYb.1 r (by dsimp [P] at hrP; omega), Bool.false_or,
                Nat.testBit_shiftLeft]
            by_cases hrg : r ≥ gap
            · rw [decide_eq_true hrg, Bool.true_and, hYb.2 (r - gap) (by dsimp [P] at hrP; omega)]
            · simp [hrg]

theorem PascalStageInv_unique {d t : Nat} {f : Nat → Bool} {A1 A2 : List Nat}
    (h1 : PascalStageInv d t f A1) (h2 : PascalStageInv d t f A2) : A1 = A2 := by
  have hl1 := h1.1
  have hl2 := h2.1
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  have hkt : k ≤ t := by omega
  have hg1 : A1[k] = A1.getD k 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]; rfl
  have hg2 : A2[k] = A2.getD k 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
  rw [hg1, hg2]
  apply Nat.eq_of_testBit_eq
  intro j
  set kS := 1 <<< k
  set ck := Nat.choose t k
  set w := ck * kS
  have hkS_pos : 1 ≤ kS := by dsimp [kS]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hck_pos : 1 ≤ ck := Nat.choose_pos hkt
  have hw_pos : 1 ≤ w := Nat.mul_pos hck_pos hkS_pos
  by_cases hj : j < pow3 (d - t) * w
  · set hi := j / w
    set r := j % w
    set c := r / kS
    set u := r % kS
    have hhi : hi < pow3 (d - t) := (Nat.div_lt_iff_lt_mul hw_pos).2 hj
    have hr : r < w := Nat.mod_lt _ hw_pos
    have hc : c < ck := (Nat.div_lt_iff_lt_mul hkS_pos).2 hr
    have hu : u < kS := Nat.mod_lt _ hkS_pos
    have hdm1 := Nat.div_add_mod j w
    have hdm2 := Nat.div_add_mod r kS
    have hj_eq : j = hi * w + (c * kS + u) := by
      rw [Nat.mul_comm w hi] at hdm1
      rw [Nat.mul_comm kS c] at hdm2
      omega
    rw [hj_eq, h1.2.2 hi k c u hhi hkt hc hu, h2.2.2 hi k c u hhi hkt hc hu]
  · dsimp [w, ck, kS] at hj
    rw [h1.2.1 k hkt j (by omega), h2.2.1 k hkt j (by omega)]

def mkFwdRowS (d t k : Nat) : FwdRowS :=
  let p3Rem := pow3 (d - 1 - t)
  let prows := pascalRows d
  let ckRow := prows.getD t []
  let nextRow := prows.getD (t + 1) []
  let ck := ckRow.getD k 0
  let kShift := 1 <<< k
  let bw := kShift * ck
  let sIn := 3 * bw
  let wCurTot := (nextRow.getD k 0) <<< k
  let wNextTot := (nextRow.getD (k + 1) 0) <<< (k + 1)
  let wNext0 := (ckRow.getD (k + 1) 0) <<< (k + 1)
  let ms1 := combMask sIn bw p3Rem
  let mLo3 := combMask sIn bw p3Rem
  let mHi3 := mLo3 <<< bw
  let unpackCk3 := (buildPeriodicPack ck kShift (2 * kShift) (2 * bw) sIn p3Rem).reverse
  let stride1 := buildStrideOp p3Rem sIn wCurTot
  let stride23 := buildStrideOp p3Rem sIn wNextTot
  { bw, kShift, wPrev0 := wNext0, ms1, mLo3, mHi3, unpackCk3, stride1, stride23 }

def mkFwdStepS (d t : Nat) : FwdStepS :=
  { rows := (List.range (t + 1)).map (mkFwdRowS d t) }

def mkInvBuildS (d idx k : Nat) : InvBuildS :=
  let t := d - 1 - idx
  let p3Rem := pow3 idx
  let prows := pascalRows d
  let prevC := prows.getD t []
  let nextC := prows.getD (t + 1) []
  let ck := prevC.getD k 0
  let kShift := 1 <<< k
  let bw := kShift * ck
  let sOut := 3 * bw
  let wCurTot := (nextC.getD k 0) <<< k
  let wNextTot := (nextC.getD (k + 1) 0) <<< (k + 1)
  let wNext0 := (prevC.getD (k + 1) 0) <<< (k + 1)
  let mk0 := combMask wCurTot bw p3Rem
  let mk1 := combMask wNextTot (2 * bw) p3Rem <<< wNext0
  let mE0 := combMask (2 * kShift) kShift ck &&& ((1 <<< (2 * bw)) - 1)
  let mEven3 := repUnit sOut p3Rem * mE0
  let mOdd3 := mEven3 <<< kShift
  let packCk3 := buildPeriodicPack ck kShift (2 * kShift) (2 * bw) sOut p3Rem
  let stride1 := buildStrideOp p3Rem wCurTot sOut
  let stride23 := buildStrideOp p3Rem wNextTot sOut
  { bw, kShift, wPrev0 := wNext0, mk0, mk1, mEven3, mOdd3, packCk3, stride1, stride23 }

def mkInvStepS (d idx : Nat) : InvStepS :=
  let t := d - 1 - idx
  { t, builds := (List.range (t + 1)).map (mkInvBuildS d idx) }

theorem fastCtx_fwdS_eq (r : Nat) :
    (buildFastCtx r).fwdS = (List.range (r - 1)).map (mkFwdStepS (r - 1)) := rfl

theorem fastCtx_invS_eq (r : Nat) :
    (buildFastCtx r).invS = (List.range (r - 1)).map (mkInvStepS (r - 1)) := rfl

private theorem choose_le_succ_left (t k : Nat) : Nat.choose t k ≤ Nat.choose (t + 1) k := by
  cases k with
  | zero => simp
  | succ k' =>
      have : (t + 1).choose (k' + 1) = t.choose k' + t.choose (k' + 1) := Nat.choose_succ_succ t k'
      omega

theorem fwdCellS_spec {d t k : Nat} {f : Nat → Bool} {ak : Nat}
    (hd : d ≤ 13) (ht : t < d) (hk : k ≤ t)
    (_hak_high : ∀ j, pow3 (d - t) * (Nat.choose t k * (1 <<< k)) ≤ j → ak.testBit j = false)
    (hak_val : ∀ hi c u, hi < pow3 (d - t) → c < Nat.choose t k → u < 1 <<< k →
      ak.testBit (hi * (Nat.choose t k * (1 <<< k)) + (c * (1 <<< k) + u)) =
        f (hi * pow3 t + pascalComp t k c u)) :
    let (x1s, ys) := fwdCellS (mkFwdRowS d t k) ak
    let p3Rem := pow3 (d - 1 - t)
    let wCur := Nat.choose (t + 1) k * (1 <<< k)
    let wNext := Nat.choose (t + 1) (k + 1) * (1 <<< (k + 1))
    let cNext0 := Nat.choose t (k + 1)
    (∀ j, p3Rem * wCur ≤ j → x1s.testBit j = false) ∧
    (∀ hi' c u, hi' < p3Rem → c < Nat.choose (t + 1) k → u < 1 <<< k →
      x1s.testBit (hi' * wCur + (c * (1 <<< k) + u)) =
        if c < Nat.choose t k then f ((3 * hi') * pow3 t + pascalComp t k c u) else false) ∧
    (∀ j, p3Rem * wNext ≤ j → ys.testBit j = false) ∧
    (∀ hi' c u', hi' < p3Rem → c < Nat.choose (t + 1) (k + 1) → u' < 1 <<< (k + 1) →
      ys.testBit (hi' * wNext + (c * (1 <<< (k + 1)) + u')) =
        if c < cNext0 then false
        else f ((3 * hi' + (1 + u' / (1 <<< k))) * pow3 t + pascalComp t k (c - cNext0) (u' % (1 <<< k)))) := by
  set p3Rem := pow3 (d - 1 - t)
  set ck := Nat.choose t k
  set kShift := 1 <<< k
  set bw := kShift * ck
  have hpr_t := (pascalRows_spec d).2 t (by omega)
  have hpr_t1 := (pascalRows_spec d).2 (t + 1) (by omega)
  have hck_eq : ((pascalRows d).getD t []).getD k 0 = ck := hpr_t.2 k
  have hck_next : ((pascalRows d).getD t []).getD (k + 1) 0 = Nat.choose t (k + 1) := hpr_t.2 (k + 1)
  have hc1_cur : ((pascalRows d).getD (t + 1) []).getD k 0 = Nat.choose (t + 1) k := hpr_t1.2 k
  have hc1_next : ((pascalRows d).getD (t + 1) []).getD (k + 1) 0 = Nat.choose (t + 1) (k + 1) := hpr_t1.2 (k + 1)
  have hck_pos : 1 ≤ ck := Nat.choose_pos hk
  have hkS_pos : 1 ≤ kShift := by
    dsimp [kShift]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hbw_pos : 1 ≤ bw := Nat.mul_pos hkS_pos hck_pos
  have hp3_pos : 1 ≤ p3Rem := pow3_pos (d - 1 - t)
  have hp3_32 : p3Rem ≤ 2 ^ 32 := pow3_le_32 (by omega)
  have hp3_64 : p3Rem < 2 ^ 64 := by omega
  have hck_32 : ck ≤ 2 ^ 32 :=
    le_trans (choose_le_two_pow t k) (Nat.pow_le_pow_right (by decide) (by omega))
  have hbw_comm : ck * kShift = bw := Nat.mul_comm ck kShift
  have hp3_step : pow3 (d - t) = 3 * p3Rem := by
    have hsub : d - t = (d - 1 - t) + 1 := by omega
    rw [hsub]; rfl
  have hkS_succ : 1 <<< (k + 1) = 2 * kShift := by
    dsimp [kShift]; simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
  set wCur := Nat.choose (t + 1) k * kShift
  set wNext0 := Nat.choose t (k + 1) * (1 <<< (k + 1))
  set wNext := Nat.choose (t + 1) (k + 1) * (1 <<< (k + 1))
  have hsh_cur : Nat.choose (t + 1) k <<< k = wCur := by dsimp [wCur, kShift]; simp [Nat.shiftLeft_eq]
  have hsh_n0 : Nat.choose t (k + 1) <<< (k + 1) = wNext0 := by dsimp [wNext0]; simp [Nat.shiftLeft_eq]
  have hsh_next : Nat.choose (t + 1) (k + 1) <<< (k + 1) = wNext := by dsimp [wNext]; simp [Nat.shiftLeft_eq]
  have hwCur_ge : bw ≤ wCur := by
    rw [← hbw_comm]; exact Nat.mul_le_mul_right kShift (choose_le_succ_left t k)
  have hwNext_eq : wNext = wNext0 + 2 * bw := by
    dsimp [wNext, wNext0, bw]
    rw [Nat.choose_succ_succ t k, hkS_succ]
    ring
  unfold fwdCellS mkFwdRowS
  dsimp only
  rw [hck_eq, hck_next, hc1_cur, hc1_next, hsh_cur, hsh_n0, hsh_next]
  by_cases hak0 : ak = 0
  · subst hak0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, true_and, implies_true]
    refine ⟨?_, ?_⟩
    · intro hi' c u hhi' _ hu
      by_cases hc_lt : c < ck
      · rw [ite_eq_left hc_lt]
        have h0 := hak_val (3 * hi') c u (by rw [hp3_step]; omega) hc_lt hu
        simpa using h0.symm
      · rw [ite_eq_right hc_lt]
    · intro hi' c u' hhi' hc hu'
      by_cases hc_lt : c < Nat.choose t (k + 1)
      · rw [ite_eq_left hc_lt]
      · rw [ite_eq_right hc_lt]
        have hc_sub : c - Nat.choose t (k + 1) < ck := by
          have : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) := Nat.choose_succ_succ t k
          omega
        have hu_div_lt : u' / kShift < 2 :=
          (Nat.div_lt_iff_lt_mul hkS_pos).2 (by rw [← hkS_succ]; exact hu')
        have hu_mod : u' % kShift < kShift := Nat.mod_lt _ hkS_pos
        have h0 := hak_val (3 * hi' + (1 + u' / kShift)) (c - Nat.choose t (k + 1)) (u' % kShift)
          (by rw [hp3_step]; omega) hc_sub hu_mod
        simpa using h0.symm
  · rw [beq_false_of_ne hak0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set ms1 := combMask (3 * bw) bw p3Rem
    have hms1 : ∀ j, ms1.testBit j = decide (j / (3 * bw) < p3Rem ∧ j % (3 * bw) < bw) :=
      testBit_combMask (3 * bw) bw p3Rem (by omega) (by omega) hp3_64
    have hclean1 : ∀ j, (ak &&& ms1).testBit j = true → j / (3 * bw) < p3Rem ∧ j % (3 * bw) < bw := by
      intro j hj; rw [Nat.testBit_and, hms1 j, Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.2
    have hst1 := testBit_applyStride (nb := p3Rem) (w := bw) (sIn := 3 * bw) (sOut := wCur)
      (X := ak &&& ms1) hbw_pos (by omega) hwCur_ge hp3_pos hp3_32 hclean1
    -- Next, prove the uniform yLoc spec!
    set akShift := ak >>> bw
    set mHi3 := ms1 <<< bw
    set uCk := (buildPeriodicPack ck kShift (2 * kShift) (2 * bw) (3 * bw) p3Rem).reverse
    set yLoc : Nat :=
      match uCk with
      | .nil => akShift &&& (ms1 ||| mHi3)
      | uCk' =>
          let lo := akShift &&& ms1
          let hi := (akShift &&& mHi3) >>> bw
          applyUnpack uCk' lo ||| (applyUnpack uCk' hi <<< kShift)
    have hyLoc_spec :
        (∀ j, yLoc.testBit j = true → j / (3 * bw) < p3Rem ∧ j % (3 * bw) < 2 * bw) ∧
        (∀ hi' c u', hi' < p3Rem → c < ck → u' < 2 * kShift →
          yLoc.testBit (hi' * (3 * bw) + (c * (2 * kShift) + u')) =
            f ((3 * hi' + (1 + u' / kShift)) * pow3 t + pascalComp t k c (u' % kShift))) := by
      by_cases hck1 : ck ≤ 1
      · have hck_eq1 : ck = 1 := by omega
        have huCk_nil : uCk = .nil := by
          dsimp [uCk, buildPeriodicPack]
          rw [ite_eq_left (by simp [hck1])]; rfl
        have hy_def : yLoc = akShift &&& (ms1 ||| mHi3) := by dsimp [yLoc]; rw [huCk_nil]
        rw [hy_def]
        have hbw_kS : bw = kShift := by dsimp [bw]; rw [hck_eq1, Nat.mul_one]
        refine ⟨?_, ?_⟩
        · intro j hj
          rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hj
          rcases hj.2 with hm1 | hm2
          · rw [hms1 j, decide_eq_true_eq] at hm1
            exact ⟨hm1.1, by omega⟩
          · dsimp only [mHi3] at hm2
            rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, hms1 (j - bw),
                decide_eq_true_eq] at hm2
            have hdm := Nat.div_add_mod (j - bw) (3 * bw)
            set q := (j - bw) / (3 * bw)
            set r0 := (j - bw) % (3 * bw)
            have hj_eq : j = (bw + r0) + q * (3 * bw) := by rw [Nat.mul_comm] at hdm; omega
            rw [hj_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            exact ⟨hm2.2.1, by omega⟩
        · intro hi' c u' hhi' hc hu'
          have hc0 : c = 0 := by omega
          subst hc0
          simp only [Nat.zero_mul, Nat.zero_add]
          set pos := hi' * (3 * bw) + u'
          have hpos_eq : pos = u' + hi' * (3 * bw) := by dsimp [pos]; ring
          have hu'_3bw : u' < 3 * bw := by omega
          have hdiv_pos : pos / (3 * bw) = hi' := by
            rw [hpos_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu'_3bw, Nat.zero_add]
          have hmod_pos : pos % (3 * bw) = u' := by
            rw [hpos_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu'_3bw]
          rw [Nat.testBit_and, Nat.testBit_or, hms1 pos, hdiv_pos, hmod_pos]
          by_cases hu_lo : u' < kShift
          · rw [decide_eq_true ⟨hhi', by omega⟩, Bool.true_or, Bool.and_true]
            dsimp [akShift]
            rw [Nat.testBit_shiftRight]
            have hidx : bw + pos = (3 * hi' + 1) * (ck * kShift) + (0 * kShift + u') := by
              dsimp [pos, bw]; ring
            rw [hidx, hak_val (3 * hi' + 1) 0 u' (by rw [hp3_step]; omega) hc hu_lo,
                Nat.div_eq_of_lt hu_lo, Nat.mod_eq_of_lt hu_lo, Nat.add_zero]
          · rw [decide_eq_false (by omega), Bool.false_or]
            dsimp only [mHi3]
            rw [Nat.testBit_shiftLeft]
            have hge_bw : pos ≥ bw := by dsimp [pos]; omega
            have hsub : pos - bw = (u' - bw) + hi' * (3 * bw) := by dsimp [pos]; omega
            have hdiv_s : (pos - bw) / (3 * bw) = hi' := by
              rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hmod_s : (pos - bw) % (3 * bw) = u' - bw := by
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [decide_eq_true hge_bw, Bool.true_and, hms1 (pos - bw), hdiv_s, hmod_s,
                decide_eq_true ⟨hhi', by omega⟩, Bool.and_true]
            dsimp [akShift]
            rw [Nat.testBit_shiftRight]
            have hu_2kS : u' < 2 * kShift := hu'
            have hu_div1 : u' / kShift = 1 := by
              rw [show u' = (u' - kShift) + 1 * kShift by omega,
                  Nat.add_mul_div_right _ _ hkS_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hu_mod1 : u' % kShift = u' - kShift := by
              conv_lhs => rw [show u' = (u' - kShift) + 1 * kShift by omega]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hidx : bw + pos = (3 * hi' + 2) * (ck * kShift) + (0 * kShift + (u' - kShift)) := by
              have hpos_def : pos = hi' * (3 * bw) + u' := rfl
              rw [hpos_def, hbw_kS, hck_eq1]
              have hlin : (3 * hi' + 2) * (1 * kShift) = hi' * (3 * kShift) + 2 * kShift := by ring
              omega
            rw [hidx, hak_val (3 * hi' + 2) 0 (u' - kShift) (by rw [hp3_step]; omega) hc (by omega),
                hu_div1, hu_mod1]
      · have hck2 : 2 ≤ ck := by omega
        have hnot_stop : (decide (ck ≤ 1) || (kShift == 2 * kShift)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
        have huCk_eq : uCk = (buildPeriodicPackAux 32 ck kShift (2 * kShift) (2 * bw) (repUnit (3 * bw) p3Rem)).reverse := by
          dsimp [uCk, buildPeriodicPack]; rw [ite_eq_right (by rw [hnot_stop]; decide)]
        set stepsP := buildPeriodicPackAux 32 ck kShift (2 * kShift) (2 * bw) (repUnit (3 * bw) p3Rem)
        set steps0 := buildPackStepsAux 32 ck kShift (2 * kShift)
        set lo := akShift &&& ms1
        set hi := (akShift &&& mHi3) >>> bw
        have hy_def : yLoc = applyUnpack stepsP.reverse lo ||| (applyUnpack stepsP.reverse hi <<< kShift) := by
          dsimp [yLoc]; rw [huCk_eq]
          cases hrev : stepsP.reverse with
          | nil =>
              -- impossible since ck >= 2 and fuel = 32, stepsP is .cons ...
              exfalso
              have hcons : ∃ g me mo rest, stepsP = .cons g me mo rest := by
                dsimp [stepsP, buildPeriodicPackAux]
                rw [ite_eq_right (by rw [hnot_stop]; decide)]
                exact ⟨_, _, _, _, rfl⟩
              rcases hcons with ⟨g, me, mo, rest, hsp⟩
              rw [hsp] at hrev
              have hne : ∀ s a b c d, PackSteps.reverseAux s (.cons a b c d) ≠ .nil := by
                intro s; induction s with
                | nil => intros; simp [PackSteps.reverseAux]
                | cons g' me' mo' r' ih => intros; simp [PackSteps.reverseAux]; exact ih _ _ _ _
              exact absurd hrev (hne rest g me mo .nil)
          | cons g me mo rest => rfl
        rw [hy_def]
        have hspan : (ck - 1) * kShift < bw := by
          have : (ck - 1) * kShift + kShift = ck * kShift := by
            conv_rhs => rw [show ck = (ck - 1) + 1 by omega, Nat.succ_mul]
          omega
        have hlo_hi : ∀ j, p3Rem * (3 * bw) ≤ j → lo.testBit j = false := by
          intro j hj
          have hdiv_ge : p3Rem ≤ j / (3 * bw) := (Nat.le_div_iff_mul_le (by omega)).2 hj
          dsimp [lo]; rw [Nat.testBit_and, hms1 j, decide_eq_false (by omega), Bool.and_false]
        have hlo_bw : ∀ p, p < p3Rem → ∀ r, bw ≤ r → (blockSlice (3 * bw) p lo).testBit r = false := by
          intro p hp r hr
          rw [testBit_blockSlice]
          by_cases hr3 : r < 3 * bw
          · rw [decide_eq_true hr3, Bool.true_and]
            dsimp [lo]
            have hpos : p * (3 * bw) + r = r + p * (3 * bw) := by ring
            rw [Nat.testBit_and, hms1, hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr3,
                decide_eq_false (by omega), Bool.and_false]
          · simp [hr3]
        have hhi_hi : ∀ j, p3Rem * (3 * bw) ≤ j → hi.testBit j = false := by
          intro j hj
          dsimp [hi, mHi3]
          rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
              decide_eq_true (by omega), Bool.true_and, show bw + j - bw = j by omega,
              hms1 j]
          have hdiv_ge : p3Rem ≤ j / (3 * bw) := (Nat.le_div_iff_mul_le (by omega)).2 hj
          rw [decide_eq_false (by omega), Bool.and_false]
        have hhi_bw : ∀ p, p < p3Rem → ∀ r, bw ≤ r → (blockSlice (3 * bw) p hi).testBit r = false := by
          intro p hp r hr
          rw [testBit_blockSlice]
          by_cases hr3 : r < 3 * bw
          · rw [decide_eq_true hr3, Bool.true_and]
            dsimp [hi, mHi3]
            have hpos : p * (3 * bw) + r = r + p * (3 * bw) := by ring
            rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
                decide_eq_true (by omega), Bool.true_and,
                show bw + (p * (3 * bw) + r) - bw = p * (3 * bw) + r by omega,
                hms1, hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr3,
                decide_eq_false (by omega), Bool.and_false]
          · simp [hr3]
        have hpu_lo := periodicUnpackAux_spec 32 ck kShift bw p3Rem lo
          hkS_pos hbw_pos hck_pos hck_32 (Nat.le_refl 32) hspan hp3_pos hp3_64
          hlo_hi hlo_bw (by rw [hbw_comm]; exact hlo_bw)
        have hpu_hi := periodicUnpackAux_spec 32 ck kShift bw p3Rem hi
          hkS_pos hbw_pos hck_pos hck_32 (Nat.le_refl 32) hspan hp3_pos hp3_64
          hhi_hi hhi_bw (by rw [hbw_comm]; exact hhi_bw)
        dsimp only at hpu_lo hpu_hi
        have happ_eq : ∀ X, applyUnpack stepsP.reverse X = unpackRec stepsP X := by
          intro X; unfold applyUnpack
          by_cases hX0 : X = 0
          · subst hX0
            simp only [beq_self_eq_true, ↓reduceIte]
            suffices ∀ s, unpackRec s 0 = 0 from (this stepsP).symm
            intro s; induction s with
            | nil => rfl
            | cons g me mo rest ih => simp [unpackRec, ih]
          · rw [beq_false_of_ne hX0]; simp [applyUnpackLoop_reverse]
        rw [happ_eq lo, happ_eq hi]
        -- Characterization of (unpackRec stepsP X).testBit (p * (3 * bw) + r) for p < p3Rem, r < 3 * bw
        have hslice_lo : ∀ p, p < p3Rem → ∀ r, r < 3 * bw →
            (unpackRec stepsP lo).testBit (p * (3 * bw) + r) =
              if r / (2 * kShift) < ck ∧ r % (2 * kShift) < kShift then
                lo.testBit (p * (3 * bw) + ((r / (2 * kShift)) * kShift + r % (2 * kShift)))
              else false := by
          intro p hp r hr
          have h1 : (unpackRec stepsP lo).testBit (p * (3 * bw) + r) =
              (blockSlice (3 * bw) p (unpackRec stepsP lo)).testBit r := by
            rw [testBit_blockSlice, decide_eq_true hr, Bool.true_and]
          rw [h1, hpu_lo.2 p hp, unpackRecAux_spec 32 ck kShift (2 * kShift) _ hkS_pos (by omega)
              hck_pos hck_32 (Nat.le_refl 32) (by rw [hbw_comm]; exact hlo_bw p hp) r]
          by_cases hc : r / (2 * kShift) < ck ∧ r % (2 * kShift) < kShift
          · simp only [ite_eq_left hc, testBit_blockSlice]
            have hlt3 : (r / (2 * kShift)) * kShift + r % (2 * kShift) < 3 * bw := by
              have hle : (r / (2 * kShift) + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc.1
              have h2 : (r / (2 * kShift) + 1) * kShift = (r / (2 * kShift)) * kShift + kShift := Nat.succ_mul _ _
              rw [hbw_comm] at hle; omega
            rw [decide_eq_true hlt3, Bool.true_and]
          · simp only [ite_eq_right hc]
        have hslice_hi : ∀ p, p < p3Rem → ∀ r, r < 3 * bw →
            (unpackRec stepsP hi).testBit (p * (3 * bw) + r) =
              if r / (2 * kShift) < ck ∧ r % (2 * kShift) < kShift then
                hi.testBit (p * (3 * bw) + ((r / (2 * kShift)) * kShift + r % (2 * kShift)))
              else false := by
          intro p hp r hr
          have h1 : (unpackRec stepsP hi).testBit (p * (3 * bw) + r) =
              (blockSlice (3 * bw) p (unpackRec stepsP hi)).testBit r := by
            rw [testBit_blockSlice, decide_eq_true hr, Bool.true_and]
          rw [h1, hpu_hi.2 p hp, unpackRecAux_spec 32 ck kShift (2 * kShift) _ hkS_pos (by omega)
              hck_pos hck_32 (Nat.le_refl 32) (by rw [hbw_comm]; exact hhi_bw p hp) r]
          by_cases hc : r / (2 * kShift) < ck ∧ r % (2 * kShift) < kShift
          · simp only [ite_eq_left hc, testBit_blockSlice]
            have hlt3 : (r / (2 * kShift)) * kShift + r % (2 * kShift) < 3 * bw := by
              have hle : (r / (2 * kShift) + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc.1
              have h2 : (r / (2 * kShift) + 1) * kShift = (r / (2 * kShift)) * kShift + kShift := Nat.succ_mul _ _
              rw [hbw_comm] at hle; omega
            rw [decide_eq_true hlt3, Bool.true_and]
          · simp only [ite_eq_right hc]
        -- Notice: for ANY j, if (unpackRec stepsP X).testBit j = true, then j / (3 * bw) < p3Rem and j % (3 * bw) < 2 * bw - kShift!
        have hsupp_hi : ∀ j, (unpackRec stepsP hi).testBit j = true →
            j / (3 * bw) < p3Rem ∧ j % (3 * bw) + kShift < 2 * bw := by
          intro j hj
          have hj_lt : j < p3Rem * (3 * bw) := by
            by_contra hge; rw [hpu_hi.1 j (by omega)] at hj; cases hj
          set p := j / (3 * bw)
          set r := j % (3 * bw)
          have hp : p < p3Rem := (Nat.div_lt_iff_lt_mul (by omega)).2 hj_lt
          have hr : r < 3 * bw := Nat.mod_lt _ (by omega)
          have hdm := Nat.div_add_mod j (3 * bw)
          have hj_eq : j = p * (3 * bw) + r := by dsimp [p, r]; rw [Nat.mul_comm] at hdm; exact hdm.symm
          rw [hj_eq, hslice_hi p hp r hr] at hj
          by_cases hc : r / (2 * kShift) < ck ∧ r % (2 * kShift) < kShift
          · refine ⟨hp, ?_⟩
            have hdm_r := Nat.div_add_mod r (2 * kShift)
            have hle : (r / (2 * kShift) + 1) * (2 * kShift) ≤ ck * (2 * kShift) :=
              Nat.mul_le_mul_right (2 * kShift) hc.1
            have h1 : (r / (2 * kShift) + 1) * (2 * kShift) = (2 * kShift) * (r / (2 * kShift)) + 2 * kShift := by ring
            have h2 : ck * (2 * kShift) = 2 * bw := by dsimp [bw]; ring
            omega
          · rw [ite_eq_right hc] at hj; cases hj
        refine ⟨?_, ?_⟩
        · intro j hj
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hj
          rcases hj with hj1 | hj2
          · have hj_lt : j < p3Rem * (3 * bw) := by
              by_contra hge; rw [hpu_lo.1 j (by omega)] at hj1; cases hj1
            set p := j / (3 * bw)
            set r := j % (3 * bw)
            have hp : p < p3Rem := (Nat.div_lt_iff_lt_mul (by omega)).2 hj_lt
            have hr : r < 3 * bw := Nat.mod_lt _ (by omega)
            have hdm := Nat.div_add_mod j (3 * bw)
            have hj_eq : j = p * (3 * bw) + r := by dsimp [p, r]; rw [Nat.mul_comm] at hdm; exact hdm.symm
            rw [hj_eq, hslice_lo p hp r hr] at hj1
            by_cases hc : r / (2 * kShift) < ck ∧ r % (2 * kShift) < kShift
            · refine ⟨hp, ?_⟩
              have hdm_r := Nat.div_add_mod r (2 * kShift)
              have hle : (r / (2 * kShift) + 1) * (2 * kShift) ≤ ck * (2 * kShift) :=
                Nat.mul_le_mul_right (2 * kShift) hc.1
              have h1 : (r / (2 * kShift) + 1) * (2 * kShift) = (2 * kShift) * (r / (2 * kShift)) + 2 * kShift := by ring
              have h2 : ck * (2 * kShift) = 2 * bw := by dsimp [bw]; ring
              omega
            · rw [ite_eq_right hc] at hj1; cases hj1
          · rw [Bool.and_eq_true, decide_eq_true_eq] at hj2
            obtain ⟨hp0, hr0⟩ := hsupp_hi (j - kShift) hj2.2
            have hdm := Nat.div_add_mod (j - kShift) (3 * bw)
            set p0 := (j - kShift) / (3 * bw)
            set r0 := (j - kShift) % (3 * bw)
            have hj_eq : j = (r0 + kShift) + p0 * (3 * bw) := by rw [Nat.mul_comm] at hdm; omega
            rw [hj_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            exact ⟨hp0, hr0⟩
        · intro hi' c u' hhi' hc hu'
          set r := c * (2 * kShift) + u'
          have hr_2bw : r < 2 * bw := by
            have hle : (c + 1) * (2 * kShift) ≤ ck * (2 * kShift) := Nat.mul_le_mul_right _ hc
            have h1 : (c + 1) * (2 * kShift) = c * (2 * kShift) + 2 * kShift := Nat.succ_mul _ _
            have h2 : ck * (2 * kShift) = 2 * bw := by dsimp [bw]; ring
            omega
          have hr_pos : r = u' + c * (2 * kShift) := by dsimp [r]; ring
          have hdiv_r : r / (2 * kShift) = c := by
            rw [hr_pos, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu', Nat.zero_add]
          have hmod_r : r % (2 * kShift) = u' := by
            rw [hr_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu']
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, show hi' * (3 * bw) + (c * (2 * kShift) + u') = hi' * (3 * bw) + r from rfl,
              hslice_lo hi' hhi' r (by omega), hdiv_r, hmod_r]
          by_cases hu_lo : u' < kShift
          · rw [ite_eq_left ⟨hc, hu_lo⟩]
            have hrhs0 : (decide (hi' * (3 * bw) + r ≥ kShift) &&
                (unpackRec stepsP hi).testBit (hi' * (3 * bw) + r - kShift)) = false := by
              cases hb_chk : (decide (hi' * (3 * bw) + r ≥ kShift) &&
                  (unpackRec stepsP hi).testBit (hi' * (3 * bw) + r - kShift))
              · rfl
              · exfalso
                rw [Bool.and_eq_true, decide_eq_true_eq] at hb_chk
                by_cases hr_ge : r ≥ kShift
                · have hc_pos : 1 ≤ c := by
                    cases c with
                    | zero => dsimp [r] at hr_ge; omega
                    | succ _ => omega
                  have hsub : hi' * (3 * bw) + r - kShift = hi' * (3 * bw) + (r - kShift) := by omega
                  rw [hsub, hslice_hi hi' hhi' (r - kShift) (by omega)] at hb_chk
                  have hr_sub : r - kShift = (kShift + u') + (c - 1) * (2 * kShift) := by
                    dsimp [r]
                    have : c * (2 * kShift) = (c - 1) * (2 * kShift) + 2 * kShift := by
                      conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.succ_mul]
                    omega
                  have hmod_sub : (r - kShift) % (2 * kShift) = kShift + u' := by
                    rw [hr_sub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  rw [ite_eq_right (by rw [hmod_sub]; omega)] at hb_chk
                  cases hb_chk.2
                · have hhi_pos : 1 ≤ hi' := by
                    cases hi' with
                    | zero => simp at hb_chk; omega
                    | succ _ => omega
                  obtain ⟨_, hmod_lt⟩ := hsupp_hi (hi' * (3 * bw) + r - kShift) hb_chk.2
                  have hsub : hi' * (3 * bw) + r - kShift = (3 * bw + r - kShift) + (hi' - 1) * (3 * bw) := by
                    have : hi' * (3 * bw) = (hi' - 1) * (3 * bw) + 3 * bw := by
                      conv_lhs => rw [show hi' = (hi' - 1) + 1 by omega, Nat.succ_mul]
                    omega
                  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod_lt
                  omega
            rw [hrhs0, Bool.or_false]
            dsimp [lo, akShift]
            have hlt_bw : c * kShift + u' < bw := by
              have hle : (c + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc
              have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul _ _
              rw [hbw_comm] at hle; omega
            have hpos_lo : hi' * (3 * bw) + (c * kShift + u') = (c * kShift + u') + hi' * (3 * bw) := by ring
            rw [Nat.testBit_and, hms1, hpos_lo, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by omega), decide_eq_true ⟨hhi', hlt_bw⟩, Bool.and_true,
                Nat.testBit_shiftRight]
            have hidx : bw + ((c * kShift + u') + hi' * (3 * bw)) =
                (3 * hi' + 1) * (ck * kShift) + (c * kShift + u') := by dsimp [bw]; ring
            rw [hidx, hak_val (3 * hi' + 1) c u' (by rw [hp3_step]; omega) hc hu_lo,
                Nat.div_eq_of_lt hu_lo, Nat.mod_eq_of_lt hu_lo, Nat.add_zero]
          · rw [ite_eq_right (by omega), Bool.false_or]
            have hge_kS : hi' * (3 * bw) + r ≥ kShift := by dsimp [r]; omega
            have hsub : hi' * (3 * bw) + r - kShift = hi' * (3 * bw) + (c * (2 * kShift) + (u' - kShift)) := by
              dsimp [r]; omega
            have hsub_pos : c * (2 * kShift) + (u' - kShift) = (u' - kShift) + c * (2 * kShift) := by ring
            have hdiv_s : (c * (2 * kShift) + (u' - kShift)) / (2 * kShift) = c := by
              rw [hsub_pos, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hmod_s : (c * (2 * kShift) + (u' - kShift)) % (2 * kShift) = u' - kShift := by
              rw [hsub_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [decide_eq_true hge_kS, Bool.true_and, hsub,
                hslice_hi hi' hhi' _ (by omega), hdiv_s, hmod_s, ite_eq_left ⟨hc, by omega⟩]
            dsimp [hi, mHi3, akShift]
            have hlt_bw : c * kShift + (u' - kShift) < bw := by
              have hle : (c + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc
              have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul _ _
              rw [hbw_comm] at hle; omega
            set pos_hi := hi' * (3 * bw) + (c * kShift + (u' - kShift))
            have hpos_hi_eq : pos_hi = (c * kShift + (u' - kShift)) + hi' * (3 * bw) := by dsimp [pos_hi]; ring
            rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
                decide_eq_true (by omega), Bool.true_and,
                show bw + pos_hi - bw = pos_hi by omega,
                hms1 pos_hi, hpos_hi_eq, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by omega), decide_eq_true ⟨hhi', hlt_bw⟩, Bool.and_true,
                Nat.testBit_shiftRight]
            have hu_div1 : u' / kShift = 1 := by
              rw [show u' = (u' - kShift) + 1 * kShift by omega,
                  Nat.add_mul_div_right _ _ hkS_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hu_mod1 : u' % kShift = u' - kShift := by
              conv_lhs => rw [show u' = (u' - kShift) + 1 * kShift by omega]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hidx : bw + (bw + ((c * kShift + (u' - kShift)) + hi' * (3 * bw))) =
                (3 * hi' + 2) * (ck * kShift) + (c * kShift + (u' - kShift)) := by dsimp [bw]; ring
            rw [hidx, hak_val (3 * hi' + 2) c (u' - kShift) (by rw [hp3_step]; omega) hc (by omega),
                hu_div1, hu_mod1]
    -- Now conclude all 4 postconditions using `hst1` and `testBit_applyStride` on `yLoc`!
    have hst23 := testBit_applyStride (nb := p3Rem) (w := 2 * bw) (sIn := 3 * bw) (sOut := wNext)
      (X := yLoc) (by omega) (by omega) (by omega) hp3_pos hp3_32 hyLoc_spec.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [hst1 j]
      have hdiv_ge : p3Rem ≤ j / wCur := (Nat.le_div_iff_mul_le (by omega)).2 hj
      exact ite_eq_right (by omega)
    · intro hi' c u hhi' hc hu
      have hr_wCur : c * kShift + u < wCur := by
        have hle : (c + 1) * kShift ≤ Nat.choose (t + 1) k * kShift := Nat.mul_le_mul_right kShift hc
        have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul _ _
        dsimp [wCur]; omega
      set pos := hi' * wCur + (c * kShift + u)
      have hpos_eq : pos = (c * kShift + u) + hi' * wCur := by dsimp [pos]; ring
      have hdiv_pos : pos / wCur = hi' := by
        rw [hpos_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_wCur, Nat.zero_add]
      have hmod_pos : pos % wCur = c * kShift + u := by
        rw [hpos_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_wCur]
      rw [hst1 pos, hdiv_pos, hmod_pos]
      by_cases hc_lt : c < ck
      · have hr_bw : c * kShift + u < bw := by
          have hle : (c + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc_lt
          have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul _ _
          rw [hbw_comm] at hle; omega
        rw [ite_eq_left ⟨hhi', hr_bw⟩, ite_eq_left hc_lt, Nat.testBit_and]
        have hpos3 : hi' * (3 * bw) + (c * kShift + u) = (c * kShift + u) + hi' * (3 * bw) := by ring
        rw [hms1, hpos3, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
            Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
            decide_eq_true ⟨hhi', hr_bw⟩, Bool.and_true]
        have hidx : (c * kShift + u) + hi' * (3 * bw) = (3 * hi') * (ck * kShift) + (c * kShift + u) := by
          dsimp [bw]; ring
        rw [hidx, hak_val (3 * hi') c u (by rw [hp3_step]; omega) hc_lt hu]
      · have hr_ge : bw ≤ c * kShift + u := by
          have hle : ck * kShift ≤ c * kShift := Nat.mul_le_mul_right kShift (by omega)
          rw [hbw_comm] at hle; omega
        rw [ite_eq_right (by omega), ite_eq_right hc_lt]
    · intro j hj
      change (applyStride _ yLoc <<< wNext0).testBit j = false
      rw [Nat.testBit_shiftLeft]
      by_cases hj_ge : j ≥ wNext0
      · rw [decide_eq_true hj_ge, Bool.true_and, hst23 (j - wNext0), ite_eq_right]
        rintro ⟨hdiv_lt, hmod_lt⟩
        have hdm := Nat.div_add_mod (j - wNext0) wNext
        have hle : ((j - wNext0) / wNext + 1) * wNext ≤ p3Rem * wNext :=
          Nat.mul_le_mul_right wNext hdiv_lt
        have h1 : ((j - wNext0) / wNext + 1) * wNext = wNext * ((j - wNext0) / wNext) + (wNext0 + 2 * bw) := by
          rw [hwNext_eq]; ring
        omega
      · simp [hj_ge]
    · intro hi' c u' hhi' hc hu'
      change (applyStride _ yLoc <<< wNext0).testBit (hi' * wNext + (c * (1 <<< (k + 1)) + u')) = _
      rw [Nat.testBit_shiftLeft]
      have hr_wNext : c * (1 <<< (k + 1)) + u' < wNext := by
        have hle : (c + 1) * (1 <<< (k + 1)) ≤ Nat.choose (t + 1) (k + 1) * (1 <<< (k + 1)) :=
          Nat.mul_le_mul_right _ hc
        have h1 : (c + 1) * (1 <<< (k + 1)) = c * (1 <<< (k + 1)) + (1 <<< (k + 1)) := Nat.succ_mul _ _
        dsimp [wNext]; omega
      set pos := hi' * wNext + (c * (1 <<< (k + 1)) + u')
      by_cases hc_lt : c < Nat.choose t (k + 1)
      · rw [ite_eq_left hc_lt]
        have hr_n0 : c * (1 <<< (k + 1)) + u' < wNext0 := by
          have hle : (c + 1) * (1 <<< (k + 1)) ≤ Nat.choose t (k + 1) * (1 <<< (k + 1)) :=
            Nat.mul_le_mul_right _ hc_lt
          have h1 : (c + 1) * (1 <<< (k + 1)) = c * (1 <<< (k + 1)) + (1 <<< (k + 1)) := Nat.succ_mul _ _
          dsimp [wNext0]; omega
        by_cases hp_ge : pos ≥ wNext0
        · have hhi_pos : 1 ≤ hi' := by
            cases hi' with
            | zero => dsimp [pos] at hp_ge; omega
            | succ _ => omega
          rw [decide_eq_true hp_ge, Bool.true_and, hst23 (pos - wNext0), ite_eq_right]
          rintro ⟨_, hmod_lt⟩
          have hsub : pos - wNext0 = (2 * bw + (c * (1 <<< (k + 1)) + u')) + (hi' - 1) * wNext := by
            dsimp [pos]
            have hmul_hi : hi' * wNext = (hi' - 1) * wNext + wNext := by
              conv_lhs => rw [show hi' = (hi' - 1) + 1 by omega, Nat.succ_mul]
            omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod_lt
          omega
        · simp [hp_ge]
      · rw [ite_eq_right hc_lt]
        have hr_ge_n0 : wNext0 ≤ c * (1 <<< (k + 1)) + u' := by
          have hle : Nat.choose t (k + 1) * (1 <<< (k + 1)) ≤ c * (1 <<< (k + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp [wNext0]; omega
        have hp_ge : pos ≥ wNext0 := by dsimp [pos]; omega
        set c' := c - Nat.choose t (k + 1)
        have hc'_lt : c' < ck := by
          have : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) := Nat.choose_succ_succ t k
          omega
        have hsub_r : c * (1 <<< (k + 1)) + u' - wNext0 = c' * (2 * kShift) + u' := by
          dsimp [c', wNext0]
          have h1 : c = Nat.choose t (k + 1) + (c - Nat.choose t (k + 1)) := by omega
          conv_lhs => rw [h1, Nat.add_mul]
          rw [hkS_succ]; omega
        have hr'_lt : c' * (2 * kShift) + u' < 2 * bw := by
          have hle : (c' + 1) * (2 * kShift) ≤ ck * (2 * kShift) := Nat.mul_le_mul_right _ hc'_lt
          have h1 : (c' + 1) * (2 * kShift) = c' * (2 * kShift) + 2 * kShift := Nat.succ_mul _ _
          have h2 : ck * (2 * kShift) = 2 * bw := by dsimp [bw]; ring
          rw [hkS_succ] at hu'; omega
        have hsub_pos : pos - wNext0 = (c' * (2 * kShift) + u') + hi' * wNext := by
          dsimp [pos]; omega
        have hdiv_sub : (pos - wNext0) / wNext = hi' := by
          rw [hsub_pos, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod_sub : (pos - wNext0) % wNext = c' * (2 * kShift) + u' := by
          rw [hsub_pos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [decide_eq_true hp_ge, Bool.true_and, hst23 (pos - wNext0), hdiv_sub, hmod_sub,
            ite_eq_left ⟨hhi', hr'_lt⟩,
            hyLoc_spec.2 hi' c' u' hhi' hc'_lt (by rw [← hkS_succ]; exact hu')]

theorem fwdTailS_spec :
    ∀ (len off d t : Nat) (f : Nat → Bool) (prevYs : Nat) (A : List Nat),
      d ≤ 13 → t < d → off + len = t →
      PascalStageInv d t f A →
      (∀ j, pow3 (d - 1 - t) * (Nat.choose (t + 1) (off + 1) * (1 <<< (off + 1))) ≤ j →
        prevYs.testBit j = false) →
      (∀ hi' c u', hi' < pow3 (d - 1 - t) → c < Nat.choose (t + 1) (off + 1) → u' < 1 <<< (off + 1) →
        prevYs.testBit (hi' * (Nat.choose (t + 1) (off + 1) * (1 <<< (off + 1))) + (c * (1 <<< (off + 1)) + u')) =
          if c < Nat.choose t (off + 1) then false
          else f ((3 * hi' + (1 + u' / (1 <<< off))) * pow3 t + pascalComp t off (c - Nat.choose t (off + 1)) (u' % (1 <<< off)))) →
      let out := fwdTailS prevYs
        ((List.range len).map (fun i => mkFwdRowS d t (off + 1 + i)))
        (A.drop (off + 1))
      out.length = len + 1 ∧
      ∀ idx, idx ≤ len →
        let kp := off + 1 + idx
        (∀ j, pow3 (d - 1 - t) * (Nat.choose (t + 1) kp * (1 <<< kp)) ≤ j →
          (out.getD idx 0).testBit j = false) ∧
        (∀ hi' c u, hi' < pow3 (d - 1 - t) → c < Nat.choose (t + 1) kp → u < 1 <<< kp →
          (out.getD idx 0).testBit (hi' * (Nat.choose (t + 1) kp * (1 <<< kp)) + (c * (1 <<< kp) + u)) =
            f (hi' * pow3 (t + 1) + pascalComp (t + 1) kp c u))
  | 0, off, d, t, f, prevYs, A, _hd, _ht, hoff, hInv, hy_high, hy_val => by
      have hoff_eq : off = t := by omega
      subst hoff_eq
      have hdrop_nil : A.drop (off + 1) = [] := List.drop_eq_nil_of_le (by rw [hInv.1])
      simp only [List.range_zero, List.map_nil, hdrop_nil, fwdTailS]
      refine ⟨rfl, fun idx hidx => ?_⟩
      have hidx0 : idx = 0 := by omega
      subst hidx0
      simp only [Nat.add_zero, List.getD_cons_zero]
      refine ⟨hy_high, fun hi' c u hhi' hc hu => ?_⟩
      rw [hy_val hi' c u hhi' hc hu, pascalComp_succ_succ]
      have hcz : Nat.choose off (off + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hk0_pos : 0 < 1 <<< off := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos off
      have hsh_succ : 1 <<< (off + 1) = (1 <<< off) * 2 := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]
      have hu_div_lt : u / (1 <<< off) < 2 :=
        (Nat.div_lt_iff_lt_mul hk0_pos).2 (by rw [Nat.mul_comm, ← hsh_succ]; exact hu)
      rw [Nat.mod_eq_of_lt hu_div_lt]
      congr 1
      set dt := 1 + u / (1 <<< off)
      show (3 * hi' + dt) * pow3 off + _ = hi' * (3 * pow3 off) + (dt * pow3 off + _)
      ring
  | len + 1, off, d, t, f, prevYs, A, hd, ht, hoff, hInv, hy_high, hy_val => by
      have hoff_lt : off < t := by omega
      have hA_len : off + 1 < A.length := by rw [hInv.1]; omega
      have hdrop_cons : A.drop (off + 1) = A.getD (off + 1) 0 :: A.drop ((off + 1) + 1) := by
        rw [List.drop_eq_getElem_cons hA_len, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hA_len]
        rfl
      have hrows_cons : (List.range (len + 1)).map (fun i => mkFwdRowS d t (off + 1 + i)) =
          mkFwdRowS d t (off + 1) :: (List.range len).map (fun i => mkFwdRowS d t ((off + 1) + 1 + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons rfl ?_
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp_apply]; congr 1; omega
      have hcell := fwdCellS_spec (d := d) (t := t) (k := off + 1) (f := f) (ak := A.getD (off + 1) 0)
        hd ht (by omega) (hInv.2.1 (off + 1) (by omega))
        (fun hi c u hhi hc hu => hInv.2.2 hi (off + 1) c u hhi (by omega) hc hu)
      dsimp only at hcell
      rcases hcell with ⟨hx1_high, hx1_val, hyk_high, hyk_val⟩
      set cy := fwdCellS (mkFwdRowS d t (off + 1)) (A.getD (off + 1) 0)
      have ih := fwdTailS_spec len (off + 1) d t f cy.2 A hd ht (by omega) hInv hyk_high hyk_val
      dsimp only at ih
      rw [hrows_cons, hdrop_cons]
      unfold fwdTailS
      set tail0 := fwdTailS cy.2
        ((List.range len).map (fun i => mkFwdRowS d t ((off + 1) + 1 + i)))
        (List.drop ((off + 1) + 1) A)
      change ((cy.1 ||| prevYs) :: tail0).length = len + 1 + 1 ∧ _
      refine ⟨by rw [List.length_cons, ih.1], fun idx hidx => ?_⟩
      cases idx with
      | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          refine ⟨fun j hj => by rw [Nat.testBit_or, hx1_high j hj, hy_high j hj, Bool.or_false], ?_⟩
          intro hi' c u hhi' hc hu
          rw [Nat.testBit_or, hx1_val hi' c u hhi' hc hu, hy_val hi' c u hhi' hc hu, pascalComp_succ_succ]
          by_cases hc_lt : c < Nat.choose t (off + 1)
          · simp only [ite_eq_left hc_lt, Bool.or_false]
            congr 1
            show (3 * hi') * pow3 t + _ = hi' * (3 * pow3 t) + _
            ring
          · simp only [ite_eq_right hc_lt, Bool.false_or]
            have hk0_pos : 0 < 1 <<< off := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos off
            have hsh_succ : 1 <<< (off + 1) = (1 <<< off) * 2 := by
              simp [Nat.shiftLeft_eq, Nat.pow_succ]
            have hu_div_lt : u / (1 <<< off) < 2 :=
              (Nat.div_lt_iff_lt_mul hk0_pos).2 (by rw [Nat.mul_comm, ← hsh_succ]; exact hu)
            rw [Nat.mod_eq_of_lt hu_div_lt]
            congr 1
            set dt := 1 + u / (1 <<< off)
            show (3 * hi' + dt) * pow3 t + _ = hi' * (3 * pow3 t) + (dt * pow3 t + _)
            ring
      | succ idx' =>
          simp only [List.getD_cons_succ, show off + 1 + (idx' + 1) = (off + 1) + 1 + idx' by omega]
          exact ih.2 idx' (by omega)

theorem fwdExecS_spec {d t : Nat} {f : Nat → Bool} {A : List Nat}
    (hd : d ≤ 13) (ht : t < d) (hInv : PascalStageInv d t f A) :
    PascalStageInv d (t + 1) f (fwdExecS (mkFwdStepS d t) A) := by
  have hA_pos : 0 < A.length := by rw [hInv.1]; omega
  have hA_cons : A = A.getD 0 0 :: A.drop (0 + 1) := by
    rcases A with _ | ⟨a0, as⟩
    · simp at hA_pos
    · rfl
  have hrows_cons : (mkFwdStepS d t).rows =
      mkFwdRowS d t 0 :: (List.range t).map (fun i => mkFwdRowS d t (0 + 1 + i)) := by
    dsimp [mkFwdStepS]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl ?_
    apply List.map_congr_left
    intro i _; dsimp only [Function.comp_apply]; congr 1; omega
  have hcell0 := fwdCellS_spec (d := d) (t := t) (k := 0) (f := f) (ak := A.getD 0 0)
    hd ht (Nat.zero_le t) (hInv.2.1 0 (Nat.zero_le t))
    (fun hi c u hhi hc hu => hInv.2.2 hi 0 c u hhi (Nat.zero_le t) hc hu)
  dsimp only at hcell0
  rcases hcell0 with ⟨hx10_high, hx10_val, hy0_high, hy0_val⟩
  set c0 := fwdCellS (mkFwdRowS d t 0) (A.getD 0 0)
  have htail := fwdTailS_spec t 0 d t f c0.2 A hd ht (Nat.zero_add t) hInv hy0_high hy0_val
  dsimp only at htail
  have hexec : fwdExecS (mkFwdStepS d t) A =
      c0.1 :: fwdTailS c0.2
        ((List.range t).map (fun i => mkFwdRowS d t (0 + 1 + i)))
        (A.drop (0 + 1)) := by
    unfold fwdExecS
    rw [hrows_cons]
    conv_lhs => rw [hA_cons]
  rw [hexec]
  have hd_sub : d - (t + 1) = d - 1 - t := by omega
  refine ⟨by rw [List.length_cons, htail.1], ?_, ?_⟩
  · intro k hk j hj
    rw [hd_sub] at hj
    cases k with
    | zero =>
        simp only [List.getD_cons_zero]
        exact hx10_high j hj
    | succ idx =>
        simp only [List.getD_cons_succ]
        exact (htail.2 idx (by omega)).1 j (by simpa [show 0 + 1 + idx = idx + 1 by omega] using hj)
  · intro hi k c u hhi hk hc hu
    rw [hd_sub] at hhi
    cases k with
    | zero =>
        simp only [List.getD_cons_zero]
        have hc0_z : c = 0 := by simp at hc; omega
        have hu0_z : u = 0 := by simp at hu; omega
        subst hc0_z; subst hu0_z
        have hv := hx10_val hi 0 0 hhi (by simp) (by simp)
        simp only [Nat.choose_zero_right, Nat.shiftLeft_zero, Nat.mul_one, Nat.zero_add,
          pascalComp_zero_k] at hv ⊢
        rw [hv, ite_eq_left (by decide)]
        congr 1
        show 3 * hi * pow3 t + 0 = hi * (3 * pow3 t) + 0
        ring
    | succ idx =>
        simp only [List.getD_cons_succ]
        have hv := (htail.2 idx (by omega)).2 hi c u hhi
          (by simpa [show 0 + 1 + idx = idx + 1 by omega] using hc)
          (by simpa [show 0 + 1 + idx = idx + 1 by omega] using hu)
        simpa [show 0 + 1 + idx = idx + 1 by omega] using hv

theorem invBuildS_spec {d idx k : Nat} {f : Nat → Bool} {aCur aNext : Nat}
    (hd : d ≤ 13) (hidx : idx < d) (hk : k ≤ d - 1 - idx)
    (_hCur_high : ∀ j, pow3 idx * (Nat.choose (d - 1 - idx + 1) k * (1 <<< k)) ≤ j → aCur.testBit j = false)
    (hCur_val : ∀ hi' c u, hi' < pow3 idx → c < Nat.choose (d - 1 - idx + 1) k → u < 1 <<< k →
      aCur.testBit (hi' * (Nat.choose (d - 1 - idx + 1) k * (1 <<< k)) + (c * (1 <<< k) + u)) =
        f (hi' * pow3 (d - 1 - idx + 1) + pascalComp (d - 1 - idx + 1) k c u))
    (_hNext_high : ∀ j, pow3 idx * (Nat.choose (d - 1 - idx + 1) (k + 1) * (1 <<< (k + 1))) ≤ j → aNext.testBit j = false)
    (hNext_val : ∀ hi' c u, hi' < pow3 idx → c < Nat.choose (d - 1 - idx + 1) (k + 1) → u < 1 <<< (k + 1) →
      aNext.testBit (hi' * (Nat.choose (d - 1 - idx + 1) (k + 1) * (1 <<< (k + 1))) + (c * (1 <<< (k + 1)) + u)) =
        f (hi' * pow3 (d - 1 - idx + 1) + pascalComp (d - 1 - idx + 1) (k + 1) c u)) :
    let t := d - 1 - idx
    let out := invBuildS (mkInvBuildS d idx k) aCur aNext
    (∀ j, pow3 (d - t) * (Nat.choose t k * (1 <<< k)) ≤ j → out.testBit j = false) ∧
    (∀ hi c u, hi < pow3 (d - t) → c < Nat.choose t k → u < 1 <<< k →
      out.testBit (hi * (Nat.choose t k * (1 <<< k)) + (c * (1 <<< k) + u)) =
        f (hi * pow3 t + pascalComp t k c u)) := by
  set t := d - 1 - idx
  set p3Rem := pow3 idx
  have hp3_step : pow3 (d - t) = 3 * p3Rem := by
    have : d - t = idx + 1 := by omega
    rw [this]; rfl
  set ck := Nat.choose t k
  set kShift := 1 <<< k
  set bw := kShift * ck
  have hbw_comm : ck * kShift = bw := Nat.mul_comm ck kShift
  have hpr_t := (pascalRows_spec d).2 t (by omega)
  have hpr_t1 := (pascalRows_spec d).2 (t + 1) (by omega)
  have hck_eq : ((pascalRows d).getD t []).getD k 0 = ck := hpr_t.2 k
  have hck_next : ((pascalRows d).getD t []).getD (k + 1) 0 = Nat.choose t (k + 1) := hpr_t.2 (k + 1)
  have hc1_cur : ((pascalRows d).getD (t + 1) []).getD k 0 = Nat.choose (t + 1) k := hpr_t1.2 k
  have hc1_next : ((pascalRows d).getD (t + 1) []).getD (k + 1) 0 = Nat.choose (t + 1) (k + 1) := hpr_t1.2 (k + 1)
  have hck_pos : 1 ≤ ck := Nat.choose_pos hk
  have hkS_pos : 1 ≤ kShift := by
    dsimp [kShift]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
  have hbw_pos : 1 ≤ bw := Nat.mul_pos hkS_pos hck_pos
  have hp3_pos : 1 ≤ p3Rem := pow3_pos idx
  have hp3_32 : p3Rem ≤ 2 ^ 32 := pow3_le_32 (by omega)
  have hp3_64 : p3Rem < 2 ^ 64 := by omega
  have hck_32 : ck ≤ 2 ^ 32 :=
    le_trans (choose_le_two_pow t k) (Nat.pow_le_pow_right (by decide) (by omega))
  have hck_64 : ck < 2 ^ 64 := by omega
  have hkS_succ : 1 <<< (k + 1) = 2 * kShift := by
    dsimp [kShift]; simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
  set wCur := Nat.choose (t + 1) k * kShift
  set wNext0 := Nat.choose t (k + 1) * (1 <<< (k + 1))
  set wNext := Nat.choose (t + 1) (k + 1) * (1 <<< (k + 1))
  have hsh_cur : Nat.choose (t + 1) k <<< k = wCur := by dsimp [wCur, kShift]; simp [Nat.shiftLeft_eq]
  have hsh_n0 : Nat.choose t (k + 1) <<< (k + 1) = wNext0 := by dsimp [wNext0]; simp [Nat.shiftLeft_eq]
  have hsh_next : Nat.choose (t + 1) (k + 1) <<< (k + 1) = wNext := by dsimp [wNext]; simp [Nat.shiftLeft_eq]
  have hwCur_ge : bw ≤ wCur := by
    rw [← hbw_comm]; exact Nat.mul_le_mul_right kShift (choose_le_succ_left t k)
  have hwNext_eq : wNext = wNext0 + 2 * bw := by
    dsimp [wNext, wNext0, bw]
    rw [Nat.choose_succ_succ t k, hkS_succ]
    ring
  unfold invBuildS mkInvBuildS
  dsimp only
  change (let ck0 := ((pascalRows d).getD t []).getD k 0; _)
  -- simplify row lookups
  simp only [show d - 1 - idx = t from rfl, hck_eq, hck_next, hc1_cur, hc1_next, hsh_cur, hsh_n0, hsh_next]
  set mk0 := combMask wCur bw p3Rem
  set mk1_base := combMask wNext (2 * bw) p3Rem
  set mk1 := mk1_base <<< wNext0
  have hmk0 : ∀ j, mk0.testBit j = decide (j / wCur < p3Rem ∧ j % wCur < bw) :=
    testBit_combMask wCur bw p3Rem (by omega) hwCur_ge hp3_64
  have hmk1_b : ∀ j, mk1_base.testBit j = decide (j / wNext < p3Rem ∧ j % wNext < 2 * bw) :=
    testBit_combMask wNext (2 * bw) p3Rem (by omega) (by omega) hp3_64
  have hclean0 : ∀ j, (aCur &&& mk0).testBit j = true → j / wCur < p3Rem ∧ j % wCur < bw := by
    intro j hj; rw [Nat.testBit_and, hmk0 j, Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.2
  have hclean1 : ∀ j, (((aNext &&& mk1) >>> wNext0)).testBit j = true → j / wNext < p3Rem ∧ j % wNext < 2 * bw := by
    intro j hj
    dsimp [mk1] at hj
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
        Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        show wNext0 + j - wNext0 = j by omega, hmk1_b j, decide_eq_true_eq] at hj
    exact hj.2.2
  have hst1 := testBit_applyStride (nb := p3Rem) (w := bw) (sIn := wCur) (sOut := 3 * bw)
    (X := aCur &&& mk0) hbw_pos hwCur_ge (by omega) hp3_pos hp3_32 hclean0
  have hst23 := testBit_applyStride (nb := p3Rem) (w := 2 * bw) (sIn := wNext) (sOut := 3 * bw)
    (X := (aNext &&& mk1) >>> wNext0) (by omega) (by omega) (by omega) hp3_pos hp3_32 hclean1
  set x1s := applyStride (buildStrideOp p3Rem wCur (3 * bw)) (aCur &&& mk0)
  set ys := applyStride (buildStrideOp p3Rem wNext (3 * bw)) ((aNext &&& mk1) >>> wNext0)
  have hys_val : ∀ hi' c u', hi' < p3Rem → c < ck → u' < 2 * kShift →
      ys.testBit (hi' * (3 * bw) + (c * (2 * kShift) + u')) =
        f ((3 * hi' + (1 + u' / kShift)) * pow3 t + pascalComp t k c (u' % kShift)) := by
    intro hi' c u' hhi' hc hu'
    have hr_2bw : c * (2 * kShift) + u' < 2 * bw := by
      have hle : (c + 1) * (2 * kShift) ≤ ck * (2 * kShift) := Nat.mul_le_mul_right _ hc
      have h1 : (c + 1) * (2 * kShift) = c * (2 * kShift) + 2 * kShift := Nat.succ_mul _ _
      have h2 : ck * (2 * kShift) = 2 * bw := by dsimp [bw]; ring
      omega
    set pos3 := hi' * (3 * bw) + (c * (2 * kShift) + u')
    have hp3_eq : pos3 = (c * (2 * kShift) + u') + hi' * (3 * bw) := by dsimp [pos3]; ring
    rw [hst23 pos3, hp3_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
        Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
        ite_eq_left ⟨hhi', hr_2bw⟩, Nat.testBit_shiftRight, Nat.testBit_and]
    dsimp [mk1]
    set posN := hi' * wNext + (c * (2 * kShift) + u')
    have hpN_eq : posN = (c * (2 * kShift) + u') + hi' * wNext := by dsimp [posN]; ring
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega),
        Bool.true_and, show wNext0 + posN - wNext0 = posN by omega,
        hmk1_b posN, hpN_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
        Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
        decide_eq_true ⟨hhi', hr_2bw⟩, Bool.and_true]
    set c' := Nat.choose t (k + 1) + c
    have hc'_lt : c' < Nat.choose (t + 1) (k + 1) := by
      dsimp [c']
      have : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) := Nat.choose_succ_succ t k
      omega
    have hw_idx : wNext0 + posN = hi' * (Nat.choose (t + 1) (k + 1) * (1 <<< (k + 1))) + (c' * (1 <<< (k + 1)) + u') := by
      dsimp [posN, wNext0, wNext, c']; rw [hkS_succ]; ring
    rw [← hpN_eq, hw_idx, hNext_val hi' c' u' hhi' hc'_lt (by rw [hkS_succ]; exact hu'),
        pascalComp_succ_succ, ite_eq_right (by dsimp [c']; omega),
        show c' - Nat.choose t (k + 1) = c by dsimp [c']; omega]
    have hu_div_lt : u' / kShift < 2 := (Nat.div_lt_iff_lt_mul hkS_pos).2 hu'
    rw [Nat.mod_eq_of_lt hu_div_lt]
    congr 1
    set dt := 1 + u' / kShift
    show hi' * (3 * pow3 t) + (dt * pow3 t + _) = (3 * hi' + dt) * pow3 t + _
    ring
  -- Now prove uniform spec of `p23`!
  set mE0 := combMask (2 * kShift) kShift ck &&& ((1 <<< (2 * bw)) - 1)
  set mEven3 := repUnit (3 * bw) p3Rem * mE0
  set mOdd3 := mEven3 <<< kShift
  set pCk := buildPeriodicPack ck kShift (2 * kShift) (2 * bw) (3 * bw) p3Rem
  set p23 : Nat :=
    match pCk with
    | .nil => ys
    | pCk' =>
        let lo := applyPack pCk' (ys &&& mEven3)
        let hi := applyPack pCk' ((ys &&& mOdd3) >>> kShift)
        lo ||| (hi <<< bw)
  have hp23_spec :
      (∀ j, p23.testBit j = true → j / (3 * bw) < p3Rem ∧ j % (3 * bw) < 2 * bw) ∧
      (∀ hi' s c u, hi' < p3Rem → s < 2 → c < ck → u < kShift →
        p23.testBit (hi' * (3 * bw) + (s * bw + (c * kShift + u))) =
          f ((3 * hi' + (1 + s)) * pow3 t + pascalComp t k c u)) := by
    by_cases hck1 : ck ≤ 1
    · have hck_eq1 : ck = 1 := by omega
      have hpCk_nil : pCk = .nil := by
        dsimp [pCk, buildPeriodicPack]; rw [ite_eq_left (by simp [hck1])]
      have hp23_eq : p23 = ys := by dsimp [p23]; rw [hpCk_nil]
      rw [hp23_eq]
      have hbw_kS : bw = kShift := by dsimp [bw]; rw [hck_eq1, Nat.mul_one]
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [hst23 j] at hj
        by_cases hc : j / (3 * bw) < p3Rem ∧ j % (3 * bw) < 2 * bw
        · exact hc
        · rw [ite_eq_right hc] at hj; cases hj
      · intro hi' s c u hhi' hs hc hu
        have hc0 : c = 0 := by omega
        subst hc0
        simp only [Nat.zero_mul, Nat.zero_add]
        rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
        · have h1 : 0 * bw + u = 0 * (2 * kShift) + u := by simp
          rw [h1, hys_val hi' 0 u hhi' hc (by omega)]
          simp [Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu]
        · have h1 : 1 * bw + u = 0 * (2 * kShift) + (kShift + u) := by rw [hbw_kS]; omega
          rw [h1, hys_val hi' 0 (kShift + u) hhi' hc (by omega)]
          have hu_div : (kShift + u) / kShift = 1 := by
            rw [Nat.add_comm, show u + kShift = u + 1 * kShift by omega,
                Nat.add_mul_div_right _ _ hkS_pos, Nat.div_eq_of_lt hu, Nat.zero_add]
          have hu_mod : (kShift + u) % kShift = u := by
            rw [Nat.add_comm, show u + kShift = u + 1 * kShift by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
          rw [hu_div, hu_mod]
    · have hck2 : 2 ≤ ck := by omega
      have hnot_stop : (decide (ck ≤ 1) || (kShift == 2 * kShift)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
      set stepsP := buildPeriodicPackAux 32 ck kShift (2 * kShift) (2 * bw) (repUnit (3 * bw) p3Rem)
      have hpCk_eq : pCk = stepsP := by
        dsimp [pCk, buildPeriodicPack]; rw [ite_eq_right (by rw [hnot_stop]; decide)]
      have hp23_eq : p23 = applyPack stepsP (ys &&& mEven3) ||| (applyPack stepsP ((ys &&& mOdd3) >>> kShift) <<< bw) := by
        dsimp [p23]; rw [hpCk_eq]
        have hcons : ∃ g me mo rest, stepsP = .cons g me mo rest := by
          dsimp [stepsP, buildPeriodicPackAux]
          rw [ite_eq_right (by rw [hnot_stop]; decide)]
          exact ⟨_, _, _, _, rfl⟩
        rcases hcons with ⟨g, me, mo, rest, hsp⟩
        rw [hsp]
      rw [hp23_eq]
      have hmE0_lt : mE0 < 2 ^ (3 * bw) := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        dsimp [mE0]
        rw [Nat.testBit_and, Nat.shiftLeft_eq 1 (2 * bw), Nat.one_mul, Nat.testBit_two_pow_sub_one,
            decide_eq_false (by omega), Bool.and_false]
      have hrepE := testBit_repUnit_mul (P := 3 * bw) (count := p3Rem) (M := mE0) (by omega) hmE0_lt hp3_64
      have hmE_bit := testBit_combMask (2 * kShift) kShift ck (by omega) (by omega) hck_64
      have happ_pack : ∀ X, applyPack stepsP X = applyPackLoop stepsP X := by
        intro X; unfold applyPack
        by_cases hX0 : X = 0
        · subst hX0; simp only [beq_self_eq_true, ↓reduceIte]
          suffices ∀ s, applyPackLoop s 0 = 0 from (this stepsP).symm
          intro s; induction s with
          | nil => rfl
          | cons g me mo rest ih => simp [applyPackLoop, ih]
        · rw [beq_false_of_ne hX0]; simp
      rw [happ_pack, happ_pack]
      have hspan : (ck - 1) * kShift < bw := by
        have : (ck - 1) * kShift + kShift = ck * kShift := by
          conv_rhs => rw [show ck = (ck - 1) + 1 by omega, Nat.succ_mul]
        omega
      set Xlo := ys &&& mEven3
      set Xhi := (ys &&& mOdd3) >>> kShift
      have hXlo_hi : ∀ j, p3Rem * (3 * bw) ≤ j → Xlo.testBit j = false := by
        intro j hj
        have hdiv_ge : p3Rem ≤ j / (3 * bw) := (Nat.le_div_iff_mul_le (by omega)).2 hj
        dsimp [Xlo, mEven3]; rw [Nat.testBit_and, hrepE j, decide_eq_false (by omega), Bool.false_and, Bool.and_false]
      have hXlo_act : ∀ p, p < p3Rem → ∀ r, 2 * bw ≤ r → (blockSlice (3 * bw) p Xlo).testBit r = false := by
        intro p hp r hr
        rw [testBit_blockSlice]
        by_cases hr3 : r < 3 * bw
        · rw [decide_eq_true hr3, Bool.true_and]
          dsimp [Xlo, mEven3, mE0]
          have hpos : p * (3 * bw) + r = r + p * (3 * bw) := by ring
          rw [Nat.testBit_and, hrepE, hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr3,
              Nat.testBit_and, Nat.shiftLeft_eq 1 (2 * bw), Nat.one_mul, Nat.testBit_two_pow_sub_one,
              decide_eq_false (show ¬ (r < 2 * bw) by omega)]
          simp
        · simp [hr3]
      have hXhi_hi : ∀ j, p3Rem * (3 * bw) ≤ j → Xhi.testBit j = false := by
        intro j hj
        dsimp [Xhi, mOdd3, mEven3]
        rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
            decide_eq_true (by omega), Bool.true_and, show kShift + j - kShift = j by omega,
            hrepE j]
        have hdiv_ge : p3Rem ≤ j / (3 * bw) := (Nat.le_div_iff_mul_le (by omega)).2 hj
        simp [show ¬ (j / (3 * bw) < p3Rem) by omega]
      have hXhi_act : ∀ p, p < p3Rem → ∀ r, 2 * bw ≤ r → (blockSlice (3 * bw) p Xhi).testBit r = false := by
        intro p hp r hr
        rw [testBit_blockSlice]
        by_cases hr3 : r < 3 * bw
        · rw [decide_eq_true hr3, Bool.true_and]
          dsimp [Xhi, mOdd3, mEven3, mE0]
          have hpos : p * (3 * bw) + r = r + p * (3 * bw) := by ring
          rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
              decide_eq_true (by omega), Bool.true_and,
              show kShift + (p * (3 * bw) + r) - kShift = p * (3 * bw) + r by omega,
              hrepE, hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr3,
              Nat.testBit_and, Nat.shiftLeft_eq 1 (2 * bw), Nat.one_mul, Nat.testBit_two_pow_sub_one,
              decide_eq_false (show ¬ (r < 2 * bw) by omega)]
          simp
        · simp [hr3]
      have hpp_lo := periodicPackAux_spec 32 ck kShift bw p3Rem Xlo hkS_pos hbw_pos hck_pos hspan hp3_pos hp3_64 hXlo_hi hXlo_act
      have hpp_hi := periodicPackAux_spec 32 ck kShift bw p3Rem Xhi hkS_pos hbw_pos hck_pos hspan hp3_pos hp3_64 hXhi_hi hXhi_act
      dsimp only at hpp_lo hpp_hi
      have hclean_slice_lo : ∀ p, p < p3Rem → ∀ j, (blockSlice (3 * bw) p Xlo).testBit j = true →
          j / (2 * kShift) < ck ∧ j % (2 * kShift) < kShift := by
        intro p hp j hj
        rw [testBit_blockSlice, Bool.and_eq_true, decide_eq_true_eq] at hj
        dsimp [Xlo, mEven3, mE0] at hj
        have hpos : p * (3 * bw) + j = j + p * (3 * bw) := by ring
        rw [Nat.testBit_and, hrepE, hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj.1,
            Nat.testBit_and, hmE_bit j, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hj
        exact of_decide_eq_true hj.2.2.2.1
      have hclean_slice_hi : ∀ p, p < p3Rem → ∀ j, (blockSlice (3 * bw) p Xhi).testBit j = true →
          j / (2 * kShift) < ck ∧ j % (2 * kShift) < kShift := by
        intro p hp j hj
        rw [testBit_blockSlice, Bool.and_eq_true, decide_eq_true_eq] at hj
        dsimp [Xhi, mOdd3, mEven3, mE0] at hj
        have hpos : p * (3 * bw) + j = j + p * (3 * bw) := by ring
        rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
            decide_eq_true (by omega), Bool.true_and,
            show kShift + (p * (3 * bw) + j) - kShift = p * (3 * bw) + j by omega,
            hrepE, hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj.1,
            Nat.testBit_and, hmE_bit j, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hj
        exact of_decide_eq_true hj.2.2.2.1
      -- Prove each packed output has support < bw inside every 3 * bw block!
      have hlo_supp : ∀ j, (applyPackLoop stepsP Xlo).testBit j = true →
          j / (3 * bw) < p3Rem ∧ j % (3 * bw) < bw := by
        intro j hj
        have hj_lt : j < p3Rem * (3 * bw) := by
          by_contra hge; rw [hpp_lo.1 j (by omega)] at hj; cases hj
        set p := j / (3 * bw)
        set r := j % (3 * bw)
        have hp : p < p3Rem := (Nat.div_lt_iff_lt_mul (by omega)).2 hj_lt
        have hr : r < 3 * bw := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod j (3 * bw)
        have hj_eq : j = p * (3 * bw) + r := by dsimp [p, r]; rw [Nat.mul_comm] at hdm; exact hdm.symm
        refine ⟨hp, ?_⟩
        by_contra hr_ge
        have hbs : (blockSlice (3 * bw) p (applyPackLoop stepsP Xlo)).testBit r = true := by
          rw [testBit_blockSlice, decide_eq_true hr, Bool.true_and, ← hj_eq]; exact hj
        rw [hpp_lo.2 p hp, (applyPackAux_spec 32 ck kShift (2 * kShift) _ hkS_pos (by omega) hck_pos hck_32 (Nat.le_refl 32)).2
            (hclean_slice_lo p hp) r (by rw [hbw_comm]; omega)] at hbs
        cases hbs
      have hhi_supp : ∀ j, (applyPackLoop stepsP Xhi).testBit j = true →
          j / (3 * bw) < p3Rem ∧ j % (3 * bw) < bw := by
        intro j hj
        have hj_lt : j < p3Rem * (3 * bw) := by
          by_contra hge; rw [hpp_hi.1 j (by omega)] at hj; cases hj
        set p := j / (3 * bw)
        set r := j % (3 * bw)
        have hp : p < p3Rem := (Nat.div_lt_iff_lt_mul (by omega)).2 hj_lt
        have hr : r < 3 * bw := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod j (3 * bw)
        have hj_eq : j = p * (3 * bw) + r := by dsimp [p, r]; rw [Nat.mul_comm] at hdm; exact hdm.symm
        refine ⟨hp, ?_⟩
        by_contra hr_ge
        have hbs : (blockSlice (3 * bw) p (applyPackLoop stepsP Xhi)).testBit r = true := by
          rw [testBit_blockSlice, decide_eq_true hr, Bool.true_and, ← hj_eq]; exact hj
        rw [hpp_hi.2 p hp, (applyPackAux_spec 32 ck kShift (2 * kShift) _ hkS_pos (by omega) hck_pos hck_32 (Nat.le_refl 32)).2
            (hclean_slice_hi p hp) r (by rw [hbw_comm]; omega)] at hbs
        cases hbs
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hj
        rcases hj with hj1 | hj2
        · obtain ⟨h1, h2⟩ := hlo_supp j hj1; exact ⟨h1, by omega⟩
        · rw [Bool.and_eq_true, decide_eq_true_eq] at hj2
          obtain ⟨hp0, hr0⟩ := hhi_supp (j - bw) hj2.2
          have hdm := Nat.div_add_mod (j - bw) (3 * bw)
          set p0 := (j - bw) / (3 * bw)
          set r0 := (j - bw) % (3 * bw)
          have hj_eq : j = (bw + r0) + p0 * (3 * bw) := by rw [Nat.mul_comm] at hdm; omega
          rw [hj_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          exact ⟨hp0, by omega⟩
      · intro hi' s c u hhi' hs hc hu
        have hr_bw : c * kShift + u < bw := by
          have hle : (c + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc
          have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul _ _
          rw [hbw_comm] at hle; omega
        have hr_2bw : c * (2 * kShift) + u < 2 * bw := by
          have hle : (c + 1) * (2 * kShift) ≤ ck * (2 * kShift) := Nat.mul_le_mul_right _ hc
          have h1 : (c + 1) * (2 * kShift) = c * (2 * kShift) + 2 * kShift := Nat.succ_mul _ _
          have h2 : ck * (2 * kShift) = 2 * bw := by dsimp [bw]; ring
          omega
        rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
        · simp only [Nat.zero_mul, Nat.zero_add]
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          have hrhs0 : (decide (hi' * (3 * bw) + (c * kShift + u) ≥ bw) &&
              (applyPackLoop stepsP Xhi).testBit (hi' * (3 * bw) + (c * kShift + u) - bw)) = false := by
            cases hb_chk : (decide (hi' * (3 * bw) + (c * kShift + u) ≥ bw) &&
                (applyPackLoop stepsP Xhi).testBit (hi' * (3 * bw) + (c * kShift + u) - bw))
            · rfl
            · exfalso
              rw [Bool.and_eq_true, decide_eq_true_eq] at hb_chk
              have hhi_pos : 1 ≤ hi' := by
                cases hi' with
                | zero => simp at hb_chk; omega
                | succ _ => omega
              obtain ⟨_, hmod_lt⟩ := hhi_supp _ hb_chk.2
              have hsub : hi' * (3 * bw) + (c * kShift + u) - bw =
                  (2 * bw + (c * kShift + u)) + (hi' - 1) * (3 * bw) := by
                have : hi' * (3 * bw) = (hi' - 1) * (3 * bw) + 3 * bw := by
                  conv_lhs => rw [show hi' = (hi' - 1) + 1 by omega, Nat.succ_mul]
                omega
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod_lt
              omega
          rw [hrhs0, Bool.or_false]
          have hbs : (applyPackLoop stepsP Xlo).testBit (hi' * (3 * bw) + (c * kShift + u)) =
              (blockSlice (3 * bw) hi' (applyPackLoop stepsP Xlo)).testBit (c * kShift + u) := by
            rw [testBit_blockSlice, decide_eq_true (by omega), Bool.true_and]
          rw [hbs, hpp_lo.2 hi' hhi',
              (applyPackAux_spec 32 ck kShift (2 * kShift) _ hkS_pos (by omega) hck_pos hck_32 (Nat.le_refl 32)).1 c u hc hu,
              testBit_blockSlice, decide_eq_true (by omega), Bool.true_and]
          dsimp [Xlo, mEven3, mE0]
          have hpos : hi' * (3 * bw) + (c * (2 * kShift) + u) = (c * (2 * kShift) + u) + hi' * (3 * bw) := by ring
          have hc_pos : c * (2 * kShift) + u = u + c * (2 * kShift) := by ring
          rw [Nat.testBit_and, hrepE, hpos, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega), decide_eq_true hhi', Bool.true_and,
              Nat.testBit_and, hmE_bit, hc_pos, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega), decide_eq_true ⟨hc, hu⟩, Bool.true_and,
              Nat.shiftLeft_eq 1 (2 * bw), Nat.one_mul, Nat.testBit_two_pow_sub_one,
              decide_eq_true (by omega), Bool.and_true]
          have hys0 := hys_val hi' c u hhi' hc (by omega)
          rw [Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu, Nat.add_zero] at hys0
          rw [show u + c * (2 * kShift) + hi' * (3 * bw) = hi' * (3 * bw) + (c * (2 * kShift) + u) by ring, hys0]
        · simp only [Nat.one_mul]
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          have hlhs0 : (applyPackLoop stepsP Xlo).testBit (hi' * (3 * bw) + (bw + (c * kShift + u))) = false := by
            cases hb_chk : (applyPackLoop stepsP Xlo).testBit (hi' * (3 * bw) + (bw + (c * kShift + u)))
            · rfl
            · exfalso
              obtain ⟨_, hmod_lt⟩ := hlo_supp _ hb_chk
              have hpos : hi' * (3 * bw) + (bw + (c * kShift + u)) = (bw + (c * kShift + u)) + hi' * (3 * bw) := by ring
              rw [hpos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod_lt
              omega
          have hge_bw : hi' * (3 * bw) + (bw + (c * kShift + u)) ≥ bw := by omega
          have hsub : hi' * (3 * bw) + (bw + (c * kShift + u)) - bw = hi' * (3 * bw) + (c * kShift + u) := by omega
          rw [hlhs0, Bool.false_or, decide_eq_true hge_bw, Bool.true_and, hsub]
          have hbs : (applyPackLoop stepsP Xhi).testBit (hi' * (3 * bw) + (c * kShift + u)) =
              (blockSlice (3 * bw) hi' (applyPackLoop stepsP Xhi)).testBit (c * kShift + u) := by
            rw [testBit_blockSlice, decide_eq_true (by omega), Bool.true_and]
          rw [hbs, hpp_hi.2 hi' hhi',
              (applyPackAux_spec 32 ck kShift (2 * kShift) _ hkS_pos (by omega) hck_pos hck_32 (Nat.le_refl 32)).1 c u hc hu,
              testBit_blockSlice, decide_eq_true (by omega), Bool.true_and]
          dsimp [Xhi, mOdd3, mEven3, mE0]
          have hpos : hi' * (3 * bw) + (c * (2 * kShift) + u) = (c * (2 * kShift) + u) + hi' * (3 * bw) := by ring
          have hc_pos : c * (2 * kShift) + u = u + c * (2 * kShift) := by ring
          rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
              decide_eq_true (by omega), Bool.true_and,
              show kShift + (hi' * (3 * bw) + (c * (2 * kShift) + u)) - kShift = hi' * (3 * bw) + (c * (2 * kShift) + u) by omega,
              hrepE, hpos, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega), decide_eq_true hhi', Bool.true_and,
              Nat.testBit_and, hmE_bit, hc_pos, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega), decide_eq_true ⟨hc, hu⟩, Bool.true_and,
              Nat.shiftLeft_eq 1 (2 * bw), Nat.one_mul, Nat.testBit_two_pow_sub_one,
              decide_eq_true (by omega), Bool.and_true]
          have hys1 := hys_val hi' c (kShift + u) hhi' hc (by omega)
          have hu_div1 : (kShift + u) / kShift = 1 := by
            rw [Nat.add_comm, show u + kShift = u + 1 * kShift by omega,
                Nat.add_mul_div_right _ _ hkS_pos, Nat.div_eq_of_lt hu, Nat.zero_add]
          have hu_mod1 : (kShift + u) % kShift = u := by
            rw [Nat.add_comm, show u + kShift = u + 1 * kShift by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
          rw [hu_div1, hu_mod1] at hys1
          rw [show kShift + (u + c * (2 * kShift) + hi' * (3 * bw)) =
              hi' * (3 * bw) + (c * (2 * kShift) + (kShift + u)) by ring, hys1]
  -- Combine `x1s` and `p23 <<< bw`!
  change (∀ j, pow3 (d - t) * (ck * kShift) ≤ j → (x1s ||| (p23 <<< bw)).testBit j = false) ∧
    (∀ hi c u, hi < pow3 (d - t) → c < ck → u < kShift →
      (x1s ||| (p23 <<< bw)).testBit (hi * (ck * kShift) + (c * kShift + u)) =
        f (hi * pow3 t + pascalComp t k c u))
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [hp3_step, hbw_comm] at hj
    have hj_3bw : p3Rem * (3 * bw) ≤ j := by
      have : (3 * p3Rem) * bw = p3Rem * (3 * bw) := by ring
      omega
    have hdiv_ge : p3Rem ≤ j / (3 * bw) := (Nat.le_div_iff_mul_le (by omega)).2 hj_3bw
    rw [Nat.testBit_or, hst1 j, ite_eq_right (by omega), Bool.false_or, Nat.testBit_shiftLeft]
    cases hb_chk : (decide (j ≥ bw) && p23.testBit (j - bw))
    · rfl
    · exfalso
      rw [Bool.and_eq_true, decide_eq_true_eq] at hb_chk
      obtain ⟨hp0, hr0⟩ := hp23_spec.1 (j - bw) hb_chk.2
      have hdm := Nat.div_add_mod (j - bw) (3 * bw)
      have hle : ((j - bw) / (3 * bw) + 1) * (3 * bw) ≤ p3Rem * (3 * bw) :=
        Nat.mul_le_mul_right (3 * bw) hp0
      have h1 : ((j - bw) / (3 * bw) + 1) * (3 * bw) = (3 * bw) * ((j - bw) / (3 * bw)) + 3 * bw := by ring
      omega
  · intro hi c u hhi hc hu
    rw [hp3_step] at hhi
    have hdm_hi := Nat.div_add_mod hi 3
    set hi' := hi / 3
    set dt := hi % 3
    have hhi'_lt : hi' < p3Rem :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.mul_comm]; exact hhi)
    have hdt_lt : dt < 3 := Nat.mod_lt _ (by decide)
    have hr_lt : c * kShift + u < bw := by
      have hle : (c + 1) * kShift ≤ ck * kShift := Nat.mul_le_mul_right kShift hc
      have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul _ _
      rw [hbw_comm] at hle; omega
    set pos := hi * (ck * kShift) + (c * kShift + u)
    have hpos_3 : pos = (dt * bw + (c * kShift + u)) + hi' * (3 * bw) := by
      dsimp [pos]; rw [hbw_comm, ← hdm_hi]; ring
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    rcases (show dt = 0 ∨ dt = 1 ∨ dt = 2 by omega) with hd0 | hd12 | hd12
    · have hhi_eq : hi = 3 * hi' := by omega
      have hpos0 : pos = (c * kShift + u) + hi' * (3 * bw) := by
        rw [hd0, Nat.zero_mul, Nat.zero_add] at hpos_3; exact hpos_3
      have hrhs0 : (decide (pos ≥ bw) && p23.testBit (pos - bw)) = false := by
        cases hb_chk : (decide (pos ≥ bw) && p23.testBit (pos - bw))
        · rfl
        · exfalso
          rw [Bool.and_eq_true, decide_eq_true_eq] at hb_chk
          have hhi_pos : 1 ≤ hi' := by
            cases hhi_c : hi' with
            | zero => rw [hhi_c] at hpos0; simp at hpos0; omega
            | succ _ => omega
          obtain ⟨_, hr0⟩ := hp23_spec.1 (pos - bw) hb_chk.2
          have hsub : pos - bw = (2 * bw + (c * kShift + u)) + (hi' - 1) * (3 * bw) := by
            have : hi' * (3 * bw) = (hi' - 1) * (3 * bw) + 3 * bw := by
              conv_lhs => rw [show hi' = (hi' - 1) + 1 by omega, Nat.succ_mul]
            omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hr0
          omega
      rw [hrhs0, Bool.or_false, hst1 pos, hpos0, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega), ite_eq_left ⟨hhi'_lt, hr_lt⟩, Nat.testBit_and]
      have hc_t1 : c < Nat.choose (t + 1) k := lt_of_lt_of_le hc (choose_le_succ_left t k)
      have hr_wCur : c * kShift + u < wCur := by
        have hle : (c + 1) * kShift ≤ Nat.choose (t + 1) k * kShift := Nat.mul_le_mul_right kShift hc_t1
        have h1 : (c + 1) * kShift = c * kShift + kShift := Nat.succ_mul _ _
        dsimp [wCur]; omega
      set posC := hi' * wCur + (c * kShift + u)
      have hpC_eq : posC = (c * kShift + u) + hi' * wCur := by dsimp [posC]; ring
      rw [hmk0 posC, hpC_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_wCur,
          Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_wCur,
          decide_eq_true ⟨hhi'_lt, hr_lt⟩, Bool.and_true, ← hpC_eq,
          hCur_val hi' c u hhi'_lt hc_t1 hu]
      cases k with
      | zero =>
          simp only [pascalComp_zero_k]
          rw [hhi_eq]; congr 1; show hi' * (3 * pow3 t) + 0 = 3 * hi' * pow3 t + 0; ring
      | succ kp0 =>
          rw [pascalComp_succ_succ, ite_eq_left hc, hhi_eq]
          congr 1; show hi' * (3 * pow3 t) + _ = 3 * hi' * pow3 t + _; ring
    · have hhi_eq : hi = 3 * hi' + 1 := by omega
      have hbad0 : ¬ (pos % (3 * bw) < bw) := by
        rw [hpos_3, hd12, Nat.one_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hst1 pos, ite_eq_right (fun h => hbad0 h.2), Bool.false_or]
      have hge : pos ≥ bw := by rw [hpos_3, hd12, Nat.one_mul]; omega
      have hsub : pos - bw = hi' * (3 * bw) + (0 * bw + (c * kShift + u)) := by
        rw [hpos_3, hd12, Nat.one_mul, Nat.zero_mul, Nat.zero_add]; omega
      rw [decide_eq_true hge, Bool.true_and, hsub, hp23_spec.2 hi' 0 c u hhi'_lt (by decide) hc hu, hhi_eq]
    · have hhi_eq : hi = 3 * hi' + 2 := by omega
      have hbad0 : ¬ (pos % (3 * bw) < bw) := by
        rw [hpos_3, hd12, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hst1 pos, ite_eq_right (fun h => hbad0 h.2), Bool.false_or]
      have hge : pos ≥ bw := by rw [hpos_3, hd12]; omega
      have hsub : pos - bw = hi' * (3 * bw) + (1 * bw + (c * kShift + u)) := by
        rw [hpos_3, hd12, Nat.one_mul]; omega
      rw [decide_eq_true hge, Bool.true_and, hsub, hp23_spec.2 hi' 1 c u hhi'_lt (by decide) hc hu, hhi_eq]

theorem invLoopSStep_spec :
    ∀ (len off d idx : Nat) (f : Nat → Bool) (A : List Nat),
      d ≤ 13 → idx < d → off + len = d - 1 - idx →
      PascalStageInv d (d - 1 - idx + 1) f A →
      let t := d - 1 - idx
      let out := invLoopSStep
        ((List.range (len + 1)).map (fun i => mkInvBuildS d idx (off + i)))
        (A.drop off)
      out.length = len + 1 ∧
      ∀ m, m ≤ len →
        let k := off + m
        (∀ j, pow3 (d - t) * (Nat.choose t k * (1 <<< k)) ≤ j →
          (out.getD m 0).testBit j = false) ∧
        (∀ hi c u, hi < pow3 (d - t) → c < Nat.choose t k → u < 1 <<< k →
          (out.getD m 0).testBit (hi * (Nat.choose t k * (1 <<< k)) + (c * (1 <<< k) + u)) =
            f (hi * pow3 t + pascalComp t k c u))
  | 0, off, d, idx, f, A, hd, hidx, hoff, hInv => by
      have hoff_eq : off = d - 1 - idx := by omega
      subst hoff_eq
      set t := d - 1 - idx
      have hA_len0 : t < A.length := by rw [hInv.1]; omega
      have hA_len1 : t + 1 < A.length := by rw [hInv.1]; omega
      have hA_len2 : A.length ≤ t + 2 := by rw [hInv.1]
      have hdrop_two : A.drop t = [A.getD t 0, A.getD (t + 1) 0] := by
        rw [List.drop_eq_getElem_cons hA_len0, List.drop_eq_getElem_cons hA_len1,
            List.drop_eq_nil_of_le hA_len2]
        simp [List.getD_eq_getElem?_getD, hA_len0, hA_len1]
      have hbuilds_one : (List.range 1).map (fun i => mkInvBuildS d idx (t + i)) =
          [mkInvBuildS d idx t] := by simp
      have hp3_eq : pow3 (d - (t + 1)) = pow3 idx := by
        have : d - (t + 1) = idx := by omega
        rw [this]
      have hbd := invBuildS_spec (d := d) (idx := idx) (k := t) (f := f)
        (aCur := A.getD t 0) (aNext := A.getD (t + 1) 0) hd hidx (Nat.le_refl t)
        (fun j hj => hInv.2.1 t (by omega) j (by rw [hp3_eq]; exact hj))
        (fun hi' c u hhi' hc hu => hInv.2.2 hi' t c u (by rw [hp3_eq]; exact hhi') (by omega) hc hu)
        (fun j hj => hInv.2.1 (t + 1) (Nat.le_refl _) j (by rw [hp3_eq]; exact hj))
        (fun hi' c u hhi' hc hu => hInv.2.2 hi' (t + 1) c u (by rw [hp3_eq]; exact hhi') (Nat.le_refl _) hc hu)
      dsimp only at hbd
      rw [hbuilds_one, hdrop_two]
      simp only [invLoopSStep]
      refine ⟨rfl, fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [Nat.add_zero, List.getD_cons_zero]
      exact hbd
  | len + 1, off, d, idx, f, A, hd, hidx, hoff, hInv => by
      set t := d - 1 - idx
      have hA_len0 : off < A.length := by rw [hInv.1]; omega
      have hA_len1 : off + 1 < A.length := by rw [hInv.1]; omega
      have hdrop1 : A.drop (off + 1) = A.getD (off + 1) 0 :: A.drop ((off + 1) + 1) := by
        rw [List.drop_eq_getElem_cons hA_len1, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hA_len1]
        rfl
      have hdrop0 : A.drop off = A.getD off 0 :: A.getD (off + 1) 0 :: A.drop ((off + 1) + 1) := by
        have h0 : A[off] = A.getD off 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hA_len0]; rfl
        rw [List.drop_eq_getElem_cons hA_len0, h0, hdrop1]
      have hbuilds_cons : (List.range (len + 1 + 1)).map (fun i => mkInvBuildS d idx (off + i)) =
          mkInvBuildS d idx off :: (List.range (len + 1)).map (fun i => mkInvBuildS d idx ((off + 1) + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons rfl ?_
        apply List.map_congr_left
        intro i _; dsimp only [Function.comp_apply]; congr 1; omega
      have hp3_eq : pow3 (d - (t + 1)) = pow3 idx := by
        have : d - (t + 1) = idx := by omega
        rw [this]
      have hbd := invBuildS_spec (d := d) (idx := idx) (k := off) (f := f)
        (aCur := A.getD off 0) (aNext := A.getD (off + 1) 0) hd hidx (by omega)
        (fun j hj => hInv.2.1 off (by omega) j (by rw [hp3_eq]; exact hj))
        (fun hi' c u hhi' hc hu => hInv.2.2 hi' off c u (by rw [hp3_eq]; exact hhi') (by omega) hc hu)
        (fun j hj => hInv.2.1 (off + 1) (by omega) j (by rw [hp3_eq]; exact hj))
        (fun hi' c u hhi' hc hu => hInv.2.2 hi' (off + 1) c u (by rw [hp3_eq]; exact hhi') (by omega) hc hu)
      dsimp only at hbd
      have ih := invLoopSStep_spec len (off + 1) d idx f A hd hidx (by omega) hInv
      dsimp only at ih
      have hstep_unfold : invLoopSStep
          ((List.range (len + 1 + 1)).map (fun i => mkInvBuildS d idx (off + i))) (A.drop off) =
          invBuildS (mkInvBuildS d idx off) (A.getD off 0) (A.getD (off + 1) 0) ::
            invLoopSStep ((List.range (len + 1)).map (fun i => mkInvBuildS d idx ((off + 1) + i)))
              (A.drop (off + 1)) := by
        rw [hbuilds_cons, hdrop0]
        rcases htl : (List.range (len + 1)).map (fun i => mkInvBuildS d idx ((off + 1) + i)) with _ | ⟨b1, bs⟩
        · have := congrArg List.length htl; simp at this
        · simp only [invLoopSStep, hdrop1]
      rw [hstep_unfold]
      refine ⟨by rw [List.length_cons, ih.1], fun m hm => ?_⟩
      cases m with
      | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          exact hbd
      | succ m' =>
          simp only [List.getD_cons_succ, show off + (m' + 1) = (off + 1) + m' by omega]
          exact ih.2 m' (by omega)

theorem invStepExecS_spec {d idx : Nat} {f : Nat → Bool} {A : List Nat}
    (hd : d ≤ 13) (hidx : idx < d)
    (hInv : PascalStageInv d (d - 1 - idx + 1) f A) :
    PascalStageInv d (d - 1 - idx) f (invLoopSStep (mkInvStepS d idx).builds A) := by
  set t := d - 1 - idx
  have hloop := invLoopSStep_spec t 0 d idx f A hd hidx (Nat.zero_add t) hInv
  dsimp only [List.drop_zero] at hloop
  have hbuilds_eq : (mkInvStepS d idx).builds =
      (List.range (t + 1)).map (fun i => mkInvBuildS d idx (0 + i)) := by
    dsimp [mkInvStepS, t]
    apply List.map_congr_left; intro i _; congr 1; omega
  rw [hbuilds_eq]
  refine ⟨hloop.1, ?_, ?_⟩
  · intro k hk j hj
    have h := (hloop.2 k hk).1
    rw [Nat.zero_add] at h
    exact h j hj
  · intro hi k c u hhi hk hc hu
    have h := (hloop.2 k hk).2 hi c u hhi
    rw [Nat.zero_add] at h
    exact h hc hu

private theorem fwdLoopS_append (xs ys : List FwdStepS) (A : List Nat) :
    fwdLoopS (xs ++ ys) A = fwdLoopS ys (fwdLoopS xs A) := by
  induction xs generalizing A with
  | nil => rfl
  | cons s xs ih => simp [fwdLoopS, ih]

private theorem invLoopS_append (xs ys : List InvStepS) (A : List Nat) :
    invLoopS (xs ++ ys) A = invLoopS ys (invLoopS xs A) := by
  induction xs generalizing A with
  | nil => rfl
  | cons s xs ih => simp [invLoopS, ih]

theorem forwardPascalFast_eq {r B : Nat} (_hr2 : 2 ≤ r) (hr14 : r ≤ 14)
    (hB_high : ∀ j, pow3 (r - 1) ≤ j → B.testBit j = false) :
    forwardPascalFast (buildFastCtx r) B = forwardPascal (buildRingCtx r) B := by
  set d := r - 1
  have hd13 : d ≤ 13 := by omega
  have hInit : PascalStageInv d 0 B.testBit [B] := by
    refine ⟨rfl, ?_, ?_⟩
    · intro k hk j hj
      have hk0 : k = 0 := by omega
      subst hk0
      exact hB_high j (by simpa using hj)
    · intro hi k c u _ hk hc hu
      have hk0 : k = 0 := by omega
      subst hk0
      have hc0 : c = 0 := by simp at hc; exact hc
      have hu0 : u = 0 := by simp at hu; exact hu
      subst hc0; subst hu0
      simp [pow3, pascalComp_zero_k]
  have hBoth : ∀ s, s ≤ d →
      PascalStageInv d s B.testBit (fwdLoopS ((List.range s).map (mkFwdStepS d)) [B]) ∧
      PascalStageInv d s B.testBit (fwdLoop ((List.range s).map (mkFwdStep d)) [B]) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨hInit, hInit⟩
    | succ s ih =>
        intro hs
        obtain ⟨hS, hR⟩ := ih (by omega)
        rw [List.range_succ, List.map_append, List.map_singleton, fwdLoopS_append,
            List.map_append, List.map_singleton, fwdLoop_append]
        exact ⟨fwdExecS_spec hd13 (by omega) hS, fwdStepExec_spec hd13 (by omega) hR⟩
  obtain ⟨hFinS, hFinR⟩ := hBoth d (Nat.le_refl d)
  unfold forwardPascalFast forwardPascal
  rw [fastCtx_fwdS_eq r, ringCtx_fwdSteps_eq r]
  exact PascalStageInv_unique hFinS hFinR

theorem inversePascalFast_eq {r : Nat} {A : List Nat} (_hr2 : 2 ≤ r) (hr14 : r ≤ 14)
    (hlen : A.length = (r - 1) + 1)
    (hhigh : ∀ k, k ≤ r - 1 → ∀ j, Nat.choose (r - 1) k * (1 <<< k) ≤ j →
      (A.getD k 0).testBit j = false) :
    inversePascalFast (buildFastCtx r) A = inversePascal (buildRingCtx r) A := by
  set d := r - 1
  have hd13 : d ≤ 13 := by omega
  let f : Nat → Bool := fun idx =>
    let p := pascalDecomp d idx
    (A.getD p.1 0).testBit (p.2.1 * (1 <<< p.1) + p.2.2)
  have hInit : PascalStageInv d d f A := by
    have hp0 : pow3 (d - d) = 1 := by rw [Nat.sub_self]; rfl
    refine ⟨hlen, ?_, ?_⟩
    · intro k hk j hj
      rw [hp0, Nat.one_mul] at hj
      exact hhigh k hk j hj
    · intro hi k c u hhi hk hc hu
      rw [hp0] at hhi
      have hhi0 : hi = 0 := by omega
      subst hhi0
      simp only [Nat.zero_mul, Nat.zero_add]
      dsimp only [f]
      rw [pascalDecomp_pascalComp d k c u hk hc hu]
  have hBoth : ∀ s, s ≤ d →
      PascalStageInv d (d - s) f (invLoopS ((List.range s).map (mkInvStepS d)) A) ∧
      PascalStageInv d (d - s) f (invLoop ((List.range s).map (mkInvStep d)) A) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨hInit, hInit⟩
    | succ s ih =>
        intro hs
        obtain ⟨hS, hR⟩ := ih (by omega)
        have hsub1 : d - s = d - 1 - s + 1 := by omega
        have hsub2 : d - 1 - s = d - (s + 1) := by omega
        rw [hsub1] at hS hR
        rw [List.range_succ, List.map_append, List.map_singleton, invLoopS_append,
            List.map_append, List.map_singleton, invLoop_append, ← hsub2]
        exact ⟨invStepExecS_spec hd13 (by omega) hS, invStepExec_spec hd13 (by omega) hR⟩
  obtain ⟨hFinS, hFinR⟩ := hBoth d (Nat.le_refl d)
  unfold inversePascalFast inversePascal
  rw [fastCtx_invS_eq r, ringCtx_invSteps_eq r, PascalStageInv_unique hFinS hFinR]

theorem oneThetaFast_eq {r B : Nat} (hr2 : 2 ≤ r) (hr14 : r ≤ 14)
    (hB_high : ∀ j, pow3 (r - 1) ≤ j → B.testBit j = false) :
    oneThetaFast (buildFastCtx r) B = oneTheta (buildRingCtx r) B := by
  unfold oneThetaFast oneTheta
  rw [forwardPascalFast_eq hr2 hr14 hB_high]
  have hbase : (buildFastCtx r).base = buildRingCtx r := rfl
  rw [hbase]
  set d := r - 1
  have hd13 : d ≤ 13 := by omega
  obtain ⟨hA_len, hA_high, _⟩ := forwardPascal_spec hr2 hr14 hB_high
  set A := forwardPascal (buildRingCtx r) B
  rcases hA_eq : A with _ | ⟨a0, aTail⟩
  · rfl
  · have hA_drop : A.drop 1 = aTail := by rw [hA_eq]; rfl
    have hpLayers_eq : (buildRingCtx r).pLayers =
        (List.range (r / 2)).map (fun i => mkPLayer d (0 + i)) := by
      rw [ringCtx_pLayers_eq]; apply List.map_congr_left; intro i _; congr 1; omega
    have hl := oneThetaLayers_loop (r / 2) 0 d A hd13 hA_len (by omega) (by omega) hA_high
    dsimp only at hl
    rw [← hpLayers_eq, show 2 * 0 + 1 = 1 by rfl, hA_drop, Nat.sub_zero] at hl
    apply inversePascalFast_eq hr2 hr14
    · rw [List.length_cons, hl.1]
    · intro k hk
      cases k with
      | zero =>
          have ha0 : a0 = A.getD 0 0 := by rw [hA_eq]; rfl
          rw [List.getD_cons_zero, ha0]
          exact hA_high 0 (Nat.zero_le d)
      | succ m =>
          rw [List.getD_cons_succ]
          simpa [show 2 * 0 + 1 + m = m + 1 by omega] using (hl.2 m (by omega)).1

theorem kempeStepFast_eq_kempeStep {r B : Nat} (hr2 : 2 ≤ r) (hr14 : r ≤ 14)
    (hB_high : ∀ j, pow3 (r - 1) ≤ j → B.testBit j = false) :
    kempeStepFast (buildFastCtx r) B = kempeStep (buildRingCtx r) B := by
  unfold kempeStepFast kempeStep
  have hbase : (buildFastCtx r).base = buildRingCtx r := rfl
  rw [oneThetaFast_eq hr2 hr14 hB_high, hbase]

theorem runKempeLoopFast_eq_runKempeLoop {r target : Nat} (hr2 : 2 ≤ r) (hr14 : r ≤ 14) :
    ∀ (fuel B : Nat), (∀ j, pow3 (r - 1) ≤ j → B.testBit j = false) →
      runKempeLoopFast (buildFastCtx r) target fuel B = runKempeLoop (buildRingCtx r) target fuel B
  | 0, _, _ => rfl
  | fuel + 1, B, hB_high => by
      unfold runKempeLoopFast runKempeLoop
      by_cases hdone : ((B &&& target) == 0) = true
      · rw [ite_eq_left hdone, ite_eq_left hdone]
      · rw [ite_eq_right hdone, ite_eq_right hdone]
        dsimp only
        rw [kempeStepFast_eq_kempeStep hr2 hr14 hB_high]
        by_cases hfix : (kempeStep (buildRingCtx r) B == B) = true
        · rw [ite_eq_left hfix, ite_eq_left hfix]
        · rw [ite_eq_right hfix, ite_eq_right hfix]
          apply runKempeLoopFast_eq_runKempeLoop hr2 hr14 fuel
          intro j hj
          unfold kempeStep
          simp only [Nat.testBit_and, hB_high j hj, Bool.false_and]

/-! ## 7. Pure Entry Smart Constructors (`mkPure*Entry`) -/

private theorem checkConfShape_props {cf : FastTangleExec.Conf} (h : checkConfShape cf = true) :
    2 ≤ cf.r ∧ cf.r ≤ 14 ∧ (∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r) := by
  simp only [checkConfShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Array.mem_toList_iff] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.2⟩

private theorem initB_props {r initG0 : Nat} (hr1 : 1 ≤ r) :
    let prop := (buildRingCtx r).prop
    let initB := prop &&& (prop ^^^ initG0)
    (∀ j, pow3 (r - 1) ≤ j → initB.testBit j = false) ∧
    (∀ j, j < pow3 (r - 1) → colOfIdx j (r - 1) ≠ 0 → initB.testBit j = false →
      initG0.testBit j = true) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [Nat.testBit_and, testBit_ringCtx_prop r j hr1,
        decide_eq_false (fun h => by omega), Bool.false_and]
  · intro j hj hlast hfalse
    have hp_true : (buildRingCtx r).prop.testBit j = true := by
      rw [testBit_ringCtx_prop r j hr1, decide_eq_true ⟨hj, hlast⟩]
    rw [Nat.testBit_and, Nat.testBit_xor, hp_true, Bool.true_and, Bool.true_xor,
        Bool.not_eq_false'] at hfalse
    exact hfalse

private theorem ringColourings_to_idx {r k : Nat} (hr2 : 2 ≤ r) (hk : k ∈ DCheck.ringColourings r) :
    let idx := idxOfCode k (r - 1)
    idx < pow3 (r - 1) ∧
    colOfIdx idx (r - 1) ≠ 0 ∧
    codeOfIdx r idx = k ∧
    (buildRingCtx r).prop.testBit idx = true := by
  obtain ⟨hk0, hkHigh, hkProp, _⟩ := ringColourings_props r hr2 k hk
  have hstep_ne : ∀ t, t + 1 < r → DCheck.col k t ≠ DCheck.col k (t + 1) := by
    intro t ht
    have h := hkProp t (by omega)
    rwa [Nat.mod_eq_of_lt ht] at h
  set idx := idxOfCode k (r - 1)
  have hidx : idx < pow3 (r - 1) := idxOfCode_lt k (r - 1) (fun t ht => hstep_ne t (by omega))
  have hlast : colOfIdx idx (r - 1) ≠ 0 := by
    rw [colOfIdx_idxOfCode (r := r) (k := k) hk0 hstep_ne (r - 1) (by omega), ← hk0]
    have h := hkProp (r - 1) (by omega)
    rwa [show (r - 1 + 1) % r = 0 by rw [show r - 1 + 1 = r by omega, Nat.mod_self]] at h
  have hk_eq : codeOfIdx r idx = k := codeOfIdx_idxOfCode hk0 hkHigh hstep_ne
  have hprop_bit : (buildRingCtx r).prop.testBit idx = true := by
    rw [testBit_ringCtx_prop r idx (by omega), decide_eq_true ⟨hidx, hlast⟩]
  exact ⟨hidx, hlast, hk_eq, hprop_bit⟩

theorem pure_linearD_good (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : checkPureLinearDCert dict W cf = true) :
    (2 ≤ cf.r ∧ cf.r ≤ 14 ∧
      FastTangleExec.checkSym cf = true ∧ FastTangleExec.checkLoop cf = true) ∧
    ∀ k, k ∈ DCheck.ringColourings cf.to18.r →
      DCheck.GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  unfold checkPureLinearDCert at hCert
  split at hCert <;> try cases hCert
  rename_i hShape
  unfold checkPureLinearDCertWithCtx at hCert
  have hbase : (buildFastCtx cf.r).base = buildRingCtx cf.r := rfl
  dsimp only at hCert
  rw [hbase] at hCert
  split at hCert <;> try cases hCert
  rename_i hSt
  simp only [checkStaticLinearD, Bool.and_eq_true, beq_iff_eq] at hSt
  rcases hSt with ⟨⟨⟨⟨⟨_, hBounds⟩, hEmb⟩, hContig⟩, hSym⟩, hLoop⟩
  simp only [Bool.and_eq_true] at hCert
  obtain ⟨hr2, hr14, hrr⟩ := checkConfShape_props hShape
  rw [pureCheckSym_eq] at hSym
  rw [pureCheckLoop_eq] at hLoop
  refine ⟨⟨hr2, hr14, hSym, hLoop⟩, ?_⟩
  intro k hk
  obtain ⟨hidx, hlast, hk_eq, hprop_bit⟩ := ringColourings_to_idx hr2 hk
  obtain ⟨hB_high, hB_G0⟩ := initB_props (r := cf.r) (initG0 := evalGluingWordMask (buildRingCtx cf.r) dict W) (by omega)
  have hloop := hCert.2
  rw [runKempeLoopFast_eq_runKempeLoop hr2 hr14 200 _ hB_high] at hloop
  have hg := runKempeLoop_sound (cf := DCheck.Conf.of18 cf.to18) hr2 hr14 hrr 200 _ hB_high
    (fun j hj hcol hbf => DCheck.GoodT.base _
      (evalGluingWordMask_sound hValid hShape hBounds hEmb hContig hj hcol (hB_G0 j hj hcol hbf)))
    hloop (idxOfCode k (cf.r - 1)) hidx hlast hprop_bit
  exact hk_eq ▸ hg

theorem pure_bowtieD_good (dict : FastTangleExec.PrimeDict)
    (B : FastTangleExec.BowtieWordSpec) (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : checkPureBowtieDCert dict B cf = true) :
    (2 ≤ cf.r ∧ cf.r ≤ 14 ∧
      FastTangleExec.checkSym cf = true ∧ FastTangleExec.checkLoop cf = true) ∧
    ∀ k, k ∈ DCheck.ringColourings cf.to18.r →
      DCheck.GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  unfold checkPureBowtieDCert at hCert
  split at hCert <;> try cases hCert
  rename_i hShape
  unfold checkPureBowtieDCertWithCtx at hCert
  have hbase : (buildFastCtx cf.r).base = buildRingCtx cf.r := rfl
  dsimp only at hCert
  rw [hbase] at hCert
  split at hCert <;> try cases hCert
  rename_i hSt
  simp only [checkStaticBowtieD, Bool.and_eq_true, beq_iff_eq] at hSt
  rcases hSt with ⟨⟨⟨⟨⟨_, hBounds⟩, hEmb⟩, hContigEar⟩, hSym⟩, hLoop⟩
  simp only [Bool.and_eq_true] at hCert
  obtain ⟨hr2, hr14, hrr⟩ := checkConfShape_props hShape
  rw [pureCheckSym_eq] at hSym
  rw [pureCheckLoop_eq] at hLoop
  refine ⟨⟨hr2, hr14, hSym, hLoop⟩, ?_⟩
  intro k hk
  obtain ⟨hidx, hlast, hk_eq, hprop_bit⟩ := ringColourings_to_idx hr2 hk
  obtain ⟨hB_high, hB_G0⟩ := initB_props (r := cf.r) (initG0 := evalBowtieWordMask (buildRingCtx cf.r) dict B) (by omega)
  have hloop := hCert.2
  rw [runKempeLoopFast_eq_runKempeLoop hr2 hr14 200 _ hB_high] at hloop
  have hg := runKempeLoop_sound (cf := DCheck.Conf.of18 cf.to18) hr2 hr14 hrr 200 _ hB_high
    (fun j hj hcol hbf => DCheck.GoodT.base _
      (evalBowtieWordMask_sound hValid hShape hBounds hEmb hContigEar hj hcol (hB_G0 j hj hcol hbf)))
    hloop (idxOfCode k (cf.r - 1)) hidx hlast hprop_bit
  exact hk_eq ▸ hg

theorem pure_traceD_good (wdict : Array FastTangleExec.BimodAtomSpec)
    (T : TraceWordSpec) (cf : FastTangleExec.Conf)
    (hWValid : wdict.all FastTangleExec.checkBimodAtomValid = true)
    (hCert : checkPureTraceDCert wdict T cf = true) :
    (2 ≤ cf.r ∧ cf.r ≤ 14 ∧
      FastTangleExec.checkSym cf = true ∧ FastTangleExec.checkLoop cf = true) ∧
    ∀ k, k ∈ DCheck.ringColourings cf.to18.r →
      DCheck.GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  unfold checkPureTraceDCert at hCert
  split at hCert <;> try cases hCert
  rename_i hShape
  unfold checkPureTraceDCertWithCtx at hCert
  have hbase : (buildFastCtx cf.r).base = buildRingCtx cf.r := rfl
  dsimp only at hCert
  rw [hbase] at hCert
  split at hCert <;> try cases hCert
  rename_i hSt
  simp only [checkStaticTraceD, Bool.and_eq_true, beq_iff_eq] at hSt
  rcases hSt with ⟨⟨⟨⟨_, hBounds⟩, hEmb⟩, hSym⟩, hLoop⟩
  simp only [Bool.and_eq_true] at hCert
  obtain ⟨hr2, hr14, hrr⟩ := checkConfShape_props hShape
  rw [pureCheckSym_eq] at hSym
  rw [pureCheckLoop_eq] at hLoop
  refine ⟨⟨hr2, hr14, hSym, hLoop⟩, ?_⟩
  intro k hk
  obtain ⟨hidx, hlast, hk_eq, hprop_bit⟩ := ringColourings_to_idx hr2 hk
  obtain ⟨hB_high, hB_G0⟩ := initB_props (r := cf.r) (initG0 := evalTraceWordMask (buildRingCtx cf.r) wdict T) (by omega)
  have hloop := hCert.2
  rw [runKempeLoopFast_eq_runKempeLoop hr2 hr14 200 _ hB_high] at hloop
  have hg := runKempeLoop_sound (cf := DCheck.Conf.of18 cf.to18) hr2 hr14 hrr 200 _ hB_high
    (fun j hj hcol hbf => DCheck.GoodT.base _
      (evalTraceWordMask_sound hWValid hShape hBounds hEmb hj hcol (hB_G0 j hj hcol hbf)))
    hloop (idxOfCode k (cf.r - 1)) hidx hlast hprop_bit
  exact hk_eq ▸ hg

theorem pure_linearC_good (dict : FastTangleExec.PrimeDict)
    (md : K3SynthMarked200.MarkedK3Dict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hMValid : K3SynthMarked200.checkMarkedK3Dict dict md = true)
    (hCert : checkPureLinearCCert dict W ms cf eqR eqI lbl = true) :
    (2 ≤ cf.r ∧ cf.r ≤ 14 ∧
      FastTangleExec.admissibleX cf eqR eqI lbl = true ∧
      FastTangleExec.checkSym cf = true ∧ FastTangleExec.checkLoop cf = true ∧
      FastTangleExec.checkRR cf = true ∧
      checkWordBounds dict W = true ∧
      FastTangleExec.checkMarkedWordEmbed dict W ms eqR eqI cf = true) ∧
    ∀ k, k ∈ DCheck.ringColourings cf.to18.r →
      K3SynthMarked200.evalMarkedWordK3 dict md W ms k = true →
      DCheck.GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  unfold checkPureLinearCCert at hCert
  split at hCert <;> try cases hCert
  rename_i hShape
  unfold checkPureLinearCCertWithCtx at hCert
  have hbase : (buildFastCtx cf.r).base = buildRingCtx cf.r := rfl
  dsimp only at hCert
  rw [hbase] at hCert
  split at hCert <;> try cases hCert
  rename_i hSt
  simp only [checkStaticLinearC, Bool.and_eq_true, beq_iff_eq] at hSt
  rcases hSt with ⟨⟨⟨⟨⟨⟨⟨_, hBounds⟩, hEmb⟩, hMEmb⟩, hAdm⟩, hSym⟩, hLoop⟩, hRR⟩
  simp only [Bool.and_eq_true] at hCert
  obtain ⟨hr2, hr14, hrr⟩ := checkConfShape_props hShape
  have hContig := checkWordContigArcs_of_checkMarkedWordEmbed hMEmb
  rw [pureCheckSym_eq] at hSym
  rw [pureCheckLoop_eq] at hLoop
  rw [pureCheckRR_eq] at hRR
  refine ⟨⟨hr2, hr14, hAdm, hSym, hLoop, hRR, hBounds, hMEmb⟩, ?_⟩
  intro k hk hextX
  obtain ⟨hidx, hlast, hk_eq, _⟩ := ringColourings_to_idx hr2 hk
  have htarget := evalMarkedWordMask_of_evalMarkedWordK3 hValid hMValid hShape hBounds hMEmb hk hextX
  obtain ⟨hB_high, hB_G0⟩ := initB_props (r := cf.r) (initG0 := evalGluingWordMask (buildRingCtx cf.r) dict W) (by omega)
  have hloop := hCert.2
  rw [runKempeLoopFast_eq_runKempeLoop hr2 hr14 200 _ hB_high] at hloop
  have hg := runKempeLoop_sound (cf := DCheck.Conf.of18 cf.to18) hr2 hr14 hrr 200 _ hB_high
    (fun j hj hcol hbf => DCheck.GoodT.base _
      (evalGluingWordMask_sound hValid hShape hBounds hEmb hContig hj hcol (hB_G0 j hj hcol hbf)))
    hloop (idxOfCode k (cf.r - 1)) hidx hlast htarget
  exact hk_eq ▸ hg

theorem pure_linearCM_good (dict : FastTangleExec.PrimeDict)
    (md : K3SynthMarked200.MarkedK3Dict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hMValid : K3SynthMarked200.checkMarkedK3Dict dict md = true)
    (hCert : checkPureLinearCMCert dict W ms cf eqR eqI lbl = true) :
    (2 ≤ cf.r ∧ cf.r ≤ 14 ∧
      FastTangleExec.admissibleXM cf eqR eqI lbl = true ∧
      FastTangleExec.checkSym cf = true ∧ FastTangleExec.checkLoop cf = true ∧
      FastTangleExec.checkRR cf = true ∧
      checkWordBounds dict W = true ∧
      FastTangleExec.checkMarkedWordEmbed dict W ms eqR eqI cf = true) ∧
    ∀ k, k ∈ DCheck.ringColourings cf.to18.r →
      K3SynthMarked200.evalMarkedWordK3 dict md W ms k = true →
      DCheck.GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  unfold checkPureLinearCMCert at hCert
  split at hCert <;> try cases hCert
  rename_i hShape
  unfold checkPureLinearCMCertWithCtx at hCert
  have hbase : (buildFastCtx cf.r).base = buildRingCtx cf.r := rfl
  dsimp only at hCert
  rw [hbase] at hCert
  split at hCert <;> try cases hCert
  rename_i hSt
  simp only [checkStaticLinearCM, Bool.and_eq_true, beq_iff_eq] at hSt
  rcases hSt with ⟨⟨⟨⟨⟨⟨⟨_, hBounds⟩, hEmb⟩, hMEmb⟩, hAdmM⟩, hSym⟩, hLoop⟩, hRR⟩
  simp only [Bool.and_eq_true] at hCert
  obtain ⟨hr2, hr14, hrr⟩ := checkConfShape_props hShape
  have hContig := checkWordContigArcs_of_checkMarkedWordEmbed hMEmb
  rw [pureCheckSym_eq] at hSym
  rw [pureCheckLoop_eq] at hLoop
  rw [pureCheckRR_eq] at hRR
  refine ⟨⟨hr2, hr14, hAdmM, hSym, hLoop, hRR, hBounds, hMEmb⟩, ?_⟩
  intro k hk hextX
  obtain ⟨hidx, hlast, hk_eq, _⟩ := ringColourings_to_idx hr2 hk
  have htarget := evalMarkedWordMask_of_evalMarkedWordK3 hValid hMValid hShape hBounds hMEmb hk hextX
  obtain ⟨hB_high, hB_G0⟩ := initB_props (r := cf.r) (initG0 := evalGluingWordMask (buildRingCtx cf.r) dict W) (by omega)
  have hloop := hCert.2
  rw [runKempeLoopFast_eq_runKempeLoop hr2 hr14 200 _ hB_high] at hloop
  have hg := runKempeLoop_sound (cf := DCheck.Conf.of18 cf.to18) hr2 hr14 hrr 200 _ hB_high
    (fun j hj hcol hbf => DCheck.GoodT.base _
      (evalGluingWordMask_sound hValid hShape hBounds hEmb hContig hj hcol (hB_G0 j hj hcol hbf)))
    hloop (idxOfCode k (cf.r - 1)) hidx hlast htarget
  exact hk_eq ▸ hg

def mkPureLinearDEntry (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : checkPureLinearDCert dict W cf = true) : TangleEngine.TangleDEntry :=
  { poolId := poolId
    cf := cf.to18
    hr2 := (pure_linearD_good dict W cf hValid hCert).1.1
    hr := Nat.le_trans (pure_linearD_good dict W cf hValid hCert).1.2.1 (by decide)
    hsym := sym_of_checkSym (pure_linearD_good dict W cf hValid hCert).1.2.2.1
    hloop := loop_of_checkLoop (pure_linearD_good dict W cf hValid hCert).1.2.2.2
    hGood := (pure_linearD_good dict W cf hValid hCert).2 }

def mkPureBowtieDEntry (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (B : FastTangleExec.BowtieWordSpec) (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : checkPureBowtieDCert dict B cf = true) : TangleEngine.TangleDEntry :=
  { poolId := poolId
    cf := cf.to18
    hr2 := (pure_bowtieD_good dict B cf hValid hCert).1.1
    hr := Nat.le_trans (pure_bowtieD_good dict B cf hValid hCert).1.2.1 (by decide)
    hsym := sym_of_checkSym (pure_bowtieD_good dict B cf hValid hCert).1.2.2.1
    hloop := loop_of_checkLoop (pure_bowtieD_good dict B cf hValid hCert).1.2.2.2
    hGood := (pure_bowtieD_good dict B cf hValid hCert).2 }

def mkPureTraceDEntry (poolId : Nat) (wdict : Array FastTangleExec.BimodAtomSpec)
    (T : TraceWordSpec) (cf : FastTangleExec.Conf)
    (hWValid : wdict.all FastTangleExec.checkBimodAtomValid = true)
    (hCert : checkPureTraceDCert wdict T cf = true) : TangleEngine.TangleDEntry :=
  { poolId := poolId
    cf := cf.to18
    hr2 := (pure_traceD_good wdict T cf hWValid hCert).1.1
    hr := Nat.le_trans (pure_traceD_good wdict T cf hWValid hCert).1.2.1 (by decide)
    hsym := sym_of_checkSym (pure_traceD_good wdict T cf hWValid hCert).1.2.2.1
    hloop := loop_of_checkLoop (pure_traceD_good wdict T cf hWValid hCert).1.2.2.2
    hGood := (pure_traceD_good wdict T cf hWValid hCert).2 }

def mkPureLinearCEntry (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (md : K3SynthMarked200.MarkedK3Dict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hMValid : K3SynthMarked200.checkMarkedK3Dict dict md = true)
    (hMSlots : K3SynthMarked200.checkWordMarkedInK3Dict md W ms = true)
    (hCert : checkPureLinearCCert dict W ms cf eqR eqI lbl = true) :
    TangleEngine.TangleCEntry :=
  { poolId := poolId
    cf := cf.to18
    eqR := eqR
    eqI := eqI
    lbl := lbl
    hadm := by
      rw [admissibleX_eq]
      exact (pure_linearC_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.2.1
    hr2 := (pure_linearC_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.1
    hr := Nat.le_trans (pure_linearC_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.1 (by decide)
    hsym := sym_of_checkSym (pure_linearC_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.2.2.1
    hloop := loop_of_checkLoop (pure_linearC_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.2.2.2.1
    hrr := rr_of_checkRR (pure_linearC_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.2.2.2.2.1
    hGoodX := fun {n T G ρ ι} O {c} hc lam hX => by
      have hp := pure_linearC_good dict md W ms cf eqR eqI lbl hValid hMValid hCert
      have hr2 : 2 ≤ cf.to18.r := hp.1.1
      have hprop : ∀ i, i < cf.to18.r →
          DCheck.col (DCheck.R2.code (ringSeq ρ c) cf.to18.r) i ≠
            DCheck.col (DCheck.R2.code (ringSeq ρ c) cf.to18.r) ((i + 1) % cf.to18.r) := by
        intro i hi
        rw [col_code _ (ringSeq_lt ρ c) _ _ hi,
            col_code _ (ringSeq_lt ρ c) _ _ (Nat.mod_lt _ (by omega))]
        simp only [ringSeq]; intro heq
        by_cases hi1 : i + 1 < cf.to18.r
        · rw [Nat.mod_eq_of_lt hi1] at heq; exact O.ring_proper hc i (Fin.ext heq)
        · rw [show (i + 1) % cf.to18.r = 0 by rw [show i + 1 = cf.to18.r by omega, Nat.mod_self]] at heq
          exact O.ring_proper_wrap hc i (by omega) (Fin.ext heq)
      have hmem : DCheck.canon cf.to18.r (DCheck.R2.code (ringSeq ρ c) cf.to18.r) ∈
          DCheck.ringColourings cf.to18.r :=
        canon_mem cf.to18.r _ hr2 hprop (code_lt _ (ringSeq_lt ρ c) _)
      have hextX := evalMarkedWordK3_complete_XCompat
        dict md W ms eqR eqI cf hr2 hValid hMValid hMSlots
        hp.1.2.2.2.2.2.2.1 hp.1.2.2.2.2.2.2.2 O hc lam hX
      exact hp.2 _ hmem hextX }

private theorem pure_linearCF_split {dict : FastTangleExec.PrimeDict}
    {W : FastTangleExec.GluingWordSpec} {ms : FastTangleExec.MarkedSlotArgs}
    {cf : FastTangleExec.Conf} {eqR eqI : List (Nat × Nat)} {lbl : List Nat}
    (hCert : checkPureLinearCFCert dict W ms cf eqR eqI lbl = true) :
    checkPureLinearCCert dict W ms cf eqR eqI lbl = true ∧
    SimpleGraph.SphericalMap.foldSafeX (DCheck.Conf.of18 cf.to18) eqR eqI lbl = true := by
  unfold checkPureLinearCFCert at hCert
  split at hCert <;> try cases hCert
  rename_i hShape
  unfold checkPureLinearCFCertWithCtx at hCert
  dsimp only at hCert
  split at hCert <;> try cases hCert
  rename_i hSt
  simp only [checkStaticLinearCF, Bool.and_eq_true] at hSt
  refine ⟨?_, ?_⟩
  · unfold checkPureLinearCCert
    rw [ite_eq_left hShape]
    unfold checkPureLinearCCertWithCtx
    dsimp only
    rw [ite_eq_left hSt.1]
    exact hCert
  · rw [foldSafeX_eq, ← pureFoldSafeX_eq]
    exact hSt.2

def mkPureLinearCEntryF (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (md : K3SynthMarked200.MarkedK3Dict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hMValid : K3SynthMarked200.checkMarkedK3Dict dict md = true)
    (hMSlots : K3SynthMarked200.checkWordMarkedInK3Dict md W ms = true)
    (hCert : checkPureLinearCFCert dict W ms cf eqR eqI lbl = true) :
    TangleEngine.TangleCEntryF :=
  { toTangleCEntry := mkPureLinearCEntry poolId dict md W ms cf eqR eqI lbl hValid hMValid hMSlots
      (pure_linearCF_split hCert).1
    hfold := (pure_linearCF_split hCert).2 }

def mkPureLinearCEntryM (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (md : K3SynthMarked200.MarkedK3Dict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hMValid : K3SynthMarked200.checkMarkedK3Dict dict md = true)
    (hMSlots : K3SynthMarked200.checkWordMarkedInK3Dict md W ms = true)
    (hCert : checkPureLinearCMCert dict W ms cf eqR eqI lbl = true) :
    TangleEngine.TangleCEntryM :=
  { poolId := poolId
    cf := cf.to18
    eqR := eqR
    eqI := eqI
    lbl := lbl
    hadmM := by
      rw [admissibleXM_eq]
      exact (pure_linearCM_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.2.1
    hr2 := (pure_linearCM_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.1
    hr := Nat.le_trans (pure_linearCM_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.1 (by decide)
    hsym := sym_of_checkSym (pure_linearCM_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.2.2.1
    hloop := loop_of_checkLoop (pure_linearCM_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.2.2.2.1
    hrr := rr_of_checkRR (pure_linearCM_good dict md W ms cf eqR eqI lbl hValid hMValid hCert).1.2.2.2.2.2.1
    hGoodX := fun {n T G ρ ι} O {c} hc lam hX => by
      have hp := pure_linearCM_good dict md W ms cf eqR eqI lbl hValid hMValid hCert
      have hr2 : 2 ≤ cf.to18.r := hp.1.1
      have hprop : ∀ i, i < cf.to18.r →
          DCheck.col (DCheck.R2.code (ringSeq ρ c) cf.to18.r) i ≠
            DCheck.col (DCheck.R2.code (ringSeq ρ c) cf.to18.r) ((i + 1) % cf.to18.r) := by
        intro i hi
        rw [col_code _ (ringSeq_lt ρ c) _ _ hi,
            col_code _ (ringSeq_lt ρ c) _ _ (Nat.mod_lt _ (by omega))]
        simp only [ringSeq]; intro heq
        by_cases hi1 : i + 1 < cf.to18.r
        · rw [Nat.mod_eq_of_lt hi1] at heq; exact O.ring_proper hc i (Fin.ext heq)
        · rw [show (i + 1) % cf.to18.r = 0 by rw [show i + 1 = cf.to18.r by omega, Nat.mod_self]] at heq
          exact O.ring_proper_wrap hc i (by omega) (Fin.ext heq)
      have hmem : DCheck.canon cf.to18.r (DCheck.R2.code (ringSeq ρ c) cf.to18.r) ∈
          DCheck.ringColourings cf.to18.r :=
        canon_mem cf.to18.r _ hr2 hprop (code_lt _ (ringSeq_lt ρ c) _)
      have hextX := evalMarkedWordK3_complete_XCompat
        dict md W ms eqR eqI cf hr2 hValid hMValid hMSlots
        hp.1.2.2.2.2.2.2.1 hp.1.2.2.2.2.2.2.2 O hc lam hX
      exact hp.2 _ hmem hextX }

end PureTangleSoundness
