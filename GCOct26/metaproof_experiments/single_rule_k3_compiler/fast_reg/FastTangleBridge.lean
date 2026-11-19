import TangleCore
import FastTangleExec

/-!
# FastTangleBridge: Exact Soundness & Equivalence Bridge Between `FastTangleExec` and `TangleEngine`

Connects the pure `Std.Data.HashMap` native-compiled functions and schedule-replay Kempe closure
in `FastTangleExec` to upstream `TangleEngine.TangleDEntry`, `TangleCEntry`, `TangleCEntryF`,
and `TangleCEntryM` with **zero `sorry`** and **zero custom axioms**.
-/

namespace FastTangleBridge

open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap TangleEngine

/-! ## 1. Helper Lemmas on `Array.map` and `shlFast` -/

theorem getElem!_map_eq {α β : Type} [Inhabited α] [Inhabited β]
    (arr : Array α) (f : α → β) (hf : f default = default) (i : Nat) :
    (arr.map f)[i]! = f (arr[i]!) := by
  by_cases h : i < arr.size
  · have hm : i < (arr.map f).size := by simpa using h
    rw [getElem!_pos _ i hm, getElem!_pos _ i h, Array.getElem_map]
  · have hm : ¬ i < (arr.map f).size := by simpa using h
    rw [getElem!_neg _ i hm, getElem!_neg _ i h, hf]

theorem array_all_map_eq {α β : Type} (arr : Array α) (f : α → β) (p : β → Bool) :
    (arr.map f).all p = arr.all (fun x => p (f x)) := by
  rw [Bool.eq_iff_iff, Array.all_eq_true, Array.all_eq_true]
  simp only [Array.size_map, Array.getElem_map]

private def shlCheckAll : Bool :=
  (List.range 16).all fun x =>
    (List.range 48).all fun s =>
      (x.toUInt64 <<< s.toUInt64).toNat == x <<< s

private theorem shlCheckAll_true : shlCheckAll = true := by decide

theorem shlFast_eq (x s : Nat) : FastTangleExec.shlFast x s = x <<< s := by
  unfold FastTangleExec.shlFast
  by_cases h : (x < 16 && s < 48) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hall := shlCheckAll_true
    simp only [shlCheckAll, List.all_eq_true, List.mem_range, beq_iff_eq] at hall
    exact hall x h.1 s h.2
  · rw [ite_eq_right h]

theorem shlFast_fun_eq : FastTangleExec.shlFast = (· <<< ·) := by
  funext x s; exact shlFast_eq x s

/-! ## 2. `Conf`, `DCheck`, `DCheck18`, `CGlue`, and `CGlueM` Equivalence -/

def _root_.FastTangleExec.Conf.toDC (c : FastTangleExec.Conf) : DCheck.Conf :=
  ⟨c.name, c.r, c.m, c.ringAdj, c.intAdj, c.rsstExt, c.rsstContract⟩

def _root_.FastTangleExec.Conf.to18 (c : FastTangleExec.Conf) : DCheck18.Conf :=
  ⟨c.name, c.r, c.m, c.ringAdj, c.intAdj, c.rsstExt, c.rsstContract⟩

@[simp] theorem of18_to18 (c : FastTangleExec.Conf) :
    DCheck.Conf.of18 c.to18 = c.toDC := rfl

theorem col_eq (k i : Nat) : DCheck.col k i = FastTangleExec.col k i := rfl

theorem colFin_eq (k i : Nat) : TangleEngine.colFin k i = FastTangleExec.colFin k i := rfl

theorem code_eq (f : Nat → Nat) : ∀ n, DCheck.R2.code f n = FastTangleExec.code f n
  | 0 => rfl
  | t + 1 => by simp only [DCheck.R2.code, FastTangleExec.code, code_eq f t, shlFast_eq]

private def iterCstep (k : Nat) : Nat → Nat → (Array Nat × Nat × Nat) → Array Nat × Nat × Nat
  | 0, _, st => st
  | fuel + 1, i, st => iterCstep k fuel (i + 1) (DCheck.S1.cstep k i st)

private theorem iterCstep_succ_right (k : Nat) :
    ∀ j i st, iterCstep k (j + 1) i st = DCheck.S1.cstep k (i + j) (iterCstep k j i st)
  | 0, i, st => by simp [iterCstep]
  | j + 1, i, st => by
      change iterCstep k (j + 1) (i + 1) (DCheck.S1.cstep k i st) = _
      rw [iterCstep_succ_right k j (i + 1) (DCheck.S1.cstep k i st)]
      have heq : i + 1 + j = i + (j + 1) := by omega
      rw [heq]; rfl

private theorem cst_eq_iterCstep (k : Nat) :
    ∀ r, DCheck.S1.cst k r = iterCstep k r 0 (#[4, 4, 4, 4], 0, 0)
  | 0 => rfl
  | r + 1 => by
      have h := iterCstep_succ_right k r 0 (#[4, 4, 4, 4], 0, 0)
      simp only [Nat.zero_add] at h
      rw [DCheck.S1.cst, cst_eq_iterCstep k r, ← h]

private theorem canonLoop_eq_iterCstep (k : Nat) :
    ∀ fuel i m0 m1 m2 m3 nxt out,
      FastTangleExec.canonLoop k fuel i m0 m1 m2 m3 nxt out =
        (iterCstep k fuel i (#[m0, m1, m2, m3], nxt, out)).2.2
  | 0, _, _, _, _, _, _, _ => rfl
  | fuel + 1, i, m0, m1, m2, m3, nxt, out => by
      have hc : DCheck.col k i < 4 := DCheck.S1.col_lt k i
      unfold FastTangleExec.canonLoop iterCstep DCheck.S1.cstep
      rw [← col_eq]
      rcases (show DCheck.col k i = 0 ∨ DCheck.col k i = 1 ∨ DCheck.col k i = 2 ∨ DCheck.col k i = 3 by omega)
        with h | h | h | h
      · rw [h]
        change (if (m0 == 4) = true then _ else _) =
          (iterCstep k fuel (i + 1) (if (m0 == 4) = true then (#[nxt, m1, m2, m3], nxt + 1, out ||| nxt <<< (2 * i))
            else (#[m0, m1, m2, m3], nxt, out ||| m0 <<< (2 * i)))).2.2
        by_cases h4 : (m0 == 4) = true
        · simp only [h4, ↓reduceIte, shlFast_eq, canonLoop_eq_iterCstep k fuel]; rfl
        · simp only [h4, Bool.false_eq_true, ↓reduceIte, shlFast_eq, canonLoop_eq_iterCstep k fuel]; rfl
      · rw [h]
        change (if (m1 == 4) = true then _ else _) =
          (iterCstep k fuel (i + 1) (if (m1 == 4) = true then (#[m0, nxt, m2, m3], nxt + 1, out ||| nxt <<< (2 * i))
            else (#[m0, m1, m2, m3], nxt, out ||| m1 <<< (2 * i)))).2.2
        by_cases h4 : (m1 == 4) = true
        · simp only [h4, ↓reduceIte, shlFast_eq, canonLoop_eq_iterCstep k fuel]; rfl
        · simp only [h4, Bool.false_eq_true, ↓reduceIte, shlFast_eq, canonLoop_eq_iterCstep k fuel]; rfl
      · rw [h]
        change (if (m2 == 4) = true then _ else _) =
          (iterCstep k fuel (i + 1) (if (m2 == 4) = true then (#[m0, m1, nxt, m3], nxt + 1, out ||| nxt <<< (2 * i))
            else (#[m0, m1, m2, m3], nxt, out ||| m2 <<< (2 * i)))).2.2
        by_cases h4 : (m2 == 4) = true
        · simp only [h4, ↓reduceIte, shlFast_eq, canonLoop_eq_iterCstep k fuel]; rfl
        · simp only [h4, Bool.false_eq_true, ↓reduceIte, shlFast_eq, canonLoop_eq_iterCstep k fuel]; rfl
      · rw [h]
        change (if (m3 == 4) = true then _ else _) =
          (iterCstep k fuel (i + 1) (if (m3 == 4) = true then (#[m0, m1, m2, nxt], nxt + 1, out ||| nxt <<< (2 * i))
            else (#[m0, m1, m2, m3], nxt, out ||| m3 <<< (2 * i)))).2.2
        by_cases h4 : (m3 == 4) = true
        · simp only [h4, ↓reduceIte, shlFast_eq, canonLoop_eq_iterCstep k fuel]; rfl
        · simp only [h4, Bool.false_eq_true, ↓reduceIte, shlFast_eq, canonLoop_eq_iterCstep k fuel]; rfl

theorem canon_eq (r k : Nat) : DCheck.canon r k = FastTangleExec.canon r k := by
  rw [DCheck.S1.canon_eq, cst_eq_iterCstep, FastTangleExec.canon, canonLoop_eq_iterCstep]

theorem canon_fun_eq : DCheck.canon = FastTangleExec.canon := by
  funext r k; exact canon_eq r k

theorem ringColourings_eq (r : Nat) :
    DCheck.ringColourings r = FastTangleExec.ringColourings r := by
  unfold DCheck.ringColourings FastTangleExec.ringColourings
  simp only [shlFast_fun_eq]
  rfl

theorem mkIndex_eq_exec (ks : Array Nat) :
    DCheck.Ref.mkIndex ks = FastTangleExec.Ref.mkIndex ks := rfl

theorem mkT_eq_exec : @DCheck.Ref.mkT = @FastTangleExec.Ref.mkT := rfl

theorem mkRm_eq_exec : @DCheck.Ref.mkRm = @FastTangleExec.Ref.mkRm := by
  funext r n th arcOf lab
  unfold DCheck.Ref.mkRm FastTangleExec.Ref.mkRm
  simp only [shlFast_fun_eq]

theorem satLoop_eq_exec : @DCheck.Ref.satLoop = @FastTangleExec.Ref.satLoop := by
  funext r n k index good rm
  unfold DCheck.Ref.satLoop FastTangleExec.Ref.satLoop
  simp only [shlFast_fun_eq, ← canon_fun_eq]
  rfl

theorem ptrLoop_eq_exec : @DCheck.Ref.ptrLoop = @FastTangleExec.Ref.ptrLoop := by
  funext r n k th index good arcOf mats pi
  unfold DCheck.Ref.ptrLoop FastTangleExec.Ref.ptrLoop
  rw [← mkRm_eq_exec, ← satLoop_eq_exec]

theorem getRingData_eq (r : Nat) :
    FastTangleExec.getRingData r =
      (DCheck.ringColourings r, DCheck.Ref.mkIndex (DCheck.ringColourings r)) := by
  unfold FastTangleExec.getRingData FastTangleExec.ringCache
  by_cases h : r < 15
  · rw [ite_eq_left h]
    have hsz : r < ((Array.range 15).map (fun r =>
        let ks := FastTangleExec.ringColourings r
        (ks, FastTangleExec.Ref.mkIndex ks))).size := by
      simp [h]
    rw [getElem!_pos _ r hsz, Array.getElem_map, Array.getElem_range]
    rw [ringColourings_eq, mkIndex_eq_exec]
  · rw [ite_eq_right h, ringColourings_eq, mkIndex_eq_exec]

theorem extAux_eq (cf : FastTangleExec.Conf) (k : Nat) :
    ∀ f cols, DCheck18.extAux cf.to18 k f cols = FastTangleExec.extAux cf k f cols
  | 0, _ => rfl
  | f + 1, cols => by
      simp only [DCheck18.extAux, DCheck.extAux, FastTangleExec.extAux, extAux_eq cf k f]
      rfl

theorem extendsQ_eq (cf : FastTangleExec.Conf) :
    DCheck18.extendsQ cf.to18 = FastTangleExec.extendsQ cf := by
  funext k; exact extAux_eq cf k cf.m #[]

theorem ncm_eq : ∀ f pts, DCheck.ncm f pts = FastTangleExec.ncm f pts
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | f + 1, [] => rfl
  | f + 1, a :: rest => by
      simp only [DCheck.ncm, FastTangleExec.ncm, ncm_eq f]

private theorem faceIdx_eq (M : List (Nat × Nat)) (j : Nat) :
    ∀ rs, DCheck.faceIdx M j rs = FastTangleExec.faceIdx M j rs
  | [] => rfl
  | r :: rs => by simp only [DCheck.faceIdx, FastTangleExec.faceIdx, faceIdx_eq M j rs]; rfl

private theorem faceReps_eq (M : List (Nat × Nat)) :
    ∀ k, DCheck.faceReps M k = FastTangleExec.faceReps M k
  | 0 => rfl
  | k + 1 => by simp only [DCheck.faceReps, FastTangleExec.faceReps, faceReps_eq M k]; rfl

private theorem arcRegions_eq (n : Nat) : DCheck.arcRegions n = FastTangleExec.arcRegions n := by
  funext M; unfold DCheck.arcRegions FastTangleExec.arcRegions; dsimp only
  rw [faceReps_eq]; congr 1; funext j; exact faceIdx_eq M j _

theorem matchTableN_eq (N : Nat) :
    DCheck.matchTableN N = FastTangleExec.matchTableN N := by
  unfold DCheck.matchTableN FastTangleExec.matchTableN
  congr 1; funext p; congr 1; rw [arcRegions_eq, ncm_eq]

theorem admissibleX_eq (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) :
    SimpleGraph.SphericalMap.admissibleX (DCheck.Conf.of18 cf.to18) eqR eqI lbl =
      FastTangleExec.admissibleX cf eqR eqI lbl := by
  cases cf; rfl

theorem admissibleXM_eq (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) :
    SimpleGraph.SphericalMap.admissibleXM (DCheck.Conf.of18 cf.to18) eqR eqI lbl =
      FastTangleExec.admissibleXM cf eqR eqI lbl := by
  cases cf; rfl

theorem foldSafeX_eq (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat) :
    SimpleGraph.SphericalMap.foldSafeX (DCheck.Conf.of18 cf.to18) eqR eqI lbl =
      FastTangleExec.foldSafeX cf eqR eqI lbl := by
  cases cf; rfl

theorem sym_of_checkSym {cf : FastTangleExec.Conf} (h : FastTangleExec.checkSym cf = true) :
    ∀ a b, intAdjOf (DCheck.Conf.of18 cf.to18) a b = true →
      intAdjOf (DCheck.Conf.of18 cf.to18) b a = true := by
  simp only [FastTangleExec.checkSym, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  intro a b hab
  rcases h a.val a.isLt b.val b.isLt with hnot | hmem
  · unfold intAdjOf at hab
    dsimp only [FastTangleExec.Conf.to18, DCheck.Conf.of18] at hab
    cases hab.symm.trans hnot
  · exact hmem

theorem loop_of_checkLoop {cf : FastTangleExec.Conf} (h : FastTangleExec.checkLoop cf = true) :
    ∀ a, intAdjOf (DCheck.Conf.of18 cf.to18) a a = false := by
  simp only [FastTangleExec.checkLoop, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  intro a
  exact h a.val a.isLt

theorem rr_of_checkRR {cf : FastTangleExec.Conf} (h : FastTangleExec.checkRR cf = true) :
    ∀ a, a < cf.to18.m → ∀ t ∈ cf.to18.ringAdj[a]!, t < cf.to18.r := by
  simp only [FastTangleExec.checkRR, List.all_eq_true, Array.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  intro a ha t ht
  obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 ht
  exact h a ha idx hidx

/-! ## 3. Soundness of Schedule-Replay Kempe Closure (`runGoodSchedule_sound`) -/

theorem checkOneKempeStep_sound (mt : Array (Array (Array Nat))) (cf : DCheck.Conf)
    (ks : Array Nat) (index : Std.HashMap Nat Nat) (good : Array Bool) (k th : Nat)
    (hI : ∀ x j : Nat, index[x]? = some j → ks[j]! = x)
    (hG : ∀ j : Nat, good[j]! = true → GoodT mt cf ks[j]!)
    (hStep : FastTangleExec.checkOneKempeStep mt cf.r k th index good = true) :
    GoodT mt cf k := by
  unfold FastTangleExec.checkOneKempeStep at hStep
  rw [← mkT_eq_exec, ← ptrLoop_eq_exec, DCheck.S1.mkT_eq] at hStep
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hStep
  have h1 := hStep.1.1
  have h3 := hStep.1.2
  have hn := hStep.2.1
  have hptr_eq := hStep.2.2
  have hptr := DCheck.S1T.ptrLoop_spec (mt := mt) cf ks index good k th (by omega) hI hG 0
    (fun q hq => by omega)
  exact DCheck.S1T.good_of_all (mt := mt) cf k th h1 h3 hn
    (fun q hq => hptr q (by rw [hptr_eq]; exact hq) hq)

theorem replaySchedule_sound (mt : Array (Array (Array Nat))) (cf : DCheck.Conf)
    (ks : Array Nat) (index : Std.HashMap Nat Nat)
    (hI : ∀ x j : Nat, index[x]? = some j → ks[j]! = x) :
    ∀ (sched : List (Nat × Nat)) (good : Array Bool),
      (∀ j : Nat, good[j]! = true → GoodT mt cf ks[j]!) →
      ∀ j : Nat, (FastTangleExec.replaySchedule mt cf.r ks index good sched)[j]! = true →
        GoodT mt cf ks[j]!
  | [], _, hG => hG
  | (i, th) :: rest, good, hG => by
      simp only [FastTangleExec.replaySchedule, List.foldl_cons]
      split
      · rename_i hStep
        apply replaySchedule_sound mt cf ks index hI rest (good.set! i true)
        intro j hj
        rw [DCheck.S1.get_set!] at hj
        split at hj
        · rename_i hij
          rcases hij with ⟨rfl, _⟩
          exact checkOneKempeStep_sound mt cf ks index good ks[i]! th hI hG hStep
        · exact hG j hj
      · exact replaySchedule_sound mt cf ks index hI rest good hG

theorem runGoodSchedule_sound (mt : Array (Array (Array Nat))) (cf : DCheck.Conf)
    (initGood : Array Bool) (hsz0 : initGood.size = (DCheck.ringColourings cf.r).size)
    (hInit : ∀ j : Nat, j < (DCheck.ringColourings cf.r).size →
      initGood[j]! = true → GoodT mt cf (DCheck.ringColourings cf.r)[j]!) :
    ∀ j : Nat, (FastTangleExec.runGoodSchedule mt cf.r initGood)[j]! = true →
      GoodT mt cf (DCheck.ringColourings cf.r)[j]! := by
  unfold FastTangleExec.runGoodSchedule
  rw [getRingData_eq]
  dsimp only
  apply replaySchedule_sound mt cf (DCheck.ringColourings cf.r)
    (DCheck.Ref.mkIndex (DCheck.ringColourings cf.r))
    (DCheck.S1.mkIndex_spec (DCheck.ringColourings cf.r))
  intro j hj
  by_cases hjs : j < (DCheck.ringColourings cf.r).size
  · exact hInit j hjs hj
  · rw [getElem!_neg _ j (by rw [hsz0]; omega)] at hj; cases hj

/-! ## 4. `Perm4`, `Map4`, Arc Canonicalization, and `bsearch` Equivalence -/

def _root_.FastTangleExec.Perm4.toTE (p : FastTangleExec.Perm4) : TangleEngine.Perm4 :=
  ⟨p.f0, p.f1, p.f2, p.f3⟩

@[simp] theorem Perm4_app_toTE (p : FastTangleExec.Perm4) (c : Col4) :
    p.toTE.app c = p.app c := by
  cases p; rfl

def _root_.FastTangleExec.Map4.toTE (mp : FastTangleExec.Map4) : TangleEngine.Map4 :=
  ⟨mp.m0, mp.m1, mp.m2, mp.m3⟩

theorem Map4_get_toTE (mp : FastTangleExec.Map4) (c : Col4) :
    mp.toTE.get c = mp.get c := by
  cases mp; rfl

theorem Map4_set_toTE (mp : FastTangleExec.Map4) (c : Col4) (v : Fin 5) :
    mp.toTE.set c v = (mp.set c v).toTE := by
  cases mp
  rcases c with ⟨_ | _ | _ | _ | n, hn⟩ <;> try omega
  all_goals rfl

theorem Map4_step_toTE (mp : FastTangleExec.Map4) (u : Fin 5) (c : Col4) :
    mp.toTE.step u c =
      let (mp', u', d) := mp.step u c
      (mp'.toTE, u', d) := by
  unfold TangleEngine.Map4.step FastTangleExec.Map4.step
  rw [Map4_get_toTE]
  dsimp only
  split
  · rfl
  · rw [Map4_set_toTE]

theorem Map4_complete_toTE (mp : FastTangleExec.Map4) (u : Fin 5) :
    mp.toTE.complete u = (mp.complete u).toTE := by
  unfold TangleEngine.Map4.complete FastTangleExec.Map4.complete
  rw [Map4_step_toTE]
  rcases mp.step u 0 with ⟨mp1, u1, d0⟩
  dsimp only
  rw [Map4_step_toTE]
  rcases mp1.step u1 1 with ⟨mp2, u2, d1⟩
  dsimp only
  rw [Map4_step_toTE]
  rcases mp2.step u2 2 with ⟨mp3, u3, d2⟩
  dsimp only
  rw [Map4_step_toTE]
  rcases mp3.step u3 3 with ⟨mp4, u4, d3⟩
  rfl

theorem allCanonArcsAux_eq : ∀ fuel pos used acc,
    TangleEngine.allCanonArcsAux fuel pos used acc = FastTangleExec.allCanonArcsAux fuel pos used acc
  | 0, _, _, _ => rfl
  | fuel + 1, pos, used, acc => by
      simp only [TangleEngine.allCanonArcsAux, FastTangleExec.allCanonArcsAux,
        shlFast_eq, allCanonArcsAux_eq fuel]

theorem allCanonArcs_eq (n : Nat) :
    TangleEngine.allCanonArcs n = FastTangleExec.allCanonArcs n :=
  allCanonArcsAux_eq n 0 0 0

theorem canonPermAux_eq (w : Nat) : ∀ fuel pos (mp : FastTangleExec.Map4) (u : Fin 5) acc,
    TangleEngine.canonPermAux w fuel pos mp.toTE u acc =
      let (wCan, p) := FastTangleExec.canonPermAux w fuel pos mp u acc
      (wCan, p.toTE)
  | 0, _, mp, u, acc => by
      simp only [TangleEngine.canonPermAux, FastTangleExec.canonPermAux, Map4_complete_toTE]
  | fuel + 1, pos, mp, u, acc => by
      unfold TangleEngine.canonPermAux FastTangleExec.canonPermAux
      rw [colFin_eq, Map4_step_toTE]
      rcases mp.step u (FastTangleExec.colFin w pos) with ⟨mp', u', d⟩
      dsimp only
      rw [shlFast_eq]
      exact canonPermAux_eq w fuel (pos + 1) mp' u' (acc ||| (d.val <<< (2 * pos)))

theorem canonPermCode_eq (n w : Nat) :
    TangleEngine.canonPermCode n w =
      let (wCan, p) := FastTangleExec.canonPermCode n w
      (wCan, p.toTE) :=
  canonPermAux_eq w n 0 FastTangleExec.Map4.init 0 0

theorem revCode_eq (n w : Nat) :
    TangleEngine.revCode n w = FastTangleExec.revCode n w :=
  code_eq _ n

theorem sliceCode_eq (len : Nat) (rmap : Nat → Nat) (k : Nat) :
    TangleEngine.sliceCode len rmap k = FastTangleExec.sliceCode len rmap k :=
  code_eq _ len

theorem pairArcCode_eq (nTop nBot topCode botCode : Nat) :
    TangleEngine.pairArcCode nTop nBot topCode botCode =
      FastTangleExec.pairArcCode nTop nBot topCode botCode :=
  code_eq _ (nTop + nBot)

theorem bsearchAux_eq {α : Type} (tbl : Array (Nat × α)) (key : Nat) :
    ∀ fuel lo hi, TangleEngine.bsearchAux tbl key fuel lo hi = FastTangleExec.bsearchAux tbl key fuel lo hi
  | 0, _, _ => rfl
  | fuel + 1, lo, hi => by
      unfold TangleEngine.bsearchAux FastTangleExec.bsearchAux
      split
      · split
        · dsimp only; split
          · rfl
          · split <;> exact bsearchAux_eq tbl key fuel _ _
        · rfl
      · rfl

theorem bsearch_eq {α : Type} (tbl : Array (Nat × α)) (key : Nat) :
    TangleEngine.bsearch tbl key = FastTangleExec.bsearch tbl key :=
  bsearchAux_eq tbl key (tbl.size + 1) 0 tbl.size

theorem existsPolePair_eq (pred : Col4 → Col4 → Bool) :
    TangleEngine.existsPolePair pred = FastTangleExec.existsPolePair pred := by
  simp [TangleEngine.existsPolePair, TangleEngine.fin4List,
    FastTangleExec.existsPolePair, FastTangleExec.fin4Any, Bool.or_assoc]

theorem applyTrans_eq (T : PoleTrans) (m : PoleMask) :
    TangleEngine.applyTrans T m = FastTangleExec.applyTrans T m := by
  funext cu2 cv2; exact existsPolePair_eq _

theorem pairContract_eq (mL mR : PoleMask) :
    TangleEngine.pairContract mL mR = FastTangleExec.pairContract mL mR :=
  existsPolePair_eq _

/-! ## 5. Atom & Dictionary Equivalence (`CapAtomSpec`, `BimodAtomSpec`, `PrimeDict`) -/

def _root_.FastTangleExec.CapAtomSpec.toTE (C : FastTangleExec.CapAtomSpec) : TangleEngine.CapAtomSpec :=
  ⟨C.idName, C.nRing, C.mLocal, C.poleU, C.poleV, C.ringAdj, C.intAdj, C.canonTable⟩

def _root_.FastTangleExec.BimodAtomSpec.toTE (M : FastTangleExec.BimodAtomSpec) : TangleEngine.BimodAtomSpec :=
  ⟨M.idName, M.nTop, M.nBot, M.mLocal, M.lu1, M.lv1, M.lu2, M.lv2, M.topAdj, M.botAdj, M.intAdj, M.canonTable⟩

def _root_.FastTangleExec.PrimeDict.toTE (d : FastTangleExec.PrimeDict) : TangleEngine.PrimeDict :=
  ⟨d.capsL.map FastTangleExec.CapAtomSpec.toTE,
   d.bimods.map FastTangleExec.BimodAtomSpec.toTE,
   d.capsR.map FastTangleExec.CapAtomSpec.toTE⟩

theorem CapAtomSpec_orient_toTE (C : FastTangleExec.CapAtomSpec) (tau : Bool) :
    C.toTE.orient tau = (C.orient tau).toTE := by
  cases C; cases tau <;> rfl

theorem BimodAtomSpec_orient_toTE (M : FastTangleExec.BimodAtomSpec) (tau : Bool) :
    M.toTE.orient tau = (M.orient tau).toTE := by
  cases M; cases tau <;> rfl

theorem capExtAux_eq (C : FastTangleExec.CapAtomSpec) (eqR eqI : List (Nat × Nat))
    (arcCode : Nat) (cu cv : Col4) :
    ∀ f cols, TangleEngine.capExtAux C.toTE eqR eqI arcCode cu cv f cols =
      FastTangleExec.capExtAux C eqR eqI arcCode cu cv f cols
  | 0, _ => rfl
  | f + 1, cols => by
      unfold TangleEngine.capExtAux FastTangleExec.capExtAux
      dsimp only [FastTangleExec.CapAtomSpec.toTE]
      congr 1; funext x; congr 1
      exact capExtAux_eq C eqR eqI arcCode cu cv f (cols.push x)

theorem capHasExt_eq (C : FastTangleExec.CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) :
    TangleEngine.capHasExt C.toTE eqR eqI arcCode = FastTangleExec.capHasExt C eqR eqI arcCode := by
  funext cu cv; exact capExtAux_eq C eqR eqI arcCode cu cv C.mLocal #[]

theorem bimodExtAux_eq (M : FastTangleExec.BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) (cu1 cv1 cu2 cv2 : Col4) :
    ∀ f cols, TangleEngine.bimodExtAux M.toTE eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f cols =
      FastTangleExec.bimodExtAux M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f cols
  | 0, _ => rfl
  | f + 1, cols => by
      unfold TangleEngine.bimodExtAux FastTangleExec.bimodExtAux
      dsimp only [FastTangleExec.BimodAtomSpec.toTE]
      congr 1; funext x; congr 1
      exact bimodExtAux_eq M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f (cols.push x)

theorem bimodHasExt_eq (M : FastTangleExec.BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) :
    TangleEngine.bimodHasExt M.toTE eqT eqB eqI topCode botCode =
      FastTangleExec.bimodHasExt M eqT eqB eqI topCode botCode := by
  funext cu1 cv1 cu2 cv2
  exact bimodExtAux_eq M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 M.mLocal #[]

theorem lookupCapRaw_eq (C : FastTangleExec.CapAtomSpec) (arcCode : Nat) :
    TangleEngine.lookupCapRaw C.toTE arcCode = FastTangleExec.lookupCapRaw C arcCode := by
  funext cu cv
  unfold TangleEngine.lookupCapRaw FastTangleExec.lookupCapRaw
  dsimp only [FastTangleExec.CapAtomSpec.toTE]
  rw [canonPermCode_eq, bsearch_eq]
  rcases FastTangleExec.canonPermCode C.nRing arcCode with ⟨wCan, p⟩
  dsimp only
  cases FastTangleExec.bsearch C.canonTable wCan with
  | none => rfl
  | some iv =>
      dsimp only [TangleEngine.unpermPole, FastTangleExec.unpermPole]
      rw [Perm4_app_toTE, Perm4_app_toTE]; rfl

@[simp] theorem CapAtomSpec_nRing_toTE (C : FastTangleExec.CapAtomSpec) : C.toTE.nRing = C.nRing := rfl
@[simp] theorem BimodAtomSpec_nTop_toTE (M : FastTangleExec.BimodAtomSpec) : M.toTE.nTop = M.nTop := rfl
@[simp] theorem BimodAtomSpec_nBot_toTE (M : FastTangleExec.BimodAtomSpec) : M.toTE.nBot = M.nBot := rfl

theorem lookupCapOp_eq (C : FastTangleExec.CapAtomSpec) (tau : Bool) (arcCode : Nat) :
    TangleEngine.lookupCapOp C.toTE tau arcCode = FastTangleExec.lookupCapOp C tau arcCode := by
  cases tau
  · exact lookupCapRaw_eq C arcCode
  · unfold TangleEngine.lookupCapOp FastTangleExec.lookupCapOp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CapAtomSpec_nRing_toTE, revCode_eq, lookupCapRaw_eq]
    rfl

theorem checkCapAtomValid_eq (C : FastTangleExec.CapAtomSpec) :
    TangleEngine.checkCapAtomValid C.toTE = FastTangleExec.checkCapAtomValid C := by
  unfold TangleEngine.checkCapAtomValid FastTangleExec.checkCapAtomValid
  simp only [capHasExt_eq]
  rcases C with ⟨idName, nRing, mLocal, poleU, poleV, ringAdj, intAdj, canonTable⟩
  simp only [FastTangleExec.CapAtomSpec.toTE, allCanonArcs_eq, bsearch_eq]
  congr 2; funext wCan
  cases FastTangleExec.bsearch canonTable wCan with
  | none => rfl
  | some p => rcases p with ⟨_, _⟩; rfl

theorem checkBimodAtomValid_eq (M : FastTangleExec.BimodAtomSpec) :
    TangleEngine.checkBimodAtomValid M.toTE = FastTangleExec.checkBimodAtomValid M := by
  unfold TangleEngine.checkBimodAtomValid FastTangleExec.checkBimodAtomValid
  simp only [bimodHasExt_eq]
  rcases M with ⟨idName, nTop, nBot, mLocal, lu1, lv1, lu2, lv2, topAdj, botAdj, intAdj, canonTable⟩
  simp only [FastTangleExec.BimodAtomSpec.toTE, code_eq, allCanonArcs_eq, bsearch_eq]
  congr 2; funext wCan
  cases FastTangleExec.bsearch canonTable wCan with
  | none => rfl
  | some p => rcases p with ⟨_, _⟩; rfl

theorem checkPrimeDictValid_eq (dict : FastTangleExec.PrimeDict) :
    TangleEngine.checkPrimeDictValid dict.toTE = FastTangleExec.checkPrimeDictValid dict := by
  unfold TangleEngine.checkPrimeDictValid FastTangleExec.checkPrimeDictValid FastTangleExec.PrimeDict.toTE
  rw [array_all_map_eq, array_all_map_eq, array_all_map_eq]
  simp only [checkCapAtomValid_eq, checkBimodAtomValid_eq]

/-! ## 6. Word Embeddings, `PoleVec16`, and Fast Vector Operators Equivalence -/

def _root_.FastTangleExec.WordEmbed.toTE (e : FastTangleExec.WordEmbed) : TangleEngine.WordEmbed :=
  ⟨e.lRingMap, e.lIntMap, e.mTopMaps, e.mBotMaps, e.mIntMaps,
   e.rRingMap, e.rIntMap, e.polePairs, e.owner⟩

def _root_.FastTangleExec.GluingWordSpec.toTE (W : FastTangleExec.GluingWordSpec) : TangleEngine.GluingWordSpec :=
  ⟨W.lIdx, W.lTau, W.mids, W.rIdx, W.rTau, W.emb.toTE⟩

def _root_.FastTangleExec.BowtieWordSpec.toTE (B : FastTangleExec.BowtieWordSpec) : TangleEngine.BowtieWordSpec :=
  ⟨B.rIdx1, B.tau1, B.rIdx2, B.tau2, B.rRingMap1, B.rIntMap1,
   B.rRingMap2, B.rIntMap2, B.pinchGlobal, B.owner⟩

def _root_.FastTangleExec.MarkedSlotArgs.toTE (ms : FastTangleExec.MarkedSlotArgs) : TangleEngine.MarkedSlotArgs :=
  ⟨ms.lEqR, ms.lEqI, ms.mEqT, ms.mEqB, ms.mEqI, ms.rEqR, ms.rEqI⟩

theorem checkWordEmbed_eq (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (cf : FastTangleExec.Conf) :
    TangleEngine.checkWordEmbed dict.toTE W.toTE cf.to18 =
      FastTangleExec.checkWordEmbed dict W cf := by
  unfold TangleEngine.checkWordEmbed FastTangleExec.checkWordEmbed
  dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.GluingWordSpec.toTE,
    FastTangleExec.WordEmbed.toTE, FastTangleExec.Conf.to18]
  simp only [Array.size_map,
    getElem!_map_eq dict.capsL FastTangleExec.CapAtomSpec.toTE rfl,
    getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
    getElem!_map_eq dict.bimods FastTangleExec.BimodAtomSpec.toTE rfl,
    CapAtomSpec_orient_toTE, BimodAtomSpec_orient_toTE]
  rfl

theorem checkBowtieEmbed_eq (dict : FastTangleExec.PrimeDict)
    (B : FastTangleExec.BowtieWordSpec) (cf : FastTangleExec.Conf) :
    TangleEngine.checkBowtieEmbed dict.toTE B.toTE cf.to18 =
      FastTangleExec.checkBowtieEmbed dict B cf := by
  unfold TangleEngine.checkBowtieEmbed FastTangleExec.checkBowtieEmbed
  dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.BowtieWordSpec.toTE, FastTangleExec.Conf.to18]
  simp only [Array.size_map,
    getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
    CapAtomSpec_orient_toTE]
  rfl

theorem checkMarkedWordEmbed_eq (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (eqR eqI : List (Nat × Nat)) (cf : FastTangleExec.Conf) :
    TangleEngine.checkMarkedWordEmbed dict.toTE W.toTE ms.toTE eqR eqI cf.to18 =
      FastTangleExec.checkMarkedWordEmbed dict W ms eqR eqI cf := by
  unfold TangleEngine.checkMarkedWordEmbed FastTangleExec.checkMarkedWordEmbed
  dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.GluingWordSpec.toTE,
    FastTangleExec.WordEmbed.toTE, FastTangleExec.MarkedSlotArgs.toTE, FastTangleExec.Conf.to18]
  simp only [Array.size_map,
    getElem!_map_eq dict.capsL FastTangleExec.CapAtomSpec.toTE rfl,
    getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
    getElem!_map_eq dict.bimods FastTangleExec.BimodAtomSpec.toTE rfl,
    CapAtomSpec_orient_toTE, BimodAtomSpec_orient_toTE]
  rfl

def _root_.FastTangleExec.PoleVec16.toTE (v : FastTangleExec.PoleVec16) : TangleEngine.PoleVec16 :=
  ⟨v.b00, v.b01, v.b02, v.b03, v.b10, v.b11, v.b12, v.b13,
   v.b20, v.b21, v.b22, v.b23, v.b30, v.b31, v.b32, v.b33⟩

theorem PoleVec16_isZero_toTE (v : FastTangleExec.PoleVec16) :
    v.toTE.isZero = v.isZero := by
  cases v; rfl

theorem PoleVec16_get_toTE (v : FastTangleExec.PoleVec16) :
    v.toTE.get = v.get := by
  funext cu cv; cases v; rfl

theorem PoleVec16_ofMask_eq (m : PoleMask) :
    TangleEngine.PoleVec16.ofMask m = (FastTangleExec.PoleVec16.ofMask m).toTE := rfl

private theorem ofMask_applyTrans_zero (m : PoleMask) :
    TangleEngine.PoleVec16.ofMask (TangleEngine.applyTrans TangleEngine.zeroPoleTrans m) =
      TangleEngine.PoleVec16.zero := by
  have hz : TangleEngine.applyTrans TangleEngine.zeroPoleTrans m = (fun _ _ => false) := by
    funext cu2 cv2
    simp [TangleEngine.applyTrans, TangleEngine.existsPolePair, TangleEngine.fin4List, TangleEngine.zeroPoleTrans]
  rw [hz]; rfl

private theorem ofMask_applyTrans_tauZero (m : PoleMask) :
    TangleEngine.PoleVec16.ofMask (TangleEngine.applyTrans (TangleEngine.tauTrans TangleEngine.zeroPoleTrans) m) =
      TangleEngine.PoleVec16.zero := by
  have hz : TangleEngine.applyTrans (TangleEngine.tauTrans TangleEngine.zeroPoleTrans) m = (fun _ _ => false) := by
    funext cu2 cv2
    simp [TangleEngine.applyTrans, TangleEngine.existsPolePair, TangleEngine.fin4List,
      TangleEngine.tauTrans, TangleEngine.zeroPoleTrans]
  rw [hz]; rfl

theorem lookupCapOpVec_toTE (C : FastTangleExec.CapAtomSpec) (tau : Bool) (arcCode : Nat) :
    (FastTangleExec.lookupCapOpVec C tau arcCode).toTE =
      TangleEngine.PoleVec16.ofMask (TangleEngine.lookupCapOp C.toTE tau arcCode) := by
  cases tau
  · unfold FastTangleExec.lookupCapOpVec FastTangleExec.lookupCapRawVec FastTangleExec.lookupCapEntry
      TangleEngine.lookupCapOp TangleEngine.lookupCapRaw
    simp only [Bool.not_false, ↓reduceIte, CapAtomSpec_nRing_toTE]
    dsimp only [FastTangleExec.CapAtomSpec.toTE]
    rw [canonPermCode_eq, bsearch_eq]
    rcases FastTangleExec.canonPermCode C.nRing arcCode with ⟨wCan, p⟩
    dsimp only
    cases FastTangleExec.bsearch C.canonTable wCan with
    | none => rfl
    | some iv =>
        rcases iv with ⟨_, mNat⟩
        dsimp only
        have heq : TangleEngine.unpermPole p.toTE (TangleEngine.maskOfNat16 mNat) =
            FastTangleExec.unpermPole p (FastTangleExec.maskOfNat16 mNat) := by
          funext cu cv; dsimp [TangleEngine.unpermPole, FastTangleExec.unpermPole]
          rw [Perm4_app_toTE, Perm4_app_toTE]; rfl
        rw [heq, PoleVec16_ofMask_eq]
  · unfold FastTangleExec.lookupCapOpVec FastTangleExec.lookupCapEntry
      TangleEngine.lookupCapOp TangleEngine.lookupCapRaw
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CapAtomSpec_nRing_toTE]
    dsimp only [FastTangleExec.CapAtomSpec.toTE]
    rw [revCode_eq, canonPermCode_eq, bsearch_eq]
    rcases FastTangleExec.canonPermCode C.nRing (FastTangleExec.revCode C.nRing arcCode) with ⟨wCan, p⟩
    dsimp only
    cases FastTangleExec.bsearch C.canonTable wCan with
    | none => rfl
    | some iv =>
        rcases iv with ⟨_, mNat⟩
        dsimp only
        have heq : TangleEngine.tauPole (TangleEngine.unpermPole p.toTE (TangleEngine.maskOfNat16 mNat)) =
            FastTangleExec.tauPole (FastTangleExec.unpermPole p (FastTangleExec.maskOfNat16 mNat)) := by
          funext cu cv
          dsimp [TangleEngine.tauPole, FastTangleExec.tauPole, TangleEngine.unpermPole, FastTangleExec.unpermPole]
          rw [Perm4_app_toTE, Perm4_app_toTE]; rfl
        rw [heq, PoleVec16_ofMask_eq]

theorem stepBimodOpVec_toTE (v : FastTangleExec.PoleVec16) (M : FastTangleExec.BimodAtomSpec)
    (tau : Bool) (topCode botCode : Nat) :
    (FastTangleExec.stepBimodOpVec v M tau topCode botCode).toTE =
      v.toTE.step (fun () => TangleEngine.lookupBimodOp M.toTE tau topCode botCode) := by
  unfold FastTangleExec.stepBimodOpVec TangleEngine.PoleVec16.step
  rw [PoleVec16_isZero_toTE, PoleVec16_get_toTE]
  by_cases hz : v.isZero = true
  · simp [hz]; rfl
  · rw [ite_eq_right hz, ite_eq_right hz]
    cases tau
    · unfold FastTangleExec.lookupBimodEntry TangleEngine.lookupBimodOp TangleEngine.lookupBimodRaw
      simp only [Bool.not_false, ↓reduceIte, BimodAtomSpec_nTop_toTE, BimodAtomSpec_nBot_toTE]
      dsimp only [FastTangleExec.BimodAtomSpec.toTE]
      rw [pairArcCode_eq, canonPermCode_eq, bsearch_eq]
      rcases FastTangleExec.canonPermCode (M.nTop + M.nBot)
        (FastTangleExec.pairArcCode M.nTop M.nBot topCode botCode) with ⟨wCan, p⟩
      dsimp only
      cases FastTangleExec.bsearch M.canonTable wCan with
      | none => dsimp only; exact (ofMask_applyTrans_zero v.get).symm
      | some iv =>
          rcases iv with ⟨_, arrNat⟩
          dsimp only
          have hT : TangleEngine.unpermTrans p.toTE (TangleEngine.transOfArr16 arrNat) =
              FastTangleExec.unpermTrans p (FastTangleExec.transOfArr16 arrNat) := by
            funext c1 d1 c2 d2
            dsimp [TangleEngine.unpermTrans, FastTangleExec.unpermTrans]
            rw [Perm4_app_toTE, Perm4_app_toTE, Perm4_app_toTE, Perm4_app_toTE]; rfl
          rw [hT, ← applyTrans_eq, PoleVec16_ofMask_eq]
    · unfold FastTangleExec.lookupBimodEntry TangleEngine.lookupBimodOp TangleEngine.lookupBimodRaw
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, BimodAtomSpec_nTop_toTE, BimodAtomSpec_nBot_toTE]
      dsimp only [FastTangleExec.BimodAtomSpec.toTE]
      rw [revCode_eq, revCode_eq, pairArcCode_eq, canonPermCode_eq, bsearch_eq]
      rcases FastTangleExec.canonPermCode (M.nTop + M.nBot)
        (FastTangleExec.pairArcCode M.nTop M.nBot
          (FastTangleExec.revCode M.nTop botCode) (FastTangleExec.revCode M.nBot topCode)) with ⟨wCan, p⟩
      dsimp only
      cases FastTangleExec.bsearch M.canonTable wCan with
      | none => dsimp only; exact (ofMask_applyTrans_tauZero v.get).symm
      | some iv =>
          rcases iv with ⟨_, arrNat⟩
          dsimp only
          have hT : TangleEngine.tauTrans (TangleEngine.unpermTrans p.toTE (TangleEngine.transOfArr16 arrNat)) =
              FastTangleExec.tauTrans (FastTangleExec.unpermTrans p (FastTangleExec.transOfArr16 arrNat)) := by
            funext c1 d1 c2 d2
            dsimp [TangleEngine.tauTrans, FastTangleExec.tauTrans, TangleEngine.unpermTrans, FastTangleExec.unpermTrans]
            rw [Perm4_app_toTE, Perm4_app_toTE, Perm4_app_toTE, Perm4_app_toTE]; rfl
          rw [hT, ← applyTrans_eq, PoleVec16_ofMask_eq]

theorem evalMarkedCapVec_toTE (C : FastTangleExec.CapAtomSpec) (tau : Bool)
    (eqR eqI : List (Nat × Nat)) (arcCode : Nat) :
    (FastTangleExec.evalMarkedCapVec C tau eqR eqI arcCode).toTE =
      TangleEngine.PoleVec16.ofMask (TangleEngine.evalMarkedCap C.toTE tau eqR eqI arcCode) := by
  unfold FastTangleExec.evalMarkedCapVec TangleEngine.evalMarkedCap
  by_cases hem : (eqR.isEmpty && eqI.isEmpty) = true
  · rw [ite_eq_left hem, ite_eq_left hem, lookupCapOpVec_toTE]
  · rw [ite_eq_right hem, ite_eq_right hem, CapAtomSpec_orient_toTE, capHasExt_eq]; rfl

theorem stepMarkedBimodVec_toTE (v : FastTangleExec.PoleVec16) (M : FastTangleExec.BimodAtomSpec)
    (tau : Bool) (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat) :
    (FastTangleExec.stepMarkedBimodVec v M tau eqT eqB eqI topCode botCode).toTE =
      v.toTE.step (fun () => TangleEngine.evalMarkedBimod M.toTE tau eqT eqB eqI topCode botCode) := by
  unfold FastTangleExec.stepMarkedBimodVec TangleEngine.evalMarkedBimod
  by_cases hz : v.isZero = true
  · rw [ite_eq_left hz]
    unfold TangleEngine.PoleVec16.step
    rw [PoleVec16_isZero_toTE, ite_eq_left hz]; rfl
  · rw [ite_eq_right hz]
    by_cases hem : (eqT.isEmpty && eqB.isEmpty && eqI.isEmpty) = true
    · rw [ite_eq_left hem]
      have := stepBimodOpVec_toTE v M tau topCode botCode
      simpa [hem] using this
    · rw [ite_eq_right hem]
      unfold TangleEngine.PoleVec16.step
      rw [PoleVec16_isZero_toTE, ite_eq_right hz, ite_eq_right hem, PoleVec16_get_toTE,
        BimodAtomSpec_orient_toTE, bimodHasExt_eq, ← applyTrans_eq]
      rfl

theorem contractVec_eq_contract (v vR : FastTangleExec.PoleVec16) (mR : PoleMask)
    (hvR : vR.toTE = TangleEngine.PoleVec16.ofMask mR) :
    (if v.isZero then false else FastTangleExec.contractVec v vR) =
      v.toTE.contract (fun () => mR) := by
  unfold TangleEngine.PoleVec16.contract
  rw [PoleVec16_isZero_toTE, PoleVec16_get_toTE]
  by_cases hv : v.isZero = true
  · simp [hv]
  · rw [ite_eq_right hv, ite_eq_right hv]
    unfold FastTangleExec.contractVec
    have hgetR : vR.get = mR := by
      funext cu cv
      rw [← PoleVec16_get_toTE, hvR, TangleEngine.PoleVec16.get_ofMask]
    by_cases hvRz : vR.isZero = true
    · have hor : (v.isZero || vR.isZero) = true := by simp [hvRz]
      rw [ite_eq_left hor]
      symm; rw [Bool.eq_false_iff]; intro hpc
      rw [TangleEngine.pairContract_iff] at hpc
      obtain ⟨cu, cv, _, hmR⟩ := hpc
      have hzTE : vR.toTE.isZero = true := by rwa [PoleVec16_isZero_toTE]
      have hfalse := TangleEngine.PoleVec16.get_eq_false_of_isZero hzTE cu cv
      rw [hvR, TangleEngine.PoleVec16.get_ofMask] at hfalse
      dsimp only at hmR
      rw [hfalse] at hmR; cases hmR
    · have hor : ¬ (v.isZero || vR.isZero) = true := by simp [hv, hvRz]
      rw [ite_eq_right hor, hgetR, pairContract_eq]

theorem evalGluingWordVec_eq (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) :
    TangleEngine.evalGluingWordVec dict.toTE W.toTE =
      FastTangleExec.evalGluingWordVec dict W := by
  funext k
  unfold TangleEngine.evalGluingWordVec FastTangleExec.evalGluingWordVec
  dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.GluingWordSpec.toTE, FastTangleExec.WordEmbed.toTE]
  simp only [getElem!_map_eq dict.capsL FastTangleExec.CapAtomSpec.toTE rfl,
    getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
    getElem!_map_eq dict.bimods FastTangleExec.BimodAtomSpec.toTE rfl,
    CapAtomSpec_orient_toTE, BimodAtomSpec_orient_toTE,
    CapAtomSpec_nRing_toTE, BimodAtomSpec_nTop_toTE, BimodAtomSpec_nBot_toTE,
    sliceCode_eq]
  have hfold : ∀ (l : List Nat) (v : FastTangleExec.PoleVec16),
      l.foldl (fun vec i =>
        vec.step fun () =>
          TangleEngine.lookupBimodOp dict.bimods[(W.mids[i]!).1]!.toTE (W.mids[i]!).2
            (FastTangleExec.sliceCode (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k)
            (FastTangleExec.sliceCode (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k)) v.toTE =
      (l.foldl (fun vec i =>
        FastTangleExec.stepBimodOpVec vec dict.bimods[(W.mids[i]!).1]! (W.mids[i]!).2
          (FastTangleExec.sliceCode (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k)
          (FastTangleExec.sliceCode (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k)) v).toTE := by
    intro l
    induction l with
    | nil => intro v; rfl
    | cons i ls ih =>
        intro v
        simp only [List.foldl_cons, ← stepBimodOpVec_toTE]
        exact ih _
  rw [← lookupCapOpVec_toTE, hfold]
  symm
  exact contractVec_eq_contract _ _ _ (lookupCapOpVec_toTE _ _ _)

theorem evalMarkedWord16Vec_eq (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs) :
    TangleEngine.evalMarkedWord16Vec dict.toTE W.toTE ms.toTE =
      FastTangleExec.evalMarkedWord16Vec dict W ms := by
  funext k
  unfold TangleEngine.evalMarkedWord16Vec FastTangleExec.evalMarkedWord16Vec
  dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.GluingWordSpec.toTE,
    FastTangleExec.WordEmbed.toTE, FastTangleExec.MarkedSlotArgs.toTE]
  simp only [getElem!_map_eq dict.capsL FastTangleExec.CapAtomSpec.toTE rfl,
    getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
    getElem!_map_eq dict.bimods FastTangleExec.BimodAtomSpec.toTE rfl,
    CapAtomSpec_orient_toTE, BimodAtomSpec_orient_toTE,
    CapAtomSpec_nRing_toTE, BimodAtomSpec_nTop_toTE, BimodAtomSpec_nBot_toTE,
    sliceCode_eq]
  have hfold : ∀ (l : List Nat) (v : FastTangleExec.PoleVec16),
      l.foldl (fun vec i =>
        vec.step fun () =>
          TangleEngine.evalMarkedBimod dict.bimods[(W.mids[i]!).1]!.toTE (W.mids[i]!).2 (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!)
            (FastTangleExec.sliceCode (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k)
            (FastTangleExec.sliceCode (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k)) v.toTE =
      (l.foldl (fun vec i =>
        FastTangleExec.stepMarkedBimodVec vec dict.bimods[(W.mids[i]!).1]! (W.mids[i]!).2 (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!)
          (FastTangleExec.sliceCode (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k)
          (FastTangleExec.sliceCode (dict.bimods[(W.mids[i]!).1]!.orient (W.mids[i]!).2).nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k)) v).toTE := by
    intro l
    induction l with
    | nil => intro v; rfl
    | cons i ls ih =>
        intro v
        simp only [List.foldl_cons, ← stepMarkedBimodVec_toTE]
        exact ih _
  rw [← evalMarkedCapVec_toTE, hfold]
  symm
  exact contractVec_eq_contract _ _ _ (evalMarkedCapVec_toTE _ _ _ _ _)

theorem pinchMaskOfCap_eq (C : FastTangleExec.CapAtomSpec) (tau : Bool) (arcCode : Nat) (cp : Col4) :
    TangleEngine.pinchMaskOfCap C.toTE tau arcCode cp =
      FastTangleExec.pinchMaskOfCap C tau arcCode cp := by
  unfold TangleEngine.pinchMaskOfCap FastTangleExec.pinchMaskOfCap
  simp only [CapAtomSpec_orient_toTE, CapAtomSpec_nRing_toTE, colFin_eq, lookupCapOp_eq]
  rfl

theorem evalBowtieWord_eq (dict : FastTangleExec.PrimeDict) (B : FastTangleExec.BowtieWordSpec) :
    TangleEngine.evalBowtieWord dict.toTE B.toTE =
      FastTangleExec.evalBowtieWord dict B := by
  funext k
  unfold TangleEngine.evalBowtieWord FastTangleExec.evalBowtieWord
  dsimp only [FastTangleExec.PrimeDict.toTE, FastTangleExec.BowtieWordSpec.toTE]
  simp only [getElem!_map_eq dict.capsR FastTangleExec.CapAtomSpec.toTE rfl,
    CapAtomSpec_orient_toTE, sliceCode_eq, pinchMaskOfCap_eq]
  rfl

/-! ## 7. Top-Level `GoodT` Soundness of `FastTangleExec` Reducibility Verdicts -/

theorem fast_tangleDReducible_good (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hEmb : FastTangleExec.checkWordEmbed dict W cf = true)
    (hD : FastTangleExec.tangleDReducible dict W cf.r = true)
    {k : Nat} (hk : k ∈ DCheck.ringColourings cf.to18.r) :
    GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hk
  have e := getElem!_pos (DCheck.ringColourings cf.to18.r) i hi
  rw [← e]
  unfold FastTangleExec.tangleDReducible FastTangleExec.matchTable10 at hD
  rw [getRingData_eq, ← matchTableN_eq] at hD
  dsimp only [FastTangleExec.Conf.to18] at hi hD ⊢
  rw [List.all_eq_true] at hD
  have hgood := hD i (List.mem_range.2 hi)
  apply runGoodSchedule_sound (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) _
    (by simp; rfl) _ i hgood
  intro j hjs hj
  dsimp only [DCheck.Conf.of18, FastTangleExec.Conf.to18] at hjs ⊢
  have hj' : TangleEngine.evalGluingWord dict.toTE W.toTE ((DCheck.ringColourings cf.r)[j]'hjs) = true := by
    have h1 : FastTangleExec.evalGluingWordVec dict W ((DCheck.ringColourings cf.r)[j]'hjs) = true := by
      rw [getElem!_pos _ j (by simpa using hjs), Array.getElem_map] at hj
      exact hj
    rwa [← evalGluingWordVec_eq, TangleEngine.evalGluingWordVec_eq] at h1
  have hext := TangleEngine.evalGluingWord_imp_extendsQ dict.toTE W.toTE cf.to18
    (by rwa [checkPrimeDictValid_eq]) (by rwa [checkWordEmbed_eq]) _ hj'
  rw [DCheck.extendsQ18_eq] at hext
  rw [getElem!_pos (DCheck.ringColourings cf.r) j hjs]
  exact GoodT.base _ hext

theorem fast_bowtieDReducible_good (dict : FastTangleExec.PrimeDict)
    (B : FastTangleExec.BowtieWordSpec) (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hEmb : FastTangleExec.checkBowtieEmbed dict B cf = true)
    (hD : FastTangleExec.bowtieDReducible dict B cf.r = true)
    {k : Nat} (hk : k ∈ DCheck.ringColourings cf.to18.r) :
    GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hk
  have e := getElem!_pos (DCheck.ringColourings cf.to18.r) i hi
  rw [← e]
  unfold FastTangleExec.bowtieDReducible FastTangleExec.matchTable10 at hD
  rw [getRingData_eq, ← matchTableN_eq] at hD
  dsimp only [FastTangleExec.Conf.to18] at hi hD ⊢
  rw [List.all_eq_true] at hD
  have hgood := hD i (List.mem_range.2 hi)
  apply runGoodSchedule_sound (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) _
    (by simp; rfl) _ i hgood
  intro j hjs hj
  dsimp only [DCheck.Conf.of18, FastTangleExec.Conf.to18] at hjs ⊢
  have hj' : TangleEngine.evalBowtieWord dict.toTE B.toTE ((DCheck.ringColourings cf.r)[j]'hjs) = true := by
    have h1 : FastTangleExec.evalBowtieWord dict B ((DCheck.ringColourings cf.r)[j]'hjs) = true := by
      rw [getElem!_pos _ j (by simpa using hjs), Array.getElem_map] at hj
      exact hj
    rwa [← evalBowtieWord_eq] at h1
  have hext := TangleEngine.evalBowtieWord_imp_extendsQ dict.toTE B.toTE cf.to18
    (by rwa [checkPrimeDictValid_eq]) (by rwa [checkBowtieEmbed_eq]) _ hj'
  rw [DCheck.extendsQ18_eq] at hext
  rw [getElem!_pos (DCheck.ringColourings cf.r) j hjs]
  exact GoodT.base _ hext

theorem fast_wheelDReducible_good (cf : FastTangleExec.Conf)
    (hD : FastTangleExec.wheelDReducible cf = true)
    {k : Nat} (hk : k ∈ DCheck.ringColourings cf.to18.r) :
    GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hk
  have e := getElem!_pos (DCheck.ringColourings cf.to18.r) i hi
  rw [← e]
  unfold FastTangleExec.wheelDReducible FastTangleExec.matchTable10 at hD
  rw [getRingData_eq, ← matchTableN_eq] at hD
  dsimp only [FastTangleExec.Conf.to18] at hi hD ⊢
  rw [List.all_eq_true] at hD
  have hgood := hD i (List.mem_range.2 hi)
  apply runGoodSchedule_sound (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) _
    (by simp; rfl) _ i hgood
  intro j hjs hj
  dsimp only [DCheck.Conf.of18, FastTangleExec.Conf.to18] at hjs ⊢
  have hj' : DCheck.extendsQ (DCheck.Conf.of18 cf.to18) ((DCheck.ringColourings cf.r)[j]'hjs) = true := by
    have h1 : FastTangleExec.extendsQ cf ((DCheck.ringColourings cf.r)[j]'hjs) = true := by
      rw [getElem!_pos _ j (by simpa using hjs), Array.getElem_map] at hj
      exact hj
    rwa [← extendsQ_eq, DCheck.extendsQ18_eq] at h1
  rw [getElem!_pos (DCheck.ringColourings cf.r) j hjs]
  exact GoodT.base _ hj'

theorem fast_tangleCReducible_good (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hEmb : FastTangleExec.checkWordEmbed dict W cf = true)
    (hC : FastTangleExec.tangleCReducible dict W ms cf.r = true)
    {k : Nat} (hk : k ∈ DCheck.ringColourings cf.to18.r)
    (hextX : TangleEngine.evalMarkedWord16 dict.toTE W.toTE ms.toTE k = true) :
    GoodT (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) k := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hk
  have e := getElem!_pos (DCheck.ringColourings cf.to18.r) i hi
  rw [← e] at hextX ⊢
  unfold FastTangleExec.tangleCReducible FastTangleExec.matchTable10 at hC
  rw [getRingData_eq, ← matchTableN_eq] at hC
  dsimp only [FastTangleExec.Conf.to18] at hi hC hextX ⊢
  rw [List.all_eq_true] at hC
  have h := hC i (List.mem_range.2 hi)
  rw [← evalMarkedWord16Vec_eq, TangleEngine.evalMarkedWord16Vec_eq, hextX, Bool.not_true, Bool.or_false] at h
  apply runGoodSchedule_sound (DCheck.matchTableN 10) (DCheck.Conf.of18 cf.to18) _
    (by simp; rfl) _ i h
  intro j hjs hj
  dsimp only [DCheck.Conf.of18, FastTangleExec.Conf.to18] at hjs ⊢
  have hj' : TangleEngine.evalGluingWord dict.toTE W.toTE ((DCheck.ringColourings cf.r)[j]'hjs) = true := by
    have h1 : FastTangleExec.evalGluingWordVec dict W ((DCheck.ringColourings cf.r)[j]'hjs) = true := by
      rw [getElem!_pos _ j (by simpa using hjs), Array.getElem_map] at hj
      exact hj
    rwa [← evalGluingWordVec_eq, TangleEngine.evalGluingWordVec_eq] at h1
  have hext := TangleEngine.evalGluingWord_imp_extendsQ dict.toTE W.toTE cf.to18
    (by rwa [checkPrimeDictValid_eq]) (by rwa [checkWordEmbed_eq]) _ hj'
  rw [DCheck.extendsQ18_eq] at hext
  rw [getElem!_pos (DCheck.ringColourings cf.r) j hjs]
  exact GoodT.base _ hext

/-! ## 8. Fast Entry Smart Constructors (Zero Kernel Dictionary Unfolding) -/

def mkFastLinearDEntry (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : FastTangleExec.checkLinearDCert dict W cf = true) : TangleEngine.TangleDEntry :=
  have h : (((((FastTangleExec.checkWordEmbed dict W cf = true ∧
      FastTangleExec.tangleDReducible dict W cf.r = true) ∧
      2 ≤ cf.r) ∧ cf.r ≤ 19) ∧
      FastTangleExec.checkSym cf = true) ∧
      FastTangleExec.checkLoop cf = true) := by
    simpa only [FastTangleExec.checkLinearDCert, Bool.and_eq_true, decide_eq_true_eq] using hCert
  { poolId := poolId
    cf := cf.to18
    hr2 := h.1.1.1.2
    hr := h.1.1.2
    hsym := sym_of_checkSym h.1.2
    hloop := loop_of_checkLoop h.2
    hGood := fun _ hk => fast_tangleDReducible_good dict W cf hValid h.1.1.1.1.1 h.1.1.1.1.2 hk }

def mkFastBowtieDEntry (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (B : FastTangleExec.BowtieWordSpec) (cf : FastTangleExec.Conf)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : FastTangleExec.checkBowtieDCert dict B cf = true) : TangleEngine.TangleDEntry :=
  have h : (((((FastTangleExec.checkBowtieEmbed dict B cf = true ∧
      FastTangleExec.bowtieDReducible dict B cf.r = true) ∧
      2 ≤ cf.r) ∧ cf.r ≤ 19) ∧
      FastTangleExec.checkSym cf = true) ∧
      FastTangleExec.checkLoop cf = true) := by
    simpa only [FastTangleExec.checkBowtieDCert, Bool.and_eq_true, decide_eq_true_eq] using hCert
  { poolId := poolId
    cf := cf.to18
    hr2 := h.1.1.1.2
    hr := h.1.1.2
    hsym := sym_of_checkSym h.1.2
    hloop := loop_of_checkLoop h.2
    hGood := fun _ hk => fast_bowtieDReducible_good dict B cf hValid h.1.1.1.1.1 h.1.1.1.1.2 hk }

def mkFastWheelDEntry (poolId : Nat) (cf : FastTangleExec.Conf)
    (hCert : FastTangleExec.checkWheelDCert cf = true) : TangleEngine.TangleDEntry :=
  have h : ((((FastTangleExec.wheelDReducible cf = true ∧
      2 ≤ cf.r) ∧ cf.r ≤ 19) ∧
      FastTangleExec.checkSym cf = true) ∧
      FastTangleExec.checkLoop cf = true) := by
    simpa only [FastTangleExec.checkWheelDCert, Bool.and_eq_true, decide_eq_true_eq] using hCert
  { poolId := poolId
    cf := cf.to18
    hr2 := h.1.1.1.2
    hr := h.1.1.2
    hsym := sym_of_checkSym h.1.2
    hloop := loop_of_checkLoop h.2
    hGood := fun _ hk => fast_wheelDReducible_good cf h.1.1.1.1 hk }

def mkFastLinearCEntry (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : FastTangleExec.checkLinearCCert dict W ms cf eqR eqI lbl = true) :
    TangleEngine.TangleCEntry :=
  have h : ((((((((FastTangleExec.checkWordEmbed dict W cf = true ∧
      FastTangleExec.checkMarkedWordEmbed dict W ms eqR eqI cf = true) ∧
      FastTangleExec.tangleCReducible dict W ms cf.r = true) ∧
      FastTangleExec.admissibleX cf eqR eqI lbl = true) ∧
      2 ≤ cf.r) ∧ cf.r ≤ 19) ∧
      FastTangleExec.checkSym cf = true) ∧
      FastTangleExec.checkLoop cf = true) ∧
      FastTangleExec.checkRR cf = true) := by
    simpa only [FastTangleExec.checkLinearCCert, Bool.and_eq_true, decide_eq_true_eq] using hCert
  { poolId := poolId
    cf := cf.to18
    eqR := eqR
    eqI := eqI
    lbl := lbl
    hadm := by rw [admissibleX_eq]; exact h.1.1.1.1.1.2
    hr2 := h.1.1.1.1.2
    hr := h.1.1.1.2
    hsym := sym_of_checkSym h.1.1.2
    hloop := loop_of_checkLoop h.1.2
    hrr := rr_of_checkRR h.2
    hGoodX := fun {n T G ρ ι} O {c} hc lam hX => by
      have hr2 : 2 ≤ cf.to18.r := h.1.1.1.1.2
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
      have hextX := TangleEngine.evalMarkedWord16_complete_XCompat
        dict.toTE W.toTE ms.toTE eqR eqI cf.to18 hr2
        (by rwa [checkPrimeDictValid_eq])
        (by rw [checkMarkedWordEmbed_eq]; exact h.1.1.1.1.1.1.1.2)
        O hc lam hX
      exact fast_tangleCReducible_good dict W ms cf hValid h.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.2 hmem hextX }

def mkFastLinearCEntryF (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : FastTangleExec.checkLinearCFCert dict W ms cf eqR eqI lbl = true) :
    TangleEngine.TangleCEntryF :=
  have h : FastTangleExec.checkLinearCCert dict W ms cf eqR eqI lbl = true ∧
      FastTangleExec.foldSafeX cf eqR eqI lbl = true := by
    simpa only [FastTangleExec.checkLinearCFCert, Bool.and_eq_true] using hCert
  { toTangleCEntry := mkFastLinearCEntry poolId dict W ms cf eqR eqI lbl hValid h.1
    hfold := by dsimp only [mkFastLinearCEntry]; rw [foldSafeX_eq]; exact h.2 }

def mkFastLinearCEntryM (poolId : Nat) (dict : FastTangleExec.PrimeDict)
    (W : FastTangleExec.GluingWordSpec) (ms : FastTangleExec.MarkedSlotArgs)
    (cf : FastTangleExec.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : FastTangleExec.checkPrimeDictValid dict = true)
    (hCert : FastTangleExec.checkLinearCMCert dict W ms cf eqR eqI lbl = true) :
    TangleEngine.TangleCEntryM :=
  have h : ((((((((FastTangleExec.checkWordEmbed dict W cf = true ∧
      FastTangleExec.checkMarkedWordEmbed dict W ms eqR eqI cf = true) ∧
      FastTangleExec.tangleCReducible dict W ms cf.r = true) ∧
      FastTangleExec.admissibleXM cf eqR eqI lbl = true) ∧
      2 ≤ cf.r) ∧ cf.r ≤ 19) ∧
      FastTangleExec.checkSym cf = true) ∧
      FastTangleExec.checkLoop cf = true) ∧
      FastTangleExec.checkRR cf = true) := by
    simpa only [FastTangleExec.checkLinearCMCert, Bool.and_eq_true, decide_eq_true_eq] using hCert
  { poolId := poolId
    cf := cf.to18
    eqR := eqR
    eqI := eqI
    lbl := lbl
    hadmM := by rw [admissibleXM_eq]; exact h.1.1.1.1.1.2
    hr2 := h.1.1.1.1.2
    hr := h.1.1.1.2
    hsym := sym_of_checkSym h.1.1.2
    hloop := loop_of_checkLoop h.1.2
    hrr := rr_of_checkRR h.2
    hGoodX := fun {n T G ρ ι} O {c} hc lam hX => by
      have hr2 : 2 ≤ cf.to18.r := h.1.1.1.1.2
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
      have hextX := TangleEngine.evalMarkedWord16_complete_XCompat
        dict.toTE W.toTE ms.toTE eqR eqI cf.to18 hr2
        (by rwa [checkPrimeDictValid_eq])
        (by rw [checkMarkedWordEmbed_eq]; exact h.1.1.1.1.1.1.1.2)
        O hc lam hX
      exact fast_tangleCReducible_good dict W ms cf hValid h.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.2 hmem hextX }

end FastTangleBridge
