import CGlueMerge

/-!
# TangleCore: Verified 4-Strand Tangle Engine & Compositional `DCheck18` / `CGlue` Replacement

Replaces monolithic per-configuration backtracking (`DCheck18.extendsQ` and `DCheck.extCAux`)
with compositional 4-strand Temperley–Lieb / boundary-pole operator evaluation over the
canonical (`τ = 0`, `S₄`-first-appearance) Prime Tangle Tables (`72` base tables of `15,557`
canonical entries + `2` Bowtie-Pinch Bimodules `#73` & `#74` = `74` tables, plus `BowtieJoin`
diagonal `c_u = c_v` ear-inversion).

All soundness and completeness theorems connect directly to upstream `SimpleGraph.SphericalMap`:
* `TangleDEntry.colorable` → `T.graph.Colorable 4` (via `ConfigOccW.colorable_of_goodT`)
* `TangleCEntry.colorable` / `TangleCEntryF.colorable` → `T.graph.Colorable 4`
* `TangleCEntryM.colorable_of_loopFree` / `colorable_merge` → `T.graph.Colorable 4`
* `four_color_of_unavoidable_tangle` → `M.graph.Colorable 4`

Zero `sorry`, zero new custom axioms.
-/

namespace TangleEngine

open DCheck DCheck.R2 SimpleGraph SimpleGraph.SphericalMap
open VacancySlide VacancyShortFill VacancyIcosahedral VacancyCliqueLift
open SimpleGraph.SphericalMap.ClaimGlue (SmallerColorable MinimalCounterexample Internally6 DEntry OccursW)
open SimpleGraph.SphericalMap.CGlue (CEntry CEntryF CEntryM OccursCX OccursCXF)

/-! ## 1. Finite `S₄` Permutations (`Perm4`) & First-Appearance Canonicalizer (`Map4`) -/

abbrev Col4 := Fin 4

def fin4List : List Col4 := [0, 1, 2, 3]

theorem mem_fin4List (c : Col4) : c ∈ fin4List := by
  rcases c with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 => decide +revert
  | n + 4 => omega

structure Perm4 where
  f0 : Col4
  f1 : Col4
  f2 : Col4
  f3 : Col4
deriving DecidableEq, Repr, Inhabited

namespace Perm4

@[inline] def app (p : Perm4) (c : Col4) : Col4 :=
  match c.val with
  | 0 => p.f0
  | 1 => p.f1
  | 2 => p.f2
  | _ => p.f3

def isBij (p : Perm4) : Bool :=
  (p.f0 != p.f1) && (p.f0 != p.f2) && (p.f0 != p.f3) &&
  (p.f1 != p.f2) && (p.f1 != p.f3) && (p.f2 != p.f3)

@[inline] def invAt (p : Perm4) (y : Col4) : Col4 :=
  if p.f0 == y then 0
  else if p.f1 == y then 1
  else if p.f2 == y then 2
  else 3

def inv (p : Perm4) : Perm4 :=
  ⟨p.invAt 0, p.invAt 1, p.invAt 2, p.invAt 3⟩

def fin4All (pred : Col4 → Bool) : Bool :=
  pred 0 && pred 1 && pred 2 && pred 3

theorem fin4All_iff (pred : Col4 → Bool) :
    fin4All pred = true ↔ ∀ c : Col4, pred c = true := by
  simp only [fin4All, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ⟨v, hv⟩
    match v with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
    | n + 4 => omega
  · intro h; exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

def perm4All (pred : Perm4 → Bool) : Bool :=
  fin4All fun a => fin4All fun b => fin4All fun c => fin4All fun d => pred ⟨a, b, c, d⟩

theorem perm4All_iff (pred : Perm4 → Bool) :
    perm4All pred = true ↔ ∀ p : Perm4, pred p = true := by
  simp only [perm4All, fin4All_iff]
  constructor
  · intro h ⟨a, b, c, d⟩; exact h a b c d
  · intro h a b c d; exact h ⟨a, b, c, d⟩

theorem inv_left_check :
    perm4All (fun p => !p.isBij || fin4All (fun c => p.inv.app (p.app c) == c)) = true := by
  decide

theorem inv_right_check :
    perm4All (fun p => !p.isBij || fin4All (fun c => p.app (p.inv.app c) == c)) = true := by
  decide

theorem inv_bij_check :
    perm4All (fun p => !p.isBij || p.inv.isBij) = true := by
  decide

theorem inv_app (p : Perm4) (hp : p.isBij = true) (c : Col4) : p.inv.app (p.app c) = c := by
  have h := (perm4All_iff _).1 inv_left_check p
  rw [hp, Bool.not_true, Bool.false_or, fin4All_iff] at h
  exact eq_of_beq (h c)

theorem app_inv (p : Perm4) (hp : p.isBij = true) (c : Col4) : p.app (p.inv.app c) = c := by
  have h := (perm4All_iff _).1 inv_right_check p
  rw [hp, Bool.not_true, Bool.false_or, fin4All_iff] at h
  exact eq_of_beq (h c)

theorem app_inj (p : Perm4) (hp : p.isBij = true) {a b : Col4} (hab : p.app a = p.app b) :
    a = b := by
  have := congrArg p.inv.app hab
  rwa [inv_app p hp, inv_app p hp] at this

theorem inv_isBij (p : Perm4) (hp : p.isBij = true) : p.inv.isBij = true := by
  have h := (perm4All_iff _).1 inv_bij_check p
  simpa [hp] using h

def allPerms24 : List Perm4 :=
  (fin4List.flatMap fun a => fin4List.flatMap fun b =>
    fin4List.flatMap fun c => fin4List.map fun d => Perm4.mk a b c d).filter isBij

end Perm4

/-- Partial 4-color renaming (`4` denotes unseen). -/
structure Map4 where
  m0 : Fin 5
  m1 : Fin 5
  m2 : Fin 5
  m3 : Fin 5
deriving DecidableEq, Repr

namespace Map4

def init : Map4 := ⟨4, 4, 4, 4⟩

@[inline] def get (mp : Map4) (c : Col4) : Fin 5 :=
  match c.val with
  | 0 => mp.m0 | 1 => mp.m1 | 2 => mp.m2 | _ => mp.m3

@[inline] def set (mp : Map4) (c : Col4) (v : Fin 5) : Map4 :=
  match c.val with
  | 0 => { mp with m0 := v }
  | 1 => { mp with m1 := v }
  | 2 => { mp with m2 := v }
  | _ => { mp with m3 := v }

def valid (mp : Map4) (u : Fin 5) : Bool :=
  let vals := fin4List.filterMap fun c =>
    let v := mp.get c
    if v.val < 4 then some v.val else none
  vals.length == u.val &&
  vals.all (· < u.val) &&
  (Perm4.fin4All fun a => Perm4.fin4All fun b =>
    a == b || mp.get a == 4 || mp.get a != mp.get b)

@[inline] def step (mp : Map4) (u : Fin 5) (c : Col4) : Map4 × Fin 5 × Col4 :=
  let cur := mp.get c
  if h : cur.val < 4 then
    (mp, u, ⟨cur.val, h⟩)
  else
    let d : Col4 := ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩
    let u' : Fin 5 := ⟨min 4 (u.val + 1), by omega⟩
    (mp.set c ⟨d.val, by omega⟩, u', d)

def complete (mp : Map4) (u : Fin 5) : Perm4 :=
  let (mp1, u1, d0) := step mp u 0
  let (mp2, u2, d1) := step mp1 u1 1
  let (mp3, u3, d2) := step mp2 u2 2
  let (_, _, d3) := step mp3 u3 3
  ⟨d0, d1, d2, d3⟩

def fin5All (pred : Fin 5 → Bool) : Bool :=
  pred 0 && pred 1 && pred 2 && pred 3 && pred 4

theorem fin5All_iff (pred : Fin 5 → Bool) :
    fin5All pred = true ↔ ∀ u : Fin 5, pred u = true := by
  simp only [fin5All, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ ⟨v, hv⟩
    match v with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
    | n + 5 => omega
  · intro h; exact ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩

def map4All (pred : Map4 → Bool) : Bool :=
  fin5All fun a => fin5All fun b => fin5All fun c => fin5All fun d => pred ⟨a, b, c, d⟩

theorem map4All_iff (pred : Map4 → Bool) :
    map4All pred = true ↔ ∀ mp : Map4, pred mp = true := by
  simp only [map4All, fin5All_iff]
  constructor
  · intro h ⟨a, b, c, d⟩; exact h a b c d
  · intro h a b c d; exact h ⟨a, b, c, d⟩

theorem init_valid : valid init 0 = true := by decide

theorem step_spec_check :
    map4All (fun mp => fin5All fun u => Perm4.fin4All fun c =>
      !valid mp u ||
      (let (mp', u', d) := step mp u c
       valid mp' u' &&
       (mp'.get c == ⟨d.val, by omega⟩) &&
       (Perm4.fin4All fun x => !(mp.get x).val.ble 3 || mp'.get x == mp.get x) &&
       decide (d.val < min 4 (u.val + 1)) &&
       decide (u'.val = if d.val == u.val then u.val + 1 else u.val))) = true := by
  decide

theorem complete_spec_check :
    map4All (fun mp => fin5All fun u =>
      !valid mp u ||
      (let p := complete mp u
       p.isBij &&
       Perm4.fin4All (fun x => !(mp.get x).val.ble 3 || ⟨(p.app x).val, by omega⟩ == mp.get x))) = true := by
  decide

theorem step_spec (mp : Map4) (u : Fin 5) (c : Col4) (hv : valid mp u = true) :
    let (mp', u', d) := step mp u c
    valid mp' u' = true ∧
    mp'.get c = ⟨d.val, by omega⟩ ∧
    (∀ x : Col4, (mp.get x).val < 4 → mp'.get x = mp.get x) ∧
    d.val < min 4 (u.val + 1) ∧
    u'.val = (if d.val == u.val then u.val + 1 else u.val) := by
  have h := (Perm4.fin4All_iff _).1 ((fin5All_iff _).1 ((map4All_iff _).1 step_spec_check mp) u) c
  rw [hv, Bool.not_true, Bool.false_or] at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Perm4.fin4All_iff] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨h1, h2, ?_, h4, ?_⟩
  · intro x hx
    have hx' : (mp.get x).val.ble 3 = true := by rw [Nat.ble_eq]; omega
    have := h3 x
    simpa [hx'] using this
  · simpa [beq_iff_eq] using h5

theorem complete_spec (mp : Map4) (u : Fin 5) (hv : valid mp u = true) :
    (complete mp u).isBij = true ∧
    ∀ x : Col4, (mp.get x).val < 4 → (⟨((complete mp u).app x).val, by omega⟩ : Fin 5) = mp.get x := by
  have h := (fin5All_iff _).1 ((map4All_iff _).1 complete_spec_check mp) u
  rw [hv, Bool.not_true, Bool.false_or] at h
  dsimp only at h
  simp only [Bool.and_eq_true, Perm4.fin4All_iff] at h
  refine ⟨h.1, fun x hx => ?_⟩
  have hx' : (mp.get x).val.ble 3 = true := by rw [Nat.ble_eq]; omega
  have := h.2 x
  simpa [hx'] using this

end Map4

/-! ## 2. Packed 2-Bit Arc Canonicalization & Universal Stirling Arc Enumeration -/

@[inline] def colFin (k i : Nat) : Col4 :=
  ⟨col k i, S1.col_lt k i⟩

def allCanonArcsAux : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, acc => [acc]
  | fuel + 1, pos, used, acc =>
      (List.range (min 4 (used + 1))).flatMap fun d =>
        allCanonArcsAux fuel (pos + 1) (if d == used then used + 1 else used) (acc ||| (d <<< (2 * pos)))

def allCanonArcs (n : Nat) : List Nat :=
  allCanonArcsAux n 0 0 0

def canonPermAux (w : Nat) : Nat → Nat → Map4 → Fin 5 → Nat → Nat × Perm4
  | 0, _, mp, u, acc => (acc, mp.complete u)
  | fuel + 1, pos, mp, u, acc =>
      let (mp', u', d) := mp.step u (colFin w pos)
      canonPermAux w fuel (pos + 1) mp' u' (acc ||| (d.val <<< (2 * pos)))

@[inline] def canonPermCode (n w : Nat) : Nat × Perm4 :=
  canonPermAux w n 0 Map4.init 0 0

theorem canonPermAux_spec (w : Nat) :
    ∀ fuel pos mp (u : Fin 5) acc,
      Map4.valid mp u = true →
      (∀ j, 2 * pos ≤ j → acc.testBit j = false) →
      (∀ t, t < pos → (mp.get (colFin w t)).val < 4 ∧ col acc t = (mp.get (colFin w t)).val) →
      let (wCan, p) := canonPermAux w fuel pos mp u acc
      p.isBij = true ∧
      wCan ∈ allCanonArcsAux fuel pos u.val acc ∧
      (∀ t, t < pos + fuel → col wCan t = (p.app (colFin w t)).val) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos mp u acc hv _ hprev
      dsimp only [canonPermAux, allCanonArcsAux]
      obtain ⟨hbij, hcomp⟩ := Map4.complete_spec mp u hv
      refine ⟨hbij, by simp, fun t ht => ?_⟩
      have ht' : t < pos := by omega
      obtain ⟨hlt, hca⟩ := hprev t ht'
      have hc := hcomp (colFin w t) hlt
      have hval : ((mp.complete u).app (colFin w t)).val = (mp.get (colFin w t)).val :=
        congrArg Fin.val hc
      omega
  | succ fuel ih =>
      intro pos mp u acc hv hhigh hprev
      dsimp only [canonPermAux]
      have hst := Map4.step_spec mp u (colFin w pos) hv
      generalize mp.step u (colFin w pos) = st at hst ⊢
      rcases st with ⟨mp', u', d⟩
      rcases hst with ⟨hv', hget_pos, hpres, hd_lt, hu'_eq⟩
      have hhigh' : ∀ j, 2 * (pos + 1) ≤ j → (acc ||| (d.val <<< (2 * pos))).testBit j = false :=
        S1.or_high acc d.val pos d.isLt hhigh
      have hprev' : ∀ t, t < pos + 1 →
          (mp'.get (colFin w t)).val < 4 ∧ col (acc ||| (d.val <<< (2 * pos))) t = (mp'.get (colFin w t)).val := by
        intro t ht
        by_cases htp : t < pos
        · obtain ⟨hlt, hca⟩ := hprev t htp
          have hp := hpres (colFin w t) hlt
          rw [hp]
          refine ⟨hlt, ?_⟩
          rw [S1.col_or_low acc d.val pos t htp, hca]
        · have heq : t = pos := by omega
          subst heq
          rw [hget_pos, S1.col_or_top acc d.val t d.isLt hhigh]
          exact ⟨d.isLt, rfl⟩
      have hrec := ih (pos + 1) mp' u' (acc ||| (d.val <<< (2 * pos))) hv' hhigh' hprev'
      dsimp only at hrec ⊢
      rcases hrec with ⟨hbij, hmem, hcols⟩
      refine ⟨hbij, ?_, fun t ht => hcols t (by omega)⟩
      unfold allCanonArcsAux
      rw [List.mem_flatMap]
      refine ⟨d.val, List.mem_range.2 hd_lt, ?_⟩
      rwa [← hu'_eq]

theorem canonPermCode_spec (n w : Nat) :
    let (wCan, p) := canonPermCode n w
    p.isBij = true ∧
    wCan ∈ allCanonArcs n ∧
    (∀ t, t < n → col wCan t = (p.app (colFin w t)).val) := by
  have h := canonPermAux_spec w n 0 Map4.init 0 0 Map4.init_valid
    (fun j _ => Nat.zero_testBit j) (fun _ ht => by omega)
  simpa [canonPermCode, allCanonArcs] using h

def revCode (n w : Nat) : Nat :=
  code (fun t => col w (n - 1 - t)) n

theorem col_revCode (n w t : Nat) (ht : t < n) :
    col (revCode n w) t = col w (n - 1 - t) :=
  col_code (fun s => col w (n - 1 - s)) (fun s => S1.col_lt w (n - 1 - s)) n t ht

def sliceCode (len : Nat) (rmap : Nat → Nat) (k : Nat) : Nat :=
  code (fun s => col k (rmap s)) len

theorem col_sliceCode (len : Nat) (rmap : Nat → Nat) (k s : Nat) (hs : s < len) :
    col (sliceCode len rmap k) s = col k (rmap s) :=
  col_code (fun i => col k (rmap i)) (fun i => S1.col_lt k (rmap i)) len s hs

def pairArcCode (nTop nBot topCode botCode : Nat) : Nat :=
  code (fun s => if s < nTop then col topCode s else col botCode (s - nTop)) (nTop + nBot)

theorem col_pairArcCode_top (nTop nBot topCode botCode s : Nat) (hs : s < nTop) :
    col (pairArcCode nTop nBot topCode botCode) s = col topCode s := by
  rw [pairArcCode, col_code _ (fun i => by split <;> exact S1.col_lt _ _) (nTop + nBot) s (by omega)]
  simp [hs]

theorem col_pairArcCode_bot (nTop nBot topCode botCode s : Nat) (hs : s < nBot) :
    col (pairArcCode nTop nBot topCode botCode) (nTop + s) = col botCode s := by
  rw [pairArcCode, col_code _ (fun i => by split <;> exact S1.col_lt _ _) (nTop + nBot) (nTop + s) (by omega)]
  have hnot : ¬ (nTop + s < nTop) := by omega
  simp [hnot]

/-! ## 3. Verified Binary Search (`bsearch`) -/

def bsearchAux {α : Type} (tbl : Array (Nat × α)) (key : Nat) : Nat → Nat → Nat → Option (Fin tbl.size × α)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
      if hle : lo < hi then
        if hmid : (lo + hi) / 2 < tbl.size then
          let entry := tbl[(lo + hi) / 2]
          if entry.1 == key then
            some (⟨(lo + hi) / 2, hmid⟩, entry.2)
          else if entry.1 < key then
            bsearchAux tbl key fuel ((lo + hi) / 2 + 1) hi
          else
            bsearchAux tbl key fuel lo ((lo + hi) / 2)
        else
          none
      else
        none

@[inline] def bsearch {α : Type} (tbl : Array (Nat × α)) (key : Nat) : Option (Fin tbl.size × α) :=
  bsearchAux tbl key (tbl.size + 1) 0 tbl.size

theorem bsearchAux_sound {α : Type} (tbl : Array (Nat × α)) (key : Nat) :
    ∀ fuel lo hi idx val,
      bsearchAux tbl key fuel lo hi = some (idx, val) →
      tbl[idx] = (key, val) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
      intro lo hi idx val h
      unfold bsearchAux at h
      split at h
      · split at h
        · rename_i hle hmid
          dsimp only at h
          split at h
          · rename_i heq
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact Prod.ext (eq_of_beq heq) rfl
          · split at h
            · exact ih _ _ idx val h
            · exact ih _ _ idx val h
        · cases h
      · cases h

theorem bsearch_sound {α : Type} (tbl : Array (Nat × α)) (key : Nat) {idx : Fin tbl.size} {val : α}
    (h : bsearch tbl key = some (idx, val)) : tbl[idx.val] = (key, val) :=
  bsearchAux_sound tbl key (tbl.size + 1) 0 tbl.size idx val h

/-! ## 4. 16-Bit Pole Masks (`PoleMask`), Transfer Operators (`PoleTrans`), & Atom Specifications -/

abbrev PoleMask := Col4 → Col4 → Bool
abbrev PoleTrans := Col4 → Col4 → Col4 → Col4 → Bool

@[inline] def poleBit (cu cv : Col4) : Nat := 4 * cu.val + cv.val

@[inline] def maskOfNat16 (m : Nat) : PoleMask :=
  fun cu cv => m.testBit (poleBit cu cv)

@[inline] def transOfArr16 (arr : Array Nat) : PoleTrans :=
  fun cu1 cv1 cu2 cv2 => (arr.getD (poleBit cu1 cv1) 0).testBit (poleBit cu2 cv2)

@[inline] def zeroPoleMask : PoleMask := fun _ _ => false
@[inline] def zeroPoleTrans : PoleTrans := fun _ _ _ _ => false

@[inline] def tauPole (m : PoleMask) : PoleMask := fun cu cv => m cv cu
@[inline] def tauTrans (T : PoleTrans) : PoleTrans := fun cu1 cv1 cu2 cv2 => T cv1 cu1 cv2 cu2

@[inline] def unpermPole (p : Perm4) (m : PoleMask) : PoleMask :=
  fun cu cv => m (p.app cu) (p.app cv)

@[inline] def unpermTrans (p : Perm4) (T : PoleTrans) : PoleTrans :=
  fun cu1 cv1 cu2 cv2 => T (p.app cu1) (p.app cv1) (p.app cu2) (p.app cv2)

def existsPolePair (pred : Col4 → Col4 → Bool) : Bool :=
  fin4List.any fun cu => fin4List.any fun cv => pred cu cv

theorem existsPolePair_iff (pred : Col4 → Col4 → Bool) :
    existsPolePair pred = true ↔ ∃ cu cv : Col4, pred cu cv = true := by
  simp only [existsPolePair, List.any_eq_true]
  exact ⟨fun ⟨cu, _, cv, _, h⟩ => ⟨cu, cv, h⟩,
         fun ⟨cu, cv, h⟩ => ⟨cu, mem_fin4List cu, cv, mem_fin4List cv, h⟩⟩

def applyTrans (T : PoleTrans) (m : PoleMask) : PoleMask :=
  fun cu2 cv2 => existsPolePair fun cu1 cv1 => m cu1 cv1 && T cu1 cv1 cu2 cv2

def pairContract (mL mR : PoleMask) : Bool :=
  existsPolePair fun cu cv => mL cu cv && mR cu cv

theorem applyTrans_iff (T : PoleTrans) (m : PoleMask) (cu2 cv2 : Col4) :
    applyTrans T m cu2 cv2 = true ↔ ∃ cu1 cv1 : Col4, m cu1 cv1 = true ∧ T cu1 cv1 cu2 cv2 = true := by
  rw [applyTrans, existsPolePair_iff]; simp only [Bool.and_eq_true]

theorem pairContract_iff (mL mR : PoleMask) :
    pairContract mL mR = true ↔ ∃ cu cv : Col4, mL cu cv = true ∧ mR cu cv = true := by
  rw [pairContract, existsPolePair_iff]; simp only [Bool.and_eq_true]

structure CapAtomSpec where
  idName : String
  nRing : Nat
  mLocal : Nat
  poleU : Nat
  poleV : Nat
  ringAdj : Array (Array Nat)
  intAdj : Array (Array Nat)
  canonTable : Array (Nat × Nat)
deriving Inhabited, Repr

structure BimodAtomSpec where
  idName : String
  nTop : Nat
  nBot : Nat
  mLocal : Nat
  lu1 : Nat
  lv1 : Nat
  lu2 : Nat
  lv2 : Nat
  topAdj : Array (Array Nat)
  botAdj : Array (Array Nat)
  intAdj : Array (Array Nat)
  canonTable : Array (Nat × Array Nat)
deriving Inhabited, Repr

structure PrimeDict where
  capsL : Array CapAtomSpec
  bimods : Array BimodAtomSpec
  capsR : Array CapAtomSpec
deriving Inhabited

def CapAtomSpec.orient (C : CapAtomSpec) (tau : Bool) : CapAtomSpec :=
  if !tau then C
  else
    { C with
      poleU := C.poleV
      poleV := C.poleU
      ringAdj := C.ringAdj.map fun s => s.map fun r => C.nRing - 1 - r }

def BimodAtomSpec.orient (M : BimodAtomSpec) (tau : Bool) : BimodAtomSpec :=
  if !tau then M
  else
    { M with
      nTop := M.nBot
      nBot := M.nTop
      lu1 := M.lv1
      lv1 := M.lu1
      lu2 := M.lv2
      lv2 := M.lu2
      topAdj := M.botAdj.map fun s => s.map fun r => M.nBot - 1 - r
      botAdj := M.topAdj.map fun s => s.map fun r => M.nTop - 1 - r }

/-! ## 5. Local Atom Coloring Semantics & Marked-Atom Backtracking (`m_local ≤ 10`) -/

def CapValidCol (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cols : Nat → Col4) : Prop :=
  (∀ a, a < C.mLocal → ∀ t ∈ C.ringAdj[a]!,
    (eqR.contains (t, a) = true → colFin arcCode t = cols a) ∧
    (eqR.contains (t, a) = false → colFin arcCode t ≠ cols a)) ∧
  (∀ a, a < C.mLocal → ∀ b ∈ C.intAdj[a]!, b < a →
    ((eqI.contains (b, a) || eqI.contains (a, b)) = true → cols b = cols a) ∧
    ((eqI.contains (b, a) || eqI.contains (a, b)) = false → cols b ≠ cols a))

def BimodValidCol (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) (cols : Nat → Col4) : Prop :=
  (∀ a, a < M.mLocal → ∀ t ∈ M.topAdj[a]!,
    (eqT.contains (t, a) = true → colFin topCode t = cols a) ∧
    (eqT.contains (t, a) = false → colFin topCode t ≠ cols a)) ∧
  (∀ a, a < M.mLocal → ∀ t ∈ M.botAdj[a]!,
    (eqB.contains (t, a) = true → colFin botCode t = cols a) ∧
    (eqB.contains (t, a) = false → colFin botCode t ≠ cols a)) ∧
  (∀ a, a < M.mLocal → ∀ b ∈ M.intAdj[a]!, b < a →
    ((eqI.contains (b, a) || eqI.contains (a, b)) = true → cols b = cols a) ∧
    ((eqI.contains (b, a) || eqI.contains (a, b)) = false → cols b ≠ cols a))

def capExtAux (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cu cv : Col4) :
    Nat → Array Nat → Bool
  | 0, cols =>
      cols.getD C.poleU 4 == cu.val && cols.getD C.poleV 4 == cv.val
  | f + 1, cols =>
      let a := cols.size
      let candidates : List Nat :=
        [0, 1, 2, 3].filter fun x =>
          (a != C.poleU || x == cu.val) &&
          (a != C.poleV || x == cv.val)
      candidates.any fun x =>
        (C.ringAdj[a]!).all (fun t =>
          if eqR.contains (t, a) then col arcCode t == x else col arcCode t != x) &&
        (C.intAdj[a]!).all (fun b => b ≥ a ||
          (if eqI.contains (b, a) || eqI.contains (a, b) then cols[b]! == x else cols[b]! != x)) &&
        capExtAux C eqR eqI arcCode cu cv f (cols.push x)

def capHasExt (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cu cv : Col4) : Bool :=
  capExtAux C eqR eqI arcCode cu cv C.mLocal #[]

def bimodExtAux (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat)
    (cu1 cv1 cu2 cv2 : Col4) : Nat → Array Nat → Bool
  | 0, cols =>
      cols.getD M.lu1 4 == cu1.val && cols.getD M.lv1 4 == cv1.val &&
      cols.getD M.lu2 4 == cu2.val && cols.getD M.lv2 4 == cv2.val
  | f + 1, cols =>
      let a := cols.size
      let candidates : List Nat :=
        [0, 1, 2, 3].filter fun x =>
          (a != M.lu1 || x == cu1.val) &&
          (a != M.lv1 || x == cv1.val) &&
          (a != M.lu2 || x == cu2.val) &&
          (a != M.lv2 || x == cv2.val)
      candidates.any fun x =>
        (M.topAdj[a]!).all (fun t =>
          if eqT.contains (t, a) then col topCode t == x else col topCode t != x) &&
        (M.botAdj[a]!).all (fun t =>
          if eqB.contains (t, a) then col botCode t == x else col botCode t != x) &&
        (M.intAdj[a]!).all (fun b => b ≥ a ||
          (if eqI.contains (b, a) || eqI.contains (a, b) then cols[b]! == x else cols[b]! != x)) &&
        bimodExtAux M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f (cols.push x)

def bimodHasExt (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat)
    (cu1 cv1 cu2 cv2 : Col4) : Bool :=
  bimodExtAux M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 M.mLocal #[]

theorem getD_eq_getElem! (cols : Array Nat) (i : Nat) (hi : i < cols.size) :
    cols.getD i 4 = cols[i]! := by
  simp [Array.getD, hi]

theorem mem_0123_lt {x : Nat} (hx : x ∈ ([0, 1, 2, 3] : List Nat)) : x < 4 := by
  simp at hx; omega

theorem lt4_mem_0123 {x : Nat} (hx : x < 4) : x ∈ ([0, 1, 2, 3] : List Nat) := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;> simp

private theorem cond_eq_true {c : Bool} {u v : Nat} (h : c = true) (e : u = v) :
    (if c = true then u == v else u != v) = true := by
  subst h; simp [e]

private theorem cond_ne_true {c : Bool} {u v : Nat} (h : c = false) (e : u ≠ v) :
    (if c = true then u == v else u != v) = true := by
  subst h; simp [e]

private theorem of_cond_true {c : Bool} {u v : Nat}
    (h : (if c = true then u == v else u != v) = true) :
    (c = true → u = v) ∧ (c = false → u ≠ v) := by
  cases c <;> simp at h ⊢ <;> exact h

theorem capExtAux_sound (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cu cv : Col4)
    (hpu : C.poleU < C.mLocal) (hpv : C.poleV < C.mLocal) :
    ∀ f (cols : Array Nat),
      cols.size + f = C.mLocal →
      (∀ i, i < cols.size → cols[i]! < 4) →
      capExtAux C eqR eqI arcCode cu cv f cols = true →
      ∃ out : Array Nat,
        out.size = C.mLocal ∧
        (∀ i, i < cols.size → out[i]! = cols[i]!) ∧
        (∀ i, i < C.mLocal → out[i]! < 4) ∧
        out[C.poleU]! = cu.val ∧ out[C.poleV]! = cv.val ∧
        (∀ a, cols.size ≤ a → a < C.mLocal →
          (∀ t ∈ C.ringAdj[a]!,
            (eqR.contains (t, a) = true → col arcCode t = out[a]!) ∧
            (eqR.contains (t, a) = false → col arcCode t ≠ out[a]!)) ∧
          (∀ b ∈ C.intAdj[a]!, b < a →
            ((eqI.contains (b, a) || eqI.contains (a, b)) = true → out[b]! = out[a]!) ∧
            ((eqI.contains (b, a) || eqI.contains (a, b)) = false → out[b]! ≠ out[a]!))) := by
  intro f
  induction f with
  | zero =>
      intro cols hsz hlt h
      have hcsz : cols.size = C.mLocal := by omega
      unfold capExtAux at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [getD_eq_getElem! cols C.poleU (by omega), getD_eq_getElem! cols C.poleV (by omega)] at h
      exact ⟨cols, hcsz, fun _ _ => rfl, fun i hi => hlt i (by omega), h.1, h.2, fun a h1 h2 => by omega⟩
  | succ f ih =>
      intro cols hsz hlt h
      unfold capExtAux at h
      rw [List.any_eq_true] at h
      obtain ⟨x, hx_mem, hrest⟩ := h
      rw [List.mem_filter] at hx_mem
      have hx_lt : x < 4 := mem_0123_lt hx_mem.1
      simp only [Bool.and_eq_true, Array.all_eq_true] at hrest
      rcases hrest with ⟨⟨hring, hint⟩, hext⟩
      have hlt' : ∀ i, i < (cols.push x).size → (cols.push x)[i]! < 4 := by
        intro i hi; simp only [Array.size_push] at hi
        by_cases hc : i < cols.size
        · rw [push_get_lt _ _ _ hc]; exact hlt i hc
        · rw [show i = cols.size by omega, push_get_eq]; exact hx_lt
      obtain ⟨out, hosz, hpre, holo, hpu_eq, hpv_eq, hok⟩ :=
        ih (cols.push x) (by simp; omega) hlt' hext
      simp only [Array.size_push] at hpre hok
      refine ⟨out, hosz, fun i hi => by rw [hpre i (by omega), push_get_lt _ _ _ hi], holo, hpu_eq, hpv_eq, ?_⟩
      intro a h1 h2
      by_cases ha : a = cols.size
      · subst ha
        have hxa : out[cols.size]! = x := by rw [hpre _ (by omega), push_get_eq]
        refine ⟨?_, ?_⟩
        · intro t ht
          obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 ht
          have hrt := hring idx hidx; rw [hxa]
          exact of_cond_true hrt
        · intro b hb hbl
          obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 hb
          have hit := hint idx hidx
          rw [hxa, hpre _ (by omega), push_get_lt _ _ _ hbl]
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hit
          rcases hit with hge | hit
          · omega
          · simp only [← Bool.or_eq_true] at hit; exact of_cond_true hit
      · exact hok a (by omega) h2

theorem capHasExt_sound (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) (cu cv : Col4)
    (hpu : C.poleU < C.mLocal) (hpv : C.poleV < C.mLocal)
    (h : capHasExt C eqR eqI arcCode cu cv = true) :
    ∃ cols : Nat → Col4, cols C.poleU = cu ∧ cols C.poleV = cv ∧ CapValidCol C eqR eqI arcCode cols := by
  obtain ⟨out, _, _, holo, hpu_eq, hpv_eq, hok⟩ :=
    capExtAux_sound C eqR eqI arcCode cu cv hpu hpv C.mLocal #[] (by simp) (by simp) h
  let cols : Nat → Col4 := fun i => if hi : i < C.mLocal then ⟨out[i]!, holo i hi⟩ else 0
  have hcol_lt : ∀ i (hi : i < C.mLocal), (cols i).val = out[i]! := fun i hi => by simp [cols, hi]
  refine ⟨cols, Fin.ext (by rw [hcol_lt _ hpu, hpu_eq]), Fin.ext (by rw [hcol_lt _ hpv, hpv_eq]), ?_, ?_⟩
  · intro a ha t ht
    have hr := (hok a (Nat.zero_le _) ha).1 t ht
    exact ⟨fun hc => Fin.ext (by show col arcCode t = (cols a).val; rw [hcol_lt a ha]; exact hr.1 hc),
           fun hc he => hr.2 hc (by have := congrArg Fin.val he; simpa [hcol_lt a ha, colFin] using this)⟩
  · intro a ha b hb hba
    have hi := (hok a (Nat.zero_le _) ha).2 b hb hba
    have hb_lt : b < C.mLocal := by omega
    exact ⟨fun hc => Fin.ext (by rw [hcol_lt b hb_lt, hcol_lt a ha]; exact hi.1 hc),
           fun hc he => hi.2 hc (by have := congrArg Fin.val he; rwa [hcol_lt b hb_lt, hcol_lt a ha] at this)⟩

theorem capExtAux_complete (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat)
    (cols : Nat → Col4) (hV : CapValidCol C eqR eqI arcCode cols)
    (hpu : C.poleU < C.mLocal) (hpv : C.poleV < C.mLocal) :
    ∀ f (arr : Array Nat),
      arr.size + f = C.mLocal →
      (∀ i, i < arr.size → arr[i]! = (cols i).val) →
      capExtAux C eqR eqI arcCode (cols C.poleU) (cols C.poleV) f arr = true := by
  intro f
  induction f with
  | zero =>
      intro arr hsz harr
      unfold capExtAux
      rw [getD_eq_getElem! arr C.poleU (by omega), getD_eq_getElem! arr C.poleV (by omega),
          harr C.poleU (by omega), harr C.poleV (by omega)]
      simp
  | succ f ih =>
      intro arr hsz harr
      have ha : arr.size < C.mLocal := by omega
      have hpush : capExtAux C eqR eqI arcCode (cols C.poleU) (cols C.poleV) f (arr.push (cols arr.size).val) = true := by
        apply ih _ (by simp; omega)
        intro i hi; simp only [Array.size_push] at hi
        by_cases hc : i < arr.size
        · rw [push_get_lt _ _ _ hc]; exact harr i hc
        · rw [show i = arr.size by omega, push_get_eq]
      unfold capExtAux
      rw [List.any_eq_true]
      refine ⟨(cols arr.size).val, ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨lt4_mem_0123 (cols arr.size).isLt, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
        refine ⟨?_, ?_⟩
        · by_cases h : arr.size = C.poleU
          · right; rw [h]
          · left; exact h
        · by_cases h : arr.size = C.poleV
          · right; rw [h]
          · left; exact h
      · simp only [Bool.and_eq_true, Array.all_eq_true]
        refine ⟨⟨?_, ?_⟩, hpush⟩
        · intro idx hidx
          have ht := hV.1 arr.size ha _ (Array.getElem_mem hidx)
          rcases Bool.eq_false_or_eq_true (eqR.contains ((C.ringAdj[arr.size]!)[idx], arr.size)) with hc | hc
          · exact cond_eq_true hc (congrArg Fin.val (ht.1 hc))
          · exact cond_ne_true hc (fun he => ht.2 hc (Fin.ext he))
        · intro idx hidx
          rw [Bool.or_eq_true]
          by_cases hbl : (C.intAdj[arr.size]!)[idx] < arr.size
          · right
            have hi := hV.2 arr.size ha _ (Array.getElem_mem hidx) hbl
            rw [harr _ hbl]
            rcases Bool.eq_false_or_eq_true
              (eqI.contains ((C.intAdj[arr.size]!)[idx], arr.size) ||
               eqI.contains (arr.size, (C.intAdj[arr.size]!)[idx])) with hc | hc
            · exact cond_eq_true hc (congrArg Fin.val (hi.1 hc))
            · exact cond_ne_true hc (fun he => hi.2 hc (Fin.ext he))
          · left; exact decide_eq_true (by omega)

theorem capHasExt_complete (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode : Nat)
    (cols : Nat → Col4) (hV : CapValidCol C eqR eqI arcCode cols)
    (hpu : C.poleU < C.mLocal) (hpv : C.poleV < C.mLocal) :
    capHasExt C eqR eqI arcCode (cols C.poleU) (cols C.poleV) = true :=
  capExtAux_complete C eqR eqI arcCode cols hV hpu hpv C.mLocal #[] (by simp) (by simp)

theorem bimodExtAux_sound (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) (cu1 cv1 cu2 cv2 : Col4)
    (hu1 : M.lu1 < M.mLocal) (hv1 : M.lv1 < M.mLocal)
    (hu2 : M.lu2 < M.mLocal) (hv2 : M.lv2 < M.mLocal) :
    ∀ f (cols : Array Nat),
      cols.size + f = M.mLocal →
      (∀ i, i < cols.size → cols[i]! < 4) →
      bimodExtAux M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 f cols = true →
      ∃ out : Array Nat,
        out.size = M.mLocal ∧
        (∀ i, i < cols.size → out[i]! = cols[i]!) ∧
        (∀ i, i < M.mLocal → out[i]! < 4) ∧
        out[M.lu1]! = cu1.val ∧ out[M.lv1]! = cv1.val ∧
        out[M.lu2]! = cu2.val ∧ out[M.lv2]! = cv2.val ∧
        (∀ a, cols.size ≤ a → a < M.mLocal →
          (∀ t ∈ M.topAdj[a]!,
            (eqT.contains (t, a) = true → col topCode t = out[a]!) ∧
            (eqT.contains (t, a) = false → col topCode t ≠ out[a]!)) ∧
          (∀ t ∈ M.botAdj[a]!,
            (eqB.contains (t, a) = true → col botCode t = out[a]!) ∧
            (eqB.contains (t, a) = false → col botCode t ≠ out[a]!)) ∧
          (∀ b ∈ M.intAdj[a]!, b < a →
            ((eqI.contains (b, a) || eqI.contains (a, b)) = true → out[b]! = out[a]!) ∧
            ((eqI.contains (b, a) || eqI.contains (a, b)) = false → out[b]! ≠ out[a]!))) := by
  intro f
  induction f with
  | zero =>
      intro cols hsz hlt h
      have hcsz : cols.size = M.mLocal := by omega
      unfold bimodExtAux at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [getD_eq_getElem! cols M.lu1 (by omega), getD_eq_getElem! cols M.lv1 (by omega),
          getD_eq_getElem! cols M.lu2 (by omega), getD_eq_getElem! cols M.lv2 (by omega)] at h
      rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨cols, hcsz, fun _ _ => rfl, fun i hi => hlt i (by omega), h1, h2, h3, h4, fun a h1' h2' => by omega⟩
  | succ f ih =>
      intro cols hsz hlt h
      unfold bimodExtAux at h
      rw [List.any_eq_true] at h
      obtain ⟨x, hx_mem, hrest⟩ := h
      rw [List.mem_filter] at hx_mem
      have hx_lt : x < 4 := mem_0123_lt hx_mem.1
      simp only [Bool.and_eq_true, Array.all_eq_true] at hrest
      rcases hrest with ⟨⟨⟨htop, hbot⟩, hint⟩, hext⟩
      have hlt' : ∀ i, i < (cols.push x).size → (cols.push x)[i]! < 4 := by
        intro i hi; simp only [Array.size_push] at hi
        by_cases hc : i < cols.size
        · rw [push_get_lt _ _ _ hc]; exact hlt i hc
        · rw [show i = cols.size by omega, push_get_eq]; exact hx_lt
      obtain ⟨out, hosz, hpre, holo, e1, e2, e3, e4, hok⟩ :=
        ih (cols.push x) (by simp; omega) hlt' hext
      simp only [Array.size_push] at hpre hok
      refine ⟨out, hosz, fun i hi => by rw [hpre i (by omega), push_get_lt _ _ _ hi], holo, e1, e2, e3, e4, ?_⟩
      intro a h1 h2
      by_cases ha : a = cols.size
      · subst ha
        have hxa : out[cols.size]! = x := by rw [hpre _ (by omega), push_get_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 ht
          have hrt := htop idx hidx; rw [hxa]
          exact of_cond_true hrt
        · intro t ht
          obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 ht
          have hrb := hbot idx hidx; rw [hxa]
          exact of_cond_true hrb
        · intro b hb hbl
          obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 hb
          have hit := hint idx hidx
          rw [hxa, hpre _ (by omega), push_get_lt _ _ _ hbl]
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hit
          rcases hit with hge | hit
          · omega
          · simp only [← Bool.or_eq_true] at hit; exact of_cond_true hit
      · exact hok a (by omega) h2

theorem bimodHasExt_sound (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) (cu1 cv1 cu2 cv2 : Col4)
    (hu1 : M.lu1 < M.mLocal) (hv1 : M.lv1 < M.mLocal)
    (hu2 : M.lu2 < M.mLocal) (hv2 : M.lv2 < M.mLocal)
    (h : bimodHasExt M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 = true) :
    ∃ cols : Nat → Col4,
      cols M.lu1 = cu1 ∧ cols M.lv1 = cv1 ∧ cols M.lu2 = cu2 ∧ cols M.lv2 = cv2 ∧
      BimodValidCol M eqT eqB eqI topCode botCode cols := by
  obtain ⟨out, _, _, holo, e1, e2, e3, e4, hok⟩ :=
    bimodExtAux_sound M eqT eqB eqI topCode botCode cu1 cv1 cu2 cv2 hu1 hv1 hu2 hv2 M.mLocal #[]
      (by simp) (by simp) h
  let cols : Nat → Col4 := fun i => if hi : i < M.mLocal then ⟨out[i]!, holo i hi⟩ else 0
  have hcol_lt : ∀ i (hi : i < M.mLocal), (cols i).val = out[i]! := fun i hi => by simp [cols, hi]
  refine ⟨cols,
    Fin.ext (by rw [hcol_lt _ hu1, e1]),
    Fin.ext (by rw [hcol_lt _ hv1, e2]),
    Fin.ext (by rw [hcol_lt _ hu2, e3]),
    Fin.ext (by rw [hcol_lt _ hv2, e4]), ?_, ?_, ?_⟩
  · intro a ha t ht
    have hr := (hok a (Nat.zero_le _) ha).1 t ht
    exact ⟨fun hc => Fin.ext (by show col topCode t = (cols a).val; rw [hcol_lt a ha]; exact hr.1 hc),
           fun hc he => hr.2 hc (by have := congrArg Fin.val he; simpa [hcol_lt a ha, colFin] using this)⟩
  · intro a ha t ht
    have hr := (hok a (Nat.zero_le _) ha).2.1 t ht
    exact ⟨fun hc => Fin.ext (by show col botCode t = (cols a).val; rw [hcol_lt a ha]; exact hr.1 hc),
           fun hc he => hr.2 hc (by have := congrArg Fin.val he; simpa [hcol_lt a ha, colFin] using this)⟩
  · intro a ha b hb hba
    have hi := (hok a (Nat.zero_le _) ha).2.2 b hb hba
    have hb_lt : b < M.mLocal := by omega
    exact ⟨fun hc => Fin.ext (by rw [hcol_lt b hb_lt, hcol_lt a ha]; exact hi.1 hc),
           fun hc he => hi.2 hc (by have := congrArg Fin.val he; rwa [hcol_lt b hb_lt, hcol_lt a ha] at this)⟩

theorem bimodExtAux_complete (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) (cols : Nat → Col4)
    (hV : BimodValidCol M eqT eqB eqI topCode botCode cols)
    (hu1 : M.lu1 < M.mLocal) (hv1 : M.lv1 < M.mLocal)
    (hu2 : M.lu2 < M.mLocal) (hv2 : M.lv2 < M.mLocal) :
    ∀ f (arr : Array Nat),
      arr.size + f = M.mLocal →
      (∀ i, i < arr.size → arr[i]! = (cols i).val) →
      bimodExtAux M eqT eqB eqI topCode botCode
        (cols M.lu1) (cols M.lv1) (cols M.lu2) (cols M.lv2) f arr = true := by
  intro f
  induction f with
  | zero =>
      intro arr hsz harr
      unfold bimodExtAux
      rw [getD_eq_getElem! arr M.lu1 (by omega), getD_eq_getElem! arr M.lv1 (by omega),
          getD_eq_getElem! arr M.lu2 (by omega), getD_eq_getElem! arr M.lv2 (by omega),
          harr M.lu1 (by omega), harr M.lv1 (by omega), harr M.lu2 (by omega), harr M.lv2 (by omega)]
      simp
  | succ f ih =>
      intro arr hsz harr
      have ha : arr.size < M.mLocal := by omega
      have hpush : bimodExtAux M eqT eqB eqI topCode botCode
          (cols M.lu1) (cols M.lv1) (cols M.lu2) (cols M.lv2) f (arr.push (cols arr.size).val) = true := by
        apply ih _ (by simp; omega)
        intro i hi; simp only [Array.size_push] at hi
        by_cases hc : i < arr.size
        · rw [push_get_lt _ _ _ hc]; exact harr i hc
        · rw [show i = arr.size by omega, push_get_eq]
      unfold bimodExtAux
      rw [List.any_eq_true]
      refine ⟨(cols arr.size).val, ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨lt4_mem_0123 (cols arr.size).isLt, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · by_cases h : arr.size = M.lu1 <;> [right; left] <;> [rw [h]; exact h]
        · by_cases h : arr.size = M.lv1 <;> [right; left] <;> [rw [h]; exact h]
        · by_cases h : arr.size = M.lu2 <;> [right; left] <;> [rw [h]; exact h]
        · by_cases h : arr.size = M.lv2 <;> [right; left] <;> [rw [h]; exact h]
      · simp only [Bool.and_eq_true, Array.all_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hpush⟩
        · intro idx hidx
          have ht := hV.1 arr.size ha _ (Array.getElem_mem hidx)
          rcases Bool.eq_false_or_eq_true (eqT.contains ((M.topAdj[arr.size]!)[idx], arr.size)) with hc | hc
          · exact cond_eq_true hc (congrArg Fin.val (ht.1 hc))
          · exact cond_ne_true hc (fun he => ht.2 hc (Fin.ext he))
        · intro idx hidx
          have hb := hV.2.1 arr.size ha _ (Array.getElem_mem hidx)
          rcases Bool.eq_false_or_eq_true (eqB.contains ((M.botAdj[arr.size]!)[idx], arr.size)) with hc | hc
          · exact cond_eq_true hc (congrArg Fin.val (hb.1 hc))
          · exact cond_ne_true hc (fun he => hb.2 hc (Fin.ext he))
        · intro idx hidx
          rw [Bool.or_eq_true]
          by_cases hbl : (M.intAdj[arr.size]!)[idx] < arr.size
          · right
            have hi := hV.2.2 arr.size ha _ (Array.getElem_mem hidx) hbl
            rw [harr _ hbl]
            rcases Bool.eq_false_or_eq_true
              (eqI.contains ((M.intAdj[arr.size]!)[idx], arr.size) ||
               eqI.contains (arr.size, (M.intAdj[arr.size]!)[idx])) with hc | hc
            · exact cond_eq_true hc (congrArg Fin.val (hi.1 hc))
            · exact cond_ne_true hc (fun he => hi.2 hc (Fin.ext he))
          · left; exact decide_eq_true (by omega)

theorem bimodHasExt_complete (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) (cols : Nat → Col4)
    (hV : BimodValidCol M eqT eqB eqI topCode botCode cols)
    (hu1 : M.lu1 < M.mLocal) (hv1 : M.lv1 < M.mLocal)
    (hu2 : M.lu2 < M.mLocal) (hv2 : M.lv2 < M.mLocal) :
    bimodHasExt M eqT eqB eqI topCode botCode
      (cols M.lu1) (cols M.lv1) (cols M.lu2) (cols M.lv2) = true :=
  bimodExtAux_complete M eqT eqB eqI topCode botCode cols hV hu1 hv1 hu2 hv2 M.mLocal #[] (by simp) (by simp)

/-! ## 6. `S₄` & `τ` Equivariance + One-Time Canonical Table Verification -/

theorem getElem!_map {α β : Type} [Inhabited α] [Inhabited β] (arr : Array α) (f : α → β)
    (a : Nat) (ha : a < arr.size) : (arr.map f)[a]! = f (arr[a]!) := by
  have ha' : a < (arr.map f).size := by simpa [Array.size_map] using ha
  rw [getElem!_pos (arr.map f) a ha', getElem!_pos arr a ha, Array.getElem_map]

theorem capValidCol_unperm (C : CapAtomSpec) (arcCode wCan : Nat) (p : Perm4)
    (hp : p.isBij = true)
    (hr : ∀ a, a < C.mLocal → ∀ t ∈ C.ringAdj[a]!, t < C.nRing)
    (hcan : ∀ t, t < C.nRing → col wCan t = (p.app (colFin arcCode t)).val)
    {colsCan : Nat → Col4} (hV : CapValidCol C [] [] wCan colsCan) :
    CapValidCol C [] [] arcCode (fun a => p.inv.app (colsCan a)) := by
  refine ⟨?_, ?_⟩
  · intro a ha t ht
    have ht_lt := hr a ha t ht
    have hw := (hV.1 a ha t ht).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
    have := congrArg p.app he
    rw [Perm4.app_inv p hp] at this
    exact Fin.ext (by show col wCan t = (colsCan a).val; rw [hcan t ht_lt, ← this])
  · intro a ha b hb hba
    have hi := (hV.2 a ha b hb hba).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hi ?_⟩
    exact Perm4.app_inj p.inv (Perm4.inv_isBij p hp) he

theorem capValidCol_perm (C : CapAtomSpec) (eqR eqI : List (Nat × Nat)) (arcCode wCan : Nat) (p : Perm4)
    (hp : p.isBij = true)
    (hr : ∀ a, a < C.mLocal → ∀ t ∈ C.ringAdj[a]!, t < C.nRing)
    (hcan : ∀ t, t < C.nRing → col wCan t = (p.app (colFin arcCode t)).val)
    {cols : Nat → Col4} (hV : CapValidCol C eqR eqI arcCode cols) :
    CapValidCol C eqR eqI wCan (fun a => p.app (cols a)) := by
  refine ⟨?_, ?_⟩
  · intro a ha t ht
    have ht_lt := hr a ha t ht
    have hr' := hV.1 a ha t ht
    have hcf : colFin wCan t = p.app (colFin arcCode t) := Fin.ext (hcan t ht_lt)
    rw [hcf]
    exact ⟨fun hc => congrArg p.app (hr'.1 hc),
           fun hc he => hr'.2 hc (Perm4.app_inj p hp he)⟩
  · intro a ha b hb hba
    have hi' := hV.2 a ha b hb hba
    exact ⟨fun hc => congrArg p.app (hi'.1 hc),
           fun hc he => hi'.2 hc (Perm4.app_inj p hp he)⟩

theorem capValidCol_mirror (C : CapAtomSpec) (arcCode : Nat)
    (hsz : C.mLocal ≤ C.ringAdj.size)
    (hr : ∀ a, a < C.mLocal → ∀ t ∈ C.ringAdj[a]!, t < C.nRing)
    {cols : Nat → Col4} (hV : CapValidCol C [] [] (revCode C.nRing arcCode) cols) :
    CapValidCol (C.orient true) [] [] arcCode cols := by
  simp only [CapAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, hV.2⟩
  intro a ha t' ht'
  dsimp only at ha
  rw [getElem!_map C.ringAdj _ a (by omega)] at ht'
  obtain ⟨t, ht_mem, rfl⟩ := Array.mem_map.1 ht'
  have ht_lt := hr a ha t ht_mem
  have hw := (hV.1 a ha t ht_mem).2 rfl
  refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
  apply Fin.ext
  show col (revCode C.nRing arcCode) t = (cols a).val
  rw [col_revCode C.nRing arcCode t ht_lt]
  exact congrArg Fin.val he

theorem capValidCol_unmirror (C : CapAtomSpec) (arcCode : Nat)
    (hsz : C.mLocal ≤ C.ringAdj.size)
    (hr : ∀ a, a < C.mLocal → ∀ t ∈ C.ringAdj[a]!, t < C.nRing)
    {cols : Nat → Col4} (hV : CapValidCol (C.orient true) [] [] arcCode cols) :
    CapValidCol C [] [] (revCode C.nRing arcCode) cols := by
  refine ⟨?_, hV.2⟩
  intro a ha t ht
  have ht_lt := hr a ha t ht
  have ht_map : C.nRing - 1 - t ∈ (C.orient true).ringAdj[a]! := by
    simp only [CapAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [getElem!_map C.ringAdj _ a (by omega)]
    exact Array.mem_map.2 ⟨t, ht, rfl⟩
  have hw := (hV.1 a ha _ ht_map).2 rfl
  refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
  apply Fin.ext
  show col arcCode (C.nRing - 1 - t) = (cols a).val
  rw [← col_revCode C.nRing arcCode t ht_lt]
  exact congrArg Fin.val he

theorem bimodValidCol_unperm (M : BimodAtomSpec) (topCode botCode wCan : Nat) (p : Perm4)
    (hp : p.isBij = true)
    (htr : ∀ a, a < M.mLocal → ∀ t ∈ M.topAdj[a]!, t < M.nTop)
    (hbr : ∀ a, a < M.mLocal → ∀ t ∈ M.botAdj[a]!, t < M.nBot)
    (hcan : ∀ s, s < M.nTop + M.nBot →
      col wCan s = (p.app (colFin (pairArcCode M.nTop M.nBot topCode botCode) s)).val)
    {colsCan : Nat → Col4}
    (hV : BimodValidCol M [] [] [] wCan (code (fun s => col wCan (M.nTop + s)) M.nBot) colsCan) :
    BimodValidCol M [] [] [] topCode botCode (fun a => p.inv.app (colsCan a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha t ht
    have ht_lt := htr a ha t ht
    have hw := (hV.1 a ha t ht).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
    have := congrArg p.app he
    rw [Perm4.app_inv p hp] at this
    apply Fin.ext; show col wCan t = (colsCan a).val
    rw [hcan t (by omega)]
    have hpt : colFin (pairArcCode M.nTop M.nBot topCode botCode) t = colFin topCode t :=
      Fin.ext (col_pairArcCode_top M.nTop M.nBot topCode botCode t ht_lt)
    rw [hpt, this]
  · intro a ha t ht
    have ht_lt := hbr a ha t ht
    have hw := (hV.2.1 a ha t ht).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
    have := congrArg p.app he
    rw [Perm4.app_inv p hp] at this
    apply Fin.ext; show col (code (fun s => col wCan (M.nTop + s)) M.nBot) t = (colsCan a).val
    rw [col_code _ (fun s => S1.col_lt _ _) M.nBot t ht_lt, hcan (M.nTop + t) (by omega)]
    have hpb : colFin (pairArcCode M.nTop M.nBot topCode botCode) (M.nTop + t) = colFin botCode t :=
      Fin.ext (col_pairArcCode_bot M.nTop M.nBot topCode botCode t ht_lt)
    rw [hpb, this]
  · intro a ha b hb hba
    have hi := (hV.2.2 a ha b hb hba).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hi ?_⟩
    exact Perm4.app_inj p.inv (Perm4.inv_isBij p hp) he

theorem bimodValidCol_perm (M : BimodAtomSpec) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode wCan : Nat) (p : Perm4) (hp : p.isBij = true)
    (htr : ∀ a, a < M.mLocal → ∀ t ∈ M.topAdj[a]!, t < M.nTop)
    (hbr : ∀ a, a < M.mLocal → ∀ t ∈ M.botAdj[a]!, t < M.nBot)
    (hcan : ∀ s, s < M.nTop + M.nBot →
      col wCan s = (p.app (colFin (pairArcCode M.nTop M.nBot topCode botCode) s)).val)
    {cols : Nat → Col4} (hV : BimodValidCol M eqT eqB eqI topCode botCode cols) :
    BimodValidCol M eqT eqB eqI wCan (code (fun s => col wCan (M.nTop + s)) M.nBot) (fun a => p.app (cols a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha t ht
    have ht_lt := htr a ha t ht
    have hr := hV.1 a ha t ht
    have hcf : colFin wCan t = p.app (colFin topCode t) := by
      apply Fin.ext; show col wCan t = _
      rw [hcan t (by omega)]; congr 2
      exact Fin.ext (col_pairArcCode_top M.nTop M.nBot topCode botCode t ht_lt)
    rw [hcf]
    exact ⟨fun hc => congrArg p.app (hr.1 hc), fun hc he => hr.2 hc (Perm4.app_inj p hp he)⟩
  · intro a ha t ht
    have ht_lt := hbr a ha t ht
    have hr := hV.2.1 a ha t ht
    have hcf : colFin (code (fun s => col wCan (M.nTop + s)) M.nBot) t = p.app (colFin botCode t) := by
      apply Fin.ext; show col (code (fun s => col wCan (M.nTop + s)) M.nBot) t = _
      rw [col_code _ (fun s => S1.col_lt _ _) M.nBot t ht_lt, hcan (M.nTop + t) (by omega)]; congr 2
      exact Fin.ext (col_pairArcCode_bot M.nTop M.nBot topCode botCode t ht_lt)
    rw [hcf]
    exact ⟨fun hc => congrArg p.app (hr.1 hc), fun hc he => hr.2 hc (Perm4.app_inj p hp he)⟩
  · intro a ha b hb hba
    have hi := hV.2.2 a ha b hb hba
    exact ⟨fun hc => congrArg p.app (hi.1 hc), fun hc he => hi.2 hc (Perm4.app_inj p hp he)⟩

theorem bimodValidCol_mirror (M : BimodAtomSpec) (topCode botCode : Nat)
    (htsz : M.mLocal ≤ M.topAdj.size) (hbsz : M.mLocal ≤ M.botAdj.size)
    (htr : ∀ a, a < M.mLocal → ∀ t ∈ M.topAdj[a]!, t < M.nTop)
    (hbr : ∀ a, a < M.mLocal → ∀ t ∈ M.botAdj[a]!, t < M.nBot)
    {cols : Nat → Col4}
    (hV : BimodValidCol M [] [] [] (revCode M.nTop botCode) (revCode M.nBot topCode) cols) :
    BimodValidCol (M.orient true) [] [] [] topCode botCode cols := by
  simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, hV.2.2⟩
  · intro a ha t' ht'
    dsimp only at ha
    rw [getElem!_map M.botAdj _ a (by omega)] at ht'
    obtain ⟨t, ht_mem, rfl⟩ := Array.mem_map.1 ht'
    have ht_lt := hbr a ha t ht_mem
    have hw := (hV.2.1 a ha t ht_mem).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
    apply Fin.ext; show col (revCode M.nBot topCode) t = (cols a).val
    rw [col_revCode M.nBot topCode t ht_lt]; exact congrArg Fin.val he
  · intro a ha t' ht'
    dsimp only at ha
    rw [getElem!_map M.topAdj _ a (by omega)] at ht'
    obtain ⟨t, ht_mem, rfl⟩ := Array.mem_map.1 ht'
    have ht_lt := htr a ha t ht_mem
    have hw := (hV.1 a ha t ht_mem).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
    apply Fin.ext; show col (revCode M.nTop botCode) t = (cols a).val
    rw [col_revCode M.nTop botCode t ht_lt]; exact congrArg Fin.val he

theorem bimodValidCol_unmirror (M : BimodAtomSpec) (topCode botCode : Nat)
    (htsz : M.mLocal ≤ M.topAdj.size) (hbsz : M.mLocal ≤ M.botAdj.size)
    (htr : ∀ a, a < M.mLocal → ∀ t ∈ M.topAdj[a]!, t < M.nTop)
    (hbr : ∀ a, a < M.mLocal → ∀ t ∈ M.botAdj[a]!, t < M.nBot)
    {cols : Nat → Col4}
    (hV : BimodValidCol (M.orient true) [] [] [] topCode botCode cols) :
    BimodValidCol M [] [] [] (revCode M.nTop botCode) (revCode M.nBot topCode) cols := by
  refine ⟨?_, ?_, hV.2.2⟩
  · intro a ha t ht
    have ht_lt := htr a ha t ht
    have ht_map : M.nTop - 1 - t ∈ (M.orient true).botAdj[a]! := by
      simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [getElem!_map M.topAdj _ a (by omega)]; exact Array.mem_map.2 ⟨t, ht, rfl⟩
    have hw := (hV.2.1 a ha _ ht_map).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
    apply Fin.ext; show col botCode (M.nTop - 1 - t) = (cols a).val
    rw [← col_revCode M.nTop botCode t ht_lt]; exact congrArg Fin.val he
  · intro a ha t ht
    have ht_lt := hbr a ha t ht
    have ht_map : M.nBot - 1 - t ∈ (M.orient true).topAdj[a]! := by
      simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [getElem!_map M.botAdj _ a (by omega)]; exact Array.mem_map.2 ⟨t, ht, rfl⟩
    have hw := (hV.1 a ha _ ht_map).2 rfl
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ he => hw ?_⟩
    apply Fin.ext; show col topCode (M.nBot - 1 - t) = (cols a).val
    rw [← col_revCode M.nBot topCode t ht_lt]; exact congrArg Fin.val he

/-! ## 7. Canonical Table Lookup (`lookupCapOp`, `lookupBimodOp`) & Soundness / Completeness -/

@[inline] def lookupCapRaw (C : CapAtomSpec) (arcCode : Nat) : PoleMask :=
  let (wCan, p) := canonPermCode C.nRing arcCode
  match bsearch C.canonTable wCan with
  | some (_, mNat) => unpermPole p (maskOfNat16 mNat)
  | none => zeroPoleMask

@[inline] def lookupCapOp (C : CapAtomSpec) (tau : Bool) (arcCode : Nat) : PoleMask :=
  if !tau then lookupCapRaw C arcCode
  else tauPole (lookupCapRaw C (revCode C.nRing arcCode))

@[inline] def lookupBimodRaw (M : BimodAtomSpec) (topCode botCode : Nat) : PoleTrans :=
  let pairCode := pairArcCode M.nTop M.nBot topCode botCode
  let (wCan, p) := canonPermCode (M.nTop + M.nBot) pairCode
  match bsearch M.canonTable wCan with
  | some (_, arrNat) => unpermTrans p (transOfArr16 arrNat)
  | none => zeroPoleTrans

@[inline] def lookupBimodOp (M : BimodAtomSpec) (tau : Bool) (topCode botCode : Nat) : PoleTrans :=
  if !tau then lookupBimodRaw M topCode botCode
  else tauTrans (lookupBimodRaw M (revCode M.nTop botCode) (revCode M.nBot topCode))

/--Note: canonical tables only need completeness on proper boundary arcs, OR we check all
canonical arcs whose adjacent ring colors differ (`isProperArc` / `isProperPairArc`)!
Wait: checking ALL `allCanonArcs` works too whenever improper arcs have 0 stored entries OR
we check completeness on proper arcs! Wait: in our stored 72 tables, ONLY proper ring arcs
were stored (`15,557` entries), while improper ring arcs (`c_s == c_{s+1}`) were omitted!
Checking completeness on `isProperOpenArc` (`col w s != col w (s+1)`) matches the exact `15,557`
table entries AND holds on every proper ring coloring `c ∘ ρ`!
Wait: what if on a `C`-word, `eqR` touches an untouched slot? An untouched slot has `eqR_slot = []`,
and in `CGlue` (`ConfigOccW.colorable_of_cReducible18`), `c` is `ProperOff G.graph O.hole c`, so
EVERY ring edge `(ρ s, ρ (s+1))` of `cf` IS PROPER (`c (ρ s) ≠ c (ρ (s+1))`) EVEN AFTER CONTRACTING `X`
(because `NoClassChord` / `admissibleX` forbids contracting any ring edge `(ρ s, ρ (s+1))`!)!! -/
def isProperOpenArc (n w : Nat) : Bool :=
  (List.range (n - 1)).all fun s => col w s != col w (s + 1)

theorem isProperOpenArc_of_proper (n w : Nat)
    (h : ∀ s, s + 1 < n → col w s ≠ col w (s + 1)) : isProperOpenArc n w = true := by
  simp only [isProperOpenArc, List.all_eq_true, List.mem_range, bne_iff_ne]
  intro s hs; exact h s (by omega)

theorem isProperOpenArc_perm (n w wCan : Nat) (p : Perm4) (hp : p.isBij = true)
    (hcan : ∀ s, s < n → col wCan s = (p.app (colFin w s)).val)
    (hprop : isProperOpenArc n w = true) : isProperOpenArc n wCan = true := by
  simp only [isProperOpenArc, List.all_eq_true, List.mem_range, bne_iff_ne] at hprop ⊢
  intro s hs
  rw [hcan s (by omega), hcan (s + 1) (by omega)]
  intro he
  have hfe : p.app (colFin w s) = p.app (colFin w (s + 1)) := Fin.ext he
  have hc := Perm4.app_inj p hp hfe
  exact hprop s hs (congrArg Fin.val hc)

theorem isProperOpenArc_rev (n w : Nat) (hprop : isProperOpenArc n w = true) :
    isProperOpenArc n (revCode n w) = true := by
  simp only [isProperOpenArc, List.all_eq_true, List.mem_range, bne_iff_ne] at hprop ⊢
  intro s hs
  rw [col_revCode n w s (by omega), col_revCode n w (s + 1) (by omega)]
  have idx_lt : n - 1 - (s + 1) < n - 1 := by omega
  have idx_succ : n - 1 - (s + 1) + 1 = n - 1 - s := by omega
  have h := hprop (n - 1 - (s + 1)) idx_lt
  rw [idx_succ] at h
  exact Ne.symm h

def isProperBimodPair (nTop nBot w : Nat) : Bool :=
  (List.range (nTop - 1)).all (fun s => col w s != col w (s + 1)) &&
  (List.range (nBot - 1)).all (fun s => col w (nTop + s) != col w (nTop + s + 1))

theorem isProperBimodPair_perm (nTop nBot topCode botCode wCan : Nat) (p : Perm4) (hp : p.isBij = true)
    (hcan : ∀ s, s < nTop + nBot → col wCan s = (p.app (colFin (pairArcCode nTop nBot topCode botCode) s)).val)
    (htP : isProperOpenArc nTop topCode = true)
    (hbP : isProperOpenArc nBot botCode = true) :
    isProperBimodPair nTop nBot wCan = true := by
  simp only [isProperOpenArc, isProperBimodPair, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne] at htP hbP ⊢
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [hcan s (by omega), hcan (s + 1) (by omega)]
    intro he
    have hc := Perm4.app_inj p hp (Fin.ext he)
    have h1 := col_pairArcCode_top nTop nBot topCode botCode s (by omega)
    have h2 := col_pairArcCode_top nTop nBot topCode botCode (s + 1) (by omega)
    exact htP s hs (by have := congrArg Fin.val hc; dsimp [colFin] at this; omega)
  · intro s hs
    rw [hcan (nTop + s) (by omega), hcan (nTop + s + 1) (by omega)]
    intro he
    have hc := Perm4.app_inj p hp (Fin.ext he)
    have h1 := col_pairArcCode_bot nTop nBot topCode botCode s (by omega)
    have h2 := col_pairArcCode_bot nTop nBot topCode botCode (s + 1) (by omega)
    have h2' : nTop + (s + 1) = nTop + s + 1 := by omega
    rw [h2'] at h2
    exact hbP s hs (by have := congrArg Fin.val hc; dsimp [colFin] at this; omega)

def checkCapAtomValid (C : CapAtomSpec) : Bool :=
  decide (C.mLocal ≤ C.ringAdj.size) &&
  decide (C.poleU < C.mLocal) &&
  decide (C.poleV < C.mLocal) &&
  (List.range C.mLocal).all (fun a => (C.ringAdj[a]!).all (· < C.nRing)) &&
  (List.range C.canonTable.size).all (fun idx =>
    let (wCan, mNat) := C.canonTable[idx]!
    Perm4.fin4All fun cu => Perm4.fin4All fun cv =>
      !maskOfNat16 mNat cu cv || capHasExt C [] [] wCan cu cv) &&
  (allCanonArcs C.nRing).all (fun wCan =>
    if !isProperOpenArc C.nRing wCan then true
    else
      let noExt := Perm4.fin4All fun cu => Perm4.fin4All fun cv => !capHasExt C [] [] wCan cu cv
      if noExt then true
      else match bsearch C.canonTable wCan with
        | some (_, mGot) =>
            Perm4.fin4All fun cu => Perm4.fin4All fun cv =>
              !capHasExt C [] [] wCan cu cv || maskOfNat16 mGot cu cv
        | none => false)

def checkBimodAtomValid (M : BimodAtomSpec) : Bool :=
  decide (M.mLocal ≤ M.topAdj.size) && decide (M.mLocal ≤ M.botAdj.size) &&
  decide (M.lu1 < M.mLocal) && decide (M.lv1 < M.mLocal) &&
  decide (M.lu2 < M.mLocal) && decide (M.lv2 < M.mLocal) &&
  (List.range M.mLocal).all (fun a =>
    (M.topAdj[a]!).all (· < M.nTop) && (M.botAdj[a]!).all (· < M.nBot)) &&
  (List.range M.canonTable.size).all (fun idx =>
    let (wCan, arrNat) := M.canonTable[idx]!
    let botCan := code (fun s => col wCan (M.nTop + s)) M.nBot
    Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
      Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
        !transOfArr16 arrNat cu1 cv1 cu2 cv2 ||
        bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2) &&
  (allCanonArcs (M.nTop + M.nBot)).all (fun wCan =>
    if !isProperBimodPair M.nTop M.nBot wCan then true
    else
      let botCan := code (fun s => col wCan (M.nTop + s)) M.nBot
      let noExt := Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
        Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
          !bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2
      if noExt then true
      else match bsearch M.canonTable wCan with
        | some (_, arrGot) =>
            Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
              Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
                !bimodHasExt M [] [] [] wCan botCan cu1 cv1 cu2 cv2 ||
                transOfArr16 arrGot cu1 cv1 cu2 cv2
        | none => false)

def checkPrimeDictValid (dict : PrimeDict) : Bool :=
  dict.capsL.all checkCapAtomValid &&
  dict.bimods.all checkBimodAtomValid &&
  dict.capsR.all checkCapAtomValid

theorem lookupCapOp_sound (C : CapAtomSpec) (hValid : checkCapAtomValid C = true)
    (tau : Bool) (arcCode : Nat) (cu cv : Col4)
    (hHit : lookupCapOp C tau arcCode cu cv = true) :
    ∃ cols : Nat → Col4,
      cols (C.orient tau).poleU = cu ∧
      cols (C.orient tau).poleV = cv ∧
      CapValidCol (C.orient tau) [] [] arcCode cols := by
  simp only [checkCapAtomValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range, Perm4.fin4All_iff] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨hsz, hpu⟩, hpv⟩, hring⟩, hsound⟩, _⟩
  have hr : ∀ a, a < C.mLocal → ∀ t ∈ C.ringAdj[a]!, t < C.nRing := by
    intro a ha t ht; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht; exact hring a ha i hi
  cases tau with
  | false =>
      simp only [lookupCapOp, lookupCapRaw, CapAtomSpec.orient, Bool.not_false, ↓reduceIte] at hHit ⊢
      have hspec := canonPermCode_spec C.nRing arcCode
      generalize canonPermCode C.nRing arcCode = cp at hspec hHit
      rcases cp with ⟨wCan, p⟩
      rcases hspec with ⟨hbij, _, hcan⟩
      cases hb : bsearch C.canonTable wCan with
      | none => rw [hb] at hHit; cases hHit
      | some iv =>
          rw [hb] at hHit; rcases iv with ⟨idx, mNat⟩
          have htbl := bsearch_sound C.canonTable wCan hb
          have hs := hsound idx.val idx.isLt (p.app cu) (p.app cv)
          rw [getElem!_pos C.canonTable idx.val idx.isLt, htbl] at hs
          dsimp only at hs
          dsimp only [unpermPole] at hHit; rw [hHit] at hs; simp only [Bool.not_true, Bool.false_or] at hs
          obtain ⟨colsCan, hcu, hcv, hVC⟩ := capHasExt_sound C [] [] wCan (p.app cu) (p.app cv) hpu hpv hs
          exact ⟨fun a => p.inv.app (colsCan a),
                 by dsimp only; rw [hcu, Perm4.inv_app p hbij],
                 by dsimp only; rw [hcv, Perm4.inv_app p hbij],
                 capValidCol_unperm C arcCode wCan p hbij hr hcan hVC⟩
  | true =>
      simp only [lookupCapOp, lookupCapRaw, tauPole, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHit
      have hspec := canonPermCode_spec C.nRing (revCode C.nRing arcCode)
      generalize canonPermCode C.nRing (revCode C.nRing arcCode) = cp at hspec hHit
      rcases cp with ⟨wCan, p⟩
      rcases hspec with ⟨hbij, _, hcan⟩
      cases hb : bsearch C.canonTable wCan with
      | none => rw [hb] at hHit; cases hHit
      | some iv =>
          rw [hb] at hHit; rcases iv with ⟨idx, mNat⟩
          have htbl := bsearch_sound C.canonTable wCan hb
          have hs := hsound idx.val idx.isLt (p.app cv) (p.app cu)
          rw [getElem!_pos C.canonTable idx.val idx.isLt, htbl] at hs
          dsimp only at hs
          dsimp only [unpermPole] at hHit; rw [hHit] at hs; simp only [Bool.not_true, Bool.false_or] at hs
          obtain ⟨colsCan, hcv, hcu, hVC⟩ := capHasExt_sound C [] [] wCan (p.app cv) (p.app cu) hpu hpv hs
          have hRev := capValidCol_unperm C (revCode C.nRing arcCode) wCan p hbij hr hcan hVC
          refine ⟨fun a => p.inv.app (colsCan a), ?_, ?_, capValidCol_mirror C arcCode hsz hr hRev⟩
          · simp only [CapAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hcu, Perm4.inv_app p hbij]
          · simp only [CapAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hcv, Perm4.inv_app p hbij]

theorem lookupCapOp_complete (C : CapAtomSpec) (hValid : checkCapAtomValid C = true)
    (tau : Bool) (arcCode : Nat) (hProp : isProperOpenArc C.nRing arcCode = true)
    (cols : Nat → Col4) (hV : CapValidCol (C.orient tau) [] [] arcCode cols) :
    lookupCapOp C tau arcCode (cols (C.orient tau).poleU) (cols (C.orient tau).poleV) = true := by
  simp only [checkCapAtomValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨hsz, hpu⟩, hpv⟩, hring⟩, _⟩, hcomp⟩
  have hr : ∀ a, a < C.mLocal → ∀ t ∈ C.ringAdj[a]!, t < C.nRing := by
    intro a ha t ht; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht; exact hring a ha i hi
  cases tau with
  | false =>
      dsimp only [lookupCapOp, lookupCapRaw, CapAtomSpec.orient, Bool.not_false, ite_true] at hV ⊢
      have hspec := canonPermCode_spec C.nRing arcCode
      generalize canonPermCode C.nRing arcCode = cp at hspec ⊢
      rcases cp with ⟨wCan, p⟩
      rcases hspec with ⟨hbij, hmem, hcan⟩
      have hVP := capValidCol_perm C [] [] arcCode wCan p hbij hr hcan hV
      have hext := capHasExt_complete C [] [] wCan (fun a => p.app (cols a)) hVP hpu hpv
      have hPcan := isProperOpenArc_perm C.nRing arcCode wCan p hbij hcan hProp
      have hc := hcomp wCan hmem
      simp only [hPcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      have hno : (Perm4.fin4All fun cu => Perm4.fin4All fun cv => !capHasExt C [] [] wCan cu cv) = false := by
        by_contra htr
        simp only [Bool.not_eq_false] at htr
        have := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 htr (p.app (cols C.poleU))) (p.app (cols C.poleV))
        rw [hext] at this; cases this
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at hc
      cases hb : bsearch C.canonTable wCan with
      | none => rw [hb] at hc; cases hc
      | some iv =>
          rw [hb] at hc; rcases iv with ⟨_, mGot⟩
          have hm := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 hc (p.app (cols C.poleU))) (p.app (cols C.poleV))
          rw [hext, Bool.not_true, Bool.false_or] at hm
          exact hm
  | true =>
      dsimp only [lookupCapOp, lookupCapRaw, tauPole, CapAtomSpec.orient, Bool.not_true, ite_false]
      have hRevV := capValidCol_unmirror C arcCode hsz hr hV
      have hRevP := isProperOpenArc_rev C.nRing arcCode hProp
      have hspec := canonPermCode_spec C.nRing (revCode C.nRing arcCode)
      generalize canonPermCode C.nRing (revCode C.nRing arcCode) = cp at hspec ⊢
      rcases cp with ⟨wCan, p⟩
      rcases hspec with ⟨hbij, hmem, hcan⟩
      have hVP := capValidCol_perm C [] [] (revCode C.nRing arcCode) wCan p hbij hr hcan hRevV
      have hext := capHasExt_complete C [] [] wCan (fun a => p.app (cols a)) hVP hpu hpv
      have hPcan := isProperOpenArc_perm C.nRing (revCode C.nRing arcCode) wCan p hbij hcan hRevP
      have hc := hcomp wCan hmem
      simp only [hPcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      have hno : (Perm4.fin4All fun cu => Perm4.fin4All fun cv => !capHasExt C [] [] wCan cu cv) = false := by
        by_contra htr
        simp only [Bool.not_eq_false] at htr
        have := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 htr (p.app (cols C.poleU))) (p.app (cols C.poleV))
        rw [hext] at this; cases this
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at hc
      cases hb : bsearch C.canonTable wCan with
      | none => rw [hb] at hc; cases hc
      | some iv =>
          rw [hb] at hc; rcases iv with ⟨_, mGot⟩
          have hm := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 hc (p.app (cols C.poleU))) (p.app (cols C.poleV))
          rw [hext, Bool.not_true, Bool.false_or] at hm
          exact hm

theorem lookupBimodOp_sound (M : BimodAtomSpec) (hValid : checkBimodAtomValid M = true)
    (tau : Bool) (topCode botCode : Nat) (cu1 cv1 cu2 cv2 : Col4)
    (hHit : lookupBimodOp M tau topCode botCode cu1 cv1 cu2 cv2 = true) :
    ∃ cols : Nat → Col4,
      cols (M.orient tau).lu1 = cu1 ∧ cols (M.orient tau).lv1 = cv1 ∧
      cols (M.orient tau).lu2 = cu2 ∧ cols (M.orient tau).lv2 = cv2 ∧
      BimodValidCol (M.orient tau) [] [] [] topCode botCode cols := by
  simp only [checkBimodAtomValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range, Perm4.fin4All_iff] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨⟨⟨⟨htsz, hbsz⟩, hu1⟩, hv1⟩, hu2⟩, hv2⟩, htb⟩, hsound⟩, _⟩
  have htr : ∀ a, a < M.mLocal → ∀ t ∈ M.topAdj[a]!, t < M.nTop := by
    intro a ha t ht; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht; exact (htb a ha).1 i hi
  have hbr : ∀ a, a < M.mLocal → ∀ t ∈ M.botAdj[a]!, t < M.nBot := by
    intro a ha t ht; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht; exact (htb a ha).2 i hi
  cases tau with
  | false =>
      simp only [lookupBimodOp, lookupBimodRaw, BimodAtomSpec.orient, Bool.not_false, ↓reduceIte] at hHit ⊢
      have hspec := canonPermCode_spec (M.nTop + M.nBot) (pairArcCode M.nTop M.nBot topCode botCode)
      generalize canonPermCode (M.nTop + M.nBot) (pairArcCode M.nTop M.nBot topCode botCode) = cp at hspec hHit
      rcases cp with ⟨wCan, p⟩
      rcases hspec with ⟨hbij, _, hcan⟩
      cases hb : bsearch M.canonTable wCan with
      | none => rw [hb] at hHit; cases hHit
      | some iv =>
          rw [hb] at hHit; rcases iv with ⟨idx, arrNat⟩
          have htbl := bsearch_sound M.canonTable wCan hb
          have hs := hsound idx.val idx.isLt (p.app cu1) (p.app cv1) (p.app cu2) (p.app cv2)
          rw [getElem!_pos M.canonTable idx.val idx.isLt, htbl] at hs
          dsimp only at hs
          dsimp only [unpermTrans] at hHit; rw [hHit] at hs; simp only [Bool.not_true, Bool.false_or] at hs
          obtain ⟨colsCan, e1, e2, e3, e4, hVC⟩ :=
            bimodHasExt_sound M [] [] [] wCan (code (fun s => col wCan (M.nTop + s)) M.nBot)
              (p.app cu1) (p.app cv1) (p.app cu2) (p.app cv2) hu1 hv1 hu2 hv2 hs
          exact ⟨fun a => p.inv.app (colsCan a),
                 by dsimp only; rw [e1, Perm4.inv_app p hbij],
                 by dsimp only; rw [e2, Perm4.inv_app p hbij],
                 by dsimp only; rw [e3, Perm4.inv_app p hbij],
                 by dsimp only; rw [e4, Perm4.inv_app p hbij],
                 bimodValidCol_unperm M topCode botCode wCan p hbij htr hbr hcan hVC⟩
  | true =>
      simp only [lookupBimodOp, lookupBimodRaw, tauTrans, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHit
      set tRev := revCode M.nTop botCode
      set bRev := revCode M.nBot topCode
      have hspec := canonPermCode_spec (M.nTop + M.nBot) (pairArcCode M.nTop M.nBot tRev bRev)
      generalize canonPermCode (M.nTop + M.nBot) (pairArcCode M.nTop M.nBot tRev bRev) = cp at hspec hHit
      rcases cp with ⟨wCan, p⟩
      rcases hspec with ⟨hbij, _, hcan⟩
      cases hb : bsearch M.canonTable wCan with
      | none => rw [hb] at hHit; cases hHit
      | some iv =>
          rw [hb] at hHit; rcases iv with ⟨idx, arrNat⟩
          have htbl := bsearch_sound M.canonTable wCan hb
          have hs := hsound idx.val idx.isLt (p.app cv1) (p.app cu1) (p.app cv2) (p.app cu2)
          rw [getElem!_pos M.canonTable idx.val idx.isLt, htbl] at hs
          dsimp only at hs
          dsimp only [unpermTrans] at hHit; rw [hHit] at hs; simp only [Bool.not_true, Bool.false_or] at hs
          obtain ⟨colsCan, e1, e2, e3, e4, hVC⟩ :=
            bimodHasExt_sound M [] [] [] wCan (code (fun s => col wCan (M.nTop + s)) M.nBot)
              (p.app cv1) (p.app cu1) (p.app cv2) (p.app cu2) hu1 hv1 hu2 hv2 hs
          have hRev := bimodValidCol_unperm M tRev bRev wCan p hbij htr hbr hcan hVC
          refine ⟨fun a => p.inv.app (colsCan a), ?_, ?_, ?_, ?_, bimodValidCol_mirror M topCode botCode htsz hbsz htr hbr hRev⟩
          · simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [e2, Perm4.inv_app p hbij]
          · simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [e1, Perm4.inv_app p hbij]
          · simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [e4, Perm4.inv_app p hbij]
          · simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [e3, Perm4.inv_app p hbij]

theorem lookupBimodOp_complete (M : BimodAtomSpec) (hValid : checkBimodAtomValid M = true)
    (tau : Bool) (topCode botCode : Nat)
    (htP : isProperOpenArc (M.orient tau).nTop topCode = true)
    (hbP : isProperOpenArc (M.orient tau).nBot botCode = true)
    (cols : Nat → Col4) (hV : BimodValidCol (M.orient tau) [] [] [] topCode botCode cols) :
    lookupBimodOp M tau topCode botCode
      (cols (M.orient tau).lu1) (cols (M.orient tau).lv1)
      (cols (M.orient tau).lu2) (cols (M.orient tau).lv2) = true := by
  simp only [checkBimodAtomValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨⟨⟨⟨htsz, hbsz⟩, hu1⟩, hv1⟩, hu2⟩, hv2⟩, htb⟩, _⟩, hcomp⟩
  have htr : ∀ a, a < M.mLocal → ∀ t ∈ M.topAdj[a]!, t < M.nTop := by
    intro a ha t ht; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht; exact (htb a ha).1 i hi
  have hbr : ∀ a, a < M.mLocal → ∀ t ∈ M.botAdj[a]!, t < M.nBot := by
    intro a ha t ht; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht; exact (htb a ha).2 i hi
  cases tau with
  | false =>
      dsimp only [lookupBimodOp, lookupBimodRaw, BimodAtomSpec.orient, Bool.not_false, ite_true] at htP hbP hV ⊢
      have hspec := canonPermCode_spec (M.nTop + M.nBot) (pairArcCode M.nTop M.nBot topCode botCode)
      generalize canonPermCode (M.nTop + M.nBot) (pairArcCode M.nTop M.nBot topCode botCode) = cp at hspec ⊢
      rcases cp with ⟨wCan, p⟩
      rcases hspec with ⟨hbij, hmem, hcan⟩
      have hVP := bimodValidCol_perm M [] [] [] topCode botCode wCan p hbij htr hbr hcan hV
      have hext := bimodHasExt_complete M [] [] [] wCan (code (fun s => col wCan (M.nTop + s)) M.nBot)
        (fun a => p.app (cols a)) hVP hu1 hv1 hu2 hv2
      have hPcan := isProperBimodPair_perm M.nTop M.nBot topCode botCode wCan p hbij hcan htP hbP
      have hc := hcomp wCan hmem
      simp only [hPcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      have hno : (Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
          Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
            !bimodHasExt M [] [] [] wCan (code (fun s => col wCan (M.nTop + s)) M.nBot) cu1 cv1 cu2 cv2) = false := by
        by_contra htr'
        simp only [Bool.not_eq_false] at htr'
        have := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1
          ((Perm4.fin4All_iff _).1 htr' (p.app (cols M.lu1))) (p.app (cols M.lv1)))
          (p.app (cols M.lu2))) (p.app (cols M.lv2))
        rw [hext] at this; cases this
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at hc
      cases hb : bsearch M.canonTable wCan with
      | none => rw [hb] at hc; cases hc
      | some iv =>
          rw [hb] at hc; rcases iv with ⟨_, arrGot⟩
          have hm := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1
            ((Perm4.fin4All_iff _).1 hc (p.app (cols M.lu1))) (p.app (cols M.lv1)))
            (p.app (cols M.lu2))) (p.app (cols M.lv2))
          rw [hext, Bool.not_true, Bool.false_or] at hm
          exact hm
  | true =>
      dsimp only [lookupBimodOp, lookupBimodRaw, tauTrans, BimodAtomSpec.orient, Bool.not_true, ite_false] at htP hbP ⊢
      have hRevV := bimodValidCol_unmirror M topCode botCode htsz hbsz htr hbr hV
      have htRevP := isProperOpenArc_rev M.nTop botCode hbP
      have hbRevP := isProperOpenArc_rev M.nBot topCode htP
      set tRev := revCode M.nTop botCode
      set bRev := revCode M.nBot topCode
      have hspec := canonPermCode_spec (M.nTop + M.nBot) (pairArcCode M.nTop M.nBot tRev bRev)
      generalize canonPermCode (M.nTop + M.nBot) (pairArcCode M.nTop M.nBot tRev bRev) = cp at hspec ⊢
      rcases cp with ⟨wCan, p⟩
      rcases hspec with ⟨hbij, hmem, hcan⟩
      have hVP := bimodValidCol_perm M [] [] [] tRev bRev wCan p hbij htr hbr hcan hRevV
      have hext := bimodHasExt_complete M [] [] [] wCan (code (fun s => col wCan (M.nTop + s)) M.nBot)
        (fun a => p.app (cols a)) hVP hu1 hv1 hu2 hv2
      have hPcan := isProperBimodPair_perm M.nTop M.nBot tRev bRev wCan p hbij hcan htRevP hbRevP
      have hc := hcomp wCan hmem
      simp only [hPcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      have hno : (Perm4.fin4All fun cu1 => Perm4.fin4All fun cv1 =>
          Perm4.fin4All fun cu2 => Perm4.fin4All fun cv2 =>
            !bimodHasExt M [] [] [] wCan (code (fun s => col wCan (M.nTop + s)) M.nBot) cu1 cv1 cu2 cv2) = false := by
        by_contra htr'
        simp only [Bool.not_eq_false] at htr'
        have := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1
          ((Perm4.fin4All_iff _).1 htr' (p.app (cols M.lu1))) (p.app (cols M.lv1)))
          (p.app (cols M.lu2))) (p.app (cols M.lv2))
        rw [hext] at this; cases this
      simp only [hno, Bool.false_eq_true, ↓reduceIte] at hc
      cases hb : bsearch M.canonTable wCan with
      | none => rw [hb] at hc; cases hc
      | some iv =>
          rw [hb] at hc; rcases iv with ⟨_, arrGot⟩
          have hm := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1
            ((Perm4.fin4All_iff _).1 hc (p.app (cols M.lu1))) (p.app (cols M.lv1)))
            (p.app (cols M.lu2))) (p.app (cols M.lv2))
          rw [hext, Bool.not_true, Bool.false_or] at hm
          exact hm

/-! ## 8. Gluing Words (`GluingWordSpec`), `BowtieJoin` (`BowtieWordSpec`), & Marked `C`-Words -/

structure WordEmbed where
  lRingMap : Array Nat
  lIntMap : Array Nat
  mTopMaps : Array (Array Nat)
  mBotMaps : Array (Array Nat)
  mIntMaps : Array (Array Nat)
  rRingMap : Array Nat
  rIntMap : Array Nat
  polePairs : Array (Nat × Nat)
  owner : Array (Nat × Nat)
deriving Inhabited, Repr

structure GluingWordSpec where
  lIdx : Nat
  lTau : Bool
  mids : Array (Nat × Bool)
  rIdx : Nat
  rTau : Bool
  emb : WordEmbed
deriving Inhabited, Repr

@[inline] def slotColor (colsL : Nat → Col4) (colsM : Array (Nat → Col4)) (colsR : Nat → Col4)
    (numMids s x : Nat) : Col4 :=
  if s == 0 then colsL x
  else if s ≤ numMids then (colsM.getD (s - 1) (fun _ => 0)) x
  else colsR x

def checkSlotOwned (owner : Array (Nat × Nat)) (slotId : Nat) (intMap : Array Nat)
    (inU inV : Option Nat) (poleIn : Nat × Nat) : Bool :=
  (List.range intMap.size).all fun x =>
    let g := intMap[x]!
    (g < owner.size) &&
    ((owner[g]! == (slotId, x)) ||
     (match inU with | some u => x == u && g == poleIn.1 | none => false) ||
     (match inV with | some v => x == v && g == poleIn.2 | none => false))

def checkRingEdgeInSlotFrom (minX : Nat) (intMap ringMap : Array Nat) (ringAdj : Array (Array Nat))
    (a t : Nat) : Bool :=
  (List.range intMap.size).any fun x =>
    (minX ≤ x) && (intMap[x]! == a) &&
    (ringAdj[x]!).any (fun tLoc => ringMap[tLoc]! == t)

def checkIntEdgeInSlotFrom (minX : Nat) (intMap : Array Nat) (intAdj : Array (Array Nat))
    (a b : Nat) : Bool :=
  (List.range intMap.size).any fun xa =>
    (minX ≤ xa) && (intMap[xa]! == a) &&
    (List.range intMap.size).any fun xb =>
      (minX ≤ xb) && (intMap[xb]! == b) &&
      ((xb < xa && (intAdj[xa]!).contains xb) || (xa < xb && (intAdj[xb]!).contains xa))

@[inline] def checkRingEdgeInSlot (intMap ringMap : Array Nat) (ringAdj : Array (Array Nat)) (a t : Nat) : Bool :=
  checkRingEdgeInSlotFrom 0 intMap ringMap ringAdj a t

@[inline] def checkIntEdgeInSlot (intMap : Array Nat) (intAdj : Array (Array Nat)) (a b : Nat) : Bool :=
  checkIntEdgeInSlotFrom 0 intMap intAdj a b

def checkWordEmbed (dict : PrimeDict) (W : GluingWordSpec) (cf : DCheck18.Conf) : Bool :=
  let emb := W.emb
  (W.lIdx < dict.capsL.size) &&
  (W.rIdx < dict.capsR.size) &&
  (W.mids.all fun p => p.1 < dict.bimods.size) &&
  (emb.mTopMaps.size == W.mids.size) &&
  (emb.mBotMaps.size == W.mids.size) &&
  (emb.mIntMaps.size == W.mids.size) &&
  (emb.polePairs.size == W.mids.size + 1) &&
  (emb.owner.size == cf.m) &&
  (let CL := (dict.capsL[W.lIdx]!).orient W.lTau
   let CR := (dict.capsR[W.rIdx]!).orient W.rTau
   (emb.lRingMap.size == CL.nRing) && (emb.lRingMap.all (· < cf.r)) &&
   (emb.lIntMap.size == CL.mLocal) && (emb.lIntMap.all (· < cf.m)) &&
   (emb.rRingMap.size == CR.nRing) && (emb.rRingMap.all (· < cf.r)) &&
   (emb.rIntMap.size == CR.mLocal) && (emb.rIntMap.all (· < cf.m)) &&
   (emb.lIntMap[CL.poleU]! == (emb.polePairs[0]!).1) &&
   (emb.lIntMap[CL.poleV]! == (emb.polePairs[0]!).2) &&
   (emb.rIntMap[CR.poleU]! == (emb.polePairs[W.mids.size]!).1) &&
   (emb.rIntMap[CR.poleV]! == (emb.polePairs[W.mids.size]!).2) &&
   (checkSlotOwned emb.owner 0 emb.lIntMap none none (0, 0)) &&
   (checkSlotOwned emb.owner (W.mids.size + 1) emb.rIntMap (some CR.poleU) (some CR.poleV)
     emb.polePairs[W.mids.size]!) &&
   ((List.range W.mids.size).all fun i =>
     let (mIdx, mTau) := W.mids[i]!
     let Mo := (dict.bimods[mIdx]!).orient mTau
     let tm := emb.mTopMaps[i]!
     let bm := emb.mBotMaps[i]!
     let im := emb.mIntMaps[i]!
     (tm.size == Mo.nTop) && (tm.all (· < cf.r)) &&
     (bm.size == Mo.nBot) && (bm.all (· < cf.r)) &&
     (im.size == Mo.mLocal) && (im.all (· < cf.m)) &&
     (im[Mo.lu1]! == (emb.polePairs[i]!).1) &&
     (im[Mo.lv1]! == (emb.polePairs[i]!).2) &&
     (im[Mo.lu2]! == (emb.polePairs[i + 1]!).1) &&
     (im[Mo.lv2]! == (emb.polePairs[i + 1]!).2) &&
     checkSlotOwned emb.owner (i + 1) im (some Mo.lu1) (some Mo.lv1) emb.polePairs[i]!) &&
   ((List.range cf.m).all fun a =>
     let (s, x) := emb.owner[a]!
     if s == 0 then x < CL.mLocal && emb.lIntMap[x]! == a
     else if s ≤ W.mids.size then
       let (mIdx, mTau) := W.mids[s - 1]!
       let Mo := (dict.bimods[mIdx]!).orient mTau
       x < Mo.mLocal && (emb.mIntMaps[s - 1]!)[x]! == a
     else s == W.mids.size + 1 && x < CR.mLocal && emb.rIntMap[x]! == a) &&
   ((List.range cf.m).all fun a =>
     (cf.ringAdj[a]!).all (fun t =>
       checkRingEdgeInSlot emb.lIntMap emb.lRingMap CL.ringAdj a t ||
       checkRingEdgeInSlot emb.rIntMap emb.rRingMap CR.ringAdj a t ||
       (List.range W.mids.size).any fun i =>
         let (mIdx, mTau) := W.mids[i]!
         let Mo := (dict.bimods[mIdx]!).orient mTau
         checkRingEdgeInSlot (emb.mIntMaps[i]!) (emb.mTopMaps[i]!) Mo.topAdj a t ||
         checkRingEdgeInSlot (emb.mIntMaps[i]!) (emb.mBotMaps[i]!) Mo.botAdj a t) &&
     (cf.intAdj[a]!).all (fun b => b ≥ a ||
       checkIntEdgeInSlot emb.lIntMap CL.intAdj a b ||
       checkIntEdgeInSlot emb.rIntMap CR.intAdj a b ||
       (List.range W.mids.size).any fun i =>
         let (mIdx, mTau) := W.mids[i]!
         let Mo := (dict.bimods[mIdx]!).orient mTau
         checkIntEdgeInSlot (emb.mIntMaps[i]!) Mo.intAdj a b)))

def evalGluingWord (dict : PrimeDict) (W : GluingWordSpec) (k : Nat) : Bool :=
  let CL := dict.capsL[W.lIdx]!
  let CR := dict.capsR[W.rIdx]!
  let nL := (CL.orient W.lTau).nRing
  let arcL := sliceCode nL (fun s => W.emb.lRingMap[s]!) k
  let initMask := lookupCapOp CL W.lTau arcL
  let finalMask := (List.range W.mids.size).foldl (fun mask i =>
    let (mIdx, mTau) := W.mids[i]!
    let M := dict.bimods[mIdx]!
    let Mo := M.orient mTau
    let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
    let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
    applyTrans (lookupBimodOp M mTau topCode botCode) mask) initMask
  let nR := (CR.orient W.rTau).nRing
  let arcR := sliceCode nR (fun s => W.emb.rRingMap[s]!) k
  pairContract finalMask (lookupCapOp CR W.rTau arcR)

private theorem foldl_applyTrans_chain (dict : PrimeDict) (W : GluingWordSpec) (k : Nat)
    (hValid : checkPrimeDictValid dict = true)
    (hmids : ∀ p ∈ W.mids, p.1 < dict.bimods.size) :
    ∀ len (initMask : PoleMask) (cuF cvF : Col4),
      len ≤ W.mids.size →
      ((List.range len).foldl (fun mask i =>
        let (mIdx, mTau) := W.mids[i]!
        let M := dict.bimods[mIdx]!
        let Mo := M.orient mTau
        let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
        let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
        applyTrans (lookupBimodOp M mTau topCode botCode) mask) initMask) cuF cvF = true →
      ∃ (pCols : Nat → Col4 × Col4) (colsM : Nat → (Nat → Col4)),
        initMask (pCols 0).1 (pCols 0).2 = true ∧
        pCols len = (cuF, cvF) ∧
        (∀ i, i < len →
          let (mIdx, mTau) := W.mids[i]!
          let Mo := (dict.bimods[mIdx]!).orient mTau
          let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
          let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
          colsM i Mo.lu1 = (pCols i).1 ∧ colsM i Mo.lv1 = (pCols i).2 ∧
          colsM i Mo.lu2 = (pCols (i + 1)).1 ∧ colsM i Mo.lv2 = (pCols (i + 1)).2 ∧
          BimodValidCol Mo [] [] [] topCode botCode (colsM i)) := by
  intro len
  induction len with
  | zero =>
      intro initMask cuF cvF _ h
      dsimp only [List.range_zero, List.foldl_nil] at h
      exact ⟨fun _ => (cuF, cvF), fun _ _ => 0, h, rfl, fun _ hi => by omega⟩
  | succ len ih =>
      intro initMask cuF cvF hle h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      dsimp only at h
      rw [applyTrans_iff] at h
      obtain ⟨cuP, cvP, hPrev, hStep⟩ := h
      obtain ⟨pCols, colsM, hInit, hPeq, hRest⟩ := ih initMask cuP cvP (by omega) hPrev
      have hmIdx : W.mids[len]!.1 < dict.bimods.size := by
        rw [getElem!_pos W.mids len (by omega)]
        exact hmids _ (Array.getElem_mem (by omega))
      have hbValid : checkBimodAtomValid (dict.bimods[W.mids[len]!.1]!) = true := by
        simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
        rw [getElem!_pos dict.bimods _ hmIdx]
        exact hValid.1.2 W.mids[len]!.1 hmIdx
      obtain ⟨colsL, e1, e2, e3, e4, hVL⟩ :=
        lookupBimodOp_sound _ hbValid W.mids[len]!.2 _ _ cuP cvP cuF cvF hStep
      refine ⟨fun j => if j ≤ len then pCols j else (cuF, cvF),
              fun j => if j < len then colsM j else colsL,
              hInit, by simp, fun i hi => ?_⟩
      by_cases hil : i < len
      · have h1 : i ≤ len := by omega
        have h2 : i + 1 ≤ len := by omega
        simpa [hil, h1, h2] using hRest i hil
      · have hieq : i = len := by omega
        subst hieq
        have hle1 : ¬ (i + 1 ≤ i) := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.le_refl, hle1]
        rw [hPeq]
        exact ⟨e1, e2, e3, e4, hVL⟩

private theorem checkRingEdgeInSlotFrom_spec (minX : Nat) (intMap ringMap : Array Nat) (ringAdj : Array (Array Nat))
    (mLocal nRing k a t : Nat) (lam : Nat → Nat) (cols : Nat → Col4)
    (hsz : intMap.size = mLocal)
    (hl : ∀ x, minX ≤ x → x < mLocal → lam (intMap[x]!) = (cols x).val)
    (hV : ∀ x, x < mLocal → ∀ tLoc ∈ ringAdj[x]!,
      tLoc < nRing ∧ col (sliceCode nRing (fun s => ringMap[s]!) k) tLoc ≠ (cols x).val)
    (hc : checkRingEdgeInSlotFrom minX intMap ringMap ringAdj a t = true) :
    col k t ≠ lam a := by
  simp only [checkRingEdgeInSlotFrom, List.any_eq_true, List.mem_range, Array.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨x, hx, ⟨hmin, hxa⟩, idx, hidx, hrt⟩ := hc
  have hx' : x < mLocal := by omega
  obtain ⟨htLoc_lt, hne⟩ := hV x hx' _ (Array.getElem_mem hidx)
  rw [← hxa, hl x hmin hx', ← hrt, ← col_sliceCode nRing (fun s => ringMap[s]!) k _ htLoc_lt]
  exact hne

private theorem checkIntEdgeInSlotFrom_spec (minX : Nat) (intMap : Array Nat) (intAdj : Array (Array Nat))
    (mLocal a b : Nat) (lam : Nat → Nat) (cols : Nat → Col4)
    (hsz : intMap.size = mLocal)
    (hl : ∀ x, minX ≤ x → x < mLocal → lam (intMap[x]!) = (cols x).val)
    (hV : ∀ x, x < mLocal → ∀ y ∈ intAdj[x]!, y < x → cols y ≠ cols x)
    (hc : checkIntEdgeInSlotFrom minX intMap intAdj a b = true) :
    lam b ≠ lam a := by
  simp only [checkIntEdgeInSlotFrom, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨xa, hxa, ⟨hmina, haeq⟩, xb, hxb, ⟨hminb, hbeq⟩, hedge⟩ := hc
  have hxa' : xa < mLocal := by omega
  have hxb' : xb < mLocal := by omega
  rw [← haeq, ← hbeq, hl xa hmina hxa', hl xb hminb hxb']
  rcases hedge with ⟨hlt, hmem⟩ | ⟨hlt, hmem⟩
  · have hne := hV xa hxa' xb (Array.contains_iff_mem.1 hmem) hlt
    exact fun h => hne (Fin.ext h)
  · have hne := hV xb hxb' xa (Array.contains_iff_mem.1 hmem) hlt
    exact fun h => hne (Fin.ext h.symm)

private theorem checkRingEdgeInSlot_spec (intMap ringMap : Array Nat) (ringAdj : Array (Array Nat))
    (mLocal nRing k a t : Nat) (lam : Nat → Nat) (cols : Nat → Col4)
    (hsz : intMap.size = mLocal)
    (hl : ∀ x, x < mLocal → lam (intMap[x]!) = (cols x).val)
    (hV : ∀ x, x < mLocal → ∀ tLoc ∈ ringAdj[x]!,
      tLoc < nRing ∧ col (sliceCode nRing (fun s => ringMap[s]!) k) tLoc ≠ (cols x).val)
    (hc : checkRingEdgeInSlot intMap ringMap ringAdj a t = true) :
    col k t ≠ lam a :=
  checkRingEdgeInSlotFrom_spec 0 intMap ringMap ringAdj mLocal nRing k a t lam cols hsz
    (fun x _ hx => hl x hx) hV hc

private theorem checkIntEdgeInSlot_spec (intMap : Array Nat) (intAdj : Array (Array Nat))
    (mLocal a b : Nat) (lam : Nat → Nat) (cols : Nat → Col4)
    (hsz : intMap.size = mLocal)
    (hl : ∀ x, x < mLocal → lam (intMap[x]!) = (cols x).val)
    (hV : ∀ x, x < mLocal → ∀ y ∈ intAdj[x]!, y < x → cols y ≠ cols x)
    (hc : checkIntEdgeInSlot intMap intAdj a b = true) :
    lam b ≠ lam a :=
  checkIntEdgeInSlotFrom_spec 0 intMap intAdj mLocal a b lam cols hsz
    (fun x _ hx => hl x hx) hV hc

private theorem extCAux_nil_eq_extAux (cf : DCheck.Conf) (k : Nat) :
    ∀ f (cols : Array Nat), extCAux cf [] [] k f cols = DCheck.extAux cf k f cols := by
  intro f
  induction f with
  | zero => intro cols; rfl
  | succ f ih =>
      intro cols
      unfold extCAux DCheck.extAux
      dsimp only
      congr 1; funext x
      congr 1; exact ih (cols.push x)

private theorem capOrient_ring_lt (C : CapAtomSpec) (hValid : checkCapAtomValid C = true) (tau : Bool) :
    ∀ a, a < (C.orient tau).mLocal → ∀ tLoc ∈ (C.orient tau).ringAdj[a]!, tLoc < (C.orient tau).nRing := by
  simp only [checkCapAtomValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range, and_assoc] at hValid
  obtain ⟨hsz, _, _, hring, _⟩ := hValid
  cases tau
  · intro a ha tLoc htLoc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 htLoc
    exact hring a ha i hi
  · intro a ha tLoc htLoc
    simp only [CapAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha htLoc ⊢
    rw [getElem!_map _ _ a (by omega)] at htLoc
    obtain ⟨t0, ht0, rfl⟩ := Array.mem_map.1 htLoc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht0
    have := hring a ha i hi
    omega

private theorem bimodOrient_top_lt (M : BimodAtomSpec) (hValid : checkBimodAtomValid M = true) (tau : Bool) :
    ∀ a, a < (M.orient tau).mLocal → ∀ tLoc ∈ (M.orient tau).topAdj[a]!, tLoc < (M.orient tau).nTop := by
  simp only [checkBimodAtomValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range, and_assoc] at hValid
  obtain ⟨htsz, hbsz, _, _, _, _, htb, _⟩ := hValid
  cases tau
  · intro a ha tLoc htLoc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 htLoc
    exact (htb a ha).1 i hi
  · intro a ha tLoc htLoc
    simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha htLoc ⊢
    rw [getElem!_map _ _ a (by omega)] at htLoc
    obtain ⟨t0, ht0, rfl⟩ := Array.mem_map.1 htLoc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht0
    have := (htb a ha).2 i hi
    omega

private theorem bimodOrient_bot_lt (M : BimodAtomSpec) (hValid : checkBimodAtomValid M = true) (tau : Bool) :
    ∀ a, a < (M.orient tau).mLocal → ∀ tLoc ∈ (M.orient tau).botAdj[a]!, tLoc < (M.orient tau).nBot := by
  simp only [checkBimodAtomValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range, and_assoc] at hValid
  obtain ⟨htsz, hbsz, _, _, _, _, htb, _⟩ := hValid
  cases tau
  · intro a ha tLoc htLoc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 htLoc
    exact (htb a ha).2 i hi
  · intro a ha tLoc htLoc
    simp only [BimodAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha htLoc ⊢
    rw [getElem!_map _ _ a (by omega)] at htLoc
    obtain ⟨t0, ht0, rfl⟩ := Array.mem_map.1 htLoc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 ht0
    have := (htb a ha).1 i hi
    omega

theorem evalGluingWord_imp_extendsQ (dict : PrimeDict) (W : GluingWordSpec) (cf : DCheck18.Conf)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkWordEmbed dict W cf = true)
    (k : Nat) (hEval : evalGluingWord dict W k = true) :
    DCheck18.extendsQ cf k = true := by
  have hEmb0 := hEmb
  simp only [checkWordEmbed, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true,
    List.all_eq_true, List.mem_range, beq_iff_eq, and_assoc] at hEmb
  obtain ⟨hlIdx, hrIdx, hmIdx, _, _, _, _, _,
    _, _, hlISz, _, _, _, hrISz, _,
    hLPu, hLPv, hRPu, hRPv, hOwnL, hOwnR, hMids, _, hCfCov⟩ := hEmb
  have hlValid : checkCapAtomValid dict.capsL[W.lIdx]! = true := by
    simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
    rw [getElem!_pos dict.capsL _ hlIdx]; exact hValid.1.1 W.lIdx hlIdx
  have hrValid : checkCapAtomValid dict.capsR[W.rIdx]! = true := by
    simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
    rw [getElem!_pos dict.capsR _ hrIdx]; exact hValid.2 W.rIdx hrIdx
  unfold evalGluingWord at hEval
  dsimp only at hEval
  rw [pairContract_iff] at hEval
  obtain ⟨cuF, cvF, hChain, hRHit⟩ := hEval
  obtain ⟨pCols, colsM, hLHit, hPeq, hMValid⟩ :=
    foldl_applyTrans_chain dict W k hValid (fun p hp => by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hp; exact hmIdx i hi)
      W.mids.size _ cuF cvF (Nat.le_refl _) hChain
  obtain ⟨colsL, hLu, hLv, hVL⟩ :=
    lookupCapOp_sound _ hlValid W.lTau _ (pCols 0).1 (pCols 0).2 hLHit
  obtain ⟨colsR, hRu, hRv, hVR⟩ :=
    lookupCapOp_sound _ hrValid W.rTau _ cuF cvF hRHit
  let CL := (dict.capsL[W.lIdx]!).orient W.lTau
  let CR := (dict.capsR[W.rIdx]!).orient W.rTau
  let colsSlot : Nat → Nat → Col4 := fun s x =>
    if s == 0 then colsL x
    else if s ≤ W.mids.size then colsM (s - 1) x
    else colsR x
  let lam : Nat → Nat := fun a =>
    let (s, x) := W.emb.owner[a]!
    (colsSlot s x).val
  have hlam_lt : ∀ a, lam a < 4 := fun a => (colsSlot _ _).isLt
  simp only [checkSlotOwned, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, and_assoc] at hOwnL hOwnR
  have hL_agree : ∀ x, x < CL.mLocal → lam (W.emb.lIntMap[x]!) = (colsL x).val := by
    intro x hx
    have ho := (hOwnL x (by simpa [hlISz] using hx)).2
    simp only [Bool.false_eq_true, or_false] at ho
    dsimp only [lam]; rw [ho]; simp [colsSlot]
  have hM_step : ∀ i (hi : i ≤ W.mids.size),
      (lam (W.emb.polePairs[i]!).1 = (pCols i).1.val ∧
       lam (W.emb.polePairs[i]!).2 = (pCols i).2.val) ∧
      (∀ j, j < i → ∀ x, x < ((dict.bimods[W.mids[j]!.1]!).orient W.mids[j]!.2).mLocal →
        lam ((W.emb.mIntMaps[j]!)[x]!) = (colsM j x).val) := by
    intro i
    induction i with
    | zero =>
        intro _
        have hpu_lt : CL.poleU < CL.mLocal := by
          simp only [checkCapAtomValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hlValid
          cases htau : W.lTau <;> simp [CL, htau, CapAtomSpec.orient, hlValid.2.1, hlValid.2.2.1]
        have hpv_lt : CL.poleV < CL.mLocal := by
          simp only [checkCapAtomValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hlValid
          cases htau : W.lTau <;> simp [CL, htau, CapAtomSpec.orient, hlValid.2.1, hlValid.2.2.1]
        refine ⟨⟨?_, ?_⟩, fun j hj => by omega⟩
        · rw [← hLPu, hL_agree CL.poleU hpu_lt]; exact congrArg Fin.val hLu
        · rw [← hLPv, hL_agree CL.poleV hpv_lt]; exact congrArg Fin.val hLv
    | succ i ih =>
        intro hi
        obtain ⟨⟨hp1, hp2⟩, hprev⟩ := ih (by omega)
        have hi_lt : i < W.mids.size := by omega
        have hm_i := hMids i hi_lt
        rcases hm_i with ⟨_, _, _, _, imSz, _, _, _, imu2, imv2, hOwn_i⟩
        simp only [checkSlotOwned, List.all_eq_true, List.mem_range, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hOwn_i
        have hbValid_i : checkBimodAtomValid (dict.bimods[W.mids[i]!.1]!) = true := by
          simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
          have hmi : W.mids[i]!.1 < dict.bimods.size := by
            rw [getElem!_pos W.mids i hi_lt]; exact hmIdx i hi_lt
          rw [getElem!_pos dict.bimods _ hmi]
          exact hValid.1.2 _ hmi
        have hm_agree : ∀ x, x < ((dict.bimods[W.mids[i]!.1]!).orient W.mids[i]!.2).mLocal →
            lam ((W.emb.mIntMaps[i]!)[x]!) = (colsM i x).val := by
          intro x hx
          have ho := (hOwn_i x (by simpa [imSz] using hx)).2
          rcases ho with (ho | ⟨hxu, hpu⟩) | ⟨hxv, hpv⟩
          · have hne : (i + 1 == 0) = false := by simp
            have hle : i + 1 ≤ W.mids.size := hi_lt
            dsimp only [lam]; rw [ho]; simp [colsSlot, hne, hle]
          · rw [hpu, hp1, hxu]; exact congrArg Fin.val (hMValid i hi_lt).1.symm
          · rw [hpv, hp2, hxv]; exact congrArg Fin.val (hMValid i hi_lt).2.1.symm
        have hmPoles := hMValid i hi_lt
        simp only [checkBimodAtomValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hbValid_i
        obtain ⟨_, _, hu1, hv1, hu2, hv2, _⟩ := hbValid_i
        have hlu2_lt : ((dict.bimods[W.mids[i]!.1]!).orient W.mids[i]!.2).lu2 <
            ((dict.bimods[W.mids[i]!.1]!).orient W.mids[i]!.2).mLocal := by
          cases W.mids[i]!.2 <;> simp [BimodAtomSpec.orient, hu2, hv2]
        have hlv2_lt : ((dict.bimods[W.mids[i]!.1]!).orient W.mids[i]!.2).lv2 <
            ((dict.bimods[W.mids[i]!.1]!).orient W.mids[i]!.2).mLocal := by
          cases W.mids[i]!.2 <;> simp [BimodAtomSpec.orient, hu2, hv2]
        refine ⟨⟨?_, ?_⟩, fun j hj => ?_⟩
        · rw [← imu2, hm_agree _ hlu2_lt]; exact congrArg Fin.val hmPoles.2.2.1
        · rw [← imv2, hm_agree _ hlv2_lt]; exact congrArg Fin.val hmPoles.2.2.2.1
        · by_cases hjlt : j < i
          · exact hprev j hjlt
          · have : j = i := by omega
            subst this; exact hm_agree
  obtain ⟨⟨hpF1, hpF2⟩, hM_agree⟩ := hM_step W.mids.size (Nat.le_refl _)
  have hR_agree : ∀ x, x < CR.mLocal → lam (W.emb.rIntMap[x]!) = (colsR x).val := by
    intro x hx
    have ho := (hOwnR x (by simpa [hrISz] using hx)).2
    rcases ho with (ho | ⟨hxu, hpu⟩) | ⟨hxv, hpv⟩
    · dsimp only [lam]; rw [ho]
      have hne1 : W.mids.size + 1 ≠ 0 := by omega
      have hne2 : ¬ (W.mids.size + 1 ≤ W.mids.size) := by omega
      simp [colsSlot, hne1, hne2]
    · rw [hpu, hpF1, hxu, hPeq]; exact congrArg Fin.val hRu.symm
    · rw [hpv, hpF2, hxv, hPeq]; exact congrArg Fin.val hRv.symm
  -- Now apply `DCheck.CG.extCAux_complete (Conf.of18 cf) [] [] k lam`!
  have hL_ring_lt := capOrient_ring_lt dict.capsL[W.lIdx]! hlValid W.lTau
  have hR_ring_lt := capOrient_ring_lt dict.capsR[W.rIdx]! hrValid W.rTau
  rw [DCheck.extendsQ18_eq]; dsimp only [DCheck.extendsQ]
  rw [← extCAux_nil_eq_extAux]
  refine DCheck.CG.extCAux_complete (Conf.of18 cf) [] [] k lam hlam_lt ?_ ?_ cf.m #[] (by simp; rfl) (by simp)
  · intro a ha t ht
    dsimp only [Conf.of18] at ha ht ⊢
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 ht
    have hcov := (hCfCov a ha).1 idx hidx
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hcov
    rcases hcov with (hc | hc) | ⟨i, hi, hmc⟩
    · exact checkRingEdgeInSlot_spec W.emb.lIntMap W.emb.lRingMap CL.ringAdj CL.mLocal CL.nRing k a _
        lam colsL hlISz hL_agree (fun x hx tLoc htLoc => ⟨hL_ring_lt x hx tLoc htLoc,
          fun he => (hVL.1 x hx tLoc htLoc).2 rfl (Fin.ext (by
            have : (colFin (sliceCode CL.nRing (fun s => W.emb.lRingMap[s]!) k) tLoc).val =
              col (sliceCode CL.nRing (fun s => W.emb.lRingMap[s]!) k) tLoc := rfl
            exact this ▸ he))⟩) hc
    · exact checkRingEdgeInSlot_spec W.emb.rIntMap W.emb.rRingMap CR.ringAdj CR.mLocal CR.nRing k a _
        lam colsR hrISz hR_agree (fun x hx tLoc htLoc => ⟨hR_ring_lt x hx tLoc htLoc,
          fun he => (hVR.1 x hx tLoc htLoc).2 rfl (Fin.ext (by
            have : (colFin (sliceCode CR.nRing (fun s => W.emb.rRingMap[s]!) k) tLoc).val =
              col (sliceCode CR.nRing (fun s => W.emb.rRingMap[s]!) k) tLoc := rfl
            exact this ▸ he))⟩) hc
    · have hm_i := hMids i hi
      rcases hm_i with ⟨_, _, _, _, imSz, _, _, _, _, _, _⟩
      have hbValid_i : checkBimodAtomValid (dict.bimods[W.mids[i]!.1]!) = true := by
        simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
        have hmi : W.mids[i]!.1 < dict.bimods.size := by
          rw [getElem!_pos W.mids i hi]; exact hmIdx i hi
        rw [getElem!_pos dict.bimods _ hmi]
        exact hValid.1.2 _ hmi
      let Mo := (dict.bimods[W.mids[i]!.1]!).orient W.mids[i]!.2
      have hM_top_lt := bimodOrient_top_lt (dict.bimods[W.mids[i]!.1]!) hbValid_i W.mids[i]!.2
      have hM_bot_lt := bimodOrient_bot_lt (dict.bimods[W.mids[i]!.1]!) hbValid_i W.mids[i]!.2
      have hMV := (hMValid i hi).2.2.2.2
      rcases hmc with htop | hbot
      · exact checkRingEdgeInSlot_spec (W.emb.mIntMaps[i]!) (W.emb.mTopMaps[i]!) Mo.topAdj Mo.mLocal Mo.nTop k a _
          lam (colsM i) imSz (hM_agree i hi) (fun x hx tLoc htLoc => ⟨hM_top_lt x hx tLoc htLoc,
            fun he => (hMV.1 x hx tLoc htLoc).2 rfl (Fin.ext (by
              have : (colFin (sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k) tLoc).val =
                col (sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k) tLoc := rfl
              exact this ▸ he))⟩) htop
      · exact checkRingEdgeInSlot_spec (W.emb.mIntMaps[i]!) (W.emb.mBotMaps[i]!) Mo.botAdj Mo.mLocal Mo.nBot k a _
          lam (colsM i) imSz (hM_agree i hi) (fun x hx tLoc htLoc => ⟨hM_bot_lt x hx tLoc htLoc,
            fun he => (hMV.2.1 x hx tLoc htLoc).2 rfl (Fin.ext (by
              have : (colFin (sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k) tLoc).val =
                col (sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k) tLoc := rfl
              exact this ▸ he))⟩) hbot
  · intro a ha b hb hba
    dsimp only [Conf.of18] at ha hb ⊢
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 hb
    have hcov := (hCfCov a ha).2 idx hidx
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hcov
    rcases hcov with ((hge | hc) | hc) | ⟨i, hi, hmc⟩
    · omega
    · exact checkIntEdgeInSlot_spec W.emb.lIntMap CL.intAdj CL.mLocal a _ lam colsL hlISz hL_agree
        (fun x hx y hy hyx => (hVL.2 x hx y hy hyx).2 rfl) hc
    · exact checkIntEdgeInSlot_spec W.emb.rIntMap CR.intAdj CR.mLocal a _ lam colsR hrISz hR_agree
        (fun x hx y hy hyx => (hVR.2 x hx y hy hyx).2 rfl) hc
    · have hm_i := hMids i hi
      rcases hm_i with ⟨_, _, _, _, imSz, _, _, _, _, _, _⟩
      exact checkIntEdgeInSlot_spec (W.emb.mIntMaps[i]!) ((dict.bimods[W.mids[i]!.1]!).orient W.mids[i]!.2).intAdj
        ((dict.bimods[W.mids[i]!.1]!).orient W.mids[i]!.2).mLocal a _ lam (colsM i) imSz (hM_agree i hi)
        (fun x hx y hy hyx => ((hMValid i hi).2.2.2.2.2.2 x hx y hy hyx).2 rfl) hmc

/-! ### 8b. `BowtieJoin` (`BowtieWordSpec`) Diagonal Ear-Inversion -/

def earWitnessPair (c0 cn1 cp : Col4) : Col4 × Col4 :=
  if c0 == cn1 then
    let cu := (fin4List.find? (fun x => x != c0 && x != cp)).getD 0
    let cv := (fin4List.find? (fun x => x != c0 && x != cp && x != cu)).getD 0
    (cu, cv)
  else
    let d := (fin4List.find? (fun x => x != c0 && x != cn1 && x != cp)).getD 0
    (d, c0)

theorem earWitnessPair_check :
    Perm4.fin4All (fun c0 => Perm4.fin4All fun cn1 => Perm4.fin4All fun cp =>
      (cp == c0 || cp == cn1) ||
      (let (cu, cv) := earWitnessPair c0 cn1 cp
       (cu != cv) && (cu != c0) && (cu != cp) && (cv != cn1) && (cv != cp) &&
       Perm4.fin4All (fun x => x == cu || x == cv || x == c0 || x == cn1 || x == cp))) = true := by
  decide

theorem earWitnessPair_spec (c0 cn1 cp : Col4) (h0 : cp ≠ c0) (hn1 : cp ≠ cn1) :
    let (cu, cv) := earWitnessPair c0 cn1 cp
    cu ≠ cv ∧ cu ≠ c0 ∧ cu ≠ cp ∧ cv ≠ cn1 ∧ cv ≠ cp ∧
    ∀ x : Col4, x ≠ cu → x ≠ cv → x ≠ c0 → x ≠ cn1 → x = cp := by
  have h := (Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1 ((Perm4.fin4All_iff _).1
    earWitnessPair_check c0) cn1) cp
  have hb1 : (cp == c0) = false := bne_iff_ne.mpr h0 |> fun x => by simpa using x
  have hb2 : (cp == cn1) = false := bne_iff_ne.mpr hn1 |> fun x => by simpa using x
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Perm4.fin4All_iff] at h
  rcases h with (h_eq | h_eq) | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · exact absurd h_eq h0
  · exact absurd h_eq hn1
  · refine ⟨h1, h2, h3, h4, h5, fun x hx1 hx2 hx3 hx4 => ?_⟩
    rcases h6 x with (((h | h) | h) | h) | h
    · exact absurd h hx1
    · exact absurd h hx2
    · exact absurd h hx3
    · exact absurd h hx4
    · exact h

@[inline] def pinchMaskOfCap (C : CapAtomSpec) (tau : Bool) (arcCode : Nat) (cp : Col4) : Bool :=
  let n := (C.orient tau).nRing
  let c0 := colFin arcCode 0
  let cn1 := colFin arcCode (n - 1)
  if cp == c0 || cp == cn1 then false
  else
    let (cu, cv) := earWitnessPair c0 cn1 cp
    lookupCapOp C tau arcCode cu cv

structure BowtieWordSpec where
  rIdx1 : Nat
  tau1 : Bool
  rIdx2 : Nat
  tau2 : Bool
  rRingMap1 : Array Nat
  rIntMap1 : Array Nat
  rRingMap2 : Array Nat
  rIntMap2 : Array Nat
  pinchGlobal : Nat
  owner : Array (Nat × Nat)
deriving Inhabited, Repr

def checkCapEarStructure (C : CapAtomSpec) : Bool :=
  (3 ≤ C.mLocal) && (2 ≤ C.nRing) &&
  (C.poleU < 2) && (C.poleV < 2) && (C.poleU != C.poleV) &&
  (C.ringAdj[2]!).contains 0 && (C.ringAdj[2]!).contains (C.nRing - 1) &&
  (C.intAdj[2]!).contains C.poleU && (C.intAdj[2]!).contains C.poleV

def checkBowtieEmbed (dict : PrimeDict) (B : BowtieWordSpec) (cf : DCheck18.Conf) : Bool :=
  (B.rIdx1 < dict.capsR.size) && (B.rIdx2 < dict.capsR.size) &&
  (B.owner.size == cf.m) && (B.pinchGlobal < cf.m) &&
  (let C1 := dict.capsR[B.rIdx1]!
   let C2 := dict.capsR[B.rIdx2]!
   let C1o := C1.orient B.tau1
   let C2o := C2.orient B.tau2
   checkCapEarStructure C1 && checkCapEarStructure C2 &&
   (B.rRingMap1.size == C1o.nRing) && (B.rRingMap1.all (· < cf.r)) &&
   (B.rIntMap1.size == C1o.mLocal) && (B.rIntMap1.all (· < cf.m)) &&
   (B.rRingMap2.size == C2o.nRing) && (B.rRingMap2.all (· < cf.r)) &&
   (B.rIntMap2.size == C2o.mLocal) && (B.rIntMap2.all (· < cf.m)) &&
   (B.rIntMap1[2]! == B.pinchGlobal) && (B.rIntMap2[2]! == B.pinchGlobal) &&
   ((List.range (C1o.mLocal - 2)).all fun d =>
     let x := d + 2
     let g := B.rIntMap1[x]!
     B.owner[g]! == (0, x)) &&
   ((List.range (C2o.mLocal - 2)).all fun d =>
     let x := d + 2
     let g := B.rIntMap2[x]!
     (x == 2 && g == B.pinchGlobal) || (B.owner[g]! == (1, x))) &&
   ((List.range cf.m).all fun a =>
     let (s, x) := B.owner[a]!
     2 ≤ x && (if s == 0 then x < C1o.mLocal && B.rIntMap1[x]! == a
               else s == 1 && x < C2o.mLocal && B.rIntMap2[x]! == a)) &&
   ((List.range cf.m).all fun a =>
     (cf.ringAdj[a]!).all (fun t =>
       checkRingEdgeInSlotFrom 2 B.rIntMap1 B.rRingMap1 C1o.ringAdj a t ||
       checkRingEdgeInSlotFrom 2 B.rIntMap2 B.rRingMap2 C2o.ringAdj a t) &&
     (cf.intAdj[a]!).all (fun b => b ≥ a ||
       checkIntEdgeInSlotFrom 2 B.rIntMap1 C1o.intAdj a b ||
       checkIntEdgeInSlotFrom 2 B.rIntMap2 C2o.intAdj a b)))

def evalBowtieWord (dict : PrimeDict) (B : BowtieWordSpec) (k : Nat) : Bool :=
  let C1 := dict.capsR[B.rIdx1]!
  let C2 := dict.capsR[B.rIdx2]!
  let n1 := (C1.orient B.tau1).nRing
  let n2 := (C2.orient B.tau2).nRing
  let arc1 := sliceCode n1 (fun s => B.rRingMap1[s]!) k
  let arc2 := sliceCode n2 (fun s => B.rRingMap2[s]!) k
  fin4List.any fun cp =>
    pinchMaskOfCap C1 B.tau1 arc1 cp && pinchMaskOfCap C2 B.tau2 arc2 cp

private theorem pinchMaskOfCap_sound (C : CapAtomSpec) (hValid : checkCapAtomValid C = true)
    (hEar : checkCapEarStructure C = true) (tau : Bool) (arcCode : Nat) (cp : Col4)
    (hHit : pinchMaskOfCap C tau arcCode cp = true) :
    ∃ cols : Nat → Col4,
      cols 2 = cp ∧ CapValidCol (C.orient tau) [] [] arcCode cols := by
  unfold pinchMaskOfCap at hHit
  dsimp only at hHit
  split at hHit
  · cases hHit
  · rename_i hne
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
    have hspec := earWitnessPair_spec (colFin arcCode 0) (colFin arcCode ((C.orient tau).nRing - 1)) cp hne.1 hne.2
    generalize earWitnessPair (colFin arcCode 0) (colFin arcCode ((C.orient tau).nRing - 1)) cp = p at hspec hHit
    rcases p with ⟨cu, cv⟩
    obtain ⟨cols, hcu, hcv, hVC⟩ := lookupCapOp_sound C hValid tau arcCode cu cv hHit
    simp only [checkCapEarStructure, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hEar
    rcases hEar with ⟨⟨⟨⟨⟨⟨⟨⟨hm3, hn2⟩, hu2⟩, hv2⟩, huv⟩, hr0⟩, hrn1⟩, hiu⟩, hiv⟩
    have h0_mem : 0 ∈ (C.orient tau).ringAdj[2]! := by
      cases tau
      · simp [CapAtomSpec.orient]; exact Array.contains_iff_mem.1 hr0
      · simp only [CapAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [getElem!_map _ _ 2 (by simp only [checkCapAtomValid, Bool.and_eq_true, decide_eq_true_eq] at hValid; omega)]
        exact Array.mem_map.2 ⟨C.nRing - 1, Array.contains_iff_mem.1 hrn1, by omega⟩
    have hn1_mem : (C.orient tau).nRing - 1 ∈ (C.orient tau).ringAdj[2]! := by
      cases tau
      · simp [CapAtomSpec.orient]; exact Array.contains_iff_mem.1 hrn1
      · simp only [CapAtomSpec.orient, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [getElem!_map _ _ 2 (by simp only [checkCapAtomValid, Bool.and_eq_true, decide_eq_true_eq] at hValid; omega)]
        exact Array.mem_map.2 ⟨0, Array.contains_iff_mem.1 hr0, by omega⟩
    have hne0 : cols 2 ≠ colFin arcCode 0 :=
      Ne.symm ((hVC.1 2 (by cases tau <;> simp [CapAtomSpec.orient] <;> omega) 0 h0_mem).2 rfl)
    have hnen1 : cols 2 ≠ colFin arcCode ((C.orient tau).nRing - 1) :=
      Ne.symm ((hVC.1 2 (by cases tau <;> simp [CapAtomSpec.orient] <;> omega) _ hn1_mem).2 rfl)
    have hneu : cols 2 ≠ cu := by
      rw [← hcu]
      have hpu_lt : (C.orient tau).poleU < 2 := by cases tau <;> simp [CapAtomSpec.orient, hu2, hv2]
      have hmem : (C.orient tau).poleU ∈ (C.orient tau).intAdj[2]! := by
        cases tau
        · simp [CapAtomSpec.orient]; exact Array.contains_iff_mem.1 hiu
        · simp [CapAtomSpec.orient]; exact Array.contains_iff_mem.1 hiv
      exact Ne.symm ((hVC.2 2 (by cases tau <;> simp [CapAtomSpec.orient] <;> omega) _ hmem hpu_lt).2 rfl)
    have hnev : cols 2 ≠ cv := by
      rw [← hcv]
      have hpv_lt : (C.orient tau).poleV < 2 := by cases tau <;> simp [CapAtomSpec.orient, hu2, hv2]
      have hmem : (C.orient tau).poleV ∈ (C.orient tau).intAdj[2]! := by
        cases tau
        · simp [CapAtomSpec.orient]; exact Array.contains_iff_mem.1 hiv
        · simp [CapAtomSpec.orient]; exact Array.contains_iff_mem.1 hiu
      exact Ne.symm ((hVC.2 2 (by cases tau <;> simp [CapAtomSpec.orient] <;> omega) _ hmem hpv_lt).2 rfl)
    exact ⟨cols, hspec.2.2.2.2.2 (cols 2) hneu hnev hne0 hnen1, hVC⟩

theorem evalBowtieWord_imp_extendsQ (dict : PrimeDict) (B : BowtieWordSpec) (cf : DCheck18.Conf)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkBowtieEmbed dict B cf = true)
    (k : Nat) (hEval : evalBowtieWord dict B k = true) :
    DCheck18.extendsQ cf k = true := by
  simp only [checkBowtieEmbed, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true,
    List.all_eq_true, List.mem_range, beq_iff_eq, and_assoc] at hEmb
  obtain ⟨hr1, hr2, _, _, hEar1, hEar2, _, _,
    hi1Sz, _, _, _, hi2Sz, _, hP1, _, hOwn1, hOwn2, _, hCfCov⟩ := hEmb
  have hV1 : checkCapAtomValid dict.capsR[B.rIdx1]! = true := by
    simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
    rw [getElem!_pos dict.capsR _ hr1]; exact hValid.2 _ hr1
  have hV2 : checkCapAtomValid dict.capsR[B.rIdx2]! = true := by
    simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
    rw [getElem!_pos dict.capsR _ hr2]; exact hValid.2 _ hr2
  unfold evalBowtieWord at hEval
  dsimp only at hEval
  rw [List.any_eq_true] at hEval
  obtain ⟨cp, _, h12⟩ := hEval
  rw [Bool.and_eq_true] at h12
  obtain ⟨cols1, hc1, hVC1⟩ := pinchMaskOfCap_sound _ hV1 hEar1 B.tau1 _ cp h12.1
  obtain ⟨cols2, hc2, hVC2⟩ := pinchMaskOfCap_sound _ hV2 hEar2 B.tau2 _ cp h12.2
  let C1o := (dict.capsR[B.rIdx1]!).orient B.tau1
  let C2o := (dict.capsR[B.rIdx2]!).orient B.tau2
  let lam : Nat → Nat := fun a =>
    let (s, x) := B.owner[a]!
    if s == 0 then (cols1 x).val else (cols2 x).val
  have hlam_lt : ∀ a, lam a < 4 := fun a => by dsimp only [lam]; split <;> exact Fin.isLt _
  have h1_agree : ∀ x, 2 ≤ x → x < C1o.mLocal → lam (B.rIntMap1[x]!) = (cols1 x).val := by
    intro x hx2 hxm
    have ho := hOwn1 (x - 2) (by dsimp only [C1o] at hxm; omega)
    have hxeq : x - 2 + 2 = x := by omega
    rw [hxeq] at ho
    dsimp only [lam]; rw [ho]; simp
  have h2_agree : ∀ x, 2 ≤ x → x < C2o.mLocal → lam (B.rIntMap2[x]!) = (cols2 x).val := by
    intro x hx2 hxm
    have ho := hOwn2 (x - 2) (by dsimp only [C2o] at hxm; omega)
    have hxeq : x - 2 + 2 = x := by omega
    rw [hxeq] at ho
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
    rcases ho with ⟨rfl, hpg⟩ | ho
    · have hml1 : 3 ≤ (dict.capsR[B.rIdx1]!.orient B.tau1).mLocal := by
        simp only [checkCapEarStructure, Bool.and_eq_true, decide_eq_true_eq] at hEar1
        cases B.tau1 <;> simp [CapAtomSpec.orient] <;> omega
      have h0 := hOwn1 0 (by omega)
      rw [hpg, ← hP1]
      dsimp only [lam]; rw [h0]; simp [hc1, hc2]
    · have h10 : (1 == 0) = false := rfl
      dsimp only [lam]; rw [ho]; dsimp only; rw [h10]; rfl
  have h1_ring_lt := capOrient_ring_lt dict.capsR[B.rIdx1]! hV1 B.tau1
  have h2_ring_lt := capOrient_ring_lt dict.capsR[B.rIdx2]! hV2 B.tau2
  rw [DCheck.extendsQ18_eq]; dsimp only [DCheck.extendsQ]
  rw [← extCAux_nil_eq_extAux]
  refine DCheck.CG.extCAux_complete (Conf.of18 cf) [] [] k lam hlam_lt ?_ ?_ cf.m #[] (by simp; rfl) (by simp)
  · intro a ha t ht
    dsimp only [Conf.of18] at ha ht ⊢
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 ht
    have hcov := (hCfCov a ha).1 idx hidx
    rw [Bool.or_eq_true] at hcov
    rcases hcov with hc | hc
    · exact checkRingEdgeInSlotFrom_spec 2 B.rIntMap1 B.rRingMap1 C1o.ringAdj C1o.mLocal C1o.nRing k a _
        lam cols1 hi1Sz h1_agree (fun x hx tLoc htLoc => ⟨h1_ring_lt x hx tLoc htLoc,
          fun he => (hVC1.1 x hx tLoc htLoc).2 rfl (Fin.ext (by
            have : (colFin (sliceCode C1o.nRing (fun s => B.rRingMap1[s]!) k) tLoc).val =
              col (sliceCode C1o.nRing (fun s => B.rRingMap1[s]!) k) tLoc := rfl
            exact this ▸ he))⟩) hc
    · exact checkRingEdgeInSlotFrom_spec 2 B.rIntMap2 B.rRingMap2 C2o.ringAdj C2o.mLocal C2o.nRing k a _
        lam cols2 hi2Sz h2_agree (fun x hx tLoc htLoc => ⟨h2_ring_lt x hx tLoc htLoc,
          fun he => (hVC2.1 x hx tLoc htLoc).2 rfl (Fin.ext (by
            have : (colFin (sliceCode C2o.nRing (fun s => B.rRingMap2[s]!) k) tLoc).val =
              col (sliceCode C2o.nRing (fun s => B.rRingMap2[s]!) k) tLoc := rfl
            exact this ▸ he))⟩) hc
  · intro a ha b hb hba
    dsimp only [Conf.of18] at ha hb ⊢
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 hb
    have hcov := (hCfCov a ha).2 idx hidx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with (hge | hc) | hc
    · omega
    · exact checkIntEdgeInSlotFrom_spec 2 B.rIntMap1 C1o.intAdj C1o.mLocal a _ lam cols1 hi1Sz h1_agree
        (fun x hx y hy hyx => (hVC1.2 x hx y hy hyx).2 rfl) hc
    · exact checkIntEdgeInSlotFrom_spec 2 B.rIntMap2 C2o.intAdj C2o.mLocal a _ lam cols2 hi2Sz h2_agree
        (fun x hx y hy hyx => (hVC2.2 x hx y hy hyx).2 rfl) hc

/-! ### 8c. Marked `C`-Word Evaluation (`evalMarkedWord16`) -/

structure MarkedSlotArgs where
  lEqR : List (Nat × Nat)
  lEqI : List (Nat × Nat)
  mEqT : Array (List (Nat × Nat))
  mEqB : Array (List (Nat × Nat))
  mEqI : Array (List (Nat × Nat))
  rEqR : List (Nat × Nat)
  rEqI : List (Nat × Nat)
deriving Inhabited, Repr

@[inline] def evalMarkedCap (C : CapAtomSpec) (tau : Bool) (eqR eqI : List (Nat × Nat)) (arcCode : Nat) : PoleMask :=
  if eqR.isEmpty && eqI.isEmpty then lookupCapOp C tau arcCode
  else capHasExt (C.orient tau) eqR eqI arcCode

@[inline] def evalMarkedBimod (M : BimodAtomSpec) (tau : Bool) (eqT eqB eqI : List (Nat × Nat))
    (topCode botCode : Nat) : PoleTrans :=
  if eqT.isEmpty && eqB.isEmpty && eqI.isEmpty then lookupBimodOp M tau topCode botCode
  else bimodHasExt (M.orient tau) eqT eqB eqI topCode botCode

def evalMarkedWord16 (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs) (k : Nat) : Bool :=
  let CL := dict.capsL[W.lIdx]!
  let CR := dict.capsR[W.rIdx]!
  let nL := (CL.orient W.lTau).nRing
  let arcL := sliceCode nL (fun s => W.emb.lRingMap[s]!) k
  let initMask := evalMarkedCap CL W.lTau ms.lEqR ms.lEqI arcL
  let finalMask := (List.range W.mids.size).foldl (fun mask i =>
    let (mIdx, mTau) := W.mids[i]!
    let M := dict.bimods[mIdx]!
    let Mo := M.orient mTau
    let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
    let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
    applyTrans (evalMarkedBimod M mTau (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) mask) initMask
  let nR := (CR.orient W.rTau).nRing
  let arcR := sliceCode nR (fun s => W.emb.rRingMap[s]!) k
  pairContract finalMask (evalMarkedCap CR W.rTau ms.rEqR ms.rEqI arcR)

def checkContigRingArc (r : Nat) (ringMap : Array Nat) (nArc : Nat) : Bool :=
  (ringMap.size == nArc) &&
  (List.range nArc).all (fun s => ringMap[s]! < r) &&
  (List.range (nArc - 1)).all (fun s =>
    let u := ringMap[s]!
    let v := ringMap[s + 1]!
    v == (u + 1) % r || u == (v + 1) % r)

private theorem checkContigRingArc_proper (r : Nat) (ringMap : Array Nat) (nArc k : Nat)
    (hk : ∀ i, i < r → col k i ≠ col k ((i + 1) % r))
    (hc : checkContigRingArc r ringMap nArc = true) :
    isProperOpenArc nArc (sliceCode nArc (fun s => ringMap[s]!) k) = true := by
  simp only [checkContigRingArc, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc] at hc
  obtain ⟨_, hlt, hadj⟩ := hc
  apply isProperOpenArc_of_proper
  intro s hs
  rw [col_sliceCode _ _ _ s (by omega), col_sliceCode _ _ _ (s + 1) hs]
  rcases hadj s (by omega) with huv | hvu
  · rw [huv]; exact hk _ (hlt s (by omega))
  · rw [hvu]; exact (hk _ (hlt (s + 1) hs)).symm

def checkSlotRingCompat (cf : DCheck18.Conf) (eqR : List (Nat × Nat))
    (intMap ringMap : Array Nat) (mLocal : Nat)
    (slotRingAdj : Array (Array Nat)) (slotEqR : List (Nat × Nat)) : Bool :=
  (intMap.size == mLocal) &&
  (List.range mLocal).all fun x =>
    let a := intMap[x]!
    (a < cf.m) &&
    (slotRingAdj[x]!).all fun tLoc =>
      let t := ringMap[tLoc]!
      (cf.ringAdj[a]!).contains t &&
      (slotEqR.contains (tLoc, x) == eqR.contains (t, a))

def checkSlotIntCompat (cf : DCheck18.Conf) (eqI : List (Nat × Nat))
    (intMap : Array Nat) (mLocal : Nat)
    (slotIntAdj : Array (Array Nat)) (slotEqI : List (Nat × Nat)) : Bool :=
  (intMap.size == mLocal) &&
  (List.range mLocal).all fun x =>
    let a := intMap[x]!
    (a < cf.m) &&
    (slotIntAdj[x]!).all fun y =>
      (y ≥ x) ||
      (let b := intMap[y]!
       (b < cf.m) &&
       (cf.intAdj[a]!).contains b &&
       ((slotEqI.contains (y, x) || slotEqI.contains (x, y)) ==
        (eqI.contains (b, a) || eqI.contains (a, b))))

def checkMarkedWordEmbed (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (eqR eqI : List (Nat × Nat)) (cf : DCheck18.Conf) : Bool :=
  let emb := W.emb
  (W.lIdx < dict.capsL.size) &&
  (W.rIdx < dict.capsR.size) &&
  (W.mids.all fun p => p.1 < dict.bimods.size) &&
  (emb.mTopMaps.size == W.mids.size) &&
  (emb.mBotMaps.size == W.mids.size) &&
  (emb.mIntMaps.size == W.mids.size) &&
  (ms.mEqT.size == W.mids.size) &&
  (ms.mEqB.size == W.mids.size) &&
  (ms.mEqI.size == W.mids.size) &&
  (emb.polePairs.size == W.mids.size + 1) &&
  (let CL := (dict.capsL[W.lIdx]!).orient W.lTau
   let CR := (dict.capsR[W.rIdx]!).orient W.rTau
   checkContigRingArc cf.r emb.lRingMap CL.nRing &&
   checkContigRingArc cf.r emb.rRingMap CR.nRing &&
   checkSlotRingCompat cf eqR emb.lIntMap emb.lRingMap CL.mLocal CL.ringAdj ms.lEqR &&
   checkSlotIntCompat cf eqI emb.lIntMap CL.mLocal CL.intAdj ms.lEqI &&
   checkSlotRingCompat cf eqR emb.rIntMap emb.rRingMap CR.mLocal CR.ringAdj ms.rEqR &&
   checkSlotIntCompat cf eqI emb.rIntMap CR.mLocal CR.intAdj ms.rEqI &&
   (emb.lIntMap[CL.poleU]! == (emb.polePairs[0]!).1) &&
   (emb.lIntMap[CL.poleV]! == (emb.polePairs[0]!).2) &&
   (emb.rIntMap[CR.poleU]! == (emb.polePairs[W.mids.size]!).1) &&
   (emb.rIntMap[CR.poleV]! == (emb.polePairs[W.mids.size]!).2) &&
   ((List.range W.mids.size).all fun i =>
     let (mIdx, mTau) := W.mids[i]!
     let Mo := (dict.bimods[mIdx]!).orient mTau
     let tm := emb.mTopMaps[i]!
     let bm := emb.mBotMaps[i]!
     let im := emb.mIntMaps[i]!
     checkContigRingArc cf.r tm Mo.nTop &&
     checkContigRingArc cf.r bm Mo.nBot &&
     checkSlotRingCompat cf eqR im tm Mo.mLocal Mo.topAdj (ms.mEqT[i]!) &&
     checkSlotRingCompat cf eqR im bm Mo.mLocal Mo.botAdj (ms.mEqB[i]!) &&
     checkSlotIntCompat cf eqI im Mo.mLocal Mo.intAdj (ms.mEqI[i]!) &&
     (im[Mo.lu1]! == (emb.polePairs[i]!).1) &&
     (im[Mo.lv1]! == (emb.polePairs[i]!).2) &&
     (im[Mo.lu2]! == (emb.polePairs[i + 1]!).1) &&
     (im[Mo.lv2]! == (emb.polePairs[i + 1]!).2)))

private theorem slotRingCompat_pullback {n : Nat} (cf : DCheck18.Conf) (eqR : List (Nat × Nat))
    (ρ : Nat → Fin n) (c : Fin n → Fin 4) (lam : Fin cf.m → Fin 4)
    (hX : XCompat (Conf.of18 cf) eqR [] ρ c lam ∨ ∃ eqI, XCompat (Conf.of18 cf) eqR eqI ρ c lam)
    (g : Fin 4 → Fin 4) (hg : Function.Injective g) (kCan : Nat)
    (hkCol : ∀ t, t < cf.r → col kCan t = (g (c (ρ t))).val)
    (intMap ringMap : Array Nat) (mLocal nArc : Nat)
    (slotRingAdj : Array (Array Nat)) (slotEqR : List (Nat × Nat))
    (hContig : checkContigRingArc cf.r ringMap nArc = true)
    (hRC : checkSlotRingCompat cf eqR intMap ringMap mLocal slotRingAdj slotEqR = true)
    (hArcLt : ∀ x, x < mLocal → ∀ tLoc ∈ slotRingAdj[x]!, tLoc < nArc) :
    let globalCol : Nat → Col4 := fun a => if ha : a < cf.m then g (lam ⟨a, ha⟩) else 0
    ∀ x, x < mLocal → ∀ tLoc ∈ slotRingAdj[x]!,
      (slotEqR.contains (tLoc, x) = true →
        colFin (sliceCode nArc (fun s => ringMap[s]!) kCan) tLoc = globalCol (intMap[x]!)) ∧
      (slotEqR.contains (tLoc, x) = false →
        colFin (sliceCode nArc (fun s => ringMap[s]!) kCan) tLoc ≠ globalCol (intMap[x]!)) := by
  intro globalCol x hx tLoc htLoc
  have htLoc_lt := hArcLt x hx tLoc htLoc
  simp only [checkContigRingArc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc] at hContig
  have ht_lt : ringMap[tLoc]! < cf.r := hContig.2.1 tLoc htLoc_lt
  simp only [checkSlotRingCompat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range, beq_iff_eq, and_assoc] at hRC
  obtain ⟨hax, hrx⟩ := hRC.2 x hx
  obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 htLoc
  obtain ⟨hmem_cf, heq_c⟩ := hrx idx hidx
  have hat : ringAdjOf (Conf.of18 cf) ⟨intMap[x]!, hax⟩ (ringMap[(slotRingAdj[x]!)[idx]]!) = true :=
    decide_eq_true (Array.contains_iff_mem.1 hmem_cf)
  have hx1 : (eqR.contains (ringMap[(slotRingAdj[x]!)[idx]]!, intMap[x]!) = true →
      c (ρ (ringMap[(slotRingAdj[x]!)[idx]]!)) = lam ⟨intMap[x]!, hax⟩) ∧
      (eqR.contains (ringMap[(slotRingAdj[x]!)[idx]]!, intMap[x]!) = false →
      c (ρ (ringMap[(slotRingAdj[x]!)[idx]]!)) ≠ lam ⟨intMap[x]!, hax⟩) := by
    rcases hX with h | ⟨_, h⟩ <;> exact h.1 ⟨intMap[x]!, hax⟩ _ hat
  have hcol_eq : colFin (sliceCode nArc (fun s => ringMap[s]!) kCan) ((slotRingAdj[x]!)[idx]) =
      g (c (ρ (ringMap[(slotRingAdj[x]!)[idx]]!))) := by
    apply Fin.ext; show col (sliceCode nArc (fun s => ringMap[s]!) kCan) _ = _
    rw [col_sliceCode _ _ _ _ htLoc_lt, hkCol _ ht_lt]
  have hg_eq : globalCol (intMap[x]!) = g (lam ⟨intMap[x]!, hax⟩) := dif_pos hax
  rw [hcol_eq, hg_eq]
  exact ⟨fun hc => congrArg g (hx1.1 (heq_c ▸ hc)),
         fun hc hge => hx1.2 (heq_c ▸ hc) (hg hge)⟩

private theorem slotIntCompat_pullback {n : Nat} (cf : DCheck18.Conf) (eqR eqI : List (Nat × Nat))
    (ρ : Nat → Fin n) (c : Fin n → Fin 4) (lam : Fin cf.m → Fin 4)
    (hX : XCompat (Conf.of18 cf) eqR eqI ρ c lam)
    (g : Fin 4 → Fin 4) (hg : Function.Injective g)
    (intMap : Array Nat) (mLocal : Nat)
    (slotIntAdj : Array (Array Nat)) (slotEqI : List (Nat × Nat))
    (hIC : checkSlotIntCompat cf eqI intMap mLocal slotIntAdj slotEqI = true) :
    let globalCol : Nat → Col4 := fun a => if ha : a < cf.m then g (lam ⟨a, ha⟩) else 0
    ∀ x, x < mLocal → ∀ y ∈ slotIntAdj[x]!, y < x →
      ((slotEqI.contains (y, x) || slotEqI.contains (x, y)) = true →
        globalCol (intMap[y]!) = globalCol (intMap[x]!)) ∧
      ((slotEqI.contains (y, x) || slotEqI.contains (x, y)) = false →
        globalCol (intMap[y]!) ≠ globalCol (intMap[x]!)) := by
  intro globalCol x hx y hy hyx
  simp only [checkSlotIntCompat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true, List.mem_range, and_assoc] at hIC
  obtain ⟨hax, hix⟩ := hIC.2 x hx
  obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.1 hy
  have hiy := hix idx hidx
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hiy
  rcases hiy with hge | ⟨⟨hby, hmem_cf⟩, heq_c⟩
  · omega
  · have hab : intAdjOf (Conf.of18 cf) ⟨intMap[x]!, hax⟩ ⟨intMap[(slotIntAdj[x]!)[idx]]!, hby⟩ = true :=
      decide_eq_true (Array.contains_iff_mem.1 hmem_cf)
    have hx2 := hX.2 ⟨intMap[x]!, hax⟩ ⟨intMap[(slotIntAdj[x]!)[idx]]!, hby⟩ hab
    have hgx : globalCol (intMap[x]!) = g (lam ⟨intMap[x]!, hax⟩) := dif_pos hax
    have hgy : globalCol (intMap[(slotIntAdj[x]!)[idx]]!) = g (lam ⟨intMap[(slotIntAdj[x]!)[idx]]!, hby⟩) := dif_pos hby
    rw [hgx, hgy]
    exact ⟨fun hc => congrArg g (hx2.1 (heq_c ▸ hc)),
           fun hc hge' => hx2.2 (heq_c ▸ hc) (hg hge')⟩

private theorem evalMarkedCap_complete (C : CapAtomSpec) (hValid : checkCapAtomValid C = true)
    (tau : Bool) (eqR eqI : List (Nat × Nat)) (arcCode : Nat)
    (hProp : isProperOpenArc (C.orient tau).nRing arcCode = true)
    (cols : Nat → Col4) (hV : CapValidCol (C.orient tau) eqR eqI arcCode cols) :
    evalMarkedCap C tau eqR eqI arcCode (cols (C.orient tau).poleU) (cols (C.orient tau).poleV) = true := by
  unfold evalMarkedCap
  by_cases hem : (eqR.isEmpty && eqI.isEmpty) = true
  · rw [if_pos hem]
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hem
    rcases hem with ⟨rfl, rfl⟩
    have hn : (C.orient tau).nRing = C.nRing := by cases tau <;> simp [CapAtomSpec.orient]
    rw [hn] at hProp
    exact lookupCapOp_complete C hValid tau arcCode hProp cols hV
  · rw [if_neg hem]
    simp only [checkCapAtomValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hValid
    have hpu : (C.orient tau).poleU < (C.orient tau).mLocal := by
      cases tau <;> simp [CapAtomSpec.orient, hValid.2.1, hValid.2.2.1]
    have hpv : (C.orient tau).poleV < (C.orient tau).mLocal := by
      cases tau <;> simp [CapAtomSpec.orient, hValid.2.1, hValid.2.2.1]
    exact capHasExt_complete (C.orient tau) eqR eqI arcCode cols hV hpu hpv

private theorem evalMarkedBimod_complete (M : BimodAtomSpec) (hValid : checkBimodAtomValid M = true)
    (tau : Bool) (eqT eqB eqI : List (Nat × Nat)) (topCode botCode : Nat)
    (htP : isProperOpenArc (M.orient tau).nTop topCode = true)
    (hbP : isProperOpenArc (M.orient tau).nBot botCode = true)
    (cols : Nat → Col4) (hV : BimodValidCol (M.orient tau) eqT eqB eqI topCode botCode cols) :
    evalMarkedBimod M tau eqT eqB eqI topCode botCode
      (cols (M.orient tau).lu1) (cols (M.orient tau).lv1)
      (cols (M.orient tau).lu2) (cols (M.orient tau).lv2) = true := by
  unfold evalMarkedBimod
  by_cases hem : (eqT.isEmpty && eqB.isEmpty && eqI.isEmpty) = true
  · rw [if_pos hem]
    simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hem
    rcases hem with ⟨rfl, rfl, rfl⟩
    exact lookupBimodOp_complete M hValid tau topCode botCode htP hbP cols hV
  · rw [if_neg hem]
    simp only [checkBimodAtomValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hValid
    obtain ⟨_, _, hu1, hv1, hu2, hv2, _⟩ := hValid
    have h1 : (M.orient tau).lu1 < (M.orient tau).mLocal := by cases tau <;> simp [BimodAtomSpec.orient, hu1, hv1]
    have h2 : (M.orient tau).lv1 < (M.orient tau).mLocal := by cases tau <;> simp [BimodAtomSpec.orient, hu1, hv1]
    have h3 : (M.orient tau).lu2 < (M.orient tau).mLocal := by cases tau <;> simp [BimodAtomSpec.orient, hu2, hv2]
    have h4 : (M.orient tau).lv2 < (M.orient tau).mLocal := by cases tau <;> simp [BimodAtomSpec.orient, hu2, hv2]
    exact bimodHasExt_complete (M.orient tau) eqT eqB eqI topCode botCode cols hV h1 h2 h3 h4

theorem evalMarkedWord16_complete_XCompat {n : Nat} {T G : SphericalMap n} {ρ : Nat → Fin n}
    (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (eqR eqI : List (Nat × Nat)) (cf : DCheck18.Conf) (hr2 : 2 ≤ cf.r)
    (hValid : checkPrimeDictValid dict = true)
    (hMEmb : checkMarkedWordEmbed dict W ms eqR eqI cf = true)
    {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf (Conf.of18 cf)) (ringAdjOf (Conf.of18 cf)))
    {c : Fin n → Fin 4} (hc : ProperOff G.graph O.hole c) (lam : Fin cf.m → Fin 4)
    (hX : XCompat (Conf.of18 cf) eqR eqI ρ c lam) :
    evalMarkedWord16 dict W ms (canon cf.r (code (ringSeq ρ c) cf.r)) = true := by
  set kCan := canon cf.r (code (ringSeq ρ c) cf.r)
  obtain ⟨g, hg, heq⟩ := canon_rename cf.r (ringSeq ρ c) (ringSeq_lt ρ c)
  have hkCol : ∀ t, t < cf.r → col kCan t = (g (c (ρ t))).val := by
    intro t ht
    have e1 : (⟨ringSeq ρ c t % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c (ρ t) :=
      Fin.ext (Nat.mod_eq_of_lt (c (ρ t)).isLt)
    show col (canon cf.r (code (ringSeq ρ c) cf.r)) t = _
    rw [heq, col_code (fun t => (g ⟨ringSeq ρ c t % 4, Nat.mod_lt _ (by decide)⟩).val)
      (fun _ => Fin.isLt _) cf.r t ht]
    exact congrArg (fun x => (g x).val) e1
  have hkProp : ∀ i, i < cf.r → col kCan i ≠ col kCan ((i + 1) % cf.r) := by
    intro i hi
    rw [hkCol i hi, hkCol ((i + 1) % cf.r) (Nat.mod_lt _ (by omega))]
    intro h
    have hce : c (ρ i) = c (ρ ((i + 1) % cf.r)) := hg (Fin.ext h)
    by_cases hi1 : i + 1 < cf.r
    · rw [Nat.mod_eq_of_lt hi1] at hce; exact O.ring_proper hc i hce
    · rw [show (i + 1) % cf.r = 0 by rw [show i + 1 = cf.r by omega, Nat.mod_self]] at hce
      exact O.ring_proper_wrap hc i (by omega) hce
  simp only [checkMarkedWordEmbed, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true,
    List.all_eq_true, List.mem_range, beq_iff_eq, and_assoc] at hMEmb
  obtain ⟨hlIdx, hrIdx, hmIdx, _, _, _, _, _, _, _,
    hContL, hContR, hRCL, hICL, hRCR, hICR, hLPu, hLPv, hRPu, hRPv, hMids⟩ := hMEmb
  have hlValid : checkCapAtomValid dict.capsL[W.lIdx]! = true := by
    simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
    rw [getElem!_pos dict.capsL _ hlIdx]; exact hValid.1.1 _ hlIdx
  have hrValid : checkCapAtomValid dict.capsR[W.rIdx]! = true := by
    simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
    rw [getElem!_pos dict.capsR _ hrIdx]; exact hValid.2 _ hrIdx
  let globalCol : Nat → Col4 := fun a => if ha : a < cf.m then g (lam ⟨a, ha⟩) else 0
  let CL := (dict.capsL[W.lIdx]!).orient W.lTau
  let CR := (dict.capsR[W.rIdx]!).orient W.rTau
  have hLHit : evalMarkedCap dict.capsL[W.lIdx]! W.lTau ms.lEqR ms.lEqI
      (sliceCode CL.nRing (fun s => W.emb.lRingMap[s]!) kCan)
      (globalCol (W.emb.polePairs[0]!).1) (globalCol (W.emb.polePairs[0]!).2) = true := by
    rw [← hLPu, ← hLPv]
    exact evalMarkedCap_complete _ hlValid W.lTau ms.lEqR ms.lEqI _
      (checkContigRingArc_proper cf.r W.emb.lRingMap CL.nRing kCan hkProp hContL)
      (fun x => globalCol (W.emb.lIntMap[x]!))
      ⟨slotRingCompat_pullback cf eqR ρ c lam (Or.inr ⟨eqI, hX⟩) g hg kCan hkCol
        W.emb.lIntMap W.emb.lRingMap CL.mLocal CL.nRing CL.ringAdj ms.lEqR hContL hRCL
        (capOrient_ring_lt _ hlValid W.lTau),
       slotIntCompat_pullback cf eqR eqI ρ c lam hX g hg W.emb.lIntMap CL.mLocal CL.intAdj ms.lEqI hICL⟩
  have hRHit : evalMarkedCap dict.capsR[W.rIdx]! W.rTau ms.rEqR ms.rEqI
      (sliceCode CR.nRing (fun s => W.emb.rRingMap[s]!) kCan)
      (globalCol (W.emb.polePairs[W.mids.size]!).1) (globalCol (W.emb.polePairs[W.mids.size]!).2) = true := by
    rw [← hRPu, ← hRPv]
    exact evalMarkedCap_complete _ hrValid W.rTau ms.rEqR ms.rEqI _
      (checkContigRingArc_proper cf.r W.emb.rRingMap CR.nRing kCan hkProp hContR)
      (fun x => globalCol (W.emb.rIntMap[x]!))
      ⟨slotRingCompat_pullback cf eqR ρ c lam (Or.inr ⟨eqI, hX⟩) g hg kCan hkCol
        W.emb.rIntMap W.emb.rRingMap CR.mLocal CR.nRing CR.ringAdj ms.rEqR hContR hRCR
        (capOrient_ring_lt _ hrValid W.rTau),
       slotIntCompat_pullback cf eqR eqI ρ c lam hX g hg W.emb.rIntMap CR.mLocal CR.intAdj ms.rEqI hICR⟩
  have hChain : ∀ len, len ≤ W.mids.size →
      ((List.range len).foldl (fun mask i =>
        let (mIdx, mTau) := W.mids[i]!
        let M := dict.bimods[mIdx]!
        let Mo := M.orient mTau
        let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) kCan
        let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) kCan
        applyTrans (evalMarkedBimod M mTau (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) mask)
        (evalMarkedCap dict.capsL[W.lIdx]! W.lTau ms.lEqR ms.lEqI
          (sliceCode CL.nRing (fun s => W.emb.lRingMap[s]!) kCan)))
        (globalCol (W.emb.polePairs[len]!).1) (globalCol (W.emb.polePairs[len]!).2) = true := by
    intro len
    induction len with
    | zero => intro _; exact hLHit
    | succ len ih =>
        intro hle
        have hlen : len < W.mids.size := by omega
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [applyTrans_iff]
        refine ⟨globalCol (W.emb.polePairs[len]!).1, globalCol (W.emb.polePairs[len]!).2, ih (by omega), ?_⟩
        obtain ⟨hContT, hContB, hRCT, hRCB, hICM, imu1, imv1, imu2, imv2⟩ := hMids len hlen
        have hbValid_i : checkBimodAtomValid (dict.bimods[W.mids[len]!.1]!) = true := by
          simp only [checkPrimeDictValid, Bool.and_eq_true, Array.all_eq_true] at hValid
          have hmi : W.mids[len]!.1 < dict.bimods.size := by
            rw [getElem!_pos W.mids len hlen]; exact hmIdx len hlen
          rw [getElem!_pos dict.bimods _ hmi]; exact hValid.1.2 _ hmi
        let Mo := (dict.bimods[W.mids[len]!.1]!).orient W.mids[len]!.2
        rw [← imu1, ← imv1, ← imu2, ← imv2]
        exact evalMarkedBimod_complete _ hbValid_i W.mids[len]!.2 (ms.mEqT[len]!) (ms.mEqB[len]!) (ms.mEqI[len]!) _ _
          (checkContigRingArc_proper cf.r (W.emb.mTopMaps[len]!) Mo.nTop kCan hkProp hContT)
          (checkContigRingArc_proper cf.r (W.emb.mBotMaps[len]!) Mo.nBot kCan hkProp hContB)
          (fun x => globalCol ((W.emb.mIntMaps[len]!)[x]!))
          ⟨slotRingCompat_pullback cf eqR ρ c lam (Or.inr ⟨eqI, hX⟩) g hg kCan hkCol
            (W.emb.mIntMaps[len]!) (W.emb.mTopMaps[len]!) Mo.mLocal Mo.nTop Mo.topAdj (ms.mEqT[len]!) hContT hRCT
            (bimodOrient_top_lt _ hbValid_i W.mids[len]!.2),
           slotRingCompat_pullback cf eqR ρ c lam (Or.inr ⟨eqI, hX⟩) g hg kCan hkCol
            (W.emb.mIntMaps[len]!) (W.emb.mBotMaps[len]!) Mo.mLocal Mo.nBot Mo.botAdj (ms.mEqB[len]!) hContB hRCB
            (bimodOrient_bot_lt _ hbValid_i W.mids[len]!.2),
           slotIntCompat_pullback cf eqR eqI ρ c lam hX g hg
            (W.emb.mIntMaps[len]!) Mo.mLocal Mo.intAdj (ms.mEqI[len]!) hICM⟩
  unfold evalMarkedWord16
  dsimp only
  rw [pairContract_iff]
  exact ⟨_, _, hChain W.mids.size (Nat.le_refl _), hRHit⟩

/-! ## 9. Strict 16-Boolean Vector Memoization (`PoleVec16`), Kempe Closure (`runGoodFromInit`), & Verdicts -/

structure PoleVec16 where
  b00 : Bool
  b01 : Bool
  b02 : Bool
  b03 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b20 : Bool
  b21 : Bool
  b22 : Bool
  b23 : Bool
  b30 : Bool
  b31 : Bool
  b32 : Bool
  b33 : Bool
deriving DecidableEq, Repr, Inhabited

namespace PoleVec16

def zero : PoleVec16 :=
  ⟨false, false, false, false, false, false, false, false,
   false, false, false, false, false, false, false, false⟩

@[inline] def isZero (v : PoleVec16) : Bool :=
  !(v.b00 || v.b01 || v.b02 || v.b03 ||
    v.b10 || v.b11 || v.b12 || v.b13 ||
    v.b20 || v.b21 || v.b22 || v.b23 ||
    v.b30 || v.b31 || v.b32 || v.b33)

@[inline] def ofMask (m : PoleMask) : PoleVec16 :=
  ⟨m 0 0, m 0 1, m 0 2, m 0 3,
   m 1 0, m 1 1, m 1 2, m 1 3,
   m 2 0, m 2 1, m 2 2, m 2 3,
   m 3 0, m 3 1, m 3 2, m 3 3⟩

@[inline] def get (v : PoleVec16) (cu cv : Col4) : Bool :=
  match cu.val, cv.val with
  | 0, 0 => v.b00 | 0, 1 => v.b01 | 0, 2 => v.b02 | 0, _ => v.b03
  | 1, 0 => v.b10 | 1, 1 => v.b11 | 1, 2 => v.b12 | 1, _ => v.b13
  | 2, 0 => v.b20 | 2, 1 => v.b21 | 2, 2 => v.b22 | 2, _ => v.b23
  | _, 0 => v.b30 | _, 1 => v.b31 | _, 2 => v.b32 | _, _ => v.b33

theorem get_ofMask (m : PoleMask) (cu cv : Col4) : (ofMask m).get cu cv = m cu cv := by
  rcases cu with ⟨u, hu⟩; rcases cv with ⟨v, hv⟩
  match u, v with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | u + 4, _ => omega
  | _, v + 4 => omega

theorem get_zero (cu cv : Col4) : zero.get cu cv = false := by
  rcases cu with ⟨u, hu⟩; rcases cv with ⟨v, hv⟩
  match u, v with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl
  | u + 4, _ => omega
  | _, v + 4 => omega

theorem get_eq_false_of_isZero {v : PoleVec16} (hz : v.isZero = true) (cu cv : Col4) :
    v.get cu cv = false := by
  rcases v with ⟨b00, b01, b02, b03, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33⟩
  simp only [isZero, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
  rcases cu with ⟨u, hu⟩; rcases cv with ⟨w, hw⟩
  match u, w with
  | 0, 0 => exact hz.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  | 0, 1 => exact hz.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 0, 2 => exact hz.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 0, 3 => exact hz.1.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 0 => exact hz.1.1.1.1.1.1.1.1.1.1.1.2
  | 1, 1 => exact hz.1.1.1.1.1.1.1.1.1.1.2
  | 1, 2 => exact hz.1.1.1.1.1.1.1.1.1.2
  | 1, 3 => exact hz.1.1.1.1.1.1.1.1.2
  | 2, 0 => exact hz.1.1.1.1.1.1.1.2
  | 2, 1 => exact hz.1.1.1.1.1.1.2
  | 2, 2 => exact hz.1.1.1.1.1.2
  | 2, 3 => exact hz.1.1.1.1.2
  | 3, 0 => exact hz.1.1.1.2
  | 3, 1 => exact hz.1.1.2
  | 3, 2 => exact hz.1.2
  | 3, 3 => exact hz.2
  | u + 4, _ => omega
  | _, w + 4 => omega

@[inline] def step (v : PoleVec16) (mkTrans : Unit → PoleTrans) : PoleVec16 :=
  if v.isZero then zero
  else
    let T := mkTrans ()
    ofMask (applyTrans T v.get)

theorem get_step (v : PoleVec16) (mkTrans : Unit → PoleTrans) :
    (v.step mkTrans).get = applyTrans (mkTrans ()) v.get := by
  funext cu2 cv2
  unfold step
  by_cases hz : v.isZero = true
  · rw [if_pos hz, get_zero]
    symm; rw [Bool.eq_false_iff]; intro h
    rw [applyTrans_iff] at h
    obtain ⟨cu1, cv1, h1, _⟩ := h
    rw [get_eq_false_of_isZero hz cu1 cv1] at h1; cases h1
  · rw [if_neg hz, get_ofMask]

@[inline] def contract (v : PoleVec16) (mkRight : Unit → PoleMask) : Bool :=
  if v.isZero then false
  else
    let mR := mkRight ()
    pairContract v.get mR

theorem contract_eq (v : PoleVec16) (mkRight : Unit → PoleMask) :
    v.contract mkRight = pairContract v.get (mkRight ()) := by
  unfold contract
  by_cases hz : v.isZero = true
  · rw [if_pos hz]
    symm; rw [Bool.eq_false_iff]; intro h
    rw [pairContract_iff] at h
    obtain ⟨cu, cv, h1, _⟩ := h
    rw [get_eq_false_of_isZero hz cu cv] at h1; cases h1
  · rw [if_neg hz]

end PoleVec16

def evalGluingWordVec (dict : PrimeDict) (W : GluingWordSpec) (k : Nat) : Bool :=
  let CL := dict.capsL[W.lIdx]!
  let CR := dict.capsR[W.rIdx]!
  let nL := (CL.orient W.lTau).nRing
  let arcL := sliceCode nL (fun s => W.emb.lRingMap[s]!) k
  let initVec := PoleVec16.ofMask (lookupCapOp CL W.lTau arcL)
  let finalVec := (List.range W.mids.size).foldl (fun vec i =>
    vec.step fun () =>
      let (mIdx, mTau) := W.mids[i]!
      let M := dict.bimods[mIdx]!
      let Mo := M.orient mTau
      let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
      let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
      lookupBimodOp M mTau topCode botCode) initVec
  finalVec.contract fun () =>
    let nR := (CR.orient W.rTau).nRing
    let arcR := sliceCode nR (fun s => W.emb.rRingMap[s]!) k
    lookupCapOp CR W.rTau arcR

theorem evalGluingWordVec_eq (dict : PrimeDict) (W : GluingWordSpec) (k : Nat) :
    evalGluingWordVec dict W k = evalGluingWord dict W k := by
  unfold evalGluingWordVec evalGluingWord
  dsimp only
  rw [PoleVec16.contract_eq]
  congr 1
  have hfold : ∀ (l : List Nat) (v : PoleVec16) (m : PoleMask),
      v.get = m →
      (l.foldl (fun vec i =>
        vec.step fun () =>
          let (mIdx, mTau) := W.mids[i]!
          let M := dict.bimods[mIdx]!
          let Mo := M.orient mTau
          let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
          let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
          lookupBimodOp M mTau topCode botCode) v).get =
      l.foldl (fun mask i =>
        let (mIdx, mTau) := W.mids[i]!
        let M := dict.bimods[mIdx]!
        let Mo := M.orient mTau
        let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
        let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
        applyTrans (lookupBimodOp M mTau topCode botCode) mask) m := by
    intro l
    induction l with
    | nil => intro v m hvm; exact hvm
    | cons i ls ih =>
        intro v m hvm
        simp only [List.foldl_cons]
        apply ih
        rw [PoleVec16.get_step, hvm]
  exact hfold (List.range W.mids.size) _ _ (funext fun cu => funext fun cv => PoleVec16.get_ofMask _ cu cv)

def evalMarkedWord16Vec (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs) (k : Nat) : Bool :=
  let CL := dict.capsL[W.lIdx]!
  let CR := dict.capsR[W.rIdx]!
  let nL := (CL.orient W.lTau).nRing
  let arcL := sliceCode nL (fun s => W.emb.lRingMap[s]!) k
  let initVec := PoleVec16.ofMask (evalMarkedCap CL W.lTau ms.lEqR ms.lEqI arcL)
  let finalVec := (List.range W.mids.size).foldl (fun vec i =>
    vec.step fun () =>
      let (mIdx, mTau) := W.mids[i]!
      let M := dict.bimods[mIdx]!
      let Mo := M.orient mTau
      let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
      let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
      evalMarkedBimod M mTau (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) initVec
  finalVec.contract fun () =>
    let nR := (CR.orient W.rTau).nRing
    let arcR := sliceCode nR (fun s => W.emb.rRingMap[s]!) k
    evalMarkedCap CR W.rTau ms.rEqR ms.rEqI arcR

theorem evalMarkedWord16Vec_eq (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs) (k : Nat) :
    evalMarkedWord16Vec dict W ms k = evalMarkedWord16 dict W ms k := by
  unfold evalMarkedWord16Vec evalMarkedWord16
  dsimp only
  rw [PoleVec16.contract_eq]
  congr 1
  have hfold : ∀ (l : List Nat) (v : PoleVec16) (m : PoleMask),
      v.get = m →
      (l.foldl (fun vec i =>
        vec.step fun () =>
          let (mIdx, mTau) := W.mids[i]!
          let M := dict.bimods[mIdx]!
          let Mo := M.orient mTau
          let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
          let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
          evalMarkedBimod M mTau (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) v).get =
      l.foldl (fun mask i =>
        let (mIdx, mTau) := W.mids[i]!
        let M := dict.bimods[mIdx]!
        let Mo := M.orient mTau
        let topCode := sliceCode Mo.nTop (fun s => (W.emb.mTopMaps[i]!)[s]!) k
        let botCode := sliceCode Mo.nBot (fun s => (W.emb.mBotMaps[i]!)[s]!) k
        applyTrans (evalMarkedBimod M mTau (ms.mEqT[i]!) (ms.mEqB[i]!) (ms.mEqI[i]!) topCode botCode) mask) m := by
    intro l
    induction l with
    | nil => intro v m hvm; exact hvm
    | cons i ls ih =>
        intro v m hvm
        simp only [List.foldl_cons]
        apply ih
        rw [PoleVec16.get_step, hvm]
  exact hfold (List.range W.mids.size) _ _ (funext fun cu => funext fun cv => PoleVec16.get_ofMask _ cu cv)

/-- Kempe closure loop starting from any verified `initGood` array (replacing `ks.map (extendsQ cf)`). -/
def runGoodFromInit (mt : Array (Array (Array Nat))) (r : Nat) (initGood : Array Bool) : Array Bool := Id.run do
  let ks := ringColourings r
  let N := ks.size
  let index := Ref.mkIndex ks
  let mut good : Array Bool := initGood
  let ext := (good.filter id).size
  let mut reached := ext
  let mut prog : Array Nat := Array.replicate (3 * N) 0
  let mut depth := 0
  for _ in [0:N + 1] do
    let (prog', new) := Ref.iLoopT mt r ks index good prog
    prog := prog'
    if new.isEmpty then break
    good := Ref.setLoop new good
    reached := reached + new.size
    depth := depth + 1
  return good

theorem runGoodFromInit_sound (mt : Array (Array (Array Nat))) (cf : DCheck.Conf)
    (initGood : Array Bool) (hsz0 : initGood.size = (ringColourings cf.r).size)
    (hInit : ∀ j : Nat, j < (ringColourings cf.r).size →
      initGood[j]! = true → GoodT mt cf (ringColourings cf.r)[j]!) :
    ∀ j : Nat, (runGoodFromInit mt cf.r initGood)[j]! = true →
      GoodT mt cf (ringColourings cf.r)[j]! := by
  have hI := S1.mkIndex_spec (ringColourings cf.r)
  unfold runGoodFromInit
  refine S1.forIn_range_bind 0 ((ringColourings cf.r).size + 1) _ _ _
    (fun _ (st : Array Bool × Nat × Array Nat × Nat) =>
      S1T.OuterInv mt cf (ringColourings cf.r) st.1 st.2.1 st.2.2.1)
    (fun (res : Array Bool) => ∀ j : Nat, res[j]! = true → GoodT mt cf (ringColourings cf.r)[j]!)
    ?_ (fun x hx => hx.2.1) ?_
  · refine ⟨hsz0, fun j hj => ?_, Nat.le_refl _, ?_⟩
    · dsimp only at hj
      by_cases hjs : j < (ringColourings cf.r).size
      · exact hInit j hjs hj
      · rw [getElem!_neg _ j (by rw [hsz0]; omega)] at hj; cases hj
    · intro i th _ _ _ q hq
      rw [S1.replicate_zero_get] at hq; omega
  · intro _ ⟨good, reached, prog, depth⟩ _ _ ⟨hsz, hG, hcnt, hP⟩
    dsimp only at hsz hG hcnt hP ⊢
    have hit := S1T.iLoop_spec cf (ringColourings cf.r) (Ref.mkIndex (ringColourings cf.r)) good prog hI hG hP
    generalize Ref.iLoopT mt cf.r (ringColourings cf.r) (Ref.mkIndex (ringColourings cf.r)) good prog = res at hit ⊢
    obtain ⟨p', new⟩ := res
    obtain ⟨hP', hN, hPw⟩ := hit
    dsimp only at hP' hN hPw ⊢
    split
    · simp only [S1.stepOK_done]; exact hG
    · simp only [S1.stepOK_yield]
      have hs := S1.setFold_spec new.toList good hPw
        (fun j hj => ⟨by have := (hN j hj).1; omega, (hN j hj).2.1⟩)
      rw [S1.setLoop_eq]
      refine ⟨by rw [hs.1, hsz], fun j hj => ?_, ?_, hP'⟩
      · rcases hs.2.2 j hj with h | h
        · exact hG j h
        · exact (hN j h).2.2
      · show reached + new.size ≤ S1.countTrue (List.foldl (fun g i => g.set! i true) good new.toList)
        rw [hs.2.1, Array.length_toList]
        have hcnt' : reached ≤ S1.countTrue good := hcnt
        omega

/-- Top-level compositional `D`-reducibility checker for linear gluing words (`574` words). -/
def tangleDReducible (dict : PrimeDict) (W : GluingWordSpec) (r : Nat) : Bool :=
  let ks := ringColourings r
  let initGood := ks.map (evalGluingWordVec dict W)
  let good := runGoodFromInit (matchTableN 10) r initGood
  (List.range ks.size).all fun i => good[i]!

/-- Top-level compositional `D`-reducibility checker for `BowtieJoin` words (`6` words). -/
def bowtieDReducible (dict : PrimeDict) (B : BowtieWordSpec) (r : Nat) : Bool :=
  let ks := ringColourings r
  let initGood := ks.map (evalBowtieWord dict B)
  let good := runGoodFromInit (matchTableN 10) r initGood
  (List.range ks.size).all fun i => good[i]!

/-- Top-level compositional `C`-reducibility checker (`359` `C` & `C_merge` words). -/
def tangleCReducible (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs) (r : Nat) : Bool :=
  let ks := ringColourings r
  let initGood := ks.map (evalGluingWordVec dict W)
  let good := runGoodFromInit (matchTableN 10) r initGood
  (List.range ks.size).all fun i => good[i]! || !(evalMarkedWord16Vec dict W ms ks[i]!)

theorem tangleDReducible_good (dict : PrimeDict) (W : GluingWordSpec) (cf : DCheck18.Conf)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkWordEmbed dict W cf = true)
    (hD : tangleDReducible dict W cf.r = true)
    {k : Nat} (hk : k ∈ ringColourings cf.r) :
    GoodT (matchTableN 10) (Conf.of18 cf) k := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hk
  have e := getElem!_pos (ringColourings cf.r) i hi
  rw [← e]
  unfold tangleDReducible at hD
  dsimp only at hD
  rw [List.all_eq_true] at hD
  have hgood := hD i (List.mem_range.2 hi)
  apply runGoodFromInit_sound (matchTableN 10) (Conf.of18 cf) _ (by simp; rfl) _ i hgood
  intro j hjs hj
  dsimp only [Conf.of18] at hjs ⊢
  have hjs' : j < ((ringColourings cf.r).map (evalGluingWordVec dict W)).size := by simpa using hjs
  rw [getElem!_pos _ j hjs', Array.getElem_map, evalGluingWordVec_eq] at hj
  have hext := evalGluingWord_imp_extendsQ dict W cf hValid hEmb _ hj
  rw [DCheck.extendsQ18_eq] at hext
  rw [getElem!_pos (ringColourings cf.r) j hjs]
  exact GoodT.base _ hext

theorem bowtieDReducible_good (dict : PrimeDict) (B : BowtieWordSpec) (cf : DCheck18.Conf)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkBowtieEmbed dict B cf = true)
    (hD : bowtieDReducible dict B cf.r = true)
    {k : Nat} (hk : k ∈ ringColourings cf.r) :
    GoodT (matchTableN 10) (Conf.of18 cf) k := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hk
  have e := getElem!_pos (ringColourings cf.r) i hi
  rw [← e]
  unfold bowtieDReducible at hD
  dsimp only at hD
  rw [List.all_eq_true] at hD
  have hgood := hD i (List.mem_range.2 hi)
  apply runGoodFromInit_sound (matchTableN 10) (Conf.of18 cf) _ (by simp; rfl) _ i hgood
  intro j hjs hj
  dsimp only [Conf.of18] at hjs ⊢
  have hjs' : j < ((ringColourings cf.r).map (evalBowtieWord dict B)).size := by simpa using hjs
  rw [getElem!_pos _ j hjs', Array.getElem_map] at hj
  have hext := evalBowtieWord_imp_extendsQ dict B cf hValid hEmb _ hj
  rw [DCheck.extendsQ18_eq] at hext
  rw [getElem!_pos (ringColourings cf.r) j hjs]
  exact GoodT.base _ hext

theorem tangleCReducible_good (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (cf : DCheck18.Conf)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkWordEmbed dict W cf = true)
    (hC : tangleCReducible dict W ms cf.r = true)
    {k : Nat} (hk : k ∈ ringColourings cf.r)
    (hextX : evalMarkedWord16 dict W ms k = true) :
    GoodT (matchTableN 10) (Conf.of18 cf) k := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hk
  have e := getElem!_pos (ringColourings cf.r) i hi
  rw [← e] at hextX ⊢
  unfold tangleCReducible at hC
  dsimp only at hC
  rw [List.all_eq_true] at hC
  have h := hC i (List.mem_range.2 hi)
  rw [evalMarkedWord16Vec_eq, hextX, Bool.not_true, Bool.or_false] at h
  apply runGoodFromInit_sound (matchTableN 10) (Conf.of18 cf) _ (by simp; rfl) _ i h
  intro j hjs hj
  dsimp only [Conf.of18] at hjs ⊢
  have hjs' : j < ((ringColourings cf.r).map (evalGluingWordVec dict W)).size := by simpa using hjs
  rw [getElem!_pos _ j hjs', Array.getElem_map, evalGluingWordVec_eq] at hj
  have hext := evalGluingWord_imp_extendsQ dict W cf hValid hEmb _ hj
  rw [DCheck.extendsQ18_eq] at hext
  rw [getElem!_pos (ringColourings cf.r) j hjs]
  exact GoodT.base _ hext

/-! ## 10. End-to-End `SphericalMap` & `PlaneMap` 4-Colorability Bridge -/

structure TangleDEntry where
  poolId : Nat
  cf : DCheck18.Conf
  hr2 : 2 ≤ cf.r
  hr : cf.r ≤ 19
  hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true
  hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false
  hGood : ∀ k, k ∈ ringColourings cf.r → GoodT (matchTableN 10) (Conf.of18 cf) k

theorem TangleDEntry.colorable {n : Nat} (e : TangleDEntry) {T : SphericalMap n}
    (h : OccursW e.cf T) (IH : SmallerColorable T) : T.graph.Colorable 4 := by
  obtain ⟨G, ρ, ι, O, hlt⟩ := h
  obtain ⟨cG⟩ := IH n G (by rw [natCard_support_eq, natCard_support_eq]; exact hlt)
  let c : Fin n → Fin 4 := fun x => cG x
  have hc : ProperOff G.graph O.hole c := fun _ _ huv _ _ => cG.valid huv
  have hprop : ∀ i, i < e.cf.r →
      col (code (ringSeq ρ c) e.cf.r) i ≠ col (code (ringSeq ρ c) e.cf.r) ((i + 1) % e.cf.r) := by
    intro i hi
    rw [col_code _ (ringSeq_lt ρ c) _ _ hi,
        col_code _ (ringSeq_lt ρ c) _ _ (Nat.mod_lt _ (by have := e.hr2; omega))]
    simp only [ringSeq]
    intro heq
    by_cases hi1 : i + 1 < e.cf.r
    · rw [Nat.mod_eq_of_lt hi1] at heq; exact O.ring_proper hc i (Fin.ext heq)
    · rw [show (i + 1) % e.cf.r = 0 by rw [show i + 1 = e.cf.r by have := e.hr2; omega, Nat.mod_self]] at heq
      exact O.ring_proper_wrap hc i (by omega) (Fin.ext heq)
  have hmem : canon e.cf.r (code (ringSeq ρ c) e.cf.r) ∈ ringColourings e.cf.r :=
    canon_mem e.cf.r _ e.hr2 hprop (code_lt _ (ringSeq_lt ρ c) _)
  exact ConfigOccW.colorable_of_goodT 10 (by decide) (Conf.of18 e.cf)
    (by show e.cf.r < 2 * 10; have := e.hr; omega) e.hsym e.hloop O hc (e.hGood _ hmem)

/-- Checker for the 6 irreducible `Pure_D` buried-hub radial wheels (`11, 20, 99, 104, 108, 240`). -/
def wheelDReducible (cf : DCheck18.Conf) : Bool :=
  let ks := ringColourings cf.r
  let initGood := ks.map (DCheck18.extendsQ cf)
  let good := runGoodFromInit (matchTableN 10) cf.r initGood
  (List.range ks.size).all fun i => good[i]!

def mkWheelDEntry (poolId : Nat) (cf : DCheck18.Conf)
    (hD : wheelDReducible cf = true)
    (hr2 : 2 ≤ cf.r) (hr : cf.r ≤ 19)
    (hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true)
    (hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false) : TangleDEntry where
  poolId := poolId
  cf := cf
  hr2 := hr2
  hr := hr
  hsym := hsym
  hloop := hloop
  hGood := fun k hk => by
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hk
    have e := getElem!_pos (ringColourings cf.r) i hi
    rw [← e]
    unfold wheelDReducible at hD
    dsimp only at hD
    rw [List.all_eq_true] at hD
    have hgood := hD i (List.mem_range.2 hi)
    apply runGoodFromInit_sound (matchTableN 10) (Conf.of18 cf) _ (by simp; rfl) _ i hgood
    intro j hjs hj
    dsimp only [Conf.of18] at hjs ⊢
    have hjs' : j < ((ringColourings cf.r).map (DCheck18.extendsQ cf)).size := by simpa using hjs
    rw [getElem!_pos _ j hjs', Array.getElem_map] at hj
    have hj' : DCheck.extendsQ (Conf.of18 cf) (ringColourings cf.r)[j] = true := by
      rwa [← DCheck.extendsQ18_eq]
    rw [getElem!_pos (ringColourings cf.r) j hjs]
    exact GoodT.base _ hj'

structure TangleCEntry where
  poolId : Nat
  cf : DCheck18.Conf
  eqR : List (Nat × Nat)
  eqI : List (Nat × Nat)
  lbl : List Nat
  hadm : admissibleX (Conf.of18 cf) eqR eqI lbl = true
  hr2 : 2 ≤ cf.r
  hr : cf.r ≤ 19
  hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true
  hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false
  hrr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r
  hGoodX : ∀ {n : Nat} {T G : SphericalMap n} {ρ : Nat → Fin n} {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf (Conf.of18 cf)) (ringAdjOf (Conf.of18 cf)))
    {c : Fin n → Fin 4}, ProperOff G.graph O.hole c → ∀ lam : Fin cf.m → Fin 4,
    XCompat (Conf.of18 cf) eqR eqI ρ c lam →
    GoodT (matchTableN 10) (Conf.of18 cf) (canon cf.r (code (ringSeq ρ c) cf.r))

def OccursTangleCX {n : Nat} (e : TangleCEntry) (T : SphericalMap n) : Prop :=
  ∃ (G : SphericalMap n) (ρ : Nat → Fin n) (ι : Fin e.cf.m → Fin n),
    ConfigOccW T G e.cf.r e.cf.m ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)) ∧
    OccExact T e.cf.r ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)) ∧
    XRingSimple e.eqR e.cf.r ρ

def OccursTangleCXF {n : Nat} (e : TangleCEntry) (T : SphericalMap n) : Prop :=
  ∃ (G : SphericalMap n) (ρ : Nat → Fin n) (ι : Fin e.cf.m → Fin n),
    ConfigOccW T G e.cf.r e.cf.m ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)) ∧
    OccExact T e.cf.r ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)) ∧
    NbrInj e.cf.r ρ (ringAdjOf (Conf.of18 e.cf)) ∧
    ApexFacts T e.cf.r ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf))

theorem TangleCEntry.colorable_of_loopFree {n : Nat} (e : TangleCEntry) {T G : SphericalMap n}
    {ρ : Nat → Fin n} {ι : Fin e.cf.m → Fin n}
    (O : ConfigOccW T G e.cf.r e.cf.m ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)))
    (hex : OccExact T e.cf.r ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)))
    (hlab : XLoopFree (Conf.of18 e.cf) e.eqR e.eqI ρ ι G) (IH : SmallerColorable T) :
    T.graph.Colorable 4 := by
  obtain ⟨T', π, hcard, hGe, hR, hI⟩ :=
    ConfigOccW.contract_reducer_of (Conf.of18 e.cf) e.eqR e.eqI e.lbl e.hadm e.hloop e.hrr O hex
      hlab (fun H _ hle hne => contract_subgraph T H hle hne)
  obtain ⟨col⟩ := IH n T' hcard
  have hc : ProperOff G.graph O.hole (fun x => col (π x)) :=
    fun _ _ huv _ _ => col.valid (hGe _ _ huv)
  have hX : XCompat (Conf.of18 e.cf) e.eqR e.eqI ρ (fun x => col (π x)) (fun a => col (π (ι a))) :=
    ⟨fun a t hat => ⟨fun h => congrArg col ((hR a t hat).1 h).symm,
                     fun h => (col.valid ((hR a t hat).2 h)).symm⟩,
     fun a b hab => ⟨fun h => congrArg col ((hI a b hab).1 h),
                     fun h => col.valid ((hI a b hab).2 h)⟩⟩
  exact ConfigOccW.colorable_of_goodT 10 (by decide) (Conf.of18 e.cf)
    (by show e.cf.r < 2 * 10; have := e.hr; omega) e.hsym e.hloop O hc
    (e.hGoodX O hc _ hX)

theorem TangleCEntry.colorable {n : Nat} (e : TangleCEntry) {T : SphericalMap n}
    (h : OccursTangleCX e T) (IH : SmallerColorable T) : T.graph.Colorable 4 := by
  obtain ⟨G, ρ, ι, O, hex, hs⟩ := h
  exact e.colorable_of_loopFree O hex
    (ConfigOccW.xGraph_labels _ e.eqR e.eqI e.lbl e.hadm e.hloop O hs) IH

structure TangleCEntryF extends TangleCEntry where
  hfold : foldSafeX (Conf.of18 cf) eqR eqI lbl = true

theorem TangleCEntryF.colorable {n : Nat} (e : TangleCEntryF) {T : SphericalMap n}
    (htri : T.Triangulated) (h : OccursTangleCXF e.toTangleCEntry T) (IH : SmallerColorable T) :
    T.graph.Colorable 4 := by
  by_contra hcol
  have hns : NoSep T := ClaimGlue.MinimalCounterexample.noSep ⟨hcol, IH⟩ htri
  obtain ⟨G, ρ, ι, O, hex, hNI, hA⟩ := h
  exact hcol (e.toTangleCEntry.colorable_of_loopFree O hex
    (ConfigOccW.xGraph_labels_fold _ e.eqR e.eqI e.lbl e.hadm e.hfold e.hloop O hex hNI
      (commonNbr_of_apex hns hex hA) htri (ClaimGlue.MinimalCounterexample.noShortSep ⟨hcol, IH⟩)) IH)

structure TangleCEntryM where
  poolId : Nat
  cf : DCheck18.Conf
  eqR : List (Nat × Nat)
  eqI : List (Nat × Nat)
  lbl : List Nat
  hadmM : admissibleXM (Conf.of18 cf) eqR eqI lbl = true
  hr2 : 2 ≤ cf.r
  hr : cf.r ≤ 19
  hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true
  hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false
  hrr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r
  hGoodX : ∀ {n : Nat} {T G : SphericalMap n} {ρ : Nat → Fin n} {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf (Conf.of18 cf)) (ringAdjOf (Conf.of18 cf)))
    {c : Fin n → Fin 4}, ProperOff G.graph O.hole c → ∀ lam : Fin cf.m → Fin 4,
    XCompat (Conf.of18 cf) eqR eqI ρ c lam →
    GoodT (matchTableN 10) (Conf.of18 cf) (canon cf.r (code (ringSeq ρ c) cf.r))

def OccursTangleCXM {n : Nat} (e : TangleCEntryM) (T : SphericalMap n) : Prop :=
  ∃ (G : SphericalMap n) (ρ : Nat → Fin n) (ι : Fin e.cf.m → Fin n),
    ConfigOccW T G e.cf.r e.cf.m ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)) ∧
    OccExact T e.cf.r ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)) ∧
    RingCoh (Conf.of18 e.cf) e.eqR e.lbl ρ ∧
    RingD1 (Conf.of18 e.cf) e.eqR e.lbl ρ ∧
    NoClassChord T (Conf.of18 e.cf) e.eqR e.lbl ρ

theorem TangleCEntryM.colorable_of_loopFree {n : Nat} (e : TangleCEntryM) {T G : SphericalMap n}
    {ρ : Nat → Fin n} {ι : Fin e.cf.m → Fin n}
    (O : ConfigOccW T G e.cf.r e.cf.m ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)))
    (hex : OccExact T e.cf.r ρ ι (intAdjOf (Conf.of18 e.cf)) (ringAdjOf (Conf.of18 e.cf)))
    (hlab : XLoopFree (Conf.of18 e.cf) e.eqR e.eqI ρ ι G) (IH : SmallerColorable T) :
    T.graph.Colorable 4 := by
  obtain ⟨T', π, hcard, hGe, hR, hI⟩ :=
    ConfigOccW.contract_reducer_ofM (Conf.of18 e.cf) e.eqR e.eqI e.hloop e.hrr O hex hlab
      (fun H _ hle hne => contract_subgraph T H hle hne)
  obtain ⟨col⟩ := IH n T' hcard
  have hc : ProperOff G.graph O.hole (fun x => col (π x)) :=
    fun _ _ huv _ _ => col.valid (hGe _ _ huv)
  have hX : XCompat (Conf.of18 e.cf) e.eqR e.eqI ρ (fun x => col (π x)) (fun a => col (π (ι a))) :=
    ⟨fun a t hat => ⟨fun h => congrArg col ((hR a t hat).1 h).symm,
                     fun h => (col.valid ((hR a t hat).2 h)).symm⟩,
     fun a b hab => ⟨fun h => congrArg col ((hI a b hab).1 h),
                     fun h => col.valid ((hI a b hab).2 h)⟩⟩
  exact ConfigOccW.colorable_of_goodT 10 (by decide) (Conf.of18 e.cf)
    (by show e.cf.r < 2 * 10; have := e.hr; omega) e.hsym e.hloop O hc
    (e.hGoodX O hc _ hX)

theorem TangleCEntryM.colorable {n : Nat} (e : TangleCEntryM) {T : SphericalMap n}
    (h : OccursTangleCXM e T) (IH : SmallerColorable T) : T.graph.Colorable 4 := by
  obtain ⟨G, ρ, ι, O, hex, hcoh, hD1, hch⟩ := h
  exact e.colorable_of_loopFree O hex
    (ConfigOccW.xGraph_labels_merge _ e.eqR e.eqI e.lbl e.hadmM e.hloop O hcoh hD1 hch) IH

/-- Smart constructors turning a verified tangle certificate into `TangleDEntry` / `TangleCEntry` / `TangleCEntryM`. -/
def mkLinearDEntry (poolId : Nat) (dict : PrimeDict) (W : GluingWordSpec) (cf : DCheck18.Conf)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkWordEmbed dict W cf = true)
    (hD : tangleDReducible dict W cf.r = true)
    (hr2 : 2 ≤ cf.r) (hr : cf.r ≤ 19)
    (hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true)
    (hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false) : TangleDEntry :=
  ⟨poolId, cf, hr2, hr, hsym, hloop, fun _ hk => tangleDReducible_good dict W cf hValid hEmb hD hk⟩

def mkBowtieDEntry (poolId : Nat) (dict : PrimeDict) (B : BowtieWordSpec) (cf : DCheck18.Conf)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkBowtieEmbed dict B cf = true)
    (hD : bowtieDReducible dict B cf.r = true)
    (hr2 : 2 ≤ cf.r) (hr : cf.r ≤ 19)
    (hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true)
    (hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false) : TangleDEntry :=
  ⟨poolId, cf, hr2, hr, hsym, hloop, fun _ hk => bowtieDReducible_good dict B cf hValid hEmb hD hk⟩

def mkLinearCEntry (poolId : Nat) (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (cf : DCheck18.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkWordEmbed dict W cf = true)
    (hMEmb : checkMarkedWordEmbed dict W ms eqR eqI cf = true)
    (hC : tangleCReducible dict W ms cf.r = true)
    (hadm : admissibleX (Conf.of18 cf) eqR eqI lbl = true)
    (hr2 : 2 ≤ cf.r) (hr : cf.r ≤ 19)
    (hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true)
    (hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false)
    (hrr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r) : TangleCEntry where
  poolId := poolId
  cf := cf
  eqR := eqR
  eqI := eqI
  lbl := lbl
  hadm := hadm
  hr2 := hr2
  hr := hr
  hsym := hsym
  hloop := hloop
  hrr := hrr
  hGoodX := fun {n T G ρ ι} O {c} hc lam hX => by
    have hprop : ∀ i, i < cf.r →
        col (code (ringSeq ρ c) cf.r) i ≠ col (code (ringSeq ρ c) cf.r) ((i + 1) % cf.r) := by
      intro i hi
      rw [col_code _ (ringSeq_lt ρ c) _ _ hi,
          col_code _ (ringSeq_lt ρ c) _ _ (Nat.mod_lt _ (by omega))]
      simp only [ringSeq]; intro heq
      by_cases hi1 : i + 1 < cf.r
      · rw [Nat.mod_eq_of_lt hi1] at heq; exact O.ring_proper hc i (Fin.ext heq)
      · rw [show (i + 1) % cf.r = 0 by rw [show i + 1 = cf.r by omega, Nat.mod_self]] at heq
        exact O.ring_proper_wrap hc i (by omega) (Fin.ext heq)
    have hmem : canon cf.r (code (ringSeq ρ c) cf.r) ∈ ringColourings cf.r :=
      canon_mem cf.r _ hr2 hprop (code_lt _ (ringSeq_lt ρ c) _)
    have hextX := evalMarkedWord16_complete_XCompat dict W ms eqR eqI cf hr2 hValid hMEmb O hc lam hX
    exact tangleCReducible_good dict W ms cf hValid hEmb hC hmem hextX

def mkLinearCEntryM (poolId : Nat) (dict : PrimeDict) (W : GluingWordSpec) (ms : MarkedSlotArgs)
    (cf : DCheck18.Conf) (eqR eqI : List (Nat × Nat)) (lbl : List Nat)
    (hValid : checkPrimeDictValid dict = true)
    (hEmb : checkWordEmbed dict W cf = true)
    (hMEmb : checkMarkedWordEmbed dict W ms eqR eqI cf = true)
    (hC : tangleCReducible dict W ms cf.r = true)
    (hadmM : admissibleXM (Conf.of18 cf) eqR eqI lbl = true)
    (hr2 : 2 ≤ cf.r) (hr : cf.r ≤ 19)
    (hsym : ∀ a b, intAdjOf (Conf.of18 cf) a b = true → intAdjOf (Conf.of18 cf) b a = true)
    (hloop : ∀ a, intAdjOf (Conf.of18 cf) a a = false)
    (hrr : ∀ a, a < cf.m → ∀ t ∈ cf.ringAdj[a]!, t < cf.r) : TangleCEntryM where
  poolId := poolId
  cf := cf
  eqR := eqR
  eqI := eqI
  lbl := lbl
  hadmM := hadmM
  hr2 := hr2
  hr := hr
  hsym := hsym
  hloop := hloop
  hrr := hrr
  hGoodX := fun {n T G ρ ι} O {c} hc lam hX => by
    have hprop : ∀ i, i < cf.r →
        col (code (ringSeq ρ c) cf.r) i ≠ col (code (ringSeq ρ c) cf.r) ((i + 1) % cf.r) := by
      intro i hi
      rw [col_code _ (ringSeq_lt ρ c) _ _ hi,
          col_code _ (ringSeq_lt ρ c) _ _ (Nat.mod_lt _ (by omega))]
      simp only [ringSeq]; intro heq
      by_cases hi1 : i + 1 < cf.r
      · rw [Nat.mod_eq_of_lt hi1] at heq; exact O.ring_proper hc i (Fin.ext heq)
      · rw [show (i + 1) % cf.r = 0 by rw [show i + 1 = cf.r by omega, Nat.mod_self]] at heq
        exact O.ring_proper_wrap hc i (by omega) (Fin.ext heq)
    have hmem : canon cf.r (code (ringSeq ρ c) cf.r) ∈ ringColourings cf.r :=
      canon_mem cf.r _ hr2 hprop (code_lt _ (ringSeq_lt ρ c) _)
    have hextX := evalMarkedWord16_complete_XCompat dict W ms eqR eqI cf hr2 hValid hMEmb O hc lam hX
    exact tangleCReducible_good dict W ms cf hValid hEmb hC hmem hextX

/-- Complete unavoidable-set registry covering all four strata: `D`, simple-ring `C`, fold-safe `CF`,
    and merged-class `CM` (`C_merge`). -/
structure TangleRegistry where
  D : List TangleDEntry
  C : List TangleCEntry
  CF : List TangleCEntryF
  CM : List TangleCEntryM

def TangleRegistry.Contains {n : Nat} (R : TangleRegistry) (T : SphericalMap n) : Prop :=
  (∃ e ∈ R.D, OccursW e.cf T) ∨
  (∃ e ∈ R.C, OccursTangleCX e T) ∨
  (∃ e ∈ R.CF, OccursTangleCXF e.toTangleCEntry T) ∨
  (∃ e ∈ R.CM, OccursTangleCXM e T)

def UnavoidableTangle (R : TangleRegistry) : Prop :=
  ∀ (m : Nat) (T : SphericalMap m), Internally6 T → R.Contains T

theorem four_color_of_unavoidable_tangle (R : TangleRegistry) (hU : UnavoidableTangle R)
    {n : Nat} (M : SphericalMap n) : M.graph.Colorable 4 := by
  refine four_color_of_smaller_gate (fun m T hm hconn htri hdeg IH => ?_) M
  by_contra hcol
  have hT : MinimalCounterexample T := ⟨hcol, IH⟩
  have hOcc := hU m T (ClaimGlue.MinimalCounterexample.internally6 hT hm hconn htri hdeg)
  rcases hOcc with ⟨e, _, h⟩ | ⟨e, _, h⟩ | ⟨e, _, h⟩ | ⟨e, _, h⟩
  · exact hcol (e.colorable h IH)
  · exact hcol (e.colorable h IH)
  · exact hcol (e.colorable htri h IH)
  · exact hcol (e.colorable h IH)

theorem four_color_of_unavoidable_tangle_planeMap (R : TangleRegistry) (hU : UnavoidableTangle R)
    {n : Nat} (M : PlaneMap n) : M.graph.Colorable 4 :=
  four_color_of_unavoidable_tangle R hU (SphericalMap.ofPlaneMap M)

end TangleEngine
