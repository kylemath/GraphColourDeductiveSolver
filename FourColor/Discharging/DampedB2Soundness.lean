import DampedB2Core
import EmbWitnessPure
import DischargingPure
import DischargingData633

/-!
# DampedB2Soundness: Complete Deductive Soundness of `DampedB2Core`

Connects the unified 1-root damped-envelope verifier (`DampedB2Core`) 100% deductively to:
1. `DischargingPure.buildOutAllPure` & `DischargingPure.buildInSectorPure` (`compileOutRules_sound`
   and `compileInBuckets_sound` over `rules66.toList`),
2. **Pairwise Mutex-Clique Envelope Soundness (`buildMutexCliques_eval`, `buildMutexCliques_mutex`,
   `evalInSec_le_maxRuleW`, `dampedLeafCheck_sound`)**: proves that rules within each mutex clique
   cannot fire simultaneously on any concrete 2-ball assignment `v`, that `narrowInSec` and
   `initNarrowInSec` preserve both `AtMostOneFires v` and exact `evalBrs v`, and hence that
   `sumCliquesMax` soundly upper-bounds total incoming sector charge,
3. **Unified `verifyB2Node_sound`** (`checkRootB2` from `[5..9]^{5d}` + `checkGaugeCheckpoint`),
   routing every canonical positive-charge `(link, α)` either directly to a verified 2-ball
   `seedK3` patch `.E eid` or via dihedral symmetry `.G gid rot isRev` to a verified gauge
   checkpoint, eliminating `SpokeCoverTree` completely,
4. `EmbWitnessPure.verifyEmbPure` on `activeCfgs633` (`checkOneEmbTrie_sound`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace DampedB2Core

open DischargingExec DischargingPure EmbWitnessPure

/-! ## 1. `BEq` Soundness on Nested `Nat`/`Bool`/`Prod`/`List` (`Init`-only) & `BinTrie` Lookup -/

theorem eq_of_beq_iv {a b : Iv} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  change (Nat.beq a1 b1 && Nat.beq a2 b2) = true at h
  rw [Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

theorem eq_of_beq_condiv {a b : CondIv} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  change (Nat.beq a1 b1 && (Nat.beq a2 b2 && Nat.beq a3 b3)) = true at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, Nat.eq_of_beq_eq_true h.2.2]

theorem eq_of_beq_list {α : Type} [BEq α] (helem : ∀ {x y : α}, (x == y) = true → x = y) :
    ∀ {xs ys : List α}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      change (x == y && (xs == ys)) = true at h
      rw [Bool.and_eq_true] at h
      rw [helem h.1, eq_of_beq_list helem h.2]

theorem eq_of_beq_outRules {a b : List OutRule} (h : (a == b) = true) : a = b := by
  refine eq_of_beq_list (fun {x y} hxy => ?_) h
  rcases x with ⟨w1, c1⟩; rcases y with ⟨w2, c2⟩
  change (Nat.beq w1 w2 && (c1 == c2)) = true at hxy
  rw [Bool.and_eq_true] at hxy
  rw [Nat.eq_of_beq_eq_true hxy.1, eq_of_beq_list eq_of_beq_condiv hxy.2]

theorem eq_of_beq_inRule {x y : InRule} (h : (x == y) = true) : x = y := by
  rcases x with ⟨w1, b1⟩; rcases y with ⟨w2, b2⟩
  change (Nat.beq w1 w2 && (b1 == b2)) = true at h
  rw [Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, eq_of_beq_list (eq_of_beq_list eq_of_beq_condiv) h.2]

theorem eq_of_beq_secBuckets {a b : List SecBuckets} (h : (a == b) = true) : a = b := by
  refine eq_of_beq_list (fun {x y} hxy => ?_) h
  rcases x with ⟨r5, r6, r7, r8⟩; rcases y with ⟨s5, s6, s7, s8⟩
  change ((r5 == s5) && ((r6 == s6) && ((r7 == s7) && (r8 == s8)))) = true at hxy
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hxy
  rw [eq_of_beq_list eq_of_beq_inRule hxy.1,
      eq_of_beq_list eq_of_beq_inRule hxy.2.1,
      eq_of_beq_list eq_of_beq_inRule hxy.2.2.1,
      eq_of_beq_list eq_of_beq_inRule hxy.2.2.2]

theorem shiftLeft_one_eq_pow2 (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem buildTrieAux_drop {α : Type} (dflt : α) :
    ∀ (dep : Nat) (xs : List α), (buildTrieAux dflt dep xs).2 = xs.drop (2 ^ dep)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | dep + 1, xs => by
      unfold buildTrieAux
      have h1 := buildTrieAux_drop dflt dep xs
      have h2 := buildTrieAux_drop dflt dep (buildTrieAux dflt dep xs).2
      dsimp only
      rw [h2, h1, List.drop_drop, Nat.pow_succ]
      congr 1; omega

theorem lookupTrie_buildTrieAux {α : Type} (dflt : α) :
    ∀ (dep : Nat) (xs : List α) (idx : Nat), idx < 2 ^ dep →
      lookupTrie dflt (buildTrieAux dflt dep xs).1 (halvesOf dep) idx = xs.getD idx dflt
  | 0, [], idx, h => by
      have : idx = 0 := by omega
      subst this; rfl
  | 0, x :: xs, idx, h => by
      have : idx = 0 := by omega
      subst this; rfl
  | dep + 1, xs, idx, h => by
      unfold buildTrieAux halvesOf lookupTrie
      rw [shiftLeft_one_eq_pow2]
      by_cases hlt : idx < 2 ^ dep
      · have hb : Nat.blt idx (2 ^ dep) = true := Nat.blt_eq.mpr hlt
        simp only [hb, ite_true]
        exact lookupTrie_buildTrieAux dflt dep xs idx hlt
      · have hb : Nat.blt idx (2 ^ dep) = false :=
          Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [lookupTrie_buildTrieAux dflt dep (buildTrieAux dflt dep xs).2 (idx - 2 ^ dep)
              (by rw [Nat.pow_succ] at h; omega)]
        rw [buildTrieAux_drop]
        unfold List.getD
        rw [List.getElem?_drop, show 2 ^ dep + (idx - 2 ^ dep) = idx by omega]

/-! ## 2. Box Semantics, Pairwise Mutex-Clique Envelope, & `cp3Nat` Monotonicity -/

def valAt (d : Nat) (link : List Nat) (α : Nat → Nat) (k : Nat) : Nat :=
  if k < d then link.getD k 5
  else if k < 2 * d then α (100 + (k - d))
  else if k < 5 * d then α (200 + (k - 2 * d))
  else 5

def evalCondIv (v : Nat → Nat) : List CondIv → Bool
  | [] => true
  | (k, lo, hi) :: rest =>
      if Nat.ble lo (v k) && Nat.ble (v k) hi then evalCondIv v rest else false

def evalBrs (v : Nat → Nat) : List (List CondIv) → Bool
  | [] => false
  | cs :: rest => if evalCondIv v cs then true else evalBrs v rest

def evalOutList (v : Nat → Nat) : List OutRule → Nat
  | [] => 0
  | (w, cs) :: rest => (if evalCondIv v cs then w else 0) + evalOutList v rest

def evalInSec (v : Nat → Nat) : List InRule → Nat
  | [] => 0
  | (w, brs) :: rest => (if evalBrs v brs then w else 0) + evalInSec v rest

def evalAllInSmall (v : Nat → Nat) : List (List InRule) → Nat
  | [] => 0
  | s :: rest => evalInSec v s + evalAllInSmall v rest

def evalLargeSuffix (d : Nat) (v : Nat → Nat) (aiFull : List (List InRule)) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, j =>
      min (evalInSec v (aiFull.getD j []))
        (cp3Nat (v ((j + d - 1) % d) - 5) (v j - 5) (v ((j + 1) % d) - 5)) +
      evalLargeSuffix d v aiFull r (j + 1)

def inBox (v : Nat → Nat) (box : List Iv) : Prop :=
  ∀ k, (getIv box k).1 ≤ v k ∧ v k ≤ (getIv box k).2

theorem getIv_nil (k : Nat) : getIv [] k = (0, 100) := rfl

theorem getIv_eq_getD : ∀ (box : List Iv) (k : Nat), getIv box k = box.getD k (0, 100)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => getIv_eq_getD xs k

theorem getIv_append_left : ∀ (a b : List Iv) (k : Nat), k < a.length → getIv (a ++ b) k = getIv a k
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, b, k + 1, h => getIv_append_left xs b k (by simp at h; omega)

theorem getIv_append_right : ∀ (a b : List Iv) (k : Nat), a.length ≤ k →
    getIv (a ++ b) k = getIv b (k - a.length)
  | [], b, k, _ => by simp
  | _ :: _, _, 0, h => by simp at h
  | _ :: xs, b, k + 1, h => by
      simp only [List.cons_append, getIv, List.length_cons]
      rw [getIv_append_right xs b k (by simp at h; omega)]
      congr 1; omega

theorem getIv_setIv : ∀ (box : List Iv) (x : Nat) (iv : Iv) (k : Nat),
    x < box.length → getIv (setIv x iv box) k = if k = x then iv else getIv box k
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, iv, 0, _ => by simp [setIv, getIv]
  | _ :: _, 0, iv, k + 1, _ => by simp [setIv, getIv]
  | _ :: _, x + 1, iv, 0, _ => by simp [setIv, getIv]
  | _ :: xs, x + 1, iv, k + 1, h => by
      simp only [setIv, getIv, Nat.add_right_cancel_iff]
      exact getIv_setIv xs x iv k (by simp at h; omega)

theorem setIv_length : ∀ (box : List Iv) (x : Nat) (iv : Iv), (setIv x iv box).length = box.length
  | [], _, _ => by simp [setIv]
  | _ :: _, 0, _ => rfl
  | _ :: xs, x + 1, iv => by simp [setIv, setIv_length xs x iv]

theorem condForced_sound {v : Nat → Nat} {box : List Iv} (hbox : inBox v box) :
    ∀ cs : List CondIv, condForced box cs = true → evalCondIv v cs = true
  | [], _ => rfl
  | (k, clo, chi) :: rest, h => by
      unfold condForced at h
      rcases hbk : getIv box k with ⟨blo, bhi⟩
      rw [hbk] at h
      dsimp only at h
      by_cases hc : (Nat.ble clo blo && Nat.ble bhi chi) = true
      · simp only [hc, ite_true] at h
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc
        have hvk := hbox k
        rw [hbk] at hvk
        have hv1 : Nat.ble clo (v k) = true := Nat.ble_eq.mpr (by omega)
        have hv2 : Nat.ble (v k) chi = true := Nat.ble_eq.mpr (by omega)
        simp only [evalCondIv, hv1, hv2, Bool.and_self, ite_true]
        exact condForced_sound hbox rest h
      · have hcf : (Nat.ble clo blo && Nat.ble bhi chi) = false := Bool.eq_false_iff.mpr hc
        simp [hcf] at h

/-- Value-level dihedral 2-ball coordinate pullback (box-independent semantics of `dihB2Coord`). -/
def dihB2CoordV (d rot : Nat) (isRev : Bool) (v : Nat → Nat) (k : Nat) : Option Nat :=
  if Nat.blt k d then
    some (dihIdxFast d rot isRev k)
  else if Nat.blt k (2 * d) then
    let i := k - d
    let i' :=
      if isRev then dihIdxFast d rot true (if Nat.beq (i + 1) d then 0 else i + 1)
      else dihIdxFast d rot false i
    some (d + i')
  else if Nat.blt k (5 * d) then
    let (i, r) := divMod3Fast (k - 2 * d)
    let ni := dihIdxFast d rot isRev i
    if !isRev then
      some (2 * d + 3 * ni + r)
    else
      let L := v ni
      if Nat.ble 6 L && Nat.ble L 8 && Nat.blt (r + 5) L then
        some (2 * d + 3 * ni + (L - 6 - r))
      else none
  else none

/-- Concrete dihedral pullback evaluation of `cs : List CondIv` on `v` at `(rot, isRev)`. -/
def evalCondIvDihV (d rot : Nat) (isRev : Bool) (v : Nat → Nat) : List CondIv → Bool
  | [] => true
  | (k, clo, chi) :: rest =>
      match dihB2CoordV d rot isRev v k with
      | none => false
      | some tk =>
          if Nat.ble clo (v tk) && Nat.ble (v tk) chi then
            evalCondIvDihV d rot isRev v rest
          else false

theorem dihB2Coord_eq_V {d rot : Nat} {isRev : Bool} {v : Nat → Nat} {box : List Iv}
    (hbox : ∀ k < d, (getIv box k).1 ≤ v k ∧ v k ≤ (getIv box k).2)
    {k tk : Nat} (hrot : rot < d) (_hd : 0 < d)
    (h : dihB2Coord d rot isRev box k = some tk) :
    dihB2CoordV d rot isRev v k = some tk := by
  unfold dihB2Coord at h
  unfold dihB2CoordV
  by_cases h1 : Nat.blt k d = true
  · simp only [h1, ite_true] at h ⊢; exact h
  · have h1f : Nat.blt k d = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ite_false] at h ⊢
    by_cases h2 : Nat.blt k (2 * d) = true
    · simp only [h2, ite_true] at h ⊢; exact h
    · have h2f : Nat.blt k (2 * d) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ite_false] at h ⊢
      by_cases h3 : Nat.blt k (5 * d) = true
      · simp only [h3, ite_true] at h ⊢
        rcases hdm : divMod3Fast (k - 2 * d) with ⟨i, r⟩
        rw [hdm] at h
        dsimp only at h ⊢
        cases isRev
        · simp only [Bool.not_false, ite_true] at h ⊢; exact h
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
          have hk5 : k < 5 * d := Nat.blt_eq.mp h3
          have hk2 : 2 * d ≤ k := Nat.le_of_not_lt fun hlt => h2 (Nat.blt_eq.mpr hlt)
          have hdmSpec : ∀ n, (divMod3Fast n).1 * 3 + (divMod3Fast n).2 = n := by
            intro n
            induction n using Nat.strongRecOn with
            | ind n ih =>
              match n with
              | 0 => rfl
              | 1 => rfl
              | 2 => rfl
              | m + 3 =>
                unfold divMod3Fast
                have h := ih m (by omega)
                dsimp only
                omega
          have hiLt : i < d := by
            have := hdmSpec (k - 2 * d)
            rw [hdm] at this; dsimp only at this; omega
          have hniLt : dihIdxFast d rot true i < d := by
            unfold dihIdxFast; simp only [ite_true]
            by_cases h0 : Nat.beq i 0 = true
            · simp [h0, hrot]
            · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ite_false]
              by_cases hle : Nat.ble i rot = true
              · simp only [hle, ite_true]; omega
              · simp only [Bool.eq_false_iff.mpr hle, Bool.false_eq_true, ite_false]
                have : rot < i := Nat.lt_of_not_ge fun hc => hle (Nat.ble_eq.mpr hc)
                omega
          rcases hsp : getIv box (dihIdxFast d rot true i) with ⟨splo, sphi⟩
          rw [hsp] at h
          dsimp only at h
          by_cases hcond : (Nat.beq splo sphi && Nat.ble 6 splo && Nat.ble splo 8 && Nat.blt (r + 5) splo) = true
          · simp only [hcond, ite_true] at h
            simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hcond
            have hv := hbox (dihIdxFast d rot true i) hniLt
            rw [hsp] at hv
            have hvEq : v (dihIdxFast d rot true i) = splo := by omega
            rw [hvEq]
            have hcond' : (Nat.ble 6 splo && Nat.ble splo 8 && Nat.blt (r + 5) splo) = true := by
              simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
            simp only [hcond', ite_true]
            exact h
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ite_false] at h
            cases h
      · have h3f : Nat.blt k (5 * d) = false := Bool.eq_false_iff.mpr h3
        simp only [h3f, Bool.false_eq_true, ite_false] at h
        cases h

theorem condForcedDih_sound {d rot : Nat} {isRev : Bool} {v : Nat → Nat} {box : List Iv}
    (hd : 0 < d) (hrot : rot < d) (hbox : inBox v box) :
    ∀ cs : List CondIv, condForcedDih d rot isRev box cs = true →
      evalCondIvDihV d rot isRev v cs = true
  | [], _ => rfl
  | (k, clo, chi) :: rest, h => by
      unfold condForcedDih at h
      unfold evalCondIvDihV
      cases hc : dihB2Coord d rot isRev box k with
      | none => rw [hc] at h; cases h
      | some tk =>
        rw [hc] at h
        have hV := dihB2Coord_eq_V (fun j _ => hbox j) hrot hd hc
        rw [hV]
        dsimp only at h ⊢
        rcases hbk : getIv box tk with ⟨blo, bhi⟩
        rw [hbk] at h
        dsimp only at h
        by_cases hle : (Nat.ble clo blo && Nat.ble bhi chi) = true
        · simp only [hle, ite_true] at h
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hle
          have hvt := hbox tk; rw [hbk] at hvt
          have hv1 : Nat.ble clo (v tk) = true := Nat.ble_eq.mpr (by omega)
          have hv2 : Nat.ble (v tk) chi = true := Nat.ble_eq.mpr (by omega)
          simp only [hv1, hv2, Bool.and_self, ite_true]
          exact condForcedDih_sound hd hrot hbox rest h
        · have hlef : (Nat.ble clo blo && Nat.ble bhi chi) = false := Bool.eq_false_iff.mpr hle
          simp [hlef] at h

theorem narrowCondsFast_sound {v : Nat → Nat} {x blo bhi : Nat}
    (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ cs : List CondIv,
      match narrowCondsFast x blo bhi cs with
      | .dead => evalCondIv v cs = false
      | .same => True
      | .changed cs2 => evalCondIv v cs2 = evalCondIv v cs
  | [] => trivial
  | (k, clo, chi) :: rest => by
      unfold narrowCondsFast
      by_cases hlt : Nat.blt x k = true
      · simp only [hlt, ite_true]
      · have hltF : Nat.blt x k = false := Bool.eq_false_iff.mpr hlt
        simp only [hltF, Bool.false_eq_true, ite_false]
        have ih := narrowCondsFast_sound hvx rest
        by_cases heq : Nat.beq k x = true
        · simp only [heq, ite_true]
          have hkx : k = x := Nat.eq_of_beq_eq_true heq
          subst hkx
          by_cases hov : (Nat.ble blo chi && Nat.ble clo bhi) = true
          · simp only [hov, ite_true]
            by_cases hsub : (Nat.ble clo blo && Nat.ble bhi chi) = true
            · simp only [hsub, ite_true]
              rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hsub
              have hc1 : Nat.ble clo (v k) = true := Nat.ble_eq.mpr (by omega)
              have hc2 : Nat.ble (v k) chi = true := Nat.ble_eq.mpr (by omega)
              have headEq : evalCondIv v ((k, clo, chi) :: rest) = evalCondIv v rest := by
                simp [evalCondIv, hc1, hc2]
              cases hnr : narrowCondsFast k blo bhi rest <;> rw [hnr] at ih
              · dsimp only at ih ⊢; rw [headEq, ih]
              · dsimp only; exact headEq.symm
              · dsimp only at ih ⊢; rw [headEq, ih]
            · have hsubF : (Nat.ble clo blo && Nat.ble bhi chi) = false := Bool.eq_false_iff.mpr hsub
              simp only [hsubF, Bool.false_eq_true, ite_false]
              cases hnr : narrowCondsFast k blo bhi rest <;> rw [hnr] at ih
              · simp only [evalCondIv, ih]; split <;> rfl
              · trivial
              · simp only [evalCondIv, ih]
          · have hovF : (Nat.ble blo chi && Nat.ble clo bhi) = false := Bool.eq_false_iff.mpr hov
            simp only [hovF, Bool.false_eq_true, ite_false]
            have hfalse : (Nat.ble clo (v k) && Nat.ble (v k) chi) = false := by
              apply Bool.eq_false_iff.mpr
              intro hc
              rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc
              apply hov
              rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
              omega
            simp [evalCondIv, hfalse]
        · have heqF : Nat.beq k x = false := Bool.eq_false_iff.mpr heq
          simp only [heqF, Bool.false_eq_true, ite_false]
          cases hnr : narrowCondsFast x blo bhi rest <;> rw [hnr] at ih
          · simp only [evalCondIv, ih]; split <;> rfl
          · trivial
          · simp only [evalCondIv, ih]

theorem narrowOut_sound {v : Nat → Nat} {x blo bhi : Nat} (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ (ao : List OutRule) (acc : Nat),
      let p := narrowOut x blo bhi ao acc
      p.2 + evalOutList v p.1 = acc + evalOutList v ao
  | [], acc => by simp [narrowOut, evalOutList]
  | (w, cs) :: rest, acc => by
      have hc := narrowCondsFast_sound hvx cs
      unfold narrowOut
      cases hnr : narrowCondsFast x blo bhi cs <;> rw [hnr] at hc
      · dsimp only
        rw [narrowOut_sound hvx rest acc]
        simp [evalOutList, hc]
      · cases cs with
        | nil =>
            dsimp only
            rw [narrowOut_sound hvx rest (acc + w)]
            change (acc + w) + evalOutList v rest = acc + (w + evalOutList v rest)
            omega
        | cons hd tl =>
            dsimp only
            have ih := narrowOut_sound hvx rest acc
            dsimp only at ih
            simp only [evalOutList]; omega
      · rename_i cs2
        cases cs2 with
        | nil =>
            dsimp only
            rw [narrowOut_sound hvx rest (acc + w)]
            have htrue : evalCondIv v cs = true := by rw [← hc]; rfl
            simp only [evalOutList, htrue, ite_true]; omega
        | cons hd tl =>
            dsimp only
            have ih := narrowOut_sound hvx rest acc
            dsimp only at ih
            simp only [evalOutList, hc]; omega

theorem narrowBrs_eq {v : Nat → Nat} {x blo bhi : Nat} (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ brs : List (List CondIv), evalBrs v (narrowBrs x blo bhi brs) = evalBrs v brs
  | [] => rfl
  | cs :: rest => by
      have hc := narrowCondsFast_sound hvx cs
      have ih := narrowBrs_eq hvx rest
      unfold narrowBrs
      cases hnr : narrowCondsFast x blo bhi cs <;> rw [hnr] at hc
      · dsimp only
        rw [ih]
        simp [evalBrs, hc]
      · dsimp only
        simp [evalBrs, ih]
      · rename_i cs2
        cases cs2 with
        | nil =>
            dsimp only
            have htrue : evalCondIv v cs = true := by rw [← hc]; rfl
            simp [evalBrs, evalCondIv, htrue]
        | cons hd tl =>
            dsimp only
            simp [evalBrs, hc, ih]

theorem narrowBrs_sound {v : Nat → Nat} {x blo bhi : Nat} (hvx : blo ≤ v x ∧ v x ≤ bhi)
    (brs : List (List CondIv)) (h : evalBrs v brs = true) :
    evalBrs v (narrowBrs x blo bhi brs) = true := by
  rwa [narrowBrs_eq hvx brs]

theorem narrowInSec_sound {v : Nat → Nat} {x blo bhi : Nat} (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ rs : List InRule, evalInSec v rs ≤ evalInSec v (narrowInSec x blo bhi rs)
  | [] => by simp [narrowInSec, evalInSec]
  | (w, brs) :: rest => by
      have ih := narrowInSec_sound hvx rest
      unfold narrowInSec
      dsimp only
      have hgeneral :
          evalInSec v ((w, brs) :: rest) ≤
            evalInSec v (match narrowBrs x blo bhi brs with
              | [] => narrowInSec x blo bhi rest
              | b2 => (w, b2) :: narrowInSec x blo bhi rest) := by
        by_cases hb : evalBrs v brs = true
        · have hb2 := narrowBrs_sound hvx brs hb
          cases hnb : narrowBrs x blo bhi brs
          · rw [hnb] at hb2; cases hb2
          · simp only [evalInSec, hb, ite_true]
            rw [← hnb, hb2]; simp only [ite_true]; omega
        · have hbF : evalBrs v brs = false := Bool.eq_false_iff.mpr hb
          simp only [evalInSec, hbF, Bool.false_eq_true, ite_false, Nat.zero_add]
          cases narrowBrs x blo bhi brs
          · exact ih
          · simp only [evalInSec]; split <;> omega
      rcases brs with _ | ⟨b0, brRest⟩
      · exact hgeneral
      · rcases b0 with _ | ⟨c0, cRest⟩
        · rcases brRest with _ | ⟨b1, _⟩
          · simp only [evalInSec]; omega
          · exact hgeneral
        · exact hgeneral

theorem initNarrowConds_sound {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2) :
    ∀ cs : List CondIv,
      match initNarrowConds d sp cs with
      | none => evalCondIv v cs = false
      | some cs2 => evalCondIv v cs2 = evalCondIv v cs
  | [] => rfl
  | (k, clo, chi) :: rest => by
      unfold initNarrowConds
      by_cases hkd : Nat.blt k d = true
      · simp only [hkd, ite_true]
        have hklt : k < d := Nat.blt_eq.mp hkd
        have hvk := hsp k hklt
        rcases hbk : getIv sp k with ⟨blo, bhi⟩
        have hvk' : blo ≤ v k ∧ v k ≤ bhi := by rwa [hbk] at hvk
        clear hvk
        dsimp only
        have ih := initNarrowConds_sound hsp rest
        by_cases hov : (Nat.ble blo chi && Nat.ble clo bhi) = true
        · simp only [hov, ite_true]
          by_cases hsub : (Nat.ble clo blo && Nat.ble bhi chi) = true
          · simp only [hsub, ite_true]
              ; rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hsub
            have hc1 : Nat.ble clo (v k) = true := Nat.ble_eq.mpr (by omega)
            have hc2 : Nat.ble (v k) chi = true := Nat.ble_eq.mpr (by omega)
            have headEq : evalCondIv v ((k, clo, chi) :: rest) = evalCondIv v rest := by
              simp [evalCondIv, hc1, hc2]
            cases hin : initNarrowConds d sp rest <;> rw [hin] at ih
            · dsimp only at ih ⊢; rw [headEq, ih]
            · dsimp only at ih ⊢; rw [headEq, ih]
          · have hsubF : (Nat.ble clo blo && Nat.ble bhi chi) = false := Bool.eq_false_iff.mpr hsub
            simp only [hsubF, Bool.false_eq_true, ite_false]
            cases hin : initNarrowConds d sp rest <;> rw [hin] at ih
            · simp only [evalCondIv, ih]; split <;> rfl
            · simp only [evalCondIv, ih]
        · have hovF : (Nat.ble blo chi && Nat.ble clo bhi) = false := Bool.eq_false_iff.mpr hov
          simp only [hovF, Bool.false_eq_true, ite_false]
          have hfalse : (Nat.ble clo (v k) && Nat.ble (v k) chi) = false := by
            apply Bool.eq_false_iff.mpr
            intro hc
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc
            apply hov
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
            omega
          simp [evalCondIv, hfalse]
      · have hkdF : Nat.blt k d = false := Bool.eq_false_iff.mpr hkd
        simp [hkdF]

theorem initNarrowOut_sound {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2) :
    ∀ (ao : List OutRule) (acc : Nat),
      let p := initNarrowOut d sp ao acc
      p.2 + evalOutList v p.1 = acc + evalOutList v ao
  | [], acc => by simp [initNarrowOut, evalOutList]
  | (w, cs) :: rest, acc => by
      have hc := initNarrowConds_sound hsp cs
      unfold initNarrowOut
      cases hin : initNarrowConds d sp cs <;> rw [hin] at hc
      · dsimp only
        rw [initNarrowOut_sound hsp rest acc]
        simp [evalOutList, hc]
      · rename_i cs2
        cases cs2 with
        | nil =>
            dsimp only
            rw [initNarrowOut_sound hsp rest (acc + w)]
            have htrue : evalCondIv v cs = true := by rw [← hc]; rfl
            simp only [evalOutList, htrue, ite_true]; omega
        | cons hd tl =>
            dsimp only
            have ih := initNarrowOut_sound hsp rest acc
            dsimp only at ih
            simp only [evalOutList, hc]; omega

theorem initNarrowBrs_eq {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2) :
    ∀ brs : List (List CondIv), evalBrs v (initNarrowBrs d sp brs) = evalBrs v brs
  | [] => rfl
  | cs :: rest => by
      have hc := initNarrowConds_sound hsp cs
      have ih := initNarrowBrs_eq hsp rest
      unfold initNarrowBrs
      cases hin : initNarrowConds d sp cs <;> rw [hin] at hc
      · dsimp only
        rw [ih]
        simp [evalBrs, hc]
      · rename_i cs2
        cases cs2 with
        | nil =>
            dsimp only
            have htrue : evalCondIv v cs = true := by rw [← hc]; rfl
            simp [evalBrs, evalCondIv, htrue]
        | cons hd tl =>
            dsimp only
            simp [evalBrs, hc, ih]

theorem initNarrowBrs_sound {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2)
    (brs : List (List CondIv)) (h : evalBrs v brs = true) :
    evalBrs v (initNarrowBrs d sp brs) = true := by
  rwa [initNarrowBrs_eq hsp brs]

theorem initNarrowInSec_sound {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2) :
    ∀ rs : List InRule, evalInSec v rs ≤ evalInSec v (initNarrowInSec d sp rs)
  | [] => by simp [initNarrowInSec, evalInSec]
  | (w, brs) :: rest => by
      have ih := initNarrowInSec_sound hsp rest
      unfold initNarrowInSec
      by_cases hb : evalBrs v brs = true
      · have hb2 := initNarrowBrs_sound hsp brs hb
        cases hnb : initNarrowBrs d sp brs
        · rw [hnb] at hb2; cases hb2
        · simp only [evalInSec, hb, ite_true]
          rw [← hnb, hb2]; simp only [ite_true]; omega
      · have hbF : evalBrs v brs = false := Bool.eq_false_iff.mpr hb
        simp only [evalInSec, hbF, Bool.false_eq_true, ite_false, Nat.zero_add]
        cases initNarrowBrs d sp brs
        · exact ih
        · simp only [evalInSec]; split <;> omega

/-! ### Pairwise Mutex-Clique Soundness (`buildMutexCliques`, `AtMostOneFires`, `sumCliquesMax`) -/

theorem evalCondIv_mem {v : Nat → Nat} :
    ∀ {cs : List CondIv}, evalCondIv v cs = true →
      ∀ c ∈ cs, c.2.1 ≤ v c.1 ∧ v c.1 ≤ c.2.2
  | [], _, _, hm => by cases hm
  | (k, lo, hi) :: rest, h, c, hm => by
      unfold evalCondIv at h
      by_cases hc : (Nat.ble lo (v k) && Nat.ble (v k) hi) = true
      · simp only [hc, ite_true] at h
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact hc
        · exact evalCondIv_mem h c hrest
      · have hcf : (Nat.ble lo (v k) && Nat.ble (v k) hi) = false := Bool.eq_false_iff.mpr hc
        simp [hcf] at h

theorem evalBrs_mem {v : Nat → Nat} :
    ∀ {brs : List (List CondIv)}, evalBrs v brs = true →
      ∃ cs ∈ brs, evalCondIv v cs = true
  | [], h => by cases h
  | cs :: rest, h => by
      unfold evalBrs at h
      by_cases hcs : evalCondIv v cs = true
      · exact ⟨cs, List.mem_cons_self, hcs⟩
      · have hcsF : evalCondIv v cs = false := Bool.eq_false_iff.mpr hcs
        simp only [hcsF, Bool.false_eq_true, ite_false] at h
        obtain ⟨cs', hm, hev⟩ := evalBrs_mem h
        exact ⟨cs', List.mem_cons_of_mem _ hm, hev⟩

theorem condListsDisjoint_sound (v : Nat → Nat) {cs1 cs2 : List CondIv}
    (hdisj : condListsDisjoint cs1 cs2 = true)
    (h1 : evalCondIv v cs1 = true) (h2 : evalCondIv v cs2 = true) : False := by
  unfold condListsDisjoint at hdisj
  rw [List.any_eq_true] at hdisj
  rcases hdisj with ⟨⟨k1, lo1, hi1⟩, hm1, h2any⟩
  rw [List.any_eq_true] at h2any
  rcases h2any with ⟨⟨k2, lo2, hi2⟩, hm2, hcl⟩
  dsimp only at hcl
  rw [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq] at hcl
  have hv1 := evalCondIv_mem h1 (k1, lo1, hi1) hm1
  have hv2 := evalCondIv_mem h2 (k2, lo2, hi2) hm2
  dsimp only at hv1 hv2
  rcases hcl with ⟨rfl, hlt⟩
  omega

theorem inRulesDisjoint_sound (v : Nat → Nat) {r1 r2 : InRule}
    (hdisj : inRulesDisjoint r1 r2 = true)
    (h1 : evalBrs v r1.2 = true) : evalBrs v r2.2 = false := by
  apply Bool.eq_false_iff.mpr
  intro h2
  obtain ⟨cs1, hm1, hev1⟩ := evalBrs_mem h1
  obtain ⟨cs2, hm2, hev2⟩ := evalBrs_mem h2
  unfold inRulesDisjoint at hdisj
  have hall1 := List.all_eq_true.mp hdisj cs1 hm1
  have hall2 := List.all_eq_true.mp hall1 cs2 hm2
  exact condListsDisjoint_sound v hall2 hev1 hev2

def AtMostOneFires (v : Nat → Nat) : List InRule → Prop
  | [] => True
  | r :: rs => (evalBrs v r.2 = true → ∀ r' ∈ rs, evalBrs v r'.2 = false) ∧ AtMostOneFires v rs

def SecMutex (v : Nat → Nat) (s : List InClique) : Prop :=
  ∀ clq ∈ s, AtMostOneFires v clq

def AllSecMutex (v : Nat → Nat) (ai : List (List InClique)) : Prop :=
  ∀ s ∈ ai, SecMutex v s

def evalCliquesSum (v : Nat → Nat) : List InClique → Nat
  | [] => 0
  | clq :: rest => evalInSec v clq + evalCliquesSum v rest

def evalAllSmallCliques (v : Nat → Nat) : List (List InClique) → Nat
  | [] => 0
  | s :: rest => evalCliquesSum v s + evalAllSmallCliques v rest

def evalLargeCliquesSuffix (d : Nat) (v : Nat → Nat) (ai : List (List InClique)) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, j =>
      min (evalCliquesSum v (ai.getD j []))
        (cp3Nat (v ((j + d - 1) % d) - 5) (v j - 5) (v ((j + 1) % d) - 5)) +
      evalLargeCliquesSuffix d v ai r (j + 1)

theorem insertRuleDescW_eval (v : Nat → Nat) (r : InRule) :
    ∀ rs : List InRule,
      evalInSec v (insertRuleDescW r rs) = (if evalBrs v r.2 then r.1 else 0) + evalInSec v rs
  | [] => by rcases r with ⟨w, brs⟩; simp [insertRuleDescW, evalInSec]
  | (w, brs) :: xs => by
      rcases r with ⟨wr, brsr⟩
      unfold insertRuleDescW
      by_cases hle : Nat.ble w wr = true
      · simp [hle, evalInSec]
      · have hleF : Nat.ble w wr = false := Bool.eq_false_iff.mpr hle
        simp only [hleF, Bool.false_eq_true, ite_false, evalInSec]
        rw [insertRuleDescW_eval v (wr, brsr) xs]
        dsimp only
        omega

theorem sortRulesDescW_eval (v : Nat → Nat) :
    ∀ rs : List InRule, evalInSec v (sortRulesDescW rs) = evalInSec v rs
  | [] => rfl
  | (w, brs) :: rs => by
      simp only [sortRulesDescW, insertRuleDescW_eval, sortRulesDescW_eval v rs, evalInSec]

theorem insertIntoCliques_eval (v : Nat → Nat) (r : InRule) :
    ∀ clqs : List InClique,
      evalCliquesSum v (insertIntoCliques r clqs) =
        (if evalBrs v r.2 then r.1 else 0) + evalCliquesSum v clqs
  | [] => by rcases r with ⟨w, brs⟩; simp [insertIntoCliques, evalCliquesSum, evalInSec]
  | clq :: rest => by
      unfold insertIntoCliques
      by_cases hall : clq.all (inRulesDisjoint r) = true
      · rcases r with ⟨w, brs⟩
        simp only [hall, ite_true, evalCliquesSum, evalInSec]
        omega
      · have hallF : clq.all (inRulesDisjoint r) = false := Bool.eq_false_iff.mpr hall
        simp only [hallF, Bool.false_eq_true, ite_false, evalCliquesSum]
        rw [insertIntoCliques_eval v r rest]
        omega

theorem insertIntoCliques_mutex (v : Nat → Nat) (r : InRule) :
    ∀ {clqs : List InClique}, SecMutex v clqs → SecMutex v (insertIntoCliques r clqs) := by
  intro clqs
  induction clqs with
  | nil =>
      intro _ clq hm
      simp only [insertIntoCliques, List.mem_singleton] at hm
      subst hm
      exact ⟨(fun _ _ h => by cases h), trivial⟩
  | cons clq rest ih =>
      intro hsec
      have hhead : AtMostOneFires v clq := hsec clq List.mem_cons_self
      have htail : SecMutex v rest := fun c hc => hsec c (List.mem_cons_of_mem _ hc)
      unfold insertIntoCliques
      by_cases hall : clq.all (inRulesDisjoint r) = true
      · simp only [hall, ite_true]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hcrest
        · refine ⟨fun hr r' hr' => ?_, hhead⟩
          exact inRulesDisjoint_sound v (List.all_eq_true.mp hall r' hr') hr
        · exact htail c hcrest
      · have hallF : clq.all (inRulesDisjoint r) = false := Bool.eq_false_iff.mpr hall
        simp only [hallF, Bool.false_eq_true, ite_false]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hcrest
        · exact hhead
        · exact ih htail c hcrest

theorem buildMutexCliquesAux_eval (v : Nat → Nat) :
    ∀ rs : List InRule, evalCliquesSum v (buildMutexCliquesAux rs) = evalInSec v rs
  | [] => rfl
  | (w, brs) :: rs => by
      simp only [buildMutexCliquesAux, insertIntoCliques_eval, buildMutexCliquesAux_eval v rs, evalInSec]

theorem buildMutexCliquesAux_mutex (v : Nat → Nat) :
    ∀ rs : List InRule, SecMutex v (buildMutexCliquesAux rs)
  | [] => fun _ hm => by cases hm
  | r :: rs => insertIntoCliques_mutex v r (buildMutexCliquesAux_mutex v rs)

theorem buildMutexCliques_eval (v : Nat → Nat) (rs : List InRule) :
    evalCliquesSum v (buildMutexCliques rs) = evalInSec v rs := by
  unfold buildMutexCliques
  rw [buildMutexCliquesAux_eval, sortRulesDescW_eval]

theorem buildMutexCliques_mutex (v : Nat → Nat) (rs : List InRule) :
    SecMutex v (buildMutexCliques rs) :=
  buildMutexCliquesAux_mutex v (sortRulesDescW rs)

theorem mem_narrowInSec_evalBrs {v : Nat → Nat} {x blo bhi : Nat}
    (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ {rs : List InRule} {r' : InRule}, r' ∈ narrowInSec x blo bhi rs →
      ∃ r ∈ rs, evalBrs v r'.2 = evalBrs v r.2
  | [], _, hm => by cases hm
  | (w, brs) :: rest, r', hm => by
      unfold narrowInSec at hm
      dsimp only at hm
      have hgen : r' ∈ (match narrowBrs x blo bhi brs with
            | [] => narrowInSec x blo bhi rest
            | b2 => (w, b2) :: narrowInSec x blo bhi rest) →
          ∃ r ∈ (w, brs) :: rest, evalBrs v r'.2 = evalBrs v r.2 := by
        intro hm'
        cases hnb : narrowBrs x blo bhi brs <;> rw [hnb] at hm'
        · obtain ⟨r, hmr, heq⟩ := mem_narrowInSec_evalBrs hvx hm'
          exact ⟨r, List.mem_cons_of_mem _ hmr, heq⟩
        · rcases List.mem_cons.mp hm' with rfl | hrest
          · refine ⟨(w, brs), List.mem_cons_self, ?_⟩
            dsimp only
            rw [← hnb, narrowBrs_eq hvx brs]
          · obtain ⟨r, hmr, heq⟩ := mem_narrowInSec_evalBrs hvx hrest
            exact ⟨r, List.mem_cons_of_mem _ hmr, heq⟩
      rcases brs with _ | ⟨b0, brRest⟩
      · exact hgen hm
      · rcases b0 with _ | ⟨c0, cRest⟩
        · rcases brRest with _ | ⟨b1, _⟩
          · rcases List.mem_cons.mp hm with rfl | hrest
            · exact ⟨(w, [[]]), List.mem_cons_self, rfl⟩
            · obtain ⟨r, hmr, heq⟩ := mem_narrowInSec_evalBrs hvx hrest
              exact ⟨r, List.mem_cons_of_mem _ hmr, heq⟩
          · exact hgen hm
        · exact hgen hm

theorem narrowInSec_mutex {v : Nat → Nat} {x blo bhi : Nat}
    (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ {rs : List InRule}, AtMostOneFires v rs →
      AtMostOneFires v (narrowInSec x blo bhi rs)
  | [], _ => trivial
  | (w, brs) :: rest, ⟨hhead, htail⟩ => by
      have ih := narrowInSec_mutex hvx htail
      unfold narrowInSec
      dsimp only
      have hgen : AtMostOneFires v (match narrowBrs x blo bhi brs with
            | [] => narrowInSec x blo bhi rest
            | b2 => (w, b2) :: narrowInSec x blo bhi rest) := by
        cases hnb : narrowBrs x blo bhi brs
        · exact ih
        · refine ⟨fun hfire r' hmr' => ?_, ih⟩
          dsimp only at hfire
          rw [← hnb, narrowBrs_eq hvx brs] at hfire
          obtain ⟨r, hmr, heq⟩ := mem_narrowInSec_evalBrs hvx hmr'
          rw [heq]
          exact hhead hfire r hmr
      rcases brs with _ | ⟨b0, brRest⟩
      · exact hgen
      · rcases b0 with _ | ⟨c0, cRest⟩
        · rcases brRest with _ | ⟨b1, _⟩
          · refine ⟨fun hfire r' hmr' => ?_, ih⟩
            obtain ⟨r, hmr, heq⟩ := mem_narrowInSec_evalBrs hvx hmr'
            rw [heq]
            exact hhead hfire r hmr
          · exact hgen
        · exact hgen

theorem mem_initNarrowInSec_evalBrs {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2) :
    ∀ {rs : List InRule} {r' : InRule}, r' ∈ initNarrowInSec d sp rs →
      ∃ r ∈ rs, evalBrs v r'.2 = evalBrs v r.2
  | [], _, hm => by cases hm
  | (w, brs) :: rest, r', hm => by
      unfold initNarrowInSec at hm
      cases hnb : initNarrowBrs d sp brs <;> rw [hnb] at hm
      · obtain ⟨r, hmr, heq⟩ := mem_initNarrowInSec_evalBrs hsp hm
        exact ⟨r, List.mem_cons_of_mem _ hmr, heq⟩
      · rcases List.mem_cons.mp hm with rfl | hrest
        · refine ⟨(w, brs), List.mem_cons_self, ?_⟩
          dsimp only
          rw [← hnb, initNarrowBrs_eq hsp brs]
        · obtain ⟨r, hmr, heq⟩ := mem_initNarrowInSec_evalBrs hsp hrest
          exact ⟨r, List.mem_cons_of_mem _ hmr, heq⟩

theorem initNarrowInSec_mutex {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2) :
    ∀ {rs : List InRule}, AtMostOneFires v rs →
      AtMostOneFires v (initNarrowInSec d sp rs)
  | [], _ => trivial
  | (w, brs) :: rest, ⟨hhead, htail⟩ => by
      have ih := initNarrowInSec_mutex hsp htail
      unfold initNarrowInSec
      cases hnb : initNarrowBrs d sp brs
      · exact ih
      · refine ⟨fun hfire r' hmr' => ?_, ih⟩
        dsimp only at hfire
        rw [← hnb, initNarrowBrs_eq hsp brs] at hfire
        obtain ⟨r, hmr, heq⟩ := mem_initNarrowInSec_evalBrs hsp hmr'
        rw [heq]
        exact hhead hfire r hmr

theorem narrowCliquesInSec_sound {v : Nat → Nat} {x blo bhi : Nat}
    (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ s : List InClique, evalCliquesSum v s ≤ evalCliquesSum v (narrowCliquesInSec x blo bhi s)
  | [] => Nat.le_refl 0
  | clq :: rest => by
      have h1 := narrowInSec_sound hvx clq
      have ih := narrowCliquesInSec_sound hvx rest
      unfold narrowCliquesInSec
      cases hnc : narrowInSec x blo bhi clq <;> rw [hnc] at h1
      · simp only [evalInSec] at h1
        simp only [evalCliquesSum]; omega
      · simp only [evalCliquesSum]; omega

theorem narrowCliquesInSec_mutex {v : Nat → Nat} {x blo bhi : Nat}
    (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ {s : List InClique}, SecMutex v s → SecMutex v (narrowCliquesInSec x blo bhi s)
  | [], _ => fun _ hm => by cases hm
  | clq :: rest, hs => by
      have hhead := narrowInSec_mutex hvx (hs clq List.mem_cons_self)
      have ih := narrowCliquesInSec_mutex hvx (fun c hc => hs c (List.mem_cons_of_mem _ hc))
      unfold narrowCliquesInSec
      cases hnc : narrowInSec x blo bhi clq <;> rw [hnc] at hhead
      · exact ih
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcrest
        · exact hhead
        · exact ih c hcrest

theorem initNarrowCliquesInSec_sound {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2) :
    ∀ s : List InClique, evalCliquesSum v s ≤ evalCliquesSum v (initNarrowCliquesInSec d sp s)
  | [] => Nat.le_refl 0
  | clq :: rest => by
      have h1 := initNarrowInSec_sound hsp clq
      have ih := initNarrowCliquesInSec_sound hsp rest
      unfold initNarrowCliquesInSec
      cases hnc : initNarrowInSec d sp clq <;> rw [hnc] at h1
      · simp only [evalInSec] at h1
        simp only [evalCliquesSum]; omega
      · simp only [evalCliquesSum]; omega

theorem initNarrowCliquesInSec_mutex {d : Nat} {v : Nat → Nat} {sp : List Iv}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2) :
    ∀ {s : List InClique}, SecMutex v s → SecMutex v (initNarrowCliquesInSec d sp s)
  | [], _ => fun _ hm => by cases hm
  | clq :: rest, hs => by
      have hhead := initNarrowInSec_mutex hsp (hs clq List.mem_cons_self)
      have ih := initNarrowCliquesInSec_mutex hsp (fun c hc => hs c (List.mem_cons_of_mem _ hc))
      unfold initNarrowCliquesInSec
      cases hnc : initNarrowInSec d sp clq <;> rw [hnc] at hhead
      · exact ih
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcrest
        · exact hhead
        · exact ih c hcrest

theorem le_maxRuleW : ∀ (rs : List InRule) (mx : Nat), mx ≤ maxRuleW rs mx
  | [], mx => Nat.le_refl mx
  | (w, _) :: rest, mx => by
      simp only [maxRuleW]
      have ih := le_maxRuleW rest (if Nat.blt mx w then w else mx)
      by_cases hmw : mx < w
      · have hb : Nat.blt mx w = true := Nat.blt_eq.mpr hmw
        simp only [hb, ite_true] at ih ⊢
        omega
      · have hb : Nat.blt mx w = false := Bool.eq_false_iff.mpr fun hc => hmw (Nat.blt_eq.mp hc)
        simp only [hb, Bool.false_eq_true, ite_false] at ih ⊢
        exact ih

theorem evalInSec_eq_zero_of_all_false {v : Nat → Nat} :
    ∀ {clq : List InRule}, (∀ r ∈ clq, evalBrs v r.2 = false) → evalInSec v clq = 0
  | [], _ => rfl
  | (w, brs) :: rest, hall => by
      have h0 := hall (w, brs) List.mem_cons_self
      have h1 := evalInSec_eq_zero_of_all_false (fun r hr => hall r (List.mem_cons_of_mem _ hr))
      simp [evalInSec, h0, h1]

theorem evalInSec_le_maxRuleW {v : Nat → Nat} :
    ∀ (clq : List InRule) (mx : Nat), AtMostOneFires v clq → evalInSec v clq ≤ maxRuleW clq mx
  | [], mx, _ => Nat.zero_le mx
  | (w, brs) :: rest, mx, ⟨hhead, htail⟩ => by
      simp only [maxRuleW, evalInSec]
      by_cases hb : evalBrs v brs = true
      · simp only [hb, ite_true]
        have hz : evalInSec v rest = 0 := evalInSec_eq_zero_of_all_false (hhead hb)
        have hmx := le_maxRuleW rest (if Nat.blt mx w then w else mx)
        have hw : w ≤ (if Nat.blt mx w then w else mx) := by
          by_cases hlt : Nat.blt mx w = true
          · simp [hlt]
          · have hltF : Nat.blt mx w = false := Bool.eq_false_iff.mpr hlt
            have hge : ¬ mx < w := fun hc => hlt (Nat.blt_eq.mpr hc)
            simp [hltF]; omega
        omega
      · have hbF : evalBrs v brs = false := Bool.eq_false_iff.mpr hb
        simp only [hbF, Bool.false_eq_true, ite_false, Nat.zero_add]
        exact evalInSec_le_maxRuleW rest (if Nat.blt mx w then w else mx) htail

theorem sumCliquesMax_add : ∀ (s : List InClique) (acc : Nat),
    sumCliquesMax s acc = acc + sumCliquesMax s 0
  | [], acc => by simp [sumCliquesMax]
  | clq :: rest, acc => by
      simp only [sumCliquesMax, Nat.zero_add]
      rw [sumCliquesMax_add rest (acc + maxRuleW clq 0), sumCliquesMax_add rest (maxRuleW clq 0)]
      omega

theorem evalCliquesSum_le_sumCliquesMax {v : Nat → Nat} :
    ∀ {s : List InClique}, SecMutex v s → evalCliquesSum v s ≤ sumCliquesMax s 0
  | [], _ => Nat.le_refl 0
  | clq :: rest, hs => by
      simp only [evalCliquesSum, sumCliquesMax, Nat.zero_add]
      rw [sumCliquesMax_add rest (maxRuleW clq 0)]
      have h1 := evalInSec_le_maxRuleW clq 0 (hs clq List.mem_cons_self)
      have h2 := evalCliquesSum_le_sumCliquesMax (fun c hc => hs c (List.mem_cons_of_mem _ hc))
      omega

theorem sumAllSmallCliques_add : ∀ (ai : List (List InClique)) (acc : Nat),
    sumAllSmallCliques ai acc = acc + sumAllSmallCliques ai 0
  | [], acc => by simp [sumAllSmallCliques]
  | s :: rest, acc => by
      simp only [sumAllSmallCliques]
      rw [sumCliquesMax_add s acc,
          sumAllSmallCliques_add rest (acc + sumCliquesMax s 0),
          sumAllSmallCliques_add rest (sumCliquesMax s 0)]
      omega

theorem evalAllSmallCliques_le_sumAllSmallCliques {v : Nat → Nat} :
    ∀ {ai : List (List InClique)}, AllSecMutex v ai →
      evalAllSmallCliques v ai ≤ sumAllSmallCliques ai 0
  | [], _ => Nat.le_refl 0
  | s :: rest, hai => by
      simp only [evalAllSmallCliques, sumAllSmallCliques]
      rw [sumAllSmallCliques_add rest (sumCliquesMax s 0)]
      have h1 := evalCliquesSum_le_sumCliquesMax (hai s List.mem_cons_self)
      have h2 := evalAllSmallCliques_le_sumAllSmallCliques (fun c hc => hai c (List.mem_cons_of_mem _ hc))
      omega

theorem getD_narrowCliquesBySecRel {d x blo bhi : Nat} :
    ∀ (j : Nat) (ai : List (List InClique)) (i : Nat),
      (narrowCliquesBySecRel d x blo bhi j ai).getD i [] =
        if secRel d x (j + i) then narrowCliquesInSec x blo bhi (ai.getD i []) else ai.getD i []
  | _, [], _ => by simp [narrowCliquesBySecRel, narrowCliquesInSec]
  | _, _ :: _, 0 => by simp [narrowCliquesBySecRel]
  | j, _ :: rest, i + 1 => by
      have ih := getD_narrowCliquesBySecRel (d := d) (x := x) (blo := blo) (bhi := bhi) (j + 1) rest i
      simp only [narrowCliquesBySecRel, List.getD_cons_succ]
      rw [ih, show j + 1 + i = j + (i + 1) by omega]

theorem length_narrowCliquesBySecRel {d x blo bhi : Nat} :
    ∀ (j : Nat) (ai : List (List InClique)),
      (narrowCliquesBySecRel d x blo bhi j ai).length = ai.length
  | _, [] => rfl
  | j, _ :: rest => by simp [narrowCliquesBySecRel, length_narrowCliquesBySecRel (j + 1) rest]

theorem narrowCliquesBySecRel_mutex {d : Nat} {v : Nat → Nat} {x blo bhi : Nat}
    (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ (j : Nat) {ai : List (List InClique)},
      AllSecMutex v ai → AllSecMutex v (narrowCliquesBySecRel d x blo bhi j ai)
  | _, [], _ => fun _ hm => by cases hm
  | j, s :: rest, hai => by
      have hs := hai s List.mem_cons_self
      have ih := narrowCliquesBySecRel_mutex (d := d) hvx (j + 1) (fun c hc => hai c (List.mem_cons_of_mem _ hc))
      intro c hc
      simp only [narrowCliquesBySecRel] at hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · split
        · exact narrowCliquesInSec_mutex hvx hs
        · exact hs
      · exact ih c hrest

theorem evalAllSmallCliques_narrowBySecRel {d : Nat} {v : Nat → Nat} {x blo bhi : Nat}
    (hvx : blo ≤ v x ∧ v x ≤ bhi) :
    ∀ (j : Nat) (ai : List (List InClique)),
      evalAllSmallCliques v ai ≤ evalAllSmallCliques v (narrowCliquesBySecRel d x blo bhi j ai)
  | _, [] => Nat.le_refl 0
  | j, s :: rest => by
      simp only [narrowCliquesBySecRel, evalAllSmallCliques]
      have h2 := evalAllSmallCliques_narrowBySecRel (d := d) hvx (j + 1) rest
      split
      · have h1 := narrowCliquesInSec_sound hvx s; omega
      · omega

theorem allSecMutex_getD {v : Nat → Nat} {ai : List (List InClique)}
    (hai : AllSecMutex v ai) (i : Nat) : SecMutex v (ai.getD i []) := by
  by_cases hi : i < ai.length
  · have hmem : ai.getD i [] ∈ ai := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact hai _ hmem
  · have hge : ai.length ≤ i := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    exact fun _ hm => by cases hm

/-! ### `cp3Nat` Monotonicity & `dampedLeafCheck_sound` -/

def checkCp3Mono : Bool :=
  let rng := [0, 1, 2, 3, 4]
  rng.all fun b1 => rng.all fun b2 =>
    rng.all fun c1 => rng.all fun c2 =>
      rng.all fun d1 => rng.all fun d2 =>
        if Nat.ble b1 b2 && Nat.ble c1 c2 && Nat.ble d1 d2 then
          Nat.ble (cp3Nat b2 c2 d2) (cp3Nat b1 c1 d1)
        else true

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 40000000 in
theorem checkCp3Mono_ok : checkCp3Mono = true := by decide +kernel

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)

private theorem nat_ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun hc => h (Nat.ble_eq.mp hc)

theorem cp3Nat_clamp4 (b c dd : Nat) :
    cp3Nat b c dd = cp3Nat (min b 4) (min c 4) (min dd 4) := by
  by_cases hb : b ≤ 4
  · rw [Nat.min_eq_left hb]
    by_cases hc : c ≤ 4
    · rw [Nat.min_eq_left hc]
      by_cases hd : dd ≤ 4
      · rw [Nat.min_eq_left hd]
      · rw [Nat.min_eq_right (by omega)]
        unfold cp3Nat
        simp [nat_beq_false (show dd ≠ 0 by omega), nat_beq_false (show dd ≠ 1 by omega),
              nat_beq_false (show dd ≠ 2 by omega), nat_ble_false (show ¬ dd ≤ 1 by omega)]
    · rw [Nat.min_eq_right (by omega)]
      unfold cp3Nat
      simp [nat_beq_false (show c ≠ 0 by omega), nat_beq_false (show c ≠ 1 by omega),
            nat_beq_false (show c ≠ 2 by omega), nat_beq_false (show c ≠ 3 by omega)]
  · rw [Nat.min_eq_right (by omega)]
    by_cases hc : c ≤ 4
    · rw [Nat.min_eq_left hc]
      by_cases hd : dd ≤ 4
      · rw [Nat.min_eq_left hd]
        unfold cp3Nat
        simp [nat_beq_false (show b ≠ 0 by omega), nat_beq_false (show b ≠ 1 by omega),
              nat_beq_false (show b ≠ 2 by omega), nat_ble_false (show ¬ b ≤ 1 by omega)]
      · rw [Nat.min_eq_right (by omega)]
        unfold cp3Nat
        simp [nat_beq_false (show b ≠ 0 by omega), nat_beq_false (show b ≠ 1 by omega),
              nat_beq_false (show b ≠ 2 by omega), nat_ble_false (show ¬ b ≤ 1 by omega),
              nat_beq_false (show dd ≠ 0 by omega), nat_beq_false (show dd ≠ 1 by omega),
              nat_beq_false (show dd ≠ 2 by omega), nat_ble_false (show ¬ dd ≤ 1 by omega)]
    · rw [Nat.min_eq_right (by omega)]
      unfold cp3Nat
      simp [nat_beq_false (show c ≠ 0 by omega), nat_beq_false (show c ≠ 1 by omega),
            nat_beq_false (show c ≠ 2 by omega), nat_beq_false (show c ≠ 3 by omega)]

theorem cp3Nat_anti {b1 b2 c1 c2 d1 d2 : Nat}
    (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) :
    cp3Nat b2 c2 d2 ≤ cp3Nat b1 c1 d1 := by
  rw [cp3Nat_clamp4 b2 c2 d2, cp3Nat_clamp4 b1 c1 d1]
  let B1 := min b1 4; let B2 := min b2 4
  let C1 := min c1 4; let C2 := min c2 4
  let D1 := min d1 4; let D2 := min d2 4
  have hB1 : B1 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp [B1]; omega
  have hB2 : B2 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp [B2]; omega
  have hC1 : C1 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp [C1]; omega
  have hC2 : C2 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp [C2]; omega
  have hD1 : D1 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp [D1]; omega
  have hD2 : D2 ∈ ([0, 1, 2, 3, 4] : List Nat) := by simp [D2]; omega
  have hok := checkCp3Mono_ok
  unfold checkCp3Mono at hok
  simp only [List.all_eq_true] at hok
  have hinst := hok B1 hB1 B2 hB2 C1 hC1 C2 hC2 D1 hD1 D2 hD2
  have hcond : (Nat.ble B1 B2 && Nat.ble C1 C2 && Nat.ble D1 D2) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, B1, B2, C1, C2, D1, D2]; omega
  rw [hcond] at hinst
  simp only [ite_true, Nat.ble_eq] at hinst
  exact hinst

theorem takeSpokes_eq : ∀ (n : Nat) (box : List Iv) (last : Iv),
    0 < n → n ≤ box.length →
    takeSpokes n box last = (box.take n, getIv box (n - 1))
  | 0, _, _, h0, _ => by omega
  | 1, [], _, _, hlen => by simp at hlen
  | 1, x :: xs, last, _, _ => by simp [takeSpokes, getIv]
  | n + 2, [], _, _, hlen => by simp at hlen
  | n + 2, x :: xs, last, _, hlen => by
      simp only [takeSpokes, List.take_succ_cons]
      have ih := takeSpokes_eq (n + 1) xs last (by omega) (by simp at hlen; omega)
      rw [ih]
      simp [getIv]

theorem sumAllLargeCliquesLoop_eq_list :
    ∀ (spBox : List Iv) (ai : List (List InClique)) (ivFirst prev : Iv) (acc : Nat),
      spBox.length = ai.length →
      sumAllLargeCliquesLoop ivFirst prev spBox ai acc =
        acc +
        match spBox, ai with
        | [], [] => 0
        | (clo, _) :: restSp, s :: restAi =>
            let dhi := match restSp with | [] => ivFirst.1 | (dlo, _) :: _ => dlo
            let term := min (sumCliquesMax s 0) (cp3Nat (prev.1 - 5) (clo - 5) (dhi - 5))
            term + sumAllLargeCliquesLoop ivFirst (clo, 0) restSp restAi 0
        | _, _ => 0
  | [], [], _, _, acc, _ => by simp [sumAllLargeCliquesLoop]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | [(clo, chi)], [s], ivFirst, (blo, bhi), acc, _ => by
      simp only [sumAllLargeCliquesLoop]
      have hmin : (if Nat.ble (sumCliquesMax s 0) (cp3Nat (blo - 5) (clo - 5) (ivFirst.1 - 5))
                   then sumCliquesMax s 0 else cp3Nat (blo - 5) (clo - 5) (ivFirst.1 - 5)) =
                  min (sumCliquesMax s 0) (cp3Nat (blo - 5) (clo - 5) (ivFirst.1 - 5)) := by
        rw [Nat.min_def]; by_cases h : sumCliquesMax s 0 ≤ cp3Nat (blo - 5) (clo - 5) (ivFirst.1 - 5)
        · simp [Nat.ble_eq.mpr h, h]
        · simp [nat_ble_false h, h]
      rw [hmin]; omega
  | (clo, chi) :: (dlo, dhi) :: restSp, s :: s2 :: restAi, ivFirst, (blo, bhi), acc, h => by
      simp only [sumAllLargeCliquesLoop]
      have htail : ((dlo, dhi) :: restSp).length = (s2 :: restAi).length := Nat.succ.inj h
      have ih := sumAllLargeCliquesLoop_eq_list ((dlo, dhi) :: restSp) (s2 :: restAi) ivFirst (clo, 0)
        (acc + if Nat.ble (sumCliquesMax s 0) (cp3Nat (blo - 5) (clo - 5) (dlo - 5))
               then sumCliquesMax s 0 else cp3Nat (blo - 5) (clo - 5) (dlo - 5))
        htail
      have ih0 := sumAllLargeCliquesLoop_eq_list ((dlo, dhi) :: restSp) (s2 :: restAi) ivFirst (clo, 0) 0
        htail
      rw [ih, ih0]
      have hmin : (if Nat.ble (sumCliquesMax s 0) (cp3Nat (blo - 5) (clo - 5) (dlo - 5))
                   then sumCliquesMax s 0 else cp3Nat (blo - 5) (clo - 5) (dlo - 5)) =
                  min (sumCliquesMax s 0) (cp3Nat (blo - 5) (clo - 5) (dlo - 5)) := by
        rw [Nat.min_def]; by_cases hle : sumCliquesMax s 0 ≤ cp3Nat (blo - 5) (clo - 5) (dlo - 5)
        · simp [Nat.ble_eq.mpr hle, hle]
        · simp [nat_ble_false hle, hle]
      rw [hmin]; omega
  | [_], _ :: _ :: _, _, _, _, h => by simp at h
  | _ :: _ :: _, [_], _, _, _, h => by simp at h

theorem sumAllLargeCliquesLoop_ge_suffix {d : Nat} (_hd : 0 < d) (v : Nat → Nat)
    (box : List Iv) (hbox : inBox v box) (aiFull : List (List InClique))
    (hmutex : AllSecMutex v aiFull)
    (hBoxLen : d ≤ box.length) (hAiLen : aiFull.length = d) :
    ∀ (rem k : Nat), k + rem = d →
      evalLargeCliquesSuffix d v aiFull rem k ≤
      sumAllLargeCliquesLoop (getIv box 0) (getIv box ((k + d - 1) % d))
        ((box.take d).drop k) (aiFull.drop k) 0 := by
  intro rem
  induction rem with
  | zero =>
      intro k hk
      have hkEq : k = d := by omega
      subst hkEq
      have hdrop1 : (box.take k).drop k = [] := by simp
      have hdrop2 : aiFull.drop k = [] := by simp [hAiLen]
      rw [hdrop1, hdrop2]
      simp [evalLargeCliquesSuffix, sumAllLargeCliquesLoop]
  | succ r ih =>
      intro k hk
      have hkLt : k < d := by omega
      have htakeLen : (box.take d).length = d := List.length_take_of_le hBoxLen
      have hdropSp : (box.take d).drop k = getIv box k :: (box.take d).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [htakeLen]; exact hkLt)]
        congr 1
        rw [getIv_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some, List.getElem_take]
      have hdropAi : aiFull.drop k = aiFull.getD k [] :: aiFull.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [hAiLen]; exact hkLt)]
        congr 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hAiLen]; exact hkLt),
            Option.getD_some]
      have hlenEq : ((box.take d).drop k).length = (aiFull.drop k).length := by
        simp [htakeLen, hAiLen]
      rw [sumAllLargeCliquesLoop_eq_list _ _ _ _ 0 hlenEq, Nat.zero_add, hdropSp, hdropAi]
      dsimp only [evalLargeCliquesSuffix]
      have hprev : (getIv box ((k + d - 1) % d)).1 ≤ v ((k + d - 1) % d) := (hbox _).1
      have hcur : (getIv box k).1 ≤ v k := (hbox _).1
      have hnextIv : (match (box.take d).drop (k + 1) with
                      | [] => (getIv box 0).1
                      | (dlo, _) :: _ => dlo) = (getIv box ((k + 1) % d)).1 := by
        by_cases hlast : k + 1 = d
        · have hd1 : (box.take d).drop (k + 1) = [] := by rw [hlast]; simp
          have hm1 : (k + 1) % d = 0 := by rw [hlast, Nat.mod_self]
          rw [hd1, hm1]
        · have hk1Lt : k + 1 < d := by omega
          have hd1 : (box.take d).drop (k + 1) = getIv box (k + 1) :: (box.take d).drop (k + 2) := by
            rw [List.drop_eq_getElem_cons (by rw [htakeLen]; exact hk1Lt)]
            congr 1
            rw [getIv_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some, List.getElem_take]
          rw [hd1, Nat.mod_eq_of_lt hk1Lt]
      rw [hnextIv]
      have hnext : (getIv box ((k + 1) % d)).1 ≤ v ((k + 1) % d) := (hbox _).1
      have hcp : cp3Nat (v ((k + d - 1) % d) - 5) (v k - 5) (v ((k + 1) % d) - 5) ≤
          cp3Nat ((getIv box ((k + d - 1) % d)).1 - 5) ((getIv box k).1 - 5)
                 ((getIv box ((k + 1) % d)).1 - 5) :=
        cp3Nat_anti (by omega) (by omega) (by omega)
      have hrw : evalCliquesSum v (aiFull.getD k []) ≤ sumCliquesMax (aiFull.getD k []) 0 :=
        evalCliquesSum_le_sumCliquesMax (allSecMutex_getD hmutex k)
      have hminLe : min (evalCliquesSum v (aiFull.getD k []))
            (cp3Nat (v ((k + d - 1) % d) - 5) (v k - 5) (v ((k + 1) % d) - 5)) ≤
          min (sumCliquesMax (aiFull.getD k []) 0)
            (cp3Nat ((getIv box ((k + d - 1) % d)).1 - 5) ((getIv box k).1 - 5)
                    ((getIv box ((k + 1) % d)).1 - 5)) := by omega
      have hprevNext : ((k + 1 + d - 1) % d) = k := by
        rw [show k + 1 + d - 1 = k + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hkLt]
      have hih := ih (k + 1) (by omega)
      rw [hprevNext] at hih
      have hprevCongr : ∀ (sp2 : List Iv) (ai2 : List (List InClique)) (b1 b2 b3 : Nat) (ac : Nat),
          sumAllLargeCliquesLoop (getIv box 0) (b1, b2) sp2 ai2 ac =
          sumAllLargeCliquesLoop (getIv box 0) (b1, b3) sp2 ai2 ac := by
        intro sp2
        rcases sp2 with _ | ⟨⟨c1, c2⟩, _ | ⟨⟨d1, d2⟩, restSp⟩⟩ <;>
          intro ai2 _ _ _ _ <;>
          rcases ai2 with _ | ⟨s1, _ | ⟨s2, restAi⟩⟩ <;> rfl
      rw [hprevCongr _ _ (getIv box k).1 0 (getIv box k).2 0]
      exact Nat.add_le_add hminLe hih

theorem evalLargeCliquesSuffix_narrowBySecRel {d : Nat} {v : Nat → Nat} {x blo bhi : Nat}
    (hvx : blo ≤ v x ∧ v x ≤ bhi) (ai : List (List InClique)) :
    ∀ (rem j : Nat),
      evalLargeCliquesSuffix d v ai rem j ≤
        evalLargeCliquesSuffix d v (narrowCliquesBySecRel d x blo bhi 0 ai) rem j
  | 0, _ => Nat.le_refl 0
  | r + 1, j => by
      simp only [evalLargeCliquesSuffix, getD_narrowCliquesBySecRel]
      have h2 := evalLargeCliquesSuffix_narrowBySecRel (d := d) hvx ai r (j + 1)
      split
      · have h1 := narrowCliquesInSec_sound hvx (ai.getD j []); omega
      · omega

theorem dampedLeafCheck_sound {d : Nat} (hd5 : 5 ≤ d) {v : Nat → Nat} {box : List Iv}
    (hbox : inBox v box) (hBoxLen : box.length = 5 * d)
    (outAcc : Nat) (ai : List (List InClique)) (hmutex : AllSecMutex v ai)
    (hcheck : dampedLeafCheck d box outAcc ai = true) :
    (d ≤ 8 ∧ 10 * (6 - (d : Int)) + (evalAllSmallCliques v ai : Int) - (outAcc : Int) ≤ 0) ∨
    (9 ≤ d ∧ ai.length = d ∧ 10 * (6 - (d : Int)) + (evalLargeCliquesSuffix d v ai d 0 : Int) ≤ 0) := by
  unfold dampedLeafCheck at hcheck
  by_cases hd8 : d ≤ 8
  · simp only [Nat.ble_eq.mpr hd8, ite_true] at hcheck
    left
    refine ⟨hd8, ?_⟩
    have hle := evalAllSmallCliques_le_sumAllSmallCliques hmutex
    by_cases hdEq5 : d = 5
    · subst hdEq5
      change Nat.ble (10 + sumAllSmallCliques ai 0) outAcc = true at hcheck
      rw [Nat.ble_eq] at hcheck
      omega
    · have hbeqF : Nat.beq d 5 = false := nat_beq_false hdEq5
      simp only [hbeqF, Bool.false_eq_true, ite_false, Nat.ble_eq] at hcheck
      omega
  · simp only [nat_ble_false hd8, Bool.false_eq_true, ite_false] at hcheck
    right
    have hd9 : 9 ≤ d := by omega
    have hdLen : d ≤ box.length := by omega
    rw [takeSpokes_eq d box (5, 9) (by omega) hdLen] at hcheck
    dsimp only at hcheck
    have htake : box.take d = getIv box 0 :: (box.take d).drop 1 := by
      rcases box with _ | ⟨iv0, boxRest⟩
      · simp at hdLen; omega
      · rcases d with _ | d'
        · omega
        · simp [getIv]
    rw [htake] at hcheck
    dsimp only at hcheck
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.ble_eq] at hcheck
    have hAiLen : ai.length = d := hcheck.1.2
    have hge := sumAllLargeCliquesLoop_ge_suffix (by omega : 0 < d) v box hbox ai hmutex hdLen hAiLen d 0 (Nat.zero_add d)
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega), List.drop_zero] at hge
    rw [htake] at hge
    refine ⟨hd9, hAiLen, ?_⟩
    omega

/-! ## 3. Dihedral Symmetry Prune, Gauge Jumps, & Unified `verifyB2Node_sound` -/

theorem validSpokeBox_length : ∀ (k : Nat) (sp : List Iv),
    validSpokeBox k sp = true → sp.length = k
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp [validSpokeBox] at h
  | _ + 1, [], h => by simp [validSpokeBox] at h
  | k + 1, (lo, hi) :: rest, h => by
      simp only [validSpokeBox, Bool.and_eq_true] at h
      simp [validSpokeBox_length k rest h.2]

theorem dihIdxFast_eq_mod {d s : Nat} (hd : 0 < d) (hs : s < d) (isRev : Bool) {k : Nat} (hk : k < d) :
    dihIdxFast d s isRev k =
      if isRev then (s + d - (k % d)) % d else (k + s) % d := by
  unfold dihIdxFast
  cases isRev
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hlt : k + s < d
    · simp only [Nat.blt_eq.mpr hlt, ite_true, Nat.mod_eq_of_lt hlt]
    · have hf : Nat.blt (k + s) d = false :=
        Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      simp only [hf, Bool.false_eq_true, ite_false]
      have hmod : (k + s) % d = ((k + s - d) + d) % d := congrArg (· % d) (by omega)
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (show k + s - d < d by omega)]
  · simp only [ite_true]
    rw [Nat.mod_eq_of_lt hk]
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.mod_eq_of_lt hs]
    · simp only [nat_beq_false hk0, Bool.false_eq_true, ite_false]
      by_cases hks : k ≤ s
      · simp only [Nat.ble_eq.mpr hks, ite_true]
        have heq : s + d - k = (s - k) + d := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [nat_ble_false hks, Bool.false_eq_true, ite_false]
        rw [Nat.mod_eq_of_lt (by omega)]

theorem dihIdxFast_lt {d s : Nat} (hd : 0 < d) (hs : s < d) (isRev : Bool) {k : Nat} (hk : k < d) :
    dihIdxFast d s isRev k < d := by
  rw [dihIdxFast_eq_mod hd hs isRev hk]
  split <;> exact Nat.mod_lt _ hd

theorem cmpLexList_lt_of_prefix {xs ys : List Nat} (hlen : xs.length = ys.length)
    {k : Nat} (hk : k < xs.length)
    (hpre : ∀ j < k, xs.getD j 0 = ys.getD j 0)
    (hlt : xs.getD k 0 < ys.getD k 0) :
    cmpLexList xs ys = .lt := by
  induction xs generalizing ys k with
  | nil => simp at hk
  | cons x xs ih =>
      rcases ys with _ | ⟨y, ys⟩
      · simp at hlen
      · rcases k with _ | k'
        · simp only [List.getD_cons_zero] at hlt
          unfold cmpLexList
          rw [Nat.compare_eq_lt.mpr hlt]
        · have h0 := hpre 0 (by omega)
          simp only [List.getD_cons_zero] at h0
          subst h0
          unfold cmpLexList
          rw [Nat.compare_eq_eq.mpr rfl]
          exact ih (Nat.succ.inj hlen) (by simp at hk; omega)
            (fun j hj => by simpa [List.getD_cons_succ] using hpre (j + 1) (by omega))
            (by simpa [List.getD_cons_succ] using hlt)

theorem checkCanonPrune_false_of_canon {d : Nat} (hd : 0 < d) {link : List Nat}
    (hlen : link.length = d) (hcan : isCanonLinkPure link = true)
    {box : List Iv} (hbox : ∀ k < d, (getIv box k).1 ≤ link.getD k 0 ∧ link.getD k 0 ≤ (getIv box k).2)
    (s : Nat) (isRev : Bool) :
    checkCanonPrune d box s isRev = false := by
  unfold checkCanonPrune
  by_cases hsB : Nat.blt s d = true
  · simp only [hsB, Bool.true_and]
    have hs : s < d := Nat.blt_eq.mp hsB
    let dihW : List Nat := (List.range d).map fun i => link.getD (dihIdxFast d s isRev i) 0
    have hdihLen : dihW.length = d := by simp [dihW]
    have hdihGet : ∀ i < d, dihW.getD i 0 = link.getD (dihIdxFast d s isRev i) 0 := by
      intro i hi
      have hmap : ∀ (f : Nat → Nat), ((List.range d).map f).getD i 0 = f i := by
        intro f; unfold List.getD
        have hlt : i < ((List.range d).map f).length := by simp [hi]
        rw [List.getElem?_eq_getElem hlt]; simp
      exact hmap _
    have hnotLt : cmpLexList dihW link ≠ .lt := by
      unfold isCanonLinkPure at hcan
      rw [hlen] at hcan
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcan
      have hsr := hcan s hs
      cases isRev
      · have heqW : dihW = ((List.range d).map fun i => link.getD ((i + s) % d) 0) := by
          apply List.ext_getElem (by simp [dihW])
          intro i hi1 _
          simp only [dihW, List.getElem_map, List.getElem_range]
          have hiLt : i < d := by simpa [dihW] using hi1
          rw [dihIdxFast_eq_mod hd hs false hiLt]; rfl
        rw [heqW]; exact hsr.1
      · have heqW : dihW = ((List.range d).map fun i => link.getD ((s + d - (i % d)) % d) 0) := by
          apply List.ext_getElem (by simp [dihW])
          intro i hi1 _
          simp only [dihW, List.getElem_map, List.getElem_range]
          have hiLt : i < d := by simpa [dihW] using hi1
          rw [dihIdxFast_eq_mod hd hs true hiLt]; rfl
        rw [heqW]; exact hsr.2
    have hgo : ∀ fuel k, k + fuel = d →
        (∀ j < k, dihW.getD j 0 = link.getD j 0) →
        checkCanonPrune.go d box s isRev fuel k = false := by
      intro fuel
      induction fuel with
      | zero => intros; rfl
      | succ f ih =>
          intro k hk hpre
          have hkLt : k < d := by omega
          unfold checkCanonPrune.go
          dsimp only
          have htkLt : dihIdxFast d s isRev k < d := dihIdxFast_lt hd hs isRev hkLt
          by_cases htkEq : Nat.beq (dihIdxFast d s isRev k) k = true
          · simp only [htkEq, ite_true]
            have htkk : dihIdxFast d s isRev k = k := Nat.eq_of_beq_eq_true htkEq
            exact ih (k + 1) (by omega) fun j hj => by
              by_cases hjk : j < k
              · exact hpre j hjk
              · have hjEq : j = k := by omega
                rw [hjEq, hdihGet k hkLt, htkk]
          · have htkF : Nat.beq (dihIdxFast d s isRev k) k = false := Bool.eq_false_iff.mpr htkEq
            simp only [htkF, Bool.false_eq_true, ite_false]
            rcases hbT : getIv box (dihIdxFast d s isRev k) with ⟨loT, hiT⟩
            rcases hbO : getIv box k with ⟨loO, hiO⟩
            dsimp only
            have hvT := hbox (dihIdxFast d s isRev k) htkLt; rw [hbT] at hvT
            have hvO := hbox k hkLt; rw [hbO] at hvO
            by_cases hltB : Nat.blt hiT loO = true
            · have hlt : hiT < loO := Nat.blt_eq.mp hltB
              have hvalLt : dihW.getD k 0 < link.getD k 0 := by
                rw [hdihGet k hkLt]; omega
              exact absurd (cmpLexList_lt_of_prefix (by rw [hdihLen, hlen])
                (by rw [hdihLen]; exact hkLt) hpre hvalLt) hnotLt
            · have hltBF : Nat.blt hiT loO = false := Bool.eq_false_iff.mpr hltB
              simp only [hltBF, Bool.false_eq_true, ite_false]
              by_cases heqB : Nat.beq hiT loO = true
              · simp only [heqB, ite_true]
                have heq : hiT = loO := Nat.eq_of_beq_eq_true heqB
                by_cases hvLt : link.getD (dihIdxFast d s isRev k) 0 < link.getD k 0
                · have hvalLt : dihW.getD k 0 < link.getD k 0 := by
                    rw [hdihGet k hkLt]; exact hvLt
                  exact absurd (cmpLexList_lt_of_prefix (by rw [hdihLen, hlen])
                    (by rw [hdihLen]; exact hkLt) hpre hvalLt) hnotLt
                · have hvEq : link.getD (dihIdxFast d s isRev k) 0 = link.getD k 0 := by omega
                  exact ih (k + 1) (by omega) fun j hj => by
                    by_cases hjk : j < k
                    · exact hpre j hjk
                    · have hjEq : j = k := by omega
                      rw [hjEq, hdihGet k hkLt, hvEq]
              · have heqBF : Nat.beq hiT loO = false := Bool.eq_false_iff.mpr heqB
                simp [heqBF]
    exact hgo d 0 (Nat.zero_add d) (fun _ hj => by omega)
  · exact Bool.eq_false_iff.mpr fun hc => hsB ((Bool.and_eq_true _ _).mp hc).1

theorem checkGaugeJump_sound {d gaugeCount : Nat} {gHalves : List Nat} {gTree : BinTrie (List Iv)}
    {v : Nat → Nat} {box : List Iv} (hbox : inBox v box)
    {gid rot : Nat} {isRev : Bool}
    (hchk : checkGaugeJump d gaugeCount gHalves gTree box gid rot isRev = true) :
    gid < gaugeCount ∧ rot < d ∧
    let gSp := lookupTrie [] gTree gHalves gid
    validSpokeBox d gSp = true ∧
    ∀ i < d,
      let tk := dihIdxFast d rot isRev i
      (getIv gSp i).1 ≤ v tk ∧ v tk ≤ (getIv gSp i).2 := by
  unfold checkGaugeJump at hchk
  dsimp only at hchk
  have h1 := (Bool.and_eq_true _ _).mp hchk
  have h2 := (Bool.and_eq_true _ _).mp h1.2
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have hgid : gid < gaugeCount := Nat.blt_eq.mp h1.1
  have hrot : rot < d := Nat.blt_eq.mp h3.1
  have hvSp : validSpokeBox d (lookupTrie [] gTree gHalves gid) = true := h3.2
  have hgo : checkGaugeJump.goSp d box rot isRev 0 (lookupTrie [] gTree gHalves gid) = true := h2.2
  have hspLen : (lookupTrie [] gTree gHalves gid).length = d := validSpokeBox_length d _ hvSp
  refine ⟨hgid, hrot, hvSp, ?_⟩
  have hgoSound : ∀ (i0 : Nat) (rem : List Iv), i0 + rem.length = d →
      checkGaugeJump.goSp d box rot isRev i0 rem = true →
      ∀ j < rem.length,
        let tk := dihIdxFast d rot isRev (i0 + j)
        (getIv rem j).1 ≤ v tk ∧ v tk ≤ (getIv rem j).2 := by
    intro i0 rem
    induction rem generalizing i0 with
    | nil => intros _ _ _ hj; simp at hj
    | cons iv rest ih =>
        rcases iv with ⟨hlo, hhi⟩
        intro hsum hg j hj
        unfold checkGaugeJump.goSp at hg
        dsimp only at hg
        rcases hbk : getIv box (dihIdxFast d rot isRev i0) with ⟨b0, b1⟩
        rw [hbk] at hg
        dsimp only at hg
        by_cases hcond : (Nat.ble hlo b0 && Nat.ble b1 hhi) = true
        · simp only [hcond, ite_true] at hg
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hcond
          rcases j with _ | j'
          · simp only [Nat.add_zero, getIv]
            have hvTk := hbox (dihIdxFast d rot isRev i0)
            rw [hbk] at hvTk
            omega
          · simp only [getIv, show i0 + (j' + 1) = (i0 + 1) + j' by omega]
            exact ih (i0 + 1) (by simp at hsum ⊢; omega) hg j' (by simp at hj; omega)
        · have hf : (Nat.ble hlo b0 && Nat.ble b1 hhi) = false := Bool.eq_false_iff.mpr hcond
          simp [hf] at hg
  intro i hi
  simpa using hgoSound 0 (lookupTrie [] gTree gHalves gid) (by omega) hgo i (by omega)

theorem verifyB2Node_sound {allowRoot : Bool} {d embCount gaugeCount : Nat} (hd5 : 5 ≤ d)
    (embHalves : List Nat) (embTree : BinTrie (List CondIv))
    (gHalves : List Nat) (gTree : BinTrie (List Iv))
    {v : Nat → Nat}
    (hNoCanon : allowRoot = true → ∀ box', inBox v box' → ∀ s isRev, checkCanonPrune d box' s isRev = false) :
    ∀ (tr : B2Node) (box : List Iv) (outAcc : Nat) (ao : List OutRule) (ai : List (List InClique)),
      inBox v box →
      box.length = 5 * d →
      AllSecMutex v ai →
      verifyB2Node allowRoot d embCount gaugeCount embHalves embTree gHalves gTree box outAcc ao ai tr = true →
      ((d ≤ 8 ∧ 10 * (6 - (d : Int)) + (evalAllSmallCliques v ai : Int) - ((outAcc + evalOutList v ao : Nat) : Int) ≤ 0) ∨
       (9 ≤ d ∧ ai.length = d ∧ 10 * (6 - (d : Int)) + (evalLargeCliquesSuffix d v ai d 0 : Int) ≤ 0) ∨
       (∃ eid < embCount, ∃ rot < d, ∃ isRev : Bool,
          evalCondIvDihV d rot isRev v (lookupTrie [] embTree embHalves eid) = true) ∨
       (allowRoot = true ∧ ∃ gid < gaugeCount, ∃ rot < d, ∃ isRev : Bool,
          let gSp := lookupTrie [] gTree gHalves gid
          validSpokeBox d gSp = true ∧
          ∀ i < d,
            let tk := dihIdxFast d rot isRev i
            (getIv gSp i).1 ≤ v tk ∧ v tk ≤ (getIv gSp i).2))
  | .Z, box, outAcc, ao, ai, hbox, hlen, hmutex, htr => by
      unfold verifyB2Node at htr
      rcases dampedLeafCheck_sound hd5 hbox hlen outAcc ai hmutex htr with ⟨hd8, h1⟩ | ⟨hd9, hai, h2⟩
      · left; exact ⟨hd8, by omega⟩
      · right; left; exact ⟨hd9, hai, h2⟩
  | .E eid rot isRev, box, _, _, _, hbox, _, _, htr => by
      unfold verifyB2Node at htr
      rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at htr
      right; right; left
      exact ⟨eid, htr.1.1, rot, htr.1.2, isRev, condForcedDih_sound (by omega) htr.1.2 hbox _ htr.2⟩
  | .C s isRev, box, _, _, _, hbox, _, _, htr => by
      unfold verifyB2Node at htr
      rw [Bool.and_eq_true] at htr
      have hf := hNoCanon htr.1 box hbox s isRev
      rw [hf] at htr
      cases htr.2
  | .G gid rot isRev, box, _, _, _, hbox, _, _, htr => by
      unfold verifyB2Node at htr
      rw [Bool.and_eq_true] at htr
      obtain ⟨hgid, hrot, hvSp, hspIn⟩ := checkGaugeJump_sound hbox htr.2
      right; right; right
      exact ⟨htr.1, gid, hgid, rot, hrot, isRev, hvSp, hspIn⟩
  | .S x mid lo hi, box, outAcc, ao, ai, hbox, hlen, hmutex, htr => by
      unfold verifyB2Node at htr
      rcases hbk : getIv box x with ⟨blo, bhi⟩
      rw [hbk] at htr
      dsimp only at htr
      rcases hno1 : narrowOut x blo mid ao outAcc with ⟨ao1, acc1⟩
      rcases hno2 : narrowOut x (mid + 1) bhi ao outAcc with ⟨ao2, acc2⟩
      rw [hno1, hno2] at htr
      dsimp only at htr
      have h1 := (Bool.and_eq_true _ _).mp htr
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      have h3 := (Bool.and_eq_true _ _).mp h2.1
      have h4 := (Bool.and_eq_true _ _).mp h1.2
      have hxlt : x < 5 * d := Nat.blt_eq.mp h3.1
      have hbm : blo ≤ mid := Nat.ble_eq.mp h3.2
      have hmb : mid < bhi := Nat.blt_eq.mp h2.2
      have hlo := h4.1
      have hhi := h4.2
      clear h1 h2 h3 h4 htr
      have hvx := hbox x
      rw [hbk] at hvx
      have hxBox : x < box.length := by omega
      by_cases hvle : v x ≤ mid
      · have hv1 : blo ≤ v x ∧ v x ≤ mid := ⟨hvx.1, hvle⟩
        have hbox1 : inBox v (setIv x (blo, mid) box) := by
          intro k
          rw [getIv_setIv box x (blo, mid) k hxBox]
          by_cases hkx : k = x
          · subst hkx; simp [hv1.1, hv1.2]
          · simp [hkx]; exact hbox k
        have hlen1 : (setIv x (blo, mid) box).length = 5 * d := by rw [setIv_length, hlen]
        have hmut1 : AllSecMutex v (narrowCliquesBySecRel d x blo mid 0 ai) :=
          narrowCliquesBySecRel_mutex hv1 0 hmutex
        have hout1 := narrowOut_sound hv1 ao outAcc
        dsimp only at hout1
        rw [hno1] at hout1
        rcases verifyB2Node_sound hd5 embHalves embTree gHalves gTree hNoCanon lo
            (setIv x (blo, mid) box) acc1 ao1
            (narrowCliquesBySecRel d x blo mid 0 ai) hbox1 hlen1 hmut1 hlo with
          ⟨hd8, h1⟩ | ⟨hd9, hai1, h2⟩ | hemb | hgauge
        · left
          have hin1 := evalAllSmallCliques_narrowBySecRel (d := d) hv1 0 ai
          rw [hout1] at h1
          exact ⟨hd8, by omega⟩
        · right; left
          have hin1 := evalLargeCliquesSuffix_narrowBySecRel (d := d) hv1 ai d 0
          rw [length_narrowCliquesBySecRel] at hai1
          exact ⟨hd9, hai1, by omega⟩
        · right; right; left; exact hemb
        · right; right; right; exact hgauge
      · have hv2 : mid + 1 ≤ v x ∧ v x ≤ bhi := ⟨by omega, hvx.2⟩
        have hbox2 : inBox v (setIv x (mid + 1, bhi) box) := by
          intro k
          rw [getIv_setIv box x (mid + 1, bhi) k hxBox]
          by_cases hkx : k = x
          · subst hkx; simp [hv2.1, hv2.2]
          · simp [hkx]; exact hbox k
        have hlen2 : (setIv x (mid + 1, bhi) box).length = 5 * d := by rw [setIv_length, hlen]
        have hmut2 : AllSecMutex v (narrowCliquesBySecRel d x (mid + 1) bhi 0 ai) :=
          narrowCliquesBySecRel_mutex hv2 0 hmutex
        have hout2 := narrowOut_sound hv2 ao outAcc
        dsimp only at hout2
        rw [hno2] at hout2
        rcases verifyB2Node_sound hd5 embHalves embTree gHalves gTree hNoCanon hi
            (setIv x (mid + 1, bhi) box) acc2 ao2
            (narrowCliquesBySecRel d x (mid + 1) bhi 0 ai) hbox2 hlen2 hmut2 hhi with
          ⟨hd8, h1⟩ | ⟨hd9, hai2, h2⟩ | hemb | hgauge
        · left
          have hin2 := evalAllSmallCliques_narrowBySecRel (d := d) hv2 0 ai
          rw [hout2] at h1
          exact ⟨hd8, by omega⟩
        · right; left
          have hin2 := evalLargeCliquesSuffix_narrowBySecRel (d := d) hv2 ai d 0
          rw [length_narrowCliquesBySecRel] at hai2
          exact ⟨hd9, hai2, by omega⟩
        · right; right; left; exact hemb
        · right; right; right; exact hgauge

theorem initSelectAndClique_length (d : Nat) (spFull : List Iv) :
    ∀ (sps : List Iv) (bs : List SecBuckets),
      sps.length = bs.length →
      (initSelectAndClique d spFull sps bs).length = sps.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (_lo, _hi) :: sps, _b :: bs, h => by
      simp only [initSelectAndClique, List.length_cons]
      rw [initSelectAndClique_length d spFull sps bs (Nat.succ.inj h)]

theorem initSelectAndClique_getD (d : Nat) (spFull : List Iv) :
    ∀ (sps : List Iv) (bs : List SecBuckets) (i : Nat),
      i < sps.length → sps.length = bs.length →
      (initSelectAndClique d spFull sps bs).getD i [] =
        initNarrowCliquesInSec d spFull
          (buildMutexCliques (selectBuckets (getIv sps i).1 (getIv sps i).2 (bs.getD i ([], [], [], []))))
  | [], _, _, hi, _ => by simp at hi
  | _ :: _, [], _, _, hlen => by simp at hlen
  | (_lo, _hi) :: _, _b :: _, 0, _, _ => by simp [initSelectAndClique, getIv]
  | (_lo, _hi) :: sps, b :: bs, i + 1, hiIdx, hlen => by
      simp only [initSelectAndClique, List.getD_cons_succ, getIv]
      exact initSelectAndClique_getD d spFull sps bs i (by simp at hiIdx; omega) (Nat.succ.inj hlen)

theorem initSelectAndClique_mutex {d : Nat} {v : Nat → Nat} {spFull : List Iv}
    (hsp : ∀ k < d, (getIv spFull k).1 ≤ v k ∧ v k ≤ (getIv spFull k).2) :
    ∀ (sps : List Iv) (bs : List SecBuckets),
      AllSecMutex v (initSelectAndClique d spFull sps bs)
  | [], _ => fun _ hm => by cases hm
  | _ :: _, [] => fun _ hm => by cases hm
  | (lo, hi) :: sps, b :: bs => by
      intro s hs
      simp only [initSelectAndClique] at hs
      rcases List.mem_cons.mp hs with rfl | hrest
      · exact initNarrowCliquesInSec_mutex hsp (buildMutexCliques_mutex v (selectBuckets lo hi b))
      · exact initSelectAndClique_mutex hsp sps bs s hrest

theorem checkGaugeCheckpoint_sound {d embCount : Nat} (hd5 : 5 ≤ d)
    (embHalves : List Nat) (b2Init : List Iv)
    (outRules : List OutRule) (secBuckets : List SecBuckets)
    (embTree : BinTrie (List CondIv)) (sp : List Iv) (tr : B2Node)
    (hSecLen : secBuckets.length = d)
    {v : Nat → Nat}
    (hsp : ∀ k < d, (getIv sp k).1 ≤ v k ∧ v k ≤ (getIv sp k).2)
    (hb2 : ∀ k, d ≤ k → k < 5 * d → 5 ≤ v k ∧ v k ≤ 9)
    (hoob : ∀ k, 5 * d ≤ k → v k ≤ 100)
    (hcheck : checkGaugeCheckpoint d embCount embHalves b2Init outRules secBuckets embTree sp tr = true) :
    ((d ≤ 8 ∧ 10 * (6 - (d : Int)) +
        (evalAllInSmall v ((List.range d).map fun i =>
          selectBuckets (getIv sp i).1 (getIv sp i).2 (secBuckets.getD i ([], [], [], []))) : Int) -
        (evalOutList v outRules : Int) ≤ 0) ∨
     (9 ≤ d ∧ 10 * (6 - (d : Int)) +
        (evalLargeSuffix d v ((List.range d).map fun i =>
          selectBuckets (getIv sp i).1 (getIv sp i).2 (secBuckets.getD i ([], [], [], []))) d 0 : Int) ≤ 0) ∨
     (∃ eid < embCount, ∃ rot < d, ∃ isRev : Bool,
        evalCondIvDihV d rot isRev v (lookupTrie [] embTree embHalves eid) = true)) := by
  unfold checkGaugeCheckpoint at hcheck
  rcases hino : initNarrowOut d sp outRules 0 with ⟨ao0, acc0⟩
  rw [hino] at hcheck
  dsimp only at hcheck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨hvSp, hb2LenB⟩, hb2All⟩, htr⟩ := hcheck
  have hspLen : sp.length = d := validSpokeBox_length d sp hvSp
  have hb2Len : b2Init.length = 4 * d := Nat.eq_of_beq_eq_true hb2LenB
  have hboxLen : (sp ++ b2Init).length = 5 * d := by simp [hspLen, hb2Len]; omega
  have hbox : inBox v (sp ++ b2Init) := by
    intro k
    by_cases hkd : k < d
    · rw [getIv_append_left sp b2Init k (by omega)]
      exact hsp k hkd
    · by_cases hk5 : k < 5 * d
      · rw [getIv_append_right sp b2Init k (by omega), hspLen]
        have hidx : k - d < b2Init.length := by omega
        have hmem : getIv b2Init (k - d) ∈ b2Init := by
          rw [getIv_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact List.getElem_mem hidx
        have hall := List.all_eq_true.mp hb2All (getIv b2Init (k - d)) hmem
        rcases hgv : getIv b2Init (k - d) with ⟨lo, hi⟩
        rw [hgv] at hall
        dsimp only at hall
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hall
        rw [hall.1, hall.2]
        exact hb2 k (by omega) hk5
      · have hge : (sp ++ b2Init).length ≤ k := by omega
        rw [getIv_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
        exact ⟨Nat.zero_le _, hoob k (by omega)⟩
  let selList := (List.range d).map fun i =>
    selectBuckets (getIv sp i).1 (getIv sp i).2 (secBuckets.getD i ([], [], [], []))
  let ai0 := initSelectAndClique d sp sp secBuckets
  have hai0Len : ai0.length = d := by
    dsimp only [ai0]; rw [initSelectAndClique_length d sp sp secBuckets (by omega), hspLen]
  have hmut0 : AllSecMutex v ai0 := initSelectAndClique_mutex hsp sp secBuckets
  have hai0Get : ∀ i < d, evalInSec v (selList.getD i []) ≤ evalCliquesSum v (ai0.getD i []) := by
    intro i hi
    have h1 : selList.getD i [] =
        selectBuckets (getIv sp i).1 (getIv sp i).2 (secBuckets.getD i ([], [], [], [])) := by
      have hmap : ∀ (f : Nat → List InRule), ((List.range d).map f).getD i [] = f i := by
        intro f; unfold List.getD
        have hlt : i < ((List.range d).map f).length := by simp [hi]
        rw [List.getElem?_eq_getElem hlt]; simp
      exact hmap _
    have h2 : ai0.getD i [] =
        initNarrowCliquesInSec d sp
          (buildMutexCliques (selectBuckets (getIv sp i).1 (getIv sp i).2 (secBuckets.getD i ([], [], [], [])))) :=
      initSelectAndClique_getD d sp sp secBuckets i (by omega) (by omega)
    rw [h1, h2, ← buildMutexCliques_eval v]
    exact initNarrowCliquesInSec_sound hsp _
  have hout0 := initNarrowOut_sound hsp outRules 0
  dsimp only at hout0
  rw [hino, Nat.zero_add] at hout0
  rcases verifyB2Node_sound hd5 embHalves embTree [] (.leaf []) (fun h => by cases h)
      tr (sp ++ b2Init) acc0 ao0 ai0 hbox hboxLen hmut0 htr with
    ⟨hd8, h1⟩ | ⟨hd9, _, h2⟩ | hemb | ⟨hfalse, _⟩
  · left
    rw [hout0] at h1
    have hleSmall : evalAllInSmall v selList ≤ evalAllSmallCliques v ai0 := by
      have hgen : ∀ (l1 : List (List InRule)) (l2 : List (List InClique)),
          l1.length = l2.length →
          (∀ j < l1.length, evalInSec v (l1.getD j []) ≤ evalCliquesSum v (l2.getD j [])) →
          evalAllInSmall v l1 ≤ evalAllSmallCliques v l2 := by
        intro l1
        induction l1 with
        | nil => intro l2 hl _; cases l2 <;> simp [evalAllInSmall, evalAllSmallCliques] at hl ⊢
        | cons x xs ih =>
            intro l2 hl hpt
            rcases l2 with _ | ⟨y, ys⟩
            · simp at hl
            · simp only [evalAllInSmall, evalAllSmallCliques]
              have h0 := hpt 0 (by simp)
              simp only [List.getD_cons_zero] at h0
              have hs := ih ys (Nat.succ.inj hl) (fun j hj => by
                simpa [List.getD_cons_succ] using hpt (j + 1) (by simp; omega))
              omega
      exact hgen selList ai0 (by simp [selList, hai0Len]) (fun j hj => hai0Get j (by simp [selList] at hj; exact hj))
    dsimp only [selList] at hleSmall
    exact ⟨hd8, by omega⟩
  · right; left
    have hleLarge : evalLargeSuffix d v selList d 0 ≤ evalLargeCliquesSuffix d v ai0 d 0 := by
      have hgen : ∀ rem j, j + rem = d →
          evalLargeSuffix d v selList rem j ≤ evalLargeCliquesSuffix d v ai0 rem j := by
        intro rem
        induction rem with
        | zero => intros; exact Nat.le_refl 0
        | succ r ih =>
            intro j hj
            simp only [evalLargeSuffix, evalLargeCliquesSuffix]
            have hpt := hai0Get j (by omega)
            have hs := ih (j + 1) (by omega)
            omega
      exact hgen d 0 (Nat.zero_add d)
    dsimp only [selList] at hleLarge
    exact ⟨hd9, by omega⟩
  · right; right; exact hemb
  · cases hfalse

set_option linter.deprecated false

/-! ## 4. First-Principles Rule Compilation Soundness (`compileOutRules` & `compileInBuckets`) -/

def condsSatPureLocal (α : Nat → Nat) (cs : List Cond) : Bool :=
  cs.all fun c => decide (c.lo ≤ α c.varCode ∧ α c.varCode ≤ c.hi)

def evalInstListLocal (α : Nat → Nat) : List InstPure → Int
  | [] => 0
  | I :: rest => (if condsSatPureLocal α I.conds then I.weight else 0) + evalInstListLocal α rest

theorem evalInstListLocal_append (α : Nat → Nat) (a b : List InstPure) :
    evalInstListLocal α (a ++ b) = evalInstListLocal α a + evalInstListLocal α b := by
  induction a with
  | nil => simp [evalInstListLocal]
  | cons x xs ih => simp only [List.cons_append, evalInstListLocal, ih]; omega

private theorem eval_fitSpoke_combine {α : Nat → Nat}
    (oSp oHat oFans oRest : Option (List Cond))
    (hR0 : (match oRest with | some rawC => condsSatPureLocal α rawC | none => false) = false) :
    (match
      match
        match oSp with
        | none => none
        | some cSp =>
          match oHat with
          | none => none
          | some cHat =>
            match oFans with
            | none => none
            | some cFans => some (cSp ++ cHat ++ cFans),
        oRest with
      | some c1, some c2 => some (c1 ++ c2) | _, _ => none with
     | some rawC => condsSatPureLocal α rawC | none => false) = false := by
  cases oSp
  · rfl
  · cases oHat
    · rfl
    · cases oFans
      · rfl
      · cases oRest
        · rfl
        · dsimp only at hR0 ⊢
          unfold condsSatPureLocal at hR0 ⊢
          simp only [List.all_append, hR0, Bool.and_false]

private theorem eval_fitSpoke_spFalse {α : Nat → Nat}
    (oSp oHat oFans oRest : Option (List Cond))
    (hS0 : (match oSp with | some cSp => condsSatPureLocal α cSp | none => false) = false) :
    (match
      match
        match oSp with
        | none => none
        | some cSp =>
          match oHat with
          | none => none
          | some cHat =>
            match oFans with
            | none => none
            | some cFans => some (cSp ++ cHat ++ cFans),
        oRest with
      | some c1, some c2 => some (c1 ++ c2) | _, _ => none with
     | some rawC => condsSatPureLocal α rawC | none => false) = false := by
  cases oSp
  · rfl
  · dsimp only at hS0
    cases oHat
    · rfl
    · cases oFans
      · rfl
      · cases oRest
        · rfl
        · dsimp only
          unfold condsSatPureLocal at hS0 ⊢
          simp only [List.all_append, hS0, Bool.false_and]

theorem evalCondIv_append (v : Nat → Nat) (a b : List CondIv) :
    evalCondIv v (a ++ b) = (evalCondIv v a && evalCondIv v b) := by
  induction a with
  | nil => simp [evalCondIv]
  | cons c cs ih =>
      rcases c with ⟨k, lo, hi⟩
      simp only [List.cons_append, evalCondIv, ih]
      cases Nat.ble lo (v k) && Nat.ble (v k) hi <;> rfl

theorem evalOutList_append (v : Nat → Nat) (a b : List OutRule) :
    evalOutList v (a ++ b) = evalOutList v a + evalOutList v b := by
  induction a with
  | nil => simp [evalOutList]
  | cons r rs ih =>
      rcases r with ⟨w, cs⟩
      simp only [List.cons_append, evalOutList, ih]; omega

theorem evalInSec_append (v : Nat → Nat) (a b : List InRule) :
    evalInSec v (a ++ b) = evalInSec v a + evalInSec v b := by
  induction a with
  | nil => simp [evalInSec]
  | cons r rs ih =>
      rcases r with ⟨w, brs⟩
      simp only [List.cons_append, evalInSec, ih]; omega

theorem evalBrs_append (v : Nat → Nat) (a b : List (List CondIv)) :
    evalBrs v (a ++ b) = (evalBrs v a || evalBrs v b) := by
  induction a with
  | nil => simp [evalBrs]
  | cons c cs ih =>
      simp only [List.cons_append, evalBrs, ih]
      cases evalCondIv v c <;> rfl

theorem mem_insCondIv (c : CondIv) :
    ∀ (xs : List CondIv) (y : CondIv), y ∈ insCondIv c xs ↔ y = c ∨ y ∈ xs
  | [], y => by simp [insCondIv]
  | x :: xs, y => by
      unfold insCondIv
      by_cases h : Nat.ble c.1 x.1 = true
      · simp only [h, ite_true, List.mem_cons]
      · have hf : Nat.ble c.1 x.1 = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ite_false, List.mem_cons, mem_insCondIv c xs y]
        exact ⟨fun h1 => h1.elim (fun hx => Or.inr (Or.inl hx)) (fun hr => hr.elim Or.inl (fun hxs => Or.inr (Or.inr hxs))),
               fun h2 => h2.elim (fun hc => Or.inr (Or.inl hc)) (fun hr => hr.elim Or.inl (fun hxs => Or.inr (Or.inr hxs)))⟩

theorem mem_sortCondIv :
    ∀ (raw : List CondIv) (y : CondIv), y ∈ sortCondIv raw ↔ y ∈ raw
  | [], y => by simp [sortCondIv]
  | c :: cs, y => by simp only [sortCondIv, mem_insCondIv, mem_sortCondIv, List.mem_cons]

theorem evalCondIv_iff_all (v : Nat → Nat) :
    ∀ (cs : List CondIv), evalCondIv v cs = true ↔ ∀ c ∈ cs, c.2.1 ≤ v c.1 ∧ v c.1 ≤ c.2.2
  | [] => by simp [evalCondIv]
  | (k, lo, hi) :: rest => by
      unfold evalCondIv
      by_cases hc : (Nat.ble lo (v k) && Nat.ble (v k) hi) = true
      · simp only [hc, ite_true, evalCondIv_iff_all v rest, List.mem_cons, forall_eq_or_imp]
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc
        exact ⟨fun hr => ⟨hc, hr⟩, fun h => h.2⟩
      · have hcf : (Nat.ble lo (v k) && Nat.ble (v k) hi) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ite_false, List.mem_cons, forall_eq_or_imp, false_iff]
        intro ⟨h1, _⟩
        apply hc
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
        exact h1

theorem mergeCondIvAux_iff (v : Nat → Nat) :
    ∀ (cur : CondIv) (rest : List CondIv),
      (match mergeCondIvAux cur rest with
       | some cs => evalCondIv v cs
       | none => false) = evalCondIv v (cur :: rest)
  | (k1, lo1, hi1), [] => by
      unfold mergeCondIvAux
      by_cases hle : Nat.ble lo1 hi1 = true
      · simp [hle, evalCondIv]
      · have hf : Nat.ble lo1 hi1 = false := Bool.eq_false_iff.mpr hle
        simp only [hf, Bool.false_eq_true, ite_false]
        symm
        apply Bool.eq_false_iff.mpr
        intro hc
        have hall := (evalCondIv_iff_all v _).mp hc (k1, lo1, hi1) List.mem_cons_self
        dsimp only at hall
        apply hle; rw [Nat.ble_eq]; omega
  | (k1, lo1, hi1), (k2, lo2, hi2) :: rest => by
      unfold mergeCondIvAux
      by_cases heqB : Nat.beq k1 k2 = true
      · simp only [heqB, ite_true]
        have hk : k1 = k2 := Nat.eq_of_beq_eq_true heqB
        subst hk
        let lo := if Nat.ble lo1 lo2 then lo2 else lo1
        let hi := if Nat.ble hi1 hi2 then hi1 else hi2
        have hloMax : lo = max lo1 lo2 := by
          dsimp [lo]; by_cases h1 : lo1 ≤ lo2
          · simp [Nat.ble_eq.mpr h1, Nat.max_eq_right h1]
          · simp [nat_ble_false h1, Nat.max_eq_left (show lo2 ≤ lo1 by omega)]
        have hhiMin : hi = min hi1 hi2 := by
          dsimp [hi]; by_cases h2 : hi1 ≤ hi2
          · simp [Nat.ble_eq.mpr h2, Nat.min_eq_left h2]
          · simp [nat_ble_false h2, Nat.min_eq_right (show hi2 ≤ hi1 by omega)]
        change (match if Nat.blt hi lo = true then none else mergeCondIvAux (k1, lo, hi) rest with
                | some cs => evalCondIv v cs | none => false) = _
        by_cases hblt : Nat.blt hi lo = true
        · simp only [hblt, ite_true]
          have hlt : hi < lo := Nat.blt_eq.mp hblt
          symm; apply Bool.eq_false_iff.mpr; intro hc
          have ha := (evalCondIv_iff_all v _).mp hc
          have h1 := ha (k1, lo1, hi1) List.mem_cons_self
          have h2 := ha (k1, lo2, hi2) (List.mem_cons_of_mem _ List.mem_cons_self)
          dsimp only at h1 h2
          omega
        · have hbltF : Nat.blt hi lo = false := Bool.eq_false_iff.mpr hblt
          simp only [hbltF, Bool.false_eq_true, ite_false]
          rw [mergeCondIvAux_iff v (k1, lo, hi) rest]
          apply Bool.eq_iff_iff.mpr
          rw [evalCondIv_iff_all, evalCondIv_iff_all]
          simp only [List.mem_cons, forall_eq_or_imp]
          constructor
          · rintro ⟨⟨hm1, hm2⟩, hr⟩
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hr⟩
          · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, hr⟩
            exact ⟨⟨by omega, by omega⟩, hr⟩
      · have heqF : Nat.beq k1 k2 = false := Bool.eq_false_iff.mpr heqB
        simp only [heqF, Bool.false_eq_true, ite_false]
        by_cases hblt : Nat.blt hi1 lo1 = true
        · simp only [hblt, ite_true]
          have hlt : hi1 < lo1 := Nat.blt_eq.mp hblt
          symm; apply Bool.eq_false_iff.mpr; intro hc
          have h1 := (evalCondIv_iff_all v _).mp hc (k1, lo1, hi1) List.mem_cons_self
          dsimp only at h1; omega
        · have hbltF : Nat.blt hi1 lo1 = false := Bool.eq_false_iff.mpr hblt
          simp only [hbltF, Bool.false_eq_true, ite_false]
          have ih := mergeCondIvAux_iff v (k2, lo2, hi2) rest
          cases hm : mergeCondIvAux (k2, lo2, hi2) rest <;> rw [hm] at ih
          · dsimp only at ih ⊢
            symm; apply Bool.eq_false_iff.mpr; intro hc
            unfold evalCondIv at hc
            split at hc
            · rw [← ih] at hc; cases hc
            · cases hc
          · rename_i r
            dsimp only at ih ⊢
            unfold evalCondIv
            rw [ih]

theorem normCondIv_iff (v : Nat → Nat) (raw : List CondIv) :
    (match normCondIv raw with
     | some cs => evalCondIv v cs
     | none => false) = evalCondIv v raw := by
  unfold normCondIv
  have hperm : evalCondIv v (sortCondIv raw) = evalCondIv v raw := by
    apply Bool.eq_iff_iff.mpr
    rw [evalCondIv_iff_all, evalCondIv_iff_all]
    exact ⟨fun h c hc => h c ((mem_sortCondIv raw c).mpr hc),
           fun h c hc => h c ((mem_sortCondIv raw c).mp hc)⟩
  rw [← hperm]
  cases sortCondIv raw with
  | nil => rfl
  | cons c rest => exact mergeCondIvAux_iff v c rest

theorem rangeIsFullPure_eq (r : Range) : rangeIsFullPure r = r.isFull := by
  unfold rangeIsFullPure Range.isFull
  have h1 : Nat.beq r.lo 5 = (r.lo == 5) := rfl
  have h2 : Nat.beq r.hi 9 = (r.hi == 9) := rfl
  rw [h1, h2]

private theorem all_rangeIsFullPure_eq :
    ∀ l : List Range, l.all rangeIsFullPure = l.all Range.isFull
  | [] => rfl
  | r :: rs => by simp [List.all_cons, rangeIsFullPure_eq r, all_rangeIsFullPure_eq rs]

theorem addRangeCond_eval {v : Nat → Nat} (k : Nat) (r : Range) (acc : List CondIv)
    (hv59 : 5 ≤ v k ∧ v k ≤ 9) :
    evalCondIv v (addRangeCond k r acc) = (r.contains (v k) && evalCondIv v acc) := by
  unfold addRangeCond
  rw [rangeIsFullPure_eq]
  by_cases hf : r.isFull = true
  · simp only [hf, ite_true]
    unfold Range.isFull at hf
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hf
    have hc : r.contains (v k) = true := by
      unfold Range.contains
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      omega
    rw [hc, Bool.true_and]
  · have hff : r.isFull = false := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ite_false, evalCondIv, Range.contains]
    by_cases hc : (r.lo ≤ v k ∧ v k ≤ r.hi)
    · have hb1 : (Nat.ble r.lo (v k) && Nat.ble (v k) r.hi) = true := by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hc
      have hb2 : (decide (r.lo ≤ v k) && decide (v k ≤ r.hi)) = true := by
        simp [hc.1, hc.2]
      rw [hb1, hb2]; simp
    · have hb1 : (Nat.ble r.lo (v k) && Nat.ble (v k) r.hi) = false := by
        apply Bool.eq_false_iff.mpr; intro h; apply hc
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h; exact h
      have hb2 : (decide (r.lo ≤ v k) && decide (v k ≤ r.hi)) = false := by
        apply Bool.eq_false_iff.mpr; intro h; apply hc
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; exact h
      rw [hb1, hb2]; simp

theorem testSymPure_eval {α : Nat → Nat} (sd : SymDeg) (r : Range) {val : Nat}
    (hval59 : 5 ≤ val ∧ val ≤ 9)
    (hsd : match sd with
           | .const c => c = val
           | .var vc => α vc = val
           | .invalid => False) :
    (match testSymPure sd r with
     | some cs => condsSatPureLocal α cs
     | none => false) = r.contains val := by
  unfold testSymPure
  by_cases hf : r.isFull = true
  · simp only [hf, ite_true, condsSatPureLocal, List.all_nil]
    unfold Range.isFull at hf
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hf
    symm; unfold Range.contains
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  · have hff : r.isFull = false := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ite_false]
    cases sd with
    | const c =>
        subst hsd
        by_cases hrc : r.contains c = true
        · simp [hrc, condsSatPureLocal]
        · have hrcF : r.contains c = false := Bool.eq_false_iff.mpr hrc
          simp [hrcF]
    | var vc =>
        subst hsd
        simp only [condsSatPureLocal, List.all_cons, List.all_nil, Bool.and_true, Range.contains]
        by_cases h1 : r.lo ≤ α vc <;> by_cases h2 : α vc ≤ r.hi <;> simp [h1, h2]
    | invalid => exact hsd.elim

theorem mergeSortedCondsAux_local_iff (α : Nat → Nat) :
    ∀ (cur : Cond) (rest : List Cond),
      (match mergeSortedCondsAux cur rest with
       | some cs => condsSatPureLocal α cs
       | none => false) = condsSatPureLocal α (cur :: rest)
  | cur, [] => by
      unfold mergeSortedCondsAux
      by_cases hle : cur.lo ≤ cur.hi
      · simp [hle, condsSatPureLocal]
      · simp only [hle, ite_false]
        symm; simp only [condsSatPureLocal, List.all_cons, List.all_nil, Bool.and_true,
          decide_eq_false_iff_not]; omega
  | cur, c2 :: rest => by
      unfold mergeSortedCondsAux
      by_cases hv : (cur.varCode == c2.varCode) = true
      · simp only [hv, ite_true]
        rw [beq_iff_eq] at hv
        by_cases hgt : max cur.lo c2.lo > min cur.hi c2.hi
        · simp only [hgt, ite_true]
          symm
          simp only [condsSatPureLocal, List.all_cons, hv, Bool.and_eq_false_iff,
            decide_eq_false_iff_not]
          omega
        · simp only [hgt, ite_false]
          rw [mergeSortedCondsAux_local_iff α _ rest]
          simp only [condsSatPureLocal, List.all_cons, hv, ← Bool.and_assoc]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
      · have hvf : (cur.varCode == c2.varCode) = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ite_false]
        by_cases hgt : cur.lo > cur.hi
        · simp only [hgt, ite_true]
          symm
          simp only [condsSatPureLocal, List.all_cons, Bool.and_eq_false_iff,
            decide_eq_false_iff_not]
          left; omega
        · simp only [hgt, ite_false]
          have ih := mergeSortedCondsAux_local_iff α c2 rest
          cases hm : mergeSortedCondsAux c2 rest <;> rw [hm] at ih
          · simp only [Option.map_none]
            rw [condsSatPureLocal, List.all_cons, ← condsSatPureLocal, ← ih, Bool.and_false]
          · rename_i cs'
            simp only [Option.map_some, condsSatPureLocal, List.all_cons] at ih ⊢
            rw [ih]

private theorem mem_insertCondSortedLocal (c : Cond) :
    ∀ (xs : List Cond) (y : Cond), y ∈ insertCondSorted c xs ↔ y = c ∨ y ∈ xs
  | [], y => by simp [insertCondSorted]
  | x :: xs, y => by
      unfold insertCondSorted
      by_cases h : Nat.ble c.varCode x.varCode = true
      · simp [h]
      · have hf : Nat.ble c.varCode x.varCode = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ite_false, List.mem_cons, mem_insertCondSortedLocal c xs y]
        exact ⟨fun h1 => h1.elim (fun hx => Or.inr (Or.inl hx)) (fun hr => hr.elim Or.inl (fun hxs => Or.inr (Or.inr hxs))),
               fun h2 => h2.elim (fun hc => Or.inr (Or.inl hc)) (fun hr => hr.elim Or.inl (fun hxs => Or.inr (Or.inr hxs)))⟩

private theorem mem_sortCondsPureLocal :
    ∀ (raw : List Cond) (y : Cond), y ∈ sortCondsPure raw ↔ y ∈ raw
  | [], y => by simp [sortCondsPure]
  | c :: cs, y => by simp only [sortCondsPure, mem_insertCondSortedLocal, mem_sortCondsPureLocal, List.mem_cons]

theorem mergeCondsPure_local_iff (α : Nat → Nat) (raw : List Cond) :
    (match mergeCondsPure raw with
     | some cs => condsSatPureLocal α cs
     | none => false) = condsSatPureLocal α raw := by
  unfold mergeCondsPure mergeSortedConds
  have hperm : condsSatPureLocal α (sortCondsPure raw) = condsSatPureLocal α raw := by
    apply Bool.eq_iff_iff.mpr
    simp only [condsSatPureLocal, List.all_eq_true]
    exact ⟨fun h x hx => h x ((mem_sortCondsPureLocal raw x).mpr hx),
           fun h x hx => h x ((mem_sortCondsPureLocal raw x).mp hx)⟩
  rw [← hperm]
  cases sortCondsPure raw with
  | nil => rfl
  | cons c rest => exact mergeSortedCondsAux_local_iff α c rest

theorem condsSatPureLocal_append (α : Nat → Nat) (a b : List Cond) :
    condsSatPureLocal α (a ++ b) = (condsSatPureLocal α a && condsSatPureLocal α b) := by
  simp [condsSatPureLocal, List.all_append]

theorem valAt_spoke {d : Nat} {link : List Nat} {α : Nat → Nat} {k : Nat}
    (hlen : link.length = d) (hk : k < d) :
    valAt d link α k = link.getD k 0 := by
  unfold valAt
  simp only [hk, ite_true, List.getD]
  have hk' : k < link.length := by omega
  simp [hk']

theorem valAt_hat {d : Nat} {link : List Nat} {α : Nat → Nat} {u : Nat} (hu : u < d) :
    valAt d link α (d + u) = α (100 + u) := by
  unfold valAt
  have h1 : ¬ (d + u < d) := by omega
  have h2 : d + u < 2 * d := by omega
  simp [h1, h2, show d + u - d = u by omega]

theorem valAt_fan {d : Nat} {link : List Nat} {α : Nat → Nat} {u fi : Nat}
    (hu : u < d) (hfi : fi < 3) :
    valAt d link α (2 * d + 3 * u + fi) = α (200 + 3 * u + fi) := by
  unfold valAt
  have h1 : ¬ (2 * d + 3 * u + fi < d) := by omega
  have h2 : ¬ (2 * d + 3 * u + fi < 2 * d) := by omega
  have h3 : 2 * d + 3 * u + fi < 5 * d := by omega
  simp only [h1, h2, h3, ite_false, ite_true]
  congr 1; omega

theorem valAt_bounds {d : Nat} {link : List Nat} {α : Nat → Nat}
    (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9) (k : Nat) :
    5 ≤ valAt d link α k ∧ valAt d link α k ≤ 9 := by
  unfold valAt
  by_cases h1 : k < d
  · simp only [h1, ite_true]
    have hk' : k < link.length := by omega
    have heq : link.getD k 5 = link.getD k 0 := by unfold List.getD; simp [hk']
    rw [heq]; exact h59 k h1
  · simp only [h1, ite_false]
    by_cases h2 : k < 2 * d
    · simp only [h2, ite_true]; exact hα _
    · simp only [h2, ite_false]
      by_cases h3 : k < 5 * d
      · simp only [h3, ite_true]; exact hα _
      · simp only [h3, ite_false]; omega

/-- Outgoing fan list equivalence (`5 ≤ d ≤ 8`). -/
private theorem goFans_out_eq {d i sj nf : Nat} (hd : 0 < d) {link : List Nat} (hlen : link.length = d)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hnf : 1 ≤ nf ∧ nf ≤ 3) (hLk : link.getD ((i + sj) % d) 0 = nf + 5) :
    ∀ (rfs : List Range) (fi : Nat) (acc : List CondIv),
      fi + rfs.length = nf →
      evalCondIv (valAt d link α) (compileOutAt.goSubs.goFans d ((i + sj) % d) rfs fi acc) =
        ((match fitFansListPure d link true i sj nf rfs fi with
          | some cs => condsSatPureLocal α cs
          | none => false) && evalCondIv (valAt d link α) acc) := by
  intro rfs
  induction rfs with
  | nil =>
      intro fi acc _; simp [compileOutAt.goSubs.goFans, fitFansListPure, condsSatPureLocal]
  | cons rf rest ih =>
      intro fi acc hsum
      have hfiNf : fi < nf := by simp at hsum; omega
      have hfi3 : fi < 3 := by omega
      let k := (i + sj) % d
      have hk : k < d := Nat.mod_lt _ hd
      unfold compileOutAt.goSubs.goFans fitFansListPure
      rw [ih (fi + 1) _ (by simp at hsum ⊢; omega)]
      rw [addRangeCond_eval _ rf acc (valAt_bounds hlen h59 hα _)]
      rw [valAt_fan hk hfi3]
      have hsym : symFan d link true i sj nf fi = .var (200 + 3 * k + fi) := by
        unfold symFan
        have hcond : (6 ≤ link.getD k 0 && link.getD k 0 ≤ 8 && fi < link.getD k 0 - 5) = true := by
          dsimp [k]; rw [hLk]; simp; omega
        change (if true = true then if (6 ≤ link.getD k 0 && link.getD k 0 ≤ 8 && fi < link.getD k 0 - 5) = true
                then SymDeg.var (200 + 3 * k + fi) else .invalid else _) = _
        rw [hcond]; rfl
      have hts := testSymPure_eval (α := α) (symFan d link true i sj nf fi) rf
        (hα (200 + 3 * k + fi)) (by rw [hsym])
      cases htf : testSymPure (symFan d link true i sj nf fi) rf <;> rw [htf] at hts
      · dsimp only at hts ⊢
        rw [← hts]; simp
      · rename_i c1
        cases hff : fitFansListPure d link true i sj nf rest (fi + 1)
        · dsimp only; simp
        · rename_i c2
          dsimp only at hts ⊢
          rw [condsSatPureLocal_append, hts]
          cases rf.contains (α (200 + 3 * k + fi)) <;>
          cases condsSatPureLocal α c2 <;>
          cases evalCondIv (valAt d link α) acc <;> rfl

private theorem intPosToNat_spec {w : Int} (h : Nat.blt 0 (intPosToNat w) = true) :
    0 < w ∧ (intPosToNat w : Int) = w ∧ Nat.beq (intPosToNat w) 0 = false := by
  cases w with
  | ofNat n =>
      change Nat.blt 0 n = true at h
      have hn : 0 < n := Nat.blt_eq.mp h
      change 0 < (n : Int) ∧ (n : Int) = (n : Int) ∧ Nat.beq n 0 = false
      exact ⟨by omega, rfl, nat_beq_false (by omega)⟩
  | negSucc n =>
      change Nat.blt 0 0 = true at h
      cases h

/-- Exact point-by-point value equivalence between `compileOutAt d i p` and `fitRulePure d link true i p`! -/
theorem compileOutAt_eval_eq {d i : Nat} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    {p : Part3B} (_hv : validRulePure p = true) (hpos : rulePosNoR2 p = true) :
    (match compileOutAt d i p with
     | some (wNat, cs) => if evalCondIv (valAt d link α) cs then (wNat : Int) else 0
     | none => 0) =
    (match fitRulePure d link true i p with
     | some fcs => if condsSatPureLocal α fcs then p.weight else 0
     | none => 0) := by
  have hpos1 : Nat.blt 0 (intPosToNat p.weight) = true := ((Bool.and_eq_true _ _).mp hpos).1
  obtain ⟨hwPos, hwEq, hwNe0⟩ := intPosToNat_spec hpos1
  unfold compileOutAt fitRulePure
  dsimp only
  by_cases hguard : (Nat.beq p.nV 0 && Nat.beq p.nU d && Nat.beq p.subsU.size d) = true
  · rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at hguard
    obtain ⟨⟨hnV, hnU⟩, hsz⟩ := hguard
    have hg1 : (!Nat.beq p.nV 0 || !Nat.beq p.nU d || !Nat.beq p.subsU.size d ||
        Nat.beq (intPosToNat p.weight) 0) = false := by
      simp [hnV, hnU, hsz, hwNe0]
    have hg2 : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = false := by
      simp [hnV, hnU, hsz, show p.weight ≠ 0 by omega]
    have hg3 : (5 ≤ d && d ≤ 8 && p.nU == d) = true := by simp [hd5, hd8, hnU]
    simp only [hg1, hg2, hg3, Bool.false_eq_true, ite_false, ite_true]
    have hsubs : ∀ (sbs : List Sub) (j : Nat),
        (match compileOutAt.goSubs d i sbs j with
         | some rawIv => evalCondIv (valAt d link α) rawIv
         | none => false) =
        (match fitSubsListPure d link true i d sbs j with
         | some rawC => condsSatPureLocal α rawC
         | none => false) := by
      intro sbs
      induction sbs with
      | nil => intro _; simp [compileOutAt.goSubs, fitSubsListPure, evalCondIv, condsSatPureLocal]
      | cons sb rest ih =>
          intro j
          unfold compileOutAt.goSubs fitSubsListPure fitSpokePure
          dsimp only
          let sj := (d - 2 + j) % d
          let k := (i + sj) % d
          have hk : k < d := Nat.mod_lt _ (by omega)
          have ihm := ih (j + 1)
          have hSpEval := testSymPure_eval (α := α) (symSpoke d link true i sj) sb.sp
            (h59 k hk) (by simp [symSpoke, k])
          let kh := (k + d - 1) % d
          have hkh : kh < d := Nat.mod_lt _ (by omega)
          have hHatEval : (match (if sb.hat.isFull = true then some [] else testSymPure (symHat d link true i sj) sb.hat) with
                           | some cs => condsSatPureLocal α cs | none => false) =
                          sb.hat.contains (α (100 + kh)) := by
            by_cases hhf : sb.hat.isFull = true
            · simp only [hhf, ite_true, condsSatPureLocal, List.all_nil]
              unfold Range.isFull at hhf
              rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hhf
              have hb := hα (100 + kh)
              symm; unfold Range.contains; simp; omega
            · have hhfF : sb.hat.isFull = false := Bool.eq_false_iff.mpr hhf
              simp only [hhfF, Bool.false_eq_true, ite_false]
              exact testSymPure_eval (α := α) (symHat d link true i sj) sb.hat (hα (100 + kh))
                (by simp [symHat, k, kh])
          let c1 := addRangeCond k sb.sp []
          let c2 := addRangeCond (d + kh) sb.hat c1
          have hc2Eval : evalCondIv (valAt d link α) c2 =
              (sb.hat.contains (α (100 + kh)) && sb.sp.contains (link.getD k 0)) := by
            dsimp only [c2, c1]
            rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _),
                addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _),
                valAt_hat hkh, valAt_spoke hlen hk]
            simp [evalCondIv]
          rw [all_rangeIsFullPure_eq sb.fans.toList]
          by_cases hfa : sb.fans.toList.all Range.isFull = true
          · simp only [hfa, ite_true]
            cases hgoR : compileOutAt.goSubs d i rest (j + 1) <;> rw [hgoR] at ihm
            · dsimp only at ihm ⊢
              exact (eval_fitSpoke_combine _ _ (some []) _ ihm.symm).symm
            · rename_i cr
              dsimp only at ihm ⊢
              rw [evalCondIv_append, hc2Eval, ihm]
              cases htSp : testSymPure (symSpoke d link true i sj) sb.sp <;> rw [htSp] at hSpEval <;> dsimp only at hSpEval ⊢
              · rw [← hSpEval]; simp
              · rename_i cSp
                cases htHat : (if sb.hat.isFull = true then some [] else testSymPure (symHat d link true i sj) sb.hat) <;>
                  rw [htHat] at hHatEval <;> dsimp only at hHatEval ⊢
                · rw [← hHatEval]; simp
                · rename_i cHat
                  cases fitSubsListPure d link true i d rest (j + 1) <;> dsimp only
                  · simp
                  · rename_i cRest
                    have hnil : condsSatPureLocal α [] = true := rfl
                    rw [condsSatPureLocal_append, condsSatPureLocal_append, condsSatPureLocal_append,
                        hSpEval, hHatEval, hnil, Bool.and_true]
                    cases sb.sp.contains (link.getD k 0) <;>
                    cases sb.hat.contains (α (100 + kh)) <;>
                    cases condsSatPureLocal α cRest <;> rfl
          · have hfaF : sb.fans.toList.all Range.isFull = false := Bool.eq_false_iff.mpr hfa
            simp only [hfaF, Bool.false_eq_true, ite_false]
            have hguardEq : (Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) =
                (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                 sb.fans.toList.length == sb.sp.lo - 5) := by
              have e1 : Nat.beq sb.sp.lo sb.sp.hi = (sb.sp.lo == sb.sp.hi) := rfl
              have e2 : Nat.ble 6 sb.sp.lo = decide (6 ≤ sb.sp.lo) := by
                by_cases h : 6 ≤ sb.sp.lo <;> simp [Nat.ble_eq.mpr, nat_ble_false, h]
              have e3 : Nat.ble sb.sp.lo 8 = decide (sb.sp.lo ≤ 8) := by
                by_cases h : sb.sp.lo ≤ 8 <;> simp [Nat.ble_eq.mpr, nat_ble_false, h]
              have e4 : Nat.beq sb.fans.toList.length (sb.sp.lo - 5) =
                  (sb.fans.toList.length == sb.sp.lo - 5) := rfl
              rw [e1, e2, e3, e4]
            rw [hguardEq]
            by_cases hfg : (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                sb.fans.toList.length == sb.sp.lo - 5) = true
            · simp only [hfg, ite_true]
              have hfgP := hfg
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                  beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfgP
              obtain ⟨⟨⟨hloEq, hlo6⟩, hlo8⟩, hflen⟩ := hfgP
              cases hgoR : compileOutAt.goSubs d i rest (j + 1) <;> rw [hgoR] at ihm
              · dsimp only at ihm ⊢
                exact (eval_fitSpoke_combine _ _ (fitFansListPure d link true i sj (sb.sp.lo - 5) sb.fans.toList 0) _ ihm.symm).symm
              · rename_i cr
                dsimp only at ihm ⊢
                rw [evalCondIv_append, ihm]
                by_cases hLkEq : link.getD k 0 = sb.sp.lo
                · have hgf := goFans_out_eq (d := d) (i := i) (sj := sj) (nf := sb.sp.lo - 5)
                    (by omega) hlen hα h59 (by omega) (by dsimp [k] at hLkEq; omega)
                    sb.fans.toList 0 ((k, sb.sp.lo, sb.sp.lo) :: c2) (by omega)
                  rw [hgf]
                  have hspTrue : sb.sp.contains (link.getD k 0) = true := by
                    unfold Range.contains; rw [hLkEq, ← hloEq]; simp
                  have hheadTrue : evalCondIv (valAt d link α) ((k, sb.sp.lo, sb.sp.lo) :: c2) =
                      sb.hat.contains (α (100 + kh)) := by
                    unfold evalCondIv
                    rw [valAt_spoke hlen hk, hLkEq]
                    have hself : Nat.ble sb.sp.lo sb.sp.lo = true := Nat.ble_eq.mpr (Nat.le_refl _)
                    simp only [hself, Bool.and_self, ite_true, hc2Eval, hspTrue, Bool.and_true]
                  rw [hheadTrue]
                  cases htSp : testSymPure (symSpoke d link true i sj) sb.sp <;> rw [htSp] at hSpEval <;> dsimp only at hSpEval ⊢
                  · rw [hspTrue] at hSpEval; cases hSpEval
                  · rename_i cSp
                    rw [hspTrue] at hSpEval
                    cases htHat : (if sb.hat.isFull = true then some [] else testSymPure (symHat d link true i sj) sb.hat) <;>
                      rw [htHat] at hHatEval <;> dsimp only at hHatEval ⊢
                    · rw [← hHatEval]; simp
                    · rename_i cHat
                      cases fitFansListPure d link true i sj (sb.sp.lo - 5) sb.fans.toList 0 <;> dsimp only
                      · simp
                      · rename_i cFans
                        cases fitSubsListPure d link true i d rest (j + 1) <;> dsimp only
                        · simp
                        · rename_i cRest
                          rw [condsSatPureLocal_append, condsSatPureLocal_append,
                              condsSatPureLocal_append, hSpEval, hHatEval, Bool.true_and]
                          cases condsSatPureLocal α cFans <;>
                          cases sb.hat.contains (α (100 + kh)) <;>
                          cases condsSatPureLocal α cRest <;> rfl
                · have hspFalse : sb.sp.contains (link.getD k 0) = false := by
                    unfold Range.contains; rw [← hloEq]
                    apply Bool.eq_false_iff.mpr; intro hc
                    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; omega
                  have haccFalse : ∀ (rfs : List Range) (fi : Nat) (ac : List CondIv),
                      evalCondIv (valAt d link α) ac = false →
                      evalCondIv (valAt d link α) (compileOutAt.goSubs.goFans d k rfs fi ac) = false := by
                    intro rfs
                    induction rfs with
                    | nil => intros _ _ h; exact h
                    | cons rf rrest rih =>
                        intro fi ac h
                        unfold compileOutAt.goSubs.goFans
                        apply rih
                        rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), h, Bool.and_false]
                  have hinitF : evalCondIv (valAt d link α) ((k, sb.sp.lo, sb.sp.lo) :: c2) = false := by
                    unfold evalCondIv
                    rw [valAt_spoke hlen hk]
                    have hf : (Nat.ble sb.sp.lo (link.getD k 0) && Nat.ble (link.getD k 0) sb.sp.lo) = false := by
                      apply Bool.eq_false_iff.mpr; intro hc
                      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc; omega
                    simp only [hf, Bool.false_eq_true, ite_false]
                  rw [haccFalse _ _ _ hinitF, Bool.false_and]
                  rw [hspFalse] at hSpEval
                  exact (eval_fitSpoke_spFalse _ _ _ _ hSpEval).symm
            · have hfgF : (sb.sp.lo == sb.sp.hi && decide (6 ≤ sb.sp.lo) && decide (sb.sp.lo ≤ 8) &&
                  sb.fans.toList.length == sb.sp.lo - 5) = false := Bool.eq_false_iff.mpr hfg
              simp only [hfgF, Bool.false_eq_true, ite_false]
              have hnone : ∀ (o1 o2 o4 : Option (List Cond)),
                  (match
                    match
                      match o1 with
                      | none => none
                      | some cSp =>
                        match o2 with
                        | none => none
                        | some cHat =>
                          match (none : Option (List Cond)) with
                          | none => none
                          | some cFans => some (cSp ++ cHat ++ cFans),
                      o4 with
                    | some c1, some c2 => some (c1 ++ c2) | _, _ => none with
                   | some rawC => condsSatPureLocal α rawC | none => false) = false := by
                intro o1 o2 o4; cases o1 <;> cases o2 <;> rfl
              exact (hnone _ _ _).symm
    have h0 := hsubs p.subsU.toList 0
    have hlhs : ∀ (o : Option (List CondIv)),
        (match match o with
               | none => none
               | some raw => match normCondIv raw with | none => none | some cs => some (intPosToNat p.weight, cs) with
         | some (wNat, cs) => if evalCondIv (valAt d link α) cs then (wNat : Int) else 0
         | none => 0) =
        (if (match o with | some rawIv => evalCondIv (valAt d link α) rawIv | none => false) = true
         then p.weight else 0) := by
      intro o; cases o
      · rfl
      · rename_i rawIv
        dsimp only
        have hn := normCondIv_iff (valAt d link α) rawIv
        cases hnc : normCondIv rawIv <;> rw [hnc] at hn <;> dsimp only at hn ⊢
        · simp [← hn]
        · rename_i cs; simp [hn, hwEq]
    have hrhs : ∀ (o : Option (List Cond)),
        (match match o with | none => none | some raw => mergeCondsPure raw with
         | some fcs => if condsSatPureLocal α fcs then p.weight else 0
         | none => 0) =
        (if (match o with | some rawC => condsSatPureLocal α rawC | none => false) = true
         then p.weight else 0) := by
      intro o; cases o
      · rfl
      · rename_i rawC
        dsimp only
        have hm := mergeCondsPure_local_iff α rawC
        cases hmc : mergeCondsPure rawC <;> rw [hmc] at hm <;> dsimp only at hm ⊢
        · simp [← hm]
        · rename_i fcs; simp [hm]
    exact (hlhs _).trans ((congrArg (fun b : Bool => if b = true then p.weight else 0) h0).trans (hrhs _).symm)
  · have hg1 : (!Nat.beq p.nV 0 || !Nat.beq p.nU d || !Nat.beq p.subsU.size d ||
        Nat.beq (intPosToNat p.weight) 0) = true := by
      by_cases h1 : Nat.beq p.nV 0 = true
      · by_cases h2 : Nat.beq p.nU d = true
        · by_cases h3 : Nat.beq p.subsU.size d = true
          · exfalso; apply hguard; simp [h1, h2, h3]
          · have hf3 : Nat.beq p.subsU.size d = false := Bool.eq_false_iff.mpr h3
            simp [hf3]
        · have hf2 : Nat.beq p.nU d = false := Bool.eq_false_iff.mpr h2
          simp [hf2]
      · have hf1 : Nat.beq p.nV 0 = false := Bool.eq_false_iff.mpr h1
        simp [hf1]
    simp only [hg1, ite_true]
    -- Show RHS is also 0!
    by_cases hg2 : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = true
    · simp only [hg2, ite_true]
    · have hg2F : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = false := Bool.eq_false_iff.mpr hg2
      simp only [hg2F, Bool.false_eq_true, ite_false]
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Classical.not_not] at hg2
      have hneU : p.nU ≠ d := by
        intro heq; apply hguard
        rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq]
        exact ⟨⟨hg2.1.1, heq⟩, hg2.2.trans heq⟩
      have hg3F : (5 ≤ d && d ≤ 8 && p.nU == d) = false := by simp [hneU]
      simp only [hg3F, Bool.false_eq_true, ite_false]

theorem compileOutRules_sound {d : Nat} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (ps : List Part3B)
    (hvalid : ∀ p ∈ ps, validRulePure p = true)
    (hpos : ∀ p ∈ ps, rulePosNoR2 p = true) :
    (buildOutAllPure d link ps).1 = [] ∧
    (evalOutList (valAt d link α) (compileOutRules d ps) : Int) =
      evalInstListLocal α (buildOutAllPure d link ps).2 := by
  unfold compileOutRules
  have hdB : (!(Nat.ble 5 d && Nat.ble d 8)) = false := by
    simp [Nat.ble_eq.mpr hd5, Nat.ble_eq.mpr hd8]
  simp only [hdB, Bool.false_eq_true, ite_false]
  induction ps with
  | nil => simp [buildOutAllPure, evalOutList, evalInstListLocal]
  | cons p rest ih =>
      have hpV := hvalid p List.mem_cons_self
      have hpP := hpos p List.mem_cons_self
      obtain ⟨ih1, ih2⟩ := ih (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))
                              (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      have hpos1 : Nat.blt 0 (intPosToNat p.weight) = true := ((Bool.and_eq_true _ _).mp hpP).1
      obtain ⟨hwPos, _, _⟩ := intPosToNat_spec hpos1
      have hsec : ∀ is : List Nat,
          (buildOutSectorPure d link p is).1 = [] ∧
          (evalOutList (valAt d link α) (is.filterMap fun i => compileOutAt d i p) : Int) =
            evalInstListLocal α (buildOutSectorPure d link p is).2 := by
        intro is
        induction is with
        | nil => simp [buildOutSectorPure, evalOutList, evalInstListLocal]
        | cons i isRest ihS =>
            unfold buildOutSectorPure
            rcases hbs : buildOutSectorPure d link p isRest with ⟨pl, ml⟩
            rw [hbs] at ihS
            dsimp only at ihS ⊢
            have heq := compileOutAt_eval_eq (α := α) hd5 hd8 hlen h59 hα hpV hpP (i := i)
            simp only [List.filterMap_cons]
            cases hco : compileOutAt d i p <;> rw [hco] at heq <;>
              cases hfr : fitRulePure d link true i p <;> rw [hfr] at heq
            · exact ihS
            · rename_i fcs
              dsimp only at heq ⊢
              simp only [hwPos, ite_true, evalInstListLocal]
              exact ⟨ihS.1, by omega⟩
            · rename_i outR; rcases outR with ⟨wNat, cs⟩
              dsimp only at heq ⊢
              simp only [evalOutList]
              by_cases hcs : evalCondIv (valAt d link α) cs = true
              · simp only [hcs, ite_true] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · have hcsF : evalCondIv (valAt d link α) cs = false := Bool.eq_false_iff.mpr hcs
                simp only [hcsF, Bool.false_eq_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
            · rename_i outR fcs; rcases outR with ⟨wNat, cs⟩
              dsimp only at heq ⊢
              simp only [hwPos, ite_true, evalOutList, evalInstListLocal]
              by_cases hcs : evalCondIv (valAt d link α) cs = true <;>
                by_cases hfcs : condsSatPureLocal α fcs = true
              · simp only [hcs, hfcs, ite_true] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · have hfF : condsSatPureLocal α fcs = false := Bool.eq_false_iff.mpr hfcs
                simp only [hcs, hfF, Bool.false_eq_true, ite_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · have hcF : evalCondIv (valAt d link α) cs = false := Bool.eq_false_iff.mpr hcs
                simp only [hcF, hfcs, Bool.false_eq_true, ite_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
              · have hcF : evalCondIv (valAt d link α) cs = false := Bool.eq_false_iff.mpr hcs
                have hfF : condsSatPureLocal α fcs = false := Bool.eq_false_iff.mpr hfcs
                simp only [hcF, hfF, Bool.false_eq_true, ite_false] at heq ⊢; exact ⟨ihS.1, by omega⟩
      obtain ⟨hs1, hs2⟩ := hsec (List.range d)
      unfold buildOutAllPure
      rcases hb1 : buildOutSectorPure d link p (List.range d) with ⟨p1, m1⟩
      rcases hb2 : buildOutAllPure d link rest with ⟨p2, m2⟩
      rw [hb1] at hs1 hs2; rw [hb2] at ih1 ih2
      dsimp only at hs1 hs2 ih1 ih2 ⊢
      rw [List.flatMap_cons, evalOutList_append, evalInstListLocal_append, hs1, ih1, List.nil_append]
      exact ⟨rfl, by omega⟩

/-! ### Incoming Rule Compilation Soundness (`compileInBuckets_sound`) -/

private theorem compileIn_goFans_sound {d i L sj nf : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (_hi : i < d) (_hL5 : 5 ≤ L) (_hL8 : L ≤ 8) (hLi : link.getD i 0 = L)
    (hsjLt : sj < L)
    (cpOpt cnOpt : Option (Nat × Nat × Nat))
    (hNoR2Fan : !(Nat.ble 2 sj && Nat.ble (sj + 2) L) = true)
    (hsj0 : sj = 0 → 6 ≤ d ∧ d ≤ 8 ∧ nf = d - 5)
    (hcpFan : sj = 1 → cpOpt = some (nf + 5, nf + 5, nf + 5) ∧ link.getD ((i + d - 1) % d) 0 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3)
    (hcnFan : sj = L - 1 → cnOpt = some (nf + 5, nf + 5, nf + 5) ∧ link.getD ((i + 1) % d) 0 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3) :
    ∀ (rfs : List Range) (fi : Nat) (accF : List CondIv),
      fi + rfs.length = nf →
      (match fitFansListPure d link false i sj nf rfs fi with
       | some cs => condsSatPureLocal α cs | none => false) = true →
      evalCondIv (valAt d link α) accF = true →
      ∃ acc3,
        compileInFans d i L cpOpt cnOpt sj rfs fi accF = some acc3 ∧
        evalCondIv (valAt d link α) acc3 = true := by
  intro rfs
  induction rfs with
  | nil =>
      intro fi accF _ _ hacc
      exact ⟨accF, rfl, hacc⟩
  | cons rf rest ih =>
      intro fi accF hsum hfit hacc
      have hfiNf : fi < nf := by simp at hsum; omega
      unfold fitFansListPure at hfit
      cases hts : testSymPure (symFan d link false i sj nf fi) rf
      · rw [hts] at hfit; cases hfit
      · rename_i c1
        cases hff : fitFansListPure d link false i sj nf rest (fi + 1)
        · rw [hts, hff] at hfit; cases hfit
        · rename_i c2
          rw [hts, hff] at hfit
          dsimp only at hfit
          rw [condsSatPureLocal_append, Bool.and_eq_true] at hfit
          obtain ⟨hc1, hc2⟩ := hfit
          unfold compileInFans
          dsimp only
          have hd0 : 0 < d := by omega
          have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
          have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
          have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
          by_cases hs0 : sj = 0
          · subst hs0
            obtain ⟨hd6, hd8, hnfEq⟩ := hsj0 rfl
            have hfiD : fi < d - 5 := by omega
            have hcondB : (Nat.ble 6 d && Nat.ble d 8 && Nat.blt fi (d - 5)) = true := by
              simp [Nat.ble_eq.mpr hd6, Nat.ble_eq.mpr hd8, Nat.blt_eq.mpr hfiD]
            simp only [Nat.beq_eq.mpr rfl, hcondB, ite_true]
            let u := (i + 3 + fi) % d
            have hu : u < d := Nat.mod_lt _ hd0
            have hsym : symFan d link false i 0 nf fi = .const (link.getD u 0) := by
              unfold symFan; simp [hd6, hd8, hfiD, u]
            have hev := testSymPure_eval (α := α) (symFan d link false i 0 nf fi) rf (h59 u hu) (by rw [hsym])
            rw [hts] at hev; dsimp only at hev
            have hrfc : rf.contains (link.getD u 0) = true := hev.symm.trans hc1
            have hacc' : evalCondIv (valAt d link α) (addRangeCond u rf accF) = true := by
              rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_spoke hlen hu, hrfc, hacc]; rfl
            exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
          · simp only [nat_beq_false hs0, Bool.false_eq_true, ite_false]
            by_cases hs1 : sj = 1
            · subst hs1
              obtain ⟨hcpEq, hLm1, hnf1, hnf3⟩ := hcpFan rfl
              simp only [Nat.beq_eq.mpr rfl, hcpEq, ite_true]
              have b2 : Nat.ble 6 (nf + 5) = true := Nat.ble_eq.mpr (by omega)
              have b3 : Nat.ble (nf + 5) 8 = true := Nat.ble_eq.mpr (by omega)
              have b4 : Nat.blt fi (nf + 5 - 5) = true := Nat.blt_eq.mpr (by omega)
              simp only [b2, b3, b4, Bool.and_self, ite_true, ← hcpEq]
              by_cases hfi0 : fi = 0
              · subst hfi0
                simp only [Nat.beq_eq.mpr rfl, ite_true]
                have hsym : symFan d link false i 1 nf 0 = .var (100 + (i + d - 2) % d) := by
                  unfold symFan; dsimp only; rw [hLm1]
                  simp [show 6 ≤ nf + 5 by omega, show nf + 5 ≤ 8 by omega,
                        show nf ≠ 0 by omega]
                have hev := testSymPure_eval (α := α) (symFan d link false i 1 nf 0) rf
                  (hα (100 + (i + d - 2) % d)) (by rw [hsym])
                rw [hts] at hev; dsimp only at hev
                have hrfc : rf.contains (α (100 + (i + d - 2) % d)) = true := hev.symm.trans hc1
                have hacc' : evalCondIv (valAt d link α) (addRangeCond (d + (i + d - 2) % d) rf accF) = true := by
                  rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_hat him2, hrfc, hacc]; rfl
                exact ih 1 _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
              · simp only [nat_beq_false hfi0, Bool.false_eq_true, ite_false]
                have hfiSub : fi - 1 < 3 := by omega
                have hsym : symFan d link false i 1 nf fi = .var (200 + 3 * ((i + d - 1) % d) + (fi - 1)) := by
                  unfold symFan; dsimp only; rw [hLm1]
                  simp [hfi0, hfiNf, show 6 ≤ nf + 5 by omega, show nf + 5 ≤ 8 by omega]
                have hev := testSymPure_eval (α := α) (symFan d link false i 1 nf fi) rf
                  (hα _) (by rw [hsym])
                rw [hts] at hev; dsimp only at hev
                have hrfc := hev.symm.trans hc1
                have hacc' : evalCondIv (valAt d link α)
                    (addRangeCond (2 * d + 3 * ((i + d - 1) % d) + (fi - 1)) rf accF) = true := by
                  rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_fan him1 hfiSub, hrfc, hacc]; rfl
                exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
            · simp only [nat_beq_false hs1, Bool.false_eq_true, ite_false]
              have hsLast : sj = L - 1 := by
                have hnr : ¬ (2 ≤ sj ∧ sj + 2 ≤ L) := by
                  intro ⟨h1, h2⟩
                  have hb : (Nat.ble 2 sj && Nat.ble (sj + 2) L) = true := by
                    simp [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2]
                  rw [hb] at hNoR2Fan; cases hNoR2Fan
                omega
              subst hsLast
              obtain ⟨hcnEq, hLp1, hnf1, hnf3⟩ := hcnFan rfl
              simp only [Nat.beq_eq.mpr rfl, hcnEq, ite_true]
              have b2 : Nat.ble 6 (nf + 5) = true := Nat.ble_eq.mpr (by omega)
              have b3 : Nat.ble (nf + 5) 8 = true := Nat.ble_eq.mpr (by omega)
              have b4 : Nat.blt fi (nf + 5 - 5) = true := Nat.blt_eq.mpr (by omega)
              simp only [b2, b3, b4, Bool.and_self, ite_true, ← hcnEq]
              by_cases hfiLt : fi + 1 < nf
              · have hbltT : Nat.blt (fi + 1) (nf + 5 - 5) = true := Nat.blt_eq.mpr (by omega)
                simp only [hbltT, ite_true]
                have hfi1_3 : fi + 1 < 3 := by omega
                have hsym : symFan d link false i (L - 1) nf fi = .var (200 + 3 * ((i + 1) % d) + (fi + 1)) := by
                  unfold symFan; dsimp only; rw [hLi, hLp1]
                  simp [hfiNf, hfiLt, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega,
                        show 6 ≤ nf + 5 by omega, show nf + 5 ≤ 8 by omega]
                have hev := testSymPure_eval (α := α) (symFan d link false i (L - 1) nf fi) rf
                  (hα _) (by rw [hsym])
                rw [hts] at hev; dsimp only at hev
                have hrfc := hev.symm.trans hc1
                have hacc' : evalCondIv (valAt d link α)
                    (addRangeCond (2 * d + 3 * ((i + 1) % d) + (fi + 1)) rf accF) = true := by
                  rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_fan hip1 hfi1_3, hrfc, hacc]; rfl
                exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'
              · have hbltF : Nat.blt (fi + 1) (nf + 5 - 5) = false :=
                  Bool.eq_false_iff.mpr fun hc => hfiLt (by have := Nat.blt_eq.mp hc; omega)
                simp only [hbltF, Bool.false_eq_true, ite_false]
                have hsym : symFan d link false i (L - 1) nf fi = .var (100 + (i + 1) % d) := by
                  unfold symFan; dsimp only; rw [hLi, hLp1]
                  simp [hfiNf, hfiLt, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega,
                        show 6 ≤ nf + 5 by omega, show nf + 5 ≤ 8 by omega]
                have hev := testSymPure_eval (α := α) (symFan d link false i (L - 1) nf fi) rf
                  (hα _) (by rw [hsym])
                rw [hts] at hev; dsimp only at hev
                have hrfc := hev.symm.trans hc1
                have hacc' : evalCondIv (valAt d link α)
                    (addRangeCond (d + (i + 1) % d) rf accF) = true := by
                  rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_hat hip1, hrfc, hacc]; rfl
                exact ih (fi + 1) _ (by simp at hsum ⊢; omega) (by rw [hff]; exact hc2) hacc'

private theorem compileInSubs_sound {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hL5 : 5 ≤ L) (hL8 : L ≤ 8) (hLi : link.getD i 0 = L)
    (cpOpt cnOpt : Option (Nat × Nat × Nat))
    (sbs : List Sub)
    (hNoR2 : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      let sj := (L - 2 + j) % L
      (!Nat.ble 3 sj || !Nat.ble (sj + 2) L || rangeIsFullPure sb.hat) = true ∧
      (!Nat.ble 2 sj || !Nat.ble (sj + 2) L || sb.fans.toList.all rangeIsFullPure) = true)
    (hcpFan : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      (L - 2 + j) % L = 1 → sb.fans.toList.all Range.isFull = false →
      ∃ nf, cpOpt = some (nf + 5, nf + 5, nf + 5) ∧
        link.getD ((i + d - 1) % d) 0 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3)
    (hcpHat : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      (L - 2 + j) % L = 2 → sb.hat.isFull = false →
      ∃ loP hiP valP, cpOpt = some (loP, hiP, valP) ∧
        (let Lm1 := link.getD ((i + d - 1) % d) 0
         (valP = 5 ∧ Lm1 = 5) ∨ (valP ≠ 5 ∧ Lm1 ≠ 5 ∧ npriv Lm1 - 1 = valP - 6 ∧ valP - 6 < 3)))
    (hcnFan : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      (L - 2 + j) % L = L - 1 → sb.fans.toList.all Range.isFull = false →
      ∃ nf, cnOpt = some (nf + 5, nf + 5, nf + 5) ∧
        link.getD ((i + 1) % d) 0 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3)
    (hcnHat : ∀ (j : Nat) (sb : Sub), sbs[j]? = some sb →
      (L - 2 + j) % L = L - 1 → sb.hat.isFull = false →
      ∃ loN hiN valN, cnOpt = some (loN, hiN, valN) ∧
        (let Lp1 := link.getD ((i + 1) % d) 0
         (valN = 5 ∧ Lp1 = 5) ∨ (valN ≠ 5 ∧ Lp1 ≠ 5))) :
    ∀ (curSbs : List Sub) (j : Nat) (acc : List CondIv),
      (∀ (k : Nat) (sb : Sub), curSbs[k]? = some sb → sbs[j + k]? = some sb) →
      (match fitSubsListPure d link false i L curSbs j with
       | some cs => condsSatPureLocal α cs | none => false) = true →
      evalCondIv (valAt d link α) acc = true →
      ∃ csOut, compileInSubs d i L cpOpt cnOpt curSbs j acc = some csOut ∧
        evalCondIv (valAt d link α) csOut = true := by
  intro curSbs
  induction curSbs with
  | nil =>
      intro j acc _ _ hacc
      unfold compileInSubs
      have hn := normCondIv_iff (valAt d link α) acc
      cases hnc : normCondIv acc <;> rw [hnc] at hn <;> dsimp only at hn
      · rw [hacc] at hn; cases hn
      · rename_i csOut; exact ⟨csOut, rfl, hn.trans hacc⟩
  | cons sb rest ih =>
      intro j acc hsubIdx hfit hacc
      have hsbAt : sbs[j]? = some sb := by
        have h0 := hsubIdx 0 sb (by simp)
        simpa using h0
      have hnr := hNoR2 j sb hsbAt
      let sj := (L - 2 + j) % L
      have hsjLt : sj < L := Nat.mod_lt _ (by omega)
      have hd0 : 0 < d := by omega
      have him1 : (i + d - 1) % d < d := Nat.mod_lt _ hd0
      have him2 : (i + d - 2) % d < d := Nat.mod_lt _ hd0
      have hip1 : (i + 1) % d < d := Nat.mod_lt _ hd0
      have hip2 : (i + 2) % d < d := Nat.mod_lt _ hd0
      unfold fitSubsListPure fitSpokePure at hfit
      dsimp only at hfit
      cases htSp : testSymPure (symSpoke d link false i sj) sb.sp
      · rw [htSp] at hfit; cases hfit
      · rename_i cSp
        let oHatP := if sb.hat.isFull then some [] else testSymPure (symHat d link false i sj) sb.hat
        cases htHat : oHatP
        · rw [htSp] at hfit; dsimp only [oHatP] at htHat; rw [htHat] at hfit; cases hfit
        · rename_i cHat
          let oFansP :=
            if sb.fans.toList.all Range.isFull then some []
            else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                    sb.fans.toList.length == sb.sp.lo - 5 then
              fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0
            else none
          cases htFans : oFansP
          · rw [htSp] at hfit; dsimp only [oHatP] at htHat; rw [htHat] at hfit
            dsimp only [oFansP] at htFans; rw [htFans] at hfit; cases hfit
          · rename_i cFans
            cases htRest : fitSubsListPure d link false i L rest (j + 1)
            · rw [htSp] at hfit; dsimp only [oHatP] at htHat; rw [htHat] at hfit
              dsimp only [oFansP] at htFans; rw [htFans, htRest] at hfit; cases hfit
            · rename_i cRest
              rw [htSp] at hfit; dsimp only [oHatP] at htHat; rw [htHat] at hfit
              dsimp only [oFansP] at htFans; rw [htFans, htRest] at hfit
              dsimp only at hfit
              rw [condsSatPureLocal_append, condsSatPureLocal_append, condsSatPureLocal_append,
                  Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hfit
              obtain ⟨⟨⟨hcSp, hcHat⟩, hcFans⟩, hcRest⟩ := hfit
              unfold compileInSubs
              dsimp only
              have hoSp : ∃ acc1,
                  (if rangeIsFullPure sb.sp then some acc
                   else if Nat.beq sj 0 then
                     if Nat.ble sb.sp.lo (if Nat.ble d 9 then d else 9) &&
                        Nat.ble (if Nat.ble d 9 then d else 9) sb.sp.hi then some acc else none
                   else if Nat.beq sj 1 then some (addRangeCond ((i + d - 1) % d) sb.sp acc)
                   else if Nat.beq sj (L - 1) then some (addRangeCond ((i + 1) % d) sb.sp acc)
                   else if Nat.beq sj 2 then some (addRangeCond (d + (i + d - 1) % d) sb.sp acc)
                   else if Nat.beq sj (L - 2) then some (addRangeCond (d + i) sb.sp acc)
                   else some (addRangeCond (2 * d + 3 * i + (sj - 3)) sb.sp acc)) = some acc1 ∧
                  evalCondIv (valAt d link α) acc1 = true := by
                rw [rangeIsFullPure_eq]
                by_cases hspf : sb.sp.isFull = true
                · simp [hspf, hacc]
                · have hspfF : sb.sp.isFull = false := Bool.eq_false_iff.mpr hspf
                  simp only [hspfF, Bool.false_eq_true, ite_false]
                  by_cases hs0 : sj = 0
                  · simp only [hs0, Nat.beq_eq.mpr rfl, ite_true]
                    have hdClamp : (if Nat.ble d 9 then d else 9) = min d 9 := by
                      by_cases hd9 : d ≤ 9
                      · simp [Nat.ble_eq.mpr hd9, Nat.min_eq_left hd9]
                      · simp [nat_ble_false hd9, Nat.min_eq_right (show 9 ≤ d by omega)]
                    rw [hdClamp]
                    have hsym : symSpoke d link false i sj = .const (min d 9) := by
                      unfold symSpoke; simp [hs0]
                    have hev := testSymPure_eval (α := α) (val := min d 9) (symSpoke d link false i sj) sb.sp
                      ⟨by omega, by omega⟩ (by rw [hsym])
                    rw [htSp] at hev; dsimp only at hev
                    have hrc : sb.sp.contains (min d 9) = true := hev.symm.trans hcSp
                    unfold Range.contains at hrc
                    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc
                    have hb : (Nat.ble sb.sp.lo (min d 9) && Nat.ble (min d 9) sb.sp.hi) = true := by
                      simp [Nat.ble_eq.mpr hrc.1, Nat.ble_eq.mpr hrc.2]
                    simp [hb, hacc]
                  · simp only [nat_beq_false hs0, Bool.false_eq_true, ite_false]
                    by_cases hs1 : sj = 1
                    · simp only [hs1, Nat.beq_eq.mpr rfl, ite_true]
                      have hsym : symSpoke d link false i sj = .const (link.getD ((i + d - 1) % d) 0) := by
                        unfold symSpoke; simp [hs1]
                      have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp
                        (h59 _ him1) (by rw [hsym])
                      rw [htSp] at hev; dsimp only at hev
                      have hrc := hev.symm.trans hcSp
                      refine ⟨_, rfl, ?_⟩
                      rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_spoke hlen him1, hrc, hacc]; rfl
                    · simp only [nat_beq_false hs1, Bool.false_eq_true, ite_false]
                      by_cases hsL1 : sj = L - 1
                      · simp only [hsL1, Nat.beq_eq.mpr rfl, ite_true]
                        have hsym : symSpoke d link false i sj = .const (link.getD ((i + 1) % d) 0) := by
                          unfold symSpoke; dsimp only; rw [hLi]
                          simp [show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega, hsL1]
                        have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp
                          (h59 _ hip1) (by rw [hsym])
                        rw [htSp] at hev; dsimp only at hev
                        have hrc := hev.symm.trans hcSp
                        refine ⟨_, rfl, ?_⟩
                        rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_spoke hlen hip1, hrc, hacc]; rfl
                      · simp only [nat_beq_false hsL1, Bool.false_eq_true, ite_false]
                        by_cases hs2 : sj = 2
                        · simp only [hs2, Nat.beq_eq.mpr rfl, ite_true]
                          have hsym : symSpoke d link false i sj = .var (100 + (i + d - 1) % d) := by
                            unfold symSpoke; dsimp only; rw [hLi]
                            simp [hs2, show 2 ≠ L - 1 by omega]
                          have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp
                            (hα _) (by rw [hsym])
                          rw [htSp] at hev; dsimp only at hev
                          have hrc := hev.symm.trans hcSp
                          refine ⟨_, rfl, ?_⟩
                          rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_hat him1, hrc, hacc]; rfl
                        · simp only [nat_beq_false hs2, Bool.false_eq_true, ite_false]
                          by_cases hsL2 : sj = L - 2
                          · simp only [hsL2, Nat.beq_eq.mpr rfl, ite_true]
                            have hsym : symSpoke d link false i sj = .var (100 + i) := by
                              unfold symSpoke; dsimp only; rw [hLi]
                              simp [hsL2, show L - 2 ≠ 0 by omega, show L - 2 ≠ 1 by omega,
                                    show L - 2 ≠ L - 1 by omega, show L - 2 ≠ 2 by omega]
                            have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp
                              (hα _) (by rw [hsym])
                            rw [htSp] at hev; dsimp only at hev
                            have hrc := hev.symm.trans hcSp
                            refine ⟨_, rfl, ?_⟩
                            rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_hat hi, hrc, hacc]; rfl
                          · simp only [nat_beq_false hsL2, Bool.false_eq_true, ite_false]
                            have hsjSub : sj - 3 < 3 := by omega
                            have hsym : symSpoke d link false i sj = .var (200 + 3 * i + (sj - 3)) := by
                              unfold symSpoke; dsimp only; rw [hLi]
                              simp [hs0, hs1, hsL1, hs2, hsL2]
                            have hev := testSymPure_eval (α := α) (symSpoke d link false i sj) sb.sp
                              (hα _) (by rw [hsym])
                            rw [htSp] at hev; dsimp only at hev
                            have hrc := hev.symm.trans hcSp
                            refine ⟨_, rfl, ?_⟩
                            rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_fan hi hsjSub, hrc, hacc]; rfl
              obtain ⟨acc1, hSpEq, hacc1⟩ := hoSp
              rw [hSpEq]
              dsimp only
              have hoHat : ∃ acc2,
                  (if rangeIsFullPure sb.hat then some acc1
                   else if Nat.beq sj 0 then some (addRangeCond ((i + 2) % d) sb.hat acc1)
                   else if Nat.beq sj 1 then some (addRangeCond ((i + d - 2) % d) sb.hat acc1)
                   else if Nat.beq sj (L - 1) then
                     match cnOpt with
                     | none => none
                     | some (_, _, valN) =>
                         some (addRangeCond (if Nat.beq valN 5 then d + (i + 1) % d else 2 * d + 3 * ((i + 1) % d)) sb.hat acc1)
                   else if Nat.beq sj 2 then
                     match cpOpt with
                     | none => none
                     | some (_, _, valP) =>
                         some (addRangeCond (if Nat.beq valP 5 then d + (i + d - 2) % d else 2 * d + 3 * ((i + d - 1) % d) + (valP - 6)) sb.hat acc1)
                   else none) = some acc2 ∧
                  evalCondIv (valAt d link α) acc2 = true := by
                rw [rangeIsFullPure_eq]
                by_cases hhf : sb.hat.isFull = true
                · simp [hhf, hacc1]
                · have hhfF : sb.hat.isFull = false := Bool.eq_false_iff.mpr hhf
                  simp only [hhfF, Bool.false_eq_true, ite_false]
                  have htHat' : testSymPure (symHat d link false i sj) sb.hat = some cHat := by
                    change (if sb.hat.isFull = true then some [] else testSymPure (symHat d link false i sj) sb.hat) = some cHat at htHat
                    simp only [hhfF, Bool.false_eq_true, ite_false] at htHat; exact htHat
                  by_cases hs0 : sj = 0
                  · simp only [hs0, Nat.beq_eq.mpr rfl, ite_true]
                    have hsym : symHat d link false i sj = .const (link.getD ((i + 2) % d) 0) := by
                      unfold symHat; simp [hs0]
                    have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat
                      (h59 _ hip2) (by rw [hsym])
                    rw [htHat'] at hev; dsimp only at hev
                    have hrc := hev.symm.trans hcHat
                    refine ⟨_, rfl, ?_⟩
                    rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_spoke hlen hip2, hrc, hacc1]; rfl
                  · simp only [nat_beq_false hs0, Bool.false_eq_true, ite_false]
                    by_cases hs1 : sj = 1
                    · simp only [hs1, Nat.beq_eq.mpr rfl, ite_true]
                      have hsym : symHat d link false i sj = .const (link.getD ((i + d - 2) % d) 0) := by
                        unfold symHat; simp [hs1]
                      have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat
                        (h59 _ him2) (by rw [hsym])
                      rw [htHat'] at hev; dsimp only at hev
                      have hrc := hev.symm.trans hcHat
                      refine ⟨_, rfl, ?_⟩
                      rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_spoke hlen him2, hrc, hacc1]; rfl
                    · simp only [nat_beq_false hs1, Bool.false_eq_true, ite_false]
                      by_cases hsL1 : sj = L - 1
                      · simp only [hsL1, Nat.beq_eq.mpr rfl, ite_true]
                        obtain ⟨loN, hiN, valN, hcnEq, hcnProp⟩ := hcnHat j sb hsbAt hsL1 hhfF
                        rw [hcnEq]; dsimp only
                        rcases hcnProp with ⟨hv5, hLp5⟩ | ⟨hvNe5, hLpNe5⟩
                        · subst hv5
                          simp only [Nat.beq_eq.mpr rfl, ite_true]
                          have hsym : symHat d link false i sj = .var (100 + (i + 1) % d) := by
                            unfold symHat; dsimp only; rw [hLi, hLp5]
                            simp [hsL1, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega]
                          have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat
                            (hα _) (by rw [hsym])
                          rw [htHat'] at hev; dsimp only at hev
                          have hrc := hev.symm.trans hcHat
                          refine ⟨_, rfl, ?_⟩
                          rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_hat hip1, hrc, hacc1]; rfl
                        · simp only [nat_beq_false hvNe5, Bool.false_eq_true, ite_false]
                          have hLpNe5B : (link.getD ((i + 1) % d) 0 == 5) = false := beq_false_of_ne hLpNe5
                          have hsym : symHat d link false i sj = .var (200 + 3 * ((i + 1) % d)) := by
                            unfold symHat; dsimp only; rw [hLi, hLpNe5B]
                            simp [hsL1, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega]
                          have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat
                            (hα _) (by rw [hsym])
                          rw [htHat'] at hev; dsimp only at hev
                          have hrc := hev.symm.trans hcHat
                          refine ⟨_, rfl, ?_⟩
                          have hfan0 := valAt_fan (d := d) (link := link) (α := α) hip1 (show 0 < 3 by omega)
                          simp only [Nat.add_zero] at hfan0
                          rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), hfan0, hrc, hacc1]; rfl
                      · simp only [nat_beq_false hsL1, Bool.false_eq_true, ite_false]
                        have hs2 : sj = 2 := by
                          have hnrH := hnr.1
                          rw [rangeIsFullPure_eq, hhfF, Bool.or_false] at hnrH
                          have hnot3 : ¬ (3 ≤ sj ∧ sj + 2 ≤ L) := by
                            intro ⟨h1, h2⟩
                            have hb : (!Nat.ble 3 sj || !Nat.ble (sj + 2) L) = false := by
                              simp [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2]
                            rw [hb] at hnrH; cases hnrH
                          omega
                        simp only [hs2, Nat.beq_eq.mpr rfl, ite_true]
                        obtain ⟨loP, hiP, valP, hcpEq, hcpProp⟩ := hcpHat j sb hsbAt hs2 hhfF
                        rw [hcpEq]; dsimp only
                        rcases hcpProp with ⟨hv5, hLm5⟩ | ⟨hvNe5, hLmNe5, hnprivEq, hvSubLt⟩
                        · subst hv5
                          simp only [Nat.beq_eq.mpr rfl, ite_true]
                          have hsym : symHat d link false i sj = .var (100 + (i + d - 2) % d) := by
                            unfold symHat; dsimp only; rw [hLi, hLm5]
                            simp [hs2, show 2 ≠ L - 1 by omega]
                          have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat
                            (hα _) (by rw [hsym])
                          rw [htHat'] at hev; dsimp only at hev
                          have hrc := hev.symm.trans hcHat
                          refine ⟨_, rfl, ?_⟩
                          rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_hat him2, hrc, hacc1]; rfl
                        · simp only [nat_beq_false hvNe5, Bool.false_eq_true, ite_false]
                          have hLmNe5B : (link.getD ((i + d - 1) % d) 0 == 5) = false := beq_false_of_ne hLmNe5
                          have hsym : symHat d link false i sj = .var (200 + 3 * ((i + d - 1) % d) + (valP - 6)) := by
                            unfold symHat; dsimp only; rw [hLi, hLmNe5B, hnprivEq]
                            simp [hs2, show 2 ≠ L - 1 by omega]
                          have hev := testSymPure_eval (α := α) (symHat d link false i sj) sb.hat
                            (hα _) (by rw [hsym])
                          rw [htHat'] at hev; dsimp only at hev
                          have hrc := hev.symm.trans hcHat
                          refine ⟨_, rfl, ?_⟩
                          rw [addRangeCond_eval _ _ _ (valAt_bounds hlen h59 hα _), valAt_fan him1 hvSubLt, hrc, hacc1]; rfl
              obtain ⟨acc2, hHatEq, hacc2⟩ := hoHat
              have hGoalEq :
                  (if sb.fans.toList.all rangeIsFullPure then
                     compileInSubs d i L cpOpt cnOpt rest (j + 1) acc2
                   else if !(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                             Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) then
                     none
                   else
                     match compileInFans d i L cpOpt cnOpt sj sb.fans.toList 0 acc2 with
                     | none => none
                     | some acc3 => compileInSubs d i L cpOpt cnOpt rest (j + 1) acc3) =
                  (match
                     if rangeIsFullPure sb.hat then some acc1
                     else if Nat.beq ((L - 2 + j) % L) 0 then some (addRangeCond ((i + 2) % d) sb.hat acc1)
                     else if Nat.beq ((L - 2 + j) % L) 1 then some (addRangeCond ((i + d - 2) % d) sb.hat acc1)
                     else if Nat.beq ((L - 2 + j) % L) (L - 1) then
                       match cnOpt with
                       | none => none
                       | some pN =>
                           let tgt := if Nat.beq pN.2.2 5 then d + (i + 1) % d else 2 * d + 3 * ((i + 1) % d)
                           some (addRangeCond tgt sb.hat acc1)
                     else if Nat.beq ((L - 2 + j) % L) 2 then
                       match cpOpt with
                       | none => none
                       | some pP =>
                           let tgt := if Nat.beq pP.2.2 5 then d + (i + d - 2) % d else 2 * d + 3 * ((i + d - 1) % d) + (pP.2.2 - 6)
                           some (addRangeCond tgt sb.hat acc1)
                     else none with
                   | none => none
                   | some a2 =>
                       if sb.fans.toList.all rangeIsFullPure then
                         compileInSubs d i L cpOpt cnOpt rest (j + 1) a2
                       else if !(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                                 Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) then
                         none
                       else
                         match compileInFans d i L cpOpt cnOpt ((L - 2 + j) % L) sb.fans.toList 0 a2 with
                         | none => none
                         | some acc3 => compileInSubs d i L cpOpt cnOpt rest (j + 1) acc3) := by
                have hHatEq' :
                    (if rangeIsFullPure sb.hat then some acc1
                     else if Nat.beq ((L - 2 + j) % L) 0 then some (addRangeCond ((i + 2) % d) sb.hat acc1)
                     else if Nat.beq ((L - 2 + j) % L) 1 then some (addRangeCond ((i + d - 2) % d) sb.hat acc1)
                     else if Nat.beq ((L - 2 + j) % L) (L - 1) then
                       match cnOpt with
                       | none => none
                       | some pN =>
                           let tgt := if Nat.beq pN.2.2 5 then d + (i + 1) % d else 2 * d + 3 * ((i + 1) % d)
                           some (addRangeCond tgt sb.hat acc1)
                     else if Nat.beq ((L - 2 + j) % L) 2 then
                       match cpOpt with
                       | none => none
                       | some pP =>
                           let tgt := if Nat.beq pP.2.2 5 then d + (i + d - 2) % d else 2 * d + 3 * ((i + d - 1) % d) + (pP.2.2 - 6)
                           some (addRangeCond tgt sb.hat acc1)
                     else none) = some acc2 := by
                  rcases cnOpt with _ | ⟨_, _, _⟩ <;> rcases cpOpt with _ | ⟨_, _, _⟩ <;> exact hHatEq
                exact (congrArg (fun o : Option (List CondIv) =>
                  match o with
                  | none => none
                  | some a2 =>
                      if sb.fans.toList.all rangeIsFullPure then
                        compileInSubs d i L cpOpt cnOpt rest (j + 1) a2
                      else if !(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                                Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) then
                        none
                      else
                        match compileInFans d i L cpOpt cnOpt ((L - 2 + j) % L) sb.fans.toList 0 a2 with
                        | none => none
                        | some acc3 => compileInSubs d i L cpOpt cnOpt rest (j + 1) acc3) hHatEq').symm
              suffices ∃ csOut,
                  (if sb.fans.toList.all rangeIsFullPure then
                     compileInSubs d i L cpOpt cnOpt rest (j + 1) acc2
                   else if !(Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                             Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) then
                     none
                   else
                     match compileInFans d i L cpOpt cnOpt sj sb.fans.toList 0 acc2 with
                     | none => none
                     | some acc3 => compileInSubs d i L cpOpt cnOpt rest (j + 1) acc3) = some csOut ∧
                  evalCondIv (valAt d link α) csOut = true by
                obtain ⟨csOut, hcs1, hcs2⟩ := this
                refine ⟨csOut, ?_, hcs2⟩
                refine Eq.trans ?_ (hGoalEq.symm.trans hcs1)
                rcases cnOpt with _ | ⟨_, _, _⟩ <;> rcases cpOpt with _ | ⟨_, _, _⟩ <;> rfl
              rw [all_rangeIsFullPure_eq sb.fans.toList]
              have hsubRest : ∀ (k : Nat) (sb' : Sub), rest[k]? = some sb' → sbs[(j + 1) + k]? = some sb' := by
                intro k sb' hk
                rw [show (j + 1) + k = j + (k + 1) by omega]
                exact hsubIdx (k + 1) sb' (by simpa using hk)
              by_cases hfa : sb.fans.toList.all Range.isFull = true
              · simp only [hfa, ite_true]
                exact ih (j + 1) acc2 hsubRest (by rw [htRest]; exact hcRest) hacc2
              · have hfaF : sb.fans.toList.all Range.isFull = false := Bool.eq_false_iff.mpr hfa
                simp only [hfaF, Bool.false_eq_true, ite_false]
                have htFans' : (if (sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                    sb.fans.toList.length == sb.sp.lo - 5) = true then
                    fitFansListPure d link false i sj (sb.sp.lo - 5) sb.fans.toList 0 else none) = some cFans := by
                  change (if sb.fans.toList.all Range.isFull = true then some [] else _) = some cFans at htFans
                  rw [hfaF] at htFans; exact htFans
                by_cases hfg : (sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                    sb.fans.toList.length == sb.sp.lo - 5) = true
                · simp only [hfg, ite_true] at htFans'
                  have hfgP := hfg
                  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                      beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfgP
                  obtain ⟨⟨⟨hloEq, hlo6⟩, hlo8⟩, hflen⟩ := hfgP
                  have hguardT : (Nat.beq sb.sp.lo sb.sp.hi && Nat.ble 6 sb.sp.lo && Nat.ble sb.sp.lo 8 &&
                      Nat.beq sb.fans.toList.length (sb.sp.lo - 5)) = true := by
                    rw [Nat.beq_eq.mpr hloEq, Nat.ble_eq.mpr hlo6, Nat.ble_eq.mpr hlo8, Nat.beq_eq.mpr hflen]; rfl
                  simp only [hguardT, Bool.not_true, Bool.false_eq_true, ite_false]
                  have hnrF : !(Nat.ble 2 sj && Nat.ble (sj + 2) L) = true := by
                    have h2 := hnr.2
                    rw [all_rangeIsFullPure_eq, hfaF, Bool.or_false] at h2
                    by_cases h1a : 2 ≤ sj
                    · by_cases h1b : sj + 2 ≤ L
                      · exfalso
                        have hb : (!Nat.ble 2 ((L - 2 + j) % L) || !Nat.ble ((L - 2 + j) % L + 2) L) = false := by
                          rw [Nat.ble_eq.mpr h1a, Nat.ble_eq.mpr h1b]; rfl
                        rw [hb] at h2; cases h2
                      · simp [nat_ble_false h1b]
                    · simp [nat_ble_false h1a]
                  have hsj0Prop : sj = 0 → 6 ≤ d ∧ d ≤ 8 ∧ sb.sp.lo - 5 = d - 5 := by
                    intro hs0
                    have hsymS : symSpoke d link false i sj = .const (min d 9) := by
                      unfold symSpoke; simp [hs0]
                    have hspfF : sb.sp.isFull = false := by
                      unfold Range.isFull; simp [← hloEq, show sb.sp.lo ≠ 5 by omega]
                    unfold testSymPure at htSp
                    simp only [hspfF, Bool.false_eq_true, ite_false, hsymS] at htSp
                    by_cases hcd : sb.sp.contains (min d 9) = true
                    · unfold Range.contains at hcd
                      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← hloEq] at hcd
                      exact ⟨by omega, by omega, by omega⟩
                    · simp [Bool.eq_false_iff.mpr hcd] at htSp
                  have hcpFanProp : sj = 1 → cpOpt = some ((sb.sp.lo - 5) + 5, (sb.sp.lo - 5) + 5, (sb.sp.lo - 5) + 5) ∧
                      link.getD ((i + d - 1) % d) 0 = (sb.sp.lo - 5) + 5 ∧ 1 ≤ sb.sp.lo - 5 ∧ sb.sp.lo - 5 ≤ 3 := by
                    intro hs1
                    obtain ⟨nf, hcpEq, hLm1, hnf1, hnf3⟩ := hcpFan j sb hsbAt hs1 hfaF
                    have hsymS : symSpoke d link false i sj = .const (nf + 5) := by
                      unfold symSpoke; dsimp only; rw [hLm1]; simp [hs1]
                    have hspfF : sb.sp.isFull = false := by
                      unfold Range.isFull; simp [← hloEq, show sb.sp.lo ≠ 5 by omega]
                    unfold testSymPure at htSp
                    simp only [hspfF, Bool.false_eq_true, ite_false, hsymS] at htSp
                    by_cases hcd : sb.sp.contains (nf + 5) = true
                    · unfold Range.contains at hcd
                      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← hloEq] at hcd
                      have hnfEq : sb.sp.lo - 5 = nf := by omega
                      rw [hnfEq]
                      exact ⟨hcpEq, hLm1, hnf1, hnf3⟩
                    · simp [Bool.eq_false_iff.mpr hcd] at htSp
                  have hcnFanProp : sj = L - 1 → cnOpt = some ((sb.sp.lo - 5) + 5, (sb.sp.lo - 5) + 5, (sb.sp.lo - 5) + 5) ∧
                      link.getD ((i + 1) % d) 0 = (sb.sp.lo - 5) + 5 ∧ 1 ≤ sb.sp.lo - 5 ∧ sb.sp.lo - 5 ≤ 3 := by
                    intro hsL1
                    obtain ⟨nf, hcnEq, hLp1, hnf1, hnf3⟩ := hcnFan j sb hsbAt hsL1 hfaF
                    have hsymS : symSpoke d link false i sj = .const (nf + 5) := by
                      unfold symSpoke; dsimp only; rw [hLi, hLp1]
                      simp [hsL1, show L - 1 ≠ 0 by omega, show L - 1 ≠ 1 by omega]
                    have hspfF : sb.sp.isFull = false := by
                      unfold Range.isFull; simp [← hloEq, show sb.sp.lo ≠ 5 by omega]
                    unfold testSymPure at htSp
                    simp only [hspfF, Bool.false_eq_true, ite_false, hsymS] at htSp
                    by_cases hcd : sb.sp.contains (nf + 5) = true
                    · unfold Range.contains at hcd
                      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← hloEq] at hcd
                      have hnfEq : sb.sp.lo - 5 = nf := by omega
                      rw [hnfEq]
                      exact ⟨hcnEq, hLp1, hnf1, hnf3⟩
                    · simp [Bool.eq_false_iff.mpr hcd] at htSp
                  obtain ⟨acc3, hFansEq, hacc3⟩ := compileIn_goFans_sound hd5 hlen h59 hα hi hL5 hL8 hLi hsjLt
                    cpOpt cnOpt hnrF hsj0Prop hcpFanProp hcnFanProp sb.fans.toList 0 acc2
                    (by omega) (by rw [htFans']; exact hcFans) hacc2
                  rw [hFansEq]
                  exact ih (j + 1) acc3 hsubRest (by rw [htRest]; exact hcRest) hacc3
                · rw [Bool.eq_false_iff.mpr hfg] at htFans'; cases htFans'

private theorem fitSubsListPure_mem_sat {d : Nat} {link : List Nat} {α : Nat → Nat}
    {i L : Nat} :
    ∀ (sbs : List Sub) (base j : Nat) (sb : Sub) (raw : List Cond),
      fitSubsListPure d link false i L sbs base = some raw →
      condsSatPureLocal α raw = true →
      sbs[j]? = some sb →
      ∃ cSp cHat cFans,
        fitSpokePure d link false i L (base + j) sb = some (cSp ++ cHat ++ cFans) ∧
        testSymPure (symSpoke d link false i ((L - 2 + (base + j)) % L)) sb.sp = some cSp ∧
        (if sb.hat.isFull then some [] else testSymPure (symHat d link false i ((L - 2 + (base + j)) % L)) sb.hat) = some cHat ∧
        (if sb.fans.toList.all Range.isFull then some []
         else if sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
                 sb.fans.toList.length == sb.sp.lo - 5 then
           fitFansListPure d link false i ((L - 2 + (base + j)) % L) (sb.sp.lo - 5) sb.fans.toList 0
         else none) = some cFans ∧
        condsSatPureLocal α cSp = true ∧
        condsSatPureLocal α cHat = true ∧
        condsSatPureLocal α cFans = true := by
  intro sbs
  induction sbs with
  | nil => intro _ _ _ _ _ _ hj; simp at hj
  | cons sb0 rest ih =>
      intro base j sb raw hfit hsat hj
      unfold fitSubsListPure at hfit
      cases hfs0 : fitSpokePure d link false i L base sb0
      · rw [hfs0] at hfit; cases hfit
      · rename_i c1
        cases hfr : fitSubsListPure d link false i L rest (base + 1)
        · rw [hfs0, hfr] at hfit; cases hfit
        · rename_i c2
          rw [hfs0, hfr] at hfit
          injection hfit with hrawEq
          rw [← hrawEq, condsSatPureLocal_append, Bool.and_eq_true] at hsat
          rcases j with _ | j'
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj
            have hfsCopy := hfs0
            unfold fitSpokePure at hfsCopy
            dsimp only at hfsCopy
            cases ht1 : testSymPure (symSpoke d link false i ((L - 2 + base) % L)) sb0.sp
            · rw [ht1] at hfsCopy; cases hfsCopy
            · rename_i cSp
              let oHat0 := if sb0.hat.isFull then some [] else testSymPure (symHat d link false i ((L - 2 + base) % L)) sb0.hat
              cases ht2 : oHat0
              · rw [ht1] at hfsCopy; dsimp only [oHat0] at ht2; rw [ht2] at hfsCopy; cases hfsCopy
              · rename_i cHat
                let oFans0 := if sb0.fans.toList.all Range.isFull then some []
                  else if sb0.sp.lo == sb0.sp.hi && 6 ≤ sb0.sp.lo && sb0.sp.lo ≤ 8 &&
                          sb0.fans.toList.length == sb0.sp.lo - 5 then
                    fitFansListPure d link false i ((L - 2 + base) % L) (sb0.sp.lo - 5) sb0.fans.toList 0
                  else none
                cases ht3 : oFans0
                · rw [ht1] at hfsCopy; dsimp only [oHat0] at ht2; rw [ht2] at hfsCopy
                  dsimp only [oFans0] at ht3; rw [ht3] at hfsCopy; cases hfsCopy
                · rename_i cFans
                  have ht2' : (if sb0.hat.isFull then some [] else testSymPure (symHat d link false i ((L - 2 + base) % L)) sb0.hat) = some cHat := ht2
                  have ht3' : (if sb0.fans.toList.all Range.isFull then some []
                    else if sb0.sp.lo == sb0.sp.hi && 6 ≤ sb0.sp.lo && sb0.sp.lo ≤ 8 &&
                            sb0.fans.toList.length == sb0.sp.lo - 5 then
                      fitFansListPure d link false i ((L - 2 + base) % L) (sb0.sp.lo - 5) sb0.fans.toList 0
                    else none) = some cFans := ht3
                  have hfsCopy' := hfsCopy
                  rw [ht1, ht2', ht3'] at hfsCopy'
                  injection hfsCopy' with hc1Eq
                  rw [← hc1Eq, condsSatPureLocal_append, condsSatPureLocal_append,
                      Bool.and_eq_true, Bool.and_eq_true] at hsat
                  refine ⟨cSp, cHat, cFans, ?_, rfl, ?_, ?_, hsat.1.1.1, hsat.1.1.2, hsat.1.2⟩
                  · simpa [Nat.add_zero, ← hc1Eq] using hfs0
                  · simpa [Nat.add_zero] using ht2'
                  · simpa [Nat.add_zero] using ht3'
          · simp only [List.getElem?_cons_succ] at hj
            rw [show base + (j' + 1) = (base + 1) + j' by omega]
            exact ih (base + 1) j' sb c2 hfr hsat.2 hj

private theorem evalBrs_flatMap_true {v : Nat → Nat} {α : Type} {xs : List α} {f : α → List (List CondIv)}
    {x : α} (hx : x ∈ xs) (hbr : evalBrs v (f x) = true) :
    evalBrs v (xs.flatMap f) = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.flatMap_cons, evalBrs_append, Bool.or_eq_true]
      rcases List.mem_cons.mp hx with rfl | hmem
      · left; exact hbr
      · right; exact ih hmem

private theorem evalBrs_filterMap_true {v : Nat → Nat} {α : Type} {xs : List α} {f : α → Option (List CondIv)}
    {x : α} {cs : List CondIv} (hx : x ∈ xs) (hf : f x = some cs) (hcs : evalCondIv v cs = true) :
    evalBrs v (xs.filterMap f) = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp [hf, evalBrs, hcs]
      · simp only [List.filterMap_cons]
        cases f y with
        | none => exact ih hmem
        | some cy =>
            simp only [evalBrs]
            by_cases hcy : evalCondIv v cy = true <;> simp [hcy, ih hmem]

theorem compileInAtDeg_sound {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hLi : link.getD i 0 = L)
    {p : Part3B} (hvalid : validRulePure p = true) (hpos : rulePosNoR2 p = true)
    {fcs : List Cond}
    (hfit : fitRulePure d link false i p = some fcs)
    (hsat : condsSatPureLocal α fcs = true) :
    5 ≤ L ∧ L ≤ 8 ∧
    ∃ brs, compileInAtDeg d i L p = some (intPosToNat p.weight, brs) ∧
      (intPosToNat p.weight : Int) = p.weight ∧
      evalBrs (valAt d link α) brs = true := by
  have hpos1 : Nat.blt 0 (intPosToNat p.weight) = true := ((Bool.and_eq_true _ _).mp hpos).1
  obtain ⟨hwPos, hwEq, hwNe0⟩ := intPosToNat_spec hpos1
  -- Extract `validRulePure p` facts
  have hvCopy := hvalid
  unfold validRulePure at hvCopy
  have hv1 := (Bool.and_eq_true _ _).mp hvCopy
  have hv2 := (Bool.and_eq_true _ _).mp hv1.1
  have hv3 := (Bool.and_eq_true _ _).mp hv2.1
  have hv4 := (Bool.and_eq_true _ _).mp hv3.1
  have hv5 := (Bool.and_eq_true _ _).mp hv4.1
  have hnV0 : p.nV = 0 := beq_iff_eq.mp hv5.1
  have hL58 : 5 ≤ p.nU ∧ p.nU ≤ 8 := decide_eq_true_eq.mp hv4.2
  have hszU : p.subsU.size = p.nU := beq_iff_eq.mp hv3.2
  clear hvCopy hv1 hv2 hv3 hv4 hv5
  -- Extract `fitRulePure` facts
  unfold fitRulePure at hfit
  have hgF : (p.nV != 0 || p.weight == 0 || p.subsU.size != p.nU) = false := by
    simp [hnV0, hszU, show p.weight ≠ 0 by omega]
  simp only [hgF, Bool.false_eq_true, ite_false] at hfit
  rw [hLi] at hfit
  by_cases hLU : (L ≤ 8 && p.nU == L) = true
  · simp only [hLU, ite_true] at hfit
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLU
    have hnUL : p.nU = L := hLU.2
    have hL5 : 5 ≤ L := by omega
    have hL8 : L ≤ 8 := hLU.1
    refine ⟨hL5, hL8, ?_⟩
    cases hfsAll : fitSubsListPure d link false i L p.subsU.toList 0
    · rw [hfsAll] at hfit; cases hfit
    · rename_i rawC
      rw [hfsAll] at hfit; dsimp only at hfit
      have hm := mergeCondsPure_local_iff α rawC
      rw [hfit] at hm; dsimp only at hm
      have hrawSat : condsSatPureLocal α rawC = true := hm.symm.trans hsat
      -- Unfold compileInAtDeg
      unfold compileInAtDeg
      dsimp only
      have hguardIn : (!Nat.beq p.nU L || !Nat.beq p.nV 0 || !Nat.ble p.nU 8 ||
          !Nat.beq p.subsU.size p.nU || Nat.beq (intPosToNat p.weight) 0) = false := by
        rw [Nat.beq_eq.mpr hnUL, Nat.beq_eq.mpr hnV0, Nat.ble_eq.mpr hL58.2,
            Nat.beq_eq.mpr hszU, hwNe0]; rfl
      simp only [hguardIn, Bool.false_eq_true, ite_false]
      subst hnUL
      let subsL := p.subsU.toList
      have hsubsLen : subsL.length = p.nU := by simp [subsL, hszU]
      -- Extract `hNoR2` from `hpos`
      have hNoR2 : ∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
          let sj := (p.nU - 2 + j) % p.nU
          (!Nat.ble 3 sj || !Nat.ble (sj + 2) p.nU || rangeIsFullPure sb.hat) = true ∧
          (!Nat.ble 2 sj || !Nat.ble (sj + 2) p.nU || sb.fans.toList.all rangeIsFullPure) = true := by
        intro j sb hsb
        have hjLt : j < p.nU := by
          have : j < subsL.length := by
            exact Classical.byContradiction fun hc => by
              rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
          omega
        have hall := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hpos).2 j (List.mem_range.mpr hjLt)
        dsimp only at hall
        have hgetD : p.subsU.getD j default = sb := by
          have hjSz : j < p.subsU.size := by omega
          unfold Array.getD
          simp only [hjSz, dite_true]
          have h1 : subsL[j]? = some p.subsU[j] := by
            have hjL : j < subsL.length := by omega
            rw [List.getElem?_eq_getElem hjL]; rfl
          rw [h1] at hsb; exact Option.some.inj hsb
        rw [hgetD] at hall
        exact (Bool.and_eq_true _ _).mp hall
      have hd0 : 0 < d := by omega
      let im1 := (i + d - 1) % d
      let ip1 := (i + 1) % d
      have him1 : im1 < d := Nat.mod_lt _ hd0
      have hip1 : ip1 < d := Nat.mod_lt _ hd0
      let Lm1 := link.getD im1 0
      let Lp1 := link.getD ip1 0
      have hLm1_59 : 5 ≤ Lm1 ∧ Lm1 ≤ 9 := h59 im1 him1
      have hLp1_59 : 5 ≤ Lp1 ∧ Lp1 ≤ 9 := h59 ip1 hip1
      let needPrevFan := (List.range p.nU).any fun j =>
        Nat.beq ((p.nU - 2 + j) % p.nU) 1 && !(subsL.getD j fullSub).fans.toList.all rangeIsFullPure
      let needPrevHat := (List.range p.nU).any fun j =>
        Nat.beq ((p.nU - 2 + j) % p.nU) 2 && !rangeIsFullPure (subsL.getD j fullSub).hat
      let needNextFan := (List.range p.nU).any fun j =>
        Nat.beq ((p.nU - 2 + j) % p.nU) (p.nU - 1) && !(subsL.getD j fullSub).fans.toList.all rangeIsFullPure
      let needNextHat := (List.range p.nU).any fun j =>
        Nat.beq ((p.nU - 2 + j) % p.nU) (p.nU - 1) && !rangeIsFullPure (subsL.getD j fullSub).hat
      let casesPrev : List (Option (Nat × Nat × Nat)) :=
        if needPrevFan then [some (6, 6, 6), some (7, 7, 7), some (8, 8, 8)]
        else if needPrevHat then [some (5, 5, 5), some (6, 6, 6), some (7, 7, 7), some (8, 9, 8)]
        else [none]
      let casesNext : List (Option (Nat × Nat × Nat)) :=
        if needNextFan then [some (6, 6, 6), some (7, 7, 7), some (8, 8, 8)]
        else if needNextHat then [some (5, 5, 5), some (6, 9, 6)]
        else [none]
      -- Helper: if `needPrevFan = true`, then `6 ≤ Lm1 ∧ Lm1 ≤ 8`!
      have hPrevFanDeg : needPrevFan = true → 6 ≤ Lm1 ∧ Lm1 ≤ 8 := by
        intro hnpf
        obtain ⟨j, hjMem, hjProp⟩ := List.any_eq_true.mp hnpf
        have hjLt : j < subsL.length := by rw [hsubsLen]; exact List.mem_range.mp hjMem
        rw [Bool.and_eq_true, Nat.beq_eq] at hjProp
        let sb := subsL[j]
        have hget : subsL.getD j fullSub = sb := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
        rw [hget, all_rangeIsFullPure_eq] at hjProp
        have hfaF : sb.fans.toList.all Range.isFull = false := by
          cases h : sb.fans.toList.all Range.isFull <;> simp [h] at hjProp ⊢
        obtain ⟨cSp, _, _, _, htSp, _, htFans, hcSp, _, _⟩ :=
          fitSubsListPure_mem_sat subsL 0 j sb rawC hfsAll hrawSat (List.getElem?_eq_getElem hjLt)
        simp only [Nat.zero_add] at htSp htFans
        rw [hjProp.1, hfaF] at htFans
        simp only [Bool.false_eq_true, ite_false] at htFans
        by_cases hfg : (sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
            sb.fans.toList.length == sb.sp.lo - 5) = true
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
              beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfg
          have hsymS : symSpoke d link false i ((p.nU - 2 + j) % p.nU) = .const Lm1 := by
            unfold symSpoke; dsimp only; rw [hjProp.1]; simp [Lm1, im1]
          have hev := testSymPure_eval (α := α) (symSpoke d link false i ((p.nU - 2 + j) % p.nU)) sb.sp hLm1_59 (by rw [hsymS])
          rw [htSp] at hev; dsimp only at hev
          have hrc := hev.symm.trans hcSp
          unfold Range.contains at hrc
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc
          omega
        · rw [Bool.eq_false_iff.mpr hfg] at htFans; cases htFans
      -- Helper: if `needNextFan = true`, then `6 ≤ Lp1 ∧ Lp1 ≤ 8`!
      have hNextFanDeg : needNextFan = true → 6 ≤ Lp1 ∧ Lp1 ≤ 8 := by
        intro hnnf
        obtain ⟨j, hjMem, hjProp⟩ := List.any_eq_true.mp hnnf
        have hjLt : j < subsL.length := by rw [hsubsLen]; exact List.mem_range.mp hjMem
        rw [Bool.and_eq_true, Nat.beq_eq] at hjProp
        let sb := subsL[j]
        have hget : subsL.getD j fullSub = sb := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
        rw [hget, all_rangeIsFullPure_eq] at hjProp
        have hfaF : sb.fans.toList.all Range.isFull = false := by
          cases h : sb.fans.toList.all Range.isFull <;> simp [h] at hjProp ⊢
        obtain ⟨cSp, _, _, _, htSp, _, htFans, hcSp, _, _⟩ :=
          fitSubsListPure_mem_sat subsL 0 j sb rawC hfsAll hrawSat (List.getElem?_eq_getElem hjLt)
        simp only [Nat.zero_add] at htSp htFans
        rw [hjProp.1, hfaF] at htFans
        simp only [Bool.false_eq_true, ite_false] at htFans
        by_cases hfg : (sb.sp.lo == sb.sp.hi && 6 ≤ sb.sp.lo && sb.sp.lo ≤ 8 &&
            sb.fans.toList.length == sb.sp.lo - 5) = true
        · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
              beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hfg
          have hsymS : symSpoke d link false i ((p.nU - 2 + j) % p.nU) = .const Lp1 := by
            unfold symSpoke; dsimp only; rw [hLi, hjProp.1]
            simp [Lp1, ip1, show p.nU - 1 ≠ 0 by omega, show p.nU - 1 ≠ 1 by omega]
          have hev := testSymPure_eval (α := α) (symSpoke d link false i ((p.nU - 2 + j) % p.nU)) sb.sp hLp1_59 (by rw [hsymS])
          rw [htSp] at hev; dsimp only at hev
          have hrc := hev.symm.trans hcSp
          unfold Range.contains at hrc
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hrc
          omega
        · rw [Bool.eq_false_iff.mpr hfg] at htFans; cases htFans
      -- Choose witness `cpOpt ∈ casesPrev`
      have hChoosePrev : ∃ cpOpt ∈ casesPrev,
          (match cpOpt with | none => True | some (loP, hiP, _) => loP ≤ Lm1 ∧ Lm1 ≤ hiP) ∧
          (∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
            (p.nU - 2 + j) % p.nU = 1 → sb.fans.toList.all Range.isFull = false →
            ∃ nf, cpOpt = some (nf + 5, nf + 5, nf + 5) ∧ Lm1 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3) ∧
          (∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
            (p.nU - 2 + j) % p.nU = 2 → sb.hat.isFull = false →
            ∃ loP hiP valP, cpOpt = some (loP, hiP, valP) ∧
              ((valP = 5 ∧ Lm1 = 5) ∨ (valP ≠ 5 ∧ Lm1 ≠ 5 ∧ npriv Lm1 - 1 = valP - 6 ∧ valP - 6 < 3))) := by
        by_cases hnpf : needPrevFan = true
        · have hdLm := hPrevFanDeg hnpf
          refine ⟨some (Lm1, Lm1, Lm1), ?_, ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ?_⟩
          · dsimp only [casesPrev]; simp only [hnpf, ite_true]
            have : Lm1 = 6 ∨ Lm1 = 7 ∨ Lm1 = 8 := by omega
            rcases this with h6 | h7 | h8
            · simp [h6]
            · simp [h7]
            · simp [h8]
          · intro _ _ _ _ _
            refine ⟨Lm1 - 5, ?_, by omega, by omega, by omega⟩
            have hadd : (Lm1 - 5) + 5 = Lm1 := by omega
            rw [hadd]
          · intro _ _ _ _ _
            refine ⟨Lm1, Lm1, Lm1, rfl, Or.inr ⟨by omega, by omega, ?_, by omega⟩⟩
            have : Lm1 = 6 ∨ Lm1 = 7 ∨ Lm1 = 8 := by omega
            rcases this with h6 | h7 | h8
            · rw [h6]; rfl
            · rw [h7]; rfl
            · rw [h8]; rfl
        · have hnpfF : needPrevFan = false := Bool.eq_false_iff.mpr hnpf
          have hNoFan1 : ∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
              (p.nU - 2 + j) % p.nU = 1 → sb.fans.toList.all Range.isFull = false → False := by
            intro j sb hsb hs1 hfaF
            apply hnpf
            apply List.any_eq_true.mpr
            have hjLt : j < subsL.length := Classical.byContradiction fun hc => by
              rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
            refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
            have hget : subsL.getD j fullSub = sb := by
              rw [List.getD_eq_getElem?_getD, hsb]; rfl
            rw [Bool.and_eq_true, Nat.beq_eq, hget, all_rangeIsFullPure_eq, hfaF]
            exact ⟨hs1, rfl⟩
          by_cases hnph : needPrevHat = true
          · let cpW : Option (Nat × Nat × Nat) :=
              if Lm1 = 5 then some (5, 5, 5)
              else if Lm1 = 6 then some (6, 6, 6)
              else if Lm1 = 7 then some (7, 7, 7)
              else some (8, 9, 8)
            refine ⟨cpW, ?_, ?_, (fun j sb h1 h2 h3 => (hNoFan1 j sb h1 h2 h3).elim), ?_⟩
            · dsimp only [casesPrev, cpW]; simp only [hnpfF, Bool.false_eq_true, ite_false, hnph, ite_true]
              have : Lm1 = 5 ∨ Lm1 = 6 ∨ Lm1 = 7 ∨ (Lm1 ≠ 5 ∧ Lm1 ≠ 6 ∧ Lm1 ≠ 7) := by omega
              rcases this with h5 | h6 | h7 | ⟨h1, h2, h3⟩
              · simp [h5]
              · simp [h6]
              · simp [h7]
              · simp [h1, h2, h3]
            · dsimp only [cpW]
              have : Lm1 = 5 ∨ Lm1 = 6 ∨ Lm1 = 7 ∨ Lm1 = 8 ∨ Lm1 = 9 := by omega
              rcases this with h5 | h6 | h7 | h8 | h9
              · simp [h5]
              · simp [h6]
              · simp [h7]
              · simp [h8]
              · simp [h9]
            · intro _ _ _ _ _
              dsimp only [cpW]
              have : Lm1 = 5 ∨ Lm1 = 6 ∨ Lm1 = 7 ∨ Lm1 = 8 ∨ Lm1 = 9 := by omega
              rcases this with h5 | h6 | h7 | h8 | h9
              · rw [h5]; exact ⟨5, 5, 5, rfl, Or.inl ⟨rfl, rfl⟩⟩
              · rw [h6]; exact ⟨6, 6, 6, rfl, Or.inr ⟨by decide, by decide, rfl, by decide⟩⟩
              · rw [h7]; exact ⟨7, 7, 7, rfl, Or.inr ⟨by decide, by decide, rfl, by decide⟩⟩
              · rw [h8]; exact ⟨8, 9, 8, rfl, Or.inr ⟨by decide, by decide, rfl, by decide⟩⟩
              · rw [h9]; exact ⟨8, 9, 8, rfl, Or.inr ⟨by decide, by decide, rfl, by decide⟩⟩
          · have hnphF : needPrevHat = false := Bool.eq_false_iff.mpr hnph
            refine ⟨none, ?_, trivial, (fun j sb h1 h2 h3 => (hNoFan1 j sb h1 h2 h3).elim), ?_⟩
            · dsimp only [casesPrev]; simp [hnpfF, hnphF]
            · intro j sb hsb hs2 hhfF
              exfalso; apply hnph
              apply List.any_eq_true.mpr
              have hjLt : j < subsL.length := Classical.byContradiction fun hc => by
                rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
              refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
              have hget : subsL.getD j fullSub = sb := by
                rw [List.getD_eq_getElem?_getD, hsb]; rfl
              rw [Bool.and_eq_true, Nat.beq_eq, hget, rangeIsFullPure_eq, hhfF]
              exact ⟨hs2, rfl⟩
      -- Choose witness `cnOpt ∈ casesNext`
      have hChooseNext : ∃ cnOpt ∈ casesNext,
          (match cnOpt with | none => True | some (loN, hiN, _) => loN ≤ Lp1 ∧ Lp1 ≤ hiN) ∧
          (∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
            (p.nU - 2 + j) % p.nU = p.nU - 1 → sb.fans.toList.all Range.isFull = false →
            ∃ nf, cnOpt = some (nf + 5, nf + 5, nf + 5) ∧ Lp1 = nf + 5 ∧ 1 ≤ nf ∧ nf ≤ 3) ∧
          (∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
            (p.nU - 2 + j) % p.nU = p.nU - 1 → sb.hat.isFull = false →
            ∃ loN hiN valN, cnOpt = some (loN, hiN, valN) ∧
              ((valN = 5 ∧ Lp1 = 5) ∨ (valN ≠ 5 ∧ Lp1 ≠ 5))) := by
        by_cases hnnf : needNextFan = true
        · have hdLp := hNextFanDeg hnnf
          refine ⟨some (Lp1, Lp1, Lp1), ?_, ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ?_⟩
          · dsimp only [casesNext]; simp only [hnnf, ite_true]
            have : Lp1 = 6 ∨ Lp1 = 7 ∨ Lp1 = 8 := by omega
            rcases this with h6 | h7 | h8
            · simp [h6]
            · simp [h7]
            · simp [h8]
          · intro _ _ _ _ _
            refine ⟨Lp1 - 5, ?_, by omega, by omega, by omega⟩
            have hadd : (Lp1 - 5) + 5 = Lp1 := by omega
            rw [hadd]
          · intro _ _ _ _ _
            exact ⟨Lp1, Lp1, Lp1, rfl, Or.inr ⟨by omega, by omega⟩⟩
        · have hnnfF : needNextFan = false := Bool.eq_false_iff.mpr hnnf
          have hNoFanN : ∀ (j : Nat) (sb : Sub), subsL[j]? = some sb →
              (p.nU - 2 + j) % p.nU = p.nU - 1 → sb.fans.toList.all Range.isFull = false → False := by
            intro j sb hsb hsL1 hfaF
            apply hnnf
            apply List.any_eq_true.mpr
            have hjLt : j < subsL.length := Classical.byContradiction fun hc => by
              rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
            refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
            have hget : subsL.getD j fullSub = sb := by
              rw [List.getD_eq_getElem?_getD, hsb]; rfl
            rw [Bool.and_eq_true, Nat.beq_eq, hget, all_rangeIsFullPure_eq, hfaF]
            exact ⟨hsL1, rfl⟩
          by_cases hnnh : needNextHat = true
          · let cnW : Option (Nat × Nat × Nat) :=
              if Lp1 = 5 then some (5, 5, 5) else some (6, 9, 6)
            refine ⟨cnW, ?_, ?_, (fun j sb h1 h2 h3 => (hNoFanN j sb h1 h2 h3).elim), ?_⟩
            · dsimp only [casesNext, cnW]; simp only [hnnfF, Bool.false_eq_true, ite_false, hnnh, ite_true]
              by_cases h5 : Lp1 = 5 <;> simp [h5]
            · dsimp only [cnW]
              by_cases h5 : Lp1 = 5
              · simp [h5]
              · simp only [h5, ite_false]; omega
            · intro _ _ _ _ _
              dsimp only [cnW]
              by_cases h5 : Lp1 = 5
              · rw [h5]; exact ⟨5, 5, 5, rfl, Or.inl ⟨rfl, rfl⟩⟩
              · simp only [h5, ite_false]; exact ⟨6, 9, 6, rfl, Or.inr ⟨by decide, h5⟩⟩
          · have hnnhF : needNextHat = false := Bool.eq_false_iff.mpr hnnh
            refine ⟨none, ?_, trivial, (fun j sb h1 h2 h3 => (hNoFanN j sb h1 h2 h3).elim), ?_⟩
            · dsimp only [casesNext]; simp [hnnfF, hnnhF]
            · intro j sb hsb hsL1 hhfF
              exfalso; apply hnnh
              apply List.any_eq_true.mpr
              have hjLt : j < subsL.length := Classical.byContradiction fun hc => by
                rw [List.getElem?_eq_none (by omega)] at hsb; cases hsb
              refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
              have hget : subsL.getD j fullSub = sb := by
                rw [List.getD_eq_getElem?_getD, hsb]; rfl
              rw [Bool.and_eq_true, Nat.beq_eq, hget, rangeIsFullPure_eq, hhfF]
              exact ⟨hsL1, rfl⟩
      obtain ⟨cpOpt, hcpMem, hcpIv, hcpFan, hcpHat⟩ := hChoosePrev
      obtain ⟨cnOpt, hcnMem, hcnIv, hcnFan, hcnHat⟩ := hChooseNext
      let initC : List CondIv :=
        let c0 := [(i, p.nU, p.nU)]
        let c1 := match cpOpt with | none => c0 | some pP => (im1, pP.1, pP.2.1) :: c0
        match cnOpt with | none => c1 | some pN => (ip1, pN.1, pN.2.1) :: c1
      have hinitEval : evalCondIv (valAt d link α) initC = true := by
        dsimp only [initC]
        have hc0 : evalCondIv (valAt d link α) [(i, p.nU, p.nU)] = true := by
          unfold evalCondIv
          rw [valAt_spoke hlen hi, hLi, Nat.ble_eq.mpr (Nat.le_refl _)]
          rfl
        have hc1 : evalCondIv (valAt d link α)
            (match cpOpt with | none => [(i, p.nU, p.nU)] | some pP => (im1, pP.1, pP.2.1) :: [(i, p.nU, p.nU)]) = true := by
          rcases cpOpt with _ | ⟨loP, hiP, _⟩
          · exact hc0
          · dsimp only at hcpIv ⊢
            unfold evalCondIv
            rw [valAt_spoke hlen him1]
            change (if (Nat.ble loP Lm1 && Nat.ble Lm1 hiP) = true then evalCondIv (valAt d link α) [(i, p.nU, p.nU)] else false) = true
            rw [Nat.ble_eq.mpr hcpIv.1, Nat.ble_eq.mpr hcpIv.2, hc0]; rfl
        rcases cnOpt with _ | ⟨loN, hiN, _⟩
        · exact hc1
        · dsimp only at hcnIv ⊢
          unfold evalCondIv
          rw [valAt_spoke hlen hip1]
          change (if (Nat.ble loN Lp1 && Nat.ble Lp1 hiN) = true then _ else false) = true
          rw [Nat.ble_eq.mpr hcnIv.1, Nat.ble_eq.mpr hcnIv.2, hc1]; rfl
      obtain ⟨csOut, hbrEq, hcsOut⟩ := compileInSubs_sound hd5 hlen h59 hα hi hL5 hL8 hLi
        cpOpt cnOpt subsL hNoR2 hcpFan hcpHat hcnFan hcnHat subsL 0 initC
        (fun k sb hk => by simpa using hk) (by rw [hfsAll]; exact hrawSat) hinitEval
      have hbrEq' : compileInBranch d i p.nU subsL cpOpt cnOpt = some csOut := by
        unfold compileInBranch
        refine Eq.trans ?_ hbrEq
        rcases cpOpt with _ | ⟨_, _, _⟩ <;> rcases cnOpt with _ | ⟨_, _, _⟩ <;> rfl
      let brs := casesPrev.flatMap fun cp => casesNext.filterMap fun cn => compileInBranch d i p.nU subsL cp cn
      have hbrsTrue : evalBrs (valAt d link α) brs = true := by
        apply evalBrs_flatMap_true hcpMem
        exact evalBrs_filterMap_true hcnMem hbrEq' hcsOut
      change ∃ brs', (match brs with | [] => none | _ => some (intPosToNat p.weight, brs)) =
          some (intPosToNat p.weight, brs') ∧ (intPosToNat p.weight : Int) = p.weight ∧
          evalBrs (valAt d link α) brs' = true
      cases hbrs : brs
      · rw [hbrs] at hbrsTrue; cases hbrsTrue
      · rename_i hdB tlB
        exact ⟨hdB :: tlB, rfl, hwEq, by rwa [← hbrs]⟩
  · rw [Bool.eq_false_iff.mpr hLU] at hfit; cases hfit

private theorem evalInSec_filterMap_ge {d i L : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hi : i < d) (hLi : link.getD i 0 = L) :
    ∀ (ps : List Part3B),
      (∀ p ∈ ps, validRulePure p = true) →
      (∀ p ∈ ps, rulePosNoR2 p = true) →
      (buildInSectorPure d link i ps).2 = [] ∧
      evalInstListLocal α (buildInSectorPure d link i ps).1 ≤
        (if L ≤ 8 then (evalInSec (valAt d link α) (ps.filterMap (compileInAtDeg d i L)) : Int) else 0) := by
  intro ps
  induction ps with
  | nil => simp [buildInSectorPure, evalInstListLocal, evalInSec]
  | cons p rest ih =>
      intro hvalid hpos
      have hpV := hvalid p List.mem_cons_self
      have hpP := hpos p List.mem_cons_self
      obtain ⟨ih1, ih2⟩ := ih (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))
                               (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      have hpos1 : Nat.blt 0 (intPosToNat p.weight) = true := ((Bool.and_eq_true _ _).mp hpP).1
      obtain ⟨hwPos, _, _⟩ := intPosToNat_spec hpos1
      unfold buildInSectorPure
      rcases hbs : buildInSectorPure d link i rest with ⟨pl, ml⟩
      rw [hbs] at ih1 ih2
      dsimp only at ih1 ih2 ⊢
      cases hfr : fitRulePure d link false i p
      · refine ⟨ih1, ?_⟩
        by_cases hL8 : L ≤ 8
        · simp only [hL8, ite_true, List.filterMap_cons] at ih2 ⊢
          cases compileInAtDeg d i L p with
          | none => exact ih2
          | some r => rcases r with ⟨wNat, brs⟩; simp only [evalInSec]; split <;> omega
        · simp only [hL8, ite_false] at ih2 ⊢; exact ih2
      · rename_i fcs
        dsimp only
        simp only [hwPos, ite_true, evalInstListLocal]
        refine ⟨ih1, ?_⟩
        by_cases hsat : condsSatPureLocal α fcs = true
        · simp only [hsat, ite_true]
          obtain ⟨_, hL8, brs, hco, hwEq, hbrs⟩ :=
            compileInAtDeg_sound hd5 hlen h59 hα hi hLi hpV hpP hfr hsat
          simp only [hL8, ite_true, List.filterMap_cons, hco, evalInSec, hbrs] at ih2 ⊢
          omega
        · have hsatF : condsSatPureLocal α fcs = false := Bool.eq_false_iff.mpr hsat
          simp only [hsatF, Bool.false_eq_true, ite_false, Int.zero_add]
          by_cases hL8 : L ≤ 8
          · simp only [hL8, ite_true, List.filterMap_cons] at ih2 ⊢
            cases compileInAtDeg d i L p with
            | none => exact ih2
            | some r => rcases r with ⟨wNat, brs⟩; simp only [evalInSec]; split <;> omega
          · simp only [hL8, ite_false] at ih2 ⊢; exact ih2

theorem compileInBuckets_length (d : Nat) (ps : List Part3B) :
    (compileInBuckets d ps).length = d := by
  simp [compileInBuckets]

theorem compileInBuckets_sound {d i lo hi : Nat} (hd5 : 5 ≤ d)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (hα : ∀ vc, 5 ≤ α vc ∧ α vc ≤ 9)
    (hiIdx : i < d)
    (hIv : lo ≤ link.getD i 0 ∧ link.getD i 0 ≤ hi)
    (ps : List Part3B)
    (hvalid : ∀ p ∈ ps, validRulePure p = true)
    (hpos : ∀ p ∈ ps, rulePosNoR2 p = true) :
    (buildInSectorPure d link i ps).2 = [] ∧
    evalInstListLocal α (buildInSectorPure d link i ps).1 ≤
      (evalInSec (valAt d link α)
        (selectBuckets lo hi ((compileInBuckets d ps).getD i ([], [], [], []))) : Int) := by
  have hL59 := h59 i hiIdx
  obtain ⟨hempty, hle⟩ := evalInSec_filterMap_ge hd5 hlen h59 hα hiIdx (L := link.getD i 0) rfl ps hvalid hpos
  refine ⟨hempty, ?_⟩
  have hget : (compileInBuckets d ps).getD i ([], [], [], []) =
      (ps.filterMap (compileInAtDeg d i 5),
       ps.filterMap (compileInAtDeg d i 6),
       ps.filterMap (compileInAtDeg d i 7),
       ps.filterMap (compileInAtDeg d i 8)) := by
    have hlt : i < (compileInBuckets d ps).length := by simp [compileInBuckets, hiIdx]
    unfold List.getD
    rw [List.getElem?_eq_getElem hlt]
    simp [compileInBuckets]
  rw [hget]
  unfold selectBuckets
  dsimp only
  let v := valAt d link α
  let r5 := ps.filterMap (compileInAtDeg d i 5)
  let r6 := ps.filterMap (compileInAtDeg d i 6)
  let r7 := ps.filterMap (compileInAtDeg d i 7)
  let r8 := ps.filterMap (compileInAtDeg d i 8)
  let a8 := if Nat.ble lo 8 && Nat.ble 8 hi then r8 else []
  let a7 := if Nat.ble lo 7 && Nat.ble 7 hi then r7 ++ a8 else a8
  let a6 := if Nat.ble lo 6 && Nat.ble 6 hi then r6 ++ a7 else a7
  let a5 := if Nat.ble lo 5 && Nat.ble 5 hi then r5 ++ a6 else a6
  change evalInstListLocal α (buildInSectorPure d link i ps).1 ≤ (evalInSec v a5 : Int)
  have ha6_ge_a7 : evalInSec v a7 ≤ evalInSec v a6 := by
    dsimp only [a6]; split
    · rw [evalInSec_append]; omega
    · exact Nat.le_refl _
  have ha7_ge_a8 : evalInSec v a8 ≤ evalInSec v a7 := by
    dsimp only [a7]; split
    · rw [evalInSec_append]; omega
    · exact Nat.le_refl _
  have ha5_ge_a6 : evalInSec v a6 ≤ evalInSec v a5 := by
    dsimp only [a5]; split
    · rw [evalInSec_append]; omega
    · exact Nat.le_refl _
  have hcases : link.getD i 0 = 5 ∨ link.getD i 0 = 6 ∨ link.getD i 0 = 7 ∨ link.getD i 0 = 8 ∨ link.getD i 0 = 9 := by omega
  rcases hcases with h5 | h6 | h7 | h8 | h9
  · rw [h5] at hle; simp only [show 5 ≤ 8 by decide, ite_true] at hle
    have hb : (Nat.ble lo 5 && Nat.ble 5 hi) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
    have hsub : evalInSec v r5 ≤ evalInSec v a5 := by
      dsimp only [a5]; rw [hb]; simp only [ite_true, evalInSec_append]; omega
    exact Int.le_trans hle (Int.ofNat_le.mpr hsub)
  · rw [h6] at hle; simp only [show 6 ≤ 8 by decide, ite_true] at hle
    have hb : (Nat.ble lo 6 && Nat.ble 6 hi) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
    have hsub : evalInSec v r6 ≤ evalInSec v a6 := by
      dsimp only [a6]; rw [hb]; simp only [ite_true, evalInSec_append]; omega
    exact Int.le_trans hle (Int.ofNat_le.mpr (Nat.le_trans hsub ha5_ge_a6))
  · rw [h7] at hle; simp only [show 7 ≤ 8 by decide, ite_true] at hle
    have hb : (Nat.ble lo 7 && Nat.ble 7 hi) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
    have hsub : evalInSec v r7 ≤ evalInSec v a7 := by
      dsimp only [a7]; rw [hb]; simp only [ite_true, evalInSec_append]; omega
    exact Int.le_trans hle (Int.ofNat_le.mpr (Nat.le_trans hsub (Nat.le_trans ha6_ge_a7 ha5_ge_a6)))
  · rw [h8] at hle; simp only [Nat.le_refl, ite_true] at hle
    have hb : (Nat.ble lo 8 && Nat.ble 8 hi) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
    have hsub : evalInSec v r8 ≤ evalInSec v a8 := by
      dsimp only [a8]; rw [hb]; simp only [ite_true]; exact Nat.le_refl _
    exact Int.le_trans hle (Int.ofNat_le.mpr (Nat.le_trans hsub (Nat.le_trans ha7_ge_a8 (Nat.le_trans ha6_ge_a7 ha5_ge_a6))))
  · rw [h9] at hle; simp only [show ¬ (9 ≤ 8) by decide, ite_false] at hle
    exact Int.le_trans hle (Int.ofNat_le.mpr (Nat.zero_le _))

/-! ## 5. 2-Ball Wildcard Embedding Soundness (`checkOneEmbTrie_sound` & `checkEmbListTrie_sound`) -/

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 80000000 in
theorem rsst633Configs_size : rsst633Configs.size = 633 := by decide +kernel

theorem cfgHalves10_eq : cfgHalves10 = halvesOf 10 := rfl

theorem lookup_cfgTrie10 {cid : Nat} (hcid : cid < 633) :
    ∃ cfg, activeCfgs633[cid]? = some (some cfg) ∧
      lookupTrie (0, 0, [], []) cfgTrie10 cfgHalves10 cid = toFastCfg cfg := by
  have hgen : ∀ (arr : Array ConfigSpec), arr.size = 633 →
      ∃ cfg, (arr.map some)[cid]? = some (some cfg) ∧
        lookupTrie (0, 0, [], []) (buildTrieAux (0, 0, [], []) 10 (arr.toList.map toFastCfg)).1 cfgHalves10 cid =
          toFastCfg cfg := by
    intro arr harr
    have hsz : cid < arr.size := by omega
    refine ⟨arr[cid], ?_, ?_⟩
    · rw [Array.getElem?_map, Array.getElem?_eq_getElem hsz]; rfl
    · rw [cfgHalves10_eq, lookupTrie_buildTrieAux (0, 0, [], []) 10 _ cid (by omega)]
      have hlt : cid < (arr.toList.map toFastCfg).length := by simp [harr, hcid]
      unfold List.getD
      rw [List.getElem?_eq_getElem hlt, List.getElem_map]
      rfl
  exact hgen rsst633Configs rsst633Configs_size

theorem getNatD_eq_getD : ∀ (xs : List Nat) (n dflt : Nat), getNatD xs n dflt = xs.getD n dflt
  | [], _, dflt => by simp [getNatD]
  | x :: _, 0, _ => by simp [getNatD]
  | _ :: xs, n + 1, dflt => by simp [getNatD, getNatD_eq_getD xs n dflt]

theorem memNat_eq_decide : ∀ (x : Nat) (xs : List Nat), memNat x xs = decide (x ∈ xs)
  | _, [] => rfl
  | x, y :: ys => by
      unfold memNat
      by_cases h : x = y
      · subst h; simp
      · simp [nat_beq_false h, memNat_eq_decide x ys, h]

theorem nodupNat_eq_decide : ∀ (xs : List Nat), nodupNat xs = decide xs.Nodup
  | [] => rfl
  | x :: xs => by
      unfold nodupNat
      rw [memNat_eq_decide, nodupNat_eq_decide xs]
      simp only [List.nodup_cons]
      by_cases hx : x ∈ xs <;> by_cases hnd : xs.Nodup <;> simp [hx, hnd]

theorem findIdxFast_spec : ∀ (xs : List Nat) (target base : Nat),
    findIdxFast xs target base =
      ((List.range xs.length).find? fun t => xs.getD t 999999 == target).map (base + ·)
  | [], _, _ => rfl
  | x :: xs, target, base => by
      unfold findIdxFast
      rw [List.length_cons, List.range_succ_eq_map, List.find?_cons]
      by_cases hx : x = target
      · subst hx; simp
      · have hneB : (x == target) = false := beq_false_of_ne hx
        simp only [nat_beq_false hx, List.getD_cons_zero, hneB, Bool.false_eq_true, ite_false]
        rw [findIdxFast_spec xs target (base + 1), List.find?_map]
        have hfn : ((fun t => (x :: xs).getD t 999999 == target) ∘ Nat.succ) =
            (fun t => xs.getD t 999999 == target) := by
          funext t; rfl
        rw [hfn, Option.map_map]
        have hfn2 : ((base + ·) ∘ Nat.succ) = ((base + 1) + ·) := by
          funext t; dsimp [Function.comp]; omega
        rw [hfn2]

theorem findIdxFast_eq_findIdxPure (xs : List Nat) (target : Nat) :
    findIdxFast xs target 0 = findIdxPure xs target := by
  rw [findIdxFast_spec, findIdxPure]
  cases (List.range xs.length).find? (fun t => xs.getD t 999999 == target) <;> simp

theorem nextMod_eq (u M : Nat) (hu : u < M) :
    nextMod u M = (u + 1) % M := by
  unfold nextMod
  dsimp only
  by_cases h : u + 1 < M
  · simp [Nat.blt_eq.mpr h, Nat.mod_eq_of_lt h]
  · have heq : u + 1 = M := by omega
    have hbltF : Nat.blt (u + 1) M = false := Bool.eq_false_iff.mpr fun hc => h (Nat.blt_eq.mp hc)
    rw [hbltF]; simp [heq]

theorem prevMod_eq (u M : Nat) (hu : u < M) (hM : 0 < M) :
    prevMod u M = (u + M - 1) % M := by
  unfold prevMod
  by_cases h0 : u = 0
  · subst h0; simp [Nat.mod_eq_of_lt (show M - 1 < M by omega)]
  · simp only [nat_beq_false h0, Bool.false_eq_true, ite_false]
    rw [show u + M - 1 = (u - 1) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show u - 1 < M by omega)]

theorem divMod3_spec : ∀ n : Nat, divMod3 n = (n / 3, n % 3)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
      unfold divMod3
      rw [divMod3_spec n]
      dsimp only
      have h1 : (n + 3) / 3 = n / 3 + 1 := Nat.add_div_right n (by decide)
      have h2 : (n + 3) % 3 = n % 3 := Nat.add_mod_right n 3
      rw [h1, h2]

theorem slotIdxFast_eq_slotIdxPure {sh g k : Nat} (_hg : 0 < g) (hsh : sh < g) (hk : k < g) (isPos : Bool) :
    slotIdxFast sh g isPos k = slotIdxPure sh g (if isPos then 1 else -1) k := by
  have hmod : ∀ x : Int, Int.emod x (g : Int) = x % (g : Int) := fun _ => rfl
  unfold slotIdxFast slotIdxPure
  rw [hmod]
  cases isPos
  · simp only [Bool.false_eq_true, ite_false, Int.neg_mul, Int.one_mul]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.beq_eq.mpr rfl, ite_true, Int.natCast_zero, Int.neg_zero, Int.add_zero]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    · simp only [nat_beq_false hk0, Bool.false_eq_true, ite_false]
      by_cases hks : k ≤ sh
      · simp only [Nat.ble_eq.mpr hks, ite_true]
        have heq : (sh : Int) + -(k : Int) = ((sh - k : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      · simp only [nat_ble_false hks, Bool.false_eq_true, ite_false]
        have heq : (sh : Int) + -(k : Int) = ((sh + g - k : Nat) : Int) + (-1) * (g : Int) := by omega
        rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · simp only [ite_true, Int.one_mul]
    by_cases hlt : sh + k < g
    · simp only [Nat.blt_eq.mpr hlt, ite_true]
      have heq : (sh : Int) + (k : Int) = ((sh + k : Nat) : Int) := by omega
      rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    · have hbltF : Nat.blt (sh + k) g = false := Bool.eq_false_iff.mpr fun hc => hlt (Nat.blt_eq.mp hc)
      simp only [hbltF, Bool.false_eq_true, ite_false]
      have heq : (sh : Int) + (k : Int) = ((sh + k - g : Nat) : Int) + 1 * (g : Int) := by omega
      rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem buildZSectorFast_eq (d i L : Nat) (h59 : 5 ≤ L ∧ L ≤ 9) :
    buildZSectorFast d i L = buildZSector d i L := by
  unfold buildZSectorFast buildZSector
  have : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem buildZFast_eq_buildZPure {d : Nat} {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) :
    buildZFast d 0 link = buildZPure d link := by
  have haux : ∀ (sfx : List Nat) (base : Nat),
      base + sfx.length = d →
      (∀ k < sfx.length, sfx.getD k 0 = link.getD (base + k) 0) →
      buildZFast d base sfx =
        ((List.range sfx.length).map (base + ·)).flatMap (fun i => buildZSector d i (link.getD i 0)) := by
    intro sfx
    induction sfx with
    | nil => intros; rfl
    | cons L rest ih =>
        intro base hsum hget
        unfold buildZFast
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map]
        have h0 := hget 0 (by simp)
        simp only [List.getD_cons_zero, Nat.add_zero] at h0
        rw [h0, buildZSectorFast_eq d base (link.getD base 0) (h59 base (by simp at hsum; omega))]
        congr 1
        have hcomp : ((base + ·) ∘ Nat.succ) = ((base + 1) + ·) := by
          funext x; dsimp [Function.comp]; omega
        rw [hcomp]
        exact ih (base + 1) (by simp at hsum ⊢; omega) (fun k hk => by
          have hk1 := hget (k + 1) (by simp [hk])
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk1)
  have h0 := haux link 0 (by omega) (fun k _ => by simp)
  rw [hlen] at h0
  have hid : (List.range d).map (0 + ·) = List.range d := by
    simp
  rw [hid] at h0
  exact h0

/-! ### Part 5A: Fast-vs-Pure Equivalence on `sampleLink = mkSampleLink d spReqs` -/

theorem mem_collectPinchHats (d : Nat) :
    ∀ (phi deg : List Nat), phi.length = deg.length →
      ∀ hv : Nat,
        hv ∈ collectPinchHats d phi deg ↔
          (1 + d ≤ hv ∧ hv < 1 + 2 * d ∧
           ∃ a < phi.length, phi.getD a 999999 = hv ∧ deg.getD a 0 = 5)
  | [], [], _, hv => by simp [collectPinchHats]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, g :: gs, hlen, hv => by
      unfold collectPinchHats
      have ih := mem_collectPinchHats d xs gs (Nat.succ.inj hlen) hv
      by_cases hc : (Nat.ble (1 + d) x && Nat.blt x (1 + 2 * d) && Nat.beq g 5) = true
      · simp only [hc, ite_true, List.mem_cons, ih]
        rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hc
        constructor
        · rintro (rfl | ⟨h1, h2, a, ha, hp, hg⟩)
          · exact ⟨hc.1.1, hc.1.2, 0, by simp, rfl, hc.2⟩
          · exact ⟨h1, h2, a + 1, by simp [ha], hp, hg⟩
        · rintro ⟨h1, h2, a, ha, hp, hg⟩
          rcases a with _ | a'
          · left; exact hp.symm
          · right; exact ⟨h1, h2, a', by simp at ha; omega, hp, hg⟩
      · have hcf : (Nat.ble (1 + d) x && Nat.ble x (1 + 2 * d) || false) = _ := rfl
        have hcFalse : (Nat.ble (1 + d) x && Nat.blt x (1 + 2 * d) && Nat.beq g 5) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcFalse, Bool.false_eq_true, ite_false, ih]
        constructor
        · rintro ⟨h1, h2, a, ha, hp, hg⟩
          exact ⟨h1, h2, a + 1, by simp [ha], hp, hg⟩
        · rintro ⟨h1, h2, a, ha, hp, hg⟩
          rcases a with _ | a'
          · exfalso
            simp only [List.getD_cons_zero] at hp hg
            subst hp; subst hg
            apply hc
            simp [Nat.ble_eq.mpr h1, Nat.blt_eq.mpr h2]
          · exact ⟨h1, h2, a', by simp at ha; omega, hp, hg⟩

theorem memNat_collectPinchHats_eq_isPinchPure {d m : Nat} {Z phi deg : List Nat}
    (hpm : phi.length = m) (hdm : deg.length = m) (u : Nat) :
    memNat (getNatD Z u 999999) (collectPinchHats d phi deg) = isPinchPure d Z phi deg m u := by
  rw [getNatD_eq_getD, memNat_eq_decide]
  unfold isPinchPure
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      mem_collectPinchHats d phi deg (by omega)]
  constructor
  · rintro ⟨h1, h2, a, ha, hp, hg⟩
    exact ⟨⟨h1, h2⟩, a, List.mem_range.mpr (by omega), by rw [hp, hg]; simp⟩
  · rintro ⟨⟨h1, h2⟩, a, ha, hpg⟩
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hpg
    exact ⟨h1, h2, a, by have := List.mem_range.mp ha; omega, hpg.1, hpg.2⟩

theorem walkRightFast_eq_walkRightPure {d M m : Nat} {Z phi deg : List Nat}
    (hM : 0 < M) (hpm : phi.length = m) (hdm : deg.length = m) :
    ∀ (fuel u : Nat), u < M →
      walkRightFast M Z (collectPinchHats d phi deg) fuel u =
        walkRightPure M (isPinchPure d Z phi deg m) fuel u
  | 0, _, _ => rfl
  | fuel + 1, u, hu => by
      unfold walkRightFast walkRightPure
      dsimp only
      rw [nextMod_eq u M hu, memNat_collectPinchHats_eq_isPinchPure hpm hdm ((u + 1) % M)]
      by_cases hp : isPinchPure d Z phi deg m ((u + 1) % M) = true
      · simp [hp, walkRightFast_eq_walkRightPure hM hpm hdm fuel ((u + 1) % M) (Nat.mod_lt _ hM)]
      · simp [Bool.eq_false_iff.mpr hp]

theorem findIdxPure_lt {xs : List Nat} {v t : Nat} (hf : findIdxPure xs v = some t) :
    t < xs.length ∧ xs.getD t 999999 = v := by
  unfold findIdxPure at hf
  have hmem := List.mem_of_find?_eq_some hf
  have hpred := List.find?_some hf
  exact ⟨List.mem_range.mp hmem, beq_iff_eq.mp hpred⟩

private theorem rfRowFast_rng_eq : ∀ (n base : Nat),
    rfRowFast.rng n base = (List.range n).map (fun k => 1 + (base + k))
  | 0, _ => rfl
  | n + 1, base => by
      unfold rfRowFast.rng
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, rfRowFast_rng_eq n (base + 1)]
      simp only [Nat.add_zero]
      congr 1
      have hfn : (fun k => 1 + (base + 1 + k)) = ((fun k => 1 + (base + k)) ∘ Nat.succ) := by
        funext k; dsimp [Function.comp]; omega
      rw [hfn]

theorem rfRowFast_eq_rfRowPure {d M m : Nat} (hd5 : 5 ≤ d) {link Z phi deg : List Nat}
    (_hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hZM : Z.length = M) (hM : 0 < M)
    (hpm : phi.length = m) (hdm : deg.length = m)
    (a hv g : Nat) :
    rfRowFast d M link Z (collectPinchHats d phi deg) a hv g =
      rfRowPure d M link Z (walkRightPure M (isPinchPure d Z phi deg m) M) a hv g := by
  have hd0 : 0 < d := by omega
  unfold rfRowFast rfRowPure
  by_cases h0 : hv = 0
  · subst h0
    simp only [Nat.beq_eq.mpr rfl, beq_self_eq_true, ite_true]
    by_cases hdg : d = g
    · subst hdg
      simp only [Nat.beq_eq.mpr rfl, beq_self_eq_true, ite_true, rfRowFast_rng_eq]
      simp
    · simp [nat_beq_false hdg, beq_false_of_ne hdg]
  · simp only [nat_beq_false h0, beq_false_of_ne h0, Bool.false_eq_true, ite_false]
    by_cases h1 : 1 ≤ hv ∧ hv ≤ d
    · have hbF : (Nat.ble 1 hv && Nat.ble hv d) = true := by simp [Nat.ble_eq.mpr h1.1, Nat.ble_eq.mpr h1.2]
      have hbP : (decide (1 ≤ hv) && decide (hv ≤ d)) = true := by simp [h1.1, h1.2]
      simp only [hbF, hbP, ite_true, getNatD_eq_getD]
      have hi : hv - 1 < d := by omega
      have hL59 := h59 (hv - 1) hi
      by_cases hLg : link.getD (hv - 1) 0 ≤ 8 ∧ link.getD (hv - 1) 0 = g
      · have hLF : (Nat.ble (link.getD (hv - 1) 0) 8 && Nat.beq (link.getD (hv - 1) 0) g) = true := by
          rw [Nat.ble_eq.mpr hLg.1, Nat.beq_eq.mpr hLg.2]; rfl
        have hLP : (decide (link.getD (hv - 1) 0 ≤ 8) && (link.getD (hv - 1) 0 == g)) = true := by
          rw [decide_eq_true_eq.mpr hLg.1, beq_iff_eq.mpr hLg.2]; rfl
        simp only [hLF, hLP, ite_true]
        have him1 : (if Nat.beq (hv - 1) 0 then d - 1 else (hv - 1) - 1) = ((hv - 1) + d - 1) % d := by
          by_cases hi0 : hv - 1 = 0
          · rw [hi0]; simp [Nat.mod_eq_of_lt (show d - 1 < d by omega)]
          · simp only [nat_beq_false hi0, Bool.false_eq_true, ite_false]
            rw [show (hv - 1) + d - 1 = ((hv - 1) - 1) + d by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (show (hv - 1) - 1 < d by omega)]
        have hip1 : (if Nat.beq ((hv - 1) + 1) d then 0 else (hv - 1) + 1) = ((hv - 1) + 1) % d := by
          by_cases hid : (hv - 1) + 1 = d
          · rw [hid]; simp
          · simp [nat_beq_false hid, Nat.mod_eq_of_lt (show (hv - 1) + 1 < d by omega)]
        rw [him1, hip1]
        have hLcases : link.getD (hv - 1) 0 = 5 ∨ link.getD (hv - 1) 0 = 6 ∨ link.getD (hv - 1) 0 = 7 ∨ link.getD (hv - 1) 0 = 8 := by omega
        rcases hLcases with hL5 | hL6 | hL7 | hL8
        · rw [hL5]; simp
        · rw [hL6]; simp [List.range_succ]
        · rw [hL7]; simp [List.range_succ]
        · rw [hL8]; simp [List.range_succ]
      · have hLF : (Nat.ble (link.getD (hv - 1) 0) 8 && Nat.beq (link.getD (hv - 1) 0) g) = false := by
          apply Bool.eq_false_iff.mpr; intro hc
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc; exact hLg hc
        have hLP : (decide (link.getD (hv - 1) 0 ≤ 8) && (link.getD (hv - 1) 0 == g)) = false := by
          apply Bool.eq_false_iff.mpr; intro hc
          rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; exact hLg hc
        rw [hLF, hLP]; rfl
    · have hbF : (Nat.ble 1 hv && Nat.ble hv d) = false := by
        apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc; exact h1 hc
      have hbP : (decide (1 ≤ hv) && decide (hv ≤ d)) = false := by
        apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact h1 hc
      simp only [hbF, hbP, Bool.false_eq_true, ite_false]
      by_cases h2 : 1 + d ≤ hv ∧ hv < 1 + 2 * d
      · have hb2F : (Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d)) = true := by
          simp [Nat.ble_eq.mpr h2.1, Nat.blt_eq.mpr h2.2]
        have hb2P : (decide (1 + d ≤ hv) && decide (hv < 1 + 2 * d)) = true := by simp [h2.1, h2.2]
        simp only [hb2F, hb2P, ite_true]
        by_cases hg58 : 5 ≤ g ∧ g ≤ 8
        · have hgF : (Nat.ble 5 g && Nat.ble g 8) = true := by simp [Nat.ble_eq.mpr hg58.1, Nat.ble_eq.mpr hg58.2]
          have hgP : (decide (5 ≤ g) && decide (g ≤ 8)) = true := by simp [hg58.1, hg58.2]
          simp only [hgF, hgP, ite_true, findIdxFast_eq_findIdxPure]
          have hi : (hv - 1 - d) < d := by omega
          have hip1 : (if Nat.beq ((hv - 1 - d) + 1) d then 0 else (hv - 1 - d) + 1) = ((hv - 1 - d) + 1) % d := by
            by_cases hid : (hv - 1 - d) + 1 = d
            · rw [hid]; simp
            · simp [nat_beq_false hid, Nat.mod_eq_of_lt (show (hv - 1 - d) + 1 < d by omega)]
          cases hfi : findIdxPure Z hv with
          | none => rfl
          | some t =>
              dsimp only
              have htLt : t < M := by rw [← hZM]; exact (findIdxPure_lt hfi).1
              rw [prevMod_eq t M htLt hM, nextMod_eq t M htLt, getNatD_eq_getD, getNatD_eq_getD,
                  hip1,
                  walkRightFast_eq_walkRightPure hM hpm hdm M ((t + M - 1) % M) (Nat.mod_lt _ hM)]
              by_cases hg5 : g = 5
              · subst hg5; rfl
              · simp only [nat_beq_false hg5, beq_false_of_ne hg5, Bool.false_eq_true, ite_false]
                rw [walkRightFast_eq_walkRightPure hM hpm hdm M t htLt]
                have hgCases : g = 6 ∨ g = 7 ∨ g = 8 := by omega
                rcases hgCases with rfl | rfl | rfl <;> rfl
        · have hgF : (Nat.ble 5 g && Nat.ble g 8) = false := by
            apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc; exact hg58 hc
          have hgP : (decide (5 ≤ g) && decide (g ≤ 8)) = false := by
            apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact hg58 hc
          simp [hgF, hgP]
      · have hb2F : (Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d)) = false := by
          apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc; exact h2 hc
        have hb2P : (decide (1 + d ≤ hv) && decide (hv < 1 + 2 * d)) = false := by
          apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact h2 hc
        simp only [hb2F, hb2P, Bool.false_eq_true, ite_false]
        by_cases h3 : 1 + 2 * d ≤ hv ∧ hv < 1 + 5 * d
        · have hb3F : (Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d)) = true := by
            simp [Nat.ble_eq.mpr h3.1, Nat.blt_eq.mpr h3.2]
          have hb3P : (decide (1 + 2 * d ≤ hv) && decide (hv < 1 + 5 * d)) = true := by simp [h3.1, h3.2]
          simp only [hb3F, hb3P, ite_true]
          by_cases hg58 : 5 ≤ g ∧ g ≤ 8
          · have hgF : (Nat.ble 5 g && Nat.ble g 8) = true := by simp [Nat.ble_eq.mpr hg58.1, Nat.ble_eq.mpr hg58.2]
            have hgP : (decide (5 ≤ g) && decide (g ≤ 8)) = true := by simp [hg58.1, hg58.2]
            simp only [hgF, hgP, ite_true, divMod3_spec, getNatD_eq_getD, findIdxFast_eq_findIdxPure]
            have hr1 : (Nat.ble 9 (link.getD ((hv - 1 - 2 * d) / 3) 0) && Nat.beq ((hv - 1 - 2 * d) % 3) 1) =
                (decide (link.getD ((hv - 1 - 2 * d) / 3) 0 ≥ 9) && (((hv - 1 - 2 * d) % 3) + 1 == 2)) := by
              by_cases h9 : 9 ≤ link.getD ((hv - 1 - 2 * d) / 3) 0 <;> by_cases hr : (hv - 1 - 2 * d) % 3 = 1
              · rw [Nat.ble_eq.mpr h9, Nat.beq_eq.mpr hr, decide_eq_true_eq.mpr h9, beq_iff_eq.mpr (by omega)]
              · rw [Nat.ble_eq.mpr h9, nat_beq_false hr, decide_eq_true_eq.mpr h9, beq_false_of_ne (by omega)]
              · rw [nat_ble_false h9, decide_eq_false_iff_not.mpr h9]; rfl
              · rw [nat_ble_false h9, decide_eq_false_iff_not.mpr h9]; rfl
            rw [hr1]
            by_cases hbad : (decide (link.getD ((hv - 1 - 2 * d) / 3) 0 ≥ 9) && (((hv - 1 - 2 * d) % 3) + 1 == 2)) = true
            · simp only [hbad, ite_true]
            · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ite_false]
              cases hfi : findIdxPure Z hv with
              | none => rfl
              | some t =>
                  dsimp only
                  have htLt : t < M := by rw [← hZM]; exact (findIdxPure_lt hfi).1
                  rw [prevMod_eq t M htLt hM, nextMod_eq t M htLt,
                      walkRightFast_eq_walkRightPure hM hpm hdm M ((t + M - 1) % M) (Nat.mod_lt _ hM),
                      walkRightFast_eq_walkRightPure hM hpm hdm M t htLt]
                  have hgCases : g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 := by omega
                  rcases hgCases with rfl | rfl | rfl | rfl <;> rfl
          · have hgF : (Nat.ble 5 g && Nat.ble g 8) = false := by
              apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc; exact hg58 hc
            have hgP : (decide (5 ≤ g) && decide (g ≤ 8)) = false := by
              apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact hg58 hc
            simp [hgF, hgP]
        · have hb3F : (Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d)) = false := by
            apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc; exact h3 hc
          have hb3P : (decide (1 + 2 * d ≤ hv) && decide (hv < 1 + 5 * d)) = false := by
            apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact h3 hc
          simp [hb3F, hb3P]

private theorem findRingFvFast_goK_eq (isPos : Bool) (sh g : Nat) (rfa : List Nat)
    (hg : 0 < g) (hsh : sh < g) :
    ∀ (sfx : List (Bool × Nat)) (base : Nat) (rcFull : List (Bool × Nat)) (t : Nat),
      base + sfx.length = g →
      (∀ idx < sfx.length, sfx.getD idx (false, 0) = rcFull.getD (base + idx) (false, 0)) →
      findRingFvFast.goK isPos g sh rfa t base sfx =
        ((List.range sfx.length).map (base + ·)).findSome? fun k =>
          let p := rcFull.getD k (false, 0)
          if p.1 && p.2 == t then
            some (rfa.getD (slotIdxPure sh g (if isPos then 1 else -1) k) 999999)
          else none := by
  intro sfx
  induction sfx with
  | nil => intros; rfl
  | cons pv rest ih =>
      rcases pv with ⟨isR, v⟩
      intro base rcFull t hsum hget
      unfold findRingFvFast.goK
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.findSome?_cons]
      simp only [Nat.add_zero]
      have h0 := hget 0 (by simp)
      simp only [List.getD_cons_zero, Nat.add_zero] at h0
      rw [← h0]
      dsimp only
      have hbaseG : base < g := by simp at hsum; omega
      have hcondEq : (isR && Nat.beq v t) = (isR && v == t) := by
        cases isR <;> by_cases hvt : v = t <;> simp [hvt, nat_beq_false, beq_false_of_ne]
      rw [hcondEq]
      by_cases hc : (isR && v == t) = true
      · simp [hc, getNatD_eq_getD, slotIdxFast_eq_slotIdxPure hg hsh hbaseG isPos]
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ite_false]
        rw [List.map_map]
        have hcomp : ((base + ·) ∘ Nat.succ) = ((base + 1) + ·) := by
          funext x; dsimp [Function.comp]; omega
        rw [hcomp]
        exact ih (base + 1) rcFull t (by simp at hsum ⊢; omega) (fun idx hidx => by
          have hk1 := hget (idx + 1) (by simp [hidx])
          simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hk1)

theorem findRingFvFast_eq_findRingFvPure (isPos : Bool) :
    ∀ (deg shifts : List Nat) (rotLists : List (List (Bool × Nat))) (rfRows : List (List Nat)) (t : Nat),
      shifts.length = deg.length →
      rotLists.length = deg.length →
      rfRows.length = deg.length →
      (∀ a < deg.length, 0 < deg.getD a 0 ∧ shifts.getD a 0 < deg.getD a 0 ∧ (rotLists.getD a []).length = deg.getD a 0) →
      findRingFvFast isPos deg shifts rotLists rfRows t =
        findRingFvPure deg.length deg shifts (if isPos then 1 else -1) rotLists rfRows t
  | [], [], [], [], _, _, _, _, _ => rfl
  | g :: gs, sh :: shs, rc :: rcs, rfa :: rfas, t, hshL, hrcL, hrfL, hprops => by
      unfold findRingFvFast findRingFvPure
      rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons]
      simp only [List.getD_cons_zero]
      have hp0 := hprops 0 (by simp)
      simp only [List.getD_cons_zero] at hp0
      have hgo0 := findRingFvFast_goK_eq isPos sh g rfa hp0.1 hp0.2.1 rc 0 rc t
        (by omega) (fun _ _ => by simp)
      have hid : (List.range rc.length).map (0 + ·) = List.range g := by
        rw [hp0.2.2]; simp
      rw [hid] at hgo0
      rw [hgo0]
      dsimp only
      cases hfs0 : (List.range g).findSome? (fun k =>
        let p := rc.getD k (false, 0)
        if p.1 && p.2 == t then some (rfa.getD (slotIdxPure sh g (if isPos then 1 else -1) k) 999999)
        else none) with
      | some fv => rfl
      | none =>
          dsimp only
          rw [findRingFvFast_eq_findRingFvPure isPos gs shs rcs rfas t
                (Nat.succ.inj hshL) (Nat.succ.inj hrcL) (Nat.succ.inj hrfL)
                (fun a ha => hprops (a + 1) (by simp [ha]))]
          unfold findRingFvPure
          rw [List.findSome?_map]
          rfl
  | [], _ :: _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _ => by simp at h

theorem walkRightPure_pinch_step {M : Nat} (hM : 0 < M) {isPinch : Nat → Bool}
    (hNonPinch : ∃ w < M, isPinch w = false) :
    ∀ u < M, isPinch ((u + 1) % M) = true →
      walkRightPure M isPinch M u = walkRightPure M isPinch M ((u + 1) % M) := by
  -- General lemma: if within `k` steps of `u` (i.e. `(u + s) % M` for some `1 ≤ s ≤ k`) `isPinch = false`,
  -- then for ANY `fuel ≥ k`, `walkRightPure M isPinch fuel u = walkRightPure M isPinch k u`!
  have hstab : ∀ (k : Nat) {u : Nat}, u < M →
      (∃ s, 1 ≤ s ∧ s ≤ k ∧ isPinch ((u + s) % M) = false) →
      ∀ fuel, k ≤ fuel → walkRightPure M isPinch fuel u = walkRightPure M isPinch k u := by
    intro k
    induction k with
    | zero =>
        intro u _ ⟨s, hs1, hs0, _⟩
        omega
    | succ k' ih =>
        intro u hu ⟨s, hs1, hsk, hpf⟩ fuel hfuel
        rcases fuel with _ | fuel'
        · omega
        · unfold walkRightPure
          dsimp only
          by_cases hp1 : isPinch ((u + 1) % M) = true
          · simp only [hp1, ite_true]
            have hsGt1 : 2 ≤ s := by
              by_cases hsEq1 : s = 1
              · subst hsEq1; rw [hpf] at hp1; cases hp1
              · omega
            exact ih (Nat.mod_lt _ hM) ⟨s - 1, by omega, by omega, by
              have hmod : (((u + 1) % M + (s - 1)) % M) = (u + s) % M := by
                rw [Nat.mod_add_mod, show u + 1 + (s - 1) = u + s by omega]
              rw [hmod]; exact hpf⟩ fuel' (by omega)
          · simp [Bool.eq_false_iff.mpr hp1]
  intro u hu hp1
  obtain ⟨w, hwLt, hwF⟩ := hNonPinch
  let u1 := (u + 1) % M
  have hu1 : u1 < M := Nat.mod_lt _ hM
  -- Distance `s ∈ 1..M` from `u1` to `w` modulo `M`:
  have hexS : ∃ s, 1 ≤ s ∧ s ≤ M ∧ (u1 + s) % M = w := by
    by_cases hle : u1 < w
    · exact ⟨w - u1, by omega, by omega, by rw [show u1 + (w - u1) = w by omega, Nat.mod_eq_of_lt hwLt]⟩
    · refine ⟨M + w - u1, by omega, by omega, ?_⟩
      rw [show u1 + (M + w - u1) = w + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hwLt]
  obtain ⟨s, hs1, hsM, hsw⟩ := hexS
  -- Notice `s` cannot be `M` if `isPinch u1 = true`! Because `(u1 + M) % M = u1`, and `isPinch w = false`!
  have hsLtM : s ≤ M - 1 := by
    by_cases hsEqM : s = M
    · exfalso
      rw [hsEqM, Nat.add_mod_right, Nat.mod_eq_of_lt hu1] at hsw
      rw [← hsw, hp1] at hwF; cases hwF
    · omega
  have h1 : walkRightPure M isPinch M u = walkRightPure M isPinch (M - 1) u1 := by
    have hstep1 : ∀ (fuel : Nat), fuel = (M - 1) + 1 →
        walkRightPure M isPinch fuel u = walkRightPure M isPinch (M - 1) u1 := by
      rintro _ rfl
      change (if isPinch u1 = true then walkRightPure M isPinch (M - 1) u1 else u) = walkRightPure M isPinch (M - 1) u1
      have hp1' : isPinch u1 = true := hp1
      rw [hp1']; rfl
    exact hstep1 M (by omega)
  have h2 : walkRightPure M isPinch M u1 = walkRightPure M isPinch (M - 1) u1 :=
    hstab (M - 1) hu1 ⟨s, hs1, hsLtM, by rw [hsw]; exact hwF⟩ M (by omega)
  exact h1.trans h2.symm

theorem pinchHats_lt_implies_nonPinch {d m : Nat} {Z phi deg : List Nat}
    (hpm : phi.length = m) (hdm : deg.length = m)
    (hZnd : Z.Nodup)
    (hlt : (collectPinchHats d phi deg).length < Z.length) :
    ∃ w < Z.length, isPinchPure d Z phi deg m w = false := by
  have haux : ∀ (remZ : List Nat) (ph : List Nat),
      remZ.Nodup →
      ph.length < remZ.length →
      ∃ x ∈ remZ, x ∉ ph := by
    intro remZ
    induction remZ with
    | nil => intros _ _ h; simp at h
    | cons z zs ih =>
        intro ph hnd hlen
        rw [List.nodup_cons] at hnd
        by_cases hz : z ∈ ph
        · have herLen : (ph.erase z).length < zs.length := by
            have her := List.length_erase_of_mem hz
            have hpos : 0 < ph.length := List.length_pos_of_mem hz
            simp only [List.length_cons] at hlen
            omega
          obtain ⟨x, hxZs, hxNotEr⟩ := ih (ph.erase z) hnd.2 herLen
          refine ⟨x, List.mem_cons_of_mem _ hxZs, fun hxPh => hxNotEr ?_⟩
          have hxz : x ≠ z := fun heq => hnd.1 (heq ▸ hxZs)
          exact (List.mem_erase_of_ne hxz).mpr hxPh
        · exact ⟨z, List.mem_cons_self, hz⟩
  have hgetIdx : ∀ (xs : List Nat) (x : Nat), x ∈ xs → ∃ idx < xs.length, xs.getD idx 999999 = x := by
    intro xs
    induction xs with
    | nil => intros _ h; cases h
    | cons y ys ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨0, by simp, rfl⟩
        · obtain ⟨idx, hidx, heq⟩ := ih x hmem
          exact ⟨idx + 1, by simp [hidx], heq⟩
  obtain ⟨x, hxZ, hxNotPh⟩ := haux Z (collectPinchHats d phi deg) hZnd hlt
  obtain ⟨w, hwLt, hwEq⟩ := hgetIdx Z x hxZ
  have hpf : isPinchPure d Z phi deg m w = false := by
    rw [← memNat_collectPinchHats_eq_isPinchPure hpm hdm w, getNatD_eq_getD, hwEq, memNat_eq_decide]
    exact decide_eq_false hxNotPh
  exact ⟨w, hwLt, hpf⟩

/-! ### Part 5B: Local Spoke Invariance (`mkSampleLink` -> Arbitrary `link ∈ [5..9]^d`) -/

def zPrefixLen (link : List Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => zPrefixLen link s + (link.getD s 5 - 4)

theorem buildZSector_length {d i L : Nat} (h59 : 5 ≤ L ∧ L ≤ 9) :
    (buildZSector d i L).length = L - 4 := by
  unfold buildZSector
  have : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem buildZPure_split {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) :
    ∀ k ≤ d,
      ((List.range k).flatMap fun i => buildZSector d i (link.getD i 0)).length = zPrefixLen link k
  | 0, _ => rfl
  | k + 1, hk => by
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
          buildZPure_split h59 k (by omega), buildZSector_length (h59 k (by omega)), zPrefixLen]
      have hk' : link.getD k 5 = link.getD k 0 := by
        cases hc : link[k]? <;> simp [List.getD, hc]
        have := h59 k (by omega)
        simp [List.getD, hc] at this
      rw [hk']

theorem buildZPure_length_eq {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) :
    (buildZPure d link).length = zPrefixLen link d :=
  buildZPure_split h59 d (Nat.le_refl d)

theorem zPrefixLen_mono (link : List Nat) {a b : Nat} (hab : a ≤ b) :
    zPrefixLen link a ≤ zPrefixLen link b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [zPrefixLen]; omega

theorem zPrefixLen_pos {d : Nat} (hd5 : 5 ≤ d) {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) :
    0 < zPrefixLen link d := by
  have h1 : zPrefixLen link 1 ≤ zPrefixLen link d := zPrefixLen_mono link (by omega)
  have h0 := h59 0 (by omega)
  have heq : link.getD 0 5 = link.getD 0 0 := by
    cases hc : link[0]? <;> simp [List.getD, hc] at h0 ⊢
  simp only [zPrefixLen, heq] at h1
  omega

theorem getD_flatMap_sector {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) :
    ∀ (k : Nat), k ≤ d → ∀ (i off : Nat), i < k → off < link.getD i 0 - 4 →
      ((List.range k).flatMap fun s => buildZSector d s (link.getD s 0)).getD
        (zPrefixLen link i + off) 999999 =
      (buildZSector d i (link.getD i 0)).getD off 999999 := by
  intro k
  induction k with
  | zero => intros _ _ _ hi; omega
  | succ k' ih =>
      intro hk i off hi hoff
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlenL := buildZPure_split h59 k' (by omega)
      by_cases hik : i < k'
      · have hle : zPrefixLen link (i + 1) ≤ zPrefixLen link k' := zPrefixLen_mono link hik
        have heq5 : link.getD i 5 = link.getD i 0 := by
          have := h59 i (by omega)
          cases hc : link[i]? <;> simp [List.getD, hc] at this ⊢
        simp only [zPrefixLen, heq5] at hle
        have hidxLt : zPrefixLen link i + off < ((List.range k').flatMap fun s => buildZSector d s (link.getD s 0)).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidxLt, ← List.getD_eq_getElem?_getD]
        exact ih (by omega) i off hik hoff
      · have hiEq : i = k' := by omega
        subst hiEq
        have hidxGe : ((List.range i).flatMap fun s => buildZSector d s (link.getD s 0)).length ≤ zPrefixLen link i + off := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hidxGe, hlenL,
            show zPrefixLen link i + off - zPrefixLen link i = off by omega,
            ← List.getD_eq_getElem?_getD]

theorem buildZPure_getD_sector {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {i off : Nat} (hi : i < d) (hoff : off < link.getD i 0 - 4) :
    (buildZPure d link).getD (zPrefixLen link i + off) 999999 =
      (buildZSector d i (link.getD i 0)).getD off 999999 :=
  getD_flatMap_sector h59 d (Nat.le_refl d) i off hi hoff

private def zElemSector (d x : Nat) : Nat :=
  if 1 + d ≤ x && x < 1 + 2 * d then x - 1 - d
  else if 1 + 2 * d ≤ x && x < 1 + 5 * d then (x - 1 - 2 * d) / 3
  else (x - 1000) / 2

private theorem zElemSector_hat {d i : Nat} (hi : i < d) :
    zElemSector d (1 + d + i) = i := by
  unfold zElemSector
  simp [show 1 + d ≤ 1 + d + i by omega, show 1 + d + i < 1 + 2 * d by omega]
  omega

private theorem zElemSector_fan {d i r : Nat} (hi : i < d) (hr : r < 3) :
    zElemSector d (1 + 2 * d + 3 * i + r) = i := by
  unfold zElemSector
  simp [show ¬ (1 + 2 * d + 3 * i + r < 1 + 2 * d) by omega,
        show 1 + 2 * d ≤ 1 + 2 * d + 3 * i + r by omega,
        show 1 + 2 * d + 3 * i + r < 1 + 5 * d by omega]
  omega

private theorem zElemSector_deg9 {d i b : Nat} (hd14 : d ≤ 14) (hi : i < d) (hb : b < 2) :
    zElemSector d (1000 + 2 * i + b) = i := by
  unfold zElemSector
  simp [show ¬ (1000 + 2 * i + b < 1 + 2 * d) by omega,
        show ¬ (1000 + 2 * i + b < 1 + 5 * d) by omega]
  omega

private theorem buildZSector_nodup_and_sec {d i L : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (hi : i < d) (h59 : 5 ≤ L ∧ L ≤ 9) :
    (buildZSector d i L).Nodup ∧
    ∀ x ∈ buildZSector d i L, zElemSector d x = i := by
  have hcases : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp [buildZSector], ?_⟩
    intro x hx; simp [buildZSector] at hx; subst hx
    exact zElemSector_hat hi
  · refine ⟨by simp [buildZSector]; omega, ?_⟩
    intro x hx; simp [buildZSector] at hx
    rcases hx with rfl | rfl
    · simpa using zElemSector_fan hi (show 0 < 3 by decide)
    · exact zElemSector_hat hi
  · refine ⟨by simp [buildZSector, List.range_succ]; omega, ?_⟩
    intro x hx; simp [buildZSector, List.range_succ] at hx
    rcases hx with rfl | rfl | rfl
    · simpa using zElemSector_fan hi (show 0 < 3 by decide)
    · exact zElemSector_fan hi (show 1 < 3 by decide)
    · exact zElemSector_hat hi
  · refine ⟨by simp [buildZSector, List.range_succ]; omega, ?_⟩
    intro x hx; simp [buildZSector, List.range_succ] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa using zElemSector_fan hi (show 0 < 3 by decide)
    · exact zElemSector_fan hi (show 1 < 3 by decide)
    · exact zElemSector_fan hi (show 2 < 3 by decide)
    · exact zElemSector_hat hi
  · refine ⟨by simp [buildZSector]; omega, ?_⟩
    intro x hx; simp [buildZSector] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simpa using zElemSector_fan hi (show 0 < 3 by decide)
    · simpa using zElemSector_deg9 hd14 hi (show 0 < 2 by decide)
    · exact zElemSector_deg9 hd14 hi (show 1 < 2 by decide)
    · exact zElemSector_fan hi (show 2 < 3 by decide)
    · exact zElemSector_hat hi

theorem buildZPure_nodup {d : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14) {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) :
    (buildZPure d link).Nodup := by
  have haux : ∀ k ≤ d,
      ((List.range k).flatMap fun i => buildZSector d i (link.getD i 0)).Nodup ∧
      ∀ x ∈ ((List.range k).flatMap fun i => buildZSector d i (link.getD i 0)), zElemSector d x < k := by
    intro k
    induction k with
    | zero => simp
    | succ k' ih =>
        intro hk
        obtain ⟨hnd1, hsec1⟩ := ih (by omega)
        obtain ⟨hnd2, hsec2⟩ := buildZSector_nodup_and_sec hd5 hd14 (show k' < d by omega) (h59 k' (by omega))
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        refine ⟨List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩, ?_⟩
        · intro x hx1 y hy2 heq
          subst heq
          have hs1 := hsec1 x hx1
          have hs2 := hsec2 x hy2
          omega
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · have := hsec1 x hx1; omega
          · have := hsec2 x hx2; omega
  exact (haux d (Nat.le_refl d)).1

private theorem nodup_getD_inj {xs : List Nat} (hnd : xs.Nodup) :
    ∀ {i j : Nat}, i < xs.length → j < xs.length → xs.getD i 999999 = xs.getD j 999999 → i = j := by
  induction xs with
  | nil => intros _ _ hi; simp at hi
  | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      intro i j hi hj heq
      rcases i with _ | i' <;> rcases j with _ | j'
      · rfl
      · exfalso
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hj' : j' < rest.length := by simp at hj; omega
        have hmem : rest.getD j' 999999 ∈ rest := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
          exact List.getElem_mem hj'
        exact hnd.1 (heq ▸ hmem)
      · exfalso
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hi' : i' < rest.length := by simp at hi; omega
        have hmem : rest.getD i' 999999 ∈ rest := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
          exact List.getElem_mem hi'
        exact hnd.1 (heq.symm ▸ hmem)
      · exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

theorem findIdxPure_unique {xs : List Nat} (hnd : xs.Nodup) {t v : Nat}
    (ht : t < xs.length) (hval : xs.getD t 999999 = v) :
    findIdxPure xs v = some t := by
  cases hf : findIdxPure xs v with
  | none =>
      exfalso
      unfold findIdxPure at hf
      have hall := List.find?_eq_none.mp hf t (List.mem_range.mpr ht)
      rw [hval] at hall; simp at hall
  | some t' =>
      obtain ⟨ht', hval'⟩ := findIdxPure_lt hf
      exact congrArg some (nodup_getD_inj hnd ht' ht (hval'.trans hval.symm))

/-- End-of-sector index `hatPos link i = zPrefixLen link (i + 1) - 1`:
the index of hat `1 + d + i` (last element of sector `i`) in `buildZPure d link`! -/
def hatPos (link : List Nat) (i : Nat) : Nat :=
  zPrefixLen link i + (link.getD i 0 - 5)

theorem hatPos_lt_length {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {i : Nat} (hi : i < d) :
    hatPos link i < (buildZPure d link).length := by
  rw [buildZPure_length_eq h59]
  have hle : zPrefixLen link (i + 1) ≤ zPrefixLen link d := zPrefixLen_mono link hi
  have heq5 : link.getD i 5 = link.getD i 0 := by
    have := h59 i hi
    cases hc : link[i]? <;> simp [List.getD, hc] at this ⊢
  simp only [zPrefixLen, heq5] at hle
  unfold hatPos
  have := (h59 i hi).1
  omega

theorem hatPos_getD {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {i : Nat} (hi : i < d) :
    (buildZPure d link).getD (hatPos link i) 999999 = 1 + d + i := by
  have hL := h59 i hi
  unfold hatPos
  rw [buildZPure_getD_sector h59 hi (by omega)]
  have hcases : link.getD i 0 = 5 ∨ link.getD i 0 = 6 ∨ link.getD i 0 = 7 ∨ link.getD i 0 = 8 ∨ link.getD i 0 = 9 := by omega
  rcases hcases with h5 | h6 | h7 | h8 | h9
  · rw [h5]; simp [buildZSector]
  · rw [h6]; simp [buildZSector]
  · rw [h7]; simp [buildZSector, List.range_succ]
  · rw [h8]; simp [buildZSector, List.range_succ]
  · rw [h9]; simp [buildZSector]

theorem hatPos_next_eq_sector_start {d : Nat} (_hd5 : 5 ≤ d) {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {i : Nat} (hi : i < d) :
    (hatPos link i + 1) % (buildZPure d link).length = zPrefixLen link ((i + 1) % d) := by
  rw [buildZPure_length_eq h59]
  have hstep : hatPos link i + 1 = zPrefixLen link (i + 1) := by
    have hz : zPrefixLen link (i + 1) = zPrefixLen link i + (link.getD i 5 - 4) := rfl
    rw [hz]; unfold hatPos
    have hL := h59 i hi
    have heq5 : link.getD i 5 = link.getD i 0 := by
      cases hc : link[i]? <;> simp [List.getD, hc] at hL ⊢
    rw [heq5]; omega
  rw [hstep]
  by_cases hid : i + 1 < d
  · rw [Nat.mod_eq_of_lt hid]
    have hlt : zPrefixLen link (i + 1) < zPrefixLen link d := by
      have hle : zPrefixLen link (i + 2) ≤ zPrefixLen link d := zPrefixLen_mono link hid
      have hz2 : zPrefixLen link (i + 2) = zPrefixLen link (i + 1) + (link.getD (i + 1) 5 - 4) := rfl
      rw [hz2] at hle
      have hL1 := h59 (i + 1) hid
      have heq5 : link.getD (i + 1) 5 = link.getD (i + 1) 0 := by
        cases hc : link[i + 1]? <;> simp [List.getD, hc] at hL1 ⊢
      rw [heq5] at hle
      omega
    exact Nat.mod_eq_of_lt hlt
  · have hiEq : i + 1 = d := by omega
    rw [hiEq, Nat.mod_self, Nat.mod_self]; rfl

theorem sector_start_getD {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {j : Nat} (hj : j < d) :
    (buildZPure d link).getD (zPrefixLen link j) 999999 =
      if link.getD j 0 = 5 then 1 + d + j else 1 + 2 * d + 3 * j := by
  have hL := h59 j hj
  have h0 := buildZPure_getD_sector h59 hj (off := 0) (by omega)
  rw [Nat.add_zero] at h0
  rw [h0]
  have hcases : link.getD j 0 = 5 ∨ link.getD j 0 = 6 ∨ link.getD j 0 = 7 ∨ link.getD j 0 = 8 ∨ link.getD j 0 = 9 := by omega
  rcases hcases with h5 | h6 | h7 | h8 | h9
  · rw [h5]; simp [buildZSector]
  · rw [h6]; simp [buildZSector]
  · rw [h7]; simp [buildZSector, List.range_succ]
  · rw [h8]; simp [buildZSector, List.range_succ]
  · rw [h9]; simp [buildZSector]

theorem hatPos_prev_getD {d : Nat} (hd5 : 5 ≤ d) {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {i : Nat} (hi : i < d) :
    let M := (buildZPure d link).length
    let t := hatPos link i
    (buildZPure d link).getD ((t + M - 1) % M) 999999 =
      if link.getD i 0 = 5 then 1 + d + (i + d - 1) % d
      else if link.getD i 0 = 6 then 1 + 2 * d + 3 * i
      else if link.getD i 0 = 7 then 1 + 2 * d + 3 * i + 1
      else 1 + 2 * d + 3 * i + 2 := by
  dsimp only
  let M := (buildZPure d link).length
  have hM : 0 < M := by dsimp [M]; rw [buildZPure_length_eq h59]; exact zPrefixLen_pos hd5 h59
  have htLt : hatPos link i < M := hatPos_lt_length h59 hi
  have hL := h59 i hi
  by_cases hL5 : link.getD i 0 = 5
  · simp only [hL5, ite_true]
    -- When `link[i] = 5`, `hatPos link i = zPrefixLen link i`!
    have htEq : hatPos link i = zPrefixLen link i := by unfold hatPos; rw [hL5]; simp
    let im1 := (i + d - 1) % d
    have him1 : im1 < d := Nat.mod_lt _ (by omega)
    have hsucc := hatPos_next_eq_sector_start hd5 h59 him1
    have him1_next : (im1 + 1) % d = i := by
      dsimp [im1]
      by_cases hi0 : i = 0
      · subst hi0; rw [Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega), show d - 1 + 1 = d by omega, Nat.mod_self]
      · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i - 1 < d by omega), show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
    rw [him1_next] at hsucc
    -- So `(hatPos link im1 + 1) % M = hatPos link i`!
    have hprevEq : (hatPos link i + M - 1) % M = hatPos link im1 := by
      have hpLt : hatPos link im1 < M := hatPos_lt_length h59 him1
      rw [htEq, ← hsucc]
      by_cases hwrap : hatPos link im1 + 1 < M
      · rw [Nat.mod_eq_of_lt hwrap, show hatPos link im1 + 1 + M - 1 = hatPos link im1 + M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hpLt]
      · have heqM : hatPos link im1 + 1 = M := by omega
        rw [heqM, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show M - 1 < M by omega)]
        omega
    rw [hprevEq]
    exact hatPos_getD h59 him1
  · simp only [hL5, ite_false]
    have hposOff : 0 < link.getD i 0 - 5 := by omega
    have htPos : 0 < hatPos link i := by unfold hatPos; omega
    have hprevEq : (hatPos link i + M - 1) % M = zPrefixLen link i + (link.getD i 0 - 6) := by
      rw [show hatPos link i + M - 1 = (hatPos link i - 1) + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show hatPos link i - 1 < M by omega)]
      unfold hatPos; omega
    rw [hprevEq, buildZPure_getD_sector h59 hi (by omega)]
    have hcases : link.getD i 0 = 6 ∨ link.getD i 0 = 7 ∨ link.getD i 0 = 8 ∨ link.getD i 0 = 9 := by omega
    rcases hcases with h6 | h7 | h8 | h9
    · rw [h6]; simp [buildZSector]
    · rw [h7]; simp [buildZSector, List.range_succ]
    · rw [h8]; simp [buildZSector, List.range_succ]
    · rw [h9]; simp [buildZSector]

/-! ### `validSpReqs`, `mkSampleLink`, and `localSpokeSound` Properties -/

theorem validSpReqs_spec {d : Nat} :
    ∀ {spReqs : List CondIv}, validSpReqs d spReqs = true →
      ∀ i : Nat,
        5 ≤ (getSpIv spReqs i).1 ∧ (getSpIv spReqs i).1 ≤ (getSpIv spReqs i).2 ∧ (getSpIv spReqs i).2 ≤ 9 ∧
        (∀ lo' hi', (i, lo', hi') ∈ spReqs → lo' = (getSpIv spReqs i).1 ∧ hi' = (getSpIv spReqs i).2) ∧
        (getSpIv spReqs i ≠ (5, 9) → i < d ∧ (i, (getSpIv spReqs i).1, (getSpIv spReqs i).2) ∈ spReqs)
  | [], _, i => by simp [getSpIv, getSpIv.go]
  | (k, clo, chi) :: rest, hv, i => by
      unfold validSpReqs at hv
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          Nat.blt_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hv
      obtain ⟨⟨⟨⟨⟨hkd, h5⟩, hlh⟩, h9⟩, hnoDup⟩, hvRest⟩ := hv
      have hstep : getSpIv ((k, clo, chi) :: rest) i = if Nat.beq k i then (clo, chi) else getSpIv rest i := rfl
      rw [hstep]
      by_cases hki : k = i
      · subst hki
        simp only [Nat.beq_eq.mpr rfl, ite_true]
        refine ⟨h5, hlh, h9, ?_, fun _ => ⟨hkd, List.mem_cons_self⟩⟩
        intro lo' hi' hmem
        rcases List.mem_cons.mp hmem with heq | hmemRest
        · injection heq with _ hp
          injection hp with e1 e2
          exact ⟨e1, e2⟩
        · exfalso
          have hany : (rest.any fun (k2, _, _) => Nat.beq k k2) = true :=
            List.any_eq_true.mpr ⟨(k, lo', hi'), hmemRest, Nat.beq_eq.mpr rfl⟩
          rw [hany] at hnoDup; cases hnoDup
      · simp only [nat_beq_false hki, Bool.false_eq_true, ite_false]
        have ih := validSpReqs_spec hvRest i
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_, fun hne => ⟨(ih.2.2.2.2 hne).1, List.mem_cons_of_mem _ (ih.2.2.2.2 hne).2⟩⟩
        intro lo' hi' hmem
        rcases List.mem_cons.mp hmem with heq | hmemRest
        · injection heq with ek _; exact absurd ek.symm hki
        · exact ih.2.2.2.1 lo' hi' hmemRest

theorem mkSampleLink_spec (d : Nat) (spReqs : List CondIv) (hv : validSpReqs d spReqs = true) :
    (mkSampleLink d spReqs).length = d ∧
    (∀ u < d, (mkSampleLink d spReqs).getD u 0 = (getSpIv spReqs u).1) ∧
    (∀ u < d, 5 ≤ (mkSampleLink d spReqs).getD u 0 ∧ (mkSampleLink d spReqs).getD u 0 ≤ 9) := by
  have hgo : ∀ (n base : Nat),
      (mkSampleLink.go spReqs n base).length = n ∧
      ∀ k < n, (mkSampleLink.go spReqs n base).getD k 0 = (getSpIv spReqs (base + k)).1 := by
    intro n
    induction n with
    | zero => intro _; simp [mkSampleLink.go]
    | succ n' ih =>
        intro base
        unfold mkSampleLink.go
        obtain ⟨ihL, ihG⟩ := ih (base + 1)
        refine ⟨by simp [ihL], fun k hk => ?_⟩
        rcases k with _ | k'
        · simp
        · simp only [List.getD_cons_succ]
          rw [ihG k' (by omega)]
          congr 2; omega
  obtain ⟨hL, hG⟩ := hgo d 0
  have hG' : ∀ u < d, (mkSampleLink d spReqs).getD u 0 = (getSpIv spReqs u).1 := by
    intro u hu; simpa [mkSampleLink] using hG u hu
  refine ⟨hL, hG', fun u hu => ?_⟩
  rw [hG' u hu]
  have hs := validSpReqs_spec hv u
  exact ⟨hs.1, Nat.le_trans hs.2.1 hs.2.2.1⟩

theorem link_in_getSpIv {d : Nat} {link : List Nat} {α : Nat → Nat} {spReqs : List CondIv}
    (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hv : validSpReqs d spReqs = true)
    (heval : evalCondIv (valAt d link α) spReqs = true)
    {u : Nat} (hu : u < d) :
    (getSpIv spReqs u).1 ≤ link.getD u 0 ∧ link.getD u 0 ≤ (getSpIv spReqs u).2 := by
  have hs := validSpReqs_spec hv u
  by_cases hdef : getSpIv spReqs u = (5, 9)
  · rw [hdef]; exact h59 u hu
  · obtain ⟨_, hmem⟩ := hs.2.2.2.2 hdef
    have hall := (evalCondIv_iff_all (valAt d link α) spReqs).mp heval _ hmem
    dsimp only at hall
    exact by rwa [valAt_spoke hlen hu] at hall

/-- Finds `(sec, fromEnd)` for an index `u < zPrefixLen link d`:
`sec < d` is the unique sector with `zPrefixLen link sec ≤ u < zPrefixLen link (sec + 1)`,
and `fromEnd = hatPos link sec - u < link[sec] - 4` is the distance from the end of sector `sec`! -/
def zSectorFromEnd (link : List Nat) (d u : Nat) : Nat × Nat :=
  let rec go : Nat → Nat → Nat × Nat
    | 0, _ => (0, 0)
    | rem + 1, s =>
        if u < zPrefixLen link (s + 1) then (s, hatPos link s - u)
        else go rem (s + 1)
  go d 0

theorem zSectorFromEnd_spec {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {u : Nat} (hu : u < zPrefixLen link d) :
    let (sec, fe) := zSectorFromEnd link d u
    sec < d ∧ fe ≤ link.getD sec 0 - 5 ∧ u + fe = hatPos link sec := by
  have hgo : ∀ (rem s : Nat),
      s + rem = d →
      zPrefixLen link s ≤ u →
      let (sec, fe) := zSectorFromEnd.go link u rem s
      sec < d ∧ fe ≤ link.getD sec 0 - 5 ∧ u + fe = hatPos link sec := by
    intro rem
    induction rem with
    | zero =>
        intro s hsum hge
        rw [Nat.add_zero] at hsum; subst hsum; omega
    | succ rem' ih =>
        intro s hsum hge
        unfold zSectorFromEnd.go
        by_cases hlt : u < zPrefixLen link (s + 1)
        · simp only [hlt, ite_true]
          have hsLt : s < d := by omega
          have hL := h59 s hsLt
          have hz1 : zPrefixLen link (s + 1) = zPrefixLen link s + (link.getD s 0 - 4) := by
            have hz : zPrefixLen link (s + 1) = zPrefixLen link s + (link.getD s 5 - 4) := rfl
            have heq5 : link.getD s 5 = link.getD s 0 := by
              cases hc : link[s]? <;> simp [List.getD, hc] at hL ⊢
            rw [hz, heq5]
          have huLe : u ≤ hatPos link s := by unfold hatPos; omega
          refine ⟨hsLt, ?_, by omega⟩
          unfold hatPos; omega
        · simp only [hlt, ite_false]
          exact ih (s + 1) (by omega) (by omega)
  exact hgo d 0 (Nat.zero_add d) (Nat.zero_le u)

theorem zSectorFromEnd_unique {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {sec fe : Nat} (hsec : sec < d) (hfe : fe ≤ link.getD sec 0 - 5) :
    hatPos link sec - fe < zPrefixLen link d ∧
    zSectorFromEnd link d (hatPos link sec - fe) = (sec, fe) := by
  let u := hatPos link sec - fe
  have hL := h59 sec hsec
  have hz1 : zPrefixLen link (sec + 1) = zPrefixLen link sec + (link.getD sec 0 - 4) := by
    have hz : zPrefixLen link (sec + 1) = zPrefixLen link sec + (link.getD sec 5 - 4) := rfl
    have heq5 : link.getD sec 5 = link.getD sec 0 := by
      cases hc : link[sec]? <;> simp [List.getD, hc] at hL ⊢
    rw [hz, heq5]
  have huLo : zPrefixLen link sec ≤ u := by dsimp [u]; unfold hatPos; omega
  have huHi : u < zPrefixLen link (sec + 1) := by dsimp [u]; unfold hatPos; omega
  have huAll : u < zPrefixLen link d :=
    Nat.lt_of_lt_of_le huHi (zPrefixLen_mono link hsec)
  refine ⟨huAll, ?_⟩
  have hspec := zSectorFromEnd_spec h59 huAll
  rcases hzfe : zSectorFromEnd link d u with ⟨s', fe'⟩
  rw [hzfe] at hspec
  dsimp only at hspec
  obtain ⟨hs'Lt, hfe'Le, huSum⟩ := hspec
  -- Show `s' = sec`!
  have hsEq : s' = sec := by
    by_cases h1 : s' < sec
    · have hle1 : zPrefixLen link (s' + 1) ≤ zPrefixLen link sec := zPrefixLen_mono link h1
      have hLs' := h59 s' hs'Lt
      have hz1' : zPrefixLen link (s' + 1) = zPrefixLen link s' + (link.getD s' 0 - 4) := by
        have hz : zPrefixLen link (s' + 1) = zPrefixLen link s' + (link.getD s' 5 - 4) := rfl
        have heq5 : link.getD s' 5 = link.getD s' 0 := by
          cases hc : link[s']? <;> simp [List.getD, hc] at hLs' ⊢
        rw [hz, heq5]
      unfold hatPos at huSum; omega
    · by_cases h2 : sec < s'
      · have hle2 : zPrefixLen link (sec + 1) ≤ zPrefixLen link s' := zPrefixLen_mono link h2
        unfold hatPos at huSum; omega
      · omega
  subst hsEq
  have hfeEq : fe' = fe := by dsimp [u] at huSum; unfold hatPos at huSum; omega
  rw [hfeEq]

/-- Maps codes in `rfRowPure(sampleLink)` to corresponding codes in `rfRowPure(link)`:
- `< 2000` and `≥ 3000`: identity (`fCode x = x`);
- `2000 + u` (`u < M_s`): `2000 + (hatPos link sec - min fe (link[sec] - 5))` where `(sec, fe) = zSectorFromEnd sLink d u`!
Notice at hats (`fe = 0`, which is ALWAYS where `walkRightPure` stops or starts when `isPinch` holds, or for any sector with `sLink[sec] = link[sec]`), `min fe (link[sec] - 5) = fe`, making `fCode` injective on all `[2000 .. 2000 + M_s)`?
WAIT: what if `u1 ≠ u2` in sector `sec` where `sLink[sec] = 8` and `link[sec] = 9`? Then `link[sec] - 5 = 4 >= 3 >= fe`, so `min fe 4 = fe`!
Wait: can `sLink[sec]` EVER be LARGER than `link[sec]`?!
NO!! `sLink = mkSampleLink d spReqs` sets `sLink[sec] = (getSpIv spReqs sec).1 = lo_sec`!!
AND `link_in_getSpIv` proves `lo_sec ≤ link[sec]` for EVERY `sec < d`!!
HOLD EVERYTHING!! READ THAT AGAIN!!
For EVERY sector `sec < d`:
`sLink[sec] = lo_sec ≤ link[sec]`!!
Therefore `fe ≤ sLink[sec] - 5 ≤ link[sec] - 5` ALWAYS, WITHOUT ANY `min`!!
`fCode` is GLOBALLY INJECTIVE ON ALL OF `Nat` (when restricted to `< 2000`, `[2000 .. 2000 + M_s)`, and `≥ 3000`)!! -/
def fCode (d : Nat) (sLink link : List Nat) (x : Nat) : Nat :=
  let Ms := zPrefixLen sLink d
  if 2000 ≤ x && x < 2000 + Ms then
    let (sec, fe) := zSectorFromEnd sLink d (x - 2000)
    2000 + (hatPos link sec - fe)
  else if 2000 + Ms ≤ x && x < 3000 then
    3000 + x
  else x

theorem fCode_lt_2000 {d : Nat} {sLink link : List Nat} {x : Nat} (hx : x < 2000) :
    fCode d sLink link x = x := by
  unfold fCode
  simp [show ¬ (2000 ≤ x) by omega, show ¬ (2000 + zPrefixLen sLink d ≤ x) by omega]

theorem fCode_ge_3000 {d : Nat} (hd14 : d ≤ 14) {sLink link : List Nat}
    (hs59 : ∀ u < d, 5 ≤ sLink.getD u 0 ∧ sLink.getD u 0 ≤ 9)
    {x : Nat} (hx : 3000 ≤ x) :
    fCode d sLink link x = x := by
  have hMsLt : zPrefixLen sLink d < 1000 := by
    rw [← buildZPure_length_eq hs59]
    have haux : ∀ k ≤ d, ((List.range k).flatMap fun i => buildZSector d i (sLink.getD i 0)).length ≤ 5 * k := by
      intro k
      induction k with
      | zero => simp
      | succ k' ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
              buildZSector_length (hs59 k' (by omega))]
          have h1 := ih (by omega)
          have h2 := (hs59 k' (by omega)).2
          omega
    have hle := haux d (Nat.le_refl d)
    unfold buildZPure; omega
  unfold fCode
  simp [show ¬ (x < 2000 + zPrefixLen sLink d) by omega, show ¬ (x < 3000) by omega]

theorem fCode_walk {d : Nat} {sLink link : List Nat}
    (hs59 : ∀ u < d, 5 ≤ sLink.getD u 0 ∧ sLink.getD u 0 ≤ 9)
    {sec fe : Nat} (hsec : sec < d) (hfe : fe ≤ sLink.getD sec 0 - 5) :
    fCode d sLink link (2000 + (hatPos sLink sec - fe)) = 2000 + (hatPos link sec - fe) := by
  obtain ⟨huLt, hzfe⟩ := zSectorFromEnd_unique hs59 hsec hfe
  unfold fCode
  have hb : (decide (2000 ≤ 2000 + (hatPos sLink sec - fe)) &&
      decide (2000 + (hatPos sLink sec - fe) < 2000 + zPrefixLen sLink d)) = true := by
    simp [huLt]
  simp only [hb, ite_true, show 2000 + (hatPos sLink sec - fe) - 2000 = hatPos sLink sec - fe by omega, hzfe]

theorem fCode_inj {d : Nat} (hd14 : d ≤ 14) {sLink link : List Nat}
    (hs59 : ∀ u < d, 5 ≤ sLink.getD u 0 ∧ sLink.getD u 0 ≤ 9)
    (hl59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hdom : ∀ u < d, sLink.getD u 0 ≤ link.getD u 0) :
    ∀ {x y : Nat},
      (x < 2000 + zPrefixLen sLink d ∨ 3000 ≤ x) →
      (y < 2000 + zPrefixLen sLink d ∨ 3000 ≤ y) →
      fCode d sLink link x = fCode d sLink link y → x = y := by
  have hMlLt : zPrefixLen link d < 1000 := by
    rw [← buildZPure_length_eq hl59]
    have haux : ∀ k ≤ d, ((List.range k).flatMap fun i => buildZSector d i (link.getD i 0)).length ≤ 5 * k := by
      intro k
      induction k with
      | zero => simp
      | succ k' ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
              buildZSector_length (hl59 k' (by omega))]
          have h1 := ih (by omega)
          have h2 := (hl59 k' (by omega)).2
          omega
    have hle := haux d (Nat.le_refl d)
    unfold buildZPure; omega
  have hRangeWalk : ∀ u < zPrefixLen sLink d,
      2000 ≤ fCode d sLink link (2000 + u) ∧ fCode d sLink link (2000 + u) < 3000 := by
    intro u hu
    have hsp := zSectorFromEnd_spec hs59 hu
    rcases hz : zSectorFromEnd sLink d u with ⟨sec, fe⟩
    rw [hz] at hsp; dsimp only at hsp
    have huEq : u = hatPos sLink sec - fe := by omega
    rw [huEq, fCode_walk hs59 hsp.1 hsp.2.1]
    have hpLt := hatPos_lt_length hl59 hsp.1
    rw [buildZPure_length_eq hl59] at hpLt
    omega
  intro x y hx hy heq
  by_cases hx1 : x < 2000
  · rw [fCode_lt_2000 hx1] at heq
    by_cases hy1 : y < 2000
    · rw [fCode_lt_2000 hy1] at heq; exact heq
    · rcases hy with hy2 | hy3
      · obtain ⟨hlo, _⟩ := hRangeWalk (y - 2000) (by omega)
        rw [show 2000 + (y - 2000) = y by omega] at hlo; omega
      · rw [fCode_ge_3000 hd14 hs59 hy3] at heq; omega
  · rcases hx with hx2 | hx3
    · obtain ⟨hxLo, hxHi⟩ := hRangeWalk (x - 2000) (by omega)
      rw [show 2000 + (x - 2000) = x by omega] at hxLo hxHi
      by_cases hy1 : y < 2000
      · rw [fCode_lt_2000 hy1] at heq; omega
      · rcases hy with hy2 | hy3
        · -- Both `x, y ∈ [2000, 2000 + Ms)`!
          have hsx := zSectorFromEnd_spec hs59 (u := x - 2000) (by omega)
          have hsy := zSectorFromEnd_spec hs59 (u := y - 2000) (by omega)
          rcases hzx : zSectorFromEnd sLink d (x - 2000) with ⟨secX, feX⟩
          rcases hzy : zSectorFromEnd sLink d (y - 2000) with ⟨secY, feY⟩
          rw [hzx] at hsx; rw [hzy] at hsy; dsimp only at hsx hsy
          have hxEq : x = 2000 + (hatPos sLink secX - feX) := by omega
          have hyEq : y = 2000 + (hatPos sLink secY - feY) := by omega
          rw [hxEq, hyEq,
              fCode_walk hs59 hsx.1 hsx.2.1,
              fCode_walk hs59 hsy.1 hsy.2.1] at heq
          have hposEq : hatPos link secX - feX = hatPos link secY - feY := by omega
          have hdX := hdom secX hsx.1
          have hdY := hdom secY hsy.1
          have huniqX := (zSectorFromEnd_unique hl59 hsx.1 (show feX ≤ link.getD secX 0 - 5 by omega)).2
          have huniqY := (zSectorFromEnd_unique hl59 hsy.1 (show feY ≤ link.getD secY 0 - 5 by omega)).2
          rw [hposEq, huniqY] at huniqX
          injection huniqX with esec efe
          subst esec; subst efe; omega
        · rw [fCode_ge_3000 hd14 hs59 hy3] at heq; omega
    · rw [fCode_ge_3000 hd14 hs59 hx3] at heq
      by_cases hy1 : y < 2000
      · rw [fCode_lt_2000 hy1] at heq; omega
      · rcases hy with hy2 | hy3
        · obtain ⟨_, hyHi⟩ := hRangeWalk (y - 2000) (by omega)
          rw [show 2000 + (y - 2000) = y by omega] at hyHi; omega
        · rw [fCode_ge_3000 hd14 hs59 hy3] at heq; exact heq

theorem localSpokeSound_mem {d : Nat} {phi : List Nat} {spReqs : List CondIv}
    (hloc : localSpokeSound d phi spReqs = true) :
    validSpReqs d spReqs = true ∧
    ∀ hv ∈ phi,
      hv < 1 + 5 * d ∧
      (1 ≤ hv → hv ≤ d →
        (getSpIv spReqs (hv - 1)).1 = (getSpIv spReqs (hv - 1)).2 ∧
        (getSpIv spReqs (hv - 1)).2 ≤ 8) ∧
      (1 + d ≤ hv → hv < 1 + 2 * d →
        let i := hv - 1 - d
        let ip1 := (i + 1) % d
        ((getSpIv spReqs i).1 = (getSpIv spReqs i).2 ∨ 8 ≤ (getSpIv spReqs i).1) ∧
        (((getSpIv spReqs ip1).1 = 5 ∧ (getSpIv spReqs ip1).2 = 5) ∨ 6 ≤ (getSpIv spReqs ip1).1)) ∧
      (1 + 2 * d ≤ hv → hv < 1 + 5 * d →
        let q := hv - 1 - 2 * d
        (getSpIv spReqs (q / 3)).1 = (getSpIv spReqs (q / 3)).2 ∧
        6 + q % 3 ≤ (getSpIv spReqs (q / 3)).1 ∧
        (getSpIv spReqs (q / 3)).1 ≤ 8) := by
  unfold localSpokeSound at hloc
  rw [Bool.and_eq_true] at hloc
  refine ⟨hloc.1, ?_⟩
  have hgo : ∀ (xs : List Nat), localSpokeSound.go d spReqs xs = true →
      ∀ hv ∈ xs,
        hv < 1 + 5 * d ∧
        (1 ≤ hv → hv ≤ d →
          (getSpIv spReqs (hv - 1)).1 = (getSpIv spReqs (hv - 1)).2 ∧
          (getSpIv spReqs (hv - 1)).2 ≤ 8) ∧
        (1 + d ≤ hv → hv < 1 + 2 * d →
          let i := hv - 1 - d
          let ip1 := (i + 1) % d
          ((getSpIv spReqs i).1 = (getSpIv spReqs i).2 ∨ 8 ≤ (getSpIv spReqs i).1) ∧
          (((getSpIv spReqs ip1).1 = 5 ∧ (getSpIv spReqs ip1).2 = 5) ∨ 6 ≤ (getSpIv spReqs ip1).1)) ∧
        (1 + 2 * d ≤ hv → hv < 1 + 5 * d →
          let q := hv - 1 - 2 * d
          (getSpIv spReqs (q / 3)).1 = (getSpIv spReqs (q / 3)).2 ∧
          6 + q % 3 ≤ (getSpIv spReqs (q / 3)).1 ∧
          (getSpIv spReqs (q / 3)).1 ≤ 8) := by
    intro xs
    induction xs with
    | nil => intros _ _ h; cases h
    | cons x rest ih =>
        intro hg hv hmem
        unfold localSpokeSound.go at hg
        rcases List.mem_cons.mp hmem with rfl | hrest
        · let okTerm : Bool :=
            if Nat.beq hv 0 then true
            else if Nat.ble 1 hv && Nat.ble hv d then
              let (lo, hi) := getSpIv spReqs (hv - 1)
              Nat.beq lo hi && Nat.ble hi 8
            else if Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d) then
              let i := hv - 1 - d
              let ip1 := if Nat.beq (i + 1) d then 0 else i + 1
              let (loI, hiI) := getSpIv spReqs i
              let (loN, hiN) := getSpIv spReqs ip1
              (Nat.beq loI hiI || Nat.ble 8 loI) &&
              ((Nat.beq loN 5 && Nat.beq hiN 5) || Nat.ble 6 loN)
            else if Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d) then
              let (i, r) := divMod3 (hv - 1 - 2 * d)
              let (loI, hiI) := getSpIv spReqs i
              Nat.beq loI hiI && Nat.ble (6 + r) loI && Nat.ble loI 8
            else false
          change (if okTerm then localSpokeSound.go d spReqs rest else false) = true at hg
          have hok : okTerm = true := by
            cases hb : okTerm
            · rw [hb] at hg; cases hg
            · rfl
          dsimp only [okTerm] at hok
          by_cases h0 : hv = 0
          · subst h0; exact ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
          · simp only [nat_beq_false h0, Bool.false_eq_true, ite_false] at hok
            by_cases h1 : 1 ≤ hv ∧ hv ≤ d
            · have hb1 : (Nat.ble 1 hv && Nat.ble hv d) = true := by simp [Nat.ble_eq.mpr h1.1, Nat.ble_eq.mpr h1.2]
              rw [hb1] at hok; simp only [ite_true] at hok
              rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
              exact ⟨by omega, fun _ _ => hok, fun ha _ => by omega, fun ha _ => by omega⟩
            · have hb1F : (Nat.ble 1 hv && Nat.ble hv d) = false := by
                apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc; exact h1 hc
              rw [hb1F] at hok; simp only [Bool.false_eq_true, ite_false] at hok
              by_cases h2 : 1 + d ≤ hv ∧ hv < 1 + 2 * d
              · have hb2 : (Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d)) = true := by
                  simp [Nat.ble_eq.mpr h2.1, Nat.blt_eq.mpr h2.2]
                rw [hb2] at hok; simp only [ite_true] at hok
                have hip1 : (if Nat.beq ((hv - 1 - d) + 1) d then 0 else (hv - 1 - d) + 1) = ((hv - 1 - d) + 1) % d := by
                  by_cases hid : (hv - 1 - d) + 1 = d
                  · rw [hid]; simp
                  · simp [nat_beq_false hid, Nat.mod_eq_of_lt (show (hv - 1 - d) + 1 < d by omega)]
                rw [hip1] at hok
                dsimp only at hok ⊢
                rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true,
                    Nat.beq_eq, Nat.ble_eq, Nat.beq_eq, Nat.beq_eq, Nat.ble_eq] at hok
                exact ⟨by omega, fun ha hb => absurd ⟨ha, hb⟩ h1, fun _ _ => hok, fun ha _ => by omega⟩
              · have hb2F : (Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d)) = false := by
                  apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc; exact h2 hc
                rw [hb2F] at hok; simp only [Bool.false_eq_true, ite_false] at hok
                by_cases h3 : 1 + 2 * d ≤ hv ∧ hv < 1 + 5 * d
                · have hb3 : (Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d)) = true := by
                    simp [Nat.ble_eq.mpr h3.1, Nat.blt_eq.mpr h3.2]
                  rw [hb3, divMod3_spec] at hok; simp only [ite_true] at hok
                  dsimp only at hok ⊢
                  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq] at hok
                  exact ⟨h3.2, fun ha hb => absurd ⟨ha, hb⟩ h1, fun ha hb => absurd ⟨ha, hb⟩ h2,
                         fun _ _ => ⟨hok.1.1, hok.1.2, hok.2⟩⟩
                · have hb3F : (Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d)) = false := by
                    apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc; exact h3 hc
                  rw [hb3F] at hok; cases hok
        · apply ih _ hv hrest
          let okTerm : Bool :=
            if Nat.beq x 0 then true
            else if Nat.ble 1 x && Nat.ble x d then
              let (lo, hi) := getSpIv spReqs (x - 1)
              Nat.beq lo hi && Nat.ble hi 8
            else if Nat.ble (1 + d) x && Nat.blt x (1 + 2 * d) then
              let i := x - 1 - d
              let ip1 := if Nat.beq (i + 1) d then 0 else i + 1
              let (loI, hiI) := getSpIv spReqs i
              let (loN, hiN) := getSpIv spReqs ip1
              (Nat.beq loI hiI || Nat.ble 8 loI) &&
              ((Nat.beq loN 5 && Nat.beq hiN 5) || Nat.ble 6 loN)
            else if Nat.ble (1 + 2 * d) x && Nat.blt x (1 + 5 * d) then
              let (i, r) := divMod3 (x - 1 - 2 * d)
              let (loI, hiI) := getSpIv spReqs i
              Nat.beq loI hiI && Nat.ble (6 + r) loI && Nat.ble loI 8
            else false
          change (if okTerm then localSpokeSound.go d spReqs rest else false) = true at hg
          cases hb : okTerm
          · rw [hb] at hg; cases hg
          · rw [hb] at hg; exact hg
  exact hgo phi hloc.2

/-- Key Pinch-Step Lemma across `sLink` and `link`:
At the end of ANY sector `sec < d` (`hatPos _ sec`), stepping to `(hatPos _ sec + 1) % M` lands on
`zPrefixLen _ secNext` (`secNext = (sec + 1) % d`).
`isPinchPure` holds at `zPrefixLen link secNext` IFF `link[secNext] = 5` AND hat `1 + d + secNext` is a pinch hat in `(phi, deg)`.
By `localSpokeSound`, whenever `1 + d + secNext ∈ phi`, `sLink[secNext] = 5 ↔ link[secNext] = 5`!
Therefore:
1. `isPinchPure` at `(hatPos link sec + 1) % Ml` equals `isPinchPure` at `(hatPos sLink sec + 1) % Ms`!
2. Whenever it IS `true`, BOTH `sLink[secNext] = 5` and `link[secNext] = 5`, so `zPrefixLen _ secNext = hatPos _ secNext` (another hat position!)! -/
private theorem isPinch_at_sector_start {d m : Nat} (_hd5 : 5 ≤ d)
    {sLink link phi deg : List Nat} {spReqs : List CondIv} {α : Nat → Nat}
    (hlen : link.length = d)
    (hl59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hpm : phi.length = m) (hdm : deg.length = m)
    (hloc : localSpokeSound d phi spReqs = true)
    (hevalSp : evalCondIv (valAt d link α) spReqs = true)
    ( hsDef : sLink = mkSampleLink d spReqs )
    {j : Nat} (hj : j < d) :
    let Zs := buildZPure d sLink
    let Zl := buildZPure d link
    isPinchPure d Zl phi deg m (zPrefixLen link j) =
      isPinchPure d Zs phi deg m (zPrefixLen sLink j) ∧
    (isPinchPure d Zs phi deg m (zPrefixLen sLink j) = true →
      sLink.getD j 0 = 5 ∧ link.getD j 0 = 5 ∧
      zPrefixLen sLink j = hatPos sLink j ∧
      zPrefixLen link j = hatPos link j) := by
  obtain ⟨hvSp, hmemLoc⟩ := localSpokeSound_mem hloc
  obtain ⟨hsLen, hsGet, hs59⟩ := mkSampleLink_spec d spReqs hvSp
  rw [← hsDef] at hsLen hsGet hs59
  dsimp only
  let Zs := buildZPure d sLink
  let Zl := buildZPure d link
  have hZsJ := sector_start_getD hs59 hj
  have hZlJ := sector_start_getD hl59 hj
  -- Helper: `isPinchPure d Z phi deg m u = true ↔ Z.getD u 999999 ∈ collectPinchHats d phi deg`
  have hiff : ∀ (Z : List Nat) (u : Nat),
      isPinchPure d Z phi deg m u = true ↔
        (1 + d ≤ Z.getD u 999999 ∧ Z.getD u 999999 < 1 + 2 * d ∧
         ∃ a < phi.length, phi.getD a 999999 = Z.getD u 999999 ∧ deg.getD a 0 = 5) := by
    intro Z u
    rw [← memNat_collectPinchHats_eq_isPinchPure hpm hdm u, getNatD_eq_getD, memNat_eq_decide,
        decide_eq_true_eq, mem_collectPinchHats d phi deg (by omega)]
  -- Note: if `L ≠ 5`, `sector_start_getD` gives `1 + 2 * d + 3 * j ≥ 1 + 2 * d`, so `isPinchPure` is FALSE!
  have hDeg5OfPinch : ∀ (Z L : List Nat),
      (∀ u < d, 5 ≤ L.getD u 0 ∧ L.getD u 0 ≤ 9) →
      Z = buildZPure d L →
      isPinchPure d Z phi deg m (zPrefixLen L j) = true →
      L.getD j 0 = 5 ∧ (1 + d + j) ∈ phi := by
    intro Z L hL59 hZ hp
    subst hZ
    obtain ⟨hlo, hhi, a, ha, hpa, _⟩ := (hiff (buildZPure d L) (zPrefixLen L j)).mp hp
    rw [sector_start_getD hL59 hj] at hlo hhi hpa
    by_cases h5 : L.getD j 0 = 5
    · simp only [h5, ite_true] at hpa
      have hmemP : 1 + d + j ∈ phi := by
        rw [← hpa, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
        exact List.getElem_mem ha
      exact ⟨h5, hmemP⟩
    · simp only [h5, ite_false] at hhi; omega
  -- Whenever `1 + d + j ∈ phi`,Wait: does `1 + d + j ∈ phi` force `sLink[j] = 5 ↔ link[j] = 5`?
  -- CHECK `localSpokeSound` section 5 of `DampedB2Core.lean`!!
  -- WAIT A SECOND! Look at `localSpokeSound` for `1 + d ≤ hv < 1 + 2 * d`:
  -- `hv = 1 + d + i`: it checks `loI == hiI || 8 <= loI` on `i`, AND `(loN == 5 && hiN == 5) || 6 <= loN` on `ip1 = (i + 1) % d`!
  -- Wait: for `hv = 1 + d + j` itself (`i = j`!), `localSpokeSound` checks `lo_j == hi_j || 8 <= lo_j`!!
  -- If `lo_j == hi_j`, then `sLink[j] = lo_j = hi_j = link[j]`!
  -- If `8 <= lo_j`, then `8 <= sLink[j]` AND `8 <= link[j]`, so BOTH `sLink[j] ≠ 5` AND `link[j] ≠ 5`!!
  -- EITHER WAY (`lo_j = hi_j` OR `8 ≤ lo_j`), `sLink[j] = 5 ↔ link[j] = 5`!!
  -- OH!! WHAT A SAVE!! Let's verify that!!
  -- Suppose `1 + d + j ∈ phi`:
  -- By `hmemLoc (1 + d + j)`: `i = (1 + d + j) - 1 - d = j`!
  -- So `(getSpIv spReqs j).1 = (getSpIv spReqs j).2 ∨ 8 ≤ (getSpIv spReqs j).1`!
  -- And `sLink[j] = (getSpIv spReqs j).1`, while `(getSpIv spReqs j).1 ≤ link[j] ≤ (getSpIv spReqs j).2`!
  -- - Case 1 (`lo_j = hi_j`): `link[j] = lo_j = sLink[j]`, so `sLink[j] = 5 ↔ link[j] = 5`!
  -- - Case 2 (`8 ≤ lo_j`): `8 ≤ sLink[j]` (so `sLink[j] ≠ 5`) AND `8 ≤ lo_j ≤ link[j]` (so `link[j] ≠ 5`), so `sLink[j] = 5 ↔ link[j] = 5` (both false)!
  have h5Equiv : 1 + d + j ∈ phi → (sLink.getD j 0 = 5 ↔ link.getD j 0 = 5) := by
    intro hmem
    have hlj := link_in_getSpIv hlen hl59 hvSp hevalSp hj
    have hsj := hsGet j hj
    have hlocJ := (hmemLoc (1 + d + j) hmem).2.2.1 (by omega) (by omega)
    dsimp only at hlocJ
    rw [show 1 + d + j - 1 - d = j by omega] at hlocJ
    rcases hlocJ.1 with heqIv | h8Iv
    · omega
    · omega
  have hPinchIff : isPinchPure d Zl phi deg m (zPrefixLen link j) = true ↔
      isPinchPure d Zs phi deg m (zPrefixLen sLink j) = true := by
    constructor
    · intro hpl
      obtain ⟨hl5, hmem⟩ := hDeg5OfPinch Zl link hl59 rfl hpl
      have hs5 : sLink.getD j 0 = 5 := (h5Equiv hmem).mpr hl5
      obtain ⟨_, _, a, ha, hpa, hga⟩ := (hiff Zl (zPrefixLen link j)).mp hpl
      dsimp only [Zl] at hpa; rw [hZlJ] at hpa; simp only [hl5, ite_true] at hpa
      apply (hiff Zs (zPrefixLen sLink j)).mpr
      dsimp only [Zs]; rw [hZsJ]; simp only [hs5, ite_true]
      exact ⟨by omega, by omega, a, ha, hpa, hga⟩
    · intro hps
      obtain ⟨hs5, hmem⟩ := hDeg5OfPinch Zs sLink hs59 rfl hps
      have hl5 : link.getD j 0 = 5 := (h5Equiv hmem).mp hs5
      obtain ⟨_, _, a, ha, hpa, hga⟩ := (hiff Zs (zPrefixLen sLink j)).mp hps
      dsimp only [Zs] at hpa; rw [hZsJ] at hpa; simp only [hs5, ite_true] at hpa
      apply (hiff Zl (zPrefixLen link j)).mpr
      dsimp only [Zl]; rw [hZlJ]; simp only [hl5, ite_true]
      exact ⟨by omega, by omega, a, ha, hpa, hga⟩
  refine ⟨Bool.eq_iff_iff.mpr hPinchIff, ?_⟩
  intro hps
  obtain ⟨hs5, hmem⟩ := hDeg5OfPinch Zs sLink hs59 rfl hps
  have hl5 : link.getD j 0 = 5 := (h5Equiv hmem).mp hs5
  refine ⟨hs5, hl5, ?_, ?_⟩
  · unfold hatPos; rw [hs5]; simp
  · unfold hatPos; rw [hl5]; simp

private theorem zPrefixLen_ge_k {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9) :
    ∀ k ≤ d, k ≤ zPrefixLen link k
  | 0, _ => Nat.zero_le 0
  | k + 1, hk => by
      have ih := zPrefixLen_ge_k h59 k (by omega)
      have hz : zPrefixLen link (k + 1) = zPrefixLen link k + (link.getD k 5 - 4) := rfl
      have hL := h59 k (by omega)
      have heq5 : link.getD k 5 = link.getD k 0 := by
        cases hc : link[k]? <;> simp [List.getD, hc] at hL ⊢
      rw [hz, heq5]; omega

theorem walkRight_from_hatPos_eq {d m : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    {sLink link phi deg : List Nat} {spReqs : List CondIv} {α : Nat → Nat}
    (hlen : link.length = d)
    (hl59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hpm : phi.length = m) (hdm : deg.length = m)
    (hloc : localSpokeSound d phi spReqs = true)
    (hevalSp : evalCondIv (valAt d link α) spReqs = true)
    (hsDef : sLink = mkSampleLink d spReqs)
    (hphLt : (collectPinchHats d phi deg).length < (buildZPure d sLink).length)
    {sec : Nat} (hsec : sec < d) :
    let Zs := buildZPure d sLink
    let Zl := buildZPure d link
    let Ms := Zs.length
    let Ml := Zl.length
    fCode d sLink link (2000 + walkRightPure Ms (isPinchPure d Zs phi deg m) Ms (hatPos sLink sec)) =
      2000 + walkRightPure Ml (isPinchPure d Zl phi deg m) Ml (hatPos link sec) := by
  obtain ⟨hvSp, _⟩ := localSpokeSound_mem hloc
  obtain ⟨hsLen, hsGet, hs59⟩ := mkSampleLink_spec d spReqs hvSp
  rw [← hsDef] at hsLen hsGet hs59
  dsimp only
  let Zs := buildZPure d sLink
  let Zl := buildZPure d link
  let Ms := Zs.length
  let Ml := Zl.length
  have hdMs : d ≤ Ms := by dsimp [Ms, Zs]; rw [buildZPure_length_eq hs59]; exact zPrefixLen_ge_k hs59 d (Nat.le_refl d)
  have hdMl : d ≤ Ml := by dsimp [Ml, Zl]; rw [buildZPure_length_eq hl59]; exact zPrefixLen_ge_k hl59 d (Nat.le_refl d)
  -- Step 1: There exists a sector `s0 < d` such that `isPinchPure d Zs phi deg m (zPrefixLen sLink s0) = false`!
  have hexNonPinchSec : ∃ s0 < d, isPinchPure d Zs phi deg m (zPrefixLen sLink s0) = false := by
    apply Classical.byContradiction
    intro hAll
    -- If all `s < d` have `isPinchPure = true`, then for all `s < d`, `sLink[s] = 5`!
    have hall5 : ∀ s < d, sLink.getD s 0 = 5 := by
      intro s hs
      have hpTrue : isPinchPure d Zs phi deg m (zPrefixLen sLink s) = true := by
        cases hb : isPinchPure d Zs phi deg m (zPrefixLen sLink s)
        · exfalso; exact hAll ⟨s, hs, hb⟩
        · rfl
      exact ((isPinch_at_sector_start hd5 hlen hl59 hpm hdm hloc hevalSp hsDef hs).2 hpTrue).1
    -- Then `Ms = d`? Even simpler: we ALREADY proved `pinchHats_lt_implies_nonPinch`!
    -- Wait: by `pinchHats_lt_implies_nonPinch`, there exists `w < Ms` with `isPinchPure d Zs phi deg m w = false`!
    -- And since `hall5` says `sLink[s] = 5` for all `s < d`, `zPrefixLen sLink d = d` AND `zPrefixLen sLink w = w` for all `w < d`!
    have hzId : ∀ k ≤ d, zPrefixLen sLink k = k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k' ih =>
          intro hk
          have hz : zPrefixLen sLink (k' + 1) = zPrefixLen sLink k' + (sLink.getD k' 5 - 4) := rfl
          have hk5 := hall5 k' (by omega)
          have heq5 : sLink.getD k' 5 = sLink.getD k' 0 := by
            have hL := hs59 k' (by omega)
            cases hc : sLink[k']? <;> simp [List.getD, hc] at hL ⊢
          rw [hz, ih (by omega), heq5, hk5]
    have hMsEqD : (buildZPure d sLink).length = d := by rw [buildZPure_length_eq hs59, hzId d (Nat.le_refl d)]
    obtain ⟨w, hwLt, hwF⟩ := pinchHats_lt_implies_nonPinch hpm hdm (buildZPure_nodup hd5 hd14 hs59) hphLt
    have hwD : w < d := by omega
    rw [← hzId w (by omega)] at hwF
    exact hAll ⟨w, hwD, hwF⟩
  obtain ⟨s0, hs0Lt, hs0F⟩ := hexNonPinchSec
  -- Step 2: By induction on `rem` (number of steps until `(sec + 1) % d` hits `s0`), prove that for ANY `fs ≥ rem + 1` and `fl ≥ rem + 1`,
  -- BOTH walks stop at `hatPos _ secEnd` for the SAME `secEnd < d`!
  have hwalkSync : ∀ (rem : Nat) {cur : Nat}, cur < d →
      (∃ step ≤ rem, (cur + 1 + step) % d = s0) →
      ∃ secEnd < d,
        ∀ fs fl, rem + 1 ≤ fs → rem + 1 ≤ fl →
          walkRightPure Ms (isPinchPure d Zs phi deg m) fs (hatPos sLink cur) = hatPos sLink secEnd ∧
          walkRightPure Ml (isPinchPure d Zl phi deg m) fl (hatPos link cur) = hatPos link secEnd := by
    intro rem
    induction rem with
    | zero =>
        intro cur hcur ⟨step, hstep0, hmod0⟩
        have hst0 : step = 0 := by omega
        rw [hst0, Nat.add_zero] at hmod0
        -- Next sector `(cur + 1) % d` IS `s0`, where `isPinchPure = false`!
        refine ⟨cur, hcur, fun fs fl hfs hfl => ?_⟩
        rcases fs with _ | fs'
        · omega
        · rcases fl with _ | fl'
          · omega
          · unfold walkRightPure
            dsimp only
            rw [hatPos_next_eq_sector_start hd5 hs59 hcur,
                hatPos_next_eq_sector_start hd5 hl59 hcur,
                hmod0]
            have hpEq := (isPinch_at_sector_start hd5 hlen hl59 hpm hdm hloc hevalSp hsDef hs0Lt).1
            rw [hpEq, hs0F]
            simp
    | succ rem' ih =>
        intro cur hcur ⟨step, hstepLe, hmodS⟩
        let nxt := (cur + 1) % d
        have hnxtLt : nxt < d := Nat.mod_lt _ (by omega)
        have hPinchNxt := isPinch_at_sector_start hd5 hlen hl59 hpm hdm hloc hevalSp hsDef hnxtLt
        by_cases hps : isPinchPure d Zs phi deg m (zPrefixLen sLink nxt) = true
        · have hpl : isPinchPure d Zl phi deg m (zPrefixLen link nxt) = true := hPinchNxt.1.trans hps
          obtain ⟨_, _, hzHatS, hzHatL⟩ := hPinchNxt.2 hps
          -- Notice `step` CANNOT be `0`, otherwise `nxt = s0`, contradicting `hs0F`!
          have hstepPos : 1 ≤ step := by
            by_cases h0 : step = 0
            · rw [h0, Nat.add_zero] at hmodS
              dsimp [nxt] at hps; rw [hmodS, hs0F] at hps; cases hps
            · omega
          have hmodNext : (nxt + 1 + (step - 1)) % d = s0 := by
            dsimp [nxt]
            rw [show (cur + 1) % d + 1 + (step - 1) = (cur + 1) % d + step by omega,
                Nat.mod_add_mod, show cur + 1 + step = cur + 1 + step by rfl]
            exact hmodS
          obtain ⟨secEnd, hsecEndLt, hih⟩ := ih hnxtLt ⟨step - 1, by omega, hmodNext⟩
          refine ⟨secEnd, hsecEndLt, fun fs fl hfs hfl => ?_⟩
          rcases fs with _ | fs'
          · omega
          · rcases fl with _ | fl'
            · omega
            · unfold walkRightPure
              dsimp only
              rw [hatPos_next_eq_sector_start hd5 hs59 hcur,
                  hatPos_next_eq_sector_start hd5 hl59 hcur]
              change (if isPinchPure d Zs phi deg m (zPrefixLen sLink nxt) = true then
                        walkRightPure Ms (isPinchPure d Zs phi deg m) fs' (zPrefixLen sLink nxt)
                      else hatPos sLink cur) = hatPos sLink secEnd ∧
                     (if isPinchPure d Zl phi deg m (zPrefixLen link nxt) = true then
                        walkRightPure Ml (isPinchPure d Zl phi deg m) fl' (zPrefixLen link nxt)
                      else hatPos link cur) = hatPos link secEnd
              rw [hps, hpl]; simp only [ite_true]
              rw [hzHatS, hzHatL]
              exact hih fs' fl' (by omega) (by omega)
        · have hpsF : isPinchPure d Zs phi deg m (zPrefixLen sLink nxt) = false := Bool.eq_false_iff.mpr hps
          have hplF : isPinchPure d Zl phi deg m (zPrefixLen link nxt) = false := hPinchNxt.1.trans hpsF
          refine ⟨cur, hcur, fun fs fl hfs hfl => ?_⟩
          rcases fs with _ | fs'
          · omega
          · rcases fl with _ | fl'
            · omega
            · unfold walkRightPure
              dsimp only
              rw [hatPos_next_eq_sector_start hd5 hs59 hcur,
                  hatPos_next_eq_sector_start hd5 hl59 hcur]
              change (if isPinchPure d Zs phi deg m (zPrefixLen sLink nxt) = true then _ else hatPos sLink cur) = hatPos sLink cur ∧
                     (if isPinchPure d Zl phi deg m (zPrefixLen link nxt) = true then _ else hatPos link cur) = hatPos link cur
              rw [hpsF, hplF]; simp
  -- Every `sec < d` reaches `s0` from `(sec + 1) % d` in `step ≤ d - 1` steps!
  have hexStep : ∃ step ≤ d - 1, (sec + 1 + step) % d = s0 := by
    let c1 := (sec + 1) % d
    have hc1 : c1 < d := Nat.mod_lt _ (by omega)
    by_cases hle : c1 ≤ s0
    · refine ⟨s0 - c1, by omega, ?_⟩
      have : (sec + 1 + (s0 - c1)) % d = (c1 + (s0 - c1)) % d := by
        dsimp [c1]; rw [Nat.mod_add_mod]
      rw [this, show c1 + (s0 - c1) = s0 by omega, Nat.mod_eq_of_lt hs0Lt]
    · refine ⟨d + s0 - c1, by omega, ?_⟩
      have : (sec + 1 + (d + s0 - c1)) % d = (c1 + (d + s0 - c1)) % d := by
        dsimp [c1]; rw [Nat.mod_add_mod]
      rw [this, show c1 + (d + s0 - c1) = s0 + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs0Lt]
  obtain ⟨secEnd, hsecEndLt, hEnd⟩ := hwalkSync (d - 1) hsec hexStep
  obtain ⟨hws, hwl⟩ := hEnd Ms Ml (by omega) (by omega)
  rw [hws, hwl]
  have hf0 := fCode_walk (link := link) hs59 hsecEndLt (fe := 0) (Nat.zero_le _)
  simp only [Nat.sub_zero] at hf0
  exact hf0

private theorem zLength_ge_d_add_one {d : Nat} {link : List Nat}
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {i : Nat} (hi : i < d) (h6 : 6 ≤ link.getD i 0) :
    d + 1 ≤ (buildZPure d link).length := by
  rw [buildZPure_length_eq h59]
  have h1 : i + 1 ≤ zPrefixLen link (i + 1) - 1 := by
    have h0 : i ≤ zPrefixLen link i := zPrefixLen_ge_k h59 i (by omega)
    have hz : zPrefixLen link (i + 1) = zPrefixLen link i + (link.getD i 5 - 4) := rfl
    have hL := h59 i hi
    have heq5 : link.getD i 5 = link.getD i 0 := by
      cases hc : link[i]? <;> simp [List.getD, hc] at hL ⊢
    rw [hz, heq5]; omega
  have hrem : ∀ (r k : Nat), k + r = d → zPrefixLen link k + r ≤ zPrefixLen link d := by
    intro r
    induction r with
    | zero => intro k hk; rw [Nat.add_zero] at hk ⊢; subst hk; exact Nat.le_refl _
    | succ r' ih =>
        intro k hk
        have hs := ih (k + 1) (by omega)
        have hz : zPrefixLen link (k + 1) = zPrefixLen link k + (link.getD k 5 - 4) := rfl
        have hL := h59 k (by omega)
        have heq5 : link.getD k 5 = link.getD k 0 := by
          cases hc : link[k]? <;> simp [List.getD, hc] at hL ⊢
        rw [hz, heq5] at hs; omega
  have h2 := hrem (d - (i + 1)) (i + 1) (by omega)
  omega

private theorem isPinch_at_hatPos_eq {d m : Nat}
    {sLink link phi deg : List Nat}
    (hs59 : ∀ u < d, 5 ≤ sLink.getD u 0 ∧ sLink.getD u 0 ≤ 9)
    (hl59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hpm : phi.length = m) (hdm : deg.length = m)
    {i : Nat} (hi : i < d) :
    isPinchPure d (buildZPure d link) phi deg m (hatPos link i) =
      isPinchPure d (buildZPure d sLink) phi deg m (hatPos sLink i) := by
  rw [← memNat_collectPinchHats_eq_isPinchPure hpm hdm (hatPos link i),
      ← memNat_collectPinchHats_eq_isPinchPure hpm hdm (hatPos sLink i),
      getNatD_eq_getD, getNatD_eq_getD, hatPos_getD hl59 hi, hatPos_getD hs59 hi]

/-- Helper: 1-step reduction when `(u_s + 1) % Ms = hatPos sLink i` and `(u_l + 1) % Ml = hatPos link i`,
given `Ms ≥ d + 1` and `Ml ≥ d + 1` (OR `L_i = 5` in both!). -/
private theorem walkRight_step_into_hatPos_eq {d m : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    {sLink link phi deg : List Nat} {spReqs : List CondIv} {α : Nat → Nat}
    (hlen : link.length = d)
    (hl59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hpm : phi.length = m) (hdm : deg.length = m)
    (hloc : localSpokeSound d phi spReqs = true)
    (hevalSp : evalCondIv (valAt d link α) spReqs = true)
    (hsDef : sLink = mkSampleLink d spReqs)
    (hphLt : (collectPinchHats d phi deg).length < (buildZPure d sLink).length)
    {i us ul : Nat} (hi : i < d)
    (husNext : (us + 1) % (buildZPure d sLink).length = hatPos sLink i)
    (hulNext : (ul + 1) % (buildZPure d link).length = hatPos link i)
    (hBase : fCode d sLink link (2000 + us) = 2000 + ul) :
    let Zs := buildZPure d sLink
    let Zl := buildZPure d link
    let Ms := Zs.length
    let Ml := Zl.length
    fCode d sLink link (2000 + walkRightPure Ms (isPinchPure d Zs phi deg m) Ms us) =
      2000 + walkRightPure Ml (isPinchPure d Zl phi deg m) Ml ul := by
  obtain ⟨hvSp, _⟩ := localSpokeSound_mem hloc
  obtain ⟨hsLen, hsGet, hs59⟩ := mkSampleLink_spec d spReqs hvSp
  rw [← hsDef] at hsLen hsGet hs59
  dsimp only
  let Zs := buildZPure d sLink
  let Zl := buildZPure d link
  let Ms := Zs.length
  let Ml := Zl.length
  have hMsPos : 0 < Ms := by dsimp [Ms, Zs]; rw [buildZPure_length_eq hs59]; exact zPrefixLen_pos hd5 hs59
  have hMlPos : 0 < Ml := by dsimp [Ml, Zl]; rw [buildZPure_length_eq hl59]; exact zPrefixLen_pos hd5 hl59
  have hpHatEq := isPinch_at_hatPos_eq (m := m) (phi := phi) (deg := deg) hs59 hl59 hpm hdm hi
  -- Unfold 1 step of `walkRightPure` on `Ms = (Ms - 1) + 1` and `Ml = (Ml - 1) + 1`:
  have h1S : walkRightPure Ms (isPinchPure d Zs phi deg m) Ms us =
      if isPinchPure d Zs phi deg m (hatPos sLink i) then
        walkRightPure Ms (isPinchPure d Zs phi deg m) (Ms - 1) (hatPos sLink i)
      else us := by
    rcases hMs : Ms with _ | ms'
    · omega
    · change (if isPinchPure d Zs phi deg m ((us + 1) % (ms' + 1)) = true then
                walkRightPure (ms' + 1) (isPinchPure d Zs phi deg m) ms' ((us + 1) % (ms' + 1))
              else us) = _
      rw [← hMs, husNext, show ms' = Ms - 1 by omega]
  have h1L : walkRightPure Ml (isPinchPure d Zl phi deg m) Ml ul =
      if isPinchPure d Zl phi deg m (hatPos link i) then
        walkRightPure Ml (isPinchPure d Zl phi deg m) (Ml - 1) (hatPos link i)
      else ul := by
    rcases hMl : Ml with _ | ml'
    · omega
    · change (if isPinchPure d Zl phi deg m ((ul + 1) % (ml' + 1)) = true then
                walkRightPure (ml' + 1) (isPinchPure d Zl phi deg m) ml' ((ul + 1) % (ml' + 1))
              else ul) = _
      rw [← hMl, hulNext, show ml' = Ml - 1 by omega]
  rw [h1S, h1L]; dsimp only [Zs, Zl] at hpHatEq ⊢; rw [hpHatEq]
  by_cases hp : isPinchPure d (buildZPure d sLink) phi deg m (hatPos sLink i) = true
  · simp only [hp, ite_true]
    -- Show `walkRightPure _ _ (M - 1) (hatPos _ i) = walkRightPure _ _ M (hatPos _ i)`!
    -- Why? Because `pinchHats_lt_implies_nonPinch` gives a non-pinch `w` in `Zs` AND in `Zl`?
    -- EVEN BETTER: we ALREADY proved `walkRight_from_hatPos_eq` for fuel `Ms` and `Ml`!
    -- Wait: if we just show `walkRightPure Ms _ (Ms - 1) (hatPos sLink i) = walkRightPure Ms _ Ms (hatPos sLink i)`
    -- AND `walkRightPure Ml _ (Ml - 1) (hatPos link i) = walkRightPure Ml _ Ml (hatPos link i)`, we're DONE by `walkRight_from_hatPos_eq`!!
    -- Let's check why `Ms - 1` and `Ml - 1` equal fuel `Ms` and `Ml` at `hatPos _ i`:
    -- Notice: `(u' + 1) % M = hatPos _ i` has `isPinch = true` (`hp` and `hpHatEq.trans hp`)!
    -- Look at `walkRightPure_pinch_step`:
    -- `walkRightPure M isPinch M u' = walkRightPure M isPinch M ((u' + 1) % M)`!
    -- AND by definition of 1 step from `u' = (hatPos _ i + M - 1) % M`:
    -- `walkRightPure M isPinch M u' = walkRightPure M isPinch (M - 1) (hatPos _ i)`!!
    -- WAIT A SECOND!! READ THAT AGAIN!!
    -- Let `u'_s := (hatPos sLink i + Ms - 1) % Ms`!
    -- `(u'_s + 1) % Ms = hatPos sLink i`!
    -- Since `isPinchPure ... (hatPos sLink i) = true`, 1 step of `walkRightPure` from `u'_s` with fuel `Ms` gives `walkRightPure Ms _ (Ms - 1) (hatPos sLink i)`!
    -- AND `walkRightPure_pinch_step` says `walkRightPure Ms _ Ms u'_s = walkRightPure Ms _ Ms (hatPos sLink i)` whenever `∃ w < Ms, isPinch w = false`!!
    -- Do BOTH `Zs` and `Zl` have a non-pinch position `w`?!
    -- YES!! In `walkRight_from_hatPos_eq`, we proved `∃ s0 < d, isPinchPure d Zs phi deg m (zPrefixLen sLink s0) = false`!
    -- AND by `isPinch_at_sector_start`, `isPinchPure d Zl phi deg m (zPrefixLen link s0) = isPinchPure d Zs phi deg m (zPrefixLen sLink s0) = false`!!
    -- AND `zPrefixLen _ s0 ≤ hatPos _ s0 < M` in BOTH `Zs` and `Zl`!!
    -- GENIUS!! ZERO CASE SPLITTING ON `L_i = 5` vs `L_i ≥ 6` NEEDED AT ALL!!
    have hexNonPinchS : ∃ w < Ms, isPinchPure d Zs phi deg m w = false :=
      pinchHats_lt_implies_nonPinch hpm hdm (buildZPure_nodup hd5 hd14 hs59) hphLt
    have hexNonPinchL : ∃ w < Ml, isPinchPure d Zl phi deg m w = false := by
      -- Either `sLink` has all `5`s (so `w < d` is a sector start!) or some `sLink[k] ≥ 6` (so `link[k] ≥ 6`, giving a fan `≥ 1 + 2 * d` in `Zl` which is NEVER a pinch hat!!):
      by_cases hall5 : ∀ k < d, sLink.getD k 0 = 5
      · have hzId : ∀ k ≤ d, zPrefixLen sLink k = k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k' ih =>
              intro hk
              have hz : zPrefixLen sLink (k' + 1) = zPrefixLen sLink k' + (sLink.getD k' 5 - 4) := rfl
              have hk5 := hall5 k' (by omega)
              have heq5 : sLink.getD k' 5 = sLink.getD k' 0 := by
                have hL := hs59 k' (by omega)
                cases hc : sLink[k']? <;> simp [List.getD, hc] at hL ⊢
              rw [hz, ih (by omega), heq5, hk5]
        obtain ⟨w, hwLt, hwF⟩ := hexNonPinchS
        have hMsD : Ms = d := by dsimp [Ms, Zs]; rw [buildZPure_length_eq hs59, hzId d (Nat.le_refl d)]
        have hwD : w < d := by omega
        rw [← hzId w (by omega)] at hwF
        have hpEq := (isPinch_at_sector_start hd5 hlen hl59 hpm hdm hloc hevalSp hsDef hwD).1
        have hzLt : zPrefixLen link w < Ml :=
          Nat.lt_of_le_of_lt (by unfold hatPos; omega) (hatPos_lt_length hl59 hwD)
        exact ⟨zPrefixLen link w, hzLt, hpEq.trans hwF⟩
      · -- There is `k < d` with `sLink[k] ≠ 5`, hence `6 ≤ sLink[k] ≤ link[k]`, so `zPrefixLen link k` has `Zl[...] = 1 + 2 * d + 3 * k ≥ 1 + 2 * d`!
        have hex6 : ∃ k < d, sLink.getD k 0 ≠ 5 := by
          apply Classical.byContradiction
          intro hno; apply hall5; intro k hk
          apply Classical.byContradiction; intro hne; exact hno ⟨k, hk, hne⟩
        obtain ⟨k, hkLt, hkNe5⟩ := hex6
        have hlk := link_in_getSpIv hlen hl59 hvSp hevalSp hkLt
        have hsk := hsGet k hkLt
        have hsk59 := hs59 k hkLt
        have hlkNe5 : link.getD k 0 ≠ 5 := by omega
        have hzLt : zPrefixLen link k < Ml :=
          Nat.lt_of_le_of_lt (by unfold hatPos; omega) (hatPos_lt_length hl59 hkLt)
        refine ⟨zPrefixLen link k, hzLt, ?_⟩
        unfold isPinchPure
        dsimp only
        rw [sector_start_getD hl59 hkLt]; simp only [hlkNe5, ite_false]
        have hdecF : decide (1 + d ≤ 1 + 2 * d + 3 * k ∧ 1 + 2 * d + 3 * k < 1 + 2 * d) = false :=
          decide_eq_false (by omega)
        rw [hdecF, Bool.false_and]
    -- Now use `walkRightPure_pinch_step` at `u'_s = (hatPos sLink i + Ms - 1) % Ms` and `u'_l = (hatPos link i + Ml - 1) % Ml`!
    let u's := (hatPos sLink i + Ms - 1) % Ms
    let u'l := (hatPos link i + Ml - 1) % Ml
    have hu'sNext : (u's + 1) % Ms = hatPos sLink i := by
      have hpLt : hatPos sLink i < Ms := hatPos_lt_length hs59 hi
      dsimp [u's]
      rw [Nat.mod_add_mod]
      by_cases h0 : hatPos sLink i = 0
      · rw [h0, Nat.zero_add, show Ms - 1 + 1 = Ms by omega, Nat.mod_self]
      · rw [show hatPos sLink i + Ms - 1 + 1 = hatPos sLink i + Ms by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hpLt]
    have hu'lNext : (u'l + 1) % Ml = hatPos link i := by
      have hpLt : hatPos link i < Ml := hatPos_lt_length hl59 hi
      dsimp [u'l]
      rw [Nat.mod_add_mod]
      by_cases h0 : hatPos link i = 0
      · rw [h0, Nat.zero_add, show Ml - 1 + 1 = Ml by omega, Nat.mod_self]
      · rw [show hatPos link i + Ml - 1 + 1 = hatPos link i + Ml by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hpLt]
    have hFuelEqS : walkRightPure Ms (isPinchPure d Zs phi deg m) (Ms - 1) (hatPos sLink i) =
        walkRightPure Ms (isPinchPure d Zs phi deg m) Ms (hatPos sLink i) := by
      have hstep := walkRightPure_pinch_step hMsPos hexNonPinchS u's (Nat.mod_lt _ hMsPos)
        (by rw [hu'sNext]; exact hp)
      rw [hu'sNext] at hstep
      have hunf : walkRightPure Ms (isPinchPure d Zs phi deg m) Ms u's =
          walkRightPure Ms (isPinchPure d Zs phi deg m) (Ms - 1) (hatPos sLink i) := by
        rcases hMs : Ms with _ | ms'
        · omega
        · change (if isPinchPure d Zs phi deg m ((u's + 1) % (ms' + 1)) = true then
                    walkRightPure (ms' + 1) (isPinchPure d Zs phi deg m) ms' ((u's + 1) % (ms' + 1))
                  else u's) = _
          rw [← hMs, hu'sNext, hp, show ms' = Ms - 1 by omega]; simp
      exact hunf.symm.trans hstep
    have hpL : isPinchPure d Zl phi deg m (hatPos link i) = true := hpHatEq.trans hp
    have hFuelEqL : walkRightPure Ml (isPinchPure d Zl phi deg m) (Ml - 1) (hatPos link i) =
        walkRightPure Ml (isPinchPure d Zl phi deg m) Ml (hatPos link i) := by
      have hstep := walkRightPure_pinch_step hMlPos hexNonPinchL u'l (Nat.mod_lt _ hMlPos)
        (by rw [hu'lNext]; exact hpL)
      rw [hu'lNext] at hstep
      have hunf : walkRightPure Ml (isPinchPure d Zl phi deg m) Ml u'l =
          walkRightPure Ml (isPinchPure d Zl phi deg m) (Ml - 1) (hatPos link i) := by
        rcases hMl : Ml with _ | ml'
        · omega
        · change (if isPinchPure d Zl phi deg m ((u'l + 1) % (ml' + 1)) = true then
                    walkRightPure (ml' + 1) (isPinchPure d Zl phi deg m) ml' ((u'l + 1) % (ml' + 1))
                  else u'l) = _
          rw [← hMl, hu'lNext, hpL, show ml' = Ml - 1 by omega]; simp
      exact hunf.symm.trans hstep
    rw [hFuelEqS, hFuelEqL]
    exact walkRight_from_hatPos_eq hd5 hd14 hlen hl59 hpm hdm hloc hevalSp hsDef hphLt hi
  · have hpF : isPinchPure d (buildZPure d sLink) phi deg m (hatPos sLink i) = false :=
      Bool.eq_false_iff.mpr hp
    simp only [hpF, Bool.false_eq_true, ite_false]
    exact hBase

/-- Local `rfRowPure` Invariance across `sLink` and `link`:
Whenever `rfRowPure` succeeds on `sLink = mkSampleLink d spReqs` for `hv ∈ phi`,
1. Every entry `x` of `rfa_s` satisfies `x < 2000 + zPrefixLen sLink d ∨ 3000 ≤ x` (and `< 2000` for non-walk, non-private entries), AND
2. `rfRowPure` on `link` equals `some (rfa_s.map (fCode d sLink link))`! -/
private theorem map_eq_self_of_forall {α : Type} {f : α → α} {xs : List α}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

set_option maxHeartbeats 800000 in
theorem rfRowPure_map_fCode {d m : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    {sLink link phi deg : List Nat} {spReqs : List CondIv} {α : Nat → Nat}
    (hlen : link.length = d)
    (hl59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hpm : phi.length = m) (hdm : deg.length = m)
    (hloc : localSpokeSound d phi spReqs = true)
    (hevalSp : evalCondIv (valAt d link α) spReqs = true)
    (hsDef : sLink = mkSampleLink d spReqs)
    (hphLt : (collectPinchHats d phi deg).length < (buildZPure d sLink).length)
    {a hv g : Nat} (hmemPhi : hv ∈ phi)
    {rfa : List Nat}
    (hrf : rfRowPure d (buildZPure d sLink).length sLink (buildZPure d sLink)
             (walkRightPure (buildZPure d sLink).length (isPinchPure d (buildZPure d sLink) phi deg m)
               (buildZPure d sLink).length) a hv g = some rfa) :
    (∀ x ∈ rfa, x < 2000 + zPrefixLen sLink d ∨ 3000 ≤ x) ∧
    rfRowPure d (buildZPure d link).length link (buildZPure d link)
      (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi deg m)
        (buildZPure d link).length) a hv g =
      some (rfa.map (fCode d sLink link)) := by
  obtain ⟨hvSp, hmemLoc⟩ := localSpokeSound_mem hloc
  obtain ⟨hsLen, hsGet, hs59⟩ := mkSampleLink_spec d spReqs hvSp
  rw [← hsDef] at hsLen hsGet hs59
  let Zs := buildZPure d sLink
  let Zl := buildZPure d link
  let Ms := Zs.length
  let Ml := Zl.length
  have hMsEq : Ms = zPrefixLen sLink d := buildZPure_length_eq hs59
  have hMlEq : Ml = zPrefixLen link d := buildZPure_length_eq hl59
  have hMsPos : 0 < Ms := by rw [hMsEq]; exact zPrefixLen_pos hd5 hs59
  have hMlPos : 0 < Ml := by rw [hMlEq]; exact zPrefixLen_pos hd5 hl59
  have hlocHv := hmemLoc hv hmemPhi
  -- Helper: any walk stop `walkRightPure Ms _ Ms u` with `u < Ms` is `< Ms`!
  have hwalkLt : ∀ (fuel u : Nat), u < Ms →
      walkRightPure Ms (isPinchPure d Zs phi deg m) fuel u < Ms := by
    intro fuel
    induction fuel with
    | zero => intro u hu; exact hu
    | succ f ih =>
        intro u hu; unfold walkRightPure; dsimp only
        split
        · exact ih _ (Nat.mod_lt _ hMsPos)
        · exact hu
  unfold rfRowPure at hrf ⊢
  by_cases h0 : hv = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true] at hrf ⊢
    by_cases hdg : d = g
    · subst hdg
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hrf ⊢
      subst hrf
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have hi' := List.mem_range.mp hi; omega
      · rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        exact (fCode_lt_2000 (by omega)).symm
    · rw [beq_false_of_ne hdg] at hrf; cases hrf
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ite_false] at hrf ⊢
    by_cases h1 : 1 ≤ hv ∧ hv ≤ d
    · have hb1 : (decide (1 ≤ hv) && decide (hv ≤ d)) = true := by simp [h1.1, h1.2]
      simp only [hb1, ite_true] at hrf ⊢
      have hi : hv - 1 < d := by omega
      have hspI := hlocHv.2.1 h1.1 h1.2
      have hsI := hsGet (hv - 1) hi
      have hlI := link_in_getSpIv hlen hl59 hvSp hevalSp hi
      have hLsEqLl : link.getD (hv - 1) 0 = sLink.getD (hv - 1) 0 := by omega
      rw [hLsEqLl]
      by_cases hLg : (decide (sLink.getD (hv - 1) 0 ≤ 8) && (sLink.getD (hv - 1) 0 == g)) = true
      · simp only [hLg, ite_true, Option.some.injEq] at hrf ⊢
        subst hrf
        have hltAll : ∀ x ∈ ([0, 1 + (hv - 1 + d - 1) % d, 1 + d + (hv - 1 + d - 1) % d] ++
            (List.range (sLink.getD (hv - 1) 0 - 5)).map (fun j0 => 1 + 2 * d + 3 * (hv - 1) + j0) ++
            [1 + d + (hv - 1), 1 + (hv - 1 + 1) % d]), x < 2000 := by
          intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hx
          have h1m : (hv - 1 + d - 1) % d < d := Nat.mod_lt _ (by omega)
          have h1p : (hv - 1 + 1) % d < d := Nat.mod_lt _ (by omega)
          have hs59I := hs59 (hv - 1) hi
          rcases hx with ((rfl | rfl | rfl) | ⟨j0, hj0, rfl⟩) | (rfl | rfl) <;> omega
        refine ⟨fun x hx => Or.inl (Nat.lt_of_lt_of_le (hltAll x hx) (by omega)), ?_⟩
        exact (map_eq_self_of_forall fun x hx => fCode_lt_2000 (hltAll x hx)).symm
      · rw [Bool.eq_false_iff.mpr hLg] at hrf; cases hrf
    · have hb1F : (decide (1 ≤ hv) && decide (hv ≤ d)) = false := by
        apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact h1 hc
      simp only [hb1F, Bool.false_eq_true, ite_false] at hrf ⊢
      by_cases h2 : 1 + d ≤ hv ∧ hv < 1 + 2 * d
      · -- HAT CASE (`hv = 1 + d + i`)!
        have hb2 : (decide (1 + d ≤ hv) && decide (hv < 1 + 2 * d)) = true := by simp [h2.1, h2.2]
        simp only [hb2, ite_true] at hrf ⊢
        by_cases hg58 : 5 ≤ g ∧ g ≤ 8
        · have hgB : (decide (5 ≤ g) && decide (g ≤ 8)) = true := by simp [hg58.1, hg58.2]
          simp only [hgB, ite_true] at hrf ⊢
          let i := hv - 1 - d
          have hi : i < d := by omega
          have hhvEq : hv = 1 + d + i := by omega
          have hfiS : findIdxPure Zs hv = some (hatPos sLink i) :=
            findIdxPure_unique (buildZPure_nodup hd5 hd14 hs59) (hatPos_lt_length hs59 hi)
              (by rw [hatPos_getD hs59 hi, hhvEq])
          have hfiL : findIdxPure Zl hv = some (hatPos link i) :=
            findIdxPure_unique (buildZPure_nodup hd5 hd14 hl59) (hatPos_lt_length hl59 hi)
              (by rw [hatPos_getD hl59 hi, hhvEq])
          rw [show findIdxPure (buildZPure d sLink) hv = some (hatPos sLink i) from hfiS] at hrf
          rw [show findIdxPure (buildZPure d link) hv = some (hatPos link i) from hfiL]
          dsimp only at hrf ⊢
          let ip1 := (i + 1) % d
          have hip1 : ip1 < d := Nat.mod_lt _ (by omega)
          have hlocHat := hlocHv.2.2.1 h2.1 h2.2
          change ((getSpIv spReqs i).1 = (getSpIv spReqs i).2 ∨ 8 ≤ (getSpIv spReqs i).1) ∧
                 (((getSpIv spReqs ip1).1 = 5 ∧ (getSpIv spReqs ip1).2 = 5) ∨ 6 ≤ (getSpIv spReqs ip1).1) at hlocHat
          -- 1. Next Z entry `(hatPos _ i + 1) % M` = `zPrefixLen _ ip1`:
          have hNextZ : Zl.getD ((hatPos link i + 1) % Ml) 999999 =
              Zs.getD ((hatPos sLink i + 1) % Ms) 999999 ∧
              Zs.getD ((hatPos sLink i + 1) % Ms) 999999 < 2000 := by
            dsimp [Zs, Zl, Ms, Ml]
            rw [hatPos_next_eq_sector_start hd5 hs59 hi,
                hatPos_next_eq_sector_start hd5 hl59 hi,
                sector_start_getD hs59 hip1, sector_start_getD hl59 hip1]
            have hsN := hsGet ip1 hip1
            have hlN := link_in_getSpIv hlen hl59 hvSp hevalSp hip1
            rcases hlocHat.2 with ⟨hlo5, hhi5⟩ | hlo6
            · have hs5 : sLink.getD ip1 0 = 5 := by omega
              have hl5 : link.getD ip1 0 = 5 := by omega
              rw [hs5, hl5]; simp; omega
            · have hsNe5 : sLink.getD ip1 0 ≠ 5 := by omega
              have hlNe5 : link.getD ip1 0 ≠ 5 := by omega
              simp only [hsNe5, hlNe5, ite_false]; exact ⟨trivial, by omega⟩
          -- 2. Prev Z entry `(hatPos _ i + M - 1) % M`:
          have hPrevZ : Zl.getD ((hatPos link i + Ml - 1) % Ml) 999999 =
              Zs.getD ((hatPos sLink i + Ms - 1) % Ms) 999999 ∧
              Zs.getD ((hatPos sLink i + Ms - 1) % Ms) 999999 < 2000 := by
            dsimp [Zs, Zl, Ms, Ml]
            rw [hatPos_prev_getD hd5 hs59 hi, hatPos_prev_getD hd5 hl59 hi]
            have hsI := hsGet i hi
            have hlI := link_in_getSpIv hlen hl59 hvSp hevalSp hi
            have him1 : (i + d - 1) % d < d := Nat.mod_lt _ (by omega)
            rcases hlocHat.1 with heqIv | h8Iv
            · have heqL : link.getD i 0 = sLink.getD i 0 := by omega
              rw [heqL]; refine ⟨rfl, ?_⟩
              split
              · omega
              · split
                · omega
                · split <;> omega
            · have hsNe5 : sLink.getD i 0 ≠ 5 := by omega
              have hsNe6 : sLink.getD i 0 ≠ 6 := by omega
              have hsNe7 : sLink.getD i 0 ≠ 7 := by omega
              have hlNe5 : link.getD i 0 ≠ 5 := by omega
              have hlNe6 : link.getD i 0 ≠ 6 := by omega
              have hlNe7 : link.getD i 0 ≠ 7 := by omega
              simp only [hsNe5, hsNe6, hsNe7, hlNe5, hlNe6, hlNe7, ite_false]
              exact ⟨trivial, by omega⟩
          -- 3. Walk from `tm1 = (hatPos _ i + M - 1) % M`:
          let tm1s := (hatPos sLink i + Ms - 1) % Ms
          let tm1l := (hatPos link i + Ml - 1) % Ml
          have htm1sNext : (tm1s + 1) % Ms = hatPos sLink i := by
            have hpLt : hatPos sLink i < Ms := hatPos_lt_length hs59 hi
            dsimp [tm1s]; rw [Nat.mod_add_mod]
            by_cases h0p : hatPos sLink i = 0
            · rw [h0p, Nat.zero_add, show Ms - 1 + 1 = Ms by omega, Nat.mod_self]
            · rw [show hatPos sLink i + Ms - 1 + 1 = hatPos sLink i + Ms by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hpLt]
          have htm1lNext : (tm1l + 1) % Ml = hatPos link i := by
            have hpLt : hatPos link i < Ml := hatPos_lt_length hl59 hi
            dsimp [tm1l]; rw [Nat.mod_add_mod]
            by_cases h0p : hatPos link i = 0
            · rw [h0p, Nat.zero_add, show Ml - 1 + 1 = Ml by omega, Nat.mod_self]
            · rw [show hatPos link i + Ml - 1 + 1 = hatPos link i + Ml by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hpLt]
          have hBaseTm1 : fCode d sLink link (2000 + tm1s) = 2000 + tm1l := by
            have hsI := hsGet i hi
            have hlI := link_in_getSpIv hlen hl59 hvSp hevalSp hi
            by_cases hs5 : sLink.getD i 0 = 5
            · have hl5 : link.getD i 0 = 5 := by rcases hlocHat.1 with h | h <;> omega
              let im1 := (i + d - 1) % d
              have him1 : im1 < d := Nat.mod_lt _ (by omega)
              have him1Next : (im1 + 1) % d = i := by
                dsimp [im1]
                by_cases hi0 : i = 0
                · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega), show d - 1 + 1 = d by omega, Nat.mod_self]
                · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (show i - 1 < d by omega), show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
              have hEqIm1S : tm1s = hatPos sLink im1 := by
                have hnx := hatPos_next_eq_sector_start hd5 hs59 him1
                rw [him1Next] at hnx
                have hzEq : zPrefixLen sLink i = hatPos sLink i := by unfold hatPos; rw [hs5]; simp
                rw [hzEq] at hnx
                exact nodup_getD_inj (buildZPure_nodup hd5 hd14 hs59) (Nat.mod_lt _ hMsPos) (hatPos_lt_length hs59 him1) (by
                  -- even simpler: `(tm1s + 1) % Ms = (hatPos sLink im1 + 1) % Ms` with both `< Ms`!
                  have h1 : tm1s < Ms := Nat.mod_lt _ hMsPos
                  have h2 : hatPos sLink im1 < Ms := hatPos_lt_length hs59 him1
                  have heqMod : (tm1s + 1) % Ms = (hatPos sLink im1 + 1) % Ms := htm1sNext.trans hnx.symm
                  have hidxEq : tm1s = hatPos sLink im1 := by
                    by_cases hw1 : tm1s + 1 < Ms <;> by_cases hw2 : hatPos sLink im1 + 1 < Ms
                    · rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at heqMod; omega
                    · have : hatPos sLink im1 + 1 = Ms := by omega
                      rw [Nat.mod_eq_of_lt hw1, this, Nat.mod_self] at heqMod; omega
                    · have : tm1s + 1 = Ms := by omega
                      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hw2] at heqMod; omega
                    · omega
                  rw [hidxEq])
              have hEqIm1L : tm1l = hatPos link im1 := by
                have hnx := hatPos_next_eq_sector_start hd5 hl59 him1
                rw [him1Next] at hnx
                have hzEq : zPrefixLen link i = hatPos link i := by unfold hatPos; rw [hl5]; simp
                rw [hzEq] at hnx
                have h1 : tm1l < Ml := Nat.mod_lt _ hMlPos
                have h2 : hatPos link im1 < Ml := hatPos_lt_length hl59 him1
                have heqMod : (tm1l + 1) % Ml = (hatPos link im1 + 1) % Ml := htm1lNext.trans hnx.symm
                by_cases hw1 : tm1l + 1 < Ml <;> by_cases hw2 : hatPos link im1 + 1 < Ml
                · rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at heqMod; omega
                · have : hatPos link im1 + 1 = Ml := by omega
                  rw [Nat.mod_eq_of_lt hw1, this, Nat.mod_self] at heqMod; omega
                · have : tm1l + 1 = Ml := by omega
                  rw [this, Nat.mod_self, Nat.mod_eq_of_lt hw2] at heqMod; omega
                · omega
              rw [hEqIm1S, hEqIm1L]
              have hf0 := fCode_walk (link := link) hs59 him1 (fe := 0) (Nat.zero_le _)
              simpa using hf0
            · have hs6 : 6 ≤ sLink.getD i 0 := by have := (hs59 i hi).1; omega
              have hl6 : 6 ≤ link.getD i 0 := by omega
              have hpPosS : 1 ≤ hatPos sLink i := by unfold hatPos; omega
              have hpPosL : 1 ≤ hatPos link i := by unfold hatPos; omega
              have hpLtS : hatPos sLink i < Ms := hatPos_lt_length hs59 hi
              have hpLtL : hatPos link i < Ml := hatPos_lt_length hl59 hi
              have htm1sEq : tm1s = hatPos sLink i - 1 := by
                dsimp [tm1s]; rw [show hatPos sLink i + Ms - 1 = (hatPos sLink i - 1) + Ms by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have htm1lEq : tm1l = hatPos link i - 1 := by
                dsimp [tm1l]; rw [show hatPos link i + Ml - 1 = (hatPos link i - 1) + Ml by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [htm1sEq, htm1lEq]
              exact fCode_walk (link := link) hs59 hi (fe := 1) (by omega)
          have hWalkTm1 := walkRight_step_into_hatPos_eq hd5 hd14 hlen hl59 hpm hdm hloc hevalSp hsDef hphLt
            hi htm1sNext htm1lNext hBaseTm1
          have hWalkT := walkRight_from_hatPos_eq hd5 hd14 hlen hl59 hpm hdm hloc hevalSp hsDef hphLt hi
          by_cases hg5 : g = 5
          · subst hg5
            simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hrf ⊢
            subst hrf
            refine ⟨fun x hx => ?_, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl (Nat.lt_of_lt_of_le hNextZ.2 (by omega))
              · have : (hv - 1 - d + 1) % d < d := Nat.mod_lt _ (by omega)
                exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inl (Nat.lt_of_lt_of_le hPrevZ.2 (by omega))
              · exact Or.inl (by have h1 := hwalkLt Ms tm1s (Nat.mod_lt _ hMsPos); rw [← hMsEq]; exact Nat.add_lt_add_left h1 2000)
            · simp only [List.map_cons, List.map_nil]
              rw [fCode_lt_2000 hNextZ.2, hNextZ.1,
                  fCode_lt_2000 (show 1 + ip1 < 2000 by omega),
                  fCode_lt_2000 (show 1 + i < 2000 by omega),
                  fCode_lt_2000 hPrevZ.2, hPrevZ.1]
              dsimp only [Zs, Zl, Ms, Ml, tm1s, tm1l] at hWalkTm1 ⊢
              rw [hWalkTm1]
          · simp only [beq_false_of_ne hg5, Bool.false_eq_true, ite_false, Option.some.injEq] at hrf ⊢
            subst hrf
            refine ⟨fun x hx => ?_, ?_⟩
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hx
              rcases hx with ((rfl | rfl | rfl | rfl | rfl) | ⟨s, _, rfl⟩) | rfl
              · exact Or.inl (Nat.lt_of_lt_of_le hNextZ.2 (by omega))
              · have : (hv - 1 - d + 1) % d < d := Nat.mod_lt _ (by omega)
                exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inl (Nat.lt_of_lt_of_le hPrevZ.2 (by omega))
              · exact Or.inl (by have h1 := hwalkLt Ms tm1s (Nat.mod_lt _ hMsPos); rw [← hMsEq]; exact Nat.add_lt_add_left h1 2000)
              · exact Or.inr (by omega)
              · exact Or.inl (by have h1 := hwalkLt Ms (hatPos sLink i) (hatPos_lt_length hs59 hi); rw [← hMsEq]; exact Nat.add_lt_add_left h1 2000)
            · simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
              rw [fCode_lt_2000 hNextZ.2, hNextZ.1,
                  fCode_lt_2000 (show 1 + ip1 < 2000 by omega),
                  fCode_lt_2000 (show 1 + i < 2000 by omega),
                  fCode_lt_2000 hPrevZ.2, hPrevZ.1]
              have hprivMap : List.map (fCode d sLink link ∘ fun s => 3000 + 10 * a + s) (List.range (g - 6)) =
                  List.map (fun s => 3000 + 10 * a + s) (List.range (g - 6)) := by
                apply List.map_congr_left
                intro s _; dsimp [Function.comp]
                exact fCode_ge_3000 hd14 hs59 (by omega)
              rw [hprivMap]
              dsimp only [Zs, Zl, Ms, Ml, tm1s, tm1l] at hWalkTm1 hWalkT ⊢
              rw [hWalkTm1, hWalkT]
        · have hgBF : (decide (5 ≤ g) && decide (g ≤ 8)) = false := by
            apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact hg58 hc
          rw [hgBF] at hrf; cases hrf
      · have hb2F : (decide (1 + d ≤ hv) && decide (hv < 1 + 2 * d)) = false := by
          apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact h2 hc
        simp only [hb2F, Bool.false_eq_true, ite_false] at hrf ⊢
        by_cases h3 : 1 + 2 * d ≤ hv ∧ hv < 1 + 5 * d
        · -- FAN CASE (`hv = 1 + 2 * d + 3 * i + r`, where `localSpokeSound` forces `sLink[i] = link[i] ∈ [6 + r .. 8]`)!
          have hb3 : (decide (1 + 2 * d ≤ hv) && decide (hv < 1 + 5 * d)) = true := by simp [h3.1, h3.2]
          simp only [hb3, ite_true] at hrf ⊢
          by_cases hg58 : 5 ≤ g ∧ g ≤ 8
          · have hgB : (decide (5 ≤ g) && decide (g ≤ 8)) = true := by simp [hg58.1, hg58.2]
            simp only [hgB, ite_true] at hrf ⊢
            let q := hv - 1 - 2 * d
            let i := q / 3
            let r := q % 3
            have hi : i < d := by omega
            have hr3 : r < 3 := Nat.mod_lt _ (by decide)
            have hhvEq : hv = 1 + 2 * d + 3 * i + r := by dsimp [i, r, q]; omega
            have hlocFan := hlocHv.2.2.2 h3.1 h3.2
            change (getSpIv spReqs i).1 = (getSpIv spReqs i).2 ∧
                   6 + r ≤ (getSpIv spReqs i).1 ∧ (getSpIv spReqs i).1 ≤ 8 at hlocFan
            have hsI := hsGet i hi
            have hlI := link_in_getSpIv hlen hl59 hvSp hevalSp hi
            -- `sLink[i] = link[i]`, and `6 + r ≤ sLink[i] ≤ 8`!
            have hLEq : link.getD i 0 = sLink.getD i 0 := by omega
            have hLlo : 6 + r ≤ sLink.getD i 0 := by omega
            have hLhi : sLink.getD i 0 ≤ 8 := by omega
            have hbadS : (decide (sLink.getD i 0 ≥ 9) && (r + 1 == 2)) = false := by
              rw [decide_eq_false (show ¬ sLink.getD i 0 ≥ 9 by omega), Bool.false_and]
            have hbadL : (decide (link.getD i 0 ≥ 9) && (r + 1 == 2)) = false := by
              rw [hLEq]; exact hbadS
            rw [show (decide (sLink.getD ((hv - 1 - 2 * d) / 3) 0 ≥ 9) && (hv - 1 - 2 * d) % 3 + 1 == 2) = false from hbadS] at hrf
            rw [show (decide (link.getD ((hv - 1 - 2 * d) / 3) 0 ≥ 9) && (hv - 1 - 2 * d) % 3 + 1 == 2) = false from hbadL]
            simp only [Bool.false_eq_true, ite_false] at hrf ⊢
            -- Position of fan `(i, r)` in `Zs` and `Zl` is `zPrefixLen _ i + r`!
            let ts := zPrefixLen sLink i + r
            let tl := zPrefixLen link i + r
            have htsLt : ts < Ms := by
              have hpLt := hatPos_lt_length hs59 hi; dsimp [ts, Ms, Zs]; unfold hatPos at hpLt; omega
            have htlLt : tl < Ml := by
              have hpLt := hatPos_lt_length hl59 hi; dsimp [tl, Ml, Zl]; unfold hatPos at hpLt; omega
            have hgetFan : ∀ (L : List Nat),
                (∀ u < d, 5 ≤ L.getD u 0 ∧ L.getD u 0 ≤ 9) →
                6 + r ≤ L.getD i 0 → L.getD i 0 ≤ 8 →
                (buildZPure d L).getD (zPrefixLen L i + r) 999999 = hv := by
              intro L hL59 hlo hhi
              rw [buildZPure_getD_sector hL59 hi (by omega), hhvEq]
              have hLc : L.getD i 0 = 6 ∨ L.getD i 0 = 7 ∨ L.getD i 0 = 8 := by omega
              rcases hLc with h6 | h7 | h8
              · have hr0 : r = 0 := by omega
                rw [h6, hr0]; simp [buildZSector]
              · have hrc : r = 0 ∨ r = 1 := by omega
                rcases hrc with hr0 | hr1
                · rw [h7, hr0]; simp [buildZSector, List.range_succ]
                · rw [h7, hr1]; simp [buildZSector, List.range_succ]
              · have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                rcases hrc with hr0 | hr1 | hr2
                · rw [h8, hr0]; simp [buildZSector, List.range_succ]
                · rw [h8, hr1]; simp [buildZSector, List.range_succ]
                · rw [h8, hr2]; simp [buildZSector, List.range_succ]
            have hfiS : findIdxPure Zs hv = some ts :=
              findIdxPure_unique (buildZPure_nodup hd5 hd14 hs59) htsLt (hgetFan sLink hs59 hLlo hLhi)
            have hfiL : findIdxPure Zl hv = some tl :=
              findIdxPure_unique (buildZPure_nodup hd5 hd14 hl59) htlLt (hgetFan link hl59 (by omega) (by omega))
            rw [show findIdxPure (buildZPure d sLink) hv = some ts from hfiS] at hrf
            rw [show findIdxPure (buildZPure d link) hv = some tl from hfiL]
            dsimp only at hrf ⊢
            -- 1. Next Z entry `(t + 1) % M`: since `r ≤ L - 6`, `r + 1 < L - 4`, so `t + 1 < M` and `(t + 1) % M = zPrefixLen _ i + (r + 1)`!
            have htp1S : (ts + 1) % Ms = zPrefixLen sLink i + (r + 1) := by
              have hlt : ts + 1 < Ms := by
                have hpLt := hatPos_lt_length hs59 hi; dsimp [ts, Ms, Zs]; unfold hatPos at hpLt; omega
              rw [Nat.mod_eq_of_lt hlt]; dsimp [ts]; omega
            have htp1L : (tl + 1) % Ml = zPrefixLen link i + (r + 1) := by
              have hlt : tl + 1 < Ml := by
                have hpLt := hatPos_lt_length hl59 hi; dsimp [tl, Ml, Zl]; unfold hatPos at hpLt; omega
              rw [Nat.mod_eq_of_lt hlt]; dsimp [tl]; omega
            have hNextZ : Zl.getD ((tl + 1) % Ml) 999999 = Zs.getD ((ts + 1) % Ms) 999999 ∧
                Zs.getD ((ts + 1) % Ms) 999999 < 2000 := by
              dsimp [Zs, Zl]
              rw [htp1S, htp1L,
                  buildZPure_getD_sector hs59 hi (by omega),
                  buildZPure_getD_sector hl59 hi (by omega), hLEq]
              refine ⟨rfl, ?_⟩
              have hLc : sLink.getD i 0 = 6 ∨ sLink.getD i 0 = 7 ∨ sLink.getD i 0 = 8 := by omega
              rcases hLc with h6 | h7 | h8
              · have hr0 : r = 0 := by omega
                rw [h6, hr0]; simp [buildZSector]; omega
              · have hrc : r = 0 ∨ r = 1 := by omega
                rcases hrc with hr0 | hr1
                · rw [h7, hr0]; simp [buildZSector, List.range_succ]; omega
                · rw [h7, hr1]; simp [buildZSector, List.range_succ]; omega
              · have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                rcases hrc with hr0 | hr1 | hr2
                · rw [h8, hr0]; simp [buildZSector, List.range_succ]; omega
                · rw [h8, hr1]; simp [buildZSector, List.range_succ]; omega
                · rw [h8, hr2]; simp [buildZSector, List.range_succ]; omega
            -- 2. Prev Z entry `(t + M - 1) % M` AND walk from `(t + M - 1) % M`:
            let tm1s := (ts + Ms - 1) % Ms
            let tm1l := (tl + Ml - 1) % Ml
            have hPrevAndWalkTm1 :
                Zl.getD tm1l 999999 = Zs.getD tm1s 999999 ∧
                Zs.getD tm1s 999999 < 2000 ∧
                fCode d sLink link (2000 + walkRightPure Ms (isPinchPure d Zs phi deg m) Ms tm1s) =
                  2000 + walkRightPure Ml (isPinchPure d Zl phi deg m) Ml tm1l := by
              by_cases hr0 : r = 0
              · -- `r = 0`: `t = zPrefixLen _ i`, so `tm1 = hatPos _ ((i + d - 1) % d)`!
                let im1 := (i + d - 1) % d
                have him1 : im1 < d := Nat.mod_lt _ (by omega)
                have him1Next : (im1 + 1) % d = i := by
                  dsimp [im1]
                  by_cases hi0 : i = 0
                  · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega), show d - 1 + 1 = d by omega, Nat.mod_self]
                  · rw [show i + d - 1 = (i - 1) + d by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt (show i - 1 < d by omega), show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
                have htm1sNext : (tm1s + 1) % Ms = ts := by
                  dsimp [tm1s]; rw [Nat.mod_add_mod]
                  by_cases h0t : ts = 0
                  · rw [h0t, Nat.zero_add, show Ms - 1 + 1 = Ms by omega, Nat.mod_self]
                  · rw [show ts + Ms - 1 + 1 = ts + Ms by omega, Nat.add_mod_right, Nat.mod_eq_of_lt htsLt]
                have htm1lNext : (tm1l + 1) % Ml = tl := by
                  dsimp [tm1l]; rw [Nat.mod_add_mod]
                  by_cases h0t : tl = 0
                  · rw [h0t, Nat.zero_add, show Ml - 1 + 1 = Ml by omega, Nat.mod_self]
                  · rw [show tl + Ml - 1 + 1 = tl + Ml by omega, Nat.add_mod_right, Nat.mod_eq_of_lt htlLt]
                have hEqIm1S : tm1s = hatPos sLink im1 := by
                  have hnx := hatPos_next_eq_sector_start hd5 hs59 him1
                  rw [him1Next] at hnx
                  have hts0 : ts = zPrefixLen sLink i := by dsimp [ts]; rw [hr0, Nat.add_zero]
                  rw [← hts0] at hnx
                  have h1 : tm1s < Ms := Nat.mod_lt _ hMsPos
                  have h2 : hatPos sLink im1 < Ms := hatPos_lt_length hs59 him1
                  have heqMod : (tm1s + 1) % Ms = (hatPos sLink im1 + 1) % Ms := htm1sNext.trans hnx.symm
                  by_cases hw1 : tm1s + 1 < Ms <;> by_cases hw2 : hatPos sLink im1 + 1 < Ms
                  · rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at heqMod; omega
                  · have : hatPos sLink im1 + 1 = Ms := by omega
                    rw [Nat.mod_eq_of_lt hw1, this, Nat.mod_self] at heqMod; omega
                  · have : tm1s + 1 = Ms := by omega
                    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hw2] at heqMod; omega
                  · omega
                have hEqIm1L : tm1l = hatPos link im1 := by
                  have hnx := hatPos_next_eq_sector_start hd5 hl59 him1
                  rw [him1Next] at hnx
                  have htl0 : tl = zPrefixLen link i := by dsimp [tl]; rw [hr0, Nat.add_zero]
                  rw [← htl0] at hnx
                  have h1 : tm1l < Ml := Nat.mod_lt _ hMlPos
                  have h2 : hatPos link im1 < Ml := hatPos_lt_length hl59 him1
                  have heqMod : (tm1l + 1) % Ml = (hatPos link im1 + 1) % Ml := htm1lNext.trans hnx.symm
                  by_cases hw1 : tm1l + 1 < Ml <;> by_cases hw2 : hatPos link im1 + 1 < Ml
                  · rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at heqMod; omega
                  · have : hatPos link im1 + 1 = Ml := by omega
                    rw [Nat.mod_eq_of_lt hw1, this, Nat.mod_self] at heqMod; omega
                  · have : tm1l + 1 = Ml := by omega
                    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hw2] at heqMod; omega
                  · omega
                rw [hEqIm1S, hEqIm1L]
                refine ⟨by dsimp [Zs, Zl]; rw [hatPos_getD hl59 him1, hatPos_getD hs59 him1],
                        by dsimp [Zs]; rw [hatPos_getD hs59 him1]; omega,
                        walkRight_from_hatPos_eq hd5 hd14 hlen hl59 hpm hdm hloc hevalSp hsDef hphLt him1⟩
              · -- `r ≥ 1`: `tm1 = zPrefixLen _ i + (r - 1)`, and `(tm1 + 1) % M = t`, where `Z[t] = hv ≥ 1 + 2 * d` (`isPinchPure = false`!)!
                have htm1sEq : tm1s = zPrefixLen sLink i + (r - 1) := by
                  have hpos : 1 ≤ ts := by dsimp [ts]; omega
                  dsimp [tm1s]
                  rw [show ts + Ms - 1 = (ts - 1) + Ms by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  dsimp [ts]; omega
                have htm1lEq : tm1l = zPrefixLen link i + (r - 1) := by
                  have hpos : 1 ≤ tl := by dsimp [tl]; omega
                  dsimp [tm1l]
                  rw [show tl + Ml - 1 = (tl - 1) + Ml by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  dsimp [tl]; omega
                have htm1sNext : (tm1s + 1) % Ms = ts := by
                  rw [htm1sEq, show zPrefixLen sLink i + (r - 1) + 1 = ts by dsimp [ts]; omega, Nat.mod_eq_of_lt htsLt]
                have htm1lNext : (tm1l + 1) % Ml = tl := by
                  rw [htm1lEq, show zPrefixLen link i + (r - 1) + 1 = tl by dsimp [tl]; omega, Nat.mod_eq_of_lt htlLt]
                have hpTsF : isPinchPure d Zs phi deg m ts = false := by
                  unfold isPinchPure; dsimp only [Zs]
                  rw [hgetFan sLink hs59 hLlo hLhi, decide_eq_false (by omega), Bool.false_and]
                have hpTlF : isPinchPure d Zl phi deg m tl = false := by
                  unfold isPinchPure; dsimp only [Zl]
                  rw [hgetFan link hl59 (by omega) (by omega), decide_eq_false (by omega), Bool.false_and]
                have hw0S : walkRightPure Ms (isPinchPure d Zs phi deg m) Ms tm1s = tm1s := by
                  rcases hMs : Ms with _ | ms'
                  · omega
                  · change (if isPinchPure d Zs phi deg m ((tm1s + 1) % (ms' + 1)) = true then _ else tm1s) = tm1s
                    rw [← hMs, htm1sNext, hpTsF]; simp
                have hw0L : walkRightPure Ml (isPinchPure d Zl phi deg m) Ml tm1l = tm1l := by
                  rcases hMl : Ml with _ | ml'
                  · omega
                  · change (if isPinchPure d Zl phi deg m ((tm1l + 1) % (ml' + 1)) = true then _ else tm1l) = tm1l
                    rw [← hMl, htm1lNext, hpTlF]; simp
                have hPrevEq : Zl.getD tm1l 999999 = Zs.getD tm1s 999999 ∧ Zs.getD tm1s 999999 < 2000 := by
                  dsimp [Zs, Zl]
                  rw [htm1sEq, htm1lEq,
                      buildZPure_getD_sector hs59 hi (by omega),
                      buildZPure_getD_sector hl59 hi (by omega), hLEq]
                  refine ⟨rfl, ?_⟩
                  have hLc : sLink.getD i 0 = 7 ∨ sLink.getD i 0 = 8 := by omega
                  rcases hLc with h7 | h8
                  · have hr1 : r = 1 := by omega
                    rw [h7, hr1]; simp [buildZSector, List.range_succ]; omega
                  · have hrc : r = 1 ∨ r = 2 := by omega
                    rcases hrc with hr1 | hr2
                    · rw [h8, hr1]; simp [buildZSector, List.range_succ]; omega
                    · rw [h8, hr2]; simp [buildZSector, List.range_succ]; omega
                refine ⟨hPrevEq.1, hPrevEq.2, ?_⟩
                rw [hw0S, hw0L, htm1sEq, htm1lEq]
                let fe := sLink.getD i 0 - 5 - (r - 1)
                have hfeS : zPrefixLen sLink i + (r - 1) = hatPos sLink i - fe := by
                  dsimp [fe]; unfold hatPos; omega
                have hfeL : zPrefixLen link i + (r - 1) = hatPos link i - fe := by
                  dsimp [fe]; unfold hatPos; omega
                rw [hfeS, hfeL]
                exact fCode_walk (link := link) hs59 hi (fe := fe) (by dsimp [fe]; omega)
            -- 3. Walk from `t` itself (`ts` vs `tl`):
            have hWalkT : fCode d sLink link (2000 + walkRightPure Ms (isPinchPure d Zs phi deg m) Ms ts) =
                2000 + walkRightPure Ml (isPinchPure d Zl phi deg m) Ml tl := by
              let feT := sLink.getD i 0 - 5 - r
              have hBaseT : fCode d sLink link (2000 + ts) = 2000 + tl := by
                have hfeTS : ts = hatPos sLink i - feT := by dsimp [ts, feT]; unfold hatPos; omega
                have hfeTL : tl = hatPos link i - feT := by dsimp [tl, feT]; unfold hatPos; omega
                rw [hfeTS, hfeTL]
                exact fCode_walk (link := link) hs59 hi (fe := feT) (by dsimp [feT]; omega)
              by_cases hEnd : r + 1 = sLink.getD i 0 - 5
              · -- `(t + 1) % M = hatPos _ i`!
                have htsNextHat : (ts + 1) % Ms = hatPos sLink i := by
                  rw [htp1S]; unfold hatPos; omega
                have htlNextHat : (tl + 1) % Ml = hatPos link i := by
                  rw [htp1L]; unfold hatPos; omega
                exact walkRight_step_into_hatPos_eq hd5 hd14 hlen hl59 hpm hdm hloc hevalSp hsDef hphLt
                  hi htsNextHat htlNextHat hBaseT
              · -- `r + 1 < sLink[i] - 5`, so `Z[(t + 1) % M]` is fan `(i, r + 1) ≥ 1 + 2 * d` (`isPinchPure = false`!)!
                have hrp1Lt : r + 1 < sLink.getD i 0 - 5 := by omega
                have hNextValGe : ∀ (L : List Nat),
                    (∀ u < d, 5 ≤ L.getD u 0 ∧ L.getD u 0 ≤ 9) →
                    L.getD i 0 = sLink.getD i 0 →
                    1 + 2 * d ≤ (buildZPure d L).getD (zPrefixLen L i + (r + 1)) 999999 := by
                  intro L hL59 hLi
                  rw [buildZPure_getD_sector hL59 hi (by omega), hLi]
                  have hLc : sLink.getD i 0 = 7 ∨ sLink.getD i 0 = 8 := by omega
                  rcases hLc with h7 | h8
                  · have hr0 : r = 0 := by omega
                    rw [h7, hr0]; simp [buildZSector, List.range_succ]; omega
                  · have hrc : r = 0 ∨ r = 1 := by omega
                    rcases hrc with hr0 | hr1
                    · rw [h8, hr0]; simp [buildZSector, List.range_succ]; omega
                    · rw [h8, hr1]; simp [buildZSector, List.range_succ]; omega
                have hpNextSF : isPinchPure d Zs phi deg m ((ts + 1) % Ms) = false := by
                  rw [htp1S]; unfold isPinchPure; dsimp only [Zs]
                  have hge := hNextValGe sLink hs59 rfl
                  rw [decide_eq_false (by omega), Bool.false_and]
                have hpNextLF : isPinchPure d Zl phi deg m ((tl + 1) % Ml) = false := by
                  rw [htp1L]; unfold isPinchPure; dsimp only [Zl]
                  have hge := hNextValGe link hl59 hLEq
                  rw [decide_eq_false (by omega), Bool.false_and]
                have hw0S : walkRightPure Ms (isPinchPure d Zs phi deg m) Ms ts = ts := by
                  rcases hMs : Ms with _ | ms'
                  · omega
                  · change (if isPinchPure d Zs phi deg m ((ts + 1) % (ms' + 1)) = true then _ else ts) = ts
                    rw [← hMs, hpNextSF]; simp
                have hw0L : walkRightPure Ml (isPinchPure d Zl phi deg m) Ml tl = tl := by
                  rcases hMl : Ml with _ | ml'
                  · omega
                  · change (if isPinchPure d Zl phi deg m ((tl + 1) % (ml' + 1)) = true then _ else tl) = tl
                    rw [← hMl, hpNextLF]; simp
                rw [hw0S, hw0L]; exact hBaseT
            simp only [Option.some.injEq] at hrf ⊢
            subst hrf
            refine ⟨fun x hx => ?_, ?_⟩
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hx
              rcases hx with ((rfl | rfl | rfl | rfl) | ⟨s, _, rfl⟩) | rfl
              · exact Or.inl (Nat.lt_of_lt_of_le hNextZ.2 (by omega))
              · exact Or.inl (by omega)
              · exact Or.inl (Nat.lt_of_lt_of_le hPrevAndWalkTm1.2.1 (by omega))
              · exact Or.inl (by have h1 := hwalkLt Ms tm1s (Nat.mod_lt _ hMsPos); rw [← hMsEq]; exact Nat.add_lt_add_left h1 2000)
              · exact Or.inr (by omega)
              · exact Or.inl (by have h1 := hwalkLt Ms ts htsLt; rw [← hMsEq]; exact Nat.add_lt_add_left h1 2000)
            · simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
              rw [fCode_lt_2000 hNextZ.2, hNextZ.1,
                  fCode_lt_2000 (show 1 + i < 2000 by omega),
                  fCode_lt_2000 hPrevAndWalkTm1.2.1, hPrevAndWalkTm1.1]
              have hprivMap : List.map (fCode d sLink link ∘ fun s => 3000 + 10 * a + s) (List.range (g - 5)) =
                  List.map (fun s => 3000 + 10 * a + s) (List.range (g - 5)) := by
                apply List.map_congr_left
                intro s _; dsimp [Function.comp]
                exact fCode_ge_3000 hd14 hs59 (by omega)
              rw [hprivMap]
              dsimp only [Zs, Zl, Ms, Ml, ts, tl, tm1s, tm1l] at hPrevAndWalkTm1 hWalkT ⊢
              rw [hPrevAndWalkTm1.2.2, hWalkT]
          · have hgBF : (decide (5 ≤ g) && decide (g ≤ 8)) = false := by
              apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact hg58 hc
            rw [hgBF] at hrf; cases hrf
        · have hb3F : (decide (1 + 2 * d ≤ hv) && decide (hv < 1 + 5 * d)) = false := by
            apply Bool.eq_false_iff.mpr; intro hc; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc; exact h3 hc
          rw [hb3F] at hrf; cases hrf

theorem evalCondIv_insCondIv (v : Nat → Nat) (x : CondIv) :
    ∀ xs : List CondIv, evalCondIv v (insCondIv x xs) = (evalCondIv v [x] && evalCondIv v xs)
  | [] => by simp [insCondIv, evalCondIv]
  | y :: ys => by
      unfold insCondIv
      split
      · simp [evalCondIv]
      · simp only [evalCondIv]
        rw [evalCondIv_insCondIv v x ys]
        simp only [evalCondIv]
        by_cases hx : (x.2.1.ble (v x.1) && (v x.1).ble x.2.2) <;>
          by_cases hy : (y.2.1.ble (v y.1) && (v y.1).ble y.2.2) <;> simp [hx, hy]

theorem evalCondIv_sortCondIv (v : Nat → Nat) :
    ∀ xs : List CondIv, evalCondIv v (sortCondIv xs) = evalCondIv v xs
  | [] => rfl
  | x :: xs => by
      unfold sortCondIv
      rw [evalCondIv_insCondIv, evalCondIv_sortCondIv v xs]
      simp [evalCondIv]

theorem checkEmbListTrie_mem {d : Nat} {ct : BinTrie FastCfg} :
    ∀ {embs : List EmbWildItem}, checkEmbListTrie d ct embs = true →
      ∀ e ∈ embs, checkOneEmbTrie d ct e = true
  | [], _, _, he => by cases he
  | x :: xs, h, e, he => by
      unfold checkEmbListTrie at h
      rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp he with rfl | hmem
      · exact h.1
      · exact checkEmbListTrie_mem h.2 e hmem

theorem checkReqs_spec (d : Nat) (b2Reqs : List CondIv) :
    ∀ (phi deg : List Nat) (a : Nat),
      checkEmbAtCfg.checkReqs d b2Reqs phi deg = true →
      a < phi.length → a < deg.length →
      let hv := phi.getD a 999999
      let g := deg.getD a 0
      (1 + d ≤ hv → hv < 1 + 2 * d →
        (d + (hv - 1 - d), g, g) ∈ b2Reqs) ∧
      (1 + 2 * d ≤ hv → hv < 1 + 5 * d →
        (2 * d + (hv - 1 - 2 * d), g, g) ∈ b2Reqs)
  | [], _, _, _, ha, _ => by cases ha
  | _, [], _, _, _, hb => by cases hb
  | hv :: hvs, g :: gs, 0, h, _, _ => by
      unfold checkEmbAtCfg.checkReqs at h
      dsimp only at h
      simp only [List.getD_cons_zero]
      constructor
      · intro h1 h2
        have hb1 : (Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d)) = true := by
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact ⟨h1, h2⟩
        rw [if_pos hb1] at h
        split at h
        · rename_i hok
          rw [List.any_eq_true] at hok
          rcases hok with ⟨⟨k, lo, hi⟩, hmem, heq⟩
          rw [Bool.and_eq_true, Bool.and_eq_true] at heq
          have hk := Nat.eq_of_beq_eq_true heq.1.1
          have hlo := Nat.eq_of_beq_eq_true heq.1.2
          have hhi := Nat.eq_of_beq_eq_true heq.2
          dsimp only at hk hlo hhi; subst hk hlo hhi; exact hmem
        · cases h
      · intro h1 h2
        have hb1 : (Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d)) = false := by
          apply Bool.eq_false_iff.mpr; intro hc
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc; omega
        have hb2 : (Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d)) = true := by
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact ⟨h1, h2⟩
        rw [hb1] at h
        rw [if_neg Bool.false_ne_true, if_pos hb2] at h
        split at h
        · rename_i hok
          rw [List.any_eq_true] at hok
          rcases hok with ⟨⟨k, lo, hi⟩, hmem, heq⟩
          rw [Bool.and_eq_true, Bool.and_eq_true] at heq
          have hk := Nat.eq_of_beq_eq_true heq.1.1
          have hlo := Nat.eq_of_beq_eq_true heq.1.2
          have hhi := Nat.eq_of_beq_eq_true heq.2
          dsimp only at hk hlo hhi; subst hk hlo hhi; exact hmem
        · cases h
  | hv :: hvs, _ :: gs, a + 1, h, ha, hb => by
      unfold checkEmbAtCfg.checkReqs at h
      dsimp only at h
      have hrec : checkEmbAtCfg.checkReqs d b2Reqs hvs gs = true := by
        by_cases h1 : (Nat.ble (1 + d) hv && Nat.blt hv (1 + 2 * d)) = true
        · rw [if_pos h1] at h; split at h; exact h; cases h
        · rw [if_neg h1] at h
          by_cases h2 : (Nat.ble (1 + 2 * d) hv && Nat.blt hv (1 + 5 * d)) = true
          · rw [if_pos h2] at h; split at h; exact h; cases h
          · rw [if_neg h2] at h; exact h
      exact checkReqs_spec d b2Reqs hvs gs a hrec (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)

theorem buildRows_spec (d : Nat) (sLink Zs : List Nat) (Ms : Nat) (pinchHats : List Nat) :
    ∀ (off : Nat) (hvs gs : List Nat) (rfRows : List (List Nat)),
      checkEmbAtCfg.buildRows d sLink Zs Ms pinchHats off hvs gs = some rfRows →
      rfRows.length = hvs.length ∧ hvs.length = gs.length ∧
      ∀ i < hvs.length,
        rfRowFast d Ms sLink Zs pinchHats (off + i) (hvs.getD i 999999) (gs.getD i 0) =
          some (rfRows.getD i []) ∧
        (rfRows.getD i []).length = gs.getD i 0 ∧
        (rfRows.getD i []).Nodup
  | _, [], [], rfRows, h => by
      unfold checkEmbAtCfg.buildRows at h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl, fun _ hi => by cases hi⟩
  | _, [], _ :: _, _, h => by unfold checkEmbAtCfg.buildRows at h; cases h
  | _, _ :: _, [], _, h => by unfold checkEmbAtCfg.buildRows at h; cases h
  | off, hv :: hvs, g :: gs, rfRows, h => by
      unfold checkEmbAtCfg.buildRows at h
      cases h1 : rfRowFast d Ms sLink Zs pinchHats off hv g with
      | none => rw [h1] at h; cases h
      | some rfa =>
        cases h2 : checkEmbAtCfg.buildRows d sLink Zs Ms pinchHats (off + 1) hvs gs with
        | none => rw [h1, h2] at h; cases h
        | some rest =>
          rw [h1, h2] at h; dsimp only at h
          split at h
          · rename_i hcond
            simp only [Option.some.injEq] at h; subst h
            rw [Bool.and_eq_true] at hcond
            have hlenA : rfa.length = g := Nat.eq_of_beq_eq_true hcond.1
            have hndA : rfa.Nodup := by rw [nodupNat_eq_decide, decide_eq_true_eq] at hcond; exact hcond.2
            obtain ⟨hrlen, hglen, hrest⟩ := buildRows_spec d sLink Zs Ms pinchHats (off + 1) hvs gs rest h2
            refine ⟨by simp [hrlen], by simp [hglen], fun i hi => ?_⟩
            cases i with
            | zero =>
              simp only [Nat.add_zero, List.getD_cons_zero]
              exact ⟨h1, hlenA, hndA⟩
            | succ j =>
              simp only [List.getD_cons_succ, show off + (j + 1) = (off + 1) + j by omega]
              exact hrest j (Nat.lt_of_succ_lt_succ hi)
          · cases h

theorem buildRho_spec (deg : List Nat) (rotLists : List (List (Bool × Nat)))
    (isPos : Bool) (shs : List Nat) (rfRows : List (List Nat)) :
    ∀ (rRem base : Nat) (rhoList : List Nat),
      checkEmbAtCfg.buildRho deg rotLists isPos shs rfRows rRem base = some rhoList →
      rhoList.length = rRem ∧
      ∀ k < rRem,
        findRingFvFast isPos deg shs rotLists rfRows (base + k) = some (rhoList.getD k 999998)
  | 0, _, rhoList, h => by
      unfold checkEmbAtCfg.buildRho at h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨rfl, fun _ hk => by cases hk⟩
  | rRem + 1, base, rhoList, h => by
      unfold checkEmbAtCfg.buildRho at h
      cases h1 : findRingFvFast isPos deg shs rotLists rfRows base with
      | none => rw [h1] at h; cases h
      | some fv =>
        cases h2 : checkEmbAtCfg.buildRho deg rotLists isPos shs rfRows rRem (base + 1) with
        | none => rw [h1, h2] at h; cases h
        | some rest =>
          rw [h1, h2] at h; dsimp only at h
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨hrlen, hrest⟩ := buildRho_spec deg rotLists isPos shs rfRows rRem (base + 1) rest h2
          refine ⟨by simp [hrlen], fun k hk => ?_⟩
          cases k with
          | zero => simp [h1]
          | succ j =>
            simp only [List.getD_cons_succ, show base + (j + 1) = (base + 1) + j by omega]
            exact hrest j (Nat.lt_of_succ_lt_succ hk)

theorem checkRot_goK_spec (m ring : Nat) (phi : List Nat) (isPos : Bool) (rhoList : List Nat)
    (g sh : Nat) (rfa : List Nat) :
    ∀ (base : Nat) (rc : List (Bool × Nat)),
      checkEmbAtCfg.checkRot.goK m ring phi isPos rhoList g sh rfa base rc = true →
      ∀ j < rc.length,
        let p := rc.getD j (true, 999999)
        let fv := rfa.getD (slotIdxFast sh g isPos (base + j)) 999999
        if !p.1 then p.2 < m ∧ fv = phi.getD p.2 999999
        else p.2 < ring ∧ fv ∉ phi ∧ rhoList.getD p.2 999998 = fv
  | _, [], _, _, hj => by cases hj
  | base, (isR, v) :: rest, h, j, hj => by
      unfold checkEmbAtCfg.checkRot.goK at h
      dsimp only at h
      have hBoth : (if !isR then Nat.blt v m && Nat.beq (getNatD rfa (slotIdxFast sh g isPos base) 999999) (getNatD phi v 999999)
                    else Nat.blt v ring && !memNat (getNatD rfa (slotIdxFast sh g isPos base) 999999) phi &&
                         Nat.beq (getNatD rhoList v 999998) (getNatD rfa (slotIdxFast sh g isPos base) 999999)) = true ∧
                   checkEmbAtCfg.checkRot.goK m ring phi isPos rhoList g sh rfa (base + 1) rest = true := by
        cases hcond : (if !isR then Nat.blt v m && Nat.beq (getNatD rfa (slotIdxFast sh g isPos base) 999999) (getNatD phi v 999999)
                       else Nat.blt v ring && !memNat (getNatD rfa (slotIdxFast sh g isPos base) 999999) phi &&
                            Nat.beq (getNatD rhoList v 999998) (getNatD rfa (slotIdxFast sh g isPos base) 999999))
        · rw [hcond] at h; simp at h
        · rw [hcond] at h; simp at h; exact ⟨rfl, h⟩
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        have hok := hBoth.1
        cases isR
        · simp only [Bool.not_false, ite_true, Bool.and_eq_true] at hok ⊢
          rw [getNatD_eq_getD, getNatD_eq_getD] at hok
          exact ⟨Nat.blt_eq.mp hok.1, Nat.eq_of_beq_eq_true hok.2⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hok ⊢
          rw [getNatD_eq_getD, getNatD_eq_getD, memNat_eq_decide] at hok
          have hnotmem : rfa.getD (slotIdxFast sh g isPos base) 999999 ∉ phi := by
            have hb := hok.1.2
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
            exact hb
          exact ⟨Nat.blt_eq.mp hok.1.1, hnotmem, Nat.eq_of_beq_eq_true hok.2⟩
      | succ j' =>
        simp only [List.getD_cons_succ, show base + (j' + 1) = (base + 1) + j' by omega]
        exact checkRot_goK_spec m ring phi isPos rhoList g sh rfa (base + 1) rest hBoth.2 j'
          (Nat.lt_of_succ_lt_succ hj)

theorem checkRot_spec (m ring : Nat) (phi : List Nat) (isPos : Bool) (rhoList : List Nat) :
    ∀ (gs shs : List Nat) (rcs : List (List (Bool × Nat))) (rfas : List (List Nat)),
      checkEmbAtCfg.checkRot m ring phi isPos rhoList gs shs rcs rfas = true →
      ∀ a < gs.length,
        let g := gs.getD a 0
        let sh := shs.getD a 0
        let rc := rcs.getD a []
        let rfa := rfas.getD a []
        0 < g ∧ sh < g ∧ rc.length = g ∧
        ∀ k < g,
          let p := rc.getD k (true, 999999)
          let fv := rfa.getD (slotIdxFast sh g isPos k) 999999
          if !p.1 then p.2 < m ∧ fv = phi.getD p.2 999999
          else p.2 < ring ∧ fv ∉ phi ∧ rhoList.getD p.2 999998 = fv
  | [], [], [], [], _, _, ha => by cases ha
  | g :: gs, sh :: shs, rc :: rcs, rfa :: rfas, h, a, ha => by
      unfold checkEmbAtCfg.checkRot at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hg, hsh⟩, hrcLen⟩, hgoK, hrest⟩ := h
      cases a with
      | zero =>
        simp only [List.getD_cons_zero]
        have hg' : 0 < g := Nat.blt_eq.mp hg
        have hsh' : sh < g := Nat.blt_eq.mp hsh
        have hrc' : rc.length = g := Nat.eq_of_beq_eq_true hrcLen
        refine ⟨hg', hsh', hrc', fun k hk => ?_⟩
        have hk' := checkRot_goK_spec m ring phi isPos rhoList g sh rfa 0 rc hgoK k (by omega)
        simpa using hk'
      | succ a' =>
        simp only [List.getD_cons_succ]
        exact checkRot_spec m ring phi isPos rhoList gs shs rcs rfas hrest a' (Nat.lt_of_succ_lt_succ ha)
  | _ :: _, [], _, _, h, _, _ => by unfold checkEmbAtCfg.checkRot at h; simp at h
  | _ :: _, _ :: _, [], _, h, _, _ => by unfold checkEmbAtCfg.checkRot at h; simp at h
  | _ :: _, _ :: _, _ :: _, [], h, _, _ => by unfold checkEmbAtCfg.checkRot at h; simp at h
  | [], _ :: _, _, _, h, _, _ => by unfold checkEmbAtCfg.checkRot at h; simp at h
  | [], _, _ :: _, _, h, _, _ => by unfold checkEmbAtCfg.checkRot at h; simp at h
  | [], _, _, _ :: _, h, _, _ => by unfold checkEmbAtCfg.checkRot at h; simp at h

theorem slotIdxFast_lt {sh g k : Nat} (_hg : 0 < g) (hsh : sh < g) (hk : k < g) (isPos : Bool) :
    slotIdxFast sh g isPos k < g := by
  unfold slotIdxFast
  cases isPos
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hk0 : k = 0
    · subst hk0; simp [hsh]
    · simp only [nat_beq_false hk0, Bool.false_eq_true, ite_false]
      by_cases h : k ≤ sh
      · simp only [Nat.ble_eq.mpr h, ite_true]; omega
      · have hb : Nat.ble k sh = false := Bool.eq_false_iff.mpr fun hc => h (Nat.ble_eq.mp hc)
        simp only [hb, Bool.false_eq_true, ite_false]; omega
  · simp only [ite_true]
    by_cases h : sh + k < g
    · simp only [Nat.blt_eq.mpr h, ite_true]; omega
    · have hb : Nat.blt (sh + k) g = false := Bool.eq_false_iff.mpr fun hc => h (Nat.blt_eq.mp hc)
      simp only [hb, Bool.false_eq_true, ite_false]; omega

theorem findRingFvFast_goK_map (isPos : Bool) (g sh : Nat) (rfa : List Nat) (t : Nat)
    (f : Nat → Nat) (hg : 0 < g) (hsh : sh < g) (hrfa : rfa.length = g) :
    ∀ (base : Nat) (rc : List (Bool × Nat)),
      base + rc.length = g →
      (findRingFvFast.goK isPos g sh rfa t base rc).map f =
        ((List.range rc.length).findSome? fun j =>
          let p := rc.getD j (false, 0)
          if p.1 && p.2 == t then
            some ((rfa.map f).getD (slotIdxPure sh g (if isPos then 1 else -1) (base + j)) 999999)
          else none)
  | _, [], _ => rfl
  | base, (isR, v) :: rest, hlen => by
      unfold findRingFvFast.goK
      rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons]
      simp only [List.getD_cons_zero, Nat.add_zero]
      have hbaseLt : base < g := by simp at hlen; omega
      by_cases hcond : (isR && Nat.beq v t) = true
      · have hcond' : (isR && (v == t)) = true := by
          rw [Bool.and_eq_true] at hcond ⊢
          exact ⟨hcond.1, by simp [Nat.eq_of_beq_eq_true hcond.2]⟩
        rw [if_pos hcond, if_pos hcond']
        simp only [Option.map_some, Option.some.injEq]
        rw [getNatD_eq_getD, ← slotIdxFast_eq_slotIdxPure hg hsh hbaseLt isPos]
        have hidx : slotIdxFast sh g isPos base < rfa.length := by
          rw [hrfa]; exact slotIdxFast_lt hg hsh hbaseLt isPos
        simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
          Option.getD_some]
      · have hcondF : (isR && (v == t)) = false := by
          apply Bool.eq_false_iff.mpr; intro hc; apply hcond
          rw [Bool.and_eq_true] at hc ⊢
          exact ⟨hc.1, Nat.beq_eq.mpr (beq_iff_eq.mp hc.2)⟩
        rw [if_neg hcond, if_neg (by rw [hcondF]; exact Bool.false_ne_true)]
        dsimp only
        rw [findRingFvFast_goK_map isPos g sh rfa t f hg hsh hrfa (base + 1) rest (by simp at hlen; omega),
            List.findSome?_map]
        congr 1; funext j; dsimp [Function.comp]
        rw [show base + (j + 1) = (base + 1) + j by omega]
        rfl

theorem findRingFvPure_eq_map (m : Nat) (isPos : Bool) (f : Nat → Nat)
    (deg shs : List Nat) (rotLists : List (List (Bool × Nat))) (rfRows : List (List Nat)) (t : Nat)
    (hdeg : deg.length = m) (hshs : shs.length = m) (hrot : rotLists.length = m) (hrf : rfRows.length = m)
    (hvalid : ∀ a < m,
      0 < deg.getD a 0 ∧ shs.getD a 0 < deg.getD a 0 ∧
      (rotLists.getD a []).length = deg.getD a 0 ∧ (rfRows.getD a []).length = deg.getD a 0) :
    findRingFvPure m deg shs (if isPos then 1 else -1) rotLists (rfRows.map (List.map f)) t =
      (findRingFvFast isPos deg shs rotLists rfRows t).map f := by
  have haux : ∀ (gs ss : List Nat) (rcs : List (List (Bool × Nat))) (rfas : List (List Nat)),
      gs.length = ss.length → gs.length = rcs.length → gs.length = rfas.length →
      (∀ a < gs.length,
        0 < gs.getD a 0 ∧ ss.getD a 0 < gs.getD a 0 ∧
        (rcs.getD a []).length = gs.getD a 0 ∧ (rfas.getD a []).length = gs.getD a 0) →
      findRingFvPure gs.length gs ss (if isPos then 1 else -1) rcs (rfas.map (List.map f)) t =
        (findRingFvFast isPos gs ss rcs rfas t).map f := by
    intro gs
    induction gs with
    | nil =>
      intro ss rcs rfas h1 h2 h3 _
      cases ss <;> cases rcs <;> cases rfas <;> simp_all [findRingFvPure, findRingFvFast]
    | cons g gs ih =>
      intro ss rcs rfas h1 h2 h3 hv
      cases ss with
      | nil => simp at h1
      | cons sh ss =>
        cases rcs with
        | nil => simp at h2
        | cons rc rcs =>
          cases rfas with
          | nil => simp at h3
          | cons rfa rfas =>
            have hv0 := hv 0 (by simp)
            simp only [List.getD_cons_zero] at hv0
            have hrcG : rc.length = g := hv0.2.2.1
            have hgo := findRingFvFast_goK_map isPos g sh rfa t f hv0.1 hv0.2.1 hv0.2.2.2 0 rc (by simp [hrcG])
            unfold findRingFvPure findRingFvFast
            rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons]
            simp only [List.getD_cons_zero, List.map_cons]
            have hgo' : ((List.range g).findSome? fun k =>
                let p := rc.getD k (false, 0)
                if p.1 && p.2 == t then
                  some ((rfa.map f).getD (slotIdxPure sh g (if isPos then 1 else -1) k) 999999)
                else none) = (findRingFvFast.goK isPos g sh rfa t 0 rc).map f := by
              rw [← hrcG] at hgo ⊢
              simpa [hrcG] using hgo.symm
            rw [hgo']
            cases hfk : findRingFvFast.goK isPos g sh rfa t 0 rc with
            | some fv => simp
            | none =>
              simp only [Option.map_none]
              rw [List.findSome?_map]
              exact ih ss rcs rfas (by simp at h1; omega) (by simp at h2; omega) (by simp at h3; omega)
                (fun a ha => by simpa using hv (a + 1) (by simp; omega))
  rw [← hdeg]
  exact haux deg shs rotLists rfRows (by omega) (by omega) (by omega) (by rw [hdeg]; exact hvalid)

set_option maxRecDepth 2000000 in
theorem checkOneEmbTrie_sound {d : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    {e : EmbWildItem} (hcheck : checkOneEmbTrie d cfgTrie10 e = true)
    {link : List Nat} (hlen : link.length = d)
    (hl59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    {α : Nat → Nat} (heval : evalCondIv (valAt d link α) (reqsOfEmbItem e) = true) :
    ∃ reqs, EmbWitnessPure.verifyEmbPure d link activeCfgs633 (toEmbCert e) = some reqs ∧
      ∀ vc g, (vc, g) ∈ reqs → α vc = g := by
  rcases e with ⟨cid, phi, isPos, shs, spReqs, b2Reqs⟩
  unfold checkOneEmbTrie at hcheck
  rw [Bool.and_eq_true] at hcheck
  have hcid : cid < 633 := Nat.blt_eq.mp hcheck.1
  obtain ⟨cfg, hcfgSome, hcfgTrie⟩ := lookup_cfgTrie10 hcid
  have hchk := hcheck.2
  rw [hcfgTrie] at hchk
  dsimp only [toFastCfg] at hchk
  unfold checkEmbAtCfg at hchk
  -- Extract boolean conditions from `checkEmbAtCfg`
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hmatch⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hphLt⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hloc⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hphiNd⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hrotLen⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hdegLen⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hshsLen⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hphiLen⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, _⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨hchk, hmPos⟩
  rw [Bool.and_eq_true] at hchk; rcases hchk with ⟨_, hringPos⟩
  have hringPos' : 0 < cfg.ring := Nat.blt_eq.mp hringPos
  have hmPos' : 0 < cfg.m := Nat.blt_eq.mp hmPos
  have hphiLen' : phi.length = cfg.m := Nat.eq_of_beq_eq_true hphiLen
  have hshsLen' : shs.length = cfg.m := Nat.eq_of_beq_eq_true hshsLen
  have hdegLen' : cfg.deg.toList.length = cfg.m := Nat.eq_of_beq_eq_true hdegLen
  have hrotLen' : (cfg.rot.toList.map Array.toList).length = cfg.m := Nat.eq_of_beq_eq_true hrotLen
  have hphiNd' : phi.Nodup := by rw [nodupNat_eq_decide, decide_eq_true_eq] at hphiNd; exact hphiNd
  have hvSp : validSpReqs d spReqs = true := by
    unfold localSpokeSound at hloc
    rw [Bool.and_eq_true] at hloc
    exact hloc.1
  let sLink := mkSampleLink d spReqs
  have hsSpec := mkSampleLink_spec d spReqs hvSp
  have hsLen : sLink.length = d := hsSpec.1
  have hs59 : ∀ u < d, 5 ≤ sLink.getD u 0 ∧ sLink.getD u 0 ≤ 9 := hsSpec.2.2
  have hphLt' : (collectPinchHats d phi cfg.deg.toList).length < (buildZPure d sLink).length := by
    have := Nat.blt_eq.mp hphLt
    rwa [buildZFast_eq_buildZPure hsLen] at this
  -- Split `reqsOfEmbItem` into `spReqs` and `b2Reqs`
  unfold reqsOfEmbItem at heval
  rw [evalCondIv_sortCondIv, evalCondIv_append, Bool.and_eq_true] at heval
  rcases heval with ⟨hevalSp, hevalB2⟩
  -- Extract `buildRows`, `buildRho`, `checkRot`, `checkReqs`
  cases hbr : checkEmbAtCfg.buildRows d (mkSampleLink d spReqs) (buildZFast d 0 (mkSampleLink d spReqs)) (buildZFast d 0 (mkSampleLink d spReqs)).length (collectPinchHats d phi cfg.deg.toList) 0 phi cfg.deg.toList with
  | none => rw [hbr] at hmatch; cases hmatch
  | some rfRows =>
    rw [hbr] at hmatch; dsimp only at hmatch
    cases hbrho : checkEmbAtCfg.buildRho cfg.deg.toList (cfg.rot.toList.map Array.toList) isPos shs rfRows cfg.ring 0 with
    | none => rw [hbrho] at hmatch; cases hmatch
    | some rhoList =>
      rw [hbrho] at hmatch; dsimp only at hmatch
      rw [Bool.and_eq_true] at hmatch
      rcases hmatch with ⟨hcheckRot, hcheckReqs⟩
      -- `buildZPure d link` length > 0
      have hdom0 : ∀ u < d, sLink.getD u 0 ≤ link.getD u 0 := by
        intro u hu
        rw [hsSpec.2.1 u hu]
        exact (link_in_getSpIv hlen hl59 hvSp hevalSp hu).1
      have hMlPos : 0 < (buildZPure d link).length := by
        rw [buildZPure_length_eq hl59]; exact zPrefixLen_pos hd5 hl59
      have hZle : (buildZPure d sLink).length ≤ (buildZPure d link).length := by
        rw [buildZPure_length_eq hs59, buildZPure_length_eq hl59]
        have hmono : ∀ k ≤ d, zPrefixLen sLink k ≤ zPrefixLen link k := by
          intro k
          induction k with
          | zero => intro _; exact Nat.le_refl 0
          | succ j ih =>
            intro hj
            have h1 := ih (by omega)
            have h2 := hdom0 j (by omega)
            have hs5 : sLink.getD j 5 = sLink.getD j 0 := by
              unfold List.getD; simp [show j < sLink.length by omega]
            have hl5 : link.getD j 5 = link.getD j 0 := by
              unfold List.getD; simp [show j < link.length by omega]
            simp only [zPrefixLen, hs5, hl5]; omega
        exact hmono d (Nat.le_refl d)
      -- `isPinch` walk property for `M = (buildZPure d link).length`
      have hexNonPinchL : ∃ w < (buildZPure d link).length,
          isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m w = false :=
        pinchHats_lt_implies_nonPinch hphiLen' hdegLen' (buildZPure_nodup hd5 hd14 hl59) (by omega)
      have hPinchWalk : (List.range (buildZPure d link).length).all (fun u =>
          !isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m ((u + 1) % (buildZPure d link).length) ||
          walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
            (buildZPure d link).length u ==
          walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
            (buildZPure d link).length ((u + 1) % (buildZPure d link).length)) = true := by
        rw [List.all_eq_true]
        intro u hu
        rw [List.mem_range] at hu
        by_cases hp : isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m ((u + 1) % (buildZPure d link).length) = true
        · simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq]
          exact walkRightPure_pinch_step hMlPos hexNonPinchL u hu hp
        · simp [Bool.eq_false_iff.mpr hp]
      -- `verifyEmbPure` unfolds cleanly
      unfold EmbWitnessPure.verifyEmbPure toEmbCert
      dsimp only
      rw [hcfgSome]
      dsimp only
      refine ⟨(List.range cfg.m).filterMap fun a =>
          reqOfHvPure d (phi.getD a 999999) (cfg.deg.toList.getD a 0), ?_, ?_⟩
      · -- `ok = true`
        -- 1. All structural checks
        have hok1 : (link.length == d) = true := by simp [hlen]
        have hok2 : decide (5 ≤ d) = true := decide_eq_true hd5
        have hok3 : (link.all fun L => decide (5 ≤ L ∧ L ≤ 9)) = true := by
          rw [List.all_eq_true]; intro L hL
          obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hL
          have := hl59 u (by omega)
          simp only [List.getD, List.getElem?_eq_getElem hu, Option.getD_some] at this
          exact decide_eq_true this
        have hok4 : decide (0 < cfg.ring) = true := decide_eq_true hringPos'
        have hok5 : decide (0 < cfg.m) = true := decide_eq_true hmPos'
        have hok6 : (phi.length == cfg.m) = true := by simp [hphiLen']
        have hok7 : (shs.length == cfg.m) = true := by simp [hshsLen']
        have hok8 : (cfg.deg.toList.length == cfg.m) = true := by simp [hdegLen']
        have hok9 : ((cfg.rot.toList.map Array.toList).length == cfg.m) = true := by simp [hrotLen']
        have hok10 : ((if isPos then (1 : Int) else -1) == 1 || (if isPos then (1 : Int) else -1) == -1) = true := by
          cases isPos <;> rfl
        have hok11 : decide phi.Nodup = true := decide_eq_true hphiNd'
        have hok12 : decide (0 < (buildZPure d link).length) = true := decide_eq_true hMlPos
        rw [hok1, hok2, hok3, hok4, hok5, hok6, hok7, hok8, hok9, hok10, hok11, hok12, hPinchWalk]
        simp only [Bool.true_and, Bool.and_true]
        -- Remaining 3 parts: `rfRows`, `rhoLookup`, `checkRot`
        let f := fCode d sLink link
        have hdom : ∀ u < d, sLink.getD u 0 ≤ link.getD u 0 := hdom0
        have hfinj : ∀ {x y : Nat},
            (x < 2000 + zPrefixLen sLink d ∨ 3000 ≤ x) →
            (y < 2000 + zPrefixLen sLink d ∨ 3000 ≤ y) →
            f x = f y → x = y := fun hx hy hxy => fCode_inj hd14 hs59 hl59 hdom hx hy hxy
        have hMsPos : 0 < (buildZPure d sLink).length := by
          rw [buildZPure_length_eq hs59]; exact zPrefixLen_pos hd5 hs59
        have hZsEq : buildZFast d 0 sLink = buildZPure d sLink := buildZFast_eq_buildZPure hsLen hs59
        obtain ⟨hrfRowsLen, _, hbrSpec⟩ :=
          buildRows_spec d sLink (buildZFast d 0 sLink) (buildZFast d 0 sLink).length
            (collectPinchHats d phi cfg.deg.toList) 0 phi cfg.deg.toList rfRows hbr
        obtain ⟨hrhoLen, hrhoSpec⟩ :=
          buildRho_spec cfg.deg.toList (cfg.rot.toList.map Array.toList) isPos shs rfRows cfg.ring 0 rhoList hbrho
        have hrotSpec := checkRot_spec cfg.m cfg.ring phi isPos rhoList
          cfg.deg.toList shs (cfg.rot.toList.map Array.toList) rfRows hcheckRot
        have hphiLt2000 : ∀ hv ∈ phi, hv < 2000 := by
          intro hv hhv
          have h1 := ((localSpokeSound_mem hloc).2 hv hhv).1
          omega
        -- For every `a < cfg.m`, `rfRowPure` at `link` is `some ((rfRows.getD a []).map f)`
        have hrowMap : ∀ a < cfg.m,
            (∀ x ∈ rfRows.getD a [], x < 2000 + zPrefixLen sLink d ∨ 3000 ≤ x) ∧
            rfRowPure d (buildZPure d link).length link (buildZPure d link)
              (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0) =
              some ((rfRows.getD a []).map f) := by
          intro a ha
          obtain ⟨hfast, _, _⟩ := hbrSpec a (by omega)
          rw [Nat.zero_add, hZsEq] at hfast
          rw [rfRowFast_eq_rfRowPure hd5 hsLen hs59 rfl hMsPos hphiLen' hdegLen'] at hfast
          have hmemPhi : phi.getD a 999999 ∈ phi := by
            have ha' : a < phi.length := by omega
            simp only [List.getD, List.getElem?_eq_getElem ha', Option.getD_some]
            exact List.getElem_mem ha'
          exact rfRowPure_map_fCode hd5 hd14 hlen hl59 hphiLen' hdegLen' hloc hevalSp rfl hphLt' hmemPhi hfast
        have hrfRowsEq :
            (((List.range cfg.m).map fun a =>
              rfRowPure d (buildZPure d link).length link (buildZPure d link)
                (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                  (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)).map
              fun o => o.getD []) = rfRows.map (List.map f) := by
          apply List.ext_getElem
          · simp [hrfRowsLen, hphiLen']
          · intro a ha1 ha2
            simp only [List.length_map, List.length_range] at ha1
            simp only [List.getElem_map, List.getElem_range]
            rw [(hrowMap a ha1).2]
            simp only [Option.getD_some, List.getD, List.getElem?_eq_getElem (show a < rfRows.length by omega)]
        -- Part A: row checks for every `a < cfg.m`
        have hPartA : (List.range cfg.m).all (fun a =>
            let g := cfg.deg.toList.getD a 0
            let rfOpts := (List.range cfg.m).map fun a =>
              rfRowPure d (buildZPure d link).length link (buildZPure d link)
                (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                  (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)
            let rfa : List Nat := (rfOpts.map fun o => o.getD []).getD a []
            (rfOpts.getD a none).isSome &&
            (rfa.length == g) &&
            decide rfa.Nodup &&
            decide (shs.getD a 0 < g) &&
            (((cfg.rot.toList.map Array.toList).getD a []).length == g)) = true := by
          rw [List.all_eq_true]
          intro a ha
          rw [List.mem_range] at ha
          have hopt : (((List.range cfg.m).map fun a =>
              rfRowPure d (buildZPure d link).length link (buildZPure d link)
                (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                  (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)).getD a none) =
              some ((rfRows.getD a []).map f) := by
            simp only [List.getD, List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some]
            exact (hrowMap a ha).2
          have hrfa : (((List.range cfg.m).map fun a =>
              rfRowPure d (buildZPure d link).length link (buildZPure d link)
                (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                  (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)).map
              fun o => o.getD []).getD a [] = (rfRows.getD a []).map f := by
            rw [hrfRowsEq]
            have ha' : a < rfRows.length := by omega
            simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem ha', Option.map_some, Option.getD_some]
          obtain ⟨_, hlenA, hndA⟩ := hbrSpec a (by omega)
          obtain ⟨_, hshA, hrcLenA, _⟩ := hrotSpec a (by omega)
          have hndMap : ((rfRows.getD a []).map f).Nodup := by
            have hgo : ∀ l : List Nat, l.Nodup →
                (∀ x ∈ l, x < 2000 + zPrefixLen sLink d ∨ 3000 ≤ x) → (l.map f).Nodup := by
              intro l hl hdomL
              induction l with
              | nil => exact List.nodup_nil
              | cons x xs ih =>
                rw [List.map_cons, List.nodup_cons]
                rw [List.nodup_cons] at hl
                refine ⟨?_, ih hl.2 (fun y hy => hdomL y (List.mem_cons_of_mem _ hy))⟩
                intro hmem
                rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
                have hxy := hfinj (hdomL y (List.mem_cons_of_mem _ hy)) (hdomL x (List.mem_cons_self ..)) hfy
                exact hl.1 (hxy ▸ hy)
            exact hgo (rfRows.getD a []) hndA (hrowMap a ha).1
          dsimp only
          simp only [hopt, hrfa, Option.isSome_some, List.length_map, hlenA, hndMap, hshA, hrcLenA,
            beq_self_eq_true, decide_true, Bool.and_true]
        -- Helper: `rhoLookup t = some (f (rhoList.getD t 999998))` for `t < cfg.ring`
        have hrhoLookupEq : ∀ t < cfg.ring,
            findRingFvPure cfg.m cfg.deg.toList shs (if isPos then 1 else -1)
              (cfg.rot.toList.map Array.toList)
              (((List.range cfg.m).map fun a =>
                rfRowPure d (buildZPure d link).length link (buildZPure d link)
                  (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                    (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)).map
                fun o => o.getD []) t =
            some (f (rhoList.getD t 999998)) := by
          intro t ht
          rw [hrfRowsEq]
          rw [findRingFvPure_eq_map cfg.m isPos f cfg.deg.toList shs (cfg.rot.toList.map Array.toList) rfRows t
                hdegLen' hshsLen' hrotLen' (by omega)]
          · have hfast := hrhoSpec t ht
            rw [Nat.zero_add] at hfast
            rw [hfast]; rfl
          · intro a ha
            obtain ⟨_, hlenA, _⟩ := hbrSpec a (by omega)
            obtain ⟨hgA, hshA, hrcLenA, _⟩ := hrotSpec a (by omega)
            exact ⟨hgA, hshA, hrcLenA, hlenA⟩
        -- Part B: `(List.range cfg.ring).all (fun t => (rhoLookup t).isSome) = true`
        have hPartB : (List.range cfg.ring).all (fun t =>
            (findRingFvPure cfg.m cfg.deg.toList shs (if isPos then 1 else -1)
              (cfg.rot.toList.map Array.toList)
              (((List.range cfg.m).map fun a =>
                rfRowPure d (buildZPure d link).length link (buildZPure d link)
                  (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                    (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)).map
                fun o => o.getD []) t).isSome) = true := by
          rw [List.all_eq_true]
          intro t ht
          rw [List.mem_range] at ht
          rw [hrhoLookupEq t ht]; rfl
        -- Part C: rotation & ring consistency checks
        have hPartC : (List.range cfg.m).all (fun a =>
            let g := cfg.deg.toList.getD a 0
            let sh := shs.getD a 0
            let rc := (cfg.rot.toList.map Array.toList).getD a []
            let rfa := (((List.range cfg.m).map fun a =>
              rfRowPure d (buildZPure d link).length link (buildZPure d link)
                (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                  (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)).map
              fun o => o.getD []).getD a []
            (List.range g).all fun k =>
              let fv := rfa.getD (slotIdxPure sh g (if isPos then 1 else -1) k) 999999
              let p := rc.getD k (true, 999999)
              if !p.1 then
                decide (p.2 < cfg.m) && (fv == phi.getD p.2 999999)
              else
                decide (p.2 < cfg.ring) && !decide (fv ∈ phi) &&
                  (findRingFvPure cfg.m cfg.deg.toList shs (if isPos then 1 else -1)
                    (cfg.rot.toList.map Array.toList)
                    (((List.range cfg.m).map fun a =>
                      rfRowPure d (buildZPure d link).length link (buildZPure d link)
                        (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                          (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)).map
                      fun o => o.getD []) p.2 == some fv)) = true := by
          rw [List.all_eq_true]
          intro a ha
          rw [List.mem_range] at ha
          obtain ⟨_, hlenA, _⟩ := hbrSpec a (by omega)
          obtain ⟨hgA, hshA, _, hkSpec⟩ := hrotSpec a (by omega)
          have hrfa : (((List.range cfg.m).map fun a =>
              rfRowPure d (buildZPure d link).length link (buildZPure d link)
                (walkRightPure (buildZPure d link).length (isPinchPure d (buildZPure d link) phi cfg.deg.toList cfg.m)
                  (buildZPure d link).length) a (phi.getD a 999999) (cfg.deg.toList.getD a 0)).map
              fun o => o.getD []).getD a [] = (rfRows.getD a []).map f := by
            rw [hrfRowsEq]
            have ha' : a < rfRows.length := by omega
            simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem ha', Option.map_some, Option.getD_some]
          dsimp only
          rw [List.all_eq_true]
          intro k hk
          rw [List.mem_range] at hk
          have hslot := slotIdxFast_eq_slotIdxPure hgA hshA hk isPos
          let idx := slotIdxFast (shs.getD a 0) (cfg.deg.toList.getD a 0) isPos k
          let rfa0 := rfRows.getD a []
          have hslotLt : idx < rfa0.length := by
            show slotIdxFast (shs.getD a 0) (cfg.deg.toList.getD a 0) isPos k < (rfRows.getD a []).length
            rw [hlenA]; exact slotIdxFast_lt hgA hshA hk isPos
          have hfvEq : ((rfa0.map f).getD
              (slotIdxPure (shs.getD a 0) (cfg.deg.toList.getD a 0) (if isPos then 1 else -1) k) 999999) =
              f (rfa0.getD idx 999999) := by
            rw [← hslot]
            have h1 : (rfa0.map f).getD idx 999999 = f (rfa0[idx]'hslotLt) := by
              unfold List.getD
              rw [List.getElem?_map, List.getElem?_eq_getElem hslotLt]; rfl
            have h2 : rfa0.getD idx 999999 = rfa0[idx]'hslotLt := by
              unfold List.getD
              rw [List.getElem?_eq_getElem hslotLt]; rfl
            rw [h1, h2]
          have hfvMem : rfa0.getD idx 999999 ∈ rfa0 := by
            have h2 : rfa0.getD idx 999999 = rfa0[idx]'hslotLt := by
              unfold List.getD
              rw [List.getElem?_eq_getElem hslotLt]; rfl
            rw [h2]; exact List.getElem_mem hslotLt
          have hks := hkSpec k hk
          dsimp only at hks ⊢
          rw [hrfa, hfvEq]
          cases hp1 : ((cfg.rot.toList.map Array.toList).getD a []).getD k (true, 999999) with
          | mk isR v =>
            rw [hp1] at hks
            cases isR
            · simp only [Bool.not_false, ite_true] at hks ⊢
              obtain ⟨hvLt, hfvPhi⟩ := hks
              have hvMemPhi : phi.getD v 999999 ∈ phi := by
                have hv' : v < phi.length := by omega
                simp only [List.getD, List.getElem?_eq_getElem hv', Option.getD_some]
                exact List.getElem_mem hv'
              rw [hfvPhi]
              have hfl : f (phi.getD v 999999) = phi.getD v 999999 :=
                fCode_lt_2000 (hphiLt2000 _ hvMemPhi)
              rw [hfl]
              simp [hvLt]
            · simp only [Bool.not_true] at hks ⊢
              obtain ⟨hvLt, hnotPhi, hrhoEq⟩ := hks
              have hfNotPhi : f (rfa0.getD idx 999999) ∉ phi := by
                intro hmem
                have hlt2 := hphiLt2000 _ hmem
                have hfy : f (f (rfa0.getD idx 999999)) = f (rfa0.getD idx 999999) :=
                  fCode_lt_2000 hlt2
                have heq := hfinj (Or.inl (by omega)) ((hrowMap a ha).1 _ hfvMem) hfy
                rw [heq] at hmem
                exact hnotPhi hmem
              rw [hrhoLookupEq v hvLt, hrhoEq]
              have heqR : (rfRows.getD a []).getD (slotIdxFast (shs.getD a 0) (cfg.deg.toList.getD a 0) isPos k) 999999 =
                  rfa0.getD idx 999999 := rfl
              rw [heqR]
              simp only [hvLt, hfNotPhi, decide_true, decide_false, Bool.not_false, beq_self_eq_true, Bool.and_true]
              rfl
        rw [hPartA, hPartB, hPartC]
        rfl
      · -- `∀ vc g, (vc, g) ∈ reqs → α vc = g`
        intro vc g hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨a, haRange, hreq⟩
        rw [List.mem_range] at haRange
        have hspec := checkReqs_spec d b2Reqs phi cfg.deg.toList a hcheckReqs
          (by omega) (by omega)
        unfold EmbWitnessPure.reqOfHvPure at hreq
        by_cases h1 : 1 + d ≤ phi.getD a 999999 ∧ phi.getD a 999999 < 1 + 2 * d
        · have hb1 : (decide (1 + d ≤ phi.getD a 999999) && decide (phi.getD a 999999 < 1 + 2 * d)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h1
          rw [if_pos hb1] at hreq
          simp only [Option.some.injEq, Prod.mk.injEq] at hreq
          rcases hreq with ⟨rfl, rfl⟩
          have hmemB2 := hspec.1 h1.1 h1.2
          have hEv := (evalCondIv_iff_all (valAt d link α) b2Reqs).mp hevalB2 _ hmemB2
          dsimp only at hEv
          rw [valAt_hat (show phi.getD a 999999 - 1 - d < d by omega)] at hEv
          omega
        · have hb1 : (decide (1 + d ≤ phi.getD a 999999) && decide (phi.getD a 999999 < 1 + 2 * d)) = false := by
            apply Bool.eq_false_iff.mpr; intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
          rw [if_neg (by rw [hb1]; exact Bool.false_ne_true)] at hreq
          by_cases h2 : 1 + 2 * d ≤ phi.getD a 999999 ∧ phi.getD a 999999 < 1 + 5 * d
          · have hb2 : (decide (1 + 2 * d ≤ phi.getD a 999999) && decide (phi.getD a 999999 < 1 + 5 * d)) = true := by
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h2
            rw [if_pos hb2] at hreq
            simp only [Option.some.injEq, Prod.mk.injEq] at hreq
            rcases hreq with ⟨rfl, rfl⟩
            have hmemB2 := hspec.2 h2.1 h2.2
            have hEv := (evalCondIv_iff_all (valAt d link α) b2Reqs).mp hevalB2 _ hmemB2
            dsimp only at hEv
            have hvFan : valAt d link α (2 * d + (phi.getD a 999999 - 1 - 2 * d)) =
                α (200 + (phi.getD a 999999 - 1 - 2 * d)) := by
              unfold valAt
              have ha1 : ¬ (2 * d + (phi.getD a 999999 - 1 - 2 * d) < d) := by omega
              have ha2 : ¬ (2 * d + (phi.getD a 999999 - 1 - 2 * d) < 2 * d) := by omega
              have ha3 : 2 * d + (phi.getD a 999999 - 1 - 2 * d) < 5 * d := by omega
              simp only [ha1, ha2, ha3, ite_false, ite_true]
              congr 1; omega
            rw [hvFan] at hEv
            omega
          · have hb2 : (decide (1 + 2 * d ≤ phi.getD a 999999) && decide (phi.getD a 999999 < 1 + 5 * d)) = false := by
              apply Bool.eq_false_iff.mpr; intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h2 hc
            rw [if_neg (by rw [hb2]; exact Bool.false_ne_true)] at hreq
            cases hreq

theorem embTrieMatchesFrom_spec (t : BinTrie (List CondIv)) (halves : List Nat) :
    ∀ (base : Nat) (embs : List EmbWildItem),
      embTrieMatchesFrom t halves base embs = true →
      ∀ j < embs.length,
        lookupTrie [] t halves (base + j) = reqsOfEmbItem (embs.getD j (0, [], false, [], [], []))
  | _, [], _, _, hj => by cases hj
  | base, e :: rest, h, j, hj => by
      unfold embTrieMatchesFrom at h
      rw [Bool.and_eq_true] at h
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        exact beq_iff_eq.mp h.1
      | succ j' =>
        simp only [List.getD_cons_succ, show base + (j' + 1) = (base + 1) + j' by omega]
        exact embTrieMatchesFrom_spec t halves (base + 1) rest h.2 j' (Nat.lt_of_succ_lt_succ hj)

theorem embTrieMatches_spec {t : BinTrie (List CondIv)} {halves : List Nat} {embs : List EmbWildItem}
    (h : embTrieMatches t halves embs = true) {j : Nat} (hj : j < embs.length) :
    lookupTrie [] t halves j = reqsOfEmbItem (embs.getD j (0, [], false, [], [], [])) := by
  simpa using embTrieMatchesFrom_spec t halves 0 embs h j hj


theorem gaugeTrieMatchesFrom_spec (t : BinTrie (List Iv)) (halves : List Nat) :
    ∀ (base : Nat) (pairs : List (List Iv × B2Node)),
      gaugeTrieMatchesFrom t halves base pairs = true →
      ∀ j < pairs.length,
        lookupTrie [] t halves (base + j) = (pairs.getD j ([], .Z)).1
  | _, [], _, _, hj => by cases hj
  | base, p :: rest, h, j, hj => by
      unfold gaugeTrieMatchesFrom at h
      rw [Bool.and_eq_true] at h
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        exact beq_iff_eq.mp h.1
      | succ j' =>
        simp only [List.getD_cons_succ, show base + (j' + 1) = (base + 1) + j' by omega]
        exact gaugeTrieMatchesFrom_spec t halves (base + 1) rest h.2 j' (Nat.lt_of_succ_lt_succ hj)

theorem gaugeTrieMatches_spec {t : BinTrie (List Iv)} {halves : List Nat} {pairs : List (List Iv × B2Node)}
    (h : gaugeTrieMatches t halves pairs = true) {j : Nat} (hj : j < pairs.length) :
    lookupTrie [] t halves j = (pairs.getD j ([], .Z)).1 := by
  simpa using gaugeTrieMatchesFrom_spec t halves 0 pairs h j hj

/-- Step 1 of damped 2-ball discharging: from the single blank root `[5..9]^{5d}`, any canonical
positive-charge `(link, α)` either directly satisfies a verified 2-ball `seedK3` patch `.E eid`
at identity orientation `(0, false)` or jumps via dihedral symmetry `(rot, isRev)` into a shared
gauge checkpoint `gid < allGauges.length`. -/
theorem damped_root_extract {d : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (depEmb depGauge : Nat)
    (outR : List OutRule) (inB : List SecBuckets)
    (embs : List EmbWildItem) (embT : BinTrie (List CondIv))
    (allGauges : List (List Iv × B2Node)) (gaugeT : BinTrie (List Iv))
    (rootNode : B2Node)
    (hOutR : (compileOutRules d DischargingExec.rules66.toList == outR) = true)
    (hInB : (compileInBuckets d DischargingExec.rules66.toList == inB) = true)
    (hEmbT : embTrieMatches embT (halvesOf depEmb) embs = true)
    (_hEmbs : checkEmbListTrie d cfgTrie10 embs = true)
    (hGaugeT : gaugeTrieMatches gaugeT (halvesOf depGauge) allGauges = true)
    (hRoot : checkRootB2 d embs.length allGauges.length
      (halvesOf depEmb) embT (halvesOf depGauge) gaugeT
      (List.replicate d (5, 9)) (List.replicate (4 * d) (5, 9)) outR inB rootNode = true)
    {link : List Nat} (hlen : link.length = d)
    (h59 : ∀ u < d, 5 ≤ link.getD u 0 ∧ link.getD u 0 ≤ 9)
    (hcan : isCanonLinkPure link = true)
    {α : Nat → Nat} (hα59 : ∀ x, 5 ≤ α x ∧ α x ≤ 9)
    (hPosSmall : d ≤ 8 → 0 < 10 * (6 - (d : Int)) +
      (evalAllInSmall (valAt d link α) ((List.range d).map fun i =>
        selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) : Int) -
      (evalOutList (valAt d link α) (compileOutRules d DischargingExec.rules66.toList) : Int))
    (hPosLarge : 9 ≤ d → 0 < 10 * (6 - (d : Int)) +
      (evalLargeSuffix d (valAt d link α) ((List.range d).map fun i =>
        selectBuckets (getIv (List.replicate d (5, 9)) i).1 (getIv (List.replicate d (5, 9)) i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) d 0 : Int)) :
    (∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link α)
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true) ∨
    (∃ gid < allGauges.length, ∃ rot < d, ∃ isRev : Bool,
      let sp := (allGauges.getD gid ([], .Z)).1
      validSpokeBox d sp = true ∧
      ∀ i < d,
        let tk := dihIdxFast d rot isRev i
        (getIv sp i).1 ≤ link.getD tk 0 ∧ link.getD tk 0 ≤ (getIv sp i).2) := by
  have houtEq : compileOutRules d DischargingExec.rules66.toList = outR := beq_iff_eq.mp hOutR
  have hinEq : compileInBuckets d DischargingExec.rules66.toList = inB := beq_iff_eq.mp hInB
  subst houtEq; subst hinEq
  let spInit := List.replicate d (5, 9)
  let b2Init := List.replicate (4 * d) (5, 9)
  have hrepGet : ∀ n j, j < n → getIv (List.replicate n (5, 9)) j = (5, 9) := by
    intro n; induction n with
    | zero => intro _ hj; cases hj
    | succ n ih =>
      intro j hj; cases j with
      | zero => rfl
      | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  have hspV : ∀ k < d, (getIv spInit k).1 ≤ valAt d link α k ∧ valAt d link α k ≤ (getIv spInit k).2 := by
    intro k hk
    rw [hrepGet d k hk, valAt_spoke hlen hk]
    exact h59 k hk
  unfold checkRootB2 at hRoot
  rcases hino : initNarrowOut d spInit (compileOutRules d DischargingExec.rules66.toList) 0 with ⟨ao0, acc0⟩
  rw [hino] at hRoot
  dsimp only at hRoot
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hRoot
  obtain ⟨⟨⟨⟨hvSp, _hspAll⟩, hb2LenB⟩, _hb2All⟩, htr⟩ := hRoot
  have hspLen : spInit.length = d := List.length_replicate
  have hb2Len : b2Init.length = 4 * d := Nat.eq_of_beq_eq_true hb2LenB
  have hboxLen : (spInit ++ b2Init).length = 5 * d := by simp [hspLen, hb2Len]; omega
  have hbox : inBox (valAt d link α) (spInit ++ b2Init) := by
    intro k
    by_cases hkd : k < d
    · rw [getIv_append_left spInit b2Init k (by omega)]
      exact hspV k hkd
    · by_cases hk5 : k < 5 * d
      · rw [getIv_append_right spInit b2Init k (by omega), hspLen, hrepGet (4 * d) (k - d) (by omega)]
        exact valAt_bounds hlen h59 hα59 k
      · have hge : (spInit ++ b2Init).length ≤ k := by omega
        rw [getIv_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
        have := (valAt_bounds hlen h59 hα59 k).2
        exact ⟨Nat.zero_le _, by omega⟩
  have hNoCanon : true = true → ∀ box', inBox (valAt d link α) box' → ∀ s isRev, checkCanonPrune d box' s isRev = false := by
    intro _ box' hbox' s isRev
    refine checkCanonPrune_false_of_canon (by omega) hlen hcan (fun k hk => ?_) s isRev
    have hvk := hbox' k
    rwa [valAt_spoke hlen hk] at hvk
  let selList := (List.range d).map fun i =>
    selectBuckets (getIv spInit i).1 (getIv spInit i).2
      ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))
  let ai0 := initSelectAndClique d spInit spInit (compileInBuckets d DischargingExec.rules66.toList)
  have hSecLen := compileInBuckets_length d DischargingExec.rules66.toList
  have hai0Len : ai0.length = d := by
    dsimp only [ai0]; rw [initSelectAndClique_length d spInit spInit _ (by omega), hspLen]
  have hmut0 : AllSecMutex (valAt d link α) ai0 := initSelectAndClique_mutex hspV spInit _
  have hai0Get : ∀ i < d, evalInSec (valAt d link α) (selList.getD i []) ≤ evalCliquesSum (valAt d link α) (ai0.getD i []) := by
    intro i hi
    have h1 : selList.getD i [] =
        selectBuckets (getIv spInit i).1 (getIv spInit i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], [])) := by
      have hmap : ∀ (f : Nat → List InRule), ((List.range d).map f).getD i [] = f i := by
        intro f; unfold List.getD
        have hlt : i < ((List.range d).map f).length := by simp [hi]
        rw [List.getElem?_eq_getElem hlt]; simp
      exact hmap _
    have h2 : ai0.getD i [] =
        initNarrowCliquesInSec d spInit
          (buildMutexCliques (selectBuckets (getIv spInit i).1 (getIv spInit i).2
            ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], [])))) :=
      initSelectAndClique_getD d spInit spInit _ i (by omega) (by omega)
    rw [h1, h2, ← buildMutexCliques_eval (valAt d link α)]
    exact initNarrowCliquesInSec_sound hspV _
  have hout0 := initNarrowOut_sound hspV (compileOutRules d DischargingExec.rules66.toList) 0
  dsimp only at hout0
  rw [hino, Nat.zero_add] at hout0
  rcases verifyB2Node_sound hd5 (halvesOf depEmb) embT (halvesOf depGauge) gaugeT hNoCanon
      rootNode (spInit ++ b2Init) acc0 ao0 ai0 hbox hboxLen hmut0 htr with
    ⟨hd8, h1⟩ | ⟨hd9, _, h2⟩ | ⟨eid, heid, rot, hrot, isRev, heval⟩ | ⟨_, gid, hgid, rot, hrot, isRev, hvSpG, hspInG⟩
  · exfalso
    rw [hout0] at h1
    have hleSmall : evalAllInSmall (valAt d link α) selList ≤ evalAllSmallCliques (valAt d link α) ai0 := by
      have hgen : ∀ (l1 : List (List InRule)) (l2 : List (List InClique)),
          l1.length = l2.length →
          (∀ j < l1.length, evalInSec (valAt d link α) (l1.getD j []) ≤ evalCliquesSum (valAt d link α) (l2.getD j [])) →
          evalAllInSmall (valAt d link α) l1 ≤ evalAllSmallCliques (valAt d link α) l2 := by
        intro l1
        induction l1 with
        | nil => intro l2 hl _; cases l2 <;> simp [evalAllInSmall, evalAllSmallCliques] at hl ⊢
        | cons x xs ih =>
            intro l2 hl hpt
            rcases l2 with _ | ⟨y, ys⟩
            · simp at hl
            · simp only [evalAllInSmall, evalAllSmallCliques]
              have h0 := hpt 0 (by simp)
              simp only [List.getD_cons_zero] at h0
              have hs := ih ys (Nat.succ.inj hl) (fun j hj => by
                simpa [List.getD_cons_succ] using hpt (j + 1) (by simp; omega))
              omega
      exact hgen selList ai0 (by simp [selList, hai0Len]) (fun j hj => hai0Get j (by simp [selList] at hj; exact hj))
    have hpos := hPosSmall hd8
    dsimp only [selList, spInit] at hleSmall h1
    omega
  · exfalso
    have hleLarge : evalLargeSuffix d (valAt d link α) selList d 0 ≤ evalLargeCliquesSuffix d (valAt d link α) ai0 d 0 := by
      have hgen : ∀ rem j, j + rem = d →
          evalLargeSuffix d (valAt d link α) selList rem j ≤ evalLargeCliquesSuffix d (valAt d link α) ai0 rem j := by
        intro rem
        induction rem with
        | zero => intros; exact Nat.le_refl 0
        | succ r ih =>
            intro j hj
            simp only [evalLargeSuffix, evalLargeCliquesSuffix]
            have hpt := hai0Get j (by omega)
            have hs := ih (j + 1) (by omega)
            omega
      exact hgen d 0 (Nat.zero_add d)
    have hpos := hPosLarge hd9
    dsimp only [selList, spInit] at hleLarge h2
    omega
  · left
    rw [embTrieMatches_spec hEmbT heid] at heval
    exact ⟨eid, heid, rot, hrot, isRev, heval⟩
  · right
    rw [gaugeTrieMatches_spec hGaugeT hgid] at hvSpG hspInG
    refine ⟨gid, hgid, rot, hrot, isRev, hvSpG, fun i hi => ?_⟩
    have htkLt : dihIdxFast d rot isRev i < d := dihIdxFast_lt (by omega) hrot isRev hi
    have hspI := hspInG i hi
    dsimp only at hspI ⊢
    rwa [valAt_spoke hlen htkLt] at hspI

/-- Step 2 of damped 2-ball discharging: given a concrete spoke link `link'` matching gauge
checkpoint `sp` at identity orientation `(0, false)` and a 2-ball assignment `α'` whose upper-bound
charge is strictly positive, extract a dihedral orientation `(rot, isRev)` and canonical embedding
`eid < embs.length` satisfied by `(link', α')`. -/
theorem damped_gauge_sound {d : Nat} (hd5 : 5 ≤ d) (hd14 : d ≤ 14)
    (depEmb : Nat)
    (outR : List OutRule) (inB : List SecBuckets)
    (embs : List EmbWildItem) (embT : BinTrie (List CondIv))
    (hOutR : (compileOutRules d DischargingExec.rules66.toList == outR) = true)
    (hInB : (compileInBuckets d DischargingExec.rules66.toList == inB) = true)
    (hEmbT : embTrieMatches embT (halvesOf depEmb) embs = true)
    (hEmbs : checkEmbListTrie d cfgTrie10 embs = true)
    {sp : List Iv} {tr : B2Node}
    (hCheckG : checkGaugeCheckpoint d embs.length (halvesOf depEmb) (List.replicate (4 * d) (5, 9))
      outR inB embT sp tr = true)
    {link' : List Nat} (hlen' : link'.length = d)
    (h59' : ∀ u < d, 5 ≤ link'.getD u 0 ∧ link'.getD u 0 ≤ 9)
    (hspIn' : ∀ i < d, (getIv sp i).1 ≤ link'.getD i 0 ∧ link'.getD i 0 ≤ (getIv sp i).2)
    {α' : Nat → Nat} (hα59' : ∀ x, 5 ≤ α' x ∧ α' x ≤ 9)
    (hPosSmall : d ≤ 8 → 0 < 10 * (6 - (d : Int)) +
      (evalAllInSmall (valAt d link' α') ((List.range d).map fun i =>
        selectBuckets (getIv sp i).1 (getIv sp i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) : Int) -
      (evalOutList (valAt d link' α') (compileOutRules d DischargingExec.rules66.toList) : Int))
    (hPosLarge : 9 ≤ d → 0 < 10 * (6 - (d : Int)) +
      (evalLargeSuffix d (valAt d link' α') ((List.range d).map fun i =>
        selectBuckets (getIv sp i).1 (getIv sp i).2
          ((compileInBuckets d DischargingExec.rules66.toList).getD i ([], [], [], []))) d 0 : Int)) :
    ∃ eid < embs.length, ∃ rot < d, ∃ isRev : Bool,
      evalCondIvDihV d rot isRev (valAt d link' α')
        (reqsOfEmbItem (embs.getD eid (0, [], false, [], [], []))) = true := by
  have _ := hd14; have _ := hEmbs
  have houtEq : compileOutRules d DischargingExec.rules66.toList = outR := beq_iff_eq.mp hOutR
  have hinEq : compileInBuckets d DischargingExec.rules66.toList = inB := beq_iff_eq.mp hInB
  subst houtEq; subst hinEq
  have hspV : ∀ k < d, (getIv sp k).1 ≤ valAt d link' α' k ∧ valAt d link' α' k ≤ (getIv sp k).2 := by
    intro k hk
    rw [valAt_spoke hlen' hk]
    exact hspIn' k hk
  have hb2V : ∀ k, d ≤ k → k < 5 * d → 5 ≤ valAt d link' α' k ∧ valAt d link' α' k ≤ 9 := by
    intro k _ _
    exact valAt_bounds hlen' h59' hα59' k
  have hoobV : ∀ k, 5 * d ≤ k → valAt d link' α' k ≤ 100 := by
    intro k _
    have := (valAt_bounds hlen' h59' hα59' k).2; omega
  rcases checkGaugeCheckpoint_sound hd5 (halvesOf depEmb) (List.replicate (4 * d) (5, 9))
      (compileOutRules d DischargingExec.rules66.toList)
      (compileInBuckets d DischargingExec.rules66.toList) embT sp tr
      (compileInBuckets_length d DischargingExec.rules66.toList)
      hspV hb2V hoobV hCheckG with
    ⟨hd8, hle⟩ | ⟨hd9, hle⟩ | ⟨eid, heid, rot, hrot, isRev, heval⟩
  · have := hPosSmall hd8; omega
  · have := hPosLarge hd9; omega
  · rw [embTrieMatches_spec hEmbT heid] at heval
    exact ⟨eid, heid, rot, hrot, isRev, heval⟩

end DampedB2Core
