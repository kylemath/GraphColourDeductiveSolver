import TangleCore
import COccBridge
import DCheckMirror

/-!
# GenericRotOccGlue: Polymorphic Rotation-Occurrence Glue for All 586 Configurations

Replaces 586 generated 600-line per-configuration `HC*.lean` / `*Glue.lean` files with three
polymorphic, kernel-checked theorems:

1. `noClassChord_of_chordOrCycB`: combines `RotFacialSlot` (`RotOcc.common_nbr_ring_slot`),
   `chordBPair`, and `cycChordEx` (excluding same-class chords `T.Adj (ρ p) (ρ q)` that close a
   4- or 5-cycle through 2 or 3 interior vertices via `ClaimGlue.NoShortSepCycle T`).
2. `configOccW_of_rotFullOK`: proves that for **any** `cf : DCheck.Conf` and interior rotation
   table `rot` passing the decidable check `rotFullOK cf rot = true`, any `RotOcc T ρ ι rot` on a
   triangulated `SphericalMap T` yields a deleted map `G` with `ConfigOccW T G cf.r cf.m ...` and
   `supportSize G < supportSize T`.
3. `VerifiedRotRegistry`: packages the rotation specifications for a `TangleEngine.TangleRegistry`
   with a single decidable check `checkRotRegistry` and proves that in any triangulated
   `ClaimGlue.MinimalCounterexample T`, an oriented or mirrored `RotOcc` of any registered entry
   implies `T.graph.Colorable 4` (hence `False`).

Zero `sorry`, zero custom axioms.
-/

namespace SimpleGraph.SphericalMap

open VacancySlide VacancyShortFill VacancyIcosahedral VacancyCliqueLift
open DCheck DCheck.R2 RotationSystem TangleEngine

variable {n : ℕ}

/-! ## 1. `RotFacialSlot`: Facial Triangles at Any Rotation Slot -/

theorem facial_nx' {T : SphericalMap n} (htri : T.Triangulated) {a b c : Fin n}
    (hf : Facial T a b c) : Nx T a b c ∨ Nx T a c b := by
  rcases hf with h | h
  · exact Or.inr (nx_tri htri h).2
  · exact Or.inl h

theorem RotOcc.facial_slot {T : SphericalMap n} {cf : Conf} {ρ : ℕ → Fin n} {ι : Fin cf.m → Fin n}
    {rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)} (R : RotOcc T ρ ι rot) (htri : T.Triangulated)
    (c : Fin cf.m) {j : ℕ} (hj : j < (rot c).length) {w : Fin n}
    (hf : Facial T (ι c) (slotV ρ ι ((rot c).getD j (.inr 0))) w) :
    w = slotV ρ ι ((rot c).getD ((j + 1) % (rot c).length) (.inr 0)) ∨
      w = slotV ρ ι ((rot c).getD ((j + (rot c).length - 1) % (rot c).length) (.inr 0)) := by
  rcases facial_nx' htri hf with h | h
  · exact Or.inr (nx_func h (R.nx_at c hj))
  · exact Or.inl (nx_inj h (R.nx c j hj))

theorem RotOcc.common_nbr_slot {T : SphericalMap n} {cf : Conf} {ρ : ℕ → Fin n}
    {ι : Fin cf.m → Fin n} {rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)} (R : RotOcc T ρ ι rot)
    (htri : T.Triangulated) (hns : NoSep T) (c : Fin cf.m) {j : ℕ} (hj : j < (rot c).length)
    {w : Fin n} (h1 : T.Adj (ι c) w) (h2 : T.Adj (slotV ρ ι ((rot c).getD j (.inr 0))) w) :
    w = slotV ρ ι ((rot c).getD ((j + 1) % (rot c).length) (.inr 0)) ∨
      w = slotV ρ ι ((rot c).getD ((j + (rot c).length - 1) % (rot c).length) (.inr 0)) :=
  R.facial_slot htri c hj (hns _ _ _ (R.adj_of_mem c (getD_mem_rot hj)) h2 h1.symm)

theorem RotOcc.common_nbr_ring_slot {T : SphericalMap n} {cf : Conf} {ρ : ℕ → Fin n}
    {ι : Fin cf.m → Fin n} {rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)} (R : RotOcc T ρ ι rot)
    (htri : T.Triangulated) (hns : NoSep T) (c : Fin cf.m) {j p : ℕ} (hj : j < (rot c).length)
    (hjp : (rot c).getD j (.inr 0) = .inr p) {w : Fin n}
    (h1 : T.Adj (ι c) w) (h2 : T.Adj (ρ p) w) :
    w = slotV ρ ι ((rot c).getD ((j + 1) % (rot c).length) (.inr 0)) ∨
      w = slotV ρ ι ((rot c).getD ((j + (rot c).length - 1) % (rot c).length) (.inr 0)) :=
  R.common_nbr_slot htri hns c hj h1 (by rw [hjp]; exact h2)

/-! ## 2. `coherB`, `foldSafeX`, `chordBPair`, and `cycChordEx` for Merged-Class `CM` Entries -/

def coherB (cf : Conf) (eqR : List (ℕ × ℕ)) (lbl : List ℕ) : Bool :=
  (List.range cf.r).all fun s => (List.range cf.r).all fun t =>
    !touchedB eqR s || !touchedB eqR t || lbl.getD (cf.m + s) 0 == lbl.getD (cf.m + t) 0 ||
      exclB cf s t || cycEx cf s t

theorem ringCoh_of_coherB {T G : SphericalMap n} {ρ : ℕ → Fin n} (cf : Conf)
    {eqR : List (ℕ × ℕ)} {lbl : List ℕ} {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hex : OccExact T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hNI : NbrInj cf.r ρ (ringAdjOf cf)) (hCN : CommonNbr T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hloop : ∀ a, intAdjOf cf a a = false) (htri : T.Triangulated)
    (hNS : ClaimGlue.NoShortSepCycle T) (h : coherB cf eqR lbl = true) :
    RingCoh cf eqR lbl ρ := by
  intro s t hs ht ⟨a, ha⟩ ⟨b, hb⟩ he
  simp only [coherB, List.all_eq_true, List.mem_range] at h
  have h1 := h s hs t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
  rcases h1 with (((h1 | h1) | h1) | h1) | h1
  · exact absurd (touchedB_of_mem ha) (by simp [h1])
  · exact absurd (touchedB_of_mem hb) (by simp [h1])
  · exact h1
  · by_contra hne
    have hst : s ≠ t := fun e => hne (by rw [e])
    exact excl_sound cf O hex hNI hCN hs ht hst h1 he
  · exact absurd he (cycEx_sound cf O hex hCN hloop htri hNS hs ht h1)

theorem ringD1_of_foldSafeX {T G : SphericalMap n} {ρ : ℕ → Fin n} (cf : Conf)
    {eqR eqI : List (ℕ × ℕ)} {lbl : List ℕ} {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hex : OccExact T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hNI : NbrInj cf.r ρ (ringAdjOf cf)) (hCN : CommonNbr T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hloop : ∀ a, intAdjOf cf a a = false) (htri : T.Triangulated)
    (hNS : ClaimGlue.NoShortSepCycle T) (hsafe : foldSafeX cf eqR eqI lbl = true) :
    RingD1 cf eqR lbl ρ := by
  intro a s t hat h hsr ht hst htc hlt hρ
  simp only [foldSafeX, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at hsafe
  obtain ⟨i, hi, hsi⟩ := Array.mem_iff_getElem.1 (of_decide_eq_true hat)
  have hD1 := ((hsafe a.val a.isLt).1 i hi)
  rw [hsi] at hD1
  obtain ⟨b, hb⟩ := htc
  have htt : touchedB eqR t = true := touchedB_of_mem hb
  rcases hD1 with hD1 | hD1
  · rw [h] at hD1; exact Bool.false_ne_true hD1
  · rcases hD1 t ht with (((h1 | h1) | h1) | h1) | h1
    · exact absurd htt (by simp [h1])
    · exact h1 hlt
    · exact hst h1
    · exact excl_sound cf O hex hNI hCN hsr ht hst h1 hρ
    · exact cycEx_sound cf O hex hCN hloop htri hNS hsr ht h1 hρ

def slotSafe (cf : Conf) (c : Fin cf.m) (t : ℕ) : Fin cf.m ⊕ ℕ → Bool
  | .inl _ => true
  | .inr p => !(p == t) && decide (p ∈ cf.ringAdj[c.val]!) && decide (p < cf.r)

theorem slotSafe_sound {T G : SphericalMap n} {ρ : ℕ → Fin n} {cf : Conf} {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hNI : NbrInj cf.r ρ (ringAdjOf cf)) (c : Fin cf.m) {t : ℕ} (ht : t < cf.r)
    (hct : ringAdjOf cf c t = true) {q : Fin cf.m ⊕ ℕ} (hq : slotSafe cf c t q = true) :
    slotV ρ ι q ≠ ρ t := by
  cases q with
  | inl e => exact fun h => O.ringOff t e h.symm
  | inr p =>
    simp only [slotSafe, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      decide_eq_true_eq] at hq
    obtain ⟨⟨hpt, hpc⟩, hpr⟩ := hq
    intro h
    exact hpt (hNI c p t (decide_eq_true hpc) hct hpr ht h)

def chordBPair (cf : Conf) (s t : ℕ) (rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)) : Bool :=
  (List.finRange cf.m).any fun c => decide (t ∈ cf.ringAdj[c.val]!) &&
    (List.range (rot c).length).any fun j =>
      decide ((rot c).getD j (.inr 0) = .inr s) &&
      slotSafe cf c t ((rot c).getD ((j + 1) % (rot c).length) (.inr 0)) &&
      slotSafe cf c t ((rot c).getD ((j + (rot c).length - 1) % (rot c).length) (.inr 0))

/-- Short-cycle certificate excluding a chord `T.Adj (ρ p) (ρ q)` via an interior path of
    `2 ≤ k ≤ 3` vertices (closing a separating 4- or 5-cycle `[ρ p, ι (P 0), ..., ι (P (k-1)), ρ q]`). -/
def cycChordCertB (cf : Conf) (p q : ℕ) (path : List ℕ) (j : ℕ) : Bool :=
  decide (2 ≤ path.length) && decide (path.length ≤ 3) && decide path.Nodup &&
  path.all (fun i => decide (i < cf.m)) &&
  decide (p ∈ cf.ringAdj[path.getD 0 0]!) && decide (q ∈ cf.ringAdj[path.getD (path.length - 1) 0]!) &&
  (List.range (path.length - 1)).all (fun i => decide (path.getD (i + 1) 0 ∈ cf.intAdj[path.getD i 0]!)) &&
  decide (j + 1 < path.length) &&
  (cf.ringAdj[path.getD j 0]!).toList.all (fun s => !decide (s ∈ cf.ringAdj[path.getD (j + 1) 0]!)) &&
  (cf.intAdj[path.getD j 0]!).toList.all (fun e => !decide (e ∈ cf.intAdj[path.getD (j + 1) 0]!) ||
    (!decide (e ∈ path) && (decide (path.length < 3) ||
      (cf.intAdj[e]!).toList.any (fun f => decide (f < cf.m) && !decide (f ∈ path)))))

def candP23 (cf : Conf) : List (List ℕ) :=
  let p1 := (List.range cf.m).map (fun c => [c])
  let p2 := extendP cf p1
  let p3 := extendP cf p2
  p2 ++ p3

def cycChordEx (cf : Conf) (p q : ℕ) : Bool :=
  (candP23 cf).any (fun path => (List.range 2).any (fun j => cycChordCertB cf p q path j))

theorem cycChord_sound {T G : SphericalMap n} {ρ : ℕ → Fin n} (cf : Conf) {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hex : OccExact T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hCN : CommonNbr T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hloop : ∀ a, intAdjOf cf a a = false) (htri : T.Triangulated)
    (hNS : ClaimGlue.NoShortSepCycle T)
    {p q : ℕ} (hp : p < cf.r) (hq : q < cf.r) {path : List ℕ} {j : ℕ}
    (h : cycChordCertB cf p q path j = true) : ¬ T.Adj (ρ p) (ρ q) := by
  classical
  intro hadj
  simp only [cycChordCertB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    Array.mem_toList_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, hk3⟩, hnd⟩, hm⟩, hp0⟩, hqk⟩, hcons⟩, hj⟩, hring⟩, hint⟩ := h
  set k := path.length with hk
  set P : ℕ → ℕ := fun i => path.getD i 0 with hP
  have gd : ∀ i (hi : i < k), path.getD i 0 = path[i] := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hPmem : ∀ i, i < k → P i ∈ path := fun i hi => by
    simp only [hP, gd i hi]; exact List.getElem_mem hi
  have hPm : ∀ i, i < k → P i < cf.m := fun i hi => hm _ (hPmem i hi)
  have hPinj : ∀ i i', i < k → i' < k → P i = P i' → i = i' := fun i i' hi hi' e =>
    (hnd.getD_inj hi hi').1 e
  let ιN : ℕ → Fin n := fun i => if h : i < cf.m then ι ⟨i, h⟩ else ρ p
  have hιN : ∀ i (hi : i < k), ιN (P i) = ι ⟨P i, hPm i hi⟩ := fun i hi => dif_pos _
  let ρ' : ℕ → Fin n := fun t =>
    if t % (k + 2) = 0 then ρ p
    else if t % (k + 2) = k + 1 then ρ q
    else ιN (P (t % (k + 2) - 1))
  have hK : 1 < k + 2 := by omega
  have aInt : ∀ i, i + 1 < k → T.Adj (ιN (P i)) (ιN (P (i + 1))) := fun i hi => by
    rw [hιN i (by omega), hιN (i + 1) hi]
    exact hex.1 _ _ (decide_eq_true (hcons i (by omega)))
  have aFirst : T.Adj (ρ p) (ιN (P 0)) := by
    rw [hιN 0 (by omega)]; exact (hex.2 _ p hp (decide_eq_true hp0)).symm
  have aLast : T.Adj (ιN (P (k - 1))) (ρ q) := by
    rw [hιN (k - 1) (by omega)]; exact hex.2 _ q hq (decide_eq_true hqk)
  have C : Cyc T (k + 2) ρ' := by
    refine ⟨by omega, fun t => ?_, fun t => ?_, fun s t hs ht e => ?_⟩
    · simp only [ρ', Nat.add_mod_right]
    · rcases succ_mod_cases t (k + 2) hK with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [ρ', h1, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
        by_cases h0 : t % (k + 2) = 0
        · rw [if_pos h0, h0, if_neg (by omega)]; exact aFirst
        · rw [if_neg h0, if_neg (by omega)]
          by_cases hk1 : t % (k + 2) + 1 = k + 1
          · rw [if_pos hk1, show t % (k + 2) - 1 = k - 1 by omega]; exact aLast
          · rw [if_neg hk1, show t % (k + 2) + 1 - 1 = (t % (k + 2) - 1) + 1 by omega]
            exact aInt _ (by omega)
      · simp only [ρ', h1, if_true]
        rw [if_neg (by omega), if_pos (by omega)]
        exact hadj.symm
    · simp only [ρ', Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at e
      by_cases hs0 : s = 0 <;> by_cases ht0 : t = 0
      · omega
      · rw [if_pos hs0, if_neg ht0] at e
        by_cases htk : t = k + 1
        · rw [if_pos htk] at e; exact absurd e (T.graph.ne_of_adj hadj)
        · rw [if_neg htk, hιN _ (by omega)] at e; exact absurd e (O.ringOff _ _)
      · rw [if_neg hs0, if_pos ht0] at e
        by_cases hsk : s = k + 1
        · rw [if_pos hsk] at e; exact absurd e.symm (T.graph.ne_of_adj hadj)
        · rw [if_neg hsk, hιN _ (by omega)] at e; exact absurd e.symm (O.ringOff _ _)
      · rw [if_neg hs0, if_neg ht0] at e
        by_cases hsk : s = k + 1 <;> by_cases htk : t = k + 1
        · omega
        · rw [if_pos hsk, if_neg htk, hιN _ (by omega)] at e; exact absurd e (O.ringOff _ _)
        · rw [if_neg hsk, if_pos htk, hιN _ (by omega)] at e; exact absurd e.symm (O.ringOff _ _)
        · rw [if_neg hsk, if_neg htk, hιN _ (by omega), hιN _ (by omega)] at e
          have := hPinj _ _ (by omega) (by omega) (congrArg Fin.val (O.ιinj e))
          omega
  have off : ∀ e : Fin cf.m, e.val ∉ path → ¬ OnCyc (k + 2) ρ' (ι e) := by
    rintro e he' ⟨t, ht, hte⟩
    simp only [ρ', Nat.mod_eq_of_lt ht] at hte
    by_cases ht0 : t = 0
    · rw [if_pos ht0] at hte; exact O.ringOff _ _ hte
    · rw [if_neg ht0] at hte
      by_cases htk : t = k + 1
      · rw [if_pos htk] at hte; exact O.ringOff _ _ hte
      · rw [if_neg htk, hιN _ (by omega)] at hte
        have := congrArg Fin.val (O.ιinj hte)
        exact he' (this ▸ hPmem _ (by omega))
  have hu : ρ' (j + 1) = ιN (P j) := by
    simp only [ρ', Nat.mod_eq_of_lt (show j + 1 < k + 2 by omega)]
    rw [if_neg (by omega), if_neg (by omega)]; rfl
  have hv : ρ' (j + 1 + 1) = ιN (P (j + 1)) := by
    simp only [ρ', Nat.mod_eq_of_lt (show j + 1 + 1 < k + 2 by omega)]
    rw [if_neg (by omega), if_neg (by omega)]; rfl
  set ci : Fin cf.m := ⟨P j, hPm j (by omega)⟩
  set ci' : Fin cf.m := ⟨P (j + 1), hPm (j + 1) hj⟩
  have huv : intAdjOf cf ci ci' = true := decide_eq_true (hcons j (by omega))
  rw [hιN j (by omega)] at hu
  rw [hιN (j + 1) hj] at hv
  have apex : ∀ w, T.Adj (ι ci) w → T.Adj (ι ci') w →
      ∃ e : Fin cf.m, w = ι e ∧ ¬ OnCyc (k + 2) ρ' (ι e) ∧
        (k = 3 → ∃ f : Fin cf.m, f ≠ e ∧ T.Adj (ι e) (ι f) ∧ ¬ OnCyc (k + 2) ρ' (ι f)) := by
    intro w h1 h2
    rcases hCN ci ci' huv w h1 h2 with ⟨e, rfl⟩ | ⟨p', -, rfl, hc1, hc2⟩
    · have he1 : intAdjOf cf ci e = true := by
        rcases O.nbr ci _ h1 with ⟨b, hb, hb'⟩ | ⟨t, -, ht, -⟩
        · rwa [O.ιinj hb]
        · exact absurd ht.symm (O.ringOff _ _)
      have he2 : intAdjOf cf ci' e = true := by
        rcases O.nbr ci' _ h2 with ⟨b, hb, hb'⟩ | ⟨t, -, ht, -⟩
        · rwa [O.ιinj hb]
        · exact absurd ht.symm (O.ringOff _ _)
      rcases hint e.val (of_decide_eq_true he1) with hn | ⟨hn, hf⟩
      · exact absurd (of_decide_eq_true he2) hn
      refine ⟨e, rfl, off e hn, fun h3 => ?_⟩
      rcases hf with hf | ⟨f, hf, hfm, hfp⟩
      · omega
      refine ⟨⟨f, hfm⟩, fun hfe => ?_, hex.1 _ _ (decide_eq_true hf), off _ hfp⟩
      have := hloop e
      rw [← hfe] at this
      simp only [intAdjOf, decide_eq_false_iff_not] at this
      exact this (by simpa [← hfe] using hf)
    · exact absurd (of_decide_eq_true hc2) (hring p' (of_decide_eq_true hc1))
  obtain ⟨c, hc⟩ := exists_cycPotential' C
  have n1 : Nx T (ρ' (j + 1)) (ρ' (j + 1 + 1))
      (T.rotation.next ⟨(ρ' (j + 1), ρ' (j + 1 + 1)), C.adj (j + 1)⟩).snd :=
    ⟨C.adj (j + 1), rfl⟩
  have n2 : Nx T (ρ' (j + 1 + 1)) (ρ' (j + 1))
      (T.rotation.next ⟨(ρ' (j + 1 + 1), ρ' (j + 1)), (C.adj (j + 1)).symm⟩).snd :=
    ⟨(C.adj (j + 1)).symm, rfl⟩
  generalize (T.rotation.next ⟨(ρ' (j + 1), ρ' (j + 1 + 1)), C.adj (j + 1)⟩).snd = w1 at n1
  generalize (T.rotation.next ⟨(ρ' (j + 1 + 1), ρ' (j + 1)), (C.adj (j + 1)).symm⟩).snd = w2 at n2
  have n1' := n1
  have n2' := n2
  rw [hu, hv] at n1' n2'
  obtain ⟨e1, rfl, o1, x1⟩ := apex w1 (nx_adj_right n1') (nx_adj_left (nx_tri htri n1').2)
  obtain ⟨e2, rfl, o2, x2⟩ := apex w2 (nx_adj_left (nx_tri htri n2').2) (nx_adj_right n2')
  obtain ⟨b, s1, s2⟩ := apex_sides C hc (j + 1) n1 n2 o1 o2
  have a1 : T.Adj (ι e1) (ι ci) := (nx_adj_right n1').symm
  have a2 : T.Adj (ι e2) (ι ci') := (nx_adj_right n2').symm
  have zb : ∀ b' : ZMod 2, b' = b ∨ b' = b + 1 := by
    intro b'; generalize b = x; revert b' x; decide
  refine hNS (k + 2) ρ' c C (by omega) hc ?_ ?_
  · rcases zb 0 with h0 | h0 <;> rcases zb 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) (by decide)
    · exact ⟨⟨_, _, o1, h0 ▸ s1, a1⟩, ⟨_, _, o2, h1 ▸ s2, a2⟩⟩
    · exact ⟨⟨_, _, o2, h0 ▸ s2, a2⟩, ⟨_, _, o1, h1 ▸ s1, a1⟩⟩
    · exact absurd (h0.trans h1.symm) (by decide)
  · intro h5 b'
    obtain ⟨f1, hf1, af1, of1⟩ := x1 (by omega)
    obtain ⟨f2, hf2, af2, of2⟩ := x2 (by omega)
    have t1 := side_step_cyc C hc o1 of1 af1 s1
    have t2 := side_step_cyc C hc o2 of2 af2 s2
    rcases zb b' with rfl | rfl
    · exact ⟨_, _, _, _, fun h => hf1 (O.ιinj h).symm, o1, s1, a1, of1, t1, af1.symm⟩
    · exact ⟨_, _, _, _, fun h => hf2 (O.ιinj h).symm, o2, s2, a2, of2, t2, af2.symm⟩

theorem cycChordEx_sound {T G : SphericalMap n} {ρ : ℕ → Fin n} (cf : Conf) {ι : Fin cf.m → Fin n}
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hex : OccExact T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hCN : CommonNbr T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hloop : ∀ a, intAdjOf cf a a = false) (htri : T.Triangulated)
    (hNS : ClaimGlue.NoShortSepCycle T)
    {p q : ℕ} (hp : p < cf.r) (hq : q < cf.r) (h : cycChordEx cf p q = true) :
    ¬ T.Adj (ρ p) (ρ q) := by
  simp only [cycChordEx, List.any_eq_true] at h
  obtain ⟨path, -, j, -, h⟩ := h
  exact cycChord_sound cf O hex hCN hloop htri hNS hp hq h

/-- Combined same-class chord exclusion check (`chordBPair` or `cycChordEx`), satisfied by 50/50
    merged-class `CM` entries of `C = 586`. -/
def chordOrCycB (cf : Conf) (eqR : List (ℕ × ℕ)) (lbl : List ℕ)
    (rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)) : Bool :=
  (List.range cf.r).all fun s => (List.range cf.r).all fun t =>
    !touchedB eqR s || !touchedB eqR t || s == t ||
      lbl.getD (cf.m + s) 0 != lbl.getD (cf.m + t) 0 ||
      chordBPair cf s t rot || cycChordEx cf s t

theorem noClassChord_of_chordOrCycB {T G : SphericalMap n} {ρ : ℕ → Fin n} {cf : Conf}
    {eqR : List (ℕ × ℕ)} {lbl : List ℕ} {ι : Fin cf.m → Fin n}
    {rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)} (R : RotOcc T ρ ι rot)
    (O : ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hex : OccExact T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hNI : NbrInj cf.r ρ (ringAdjOf cf))
    (hCN : CommonNbr T cf.r ρ ι (intAdjOf cf) (ringAdjOf cf))
    (hloop : ∀ a, intAdjOf cf a a = false) (htri : T.Triangulated)
    (hns : NoSep T) (hNS : ClaimGlue.NoShortSepCycle T)
    (h : chordOrCycB cf eqR lbl rot = true) : NoClassChord T cf eqR lbl ρ := by
  intro s t hs ht ⟨a, ha⟩ ⟨b, hb⟩ hl hadj
  simp only [chordOrCycB, List.all_eq_true, List.mem_range] at h
  have h1 := h s hs t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq] at h1
  rcases h1 with ((((h1 | h1) | h1) | h1) | h1) | h1
  · exact absurd (touchedB_of_mem ha) (by simp [h1])
  · exact absurd (touchedB_of_mem hb) (by simp [h1])
  · subst h1; exact T.graph.ne_of_adj hadj rfl
  · exact h1 hl
  · simp only [chordBPair, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.mem_range] at h1
    obtain ⟨c, -, hct, j, hj, ⟨hjs, hs1⟩, hs2⟩ := h1
    have hct' : ringAdjOf cf c t = true := decide_eq_true hct
    rcases R.common_nbr_ring_slot htri hns c hj hjs (hex.2 c t ht hct') hadj with hw | hw
    · exact slotSafe_sound O hNI c ht hct' hs1 hw.symm
    · exact slotSafe_sound O hNI c ht hct' hs2 hw.symm
  · exact cycChordEx_sound cf O hex hCN hloop htri hNS hs ht h1 hadj

/-! ## 3. Polymorphic `configOccW_of_rotFullOK` (Replacing All 586 `HC*.lean` Files) -/

def findRingEdge (cf : Conf) (rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)) (t : ℕ) :
    Option (Fin cf.m × ℕ) :=
  (List.finRange cf.m).findSome? fun a =>
    (List.range (rot a).length).findSome? fun k =>
      if (rot a).getD k (.inr 0) == .inr t &&
         (rot a).getD ((k + 1) % (rot a).length) (.inr 0) == .inr ((t + 1) % cf.r)
      then some (a, k)
      else none

def findSlotIdx {m : ℕ} (l : List (Fin m ⊕ ℕ)) (s : Fin m ⊕ ℕ) : Option ℕ :=
  (List.range l.length).find? fun k => l.getD k (.inr 0) == s

def traceFan {m : ℕ} (rot : Fin m → List (Fin m ⊕ ℕ)) (vRing targetRing : ℕ)
    (cur : Fin m) : ℕ → Option (List (Fin m))
  | 0 => none
  | fuel + 1 =>
    match findSlotIdx (rot cur) (.inr vRing) with
    | none => none
    | some idx =>
      match (rot cur).getD ((idx + 1) % (rot cur).length) (.inr 0) with
      | .inr r' => if r' == targetRing then some [cur] else none
      | .inl nxt => (traceFan rot vRing targetRing nxt fuel).map (cur :: ·)

def ringFanOK (cf : Conf) (rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)) (t : ℕ) : Bool :=
  match findRingEdge cf rot t with
  | none => false
  | some (a0, _) => (traceFan rot ((t + 1) % cf.r) ((t + 2) % cf.r) a0 (cf.m + 1)).isSome

/-- Full decidable near-triangulation rotation check for `cf` and `rot`. -/
def rotFullOK (cf : Conf) (rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)) : Bool :=
  decide (0 < cf.r) && decide (0 < cf.m) &&
  (List.finRange cf.m).all (fun a => decide (0 < (rot a).length)) &&
  rotOK cf rot &&
  (List.range cf.r).all (ringFanOK cf rot)

theorem findRingEdge_spec {cf : Conf} {rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)} {t : ℕ}
    {a : Fin cf.m} {k : ℕ} (h : findRingEdge cf rot t = some (a, k)) :
    k < (rot a).length ∧
    (rot a).getD k (.inr 0) = .inr t ∧
    (rot a).getD ((k + 1) % (rot a).length) (.inr 0) = .inr ((t + 1) % cf.r) := by
  unfold findRingEdge at h
  obtain ⟨a', _, ha'⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨k', hk', hkEq⟩ := List.exists_of_findSome?_eq_some ha'
  simp only [List.mem_range] at hk'
  split_ifs at hkEq with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hkEq
  obtain ⟨rfl, rfl⟩ := hkEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hk', hc.1, hc.2⟩

theorem findSlotIdx_spec {m : ℕ} {l : List (Fin m ⊕ ℕ)} {s : Fin m ⊕ ℕ} {idx : ℕ}
    (h : findSlotIdx l s = some idx) :
    idx < l.length ∧ l.getD idx (.inr 0) = s := by
  unfold findSlotIdx at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [List.mem_range] at hm
  simp only [beq_iff_eq] at hp
  exact ⟨hm, hp⟩

/-- Inductive rotation-step chain on a list of vertices at `center`. -/
def tailChain (T : SphericalMap n) (center : Fin n) : List (Fin n) → Prop
  | [] => False
  | [_] => False
  | [u, v] => Nx T center u v
  | u :: v :: w :: ws => Nx T center u v ∧ tailChain T center (v :: w :: ws)

theorem tailChain_cons {T : SphericalMap n} {center u v w : Fin n} {ws : List (Fin n)}
    (h1 : Nx T center u v) (h2 : tailChain T center (v :: w :: ws)) :
    tailChain T center (u :: v :: w :: ws) :=
  ⟨h1, h2⟩

theorem tailChain_getD {T : SphericalMap n} {center : Fin n} (dflt : Fin n) :
    ∀ L : List (Fin n), tailChain T center L →
      1 < L.length ∧ ∀ j, j + 1 < L.length → Nx T center (L.getD j dflt) (L.getD (j + 1) dflt)
  | [], h => h.elim
  | [_], h => h.elim
  | [u, v], h => ⟨by simp, fun j hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simpa [tailChain] using h⟩
  | u :: v :: w :: ws, ⟨h1, h2⟩ => by
      obtain ⟨hlen, hstep⟩ := tailChain_getD dflt (v :: w :: ws) h2
      refine ⟨by simp, fun j hj => ?_⟩
      cases j with
      | zero => simpa using h1
      | succ j' =>
        have hj' : j' + 1 < (v :: w :: ws).length := by simp at hj ⊢; omega
        simpa using hstep j' hj'

theorem traceFan_chain {T : SphericalMap n} (htri : T.Triangulated) {m : ℕ}
    {ρ : ℕ → Fin n} {ι : Fin m → Fin n} {rot : Fin m → List (Fin m ⊕ ℕ)}
    (R : RotOcc T ρ ι rot) (vRing targetRing : ℕ) :
    ∀ (fuel : ℕ) (cur : Fin m) (fan : List (Fin m)),
      traceFan rot vRing targetRing cur fuel = some fan →
      ∃ tail : List (Fin m), fan = cur :: tail ∧
        tailChain T (ρ vRing) (fan.map ι ++ [ρ targetRing])
  | 0, _, _, h => by simp [traceFan] at h
  | fuel + 1, cur, fan, h => by
    unfold traceFan at h
    cases hfind : findSlotIdx (rot cur) (.inr vRing) with
    | none => rw [hfind] at h; simp at h
    | some idx =>
      rw [hfind] at h
      dsimp only at h
      obtain ⟨hidx, hcurSlot⟩ := findSlotIdx_spec hfind
      have hnx := R.nx cur idx hidx
      rw [hcurSlot] at hnx
      cases hnxt : (rot cur).getD ((idx + 1) % (rot cur).length) (.inr 0) with
      | inr r' =>
        rw [hnxt] at h hnx
        dsimp only at h
        split_ifs at h with hr'
        simp only [Option.some.injEq] at h
        simp only [beq_iff_eq] at hr'
        subst h; subst hr'
        exact ⟨[], rfl, (nx_tri htri hnx).1⟩
      | inl nxt =>
        rw [hnxt] at h hnx
        dsimp only at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨rest, hrest, rfl⟩ := h
        obtain ⟨rtail, hrtail, hchain⟩ := traceFan_chain htri R vRing targetRing fuel nxt rest hrest
        refine ⟨rest, rfl, ?_⟩
        rw [hrtail] at hchain ⊢
        simp only [List.map_cons, List.cons_append] at hchain ⊢
        cases hmap : List.map ι rtail ++ [ρ targetRing] with
        | nil => simp at hmap
        | cons z zs =>
          rw [hmap] at hchain
          exact ⟨(nx_tri htri hnx).1, hchain⟩

/-- Periodizing `ρ` modulo `cf.r` preserves `RotOcc` whenever `rotOK cf rot = true`. -/
theorem RotOcc.periodize {T : SphericalMap n} {cf : Conf} {ρ : ℕ → Fin n}
    {ι : Fin cf.m → Fin n} {rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)}
    (R : RotOcc T ρ ι rot) (hok : rotOK cf rot = true) :
    RotOcc T (fun t => ρ (t % cf.r)) ι rot := by
  have slotEq : ∀ a : Fin cf.m, ∀ s ∈ rot a,
      slotV (fun t => ρ (t % cf.r)) ι s = slotV ρ ι s := by
    intro a s hs
    cases s with
    | inl b => rfl
    | inr t =>
      have hl := (rotOK_spec hok a).2.2.1 (.inr t) hs
      have hlt : t < cf.r := ((rotOK_spec hok a).2.1 t (of_decide_eq_true hl)).1
      simp [slotV, Nat.mod_eq_of_lt hlt]
  refine ⟨R.ιinj, fun t a => R.disj (t % cf.r) a, R.deg, fun a k hk => ?_⟩
  have hpos : 0 < (rot a).length := by omega
  rw [slotEq a _ (getD_mem_rot (Nat.mod_lt _ hpos)), slotEq a _ (getD_mem_rot hk)]
  exact R.nx a k hk

/-- **Main Polymorphic Bridge (`RotOcc → ConfigOccW` + `supportSize G < supportSize T`)**
    for an `cf.r`-periodic ring walk `ρ`. -/
theorem configOccW_of_rotFullOK_per {T : SphericalMap n} (htri : T.Triangulated)
    {cf : Conf} {ρ : ℕ → Fin n} {ι : Fin cf.m → Fin n}
    {rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)}
    (hper : ∀ t, ρ (t + cf.r) = ρ t)
    (R : RotOcc T ρ ι rot) (hfull : rotFullOK cf rot = true) :
    ∃ G : SphericalMap n,
      ConfigOccW T G cf.r cf.m ρ ι (intAdjOf cf) (ringAdjOf cf) ∧
      supportSize G < supportSize T := by
  classical
  simp only [rotFullOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, List.mem_range] at hfull
  obtain ⟨⟨⟨⟨hr, hm⟩, hdegPos⟩, hok⟩, hfans⟩ := hfull
  have hm_mod : ∀ t, ρ (t % cf.r) = ρ t := fun t => (per_mod hr hper t).symm
  have h_edge_nx : ∀ t, t < cf.r → ∃ a : Fin cf.m, ∃ k < (rot a).length,
      (rot a).getD k (.inr 0) = .inr t ∧
      (rot a).getD ((k + 1) % (rot a).length) (.inr 0) = .inr ((t + 1) % cf.r) ∧
      Nx T (ρ (t + 1)) (ρ t) (ι a) := by
    intro t ht
    have hf := hfans t ht
    unfold ringFanOK at hf
    cases he : findRingEdge cf rot t with
    | none => rw [he] at hf; simp at hf
    | some ak =>
      rcases ak with ⟨a, k⟩
      obtain ⟨hk, hk0, hk1⟩ := findRingEdge_spec he
      have hnx := R.nx a k hk
      rw [hk0, hk1] at hnx
      simp only [slotV, hm_mod (t + 1)] at hnx
      exact ⟨a, k, hk, hk0, hk1, (nx_tri htri hnx).2⟩
  -- Dart injectivity of ρ
  have hNI := R.nbrInj hok
  have hdinj : ∀ s t, s < cf.r → t < cf.r → ρ s = ρ t → ρ (s + 1) = ρ (t + 1) → s = t := by
    intro s t hs ht e0 e1
    obtain ⟨as_, ks, hks, hks0, _, fs⟩ := h_edge_nx s hs
    obtain ⟨at_, kt, hkt, hkt0, _, ft⟩ := h_edge_nx t ht
    rw [e1, e0] at fs
    have haeq : as_ = at_ := R.ιinj (nx_func fs ft)
    subst haeq
    have hsmem : (.inr s : Fin cf.m ⊕ ℕ) ∈ rot as_ := hks0 ▸ getD_mem_rot hks
    have htmem : (.inr t : Fin cf.m ⊕ ℕ) ∈ rot as_ := hkt0 ▸ getD_mem_rot hkt
    have hsAdj : ringAdjOf cf as_ s = true :=
      decide_eq_true (of_decide_eq_true ((rotOK_spec hok as_).2.2.1 _ hsmem))
    have htAdj : ringAdjOf cf as_ t = true :=
      decide_eq_true (of_decide_eq_true ((rotOK_spec hok as_).2.2.1 _ htmem))
    exact hNI as_ s t hsAdj htAdj hs ht e0
  -- Construct deleted map G via subgraph_tracked
  obtain ⟨G, hN, hle, spec⟩ := subgraph_tracked T (sideGraph T.graph {x | ∀ a, x ≠ ι a})
    (fun _ _ e => e.1)
  have hGadj : ∀ x y, G.Adj x y ↔ T.Adj x y ∧ (∀ a, x ≠ ι a) ∧ (∀ a, y ≠ ι a) := by
    intro x y; change G.graph.Adj x y ↔ _; rw [hN]; rfl
  have hadj : ∀ t, t < cf.r → G.Adj (ρ t) (ρ (t + 1)) := by
    intro t ht
    obtain ⟨a, _, _, _, _, fnx⟩ := h_edge_nx t ht
    exact (hGadj _ _).2 ⟨(nx_adj_left fnx).symm, fun b => R.disj _ b, fun b => R.disj _ b⟩
  -- Face-step along each ring fan
  have hstep : ∀ t, t < cf.r → ∀ h1 h2,
      G.rotation.faceNext ⟨(ρ t, ρ (t + 1)), h1⟩ = ⟨(ρ (t + 1), ρ (t + 2)), h2⟩ := by
    intro t ht h1 h2
    rw [RotationSystem.face_next_apply]
    have hf := hfans t ht
    unfold ringFanOK at hf
    cases he : findRingEdge cf rot t with
    | none => rw [he] at hf; simp at hf
    | some ak =>
      rcases ak with ⟨a0, k0⟩
      rw [he, Option.isSome_iff_exists] at hf
      obtain ⟨fan, hfan⟩ := hf
      obtain ⟨hk0, hk0_0, hk0_1⟩ := findRingEdge_spec he
      have hnx0 := R.nx a0 k0 hk0
      rw [hk0_0, hk0_1] at hnx0
      simp only [slotV, hm_mod (t + 1)] at hnx0
      have hfirst : Nx T (ρ (t + 1)) (ρ t) (ι a0) := (nx_tri htri hnx0).2
      obtain ⟨ftail, hfanEq, htail⟩ :=
        traceFan_chain htri R ((t + 1) % cf.r) ((t + 2) % cf.r) (cf.m + 1) a0 fan hfan
      rw [hm_mod (t + 1), hm_mod (t + 2)] at htail
      let L : List (Fin n) := ρ t :: (fan.map ι ++ [ρ (t + 2)])
      have hLchain : tailChain T (ρ (t + 1)) L := by
        show tailChain T (ρ (t + 1)) (ρ t :: (fan.map ι ++ [ρ (t + 2)]))
        rw [hfanEq] at htail ⊢
        simp only [List.map_cons, List.cons_append] at htail ⊢
        cases hrest : ftail.map ι ++ [ρ (t + 2)] with
        | nil => simp at hrest
        | cons w ws =>
          rw [hrest] at htail
          exact ⟨hfirst, htail⟩
      set K := fan.length + 1 with hK_def
      have hLlen : L.length = K + 1 := by simp [L, K]
      have hKpos : 0 < K := by omega
      obtain ⟨_, hLstep⟩ := tailChain_getD (ρ 0) L hLchain
      let X : ℕ → Fin n := fun j => L.getD j (ρ 0)
      have hX0 : X 0 = ρ t := rfl
      have hXK : X K = ρ (t + 2) := by
        show (ρ t :: (fan.map ι ++ [ρ (t + 2)])).getD (fan.length + 1) (ρ 0) = ρ (t + 2)
        simp [List.getD_eq_getElem?_getD]
      have hc : ∀ j, j < K → Nx T (ρ (t + 1)) (X j) (X (j + 1)) := fun j hj =>
        hLstep j (by rw [hLlen]; omega)
      have h0 : T.Adj (ρ (t + 1)) (X 0) := nx_adj_left (hc 0 hKpos)
      have ch := iterate_chain h0 hc
      have r0 := spec (Dart.symm ⟨(ρ t, ρ (t + 1)), h1⟩)
      obtain ⟨hK_adj, eK⟩ := ch K le_rfl
      have e := runTo_eq r0 (hN.le (G.rotation.next _).adj) (k := K) hKpos
        (fun j hj1 hj2 => by
          obtain ⟨_, ej⟩ := ch j (by omega)
          change ¬ (sideGraph T.graph {x | ∀ a, x ≠ ι a}).Adj
            ((⇑T.rotation.next)^[j] ⟨(ρ (t + 1), X 0), h0⟩).fst
            ((⇑T.rotation.next)^[j] ⟨(ρ (t + 1), X 0), h0⟩).snd
          rw [ej]
          dsimp only
          have hjFan : j - 1 < fan.length := by omega
          have hXj : X j = ι fan[j - 1] := by
            cases j with
            | zero => omega
            | succ m' =>
              have hm' : m' < (fan.map ι).length := by simp; exact hjFan
              show (fan.map ι ++ [ρ (t + 2)]).getD m' (ρ 0) = ι fan[m']
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm',
                List.getElem?_eq_getElem hm', Option.getD_some, List.getElem_map]
          rw [hXj]
          exact fun hh => hh.2.2 fan[j - 1] rfl)
        (by
          change (sideGraph T.graph {x | ∀ a, x ≠ ι a}).Adj
            ((⇑T.rotation.next)^[K] ⟨(ρ (t + 1), X 0), h0⟩).fst
            ((⇑T.rotation.next)^[K] ⟨(ρ (t + 1), X 0), h0⟩).snd
          rw [eK]
          dsimp only
          have hK_adj' : T.Adj (ρ (t + 1)) (ρ (t + 2)) := hXK ▸ hK_adj
          rw [hXK]
          exact ⟨hK_adj', fun a => R.disj _ a, fun a => R.disj _ a⟩)
      apply liftDart_injective hle
      rw [e]
      change (⇑T.rotation.next)^[K] ⟨(ρ (t + 1), X 0), h0⟩ = _
      rw [eK]
      apply Dart.ext; apply Prod.ext
      · rfl
      · exact hXK
  have hring : FaceWalk G cf.r ρ := FaceWalk.mk_lt hr hper hadj hstep hdinj
  -- Complete interior neighborhood characterization via nbr_of_chain
  have hnbr : ∀ a w, T.Adj (ι a) w →
      (∃ b, w = ι b ∧ intAdjOf cf a b = true) ∨
      (∃ t, t < cf.r ∧ w = ρ t ∧ ringAdjOf cf a t = true) := by
    intro a w hw
    set d := (rot a).length with hd
    have hdpos : 0 < d := hdegPos a
    let S : ℕ → Fin n := fun k => slotV ρ ι ((rot a).getD k (.inr 0))
    let x : ℕ → Fin n := fun k => S ((d - k) % d)
    have h0 : T.Adj (ι a) (x 0) := R.adj_of_mem a (getD_mem_rot (Nat.mod_lt _ hdpos))
    have hch : ∀ k, k + 1 < d → Nx T (ι a) (x k) (x (k + 1)) := by
      intro k hk
      have := R.nx a (d - k - 1) (by omega)
      have e1 : (d - k - 1 + 1) % d = (d - k) % d := by rw [show d - k - 1 + 1 = d - k by omega]
      have e2 : (d - (k + 1)) % d = d - k - 1 := by
        rw [show d - (k + 1) = d - k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [e1] at this
      show Nx T (ι a) (S ((d - k) % d)) (S ((d - (k + 1)) % d))
      rw [e2]; exact this
    obtain ⟨j, hj, rfl⟩ := nbr_of_chain (R.deg a) h0 hch w hw
    set idx := (d - j) % d
    have hidx : idx < d := Nat.mod_lt _ hdpos
    have hmem := getD_mem_rot (cf := cf) hidx
    have hlist := (rotOK_spec hok a).2.2.1 _ hmem
    show (∃ b, slotV ρ ι ((rot a).getD idx (.inr 0)) = ι b ∧ intAdjOf cf a b = true) ∨
      (∃ t, t < cf.r ∧ slotV ρ ι ((rot a).getD idx (.inr 0)) = ρ t ∧ ringAdjOf cf a t = true)
    cases hsl : (rot a).getD idx (.inr 0) with
    | inl b =>
      rw [hsl] at hlist
      exact Or.inl ⟨b, rfl, decide_eq_true (of_decide_eq_true hlist)⟩
    | inr t =>
      rw [hsl] at hlist
      have ht_in : t ∈ cf.ringAdj[a.val]! := of_decide_eq_true hlist
      have htr : t < cf.r := ((rotOK_spec hok a).2.1 t ht_in).1
      exact Or.inr ⟨t, htr, rfl, decide_eq_true ht_in⟩
  -- Strictly smaller support
  have hsupp : supportSize G < supportSize T := by
    let a0 : Fin cf.m := ⟨0, hm⟩
    apply Finset.card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact lt_of_lt_of_le hw (SimpleGraph.degree_le_of_le hle)
    · have hmem : ι a0 ∈ Finset.univ.filter (fun x => 0 < T.graph.degree x) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R.deg a0]
        exact hdegPos a0
      have := hsub hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      obtain ⟨u, hu⟩ := (G.graph.degree_pos_iff_exists_adj _).mp this
      exact ((hGadj _ _).1 hu).2.1 a0 rfl
  exact ⟨G, ⟨hring, R.ιinj, R.disj, hGadj, hnbr, hm⟩, hsupp⟩

/-- Periodicity-free wrapper: **any** `RotOcc T ρ ι rot` with `rotFullOK cf rot = true` yields
    a `ConfigOccW` for `ρ' := fun t => ρ (t % cf.r)` together with `RotOcc T ρ' ι rot` and
    `supportSize G < supportSize T`. -/
theorem configOccW_of_rotFullOK {T : SphericalMap n} (htri : T.Triangulated)
    {cf : Conf} {ρ : ℕ → Fin n} {ι : Fin cf.m → Fin n}
    {rot : Fin cf.m → List (Fin cf.m ⊕ ℕ)}
    (R : RotOcc T ρ ι rot) (hfull : rotFullOK cf rot = true) :
    let ρ' : ℕ → Fin n := fun t => ρ (t % cf.r)
    RotOcc T ρ' ι rot ∧
    ∃ G : SphericalMap n,
      ConfigOccW T G cf.r cf.m ρ' ι (intAdjOf cf) (ringAdjOf cf) ∧
      supportSize G < supportSize T := by
  have hok : rotOK cf rot = true := by
    simp only [rotFullOK, Bool.and_eq_true] at hfull; exact hfull.1.2
  have R' := R.periodize hok
  refine ⟨R', configOccW_of_rotFullOK_per htri (fun t => ?_) R' hfull⟩
  simp [Nat.add_mod_right]

/-! ## 4. Direct Stratum Bridges (`D`, `CF`, `CM`) and `VerifiedRotRegistry` -/

theorem occursW_of_rotFullOK {T : SphericalMap n} (htri : T.Triangulated)
    (cf : DCheck18.Conf) {ρ : ℕ → Fin n} {ι : Fin cf.m → Fin n}
    {rot : Fin (Conf.of18 cf).m → List (Fin (Conf.of18 cf).m ⊕ ℕ)}
    (R : RotOcc T ρ ι rot) (hfull : rotFullOK (Conf.of18 cf) rot = true) :
    ClaimGlue.OccursW cf T := by
  obtain ⟨_, G, O, hlt⟩ := configOccW_of_rotFullOK htri R hfull
  exact ⟨G, _, ι, O, hlt⟩

theorem occursTangleCXF_of_rotFullOK {T : SphericalMap n} (htri : T.Triangulated)
    (e : TangleCEntryF) {ρ : ℕ → Fin n} {ι : Fin e.cf.m → Fin n}
    {rot : Fin (Conf.of18 e.cf).m → List (Fin (Conf.of18 e.cf).m ⊕ ℕ)}
    (R : RotOcc T ρ ι rot) (hfull : rotFullOK (Conf.of18 e.cf) rot = true) :
    OccursTangleCXF e.toTangleCEntry T := by
  have hok : rotOK (Conf.of18 e.cf) rot = true := by
    simp only [rotFullOK, Bool.and_eq_true] at hfull; exact hfull.1.2
  obtain ⟨R', G, O, _⟩ := configOccW_of_rotFullOK htri R hfull
  exact ⟨G, _, ι, O, R'.occExact hok, R'.nbrInj hok, R'.apexFacts hok e.hsym⟩

theorem occursTangleCXM_of_rotFullOK {T : SphericalMap n} (htri : T.Triangulated)
    (hns : NoSep T) (hNS : ClaimGlue.NoShortSepCycle T)
    (e : TangleCEntryM) {ρ : ℕ → Fin n} {ι : Fin e.cf.m → Fin n}
    {rot : Fin (Conf.of18 e.cf).m → List (Fin (Conf.of18 e.cf).m ⊕ ℕ)}
    (R : RotOcc T ρ ι rot)
    (hfull : rotFullOK (Conf.of18 e.cf) rot = true)
    (hcoh : coherB (Conf.of18 e.cf) e.eqR e.lbl = true)
    (hfold : foldSafeX (Conf.of18 e.cf) e.eqR e.eqI e.lbl = true)
    (hch : chordOrCycB (Conf.of18 e.cf) e.eqR e.lbl rot = true) :
    OccursTangleCXM e T := by
  have hok : rotOK (Conf.of18 e.cf) rot = true := by
    simp only [rotFullOK, Bool.and_eq_true] at hfull; exact hfull.1.2
  obtain ⟨R', G, O, _⟩ := configOccW_of_rotFullOK htri R hfull
  have hex := R'.occExact hok
  have hNI := R'.nbrInj hok
  have hCN := commonNbr_of_apex hns hex (R'.apexFacts hok e.hsym)
  exact ⟨G, _, ι, O, hex,
    ringCoh_of_coherB _ O hex hNI hCN e.hloop htri hNS hcoh,
    ringD1_of_foldSafeX _ O hex hNI hCN e.hloop htri hNS hfold,
    noClassChord_of_chordOrCycB R' O hex hNI hCN e.hloop htri hns hNS hch⟩

/-- Raw untyped encoding of a configuration rotation table:
    `(false, b)` represents interior slot `.inl ⟨b, _⟩` and `(true, t)` represents ring slot `.inr t`. -/
abbrev RawRot := Array (List (Bool × ℕ))

def rotOfRaw (m : ℕ) (raw : RawRot) : Fin m → List (Fin m ⊕ ℕ) :=
  fun a => (raw.getD a.val []).map fun (isRing, v) =>
    if isRing then .inr v
    else if hv : v < m then .inl ⟨v, hv⟩
    else .inr 0

def lookupRawRot (specs : List (ℕ × RawRot)) (poolId : ℕ) : Option RawRot :=
  (specs.find? fun p => p.1 == poolId).map Prod.snd

/-- Single decidable check verifying all `D`, `CF`, and `CM` rotation side-conditions of `R`. -/
def checkRotRegistry (R : TangleRegistry) (specs : List (ℕ × RawRot)) : Bool :=
  R.C.isEmpty &&
  R.D.all (fun e =>
    match lookupRawRot specs e.poolId with
    | none => false
    | some raw => rotFullOK (Conf.of18 e.cf) (rotOfRaw e.cf.m raw)) &&
  R.CF.all (fun e =>
    match lookupRawRot specs e.poolId with
    | none => false
    | some raw => rotFullOK (Conf.of18 e.cf) (rotOfRaw e.cf.m raw)) &&
  R.CM.all (fun e =>
    match lookupRawRot specs e.poolId with
    | none => false
    | some raw =>
      let rot := rotOfRaw e.cf.m raw
      rotFullOK (Conf.of18 e.cf) rot &&
      coherB (Conf.of18 e.cf) e.eqR e.lbl &&
      foldSafeX (Conf.of18 e.cf) e.eqR e.eqI e.lbl &&
      chordOrCycB (Conf.of18 e.cf) e.eqR e.lbl rot)

/-- Verified rotation-occurrence specification for a `TangleRegistry`. -/
structure VerifiedRotRegistry (R : TangleRegistry) where
  specs : List (ℕ × RawRot)
  hok   : checkRotRegistry R specs = true

/-- An oriented `RotOcc` for some registered poolId (`D`, `CF`, or `CM`) of `R`. -/
def VerifiedRotRegistry.HasOrientedRotOcc {R : TangleRegistry} (V : VerifiedRotRegistry R)
    (T : SphericalMap n) : Prop :=
  (∃ e ∈ R.D, ∃ raw, lookupRawRot V.specs e.poolId = some raw ∧
    ∃ (ρ : ℕ → Fin n) (ι : Fin e.cf.m → Fin n), RotOcc T ρ ι (rotOfRaw e.cf.m raw)) ∨
  (∃ e ∈ R.CF, ∃ raw, lookupRawRot V.specs e.poolId = some raw ∧
    ∃ (ρ : ℕ → Fin n) (ι : Fin e.cf.m → Fin n), RotOcc T ρ ι (rotOfRaw e.cf.m raw)) ∨
  (∃ e ∈ R.CM, ∃ raw, lookupRawRot V.specs e.poolId = some raw ∧
    ∃ (ρ : ℕ → Fin n) (ι : Fin e.cf.m → Fin n), RotOcc T ρ ι (rotOfRaw e.cf.m raw))

/-- An oriented **or mirrored** `RotOcc` (`RotOcc T` or `RotOcc T.mirror`) of any entry in `R`. -/
def VerifiedRotRegistry.HasRotOcc {R : TangleRegistry} (V : VerifiedRotRegistry R)
    (T : SphericalMap n) : Prop :=
  V.HasOrientedRotOcc T ∨ V.HasOrientedRotOcc T.mirror

theorem VerifiedRotRegistry.contains_of_oriented {R : TangleRegistry} (V : VerifiedRotRegistry R)
    {T : SphericalMap n} (htri : T.Triangulated) (hns : NoSep T)
    (hNS : ClaimGlue.NoShortSepCycle T) (hOcc : V.HasOrientedRotOcc T) :
    R.Contains T := by
  have hchk := V.hok
  simp only [checkRotRegistry, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨_, hD⟩, hCF⟩, hCM⟩ := hchk
  rcases hOcc with ⟨e, he, raw, hraw, ρ, ι, hR⟩ | ⟨e, he, raw, hraw, ρ, ι, hR⟩ |
      ⟨e, he, raw, hraw, ρ, ι, hR⟩
  · have hd := hD e he
    rw [hraw] at hd
    exact Or.inl ⟨e, he, occursW_of_rotFullOK htri e.cf hR hd⟩
  · have hcf := hCF e he
    rw [hraw] at hcf
    exact Or.inr (Or.inr (Or.inl ⟨e, he, occursTangleCXF_of_rotFullOK htri e hR hcf⟩))
  · have hcm := hCM e he
    rw [hraw] at hcm
    simp only [Bool.and_eq_true] at hcm
    obtain ⟨⟨⟨hfull, hcoh⟩, hfold⟩, hch⟩ := hcm
    exact Or.inr (Or.inr (Or.inr ⟨e, he,
      occursTangleCXM_of_rotFullOK htri hns hNS e hR hfull hcoh hfold hch⟩))

theorem colorable_of_tangleContains {R : TangleRegistry} {T : SphericalMap n}
    (htri : T.Triangulated) (IH : ClaimGlue.SmallerColorable T) (hC : R.Contains T) :
    T.graph.Colorable 4 := by
  rcases hC with ⟨e, _, h⟩ | ⟨e, _, h⟩ | ⟨e, _, h⟩ | ⟨e, _, h⟩
  · exact e.colorable h IH
  · exact e.colorable h IH
  · exact e.colorable htri h IH
  · exact e.colorable h IH

/-- **Master Oriented/Mirrored Reducibility Theorem**:
    In any triangulated `MinimalCounterexample T`, an oriented or mirrored `RotOcc`
    (`RotOcc T ρ ι rot ∨ RotOcc T.mirror ρ ι rot`) of any entry in a `VerifiedRotRegistry R`
    forces `T.graph.Colorable 4` (contradicting `MinimalCounterexample T`). -/
theorem VerifiedRotRegistry.colorable_of_hasRotOcc {R : TangleRegistry}
    (V : VerifiedRotRegistry R) {T : SphericalMap n} (htri : T.Triangulated)
    (hT : ClaimGlue.MinimalCounterexample T) (hOcc : V.HasRotOcc T) :
    T.graph.Colorable 4 := by
  rcases hOcc with hOr | hMir
  · have hns := ClaimGlue.MinimalCounterexample.noSep hT htri
    have hNS := ClaimGlue.MinimalCounterexample.noShortSep hT
    exact colorable_of_tangleContains htri hT.smaller (V.contains_of_oriented htri hns hNS hOr)
  · have htriM : T.mirror.Triangulated := mirror_triangulated htri
    have hTM : ClaimGlue.MinimalCounterexample T.mirror := ⟨hT.not_colorable, hT.smaller⟩
    have hnsM := ClaimGlue.MinimalCounterexample.noSep hTM htriM
    have hNSM := ClaimGlue.MinimalCounterexample.noShortSep hTM
    exact colorable_of_tangleContains (T := T.mirror) htriM hTM.smaller
      (V.contains_of_oriented htriM hnsM hNSM hMir)

theorem VerifiedRotRegistry.false_of_hasRotOcc {R : TangleRegistry}
    (V : VerifiedRotRegistry R) {T : SphericalMap n} (htri : T.Triangulated)
    (hT : ClaimGlue.MinimalCounterexample T) (hOcc : V.HasRotOcc T) : False :=
  hT.not_colorable (V.colorable_of_hasRotOcc htri hT hOcc)

/-- Direct four-color theorem for `SphericalMap` from unavoidability in `HasRotOcc` form! -/
theorem VerifiedRotRegistry.four_color_of_rot_unavoidable {R : TangleRegistry}
    (V : VerifiedRotRegistry R)
    (hU : ∀ (m : ℕ) (T : SphericalMap m), ClaimGlue.Internally6 T → V.HasRotOcc T)
    {m : ℕ} (M : SphericalMap m) : M.graph.Colorable 4 := by
  refine four_color_of_smaller_gate (fun k T hk hconn htri hdeg IH => ?_) M
  by_contra hcol
  have hT : ClaimGlue.MinimalCounterexample T := ⟨hcol, IH⟩
  have hInt6 := ClaimGlue.MinimalCounterexample.internally6 hT hk hconn htri hdeg
  exact V.false_of_hasRotOcc htri hT (hU k T hInt6)

end SimpleGraph.SphericalMap

#print axioms SimpleGraph.SphericalMap.noClassChord_of_chordOrCycB
#print axioms SimpleGraph.SphericalMap.configOccW_of_rotFullOK
#print axioms SimpleGraph.SphericalMap.VerifiedRotRegistry.colorable_of_hasRotOcc
#print axioms SimpleGraph.SphericalMap.VerifiedRotRegistry.four_color_of_rot_unavoidable
